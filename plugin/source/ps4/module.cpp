// GoldHEN plugin entry point. Boot order is critical: the embedded ROS server
// must be listening BEFORE the game module is patched, so the patched hosts
// resolve to a live loopback endpoint.

#include <cstddef>
#include <exception>
#include <stdexcept>
#include <string>
#include <vector>

#include "lso/cloudfiles.hpp"
#include "lso/config.hpp"
#include "lso/descriptor.hpp"
#include "lso/localauth.hpp"
#include "lso/notify.hpp"
#include "lso/patch.hpp"
#include "lso/pattern.hpp"
#include "lso/paths.hpp"
#include "lso/ps4.hpp"
#include "lso/router.hpp"
#include "lso/runtime.hpp"
#include "lso/version.hpp"

#if defined(__ORBIS__)
#include <orbis/libkernel.h>
#include <pthread.h>
#include <unistd.h>
#include <sqlite3.h>
#else
#include <cstdio>
#include <sqlite3.h>
#endif

namespace {

std::string trimTrailing(const std::string& value) {
    std::string result = value;
    while (!result.empty() &&
           (result.back() == '\n' || result.back() == '\r' || result.back() == ' ' || result.back() == '\t')) {
        result.pop_back();
    }
    return result;
}

lso::VersionDescriptor loadDescriptorForVersion(const lso::Config& config, const std::string& appVersion) {
    const std::string normalized = lso::normalizeVersion(appVersion);
    const std::string candidate = normalized.empty() ? "latest" : normalized;
    const std::string primary = config.descriptorDir + "/" + candidate + ".json";

    std::string text = lso::ps4::readTextFile(primary);
    if (text.empty()) {
        text = lso::ps4::readTextFile(config.descriptorDir + "/latest.json");
    }
    if (text.empty()) {
        throw std::runtime_error("no version descriptor found in " + config.descriptorDir);
    }

    lso::VersionDescriptor descriptor = lso::parseDescriptor(text);
    if (!lso::descriptorMatchesAppVer(descriptor.appVer, appVersion)) {
        throw std::runtime_error(
            "descriptor " + descriptor.appVer + " does not match APP_VER " + appVersion
        );
    }
    return descriptor;
}

bool validateDescriptorPatterns(const lso::VersionDescriptor& descriptor,
                                const std::vector<lso::ps4::ModuleRange>& segments, bool strict) {
    // strict = trusted ("validated") descriptor: every anchor pattern must
    // match exactly once or patching is refused. In unverified mode
    // (allowUnverified=true) the patterns are advisory: the 1.57 anchors are
    // stale 1.52-1.56 prologues that drive no patch at all (patches[] is
    // empty), so a missing anchor must not block the host-string patching the
    // user explicitly opted into. This matches the documented contract that
    // allowUnverified proceeds despite unvalidated patterns.
    if (descriptor.patterns.empty()) {
        if (strict) {
            lso::ps4::log("descriptor has no patterns; refusing to patch");
            return false;
        }
        lso::ps4::log("descriptor has no patterns (unverified; continuing)");
        return true;
    }

    bool ok = true;
    for (const lso::DescriptorPattern& entry : descriptor.patterns) {
        // Patterns are searched across every module segment, not just the
        // first: anchors can live in rodata/data.
        std::size_t total = 0;
        for (const lso::ps4::ModuleRange& segment : segments) {
            total += lso::findAllPatterns(segment.base, segment.size, entry.compiled, 4).size();
        }
        if (total == 0) {
            ok = false;
            lso::ps4::log("pattern not found: " + entry.name);
        } else if (total > 1) {
            ok = false;
            lso::ps4::log("pattern is ambiguous: " + entry.name);
        } else {
            lso::ps4::log("pattern matched: " + entry.name);
        }
    }

    if (ok) return true;
    if (strict) return false;
    lso::ps4::log("pattern validation warnings (unverified; continuing)");
    return true;
}

#if defined(__ORBIS__)
lso::http::Server* g_server = nullptr;
#endif

#if defined(__ORBIS__)
// Hook arming poller: libSceHttp/libSceNet load lazily when the game
// initializes networking — long after this plugin boots — and the first
// ROS attempt must already find the hooks installed (the previous design
// armed them from inside the first HTTP connection, i.e. after that first
// attempt had already failed against unhooked DNS). Poll quietly until
// the modules appear (~60 s), then stop; the first-connection trigger in
// the HTTP server remains as a backstop.
void* hookPollThread(void*) {
    for (int attempt = 0; attempt < 1200; ++attempt) {
        if (lso::ps4::armHooks(false)) {
            lso::ps4::log("network hooks armed (boot poller)");
            return nullptr;
        }
        usleep(50 * 1000);
    }
    lso::ps4::log("network hooks NOT armed after 60s (modules never loaded?)");
    return nullptr;
}

void startHookPoller() {
    pthread_t hookThread = 0;
    if (pthread_create(&hookThread, nullptr, hookPollThread, nullptr) == 0) {
        pthread_detach(hookThread);
    } else {
        lso::ps4::log("hook poller thread failed to spawn; first-connection trigger remains");
    }
}
#endif

bool initializePlugin() {
    lso::ps4::log("initializing LSOPlugin (self-contained runtime)");

    // Every boot step is recorded so the startup notification can report the
    // exact health state (and the failure point on errors).
    std::string failureStep;
    auto failAt = [&failureStep](const char* step) {
        failureStep = step;
        return false;
    };

    const std::string configText = lso::ps4::readTextFile("/data/lso/lso.ini");
    lso::ps4::log("lso.ini read: " + std::to_string(configText.size()) + " bytes");
    if (configText.empty()) {
        lso::ps4::log("missing /data/lso/lso.ini; using defaults");
    }
    lso::Config config;
    if (!configText.empty()) {
        try {
            config = lso::parseConfig(configText);
            lso::ps4::log(std::string("config parsed; allowUnverified=") + (config.allowUnverified ? "true" : "false"));
        } catch (const std::exception& error) {
            lso::ps4::log(std::string("config error: ") + error.what());
            failAt("config");
            lso::notify::systemMessage(std::string("LSO Plugin failed: config — see /data/lso/lso.log"));
            return false;
        }
    }

#if defined(__ORBIS__)
    // Arm the NP/network hooks FIRST, before the slow steps below (param.sfo
    // retries, SQLite migration, eboot patching). The game registers its NP
    // state callbacks during its own start-up; a hook installed after that
    // never sees the registration and so can never deliver the SignedIn
    // event, which leaves the Online menu disabled. The poller is idempotent
    // and keeps retrying until the NP/HTTP/Net modules are loaded.
    // Marker file /data/lso/late_hooks restores the previous order (poller
    // started after the game module is patched) for console A/B testing.
    const bool lateHooks = lso::ps4::fileExists("/data/lso/late_hooks");
    lso::ps4::log(std::string("hook arming: ") + (lateHooks ? "late (marker present)" : "early"));
    if (!lateHooks) startHookPoller();
#endif

    // APP_VER sources, in order: the game's own param.sfo via the /app0
    // symlink, then the same file through the real sandbox mount (some
    // firmware/GoldHEN builds refuse the /app0 symlink from plugin threads),
    // then the system appmeta copy, then the manual boot.appver override
    // from lso.ini. Everything is logged with errno so a stubborn console
    // can be diagnosed without guessing.
    static const char* const kSfoPaths[] = {
        "/app0/sce_sys/param.sfo",
        "/mnt/sandbox/CUSA00419_000/app0/sce_sys/param.sfo",
        "/user/appmeta/CUSA00419/param.sfo",
    };
    std::vector<uint8_t> sfo;
    bool sfoOk = false;
    lso::ps4::log("reading param.sfo for APP_VER");
    for (int attempt = 0; attempt < 40 && !sfoOk; ++attempt) {
        if (attempt > 0) usleep(250 * 1000);
        for (const char* candidate : kSfoPaths) {
            if (lso::ps4::readFile(candidate, sfo)) {
                sfoOk = true;
                lso::ps4::log(std::string("param.sfo source: ") + candidate);
                break;
            }
        }
    }
    std::string appVersion;
    if (sfoOk) {
        lso::ps4::log("param.sfo read: " + std::to_string(sfo.size()) + " bytes");
        appVersion = lso::parseSfoAppVersion(sfo.data(), sfo.size());
    }
    if (appVersion.empty() && !config.appVersionOverride.empty()) {
        appVersion = config.appVersionOverride;
        lso::ps4::log("using boot.appver override from lso.ini: " + appVersion);
    }
    if (appVersion.empty()) {
        // Diagnostic probes: eboot.bin is what GoldHEN's own game_patch
        // reads, so its readability separates "app0 missing entirely" from
        // "sce_sys restricted". No content is read — open/close only.
        lso::ps4::log("param.sfo unavailable on all paths; probing mounts");
        lso::ps4::fileExists("/app0");
        lso::ps4::fileExists("/app0/eboot.bin");
        lso::ps4::fileExists("/mnt/sandbox/CUSA00419_000/app0/eboot.bin");
        failAt("APP_VER");
        lso::notify::systemMessage(std::string(
            "LSO Plugin failed: APP_VER — set boot.appver in lso.ini (see /data/lso/lso.log)"));
        return false;
    }
    lso::ps4::log("game version: " + appVersion);

    lso::VersionDescriptor descriptor;
    try {
        descriptor = loadDescriptorForVersion(config, appVersion);
    } catch (const std::exception& error) {
        lso::ps4::log(std::string("descriptor error: ") + error.what());
        failAt("descriptor");
        lso::notify::systemMessage(std::string("LSO Plugin failed: descriptor — see /data/lso/lso.log"));
        return false;
    }

    if (descriptor.status != "validated" && !config.allowUnverified) {
        lso::ps4::log("descriptor is not validated; set Patch allowUnverified=true only after testing");
        failAt("descriptor validation");
        lso::notify::systemMessage(std::string(
            "LSO Plugin failed: descriptor not validated for " + appVersion +
            " — see /data/lso/lso.log"));
        return false;
    }

    // 1. Boot the embedded runtime (DB + seeds + local identity) and the
    // loopback ROS server BEFORE touching the game module.
    lso::ps4::log("runtime: config");
    lso::runtime::config().consoleId = lso::ps4::consoleId();
    lso::paths::setRoot(config.runtimeRoot);
    lso::ps4::log("runtime: init");
    if (!lso::runtime::init()) {
        lso::ps4::log("runtime init failed (database open/migrate/seed)");
        failAt("database");
        lso::notify::systemMessage(std::string("LSO Plugin failed: database — see /data/lso/lso.log"));
        return false;
    }

    // Content sanity: the stat registry must be seeded and the tunables file
    // present for a fully healthy runtime.
    bool contentStatsOk = false;
    {
        sqlite3* db = lso::runtime::db();
        sqlite3_stmt* statement = nullptr;
        if (sqlite3_prepare_v2(db, "SELECT COUNT(*) FROM stat_lookup", -1, &statement, nullptr) == SQLITE_OK &&
            sqlite3_step(statement) == SQLITE_ROW) {
            contentStatsOk = sqlite3_column_int64(statement, 0) > 0;
        }
        if (statement) sqlite3_finalize(statement);
    }
    bool contentTunablesOk = false;
    {
        FILE* tunablesFile = fopen((lso::paths::staticDir() + "/tunables02192026.bin").c_str(), "rb");
        if (tunablesFile) {
            contentTunablesOk = true;
            fclose(tunablesFile);
        }
    }
    lso::ps4::log(std::string("content: stats ") + (contentStatsOk ? "OK" : "MISSING") +
                  ", tunables " + (contentTunablesOk ? "OK" : "MISSING"));

    static lso::http::Server server;
    const int boundPort = server.start(
        "127.0.0.1",
        config.listenPort,
        lso::router::routeHandler()
    );
    int port = boundPort;
    if (port < 0) {
        port = server.start("127.0.0.1", config.fallbackListenPort, lso::router::routeHandler());
    }
    if (port < 0) {
        lso::ps4::log("embedded server failed to bind the loopback");
        failAt("server bind");
        lso::notify::systemMessage(std::string("LSO Plugin failed: server bind — see /data/lso/lso.log"));
        return false;
    }
    lso::ps4::log("embedded ROS server listening on 127.0.0.1:" + std::to_string(port));
    // Publish the bound port before any patching: the network hooks read
    // it to rewrite outbound ROS destinations (including the fallback
    // port, which the game's own 443 can never guess).
    lso::ps4::setLocalServerPort(port);
#if defined(__ORBIS__)
    g_server = &server;
#endif

    // Provision the console identity + credential directly (in-process; no
    // HTTP self-call needed at boot).
    const lso::localauth::AuthResult enrolled =
        lso::localauth::enroll(lso::runtime::config().consoleId, appVersion);
    std::string authCode;
    if (enrolled.ok) {
        const lso::localauth::AuthResult login = lso::localauth::login(
            lso::runtime::config().consoleId, enrolled.credentialToken, appVersion);
        if (login.ok) {
            authCode = login.authCode;
        }
    }
    if (authCode.empty()) {
        lso::ps4::log("local auth failed; the game login will fall back to its own ticket flow");
    } else {
        lso::ps4::log("local auth code issued");
    }

    // 2. Patch the game module now that a live endpoint exists.
    const std::vector<lso::ps4::ModuleRange> segments = lso::ps4::findGameModuleSegments();
    if (segments.empty()) {
        lso::ps4::log("game module not found");
        failAt("game module");
        lso::notify::systemMessage(std::string("LSO Plugin failed: game module — see /data/lso/lso.log"));
        return false;
    }

    const bool strictPatterns = descriptor.status == "validated";
    if (!validateDescriptorPatterns(descriptor, segments, strictPatterns)) {
        failAt("pattern validation");
        lso::notify::systemMessage(std::string(
            "LSO Plugin failed: patterns not found in " + appVersion + " — see /data/lso/lso.log"));
        return false;
    }

    bool writable = true;
    for (const lso::ps4::ModuleRange& segment : segments) {
        if (!lso::ps4::makeWritable(segment.base, segment.size)) {
            writable = false;
            break;
        }
    }
    if (!writable) {
        lso::ps4::log("failed to make the game module writable");
        failAt("mprotect");
        lso::notify::systemMessage(std::string("LSO Plugin failed: mprotect — see /data/lso/lso.log"));
        return false;
    }

    // The replacement host must fit the original strings and include the port
    // whenever the server did not bind the preferred one.
    std::string rosHost = "127.0.0.1";
    if (port != static_cast<int>(config.listenPort)) {
        rosHost += ":" + std::to_string(port);
    }

    // Patch every segment: host literals may sit in rodata/data, not only in
    // the first segment. Counts are summed across segments.
    std::size_t hostPatches = 0;
    std::size_t wildcardPatches = 0;
    std::size_t schemePatches = 0;
    std::size_t bytePatches = 0;
    // Marker /data/lso/no_string_patch skips the host/scheme string rewrites
    // (console bisect switch); byte patches stay governed by the descriptor.
    const bool skipStringPatch = lso::ps4::fileExists("/data/lso/no_string_patch");
    lso::ps4::log(std::string("string patching: ") + (skipStringPatch ? "SKIPPED (marker)" : "on"));
    for (const lso::ps4::ModuleRange& segment : segments) {
        if (!skipStringPatch) {
        hostPatches += lso::ps4::applyHostStrings(
            segment.base,
            segment.size,
            descriptor.hostStrings,
            rosHost
        );
        // Catch every remaining standalone *.rockstargames.com hostname
        // (auth/ban/telemetry hosts the descriptor list predates) so all ROS
        // traffic is redirected to the loopback, not just the listed hosts.
        wildcardPatches += lso::ps4::applyRockstarHostStrings(segment.base, segment.size, rosHost);
        schemePatches += lso::ps4::applySchemeStrings(
            segment.base,
            segment.size,
            descriptor.schemeStrings
        );
        }
        bytePatches += lso::ps4::applyBytePatches(
            segment.base,
            segment.size,
            descriptor.patches,
            config.enable60Fps,
            config.enableCompat
        );
    }
    lso::ps4::log("host patches applied: " + std::to_string(hostPatches));
    lso::ps4::log("wildcard host patches applied: " + std::to_string(wildcardPatches));
    lso::ps4::log("scheme patches applied: " + std::to_string(schemePatches));
    lso::ps4::log("byte patches applied: " + std::to_string(bytePatches));

    if (descriptor.certPattern.empty()) {
        // Plain-HTTP redirection makes the certificate store patch optional;
        // it stays a descriptor extension point for TLS builds.
        lso::ps4::log("no certificate pin pattern configured (http mode)");
    }

    if (!authCode.empty()) {
        if (!lso::ps4::installAuthInjectionHook(authCode)) {
            lso::ps4::log("auth injection hook is not configured yet (RE blocked); "
                          "the server auto-issues a local ticket when the game "
                          "presents its issuer id with an empty auth code");
        }
    }

#if defined(__ORBIS__)
    // Late arming (only with the late_hooks marker): as in the original design.
    if (lateHooks) startHookPoller();
#endif

    // Startup health notification: one toast summarizing the checked state.
    std::string health =
        "LSO Plugin active — server 127.0.0.1:" + std::to_string(port) +
        " — DB OK — auth " + (authCode.empty() ? "DEGRADED" : "OK") +
        " — content " + (contentStatsOk && contentTunablesOk ? "OK" : "PARTIAL") +
        " — patches " + std::to_string(hostPatches) + "h/" + std::to_string(wildcardPatches) + "w/" +
        std::to_string(schemePatches) + "s/" + std::to_string(bytePatches) + "b";
    lso::ps4::log("health: " + health);
    lso::notify::systemMessage(health);

    return true;
}

} // namespace

#if defined(__ORBIS__)
// Every PRX must carry the SCE module param section or create-fself cannot
// produce the final SELF. Same three quads the OpenOrbis crtlib and the
// GoldHEN plugin SDK crt emit (size, magic, SDK version — value 0x4508101
// taken from GoldHEN_Plugins_SDK crt/crtprx.c). Not const: the section must
// stay writable so it lands in the single RW load segment.
extern "C" uint64_t kLsoModuleParam[3]
    __attribute__((section(".data.sce_module_param"), used)) = {
        0x18, 0x13C13F4BFULL, 0x4508101ULL,
};

// Metadata globals the GoldHEN/OpenOrbis crt both provide (crtprx.c).
__asm__(
    ".intel_syntax noprefix \n"
    ".align 0x8 \n"
    ".data \n"
    "__dso_handle: \n"
    "	.quad 	0 \n"
    "_sceLibc: \n"
    "	.quad 	0 \n"
    ".att_syntax prefix \n");

// lld synthesizes the init-array bounds from the collected .init_array
// sections; global C++ objects (config strings, mutexes) rely on their
// constructors running before any boot logic touches them.
extern "C" void (*__init_array_start[])(void);
extern "C" void (*__init_array_end[])(void);

static int g_booted = 0;
#endif

#if defined(__ORBIS__)

// GoldHEN plugin-loader convention (GoldHEN_Plugins_Repository
// force_30_fps/source/main.c): module_start must do nothing heavy — the
// loader thread that calls DT_INIT has a small stack and a foreign thread
// environment. Official plugins keep module_start empty and defer all work.
// The embedded runtime (HTTP server, SQLite, patching) needs real stack and
// a normal pthread environment, so it boots on its own 1 MiB detached thread.
void* bootThread(void*) {
    lso::ps4::logRaw("[boot] thread entered");
    // Build marker: bump the letter on every console upload so the log
    // proves which binary actually ran (the PRX size alone does not).
    lso::ps4::logRaw("[boot] build lso-20261220c (legacy callback signature)");

    // Primitive probes, each bracketed by allocation-free markers: if any
    // libc/libc++ primitive is unusable in the game process the log names
    // it exactly and the boot aborts fail-closed without touching the game.
    lso::ps4::logRaw("[probe] malloc");
    {
        void* block = malloc(64);
        if (!block) { lso::ps4::logRaw("[probe] malloc FAILED — aborting"); return nullptr; }
        free(block);
    }
    lso::ps4::logRaw("[probe] new/delete");
    {
        auto* value = new int(5);
        delete value;
    }
    lso::ps4::logRaw("[probe] string");
    {
        std::string text(40, 'x');
        if (text.size() != 40) { lso::ps4::logRaw("[probe] string FAILED — aborting"); return nullptr; }
    }
    lso::ps4::logRaw("[probe] concat");
    {
        std::string a = "readFile: opening ";
        std::string b = a + "/data/lso/lso.ini";
        lso::ps4::logTag("[probe] concat len", static_cast<long>(b.size()));
    }
    lso::ps4::logRaw("[probe] vector");
    {
        std::vector<int> values;
        for (int index = 0; index < 100; ++index) values.push_back(index);
        if (values.size() != 100) { lso::ps4::logRaw("[probe] vector FAILED — aborting"); return nullptr; }
    }
    lso::ps4::logRaw("[probe] primitives ok — starting runtime");

    // Fail-closed, never crash the host game: any exception that escapes a
    // boot step (std::string/vector allocation, JSON parsing, sqlite wrapper)
    // must not reach the pthread entry point, where it becomes
    // std::terminate => abort => game crash. Catch everything and log it.
    bool initialized = false;
    try {
        initialized = initializePlugin();
    } catch (const std::exception& error) {
        lso::ps4::log(std::string("[boot] unhandled exception: ") + error.what());
        lso::notify::systemMessage("LSO Plugin failed: exception — see /data/lso/boot.log");
    } catch (...) {
        lso::ps4::logRaw("[boot] unhandled exception (unknown type)");
        lso::notify::systemMessage("LSO Plugin failed: exception — see /data/lso/boot.log");
    }
    lso::ps4::logRaw(initialized ? "[boot] complete" : "[boot] failed closed");
    return nullptr;
}

#endif

extern "C" int module_start(std::size_t argc, const void* argv) {
    (void)argc;
    (void)argv;

#if defined(__ORBIS__)
    // The loader may reach us through both DT_INIT and the exported symbol;
    // boot exactly once.
    if (g_booted) return 0;
    g_booted = 1;

    for (void (**ctor)(void) = __init_array_start; ctor != __init_array_end; ++ctor) {
        (*ctor)();
    }

    lso::ps4::logRaw("LSOPlugin module_start");

    pthread_attr_t attributes;
    pthread_attr_init(&attributes);
    pthread_attr_setstacksize(&attributes, 1024 * 1024);
    pthread_t thread = 0;
    const int rc = pthread_create(&thread, &attributes, bootThread, nullptr);
    if (rc == 0) {
        pthread_detach(thread);
        lso::ps4::logRaw("[boot] thread spawned");
    } else {
        lso::ps4::logTag("[boot] pthread_create failed", rc);
    }
    return 0;
#endif

    lso::ps4::log("LSOPlugin module_start");
    const bool initialized = initializePlugin();
    lso::ps4::log(initialized ? "LSOPlugin initialized" : "LSOPlugin failed closed");
    return 0;
}

extern "C" int module_stop(std::size_t argc, const void* argv) {
    (void)argc;
    (void)argv;
    lso::ps4::log("LSOPlugin module_stop");
#if defined(__ORBIS__)
    g_booted = 0;
    if (g_server) {
        g_server->stop();
        g_server = nullptr;
    }
#endif
    return 0;
}

#if defined(__ORBIS__)
// GoldHEN_Plugins_SDK crt/crtprx.c pattern: SPRX modules are started through
// DT_INIT/DT_FINI, which the linker wires up from these exact symbol names.
extern "C" int _init(std::size_t argc, const void* argv) {
    return module_start(argc, argv);
}

extern "C" int _fini(std::size_t argc, const void* argv) {
    return module_stop(argc, argv);
}
#endif

#if !defined(__ORBIS__)
int main() {
    initializePlugin();
    return 0;
}
#endif