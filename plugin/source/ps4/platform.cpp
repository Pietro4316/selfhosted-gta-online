#include "lso/ps4.hpp"

#include <atomic>
#include <cstring>

#if defined(__ORBIS__)
#include <orbis/libkernel.h>
#include <orbis/SystemService.h>
#else
#include <cstdio>
#include <fstream>
#include <iterator>
#endif

namespace lso::ps4 {

namespace {
// The port the embedded server bound; read by the network hooks on every
// intercepted connect/URL to rewrite ROS destinations. Defaults to the
// preferred port until module_start publishes the real one.
std::atomic<int> g_localServerPort{80};
// Set once the networking modules were found and the hooks installed, so
// the boot poller and the first-connection trigger share one arming.
std::atomic<int> g_hooksArmed{0};
// Set once libSceNpManager was found and the NP status hooks installed.
// Tracked separately: the game loads the NP stack later than libSceHttp,
// and arming is only complete when both layers are in.
std::atomic<int> g_npArmed{0};
// libSceNpAuth is loaded after libSceNpManager; its hooks are installed in a
// separate stage so arming early does not miss them.
std::atomic<int> g_authArmed{0};
// The verbose inventory runs once; later armHooks(true) calls (every HTTP
// connection) downgrade to quiet so they cannot spam the boot log while
// the NP module is still loading.
std::atomic<int> g_verboseInventoried{0};
} // namespace

void setLocalServerPort(int port) {
    if (port > 0 && port <= 65535) g_localServerPort.store(port);
}

int localServerPort() {
    return g_localServerPort.load();
}

#if defined(__ORBIS__)

bool readFile(const std::string& path, std::vector<uint8_t>& out) {
    // Boot-path diagnostics: the loader thread runs with limited stack and
    // this was the first code to touch sceKernelRead, so every step is
    // logged and the scratch buffer is static (no 4 KiB stack frame).
    out.clear();
    log("readFile: opening " + path);
    const int fd = sceKernelOpen(path.c_str(), 0x0000, 0);
    if (fd < 0) {
        // libkernel returns the negated errno directly (e.g. -2 ENOENT,
        // -13 EACCES) — the single most useful boot diagnostic.
        log("readFile: open failed");
        logTag("readFile: open errno", fd);
        return false;
    }

    static uint8_t buffer[4096];
    while (true) {
        const std::size_t got = sceKernelRead(fd, buffer, sizeof(buffer));
        log("readFile: read " + std::to_string(static_cast<long long>(got)) + " bytes");
        if (static_cast<std::int64_t>(got) <= 0) break;
        out.insert(out.end(), buffer, buffer + got);
    }
    sceKernelClose(fd);
    return true;
}

bool writeFile(const std::string& path, const uint8_t* data, std::size_t size) {
    // O_RDWR | O_CREAT | O_TRUNC — without O_TRUNC shorter writes left stale
    // tail bytes from the previous content.
    const int fd = sceKernelOpen(path.c_str(), 0x0002 | 0x0200 | 0x0400, 0666);
    if (fd < 0) return false;
    const int written = sceKernelWrite(fd, data, size);
    sceKernelClose(fd);
    return written == static_cast<int>(size);
}

bool fileExists(const std::string& path) {
    const int fd = sceKernelOpen(path.c_str(), 0x0000, 0);
    if (fd >= 0) {
        sceKernelClose(fd);
        return true;
    }
    log("fileExists: open failed for " + path);
    logTag("fileExists: open errno", fd);
    return false;
}

bool makeWritable(void* address, std::size_t size) {
    return sceKernelMprotect(address, size, 0x7) == 0;
}

std::vector<ModuleRange> findGameModuleSegments() {
    OrbisKernelModule handles[256] = {};
    std::size_t count = 0;
    if (sceKernelGetModuleList(handles, 256, &count) < 0) return {};

    for (std::size_t index = 0; index < count && index < 256; ++index) {
        OrbisKernelModuleInfo info{};
        info.size = sizeof(info);
        if (sceKernelGetModuleInfo(handles[index], &info) < 0) continue;
        if (std::strstr(info.name, "eboot") == nullptr) continue;

        lso::ps4::log(std::string("game module: ") + info.name +
                      " segments=" + std::to_string(info.segmentCount));
        std::vector<ModuleRange> segments;
        for (std::uint32_t s = 0; s < info.segmentCount && s < 4; ++s) {
            if (!info.segmentInfo[s].address || info.segmentInfo[s].size == 0) continue;
            logTag("  seg base", static_cast<long>(reinterpret_cast<std::uintptr_t>(info.segmentInfo[s].address)));
            logTag("  seg size", static_cast<long>(info.segmentInfo[s].size));
            logTag("  seg prot", static_cast<long>(info.segmentInfo[s].prot));
            segments.push_back({static_cast<uint8_t*>(info.segmentInfo[s].address),
                                static_cast<std::size_t>(info.segmentInfo[s].size)});
        }
        return segments;
    }

    return {};
}

bool armHooks(bool verbose) {
    if (g_hooksArmed.load() != 0 && g_npArmed.load() != 0 && g_authArmed.load() != 0) return true;
    // Console bisect switches (marker files, read once): each one disables a
    // whole family of hooks so a crash can be pinned down without rebuilding.
    static bool switchesRead = false;
    static bool skipHttp = false;
    static bool skipNp = false;
    static bool skipUser = false;
    static int authWaitPasses = 0;
    if (!switchesRead) {
        switchesRead = true;
        skipHttp = fileExists("/data/lso/no_http_hooks");
        skipNp = fileExists("/data/lso/no_np_hooks");
        skipUser = fileExists("/data/lso/no_user_hooks");
        lso::ps4::log(std::string("hook switches: no_http_hooks=") + (skipHttp ? "on" : "off") +
                      " no_np_hooks=" + (skipNp ? "on" : "off") +
                      " no_user_hooks=" + (skipUser ? "on" : "off"));
    }
    if (verbose && g_verboseInventoried.exchange(1) != 0) verbose = false;
    // Shadow the namespace logger so the boot poller can retry quietly
    // while the game's networking modules are still loading; only the
    // first-connection trigger (verbose) narrates the full inventory.
    auto log = [verbose](const std::string& message) {
        if (verbose) lso::ps4::log(message);
    };
    auto logTag = [verbose](const char* tag, long value) {
        if (verbose) lso::ps4::logTag(tag, value);
    };

    OrbisKernelModule handles[256] = {};
    std::size_t count = 0;
    if (sceKernelGetModuleList(handles, 256, &count) < 0) {
        log("modules: list unavailable");
        return false;
    }
    log("modules: " + std::to_string(count) + " loaded");

    int32_t httpHandle = -1;
    int32_t netHandle = -1;
    int32_t libcHandle = -1;
    int32_t kernelHandle = -1;
    // Every loaded NP-family module (Manager, ManagerForToolkit, Auth...):
    // the game may resolve its NP symbols from any of them, so dlsym tries
    // each handle until one answers. UserService is tracked separately.
    int32_t npHandles[12] = {-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1};
    char npModuleNames[12][64] = {};
    int npModuleCount = 0;
    bool haveNpManager = false;
    bool haveNpAuth = false;
    int32_t userServiceHandle = -1;
    for (std::size_t index = 0; index < count && index < 256; ++index) {
        OrbisKernelModuleInfo info{};
        info.size = sizeof(info);
        if (sceKernelGetModuleInfo(handles[index], &info) < 0) continue;

        const bool interesting = std::strstr(info.name, "eboot") != nullptr ||
                                 std::strstr(info.name, "libSceHttp") != nullptr ||
                                 std::strstr(info.name, "libSceNet") != nullptr ||
                                 std::strstr(info.name, "libSceSsl") != nullptr ||
                                 std::strstr(info.name, "libSceSysmodule") != nullptr ||
                                 std::strstr(info.name, "NpManager") != nullptr;
        if (interesting) {
            log(std::string("module: ") + info.name + " segs=" + std::to_string(info.segmentCount));
            for (std::uint32_t s = 0; s < info.segmentCount && s < 4; ++s) {
                if (!info.segmentInfo[s].address || info.segmentInfo[s].size == 0) continue;
                logTag((std::string("  ") + info.name + " seg addr").c_str(),
                       static_cast<long>(reinterpret_cast<std::uintptr_t>(info.segmentInfo[s].address)));
                logTag("  seg size", static_cast<long>(info.segmentInfo[s].size));
            }
        }
        if (httpHandle < 0 && std::strstr(info.name, "libSceHttp") != nullptr) {
            httpHandle = handles[index];
        }
        if (netHandle < 0 && std::strstr(info.name, "libSceNet.") != nullptr) {
            netHandle = handles[index];
        }
        if (libcHandle < 0 && std::strstr(info.name, "libSceLibcInternal") != nullptr) {
            libcHandle = handles[index];
        }
        if (kernelHandle < 0 && std::strstr(info.name, "libkernel") != nullptr) {
            kernelHandle = handles[index];
        }
        if (std::strstr(info.name, "NpManager") != nullptr) haveNpManager = true;
        if (std::strstr(info.name, "NpAuth") != nullptr) haveNpAuth = true;
        if (std::strstr(info.name, "Np") != nullptr && npModuleCount < 12) {
            npHandles[npModuleCount] = handles[index];
            std::strncpy(npModuleNames[npModuleCount], info.name, 63);
            ++npModuleCount;
        }
        if (userServiceHandle < 0 && std::strstr(info.name, "UserService") != nullptr) {
            userServiceHandle = handles[index];
        }
    }

    if (httpHandle < 0) {
        log("libSceHttp: not loaded yet");
        return false;
    }
    // Resolve the exports the inline-hook layer will need. Real addresses prove
    // both that dlsym works from the plugin and what to hook for HTTP identity.
    static const char* const kHttpSymbols[] = {
        "sceHttpCreateTemplate",
        "sceHttpCreateConnectionWithURL",
        "sceHttpCreateRequestWithURL",
        "sceHttpAddRequestHeader",
        "sceHttpSendRequest",
        "sceHttpReadData",
        "sceHttpGetStatusCode",
        "sceHttpGetResponseContentLength",
        "sceHttpDeleteRequest",
    };
    void* createRequestWithUrl = nullptr;
    void* createConnectionWithUrl = nullptr;
    for (const char* symbol : kHttpSymbols) {
        void* address = nullptr;
        const int rc = sceKernelDlsym(httpHandle, symbol, &address);
        if (rc == 0 && address) {
            logTag((std::string("http ") + symbol).c_str(),
                   static_cast<long>(reinterpret_cast<std::uintptr_t>(address)));
            if (std::strcmp(symbol, "sceHttpCreateRequestWithURL") == 0) createRequestWithUrl = address;
            if (std::strcmp(symbol, "sceHttpCreateConnectionWithURL") == 0) createConnectionWithUrl = address;
        } else {
            log(std::string("dlsym failed ") + symbol + " rc=" + std::to_string(rc));
        }
    }

    // Arm the P1 HTTP interception so every real request URL is logged.
    if (!skipHttp) installHttpHooks(createRequestWithUrl, createConnectionWithUrl);

    // The game's own ROS/download stack bypasses libSceHttp; resolve the
    // host/path HTTP variants and the network resolver, then arm the net hooks
    // (DNS view + *.rockstargames.com redirect to the loopback).
    void* httpCreateConnection = nullptr;
    void* httpCreateRequest = nullptr;
    if (httpHandle >= 0) {
        sceKernelDlsym(httpHandle, "sceHttpCreateConnection", &httpCreateConnection);
        sceKernelDlsym(httpHandle, "sceHttpCreateRequest", &httpCreateRequest);
        if (httpCreateConnection) {
            logTag("http sceHttpCreateConnection",
                   static_cast<long>(reinterpret_cast<std::uintptr_t>(httpCreateConnection)));
        }
        if (httpCreateRequest) {
            logTag("http sceHttpCreateRequest",
                   static_cast<long>(reinterpret_cast<std::uintptr_t>(httpCreateRequest)));
        }
    }
    void* resolverNtoa = nullptr;
    void* resolverMulti = nullptr;
    void* netConnect = nullptr;
    if (netHandle >= 0) {
        const int rc = sceKernelDlsym(netHandle, "sceNetResolverStartNtoa", &resolverNtoa);
        if (rc == 0 && resolverNtoa) {
            logTag("net sceNetResolverStartNtoa",
                   static_cast<long>(reinterpret_cast<std::uintptr_t>(resolverNtoa)));
        } else {
            log("dlsym failed sceNetResolverStartNtoa rc=" + std::to_string(rc));
        }
        const int rcMulti = sceKernelDlsym(netHandle, "sceNetResolverStartNtoaMultipleRecords", &resolverMulti);
        if (rcMulti == 0 && resolverMulti) {
            logTag("net sceNetResolverStartNtoaMultipleRecords",
                   static_cast<long>(reinterpret_cast<std::uintptr_t>(resolverMulti)));
        } else {
            log("dlsym failed sceNetResolverStartNtoaMultipleRecords rc=" + std::to_string(rcMulti));
        }
        const int rcConnect = sceKernelDlsym(netHandle, "sceNetConnect", &netConnect);
        if (rcConnect == 0 && netConnect) {
            logTag("net sceNetConnect",
                   static_cast<long>(reinterpret_cast<std::uintptr_t>(netConnect)));
        } else {
            log("dlsym failed sceNetConnect rc=" + std::to_string(rcConnect));
        }
    } else {
        log("libSceNet: not loaded");
    }
    if (!skipHttp) {
        installNetHooks(resolverNtoa, httpCreateConnection, httpCreateRequest);
        installSocketHooks(resolverMulti, netConnect);
    }

    // The game's own HTTP transport calls libc send/connect directly.
    void* libcSend = nullptr;
    void* libcConnect = nullptr;
    if (libcHandle >= 0) {
        sceKernelDlsym(libcHandle, "send", &libcSend);
        sceKernelDlsym(libcHandle, "connect", &libcConnect);
    }
    if (!libcSend && kernelHandle >= 0) sceKernelDlsym(kernelHandle, "send", &libcSend);
    if (!libcConnect && kernelHandle >= 0) sceKernelDlsym(kernelHandle, "connect", &libcConnect);
    logTag("libc send", static_cast<long>(reinterpret_cast<std::uintptr_t>(libcSend)));
    logTag("libc connect", static_cast<long>(reinterpret_cast<std::uintptr_t>(libcConnect)));
    if (!skipHttp) installRawNetHooks(libcSend, libcConnect);
    g_hooksArmed.store(1);

    // NP status gates: the game consults the NP stack for sign-in state,
    // reachability, Plus entitlement and the authorization code the ROS
    // ticket needs before the online flow. Its symbols may live in any
    // loaded NP module (Manager / ManagerForToolkit / Auth), so resolve
    // across all of them and arm the forcing hooks (hooks.cpp). Resolution
    // lines bypass the verbose gate on purpose: they are one-time evidence
    // of which module actually served each export.
    // Wait for libSceNpManager itself: arming early must not conclude on a
    // pass where only libSceNpCommon is loaded.
    if (haveNpManager && g_npArmed.load() == 0) {
        for (int m = 0; m < npModuleCount; ++m) {
            lso::ps4::log(std::string("np module: ") + npModuleNames[m]);
        }
        if (userServiceHandle >= 0) {
            lso::ps4::log("np module: libSceUserService");
        }

        auto resolveNp = [&](const char* symbol) -> void* {
            void* addr = nullptr;
            for (int m = 0; m < npModuleCount; ++m) {
                if (sceKernelDlsym(npHandles[m], symbol, &addr) == 0 && addr) {
                    lso::ps4::log(std::string("np resolved ") + symbol + " from " +
                                  npModuleNames[m]);
                    return addr;
                }
            }
            lso::ps4::log(std::string("np unresolved ") + symbol);
            return nullptr;
        };

        static const char* const kNpSymbols[] = {
            "sceNpGetState",
            "sceNpGetNpReachabilityState",
            "sceNpHasSignedUp",
            "sceNpCheckPlus",
            "sceNpPollAsync",
            "sceNpWaitAsync",
            "sceNpGetAccountIdA",
            "sceNpGetOnlineId",
            "sceNpManagerIntGetSigninState",
            "sceNpCheckNpAvailabilityA",
            "sceNpManagerIntGetPlusMemberTypeNB",
        };
        void* npAddr[11] = {};
        for (int i = 0; i < 11; ++i) npAddr[i] = resolveNp(kNpSymbols[i]);
        if (!skipNp) {
            installNpHooks(npAddr[0], npAddr[1], npAddr[2], npAddr[3], npAddr[4], npAddr[5],
                           npAddr[6], npAddr[7], npAddr[8], npAddr[9], npAddr[10]);
        }

        // Callback registration/delivery + remaining sync/async gates.
        static const char* const kNpCallbackSymbols[] = {
            "sceNpRegisterStateCallback",
            "sceNpRegisterStateCallbackA",
            "sceNpRegisterStateCallbackForToolkit",
            "sceNpUnregisterStateCallback",
            "sceNpUnregisterStateCallbackA",
            "sceNpUnregisterStateCallbackForToolkit",
            "sceNpRegisterNpReachabilityStateCallback",
            "sceNpUnregisterNpReachabilityStateCallback",
            "sceNpCheckCallback",
            "sceNpCheckCallbackForLib",
            "sceNpIsPlusMember",
            "sceNpGetNpId",
            "sceNpCheckNpReachability",
        };
        void* npCbAddr[13] = {};
        for (int i = 0; i < 13; ++i) npCbAddr[i] = resolveNp(kNpCallbackSymbols[i]);
        if (!skipNp) {
            installNpCallbackHooks(npCbAddr[0], npCbAddr[1], npCbAddr[2], npCbAddr[3], npCbAddr[4],
                                   npCbAddr[5], npCbAddr[6], npCbAddr[7], npCbAddr[8], npCbAddr[9],
                                   npCbAddr[10], npCbAddr[11], npCbAddr[12]);
        }

        // UserService sign-in state (separate module).
        if (userServiceHandle >= 0) {
            auto resolveUser = [&](const char* symbol) -> void* {
                void* addr = nullptr;
                if (sceKernelDlsym(userServiceHandle, symbol, &addr) == 0 && addr) {
                    lso::ps4::log(std::string("user resolved ") + symbol);
                    return addr;
                }
                lso::ps4::log(std::string("user unresolved ") + symbol);
                return nullptr;
            };
            void* userAddr[4] = {resolveUser("sceUserServiceGetEvent"),
                                 resolveUser("sceUserServiceGetSigninState"),
                                 resolveUser("sceUserServiceIsLoggedIn"),
                                 resolveUser("sceUserServiceGetNpAccountId")};
            if (!skipUser) installUserServiceHooks(userAddr[0], userAddr[1], userAddr[2], userAddr[3]);
        }
        g_npArmed.store(1);
    } else if (!haveNpManager) {
        log("NpManager: not loaded yet");
    }

    // NP authorization codes: libSceNpAuth loads later than libSceNpManager,
    // so it is armed in its own stage, as soon as the module appears.
    if (g_npArmed.load() != 0 && g_authArmed.load() == 0 && !haveNpAuth && skipNp) {
        g_authArmed.store(1);
    } else if (g_npArmed.load() != 0 && g_authArmed.load() == 0 && !haveNpAuth &&
               ++authWaitPasses > 400) {
        // ~20 s without libSceNpAuth: this build of the game does not use it.
        lso::ps4::log("np auth module never appeared; continuing without NpAuth hooks");
        g_authArmed.store(1);
    }
    if (g_npArmed.load() != 0 && g_authArmed.load() == 0 && haveNpAuth) {
        auto resolveAuth = [&](const char* symbol) -> void* {
            void* addr = nullptr;
            for (int m = 0; m < npModuleCount; ++m) {
                if (sceKernelDlsym(npHandles[m], symbol, &addr) == 0 && addr) {
                    lso::ps4::log(std::string("np resolved ") + symbol + " from " +
                                  npModuleNames[m]);
                    return addr;
                }
            }
            lso::ps4::log(std::string("np unresolved ") + symbol);
            return nullptr;
        };
        if (!skipNp) installNpAuthHooks(resolveAuth("sceNpAuthCreateRequest"),
                           resolveAuth("sceNpAuthCreateAsyncRequest"),
                           resolveAuth("sceNpAuthGetAuthorizationCode"),
                           resolveAuth("sceNpAuthGetAuthorizationCodeA"),
                           resolveAuth("sceNpAuthGetAuthorizationCodeV3"),
                           resolveAuth("sceNpAuthGetIdToken"),
                           resolveAuth("sceNpAuthGetIdTokenA"),
                           resolveAuth("sceNpAuthGetIdTokenV3"),
                           resolveAuth("sceNpAuthPollAsync"),
                           resolveAuth("sceNpAuthWaitAsync"));
        g_authArmed.store(1);
    }

    // Armed only when every layer is in; the boot poller keeps retrying
    // (quietly, installs are once-only) until the NP stack and NpAuth appear.
    return g_npArmed.load() != 0 && g_authArmed.load() != 0;
}

void logModuleInventory() {
    (void)armHooks(true);
}

std::string consoleId() {
    const std::string path = "/data/lso/console.txt";
    std::vector<uint8_t> data;
    if (!readFile(path, data)) return "";
    std::string value(data.begin(), data.end());
    while (!value.empty() && (value.back() == '\n' || value.back() == '\r' || value.back() == ' ')) {
        value.pop_back();
    }
    return value;
}

#else

bool readFile(const std::string& path, std::vector<uint8_t>& out) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) return false;
    out.assign(std::istreambuf_iterator<char>(stream), std::istreambuf_iterator<char>());
    return true;
}

bool writeFile(const std::string& path, const uint8_t* data, std::size_t size) {
    std::ofstream stream(path, std::ios::binary);
    if (!stream) return false;
    stream.write(reinterpret_cast<const char*>(data), static_cast<std::streamsize>(size));
    return stream.good();
}

bool fileExists(const std::string& path) {
    FILE* probe = std::fopen(path.c_str(), "rb");
    if (!probe) return false;
    std::fclose(probe);
    return true;
}

bool makeWritable(void*, std::size_t) {
    return true;
}

std::vector<ModuleRange> findGameModuleSegments() {
    return {};
}

bool armHooks(bool) {
    // Host builds have no ORBIS module list; no hooks exist to arm.
    return false;
}

void logModuleInventory() {
    // Host builds have no ORBIS module list; nothing to inventory.
}

std::string consoleId() {
    return "";
}

#endif

std::string readTextFile(const std::string& path) {
    std::vector<uint8_t> data;
    if (!readFile(path, data)) return "";
    return std::string(data.begin(), data.end());
}

} // namespace lso::ps4