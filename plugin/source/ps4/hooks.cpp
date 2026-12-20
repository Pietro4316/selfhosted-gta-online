// Inline detour engine + HTTP interception hooks (P1).
//
// The official LosSantosOnlinePlugin hooks libSceHttp with trampolines and
// injects an identity header; this is the local equivalent foundation. The
// detour is installed only when the target's prologue matches an exact, known
// instruction form; anything unrecognised is refused (fail-closed) and the raw
// bytes are logged, so the engine can never silently corrupt a function.

#include "lso/ps4.hpp"
#include "lso/patch.hpp"

#if defined(__ORBIS__)

#include <orbis/libkernel.h>

#include <cstdint>
#include <cstring>
#include <map>
#include <string>

namespace lso::ps4 {

namespace {

// One executable trampoline page shared by the installed hooks. The trampoline
// replays the stolen prologue bytes then jumps back into the original body.
alignas(4096) uint8_t g_trampolinePage[4096] = {};
std::size_t g_trampolineCursor = 0;

// Signatures follow the OpenOrbis SDK headers exactly (orbis/Http.h):
//   sceHttpCreateConnectionWithURL(int templateId, const char* url, bool isKeepalive)
//   sceHttpCreateRequestWithURL(int connId, int method, const char* url,
//                               unsigned long long contentLength)
// The keepalive parameter was previously missing from the connection hook —
// the trampoline then received whatever the hook left in the third argument
// register.
using CreateRequestWithUrlFn = int (*)(int connId, int method, const char* url, unsigned long long contentLength);
using CreateConnectionWithUrlFn = int (*)(int templateId, const char* url, bool isKeepalive);

CreateRequestWithUrlFn g_trampolineCreateRequest = nullptr;
CreateConnectionWithUrlFn g_trampolineCreateConnection = nullptr;

// Exact-form prologue instruction length, or 0 when the encoding is not one we
// have proven. Only canonical, non-control-flow prologue forms are accepted;
// anything else stops the steal (the 5-byte rel32 detour fallback in
// installDetour then needs only >= 5 safe bytes).
std::size_t prologueInsnLength(const uint8_t* p) {
    if (p[0] == 0xF3 && p[1] == 0x0F && p[2] == 0x1E && p[3] == 0xFA) return 4; // endbr64
    if (p[0] >= 0x50 && p[0] <= 0x57) return 1;                                  // push r64
    if (p[0] == 0x41 && p[1] >= 0x50 && p[1] <= 0x57) return 2;                  // push r8-r15
    if (p[0] == 0x48 && p[1] == 0x89 && p[2] == 0xE5) return 3;                  // mov rbp,rsp
    if (p[0] == 0x48 && p[1] == 0x83 && p[2] == 0xEC) return 4;                  // sub rsp,imm8
    if (p[0] == 0x48 && p[1] == 0x81 && p[2] == 0xEC) return 7;                  // sub rsp,imm32
    if (p[0] == 0x48 && p[1] == 0x89 && (p[2] == 0x5C || p[2] == 0x6C) && p[3] == 0x24) return 5; // mov [rsp+i],rbx/rbp
    if (p[0] == 0x48 && p[1] == 0x89 && (p[2] == 0x74 || p[2] == 0x7C) && p[3] == 0x24) return 5; // mov [rsp+i],rsi/rdi
    if (p[0] == 0x4C && p[1] == 0x89 && p[2] >= 0x64 && p[2] <= 0x7C && p[3] == 0x24) return 5;   // mov [rsp+i],r8-r15
    if (p[0] == 0x48 && p[1] == 0x8B && p[2] == 0xC4) return 3;                  // mov rax,rsp
    if (p[0] == 0x48 && p[1] == 0x8B && (p[2] == 0x5C || p[2] == 0x6C || p[2] == 0x74 || p[2] == 0x7C) && p[3] == 0x24) return 5; // mov r64,[rsp+i]
    // Register-register moves (any REX.W prefix, mod=11): mov r64/r32, r64/r32.
    // Seen in libSceNpManager/libSceNet prologues (mov r15,rsi / mov rbx,rdi).
    if (p[0] >= 0x48 && p[0] <= 0x4F && p[1] == 0x89 && (p[2] & 0xC0) == 0xC0) return 3;
    if (p[0] == 0x89 && (p[1] & 0xC0) == 0xC0) return 2;
    if (p[0] == 0x8B && (p[1] & 0xC0) == 0xC0) return 2;
    // RIP-relative lea/mov (mod=00, rm=101): 7 bytes with disp32.
    if (p[0] >= 0x48 && p[0] <= 0x4F && p[1] == 0x8D && (p[2] & 0xC7) == 0x05) return 7;
    if (p[0] >= 0x48 && p[0] <= 0x4F && p[1] == 0x8B && (p[2] & 0xC7) == 0x05) return 7;
    // Stack alignment / adjustment.
    if (p[0] == 0x48 && p[1] == 0x83 && p[2] == 0xE4) return 4; // and rsp,imm8
    if (p[0] == 0x48 && p[1] == 0x83 && p[2] == 0xC4) return 4; // add rsp,imm8
    // mov reg,imm32 (with and without REX.B).
    if (p[0] >= 0xB8 && p[0] <= 0xBF) return 5;
    if (p[0] == 0x41 && p[1] >= 0xB8 && p[1] <= 0xBF) return 6;
    // xor r32,r32 zeroing (thunk prefixes and prologue forms).
    if (p[0] >= 0x44 && p[0] <= 0x47 && p[1] == 0x31 && (p[2] & 0xC0) == 0xC0) return 3;
    if (p[0] == 0x31 && (p[1] & 0xC0) == 0xC0) return 2;
    // mov r64/r32, imm32 (syscall stubs start this way: mov rax, __NR).
    if (p[0] >= 0x48 && p[0] <= 0x4F && p[1] == 0xC7 && (p[2] & 0xF8) == 0xC0) return 7;
    if (p[0] == 0xC7 && (p[1] & 0xF8) == 0xC0) return 6;
    return 0;
}

std::string hexBytes(const uint8_t* p, std::size_t n) {
    static const char digits[] = "0123456789abcdef";
    std::string out;
    out.reserve(n * 2);
    for (std::size_t i = 0; i < n; ++i) {
        out.push_back(digits[p[i] >> 4]);
        out.push_back(digits[p[i] & 0x0F]);
    }
    return out;
}

// Installs an absolute jmp detour. Returns the trampoline (callable copy of the
// original) or nullptr when the prologue is not a proven-safe form.
void* installDetour(void* target, void* hook, const char* name) {
    auto* code = static_cast<uint8_t*>(target);
    // Follow import thunks (jmp rel32 / jmp qword [rip+disp]) to the real body;
    // lib* exports are frequently 5-byte jump stubs padded with NOPs. Some
    // thunks zero argument registers first (xor r8d,r8d / xor r9d,r9d before
    // the jmp, e.g. libc send) — skip only those inert zeroings (reg==rm),
    // never pushes or anything with side effects.
    for (int hop = 0; hop < 8; ++hop) {
        if (code[0] == 0xE9) {
            std::int32_t rel = 0;
            std::memcpy(&rel, code + 1, 4);
            code = code + 5 + rel;
        } else if (code[0] == 0xFF && code[1] == 0x25) {
            std::int32_t disp = 0;
            std::memcpy(&disp, code + 2, 4);
            void* next = nullptr;
            std::memcpy(&next, code + 6 + disp, 8);
            if (!next) break;
            code = static_cast<uint8_t*>(next);
        } else if (code[0] >= 0x44 && code[0] <= 0x47 && code[1] == 0x31 &&
                   (code[2] & 0xC0) == 0xC0 && ((code[2] >> 3) & 7) == (code[2] & 7)) {
            code += 3; // xor r8d-r15d, same reg (inert thunk prefix)
        } else if (code[0] == 0x31 && (code[1] & 0xC0) == 0xC0 &&
                   ((code[1] >> 3) & 7) == (code[1] & 7)) {
            code += 2; // xor eax/ecx/edx, same reg
        } else {
            break;
        }
    }

    std::size_t stolen = 0;
    bool absolute = false;
    while (stolen < 24) {
        const std::size_t length = prologueInsnLength(code + stolen);
        if (length == 0) break; // unsafe/control-flow next: stop with what we have
        stolen += length;
        if (stolen >= 14) { absolute = true; break; }
    }

    // Short-detour fallback: some exports reach a call/jump before 14 safe
    // bytes (e.g. sceNpCheckCallback) — a 5-byte jmp rel32 still works when
    // the hook address is in int32 range of the target (same process map).
    bool rel32Mode = false;
    std::int32_t rel32 = 0;
    if (!absolute && stolen >= 5) {
        const std::int64_t diff =
            static_cast<std::int64_t>(reinterpret_cast<std::uintptr_t>(hook)) -
            static_cast<std::int64_t>(reinterpret_cast<std::uintptr_t>(code) + 5);
        if (diff >= INT32_MIN && diff <= INT32_MAX) {
            rel32Mode = true;
            rel32 = static_cast<std::int32_t>(diff);
        } else {
            log(std::string("hook refused (rel32 out of range) ") + name);
            return nullptr;
        }
    }
    if ((!absolute && !rel32Mode) || stolen + 14 > 64 ||
        g_trampolineCursor + 64 > sizeof(g_trampolinePage)) {
        log(std::string("hook refused (unknown/short prologue) ") + name +
            " bytes=" + hexBytes(code, 24));
        return nullptr;
    }

    // Build the trampoline: stolen bytes + absolute jmp back to target+stolen.
    uint8_t* trampoline = g_trampolinePage + g_trampolineCursor;
    std::memcpy(trampoline, code, stolen);
    trampoline[stolen + 0] = 0xFF;
    trampoline[stolen + 1] = 0x25;
    trampoline[stolen + 2] = 0x00;
    trampoline[stolen + 3] = 0x00;
    trampoline[stolen + 4] = 0x00;
    trampoline[stolen + 5] = 0x00;
    const std::uint64_t backAddress = reinterpret_cast<std::uint64_t>(code + stolen);
    std::memcpy(trampoline + stolen + 6, &backAddress, 8);

    // The stolen bytes now run from the trampoline, not from the original
    // address: RIP-relative operands (lea/mov reg,[rip+disp32]) must be
    // re-based or they would address the wrong memory. Refuse the hook, before
    // the target is touched, if the new displacement does not fit in 32 bits.
    for (std::size_t offset = 0; offset < stolen;) {
        const uint8_t* insn = code + offset;
        const std::size_t length = prologueInsnLength(insn);
        if (length == 0) break;
        const bool ripRelative = insn[0] >= 0x48 && insn[0] <= 0x4F &&
                                 (insn[1] == 0x8D || insn[1] == 0x8B) && (insn[2] & 0xC7) == 0x05;
        if (ripRelative) {
            std::int32_t disp = 0;
            std::memcpy(&disp, insn + 3, 4);
            const std::int64_t absoluteTarget =
                static_cast<std::int64_t>(reinterpret_cast<std::intptr_t>(insn)) + 7 + disp;
            const std::int64_t newDisp =
                absoluteTarget -
                (static_cast<std::int64_t>(reinterpret_cast<std::intptr_t>(trampoline + offset)) + 7);
            if (newDisp < INT32_MIN || newDisp > INT32_MAX) {
                log(std::string("hook refused (rip-relative out of range) ") + name);
                return nullptr;
            }
            const std::int32_t fixed = static_cast<std::int32_t>(newDisp);
            std::memcpy(trampoline + offset + 3, &fixed, 4);
            log(std::string("hook relocated rip-relative operand ") + name);
        }
        offset += length;
    }

    // Make the trampoline page executable, and the target's page writable+
    // executable. mprotect requires page-aligned addresses.
    if (sceKernelMprotect(g_trampolinePage, sizeof(g_trampolinePage), 0x7) != 0) {
        log(std::string("hook refused (trampoline mprotect) ") + name);
        return nullptr;
    }
    const std::uintptr_t pageStart = reinterpret_cast<std::uintptr_t>(code) & ~static_cast<std::uintptr_t>(0xFFF);
    if (sceKernelMprotect(reinterpret_cast<void*>(pageStart), 0x2000, 0x7) != 0) {
        log(std::string("hook refused (target mprotect) ") + name);
        return nullptr;
    }

    // Overwrite the prologue: absolute `jmp qword ptr [rip+0] ; .quad hook`
    // (14 bytes), or the short `jmp rel32` (5 bytes) in rel32 mode.
    uint8_t patch[14];
    std::size_t patchLen = 14;
    if (absolute) {
        patch[0] = 0xFF; patch[1] = 0x25;
        patch[2] = 0x00; patch[3] = 0x00; patch[4] = 0x00; patch[5] = 0x00;
        const std::uint64_t hookAddress = reinterpret_cast<std::uint64_t>(hook);
        std::memcpy(patch + 6, &hookAddress, 8);
    } else {
        patch[0] = 0xE9;
        std::memcpy(patch + 1, &rel32, 4);
        patchLen = 5;
    }
    std::memcpy(code, patch, patchLen);
    for (std::size_t i = patchLen; i < stolen; ++i) code[i] = 0x90; // pad the un-replayed tail

    g_trampolineCursor += ((stolen + 14 + 15) / 16 + 1) * 16;

    if (std::memcmp(code, patch, patchLen) != 0) {
        log(std::string("hook verify FAILED ") + name);
        return nullptr;
    }
    log(std::string("hook installed ") + name + " stolen=" + std::to_string(stolen) +
        (rel32Mode ? " (rel32)" : ""));
    return trampoline;
}

void logUrl(const char* function, const char* url) {
    if (!url || reinterpret_cast<std::uintptr_t>(url) < 0x10000) {
        log(std::string("hooked ") + function + " url=(null)");
        return;
    }
    std::string text;
    for (int i = 0; i < 250 && url[i] != '\0'; ++i) {
        const char c = url[i];
        text.push_back((c >= 0x20 && c <= 0x7E) ? c : '.');
    }
    log(std::string("hooked ") + function + " url=" + text);
}

} // namespace

extern "C" int lsoHookCreateRequestWithUrl(int connId, int method, const char* url, unsigned long long contentLength) {
    logUrl("sceHttpCreateRequestWithURL", url);
    if (!g_trampolineCreateRequest) return -1;
    // A URL built at runtime never existed as a patchable literal: rewrite
    // the copy handed to libSceHttp (rockstar host -> loopback, https ->
    // http). The buffer only needs to live for this synchronous call —
    // libSceHttp parses the URL inside the trampoline.
    if (url && reinterpret_cast<std::uintptr_t>(url) >= 0x10000) {
        std::string rewritten;
        if (rewriteRosUrl(url, localServerPort(), rewritten)) {
            log("url rewrite -> " + rewritten.substr(0, 160));
            return g_trampolineCreateRequest(connId, method, rewritten.c_str(), contentLength);
        }
    }
    return g_trampolineCreateRequest(connId, method, url, contentLength);
}

extern "C" int lsoHookCreateConnectionWithUrl(int templateId, const char* url, bool isKeepalive) {
    logUrl("sceHttpCreateConnectionWithURL", url);
    if (!g_trampolineCreateConnection) return -1;
    if (url && reinterpret_cast<std::uintptr_t>(url) >= 0x10000) {
        std::string rewritten;
        if (rewriteRosUrl(url, localServerPort(), rewritten)) {
            log("url rewrite -> " + rewritten.substr(0, 160));
            return g_trampolineCreateConnection(templateId, rewritten.c_str(), isKeepalive);
        }
    }
    return g_trampolineCreateConnection(templateId, url, isKeepalive);
}

// Each hook installs at most once: the boot poller retries arming while the
// game's networking modules are still loading, and re-detouring an already
// hooked prologue would follow our own jmp into the hook body.
bool g_installedCreateRequestWithUrl = false;
bool g_installedCreateConnectionWithUrl = false;

void installHttpHooks(void* createRequestWithUrl, void* createConnectionWithUrl) {
    if (createRequestWithUrl && !g_installedCreateRequestWithUrl) {
        void* trampoline = installDetour(createRequestWithUrl,
                                         reinterpret_cast<void*>(&lsoHookCreateRequestWithUrl),
                                         "sceHttpCreateRequestWithURL");
        if (trampoline) {
            g_trampolineCreateRequest = reinterpret_cast<CreateRequestWithUrlFn>(trampoline);
            g_installedCreateRequestWithUrl = true;
        }
    }
    if (createConnectionWithUrl && !g_installedCreateConnectionWithUrl) {
        void* trampoline = installDetour(createConnectionWithUrl,
                                         reinterpret_cast<void*>(&lsoHookCreateConnectionWithUrl),
                                         "sceHttpCreateConnectionWithURL");
        if (trampoline) {
            g_trampolineCreateConnection = reinterpret_cast<CreateConnectionWithUrlFn>(trampoline);
            g_installedCreateConnectionWithUrl = true;
        }
    }
}

// ---- Network resolver / host-path HTTP hooks (the game's own stack) ----

namespace {

using ResolverNtoaFn = int (*)(int rid, const char* hostname, void* addr, int timeout, int retry, int flags);
// sceHttpCreateConnection(int tmplId, const char* serverName, const char* scheme,
//                         uint16_t port, int isEnableKeepalive) — per orbis/Http.h
// the scheme is the STRING "http"/"https", not an enum. The previous
// declaration read it as `unsigned short`, which truncated the pointer and
// forwarded garbage to the real function whenever this hook fired.
using CreateConnectionFn = int (*)(int templateId, const char* serverName, const char* scheme,
                                   uint16_t port, int isEnableKeepalive);
using CreateRequestFn = int (*)(int connId, int method, const char* path, unsigned long long contentLength);

ResolverNtoaFn g_trampolineResolver = nullptr;
CreateConnectionFn g_trampolineCreateConnectionHost = nullptr;
CreateRequestFn g_trampolineCreateRequestPath = nullptr;

char lowerAscii(char c) { return (c >= 'A' && c <= 'Z') ? static_cast<char>(c - 'A' + 'a') : c; }

bool endsWithRockstar(const char* hostname) {
    static const char kSuffix[] = "rockstargames.com";
    const int suffixLen = static_cast<int>(sizeof(kSuffix) - 1);
    int length = 0;
    while (hostname[length] != '\0') ++length;
    if (length < suffixLen) return false;
    for (int i = 0; i < suffixLen; ++i) {
        if (lowerAscii(hostname[length - suffixLen + i]) != kSuffix[i]) return false;
    }
    return true;
}

void logHost(const char* label, const char* value) {
    if (!value || reinterpret_cast<std::uintptr_t>(value) < 0x10000) {
        log(std::string(label) + "=(null)");
        return;
    }
    std::string text;
    for (int i = 0; i < 200 && value[i] != '\0'; ++i) {
        const char c = value[i];
        text.push_back((c >= 0x20 && c <= 0x7E) ? c : '.');
    }
    log(std::string(label) + "=" + text);
}

} // namespace

bool endsWithPlaystation(const char* hostname) {
    static const char kSuffix[] = "playstation.net";
    const int suffixLen = static_cast<int>(sizeof(kSuffix) - 1);
    int length = 0;
    if (!hostname) return false;
    while (hostname[length] != '\0') ++length;
    if (length < suffixLen) return false;
    for (int i = 0; i < suffixLen; ++i) {
        if (lowerAscii(hostname[length - suffixLen + i]) != kSuffix[i]) return false;
    }
    return true;
}

extern "C" int lsoHookResolverNtoa(int rid, const char* hostname, void* addr, int timeout, int retry, int flags) {
    // Redirect every *.rockstargames.com lookup to the loopback so any ROS or
    // download host the literal patch list missed still reaches our server.
    // PlayStation Network hosts resolve locally too: no DNS stall on an
    // offline console, and the NP status hooks answer the sign-in/Plus
    // questions such lookups would otherwise gate on.
    if (hostname && reinterpret_cast<std::uintptr_t>(hostname) >= 0x10000 &&
        (endsWithRockstar(hostname) || endsWithPlaystation(hostname))) {
        if (addr) {
            auto* bytes = static_cast<std::uint8_t*>(addr);
            bytes[0] = 127; bytes[1] = 0; bytes[2] = 0; bytes[3] = 1;
            logHost("dns redirect rockstar", hostname);
            return 0;
        }
    }
    logHost("dns", hostname);
    if (!g_trampolineResolver) return -1;
    return g_trampolineResolver(rid, hostname, addr, timeout, retry, flags);
}

bool isLoopbackName(const char* hostname) {
    if (!hostname) return false;
    const char* loopback[] = {"127.0.0.1", "localhost"};
    for (const char* candidate : loopback) {
        std::size_t i = 0;
        while (candidate[i] != '\0' && hostname[i] != '\0') {
            if (lowerAscii(hostname[i]) != lowerAscii(candidate[i])) break;
            ++i;
        }
        if (candidate[i] == '\0' &&
            (hostname[i] == '\0' || hostname[i] == ':' || hostname[i] == '/')) {
            return true;
        }
    }
    return false;
}

extern "C" int lsoHookCreateConnection(int templateId, const char* serverName, const char* scheme,
                                       uint16_t port, int isEnableKeepalive) {
    logHost("http connect host", serverName);
    if (!g_trampolineCreateConnectionHost) return -1;
    // ROS endpoints reached through the host/scheme/port form (rather
    // than a full URL) never saw the binary string patches: their host
    // arrives as a runtime argument. Pin every rockstar (or already
    // loopback) destination to the plain-HTTP loopback server — this is
    // also what makes the fallback port work, since the connection port
    // is rewritten here instead of trusting the game's 443.
    if (serverName && reinterpret_cast<std::uintptr_t>(serverName) >= 0x10000 &&
        (endsWithRockstar(serverName) || isLoopbackName(serverName))) {
        logHost("http connect rewrite", serverName);
        return g_trampolineCreateConnectionHost(templateId, "127.0.0.1", "http",
                                                static_cast<uint16_t>(localServerPort()),
                                                isEnableKeepalive);
    }
    return g_trampolineCreateConnectionHost(templateId, serverName, scheme, port, isEnableKeepalive);
}

extern "C" int lsoHookCreateRequest(int connId, int method, const char* path, unsigned long long contentLength) {
    logHost("http request path", path);
    if (!g_trampolineCreateRequestPath) return -1;
    return g_trampolineCreateRequestPath(connId, method, path, contentLength);
}

bool g_installedResolver = false;
bool g_installedCreateConnectionHost = false;
bool g_installedCreateRequestPath = false;

void installNetHooks(void* resolverStartNtoa, void* httpCreateConnection, void* httpCreateRequest) {
    if (resolverStartNtoa && !g_installedResolver) {
        void* trampoline = installDetour(resolverStartNtoa,
                                         reinterpret_cast<void*>(&lsoHookResolverNtoa),
                                         "sceNetResolverStartNtoa");
        if (trampoline) {
            g_trampolineResolver = reinterpret_cast<ResolverNtoaFn>(trampoline);
            g_installedResolver = true;
        }
    }
    if (httpCreateConnection && !g_installedCreateConnectionHost) {
        void* trampoline = installDetour(httpCreateConnection,
                                         reinterpret_cast<void*>(&lsoHookCreateConnection),
                                         "sceHttpCreateConnection");
        if (trampoline) {
            g_trampolineCreateConnectionHost = reinterpret_cast<CreateConnectionFn>(trampoline);
            g_installedCreateConnectionHost = true;
        }
    }
    if (httpCreateRequest && !g_installedCreateRequestPath) {
        void* trampoline = installDetour(httpCreateRequest,
                                         reinterpret_cast<void*>(&lsoHookCreateRequest),
                                         "sceHttpCreateRequest");
        if (trampoline) {
            g_trampolineCreateRequestPath = reinterpret_cast<CreateRequestFn>(trampoline);
            g_installedCreateRequestPath = true;
        }
    }
}

// Attempts the loopback redirect on a stack copy of the destination
// (the caller's sockaddr may live in read-only memory). Returns true when
// `copy` holds a rewritten address the hook must pass to the trampoline
// instead of the original.
bool redirectedCopy(const void* address, unsigned int length,
                    uint8_t* copy, unsigned int copySize, unsigned int& useLength) {
    if (!address || length < 8 || length > copySize ||
        reinterpret_cast<std::uintptr_t>(address) < 0x10000) {
        return false;
    }
    std::memcpy(copy, address, length);
    if (!redirectSockaddrIn(copy, length, static_cast<uint16_t>(localServerPort()))) {
        return false;
    }
    useLength = length;
    return true;
}

void logSockaddr(const char* tag, const void* address, unsigned int length) {
    if (!address || length < 8 || reinterpret_cast<std::uintptr_t>(address) < 0x10000) return;
    const auto* b = static_cast<const uint8_t*>(address);
    const unsigned port = (static_cast<unsigned>(b[2]) << 8) | b[3];
    log(std::string(tag) + " ip=" + std::to_string(b[4]) + "." + std::to_string(b[5]) + "." +
        std::to_string(b[6]) + "." + std::to_string(b[7]) + ":" + std::to_string(port));
}

// ---- Raw socket path (the game's own ROS / download client) ----

namespace {

using ResolverMultiFn = int (*)(int rid, const char* hostname, void* records, unsigned int numRecords,
                                int timeout, int retry, int flags);
using NetConnectFn = int (*)(int socketId, const void* address, unsigned int addressLength);

ResolverMultiFn g_trampolineResolverMulti = nullptr;
NetConnectFn g_trampolineNetConnect = nullptr;

} // namespace

extern "C" int lsoHookResolverMulti(int rid, const char* hostname, void* records, unsigned int numRecords,
                                    int timeout, int retry, int flags) {
    logHost("dns multi", hostname);
    // The records buffer layout is not described by the SDK headers bundled
    // with the toolchain, so a fabricated answer could corrupt the game's
    // resolver state. Hosts that slip past the string patches are caught
    // one layer down instead: sceNetConnect/libc connect rewrite ports
    // 80/443 to the loopback (see lsoHookNetConnect). Log loudly so a
    // missed host is visible in the boot log.
    if (hostname && reinterpret_cast<std::uintptr_t>(hostname) >= 0x10000 &&
        endsWithRockstar(hostname)) {
        log("dns multi rockstar host (connect-level redirect will catch it)");
    }
    if (!g_trampolineResolverMulti) return -1;
    return g_trampolineResolverMulti(rid, hostname, records, numRecords, timeout, retry, flags);
}

extern "C" int lsoHookNetConnect(int socketId, const void* address, unsigned int addressLength) {
    logSockaddr("connect", address, addressLength);
    if (!g_trampolineNetConnect) return -1;
    // Last-resort redirect: ROS endpoints reached via a hard-coded IP, a
    // DNS answer the resolver hook missed, or a leftover https port (443)
    // all land here. Ports 80/443 are rewritten to the loopback server;
    // everything else (P2P, telemetry to other services) passes through.
    uint8_t copy[64];
    unsigned int useLength = addressLength;
    if (redirectedCopy(address, addressLength, copy, sizeof(copy), useLength)) {
        logSockaddr("connect redirected", copy, useLength);
        return g_trampolineNetConnect(socketId, copy, useLength);
    }
    return g_trampolineNetConnect(socketId, address, addressLength);
}

bool g_installedResolverMulti = false;
bool g_installedNetConnect = false;

void installSocketHooks(void* resolverMultiRecords, void* netConnect) {
    if (resolverMultiRecords && !g_installedResolverMulti) {
        void* trampoline = installDetour(resolverMultiRecords,
                                         reinterpret_cast<void*>(&lsoHookResolverMulti),
                                         "sceNetResolverStartNtoaMultipleRecords");
        if (trampoline) {
            g_trampolineResolverMulti = reinterpret_cast<ResolverMultiFn>(trampoline);
            g_installedResolverMulti = true;
        }
    }
    if (netConnect && !g_installedNetConnect) {
        void* trampoline = installDetour(netConnect,
                                         reinterpret_cast<void*>(&lsoHookNetConnect),
                                         "sceNetConnect");
        if (trampoline) {
            g_trampolineNetConnect = reinterpret_cast<NetConnectFn>(trampoline);
            g_installedNetConnect = true;
        }
    }
}

// ---- libc-level raw transport (the game's own HTTP-over-sockets) ----

namespace {

using LibcSendFn = long (*)(int socketId, const void* buffer, unsigned long length, int flags);
using LibcConnectFn = int (*)(int socketId, const void* address, unsigned int addressLength);

LibcSendFn g_trampolineLibcSend = nullptr;
LibcConnectFn g_trampolineLibcConnect = nullptr;

void logHttpRequest(const void* buffer, unsigned long length) {
    if (!buffer || reinterpret_cast<std::uintptr_t>(buffer) < 0x10000 || length < 4) return;
    const auto* b = static_cast<const uint8_t*>(buffer);
    const bool isGet = b[0] == 'G' && b[1] == 'E' && b[2] == 'T' && b[3] == ' ';
    const bool isPost = length >= 5 && b[0] == 'P' && b[1] == 'O' && b[2] == 'S' && b[3] == 'T' && b[4] == ' ';
    const bool isHead = b[0] == 'H' && b[1] == 'E' && b[2] == 'A' && b[3] == 'D';
    if (!isGet && !isPost && !isHead) return;
    std::string text;
    const unsigned long limit = length < 380 ? length : 380;
    for (unsigned long i = 0; i < limit; ++i) {
        const char c = static_cast<char>(b[i]);
        if (c == '\r' || c == '\n') {
            if (text.size() < 340) text += " | ";
        } else {
            text.push_back((c >= 0x20 && c <= 0x7E) ? c : '.');
        }
    }
    log("send http: " + text);
}

} // namespace

extern "C" long lsoHookLibcSend(int socketId, const void* buffer, unsigned long length, int flags) {
    logHttpRequest(buffer, length);
    if (!g_trampolineLibcSend) return -1;
    return g_trampolineLibcSend(socketId, buffer, length, flags);
}

extern "C" int lsoHookLibcConnect(int socketId, const void* address, unsigned int addressLength) {
    logSockaddr("libc connect", address, addressLength);
    if (!g_trampolineLibcConnect) return -1;
    // Same last-resort redirect as sceNetConnect (see lsoHookNetConnect):
    // the game's own HTTP-over-sockets stack connects through libc.
    uint8_t copy[64];
    unsigned int useLength = addressLength;
    if (redirectedCopy(address, addressLength, copy, sizeof(copy), useLength)) {
        logSockaddr("libc connect redirected", copy, useLength);
        return g_trampolineLibcConnect(socketId, copy, useLength);
    }
    return g_trampolineLibcConnect(socketId, address, addressLength);
}

bool g_installedLibcSend = false;
bool g_installedLibcConnect = false;

void installRawNetHooks(void* libcSend, void* libcConnect) {
    if (libcSend && !g_installedLibcSend) {
        void* trampoline = installDetour(libcSend,
                                         reinterpret_cast<void*>(&lsoHookLibcSend),
                                         "send");
        if (trampoline) {
            g_trampolineLibcSend = reinterpret_cast<LibcSendFn>(trampoline);
            g_installedLibcSend = true;
        }
    }
    if (libcConnect && !g_installedLibcConnect) {
        void* trampoline = installDetour(libcConnect,
                                         reinterpret_cast<void*>(&lsoHookLibcConnect),
                                         "connect");
        if (trampoline) {
            g_trampolineLibcConnect = reinterpret_cast<LibcConnectFn>(trampoline);
            g_installedLibcConnect = true;
        }
    }
}

// ---- NP status gates (PSN sign-in state / reachability / Plus) ----
//
// GTA V gates GTA Online on PlayStation Network state before the first ROS
// call: the NP manager state machine must read SignedIn and Reachable, and
// the PS Plus entitlement check must authorize. On a jailbroken/offline
// console the real services answer SignedOut/Unavailable/not-a-member and
// the game refuses to start the online flow no matter what the ROS server
// says — this was the "still needs to go online" wall. The functions below
// are the exact SDK boundary the game consults (libSceNpManager); forcing
// their out-parameters is the hook equivalent of the old plugin's
// is_safe_to_progress byte patch, without needing a validated eboot
// pattern. Signatures/enums verified against the OpenOrbis headers and the
// shadPS4/AnyPS5 libSceNpManager references:
//   sceNpGetState(int userId, uint32_t* state)              SignedIn = 2
//   sceNpGetNpReachabilityState(int userId, uint32_t*)      Reachable = 2
//   sceNpHasSignedUp(int userId, bool* hasSignedUp)         -> true
//   sceNpCheckPlus(reqId, param, result)                    result[0]=authorized
//   sceNpPollAsync / sceNpWaitAsync(reqId, int* result)     (forced reqIds)
//   sceNpGetAccountIdA(int userId, uint64_t* accountId)     (fallback if 0)
//   sceNpGetOnlineId(int userId, void* orbisNpOnlineId20B)  (fallback if err)
//   sceNpManagerIntGetSigninState(int userId, uint32_t*)    SignedIn = 2
namespace {

using NpGetStateFn = int (*)(int userId, uint32_t* state);
using NpHasSignedUpFn = int (*)(int userId, bool* hasSignedUp);
using NpCheckPlusFn = int (*)(int reqId, const void* param, void* result);
using NpPollAsyncFn = int (*)(int reqId, int* result);
using NpGetAccountIdAFn = int (*)(int userId, uint64_t* accountId);
using NpGetOnlineIdFn = int (*)(int userId, void* onlineId);
using NpCheckAvailabilityAFn = int (*)(int32_t flags, int32_t userId);
using NpIntGetPlusMemberTypeNBFn = int (*)(int userId, uint32_t* memberType);

NpGetStateFn g_trampolineNpGetState = nullptr;
NpGetStateFn g_trampolineNpGetReachability = nullptr;
NpHasSignedUpFn g_trampolineNpHasSignedUp = nullptr;
NpCheckPlusFn g_trampolineNpCheckPlus = nullptr;
NpPollAsyncFn g_trampolineNpPollAsync = nullptr;
NpPollAsyncFn g_trampolineNpWaitAsync = nullptr;
NpGetAccountIdAFn g_trampolineNpGetAccountIdA = nullptr;
NpGetOnlineIdFn g_trampolineNpGetOnlineId = nullptr;
NpGetStateFn g_trampolineNpIntGetSigninState = nullptr;
NpCheckAvailabilityAFn g_trampolineNpCheckAvailabilityA = nullptr;
NpIntGetPlusMemberTypeNBFn g_trampolineNpIntGetPlusMemberTypeNB = nullptr;

// ReqIds whose CheckPlus we answered locally; their Poll/Wait complete
// synchronously instead of waiting on a network request that never ran.
int g_forcedPlusReqIds[16] = {};
int g_forcedPlusCount = 0;

bool wasForcedPlusRequest(int reqId) {
    for (int i = 0; i < g_forcedPlusCount && i < 16; ++i) {
        if (g_forcedPlusReqIds[i] == reqId) return true;
    }
    return false;
}

void noteForcedPlusRequest(int reqId) {
    if (wasForcedPlusRequest(reqId)) return;
    if (g_forcedPlusCount < 16) g_forcedPlusReqIds[g_forcedPlusCount++] = reqId;
}

void logNpCall(const char* name, int value) {
    // Log up to 3 calls per name per 5-second window (not just the first 3
    // ever), stamped with seconds since the first NP call, so a button press
    // minutes after boot shows up as fresh lines instead of being swallowed.
    struct Win { uint64_t start; int shown; };
    static std::map<std::string, Win> wins;
    static uint64_t t0 = 0;
    const uint64_t now = sceKernelGetProcessTime(); // microseconds
    if (t0 == 0) t0 = now;
    Win& w = wins[name];
    if (w.shown == 0 || now - w.start >= 5000000ULL) {
        w.start = now;
        w.shown = 0;
    }
    if (++w.shown <= 3) {
        log(std::string("np t=") + std::to_string((now - t0) / 1000000ULL) + "s " + name +
            " value=" + std::to_string(value));
    }
}

// --- NP state callbacks -------------------------------------------------
// Games learn sign-in transitions from callbacks delivered on their own
// thread inside sceNpCheckCallback (single delivery path, per the shadPS4
// libSceNpManager reference) — polling answers alone never fire them, and
// a game waiting for the SignedIn event stays gated forever. Capture each
// registration, then deliver one synthetic SignedIn/Reachable event from
// the first CheckCallback after the game's user id is known (harvested
// from its own GetState-style calls below).
// Legacy (non-"A") registration: the callback takes only (state, userdata).
// The previous 4-argument form (userId, state, npId, userdata) shifted every
// argument by two slots, so the game received `2` as its userdata pointer and
// crashed on the first delivery.
using NpStateCallbackLegacyFn = void (*)(uint32_t state, void* userdata);
using NpStateCallbackAFn = void (*)(int32_t userId, uint32_t state, void* userdata);
using NpReachabilityCallbackFn = void (*)(int32_t userId, uint32_t reachability, void* userdata);
using NpRegisterCallbackFn = int (*)(void* callback, void* userdata);
using NpUnregisterCallbackFn = int (*)(void);
using NpUnregisterCallbackAFn = int (*)(int32_t callbackId);
using NpCheckCallbackFn = int (*)(void);
using NpIsPlusMemberFn = int (*)(int32_t userId, bool* result);
using NpGetNpIdFn = int (*)(int32_t userId, void* npId);
using NpCheckReqUserFn = int (*)(int32_t reqId, int32_t userId);

// kind: 0 = legacy (callback carries an OrbisNpId*), 1 = A-variant, 2 = toolkit
struct CapturedStateCallback {
    void* fn = nullptr;
    void* userdata = nullptr;
    int kind = 0;
    int handle = 0; // A-variant registration handle (for unregister matching)
    bool fired = false;
    bool active = false;
};
CapturedStateCallback g_stateCallbacks[8] = {};
int g_stateCallbackCount = 0;

struct CapturedReachabilityCallback {
    void* fn = nullptr;
    void* userdata = nullptr;
    bool fired = false;
    bool active = false;
};
CapturedReachabilityCallback g_reachCallbacks[4] = {};
int g_reachCallbackCount = 0;

int32_t g_lastNpUserId = 0;
bool g_haveNpUserId = false;
// Diagnostic switch: callbacks the game registered are only captured by
// default. Delivering the synthetic SignedIn event (which calls into game
// code with an assumed signature) is enabled by creating the marker file
// /data/lso/fire_np_callbacks; it is read once when the NP hooks install.
bool g_fireNpCallbacks = false;

void noteNpUserId(int32_t userId) {
    if (userId > 0) {
        g_lastNpUserId = userId;
        g_haveNpUserId = true;
    }
}

void captureStateCallback(void* fn, void* userdata, int kind, int handle) {
    if (!fn || g_stateCallbackCount >= 8) return;
    log(std::string("np captured state callback kind=") + std::to_string(kind) +
        " fn=" + std::to_string(static_cast<unsigned long long>(reinterpret_cast<std::uintptr_t>(fn))));
    CapturedStateCallback& entry = g_stateCallbacks[g_stateCallbackCount++];
    entry.fn = fn;
    entry.userdata = userdata;
    entry.kind = kind;
    entry.handle = handle;
    entry.fired = false;
    entry.active = true;
}

void captureReachabilityCallback(void* fn, void* userdata) {
    if (!fn || g_reachCallbackCount >= 4) return;
    CapturedReachabilityCallback& entry = g_reachCallbacks[g_reachCallbackCount++];
    entry.fn = fn;
    entry.userdata = userdata;
    entry.fired = false;
    entry.active = true;
}

void deactivateStateCallbacks(int kind, int handle) {
    for (auto& entry : g_stateCallbacks) {
        if (!entry.active) continue;
        if (kind == 1) {
            if (entry.kind == 1 && entry.handle == handle) entry.active = false;
        } else if (entry.kind == kind) {
            entry.active = false;
        }
    }
}

void firePendingNpCallbacks() {
    if (!g_fireNpCallbacks) return;
    if (!g_haveNpUserId) return;
    for (auto& entry : g_stateCallbacks) {
        if (!entry.active || entry.fired || !entry.fn) continue;
        entry.fired = true;
        // Logged BEFORE the call: if the game's callback faults, the last log
        // line names the callback kind that was being delivered.
        log(std::string("np firing SignedIn callback kind=") + std::to_string(entry.kind) +
            " uid=" + std::to_string(g_lastNpUserId));
        if (entry.kind == 0) {
            reinterpret_cast<NpStateCallbackLegacyFn>(entry.fn)(2 /* SignedIn */, entry.userdata);
        } else {
            reinterpret_cast<NpStateCallbackAFn>(entry.fn)(
                g_lastNpUserId, 2 /* SignedIn */, entry.userdata);
        }
        log(std::string("np fired SignedIn callback kind=") + std::to_string(entry.kind));
    }
    for (auto& entry : g_reachCallbacks) {
        if (!entry.active || entry.fired || !entry.fn) continue;
        entry.fired = true;
        reinterpret_cast<NpReachabilityCallbackFn>(entry.fn)(
            g_lastNpUserId, 2 /* Reachable */, entry.userdata);
        log("np fired Reachable callback");
    }
}

NpRegisterCallbackFn g_trampolineNpRegisterState = nullptr;
NpRegisterCallbackFn g_trampolineNpRegisterStateA = nullptr;
NpRegisterCallbackFn g_trampolineNpRegisterToolkit = nullptr;
NpUnregisterCallbackFn g_trampolineNpUnregisterState = nullptr;
NpUnregisterCallbackFn g_trampolineNpUnregisterToolkit = nullptr;
NpUnregisterCallbackAFn g_trampolineNpUnregisterStateA = nullptr;
NpRegisterCallbackFn g_trampolineNpRegisterReachability = nullptr;
NpUnregisterCallbackFn g_trampolineNpUnregisterReachability = nullptr;
NpCheckCallbackFn g_trampolineNpCheckCallback = nullptr;
NpCheckCallbackFn g_trampolineNpCheckCallbackForLib = nullptr;
NpIsPlusMemberFn g_trampolineNpIsPlusMember = nullptr;
NpGetNpIdFn g_trampolineNpGetNpId = nullptr;
NpCheckReqUserFn g_trampolineNpCheckReachability = nullptr;

} // namespace

extern "C" int lsoHookNpGetState(int userId, uint32_t* state) {
    noteNpUserId(userId);
    int rc = -1;
    uint32_t orig = 999;
    if (g_trampolineNpGetState) {
        rc = g_trampolineNpGetState(userId, state);
        if (state) orig = *state; // empirical enum evidence for the log
    }
    if (state) *state = 2; // ORBIS_NP_STATE_SIGNED_IN
    logNpCall("sceNpGetState orig", static_cast<int>(orig));
    logNpCall("sceNpGetState rc", rc);
    return 0;
}

extern "C" int lsoHookNpGetNpReachabilityState(int userId, uint32_t* state) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpGetReachability) rc = g_trampolineNpGetReachability(userId, state);
    if (state) *state = 2; // ORBIS_NP_REACHABILITY_REACHABLE
    logNpCall("sceNpGetNpReachabilityState", rc);
    return 0;
}

extern "C" int lsoHookNpHasSignedUp(int userId, bool* hasSignedUp) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpHasSignedUp) rc = g_trampolineNpHasSignedUp(userId, hasSignedUp);
    if (hasSignedUp) *hasSignedUp = true;
    logNpCall("sceNpHasSignedUp", rc);
    return 0;
}

extern "C" int lsoHookNpManagerIntGetSigninState(int userId, uint32_t* state) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpIntGetSigninState) rc = g_trampolineNpIntGetSigninState(userId, state);
    if (state) *state = 2; // signed in
    logNpCall("sceNpManagerIntGetSigninState", rc);
    return 0;
}

extern "C" int lsoHookNpCheckPlus(int reqId, const void* param, void* result) {
    // The entitlement answer the game gates on: OrbisNpCheckPlusResult's
    // first byte is `authorized`. Filling it locally (and completing the
    // async pair below) makes the Plus check pass with no PSN round-trip;
    // the real request is never issued.
    (void)param;
    if (result && reinterpret_cast<std::uintptr_t>(result) >= 0x10000) {
        static_cast<uint8_t*>(result)[0] = 1;
    }
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpCheckPlus forced-authorized reqId", reqId);
    return 0;
}

extern "C" int lsoHookNpPollAsync(int reqId, int* result) {
    if (wasForcedPlusRequest(reqId)) {
        if (result) *result = 0;
        return 0;
    }
    logNpCall("sceNpPollAsync passthrough reqId", reqId);
    if (!g_trampolineNpPollAsync) return -1;
    return g_trampolineNpPollAsync(reqId, result);
}

extern "C" int lsoHookNpWaitAsync(int reqId, int* result) {
    if (wasForcedPlusRequest(reqId)) {
        if (result) *result = 0;
        return 0;
    }
    logNpCall("sceNpWaitAsync passthrough reqId", reqId);
    if (!g_trampolineNpWaitAsync) return -1;
    return g_trampolineNpWaitAsync(reqId, result);
}

extern "C" int lsoHookNpGetAccountIdA(int userId, uint64_t* accountId) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpGetAccountIdA) rc = g_trampolineNpGetAccountIdA(userId, accountId);
    // Offline/jailbroken profiles have no NP account id; the ROS ticket
    // flow needs a stable nonzero identity, so substitute a local one
    // only when the real call failed to produce one.
    if (accountId && (rc != 0 || *accountId == 0)) {
        *accountId = 0x4C534F4C4F43414CULL; // "LSOLOCAL"
        rc = 0;
    }
    logNpCall("sceNpGetAccountIdA rc", rc);
    return rc;
}

extern "C" int lsoHookNpGetOnlineId(int userId, void* onlineId) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpGetOnlineId) rc = g_trampolineNpGetOnlineId(userId, onlineId);
    if (rc != 0 && onlineId && reinterpret_cast<std::uintptr_t>(onlineId) >= 0x10000) {
        // OrbisNpOnlineId: char data[16], char term, uint8 pad[3].
        auto* bytes = static_cast<uint8_t*>(onlineId);
        for (int i = 0; i < 20; ++i) bytes[i] = 0;
        const char* name = "LSO_Player";
        for (int i = 0; name[i] != '\0' && i < 16; ++i) bytes[i] = static_cast<uint8_t>(name[i]);
        rc = 0;
    }
    logNpCall("sceNpGetOnlineId rc", rc);
    return rc;
}

// Availability is an async request completion (CompleteRequest(OK) when
// signed in, per the reference): answer locally and let Poll/Wait finish
// it synchronously through the forced-request path.
extern "C" int lsoHookNpCheckNpAvailabilityA(int32_t reqId, int32_t userId) {
    noteNpUserId(userId);
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpCheckNpAvailabilityA forced reqId", reqId);
    (void)g_trampolineNpCheckAvailabilityA;
    return 0;
}

extern "C" int lsoHookNpCheckNpReachability(int32_t reqId, int32_t userId) {
    noteNpUserId(userId);
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpCheckNpReachability forced reqId", reqId);
    (void)g_trampolineNpCheckReachability;
    return 0;
}

extern "C" int lsoHookNpIsPlusMember(int32_t userId, bool* result) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpIsPlusMember) rc = g_trampolineNpIsPlusMember(userId, result);
    if (result) *result = true;
    logNpCall("sceNpIsPlusMember rc", rc);
    return 0;
}

extern "C" int lsoHookNpGetNpId(int32_t userId, void* npId) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineNpGetNpId) rc = g_trampolineNpGetNpId(userId, npId);
    if (rc != 0 && npId && reinterpret_cast<std::uintptr_t>(npId) >= 0x10000) {
        // OrbisNpId: handle (20B) + reserved[16]; mirror GetOnlineId fallback.
        auto* bytes = static_cast<uint8_t*>(npId);
        for (int i = 0; i < 36; ++i) bytes[i] = 0;
        const char* name = "LSO_Player";
        for (int i = 0; name[i] != '\0' && i < 16; ++i) bytes[i] = static_cast<uint8_t>(name[i]);
        rc = 0;
    }
    logNpCall("sceNpGetNpId rc", rc);
    return rc;
}

extern "C" int lsoHookNpManagerIntGetPlusMemberTypeNB(int userId, uint32_t* memberType) {
    int rc = -1;
    if (g_trampolineNpIntGetPlusMemberTypeNB) {
        rc = g_trampolineNpIntGetPlusMemberTypeNB(userId, memberType);
    }
    logNpCall("sceNpManagerIntGetPlusMemberTypeNB type",
              memberType ? static_cast<int>(*memberType) : -1);
    return rc;
}

extern "C" int lsoHookNpRegisterStateCallback(void* callback, void* userdata) {
    int rc = -1;
    if (g_trampolineNpRegisterState) rc = g_trampolineNpRegisterState(callback, userdata);
    if (rc == 0) captureStateCallback(callback, userdata, 0, 0);
    logNpCall("sceNpRegisterStateCallback rc", rc);
    return rc;
}

extern "C" int lsoHookNpRegisterStateCallbackA(void* callback, void* userdata) {
    int rc = -1;
    if (g_trampolineNpRegisterStateA) rc = g_trampolineNpRegisterStateA(callback, userdata);
    if (rc > 0) captureStateCallback(callback, userdata, 1, rc);
    logNpCall("sceNpRegisterStateCallbackA handle", rc);
    return rc;
}

extern "C" int lsoHookNpRegisterStateCallbackForToolkit(void* callback, void* userdata) {
    int rc = -1;
    if (g_trampolineNpRegisterToolkit) rc = g_trampolineNpRegisterToolkit(callback, userdata);
    if (rc == 0) captureStateCallback(callback, userdata, 2, 0);
    logNpCall("sceNpRegisterStateCallbackForToolkit rc", rc);
    return rc;
}

extern "C" int lsoHookNpUnregisterStateCallback() {
    deactivateStateCallbacks(0, 0);
    int rc = -1;
    if (g_trampolineNpUnregisterState) rc = g_trampolineNpUnregisterState();
    return rc;
}

extern "C" int lsoHookNpUnregisterStateCallbackA(int32_t callbackId) {
    deactivateStateCallbacks(1, callbackId);
    int rc = -1;
    if (g_trampolineNpUnregisterStateA) rc = g_trampolineNpUnregisterStateA(callbackId);
    return rc;
}

extern "C" int lsoHookNpUnregisterStateCallbackForToolkit() {
    deactivateStateCallbacks(2, 0);
    int rc = -1;
    if (g_trampolineNpUnregisterToolkit) rc = g_trampolineNpUnregisterToolkit();
    return rc;
}

extern "C" int lsoHookNpRegisterNpReachabilityStateCallback(void* callback, void* userdata) {
    int rc = -1;
    if (g_trampolineNpRegisterReachability) {
        rc = g_trampolineNpRegisterReachability(callback, userdata);
    }
    if (rc == 0) captureReachabilityCallback(callback, userdata);
    logNpCall("sceNpRegisterNpReachabilityStateCallback rc", rc);
    return rc;
}

extern "C" int lsoHookNpUnregisterNpReachabilityStateCallback() {
    for (auto& entry : g_reachCallbacks) entry.active = false;
    int rc = -1;
    if (g_trampolineNpUnregisterReachability) rc = g_trampolineNpUnregisterReachability();
    return rc;
}

extern "C" int lsoHookNpCheckCallback() {
    int rc = 0;
    if (g_trampolineNpCheckCallback) rc = g_trampolineNpCheckCallback();
    // Deliver the synthetic SignedIn/Reachable events on the game's own
    // thread, exactly where the real stack delivers state transitions.
    firePendingNpCallbacks();
    logNpCall("sceNpCheckCallback rc", rc);
    return rc;
}

extern "C" int lsoHookNpCheckCallbackForLib() {
    int rc = 0;
    if (g_trampolineNpCheckCallbackForLib) rc = g_trampolineNpCheckCallbackForLib();
    firePendingNpCallbacks();
    logNpCall("sceNpCheckCallbackForLib rc", rc);
    return rc;
}

bool g_installedNpRegisterState = false;
bool g_installedNpRegisterStateA = false;
bool g_installedNpRegisterToolkit = false;
bool g_installedNpUnregisterState = false;
bool g_installedNpUnregisterStateA = false;
bool g_installedNpUnregisterToolkit = false;
bool g_installedNpRegisterReachability = false;
bool g_installedNpUnregisterReachability = false;
bool g_installedNpCheckCallback = false;
bool g_installedNpCheckCallbackForLib = false;
bool g_installedNpIsPlusMember = false;
bool g_installedNpGetNpId = false;
bool g_installedNpCheckReachability = false;

void installNpCallbackHooks(void* registerState, void* registerStateA, void* registerToolkit,
                            void* unregisterState, void* unregisterStateA, void* unregisterToolkit,
                            void* registerReachability, void* unregisterReachability,
                            void* checkCallback, void* checkCallbackForLib,
                            void* isPlusMember, void* getNpId, void* checkReachability) {
    // Marker files (checked once) let a console test isolate a crash without
    // rebuilding: no_np_register_hook skips every callback-registration hook,
    // fire_np_callbacks enables delivery of the synthetic SignedIn event.
    static bool switchesRead = false;
    static bool skipRegisterHooks = false;
    if (!switchesRead) {
        switchesRead = true;
        g_fireNpCallbacks = fileExists("/data/lso/fire_np_callbacks");
        skipRegisterHooks = fileExists("/data/lso/no_np_register_hook");
        log(std::string("np switches: fire_callbacks=") + (g_fireNpCallbacks ? "on" : "off") +
            " skip_register_hooks=" + (skipRegisterHooks ? "on" : "off"));
    }
    if (skipRegisterHooks) {
        registerState = nullptr;
        registerStateA = nullptr;
        registerToolkit = nullptr;
        registerReachability = nullptr;
    }
    if (registerState && !g_installedNpRegisterState) {
        void* trampoline = installDetour(registerState,
                                         reinterpret_cast<void*>(&lsoHookNpRegisterStateCallback),
                                         "sceNpRegisterStateCallback");
        if (trampoline) {
            g_trampolineNpRegisterState = reinterpret_cast<NpRegisterCallbackFn>(trampoline);
            g_installedNpRegisterState = true;
        }
    }
    if (registerStateA && !g_installedNpRegisterStateA) {
        void* trampoline = installDetour(registerStateA,
                                         reinterpret_cast<void*>(&lsoHookNpRegisterStateCallbackA),
                                         "sceNpRegisterStateCallbackA");
        if (trampoline) {
            g_trampolineNpRegisterStateA = reinterpret_cast<NpRegisterCallbackFn>(trampoline);
            g_installedNpRegisterStateA = true;
        }
    }
    if (registerToolkit && !g_installedNpRegisterToolkit) {
        void* trampoline = installDetour(registerToolkit,
                                         reinterpret_cast<void*>(&lsoHookNpRegisterStateCallbackForToolkit),
                                         "sceNpRegisterStateCallbackForToolkit");
        if (trampoline) {
            g_trampolineNpRegisterToolkit = reinterpret_cast<NpRegisterCallbackFn>(trampoline);
            g_installedNpRegisterToolkit = true;
        }
    }
    if (unregisterState && !g_installedNpUnregisterState) {
        void* trampoline = installDetour(unregisterState,
                                         reinterpret_cast<void*>(&lsoHookNpUnregisterStateCallback),
                                         "sceNpUnregisterStateCallback");
        if (trampoline) {
            g_trampolineNpUnregisterState = reinterpret_cast<NpUnregisterCallbackFn>(trampoline);
            g_installedNpUnregisterState = true;
        }
    }
    if (unregisterStateA && !g_installedNpUnregisterStateA) {
        void* trampoline = installDetour(unregisterStateA,
                                         reinterpret_cast<void*>(&lsoHookNpUnregisterStateCallbackA),
                                         "sceNpUnregisterStateCallbackA");
        if (trampoline) {
            g_trampolineNpUnregisterStateA = reinterpret_cast<NpUnregisterCallbackAFn>(trampoline);
            g_installedNpUnregisterStateA = true;
        }
    }
    if (unregisterToolkit && !g_installedNpUnregisterToolkit) {
        void* trampoline = installDetour(unregisterToolkit,
                                         reinterpret_cast<void*>(&lsoHookNpUnregisterStateCallbackForToolkit),
                                         "sceNpUnregisterStateCallbackForToolkit");
        if (trampoline) {
            g_trampolineNpUnregisterToolkit = reinterpret_cast<NpUnregisterCallbackFn>(trampoline);
            g_installedNpUnregisterToolkit = true;
        }
    }
    if (registerReachability && !g_installedNpRegisterReachability) {
        void* trampoline = installDetour(registerReachability,
                                         reinterpret_cast<void*>(&lsoHookNpRegisterNpReachabilityStateCallback),
                                         "sceNpRegisterNpReachabilityStateCallback");
        if (trampoline) {
            g_trampolineNpRegisterReachability = reinterpret_cast<NpRegisterCallbackFn>(trampoline);
            g_installedNpRegisterReachability = true;
        }
    }
    if (unregisterReachability && !g_installedNpUnregisterReachability) {
        void* trampoline = installDetour(unregisterReachability,
                                         reinterpret_cast<void*>(&lsoHookNpUnregisterNpReachabilityStateCallback),
                                         "sceNpUnregisterNpReachabilityStateCallback");
        if (trampoline) {
            g_trampolineNpUnregisterReachability = reinterpret_cast<NpUnregisterCallbackFn>(trampoline);
            g_installedNpUnregisterReachability = true;
        }
    }
    if (checkCallback && !g_installedNpCheckCallback) {
        void* trampoline = installDetour(checkCallback,
                                         reinterpret_cast<void*>(&lsoHookNpCheckCallback),
                                         "sceNpCheckCallback");
        if (trampoline) {
            g_trampolineNpCheckCallback = reinterpret_cast<NpCheckCallbackFn>(trampoline);
            g_installedNpCheckCallback = true;
        }
    }
    if (checkCallbackForLib && !g_installedNpCheckCallbackForLib) {
        void* trampoline = installDetour(checkCallbackForLib,
                                         reinterpret_cast<void*>(&lsoHookNpCheckCallbackForLib),
                                         "sceNpCheckCallbackForLib");
        if (trampoline) {
            g_trampolineNpCheckCallbackForLib = reinterpret_cast<NpCheckCallbackFn>(trampoline);
            g_installedNpCheckCallbackForLib = true;
        }
    }
    if (isPlusMember && !g_installedNpIsPlusMember) {
        void* trampoline = installDetour(isPlusMember,
                                         reinterpret_cast<void*>(&lsoHookNpIsPlusMember),
                                         "sceNpIsPlusMember");
        if (trampoline) {
            g_trampolineNpIsPlusMember = reinterpret_cast<NpIsPlusMemberFn>(trampoline);
            g_installedNpIsPlusMember = true;
        }
    }
    if (getNpId && !g_installedNpGetNpId) {
        void* trampoline = installDetour(getNpId,
                                         reinterpret_cast<void*>(&lsoHookNpGetNpId),
                                         "sceNpGetNpId");
        if (trampoline) {
            g_trampolineNpGetNpId = reinterpret_cast<NpGetNpIdFn>(trampoline);
            g_installedNpGetNpId = true;
        }
    }
    if (checkReachability && !g_installedNpCheckReachability) {
        void* trampoline = installDetour(checkReachability,
                                         reinterpret_cast<void*>(&lsoHookNpCheckNpReachability),
                                         "sceNpCheckNpReachability");
        if (trampoline) {
            g_trampolineNpCheckReachability = reinterpret_cast<NpCheckReqUserFn>(trampoline);
            g_installedNpCheckReachability = true;
        }
    }
}

bool g_installedNpGetState = false;
bool g_installedNpGetReachability = false;
bool g_installedNpHasSignedUp = false;
bool g_installedNpCheckPlus = false;
bool g_installedNpPollAsync = false;
bool g_installedNpWaitAsync = false;
bool g_installedNpGetAccountIdA = false;
bool g_installedNpGetOnlineId = false;
bool g_installedNpIntGetSigninState = false;
bool g_installedNpCheckAvailabilityA = false;
bool g_installedNpIntGetPlusMemberTypeNB = false;

void installNpHooks(void* getState, void* getNpReachabilityState, void* hasSignedUp,
                    void* checkPlus, void* pollAsync, void* waitAsync,
                    void* getAccountIdA, void* getOnlineId,
                    void* managerIntGetSigninState, void* checkNpAvailabilityA,
                    void* managerIntGetPlusMemberTypeNB) {
    if (getState && !g_installedNpGetState) {
        void* trampoline = installDetour(getState,
                                         reinterpret_cast<void*>(&lsoHookNpGetState),
                                         "sceNpGetState");
        if (trampoline) {
            g_trampolineNpGetState = reinterpret_cast<NpGetStateFn>(trampoline);
            g_installedNpGetState = true;
        }
    }
    if (getNpReachabilityState && !g_installedNpGetReachability) {
        void* trampoline = installDetour(getNpReachabilityState,
                                         reinterpret_cast<void*>(&lsoHookNpGetNpReachabilityState),
                                         "sceNpGetNpReachabilityState");
        if (trampoline) {
            g_trampolineNpGetReachability = reinterpret_cast<NpGetStateFn>(trampoline);
            g_installedNpGetReachability = true;
        }
    }
    if (hasSignedUp && !g_installedNpHasSignedUp) {
        void* trampoline = installDetour(hasSignedUp,
                                         reinterpret_cast<void*>(&lsoHookNpHasSignedUp),
                                         "sceNpHasSignedUp");
        if (trampoline) {
            g_trampolineNpHasSignedUp = reinterpret_cast<NpHasSignedUpFn>(trampoline);
            g_installedNpHasSignedUp = true;
        }
    }
    if (checkPlus && !g_installedNpCheckPlus) {
        void* trampoline = installDetour(checkPlus,
                                         reinterpret_cast<void*>(&lsoHookNpCheckPlus),
                                         "sceNpCheckPlus");
        // The trampoline is kept for symmetry/logging; the hook itself
        // never calls it (the real request would hit the network).
        if (trampoline) {
            g_trampolineNpCheckPlus = reinterpret_cast<NpCheckPlusFn>(trampoline);
            g_installedNpCheckPlus = true;
        }
    }
    if (pollAsync && !g_installedNpPollAsync) {
        void* trampoline = installDetour(pollAsync,
                                         reinterpret_cast<void*>(&lsoHookNpPollAsync),
                                         "sceNpPollAsync");
        if (trampoline) {
            g_trampolineNpPollAsync = reinterpret_cast<NpPollAsyncFn>(trampoline);
            g_installedNpPollAsync = true;
        }
    }
    if (waitAsync && !g_installedNpWaitAsync) {
        void* trampoline = installDetour(waitAsync,
                                         reinterpret_cast<void*>(&lsoHookNpWaitAsync),
                                         "sceNpWaitAsync");
        if (trampoline) {
            g_trampolineNpWaitAsync = reinterpret_cast<NpPollAsyncFn>(trampoline);
            g_installedNpWaitAsync = true;
        }
    }
    if (getAccountIdA && !g_installedNpGetAccountIdA) {
        void* trampoline = installDetour(getAccountIdA,
                                         reinterpret_cast<void*>(&lsoHookNpGetAccountIdA),
                                         "sceNpGetAccountIdA");
        if (trampoline) {
            g_trampolineNpGetAccountIdA = reinterpret_cast<NpGetAccountIdAFn>(trampoline);
            g_installedNpGetAccountIdA = true;
        }
    }
    if (getOnlineId && !g_installedNpGetOnlineId) {
        void* trampoline = installDetour(getOnlineId,
                                         reinterpret_cast<void*>(&lsoHookNpGetOnlineId),
                                         "sceNpGetOnlineId");
        if (trampoline) {
            g_trampolineNpGetOnlineId = reinterpret_cast<NpGetOnlineIdFn>(trampoline);
            g_installedNpGetOnlineId = true;
        }
    }
    if (managerIntGetSigninState && !g_installedNpIntGetSigninState) {
        void* trampoline = installDetour(managerIntGetSigninState,
                                         reinterpret_cast<void*>(&lsoHookNpManagerIntGetSigninState),
                                         "sceNpManagerIntGetSigninState");
        if (trampoline) {
            g_trampolineNpIntGetSigninState = reinterpret_cast<NpGetStateFn>(trampoline);
            g_installedNpIntGetSigninState = true;
        }
    }
    if (checkNpAvailabilityA && !g_installedNpCheckAvailabilityA) {
        void* trampoline = installDetour(checkNpAvailabilityA,
                                         reinterpret_cast<void*>(&lsoHookNpCheckNpAvailabilityA),
                                         "sceNpCheckNpAvailabilityA");
        if (trampoline) {
            g_trampolineNpCheckAvailabilityA = reinterpret_cast<NpCheckAvailabilityAFn>(trampoline);
            g_installedNpCheckAvailabilityA = true;
        }
    }
    if (managerIntGetPlusMemberTypeNB && !g_installedNpIntGetPlusMemberTypeNB) {
        void* trampoline = installDetour(managerIntGetPlusMemberTypeNB,
                                         reinterpret_cast<void*>(&lsoHookNpManagerIntGetPlusMemberTypeNB),
                                         "sceNpManagerIntGetPlusMemberTypeNB");
        if (trampoline) {
            g_trampolineNpIntGetPlusMemberTypeNB = reinterpret_cast<NpIntGetPlusMemberTypeNBFn>(trampoline);
            g_installedNpIntGetPlusMemberTypeNB = true;
        }
    }
}

// ---- NP auth codes (libSceNpAuth) + UserService sign-in ----
//
// The ROS ticket flow needs a PSN authorization code from
// sceNpAuthGetAuthorizationCode{,A,V3}. Offline that call fails and the
// game stops at its PSN login prompt before ever calling CreateTicketNp3
// (on-console log build y: GetOnlineId + CheckCallback seen, zero ROS
// traffic). Answer locally with a sentinel code the embedded server
// recognizes and auto-issues against (authNp.cpp kLocalAuthSentinel);
// Poll/Wait complete through the same forced-request set as CheckPlus.
namespace {

void fillAuthCode(void* authCode) {
    if (!authCode || reinterpret_cast<std::uintptr_t>(authCode) < 0x10000) return;
    // OrbisNpAuthorizationCode { char code[129]; u8 padding[7]; }
    auto* bytes = static_cast<uint8_t*>(authCode);
    for (int i = 0; i < 136; ++i) bytes[i] = 0;
    const char* sentinel = "LSO-LOCAL-AUTH";
    for (int i = 0; sentinel[i] != '\0' && i < 129; ++i) {
        bytes[i] = static_cast<uint8_t>(sentinel[i]);
    }
}

using NpAuthCreateRequestFn = int (*)(void);
using NpAuthCreateAsyncRequestFn = int (*)(const void* param);
using NpAuthGetCodeFn = int (*)(int32_t reqId, const void* param, void* authCode, int32_t* issuerId);
using NpAuthGetCodeNoIssuerFn = int (*)(int32_t reqId, const void* param, void* authCode);
using NpAuthGetTokenFn = int (*)(int32_t reqId, const void* param, void* idToken);
using NpAuthPollFn = int (*)(int32_t reqId, int32_t* result);

NpAuthCreateRequestFn g_trampolineNpAuthCreateRequest = nullptr;
NpAuthCreateAsyncRequestFn g_trampolineNpAuthCreateAsyncRequest = nullptr;
NpAuthGetCodeFn g_trampolineNpAuthGetCodeA = nullptr;
NpAuthGetCodeFn g_trampolineNpAuthGetCodeV3 = nullptr;
NpAuthGetCodeNoIssuerFn g_trampolineNpAuthGetCode = nullptr;
NpAuthGetTokenFn g_trampolineNpAuthGetToken = nullptr;
NpAuthGetTokenFn g_trampolineNpAuthGetTokenA = nullptr;
NpAuthGetTokenFn g_trampolineNpAuthGetTokenV3 = nullptr;
NpAuthPollFn g_trampolineNpAuthPollAsync = nullptr;
NpAuthPollFn g_trampolineNpAuthWaitAsync = nullptr;

} // namespace

extern "C" int lsoHookNpAuthCreateRequest() {
    logNpCall("sceNpAuthCreateRequest", 0);
    if (!g_trampolineNpAuthCreateRequest) return -1;
    return g_trampolineNpAuthCreateRequest();
}

extern "C" int lsoHookNpAuthCreateAsyncRequest(const void* param) {
    logNpCall("sceNpAuthCreateAsyncRequest", 0);
    if (!g_trampolineNpAuthCreateAsyncRequest) return -1;
    return g_trampolineNpAuthCreateAsyncRequest(param);
}

extern "C" int lsoHookNpAuthGetAuthorizationCodeA(int32_t reqId, const void* param,
                                                  void* authCode, int32_t* issuerId) {
    (void)param;
    fillAuthCode(authCode);
    if (issuerId && reinterpret_cast<std::uintptr_t>(issuerId) >= 0x10000) *issuerId = 1;
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpAuthGetAuthorizationCodeA forced reqId", reqId);
    return 0;
}

extern "C" int lsoHookNpAuthGetAuthorizationCodeV3(int32_t reqId, const void* param,
                                                   void* authCode, int32_t* issuerId) {
    (void)param;
    fillAuthCode(authCode);
    if (issuerId && reinterpret_cast<std::uintptr_t>(issuerId) >= 0x10000) *issuerId = 1;
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpAuthGetAuthorizationCodeV3 forced reqId", reqId);
    return 0;
}

extern "C" int lsoHookNpAuthGetAuthorizationCode(int32_t reqId, const void* param, void* authCode) {
    (void)param;
    fillAuthCode(authCode);
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpAuthGetAuthorizationCode forced reqId", reqId);
    return 0;
}

extern "C" int lsoHookNpAuthGetIdToken(int32_t reqId, const void* param, void* idToken) {
    (void)param;
    if (idToken && reinterpret_cast<std::uintptr_t>(idToken) >= 0x10000) {
        auto* bytes = static_cast<uint8_t*>(idToken);
        for (int i = 0; i < 4104; ++i) bytes[i] = 0; // OrbisNpIdToken { char token[4097]; pad[7] }
        const char* token = "LSO-LOCAL-TOKEN";
        for (int i = 0; token[i] != '\0' && i < 4097; ++i) bytes[i] = static_cast<uint8_t>(token[i]);
    }
    noteForcedPlusRequest(reqId);
    logNpCall("sceNpAuthGetIdToken forced reqId", reqId);
    return 0;
}

extern "C" int lsoHookNpAuthPollAsync(int32_t reqId, int32_t* result) {
    if (wasForcedPlusRequest(reqId)) {
        if (result) *result = 0;
        return 0;
    }
    logNpCall("sceNpAuthPollAsync passthrough reqId", reqId);
    if (!g_trampolineNpAuthPollAsync) return -1;
    return g_trampolineNpPollAsync(reqId, result);
}

extern "C" int lsoHookNpAuthWaitAsync(int32_t reqId, int32_t* result) {
    if (wasForcedPlusRequest(reqId)) {
        if (result) *result = 0;
        return 0;
    }
    logNpCall("sceNpAuthWaitAsync passthrough reqId", reqId);
    if (!g_trampolineNpAuthWaitAsync) return -1;
    return g_trampolineNpAuthWaitAsync(reqId, result);
}

bool g_installedNpAuthCreateRequest = false;
bool g_installedNpAuthCreateAsyncRequest = false;
bool g_installedNpAuthGetCode = false;
bool g_installedNpAuthGetCodeA = false;
bool g_installedNpAuthGetCodeV3 = false;
bool g_installedNpAuthGetToken = false;
bool g_installedNpAuthGetTokenA = false;
bool g_installedNpAuthGetTokenV3 = false;
bool g_installedNpAuthPollAsync = false;
bool g_installedNpAuthWaitAsync = false;

void installNpAuthHooks(void* createRequest, void* createAsyncRequest,
                        void* getAuthorizationCode, void* getAuthorizationCodeA,
                        void* getAuthorizationCodeV3, void* getIdToken, void* getIdTokenA,
                        void* getIdTokenV3, void* pollAsync, void* waitAsync) {
    if (createRequest && !g_installedNpAuthCreateRequest) {
        void* trampoline = installDetour(createRequest,
                                         reinterpret_cast<void*>(&lsoHookNpAuthCreateRequest),
                                         "sceNpAuthCreateRequest");
        if (trampoline) {
            g_trampolineNpAuthCreateRequest = reinterpret_cast<NpAuthCreateRequestFn>(trampoline);
            g_installedNpAuthCreateRequest = true;
        }
    }
    if (createAsyncRequest && !g_installedNpAuthCreateAsyncRequest) {
        void* trampoline = installDetour(createAsyncRequest,
                                         reinterpret_cast<void*>(&lsoHookNpAuthCreateAsyncRequest),
                                         "sceNpAuthCreateAsyncRequest");
        if (trampoline) {
            g_trampolineNpAuthCreateAsyncRequest = reinterpret_cast<NpAuthCreateAsyncRequestFn>(trampoline);
            g_installedNpAuthCreateAsyncRequest = true;
        }
    }
    if (getAuthorizationCode && !g_installedNpAuthGetCode) {
        void* trampoline = installDetour(getAuthorizationCode,
                                         reinterpret_cast<void*>(&lsoHookNpAuthGetAuthorizationCode),
                                         "sceNpAuthGetAuthorizationCode");
        if (trampoline) {
            g_trampolineNpAuthGetCode = reinterpret_cast<NpAuthGetCodeNoIssuerFn>(trampoline);
            g_installedNpAuthGetCode = true;
        }
    }
    if (getAuthorizationCodeA && !g_installedNpAuthGetCodeA) {
        void* trampoline = installDetour(getAuthorizationCodeA,
                                         reinterpret_cast<void*>(&lsoHookNpAuthGetAuthorizationCodeA),
                                         "sceNpAuthGetAuthorizationCodeA");
        if (trampoline) {
            g_trampolineNpAuthGetCodeA = reinterpret_cast<NpAuthGetCodeFn>(trampoline);
            g_installedNpAuthGetCodeA = true;
        }
    }
    if (getAuthorizationCodeV3 && !g_installedNpAuthGetCodeV3) {
        void* trampoline = installDetour(getAuthorizationCodeV3,
                                         reinterpret_cast<void*>(&lsoHookNpAuthGetAuthorizationCodeV3),
                                         "sceNpAuthGetAuthorizationCodeV3");
        if (trampoline) {
            g_trampolineNpAuthGetCodeV3 = reinterpret_cast<NpAuthGetCodeFn>(trampoline);
            g_installedNpAuthGetCodeV3 = true;
        }
    }
    if (getIdToken && !g_installedNpAuthGetToken) {
        void* trampoline = installDetour(getIdToken,
                                         reinterpret_cast<void*>(&lsoHookNpAuthGetIdToken),
                                         "sceNpAuthGetIdToken");
        if (trampoline) {
            g_trampolineNpAuthGetToken = reinterpret_cast<NpAuthGetTokenFn>(trampoline);
            g_installedNpAuthGetToken = true;
        }
    }
    if (getIdTokenA && !g_installedNpAuthGetTokenA) {
        void* trampoline = installDetour(getIdTokenA,
                                         reinterpret_cast<void*>(&lsoHookNpAuthGetIdToken),
                                         "sceNpAuthGetIdTokenA");
        if (trampoline) {
            g_trampolineNpAuthGetTokenA = reinterpret_cast<NpAuthGetTokenFn>(trampoline);
            g_installedNpAuthGetTokenA = true;
        }
    }
    if (getIdTokenV3 && !g_installedNpAuthGetTokenV3) {
        void* trampoline = installDetour(getIdTokenV3,
                                         reinterpret_cast<void*>(&lsoHookNpAuthGetIdToken),
                                         "sceNpAuthGetIdTokenV3");
        if (trampoline) {
            g_trampolineNpAuthGetTokenV3 = reinterpret_cast<NpAuthGetTokenFn>(trampoline);
            g_installedNpAuthGetTokenV3 = true;
        }
    }
    if (pollAsync && !g_installedNpAuthPollAsync) {
        void* trampoline = installDetour(pollAsync,
                                         reinterpret_cast<void*>(&lsoHookNpAuthPollAsync),
                                         "sceNpAuthPollAsync");
        if (trampoline) {
            g_trampolineNpAuthPollAsync = reinterpret_cast<NpAuthPollFn>(trampoline);
            g_installedNpAuthPollAsync = true;
        }
    }
    if (waitAsync && !g_installedNpAuthWaitAsync) {
        void* trampoline = installDetour(waitAsync,
                                         reinterpret_cast<void*>(&lsoHookNpAuthWaitAsync),
                                         "sceNpAuthWaitAsync");
        if (trampoline) {
            g_trampolineNpAuthWaitAsync = reinterpret_cast<NpAuthPollFn>(trampoline);
            g_installedNpAuthWaitAsync = true;
        }
    }
}

// ---- UserService sign-in (libSceUserService) ----
// The NP manager derives its state from UserService login events; some
// titles also query UserService directly. Force a signed-in reading and
// synthesize one LOGIN event for sceUserServiceGetEvent pollers.
namespace {

using UserServiceGetEventFn = int (*)(void* event);
using UserServiceGetSigninStateFn = int (*)(int32_t userId, int32_t* state);
using UserServiceIsLoggedInFn = int (*)(int32_t userId);
using UserServiceGetNpAccountIdFn = int (*)(int32_t userId, uint64_t* accountId);

UserServiceGetEventFn g_trampolineUserGetEvent = nullptr;
UserServiceGetSigninStateFn g_trampolineUserGetSigninState = nullptr;
UserServiceIsLoggedInFn g_trampolineUserIsLoggedIn = nullptr;
UserServiceGetNpAccountIdFn g_trampolineUserGetNpAccountId = nullptr;
bool g_userLoginEventDelivered = false;
// Diagnostic switch (marker file /data/lso/no_user_login_event, read once
// when the UserService hooks install): skip fabricating the LOGIN event.
bool g_skipSyntheticLogin = false;

} // namespace

extern "C" int lsoHookUserServiceGetEvent(void* event) {
    int rc = -1;
    if (g_trampolineUserGetEvent) rc = g_trampolineUserGetEvent(event);
    if (rc != 0 && !g_userLoginEventDelivered && !g_skipSyntheticLogin && event &&
        reinterpret_cast<std::uintptr_t>(event) >= 0x10000) {
        // OrbisUserServiceEvent { int32 type; int32 userId } — LOGIN = 0.
        auto* words = static_cast<int32_t*>(event);
        words[0] = 0;
        words[1] = g_haveNpUserId ? g_lastNpUserId : 0x10000000;
        g_userLoginEventDelivered = true;
        logNpCall("sceUserServiceGetEvent synthetic LOGIN uid", words[1]);
        return 0;
    }
    logNpCall("sceUserServiceGetEvent rc", rc);
    return rc;
}

extern "C" int lsoHookUserServiceGetSigninState(int32_t userId, int32_t* state) {
    noteNpUserId(userId);
    int rc = -1;
    int32_t orig = 999;
    if (g_trampolineUserGetSigninState) {
        rc = g_trampolineUserGetSigninState(userId, state);
        if (state) orig = *state;
    }
    if (state) *state = 1; // signed in (value confirmed via orig log next round)
    logNpCall("sceUserServiceGetSigninState orig", orig);
    return 0;
}

extern "C" int lsoHookUserServiceIsLoggedIn(int32_t userId) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineUserIsLoggedIn) rc = g_trampolineUserIsLoggedIn(userId);
    logNpCall("sceUserServiceIsLoggedIn orig", rc);
    return 1;
}

extern "C" int lsoHookUserServiceGetNpAccountId(int32_t userId, uint64_t* accountId) {
    noteNpUserId(userId);
    int rc = -1;
    if (g_trampolineUserGetNpAccountId) rc = g_trampolineUserGetNpAccountId(userId, accountId);
    if (accountId && (rc != 0 || *accountId == 0)) {
        *accountId = 0x4C534F4C4F43414CULL; // "LSOLOCAL"
        rc = 0;
    }
    logNpCall("sceUserServiceGetNpAccountId rc", rc);
    return rc;
}

bool g_installedUserGetEvent = false;
bool g_installedUserGetSigninState = false;
bool g_installedUserIsLoggedIn = false;
bool g_installedUserGetNpAccountId = false;

void installUserServiceHooks(void* getEvent, void* getSigninState, void* isLoggedIn,
                             void* getNpAccountId) {
    static bool loginSwitchRead = false;
    if (!loginSwitchRead) {
        loginSwitchRead = true;
        g_skipSyntheticLogin = fileExists("/data/lso/no_user_login_event");
        log(std::string("user switches: skip_synthetic_login=") + (g_skipSyntheticLogin ? "on" : "off"));
    }
    if (getEvent && !g_installedUserGetEvent) {
        void* trampoline = installDetour(getEvent,
                                         reinterpret_cast<void*>(&lsoHookUserServiceGetEvent),
                                         "sceUserServiceGetEvent");
        if (trampoline) {
            g_trampolineUserGetEvent = reinterpret_cast<UserServiceGetEventFn>(trampoline);
            g_installedUserGetEvent = true;
        }
    }
    if (getSigninState && !g_installedUserGetSigninState) {
        void* trampoline = installDetour(getSigninState,
                                         reinterpret_cast<void*>(&lsoHookUserServiceGetSigninState),
                                         "sceUserServiceGetSigninState");
        if (trampoline) {
            g_trampolineUserGetSigninState = reinterpret_cast<UserServiceGetSigninStateFn>(trampoline);
            g_installedUserGetSigninState = true;
        }
    }
    if (isLoggedIn && !g_installedUserIsLoggedIn) {
        void* trampoline = installDetour(isLoggedIn,
                                         reinterpret_cast<void*>(&lsoHookUserServiceIsLoggedIn),
                                         "sceUserServiceIsLoggedIn");
        if (trampoline) {
            g_trampolineUserIsLoggedIn = reinterpret_cast<UserServiceIsLoggedInFn>(trampoline);
            g_installedUserIsLoggedIn = true;
        }
    }
    if (getNpAccountId && !g_installedUserGetNpAccountId) {
        void* trampoline = installDetour(getNpAccountId,
                                         reinterpret_cast<void*>(&lsoHookUserServiceGetNpAccountId),
                                         "sceUserServiceGetNpAccountId");
        if (trampoline) {
            g_trampolineUserGetNpAccountId = reinterpret_cast<UserServiceGetNpAccountIdFn>(trampoline);
            g_installedUserGetNpAccountId = true;
        }
    }
}

} // namespace lso::ps4

#endif // __ORBIS__