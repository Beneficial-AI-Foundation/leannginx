/*
  SO_REUSEPORT bind for Std.Async TCP servers: a stopgap until Lean has `Server.bindReusePort`
  (leanprover/lean4#16687). It is the runtime's own `lean_uv_tcp_bind` (src/runtime/uv/tcp.cpp)
  with the libuv flag UV_TCP_REUSEPORT instead of 0, so several worker processes can listen on
  the same port and the kernel spreads connections over them.

  It reaches into private runtime internals, so it is tied to one Lean version:
    - the layout of `lean_uv_tcp_socket_object` (v4.36: first field `uv_tcp_t m_uv_tcp`, the
      libuv handle itself, embedded; v4.35 had a pointer `uv_tcp_t* m_uv_tcp` there; see
      src/runtime/uv/tcp.h of each version);
    - the event-loop lock: v4.36 `lean::event_loop::lock()`/`unlock()` on `lean::global_ev`
      (src/runtime/uv/event_loop.h; v4.35 had free functions `lean::event_loop_lock(event_loop_t*)`)
      and `lean::lean_socket_address_to_sockaddr_storage` (C++ symbols, reached by their mangled
      names; a member function takes `this` as its first argument, as the free functions did);
    - libuv's `uv_tcp_open`/`uv_tcp_bind` (linked into every Lean program; no uv.h in the toolchain).
  The #error below stops the build on any other Lean version: re-check those, then bump it.
*/
#include <lean/lean.h>
#include <lean/version.h>

#if !(LEAN_VERSION_MAJOR == 4 && LEAN_VERSION_MINOR == 36)
#error "c/reuseport.c is written against the Lean v4.36 runtime internals; re-check them before using another version"
#endif

#define LNGINX_STR2(x) #x
#define LNGINX_STR(x) LNGINX_STR2(x)
#define LNGINX_CXX(sym) __asm__(LNGINX_STR(__USER_LABEL_PREFIX__) sym)

extern char lnginx_global_ev LNGINX_CXX("_ZN4lean9global_evE");
void lnginx_event_loop_lock(void *) LNGINX_CXX("_ZN4lean10event_loop4lockEv");
void lnginx_event_loop_unlock(void *) LNGINX_CXX("_ZN4lean10event_loop6unlockEv");
void lnginx_to_sockaddr(lean_object *, void *)
  LNGINX_CXX("_ZN4lean39lean_socket_address_to_sockaddr_storageEP11lean_objectP16sockaddr_storage");

lean_object * lean_decode_uv_error(int errnum, lean_object * fname);
int uv_tcp_open(void * handle, int sock);
int uv_tcp_bind(void * handle, const void * addr, unsigned int flags);

/* struct sockaddr_storage: 128 bytes, 8-aligned; the toolchain clang has no system headers
   (-nostdinc), so the few libc declarations needed are spelled out here */
typedef struct { _Alignas(8) unsigned char bytes[128]; } lnginx_sockaddr_storage;

/* v4.36 `lean_uv_tcp_socket_object` starts with the libuv handle `uv_tcp_t m_uv_tcp` itself, so
   the handle's address is the object's address */
#define LNGINX_UV_TCP(sock) ((void *)lean_get_external_data(sock))

#ifdef __linux__
/* The bundled libuv is 1.48 on Linux (UV_TCP_REUSEPORT arrived in 1.49), so the socket is made
   here with SO_REUSEPORT set and handed to libuv with uv_tcp_open; uv_tcp_bind then uses it. */
int socket(int domain, int type, int protocol);
int setsockopt(int fd, int level, int name, const void * value, unsigned int len);
int close(int fd);
int * __errno_location(void);
#define LNGINX_SOCK_STREAM 1
#define LNGINX_SOCK_CLOEXEC 02000000
#define LNGINX_SOL_SOCKET 1
#define LNGINX_SO_REUSEPORT 15

/* LeanNginx.bindReusePort (socket : @& Std.Internal.UV.TCP.Socket) (addr : @& SocketAddress) : IO Unit

   Contract. Pre: `server` is a fresh, unbound Std.Async TCP socket of this process (made by
   `TCP.Socket.mk`); `addr` is a socket address. Post, on success: the socket's libuv handle owns
   a new TCP socket of `addr`'s family with SO_REUSEPORT and close-on-exec
   set, bound to `addr`; nothing else is changed, and the caller listens on it as on any bound
   Std.Async socket. On failure: an IO error with the errno, no descriptor is leaked (the socket
   made here is closed if setsockopt fails; once handed to libuv it belongs to the handle), and
   the handle is left for the runtime to free. It touches no Lean object other than reading its
   two arguments, and holds the event-loop lock while it calls libuv. */
LEAN_EXPORT lean_obj_res lnginx_tcp_bind_reuseport(b_lean_obj_arg server, b_lean_obj_arg addr) {
    void * h = LNGINX_UV_TCP(server);
    lnginx_sockaddr_storage sa;
    lnginx_to_sockaddr(addr, &sa);
    unsigned short family = *(unsigned short *)sa.bytes; /* sa_family_t, first field on Linux */
    int fd = socket(family, LNGINX_SOCK_STREAM | LNGINX_SOCK_CLOEXEC, 0);
    if (fd < 0) return lean_io_result_mk_error(lean_decode_uv_error(-*__errno_location(), NULL));
    int one = 1;
    if (setsockopt(fd, LNGINX_SOL_SOCKET, LNGINX_SO_REUSEPORT, &one, sizeof one) < 0) {
        int e = *__errno_location(); close(fd);
        return lean_io_result_mk_error(lean_decode_uv_error(-e, NULL));
    }
    lnginx_event_loop_lock(&lnginx_global_ev);
    int r = uv_tcp_open(h, fd);
    if (r == 0) r = uv_tcp_bind(h, &sa, 0);
    lnginx_event_loop_unlock(&lnginx_global_ev);
    if (r < 0) return lean_io_result_mk_error(lean_decode_uv_error(r, NULL));
    return lean_io_result_mk_ok(lean_box(0));
}
#else
LEAN_EXPORT lean_obj_res lnginx_tcp_bind_reuseport(b_lean_obj_arg server, b_lean_obj_arg addr) {
    (void)server; (void)addr;
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("SO_REUSEPORT load balancing is only supported on Linux")));
}
#endif

/* ---------------------------------------------------------------------------------------------
   send_timeout: libuv (and so Std.Async) cannot cancel a pending write, and a client that stops
   reading leaves it pending forever. `lnginx_tcp_abort` makes the kernel fail it instead: it
   sets SO_LINGER {on, 0} (the eventual close sends RST and drops unsent data) and shuts the socket
   down both ways. The socket then polls writable, libuv's next write attempt fails with EPIPE,
   the write's promise resolves with an error and the connection task closes the socket as usual.
   The handle itself is left to the runtime (closing it here would close it twice). */
int uv_fileno(const void * handle, int * fd);
#ifndef __linux__
int setsockopt(int fd, int level, int name, const void * value, unsigned int len);
#endif
int shutdown(int fd, int how);
#ifdef __linux__
#define LNGINX_SOL_SOCKET_ 1
#define LNGINX_SO_LINGER 13
#else
#define LNGINX_SOL_SOCKET_ 0xffff
#define LNGINX_SO_LINGER 0x0080
#endif
typedef struct { int l_onoff; int l_linger; } lnginx_linger;

/* LeanNginx.abortSocket (socket : @& Std.Internal.UV.TCP.Socket) : IO Unit

   Contract. Pre: `sock` is a Std.Async TCP socket of this process (open or already closed).
   Post: if the handle still has a descriptor, SO_LINGER is {on, 0} on it and it is shut down
   for reading and writing, so every pending and later read or write on it fails; otherwise
   nothing. It never fails, never closes or frees the descriptor or the handle (the runtime does
   that, once), touches no Lean object other than reading its argument, and holds the event-loop
   lock while it calls libuv. */
LEAN_EXPORT lean_obj_res lnginx_tcp_abort(b_lean_obj_arg sock) {
    void * h = LNGINX_UV_TCP(sock);
    lnginx_event_loop_lock(&lnginx_global_ev);
    int fd = -1;
    if (uv_fileno(h, &fd) == 0 && fd >= 0) {
        lnginx_linger l = { 1, 0 };
        setsockopt(fd, LNGINX_SOL_SOCKET_, LNGINX_SO_LINGER, &l, sizeof l);
        shutdown(fd, 2 /* SHUT_RDWR */);
    }
    lnginx_event_loop_unlock(&lnginx_global_ev);
    return lean_io_result_mk_ok(lean_box(0));
}
