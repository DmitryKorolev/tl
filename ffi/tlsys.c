/*
 * tlsys.c — the native primitives shim (ADR-0019).
 *
 * Mechanism only: OS primitives the pinned Lean toolchain cannot express or
 * does not contractually guarantee — no-follow opens (walked component by
 * component, so a symlink at ANY path component is refused, ADR-0015 §6),
 * fsync (F_FULLFSYNC on Darwin, where plain fsync stops at the drive cache),
 * fd locks, OS CSPRNG entropy, the ownership check, and the release tool's
 * capability-anchored atomic replacement. Product policy lives in tested Lean
 * above this (`Tl/Store/Sys.lean` and its callers). The release primitive also
 * owns its syscall sequencing, retry loops and numeric observation row;
 * `release/Write.lean` validates the input capability and decides what that
 * observation means to a command.
 *
 * The two sides are separate surfaces on purpose. `tl_sys_*` is the product's;
 * `tl_release_*` is release administration's, which ADR-0028 keeps out of the
 * product TCB. A release-side binding to a `tl_sys_*` symbol would put one
 * inside the other, and the drift gate refuses it.
 *
 * The shim owns its file descriptors end to end and touches no Lean runtime
 * internals beyond the documented FFI surface (lean.h), so toolchain bumps
 * cannot break it. Errors surface as IO userError strings of the fixed shape
 * "tlsys:<op>:<ERRNO-NAME>: <detail>"; the Lean side branches on the token.
 *
 * POSIX is the gating, fully-tested path (Linux, macOS, Windows-via-WSL —
 * ADR-0006/0015 §7). Native Win32 is deferred and undistributed: deliberately
 * not implemented here; building for it yields honest unsupported errors,
 * never a silently weaker primitive.
 */
#include <lean/lean.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>

#ifdef _WIN32

static lean_obj_res tl_sys_unsupported(const char *op) {
    char buf[256];
    snprintf(buf, sizeof buf,
             "tlsys:%s:ENOSYS: native Windows is not supported — the Win32 primitives are "
             "unimplemented (ADR-0006); run tl under WSL2", op);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

#ifdef TL_TEST_HOOKS
LEAN_EXPORT lean_obj_res tl_test_arm_lock_notice(lean_obj_arg w) {
    (void)w; return tl_sys_unsupported("lock_notice");
}
LEAN_EXPORT lean_obj_res tl_test_unowned_truncate(b_lean_obj_arg base, b_lean_obj_arg rel, lean_obj_arg w) {
    (void)base; (void)rel; (void)w; return tl_sys_unsupported("unowned_truncate");
}
LEAN_EXPORT lean_obj_res tl_test_zero_write(lean_obj_arg w) {
    (void)w; return tl_sys_unsupported("zero_write");
}
#endif

LEAN_EXPORT lean_obj_res tl_sys_open(b_lean_obj_arg base, b_lean_obj_arg rel, uint32_t flags, lean_obj_arg w) {
    (void)base; (void)rel; (void)flags; (void)w; return tl_sys_unsupported("open");
}
LEAN_EXPORT lean_obj_res tl_sys_open_import(b_lean_obj_arg path, lean_obj_arg w) {
    (void)path; (void)w; return tl_sys_unsupported("open_import");
}
LEAN_EXPORT lean_obj_res tl_sys_read_import(uint32_t fd, uint32_t count, lean_obj_arg w) {
    (void)fd; (void)count; (void)w; return tl_sys_unsupported("read_import");
}

LEAN_EXPORT lean_obj_res tl_sys_read_all(uint32_t fd, lean_obj_arg w) {
    (void)fd; (void)w; return tl_sys_unsupported("read_all");
}
LEAN_EXPORT lean_obj_res tl_sys_truncate(uint32_t fd, uint64_t length, uint64_t expected, lean_obj_arg w) {
    (void)fd; (void)length; (void)expected; (void)w; return tl_sys_unsupported("truncate");
}
LEAN_EXPORT lean_obj_res tl_sys_write_all(uint32_t fd, b_lean_obj_arg data, lean_obj_arg w) {
    (void)fd; (void)data; (void)w; return tl_sys_unsupported("write_all");
}
LEAN_EXPORT lean_obj_res tl_sys_sync(uint32_t fd, lean_obj_arg w) {
    (void)fd; (void)w; return tl_sys_unsupported("sync");
}
LEAN_EXPORT lean_obj_res tl_sys_sync_probe(uint8_t has_full, b_lean_obj_arg script, lean_obj_arg w) {
    (void)has_full; (void)script; (void)w; return tl_sys_unsupported("sync");
}
LEAN_EXPORT lean_obj_res tl_sys_has_full_barrier(lean_obj_arg w) {
    (void)w; return tl_sys_unsupported("sync");
}
LEAN_EXPORT lean_obj_res tl_sys_try_lock(uint32_t fd, uint8_t exclusive, lean_obj_arg w) {
    (void)fd; (void)exclusive; (void)w; return tl_sys_unsupported("try_lock");
}
LEAN_EXPORT lean_obj_res tl_sys_unlock(uint32_t fd, lean_obj_arg w) {
    (void)fd; (void)w; return tl_sys_unsupported("unlock");
}
LEAN_EXPORT lean_obj_res tl_sys_entropy(uint32_t n, lean_obj_arg w) {
    (void)n; (void)w; return tl_sys_unsupported("entropy");
}
LEAN_EXPORT lean_obj_res tl_sys_owned_by_caller(uint32_t fd, lean_obj_arg w) {
    (void)fd; (void)w; return tl_sys_unsupported("owned_by_caller");
}
LEAN_EXPORT lean_obj_res tl_sys_terminate_group(uint32_t group, lean_obj_arg w) {
    (void)group; (void)w; return tl_sys_unsupported("terminate_group");
}
LEAN_EXPORT lean_obj_res tl_sys_close(uint32_t fd, lean_obj_arg w) {
    (void)fd; (void)w; return tl_sys_unsupported("close");
}
LEAN_EXPORT lean_obj_res tl_sys_mkdir(b_lean_obj_arg base, b_lean_obj_arg rel, lean_obj_arg w) {
    (void)base; (void)rel; (void)w; return tl_sys_unsupported("mkdir");
}
LEAN_EXPORT lean_obj_res tl_release_write_atomic(b_lean_obj_arg base, b_lean_obj_arg components,
                                          b_lean_obj_arg contents, lean_obj_arg w) {
    (void)base; (void)components; (void)contents; (void)w;
    return tl_sys_unsupported("release_write_atomic");
}

#else /* POSIX */
#include <signal.h>

#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/types.h>
#if defined(__APPLE__) || defined(__linux__)
#include <sys/random.h>
#endif

/* Synthetic token for the ADR-0015 §6 ownership refusal (no errno fits). */
#define TL_E_NOTOWNED (-9001)
/* Synthetic token for a barrier probe whose script ran out (test-only, below). */
#define TL_E_SCRIPT (-9002)

static const char *tl_errno_name(int e) {
    if (e == TL_E_NOTOWNED) return "ENOTOWNED";
    if (e == TL_E_SCRIPT) return "ESCRIPT";
    switch (e) {
    case ELOOP: return "ELOOP";
    case EEXIST: return "EEXIST";
    case ENOENT: return "ENOENT";
    case EACCES: return "EACCES";
    case EPERM: return "EPERM";
    case ENOTDIR: return "ENOTDIR";
    case EISDIR: return "EISDIR";
    case EINVAL: return "EINVAL";
    case EAGAIN: return "EAGAIN";
#if EWOULDBLOCK != EAGAIN
    case EWOULDBLOCK: return "EWOULDBLOCK";
#endif
    case EINTR: return "EINTR";
    case ENOMEM: return "ENOMEM";
    case EMFILE: return "EMFILE";
    case EBADF: return "EBADF";
    case EIO: return "EIO";
    case EOVERFLOW: return "EOVERFLOW";
    /* The conditions a flush reports. A deferred write failure surfaces at the
       barrier rather than at `write`, so these are the names a durability
       refusal is read by; without them ENOSPC is indistinguishable from any
       other unnamed errno. */
    case ENOSPC: return "ENOSPC";
    case EROFS: return "EROFS";
    case ENXIO: return "ENXIO";
    case ENODEV: return "ENODEV";
    case ENOTSUP: return "ENOTSUP";
#if defined(EOPNOTSUPP) && EOPNOTSUPP != ENOTSUP
    case EOPNOTSUPP: return "EOPNOTSUPP";
#endif
    case ENOTTY: return "ENOTTY";
#ifdef EDQUOT
    case EDQUOT: return "EDQUOT";
#endif
    default: return "EOTHER";
    }
}

static lean_obj_res tl_sys_err(const char *op, int e) {
    char buf[512];
    const char *detail;
    if (e == TL_E_NOTOWNED) detail = "path component not owned by the caller";
    else if (e == TL_E_SCRIPT) detail = "barrier probe script exhausted";
    else detail = strerror(e);
    snprintf(buf, sizeof buf, "tlsys:%s:%s: %s", op, tl_errno_name(e), detail);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

/* Flag bits — keep in sync with Tl/Store/Sys.lean. */
#define TL_F_WRITE 1u
#define TL_F_APPEND 2u
#define TL_F_CREATE_EXCL 4u
#define TL_F_TRUNCATE 8u
#define TL_F_DIRECTORY 16u
#define TL_F_CREATE 32u

/* The ADR-0015 §6 ownership check, applied to every opened component. */
static int tl_owned_by_caller(int fd) {
    struct stat st;
    if (fstat(fd, &st) != 0) return -1;
    return st.st_uid == geteuid() ? 1 : 0;
}

/*
 * Open `rel` under the directory `base`, refusing a symlink at ANY `rel`
 * component (openat(O_NOFOLLOW) per component) AND refusing any component
 * not owned by the caller (ADR-0015 §6 — the check rides every open, so no
 * caller can forget it). The base itself keeps NORMAL symlink/ownership
 * semantics — the §6 discipline is scoped to the `.tl` components; a repo
 * root reached through a symlinked ancestor (a macOS /var temp dir, a
 * symlinked home) is legitimate. An empty base means the current directory.
 * Returns the fd, or -1 with *err_out set (TL_E_NOTOWNED for ownership).
 */
static int tl_open_walk(const char *base, const char *rel, int final_flags, int (*owned_by_caller)(int), int *err_out) {
    if (rel[0] == '\0') { *err_out = EINVAL; return -1; }
    char *dup = strdup(rel);
    if (!dup) { *err_out = ENOMEM; return -1; }
    int dirfd = AT_FDCWD;
    if (base[0] != '\0') {
        dirfd = open(base, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        if (dirfd < 0) { *err_out = errno; free(dup); return -1; }
    }
    char *save = NULL;
    char *tok = strtok_r(dup, "/", &save);
    if (!tok) { *err_out = EINVAL; free(dup); if (dirfd != AT_FDCWD) close(dirfd); return -1; }
    while (tok) {
        char *next = strtok_r(NULL, "/", &save);
        int fd;
        if (next) {
            fd = openat(dirfd, tok, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        } else {
            fd = openat(dirfd, tok, (final_flags & ~O_TRUNC) | O_NOFOLLOW | O_CLOEXEC, 0644);
        }
        int e = errno;
        if (dirfd != AT_FDCWD) close(dirfd);
        if (fd < 0) { *err_out = e; free(dup); return -1; }
        int owned = owned_by_caller(fd);
        if (owned != 1) {
            *err_out = (owned == 0) ? TL_E_NOTOWNED : errno;
            close(fd);
            free(dup);
            return -1;
        }
        if (!next && (final_flags & O_TRUNC)) {
            while (ftruncate(fd, 0) < 0) {
                if (errno == EINTR) continue;
                *err_out = errno;
                close(fd);
                free(dup);
                return -1;
            }
        }
        dirfd = fd;
        tok = next;
    }
    free(dup);
    return dirfd;
}

LEAN_EXPORT lean_obj_res tl_sys_open(b_lean_obj_arg base, b_lean_obj_arg rel, uint32_t flags, lean_obj_arg w) {
    (void)w;
    int final_flags;
    if (flags & TL_F_DIRECTORY) {
        final_flags = O_RDONLY | O_DIRECTORY;
    } else if (flags & (TL_F_WRITE | TL_F_APPEND | TL_F_CREATE_EXCL | TL_F_TRUNCATE | TL_F_CREATE)) {
        final_flags = O_WRONLY;
        if (flags & TL_F_APPEND) final_flags |= O_APPEND;
        if (flags & TL_F_CREATE_EXCL) final_flags |= O_CREAT | O_EXCL;
        if (flags & TL_F_CREATE) final_flags |= O_CREAT;
        if (flags & TL_F_TRUNCATE) final_flags |= O_TRUNC;
    } else {
        final_flags = O_RDONLY;
    }
    int err = 0;
    int fd = tl_open_walk(lean_string_cstr(base), lean_string_cstr(rel), final_flags, tl_owned_by_caller, &err);
    if (fd < 0) return tl_sys_err("open", err);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

#ifdef TL_TEST_HOOKS
static int tl_test_foreign_owner(int fd) { (void)fd; return 0; }

LEAN_EXPORT lean_obj_res tl_test_unowned_truncate(b_lean_obj_arg base, b_lean_obj_arg rel, lean_obj_arg w) {
    (void)w;
    int err = 0;
    int fd = tl_open_walk(lean_string_cstr(base), lean_string_cstr(rel),
                          O_WRONLY | O_TRUNC, tl_test_foreign_owner, &err);
    if (fd < 0) return tl_sys_err("open", err);
    close(fd);
    return lean_io_result_mk_ok(lean_box(0));
}
#endif

/*
 * Create `rel` (a path of components) under `base`, like a no-follow
 * createDirAll: each component is mkdirat'd (EEXIST tolerated) then opened
 * with openat(O_NOFOLLOW|O_DIRECTORY) and ownership-checked before descending
 * — so a symlink planted as any component (e.g. `.tl/log -> /elsewhere`) is
 * refused (ELOOP / TL_E_NOTOWNED), never followed and created through
 * (ADR-0015 §6). Idempotent. Returns unit.
 */
LEAN_EXPORT lean_obj_res tl_sys_mkdir(b_lean_obj_arg base, b_lean_obj_arg rel, lean_obj_arg w) {
    (void)w;
    const char *base_c = lean_string_cstr(base);
    char *dup = strdup(lean_string_cstr(rel));
    if (!dup) return tl_sys_err("mkdir", ENOMEM);
    int dirfd = AT_FDCWD;
    if (base_c[0] != '\0') {
        dirfd = open(base_c, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        if (dirfd < 0) { int e = errno; free(dup); return tl_sys_err("mkdir", e); }
    }
    char *save = NULL;
    for (char *tok = strtok_r(dup, "/", &save); tok; tok = strtok_r(NULL, "/", &save)) {
        if (mkdirat(dirfd, tok, 0755) != 0 && errno != EEXIST) {
            int e = errno;
            if (dirfd != AT_FDCWD) close(dirfd);
            free(dup);
            return tl_sys_err("mkdir", e);
        }
        int fd = openat(dirfd, tok, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int e = errno;
        if (dirfd != AT_FDCWD) close(dirfd);
        if (fd < 0) { free(dup); return tl_sys_err("mkdir", e); }
        int owned = tl_owned_by_caller(fd);
        if (owned != 1) {
            int oe = (owned == 0) ? TL_E_NOTOWNED : errno;
            close(fd);
            free(dup);
            return tl_sys_err("mkdir", oe);
        }
        dirfd = fd;
    }
    if (dirfd != AT_FDCWD) close(dirfd);
    free(dup);
    return lean_io_result_mk_ok(lean_box(0));
}

/* Check the actual opened inode. Nonblocking open also handles a file
 * replaced by a FIFO between the import directory scan and this call. */
LEAN_EXPORT lean_obj_res tl_sys_open_import(b_lean_obj_arg path, lean_obj_arg w) {
    (void)w;
    int fd;
    do {
        fd = open(lean_string_cstr(path), O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) return tl_sys_err("open_import", errno);

    struct stat status;
    int rc;
    do {
        rc = fstat(fd, &status);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0 || !S_ISREG(status.st_mode)) {
        int error = rc < 0 ? errno : EINVAL;
        close(fd);
        return tl_sys_err("open_import", error);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res tl_sys_read_import(uint32_t fd, uint32_t count, lean_obj_arg w) {
    (void)w;
    lean_object *bytes = lean_alloc_sarray(1, count, count);
    ssize_t n;
    do {
        n = read((int)fd, lean_sarray_cptr(bytes), count);
    } while (n < 0 && errno == EINTR);
    if (n < 0) {
        int error = errno;
        lean_dec(bytes);
        return tl_sys_err("read_import", error);
    }
    lean_sarray_set_size(bytes, (size_t)n);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res tl_sys_read_all(uint32_t fd, lean_obj_arg w) {
    (void)w;
    size_t cap = 65536, len = 0;
    uint8_t *buf = malloc(cap);
    if (!buf) return tl_sys_err("read_all", ENOMEM);
    for (;;) {
        if (len == cap) {
            cap *= 2;
            uint8_t *nbuf = realloc(buf, cap);
            if (!nbuf) { free(buf); return tl_sys_err("read_all", ENOMEM); }
            buf = nbuf;
        }
        ssize_t n = read((int)fd, buf + len, cap - len);
        if (n < 0) {
            if (errno == EINTR) continue;
            int e = errno; free(buf); return tl_sys_err("read_all", e);
        }
        if (n == 0) break;
        len += (size_t)n;
    }
    lean_object *arr = lean_alloc_sarray(1, len, len);
    memcpy(lean_sarray_cptr(arr), buf, len);
    free(buf);
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res tl_sys_truncate(uint32_t fd, uint64_t length, uint64_t expected, lean_obj_arg w) {
    (void)w;
    off_t end = (off_t)length;
    if (end < 0 || (uint64_t)end != length) return tl_sys_err("truncate", EOVERFLOW);
    struct stat st;
    while (fstat((int)fd, &st) < 0) {
        if (errno != EINTR) return tl_sys_err("truncate", errno);
    }
    if ((uint64_t)st.st_size != expected) return tl_sys_err("truncate", EAGAIN);
    while (ftruncate((int)fd, end) < 0) {
        if (errno != EINTR) return tl_sys_err("truncate", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

static lean_obj_res tl_write_all_with(int fd, const uint8_t *ptr, size_t len,
                                      ssize_t (*write_bytes)(int, const void *, size_t)) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write_bytes(fd, ptr + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return tl_sys_err("write_all", errno);
        }
        if (n == 0) return tl_sys_err("write_all", EIO);
        off += (size_t)n;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res tl_sys_write_all(uint32_t fd, b_lean_obj_arg data, lean_obj_arg w) {
    (void)w;
    return tl_write_all_with((int)fd, lean_sarray_cptr((lean_object *)data),
                             lean_sarray_size((lean_object *)data), write);
}

#ifdef TL_TEST_HOOKS
static ssize_t tl_test_write_zero(int fd, const void *data, size_t len) {
    (void)fd; (void)data; (void)len;
    return 0;
}
LEAN_EXPORT lean_obj_res tl_test_zero_write(lean_obj_arg w) {
    (void)w;
    return tl_write_all_with(-1, (const uint8_t *)"x", 1, tl_test_write_zero);
}
#endif

/*
 * The durability barrier, and the one policy decision inside it.
 *
 * Both surfaces flush through this — the product's `tl_sys_sync` and release
 * administration's staging write (`tl_release_sync_file`). What differs is the
 * policy *above* it: the product accepts an ordinary barrier as ADR-0015 §2's
 * best-effort durability, release records the achieved strength in its evidence
 * row. So the mechanism reports which barrier it reached and decides for
 * neither caller.
 *
 * An interrupted attempt is retried, so a signal cannot quietly downgrade a
 * full barrier to an ordinary one. Only a documented "this filesystem does not
 * implement that" result falls back; EIO, ENOSPC and the rest are the write
 * failing, and answering one of those with a weaker flush would report a
 * barrier that did not happen.
 *
 * The two attempts arrive as function pointers so the policy can be driven with
 * faults a filesystem will not produce on demand (`tl_sys_sync_probe`). A NULL
 * `full` is a platform whose ordinary fsync already *is* the barrier: there is
 * nothing to fall back from, and the result is a full barrier.
 */
typedef int (*tl_sync_attempt)(int fd, void *state);

#define TL_SYNC_FULL 0u
#define TL_SYNC_ORDINARY 1u

/* The platform saying it does not implement the full barrier on this file —
   the only reason a weaker flush is still an answer rather than a false one. */
static int tl_sync_unsupported(int e) {
    return e == ENOTSUP || e == EINVAL || e == ENOTTY
#if defined(EOPNOTSUPP) && EOPNOTSUPP != ENOTSUP
        || e == EOPNOTSUPP
#endif
        ;
}

static int tl_sync_barrier(int fd, tl_sync_attempt full, tl_sync_attempt plain,
                           void *state, uint32_t *strength) {
    *strength = TL_SYNC_FULL;
    if (full) {
        for (;;) {
            int e = full(fd, state);
            if (e == 0) return 0;
            if (e == EINTR) continue;
            if (!tl_sync_unsupported(e)) return e;
            *strength = TL_SYNC_ORDINARY;
            break;
        }
    }
    for (;;) {
        int e = plain(fd, state);
        if (e == 0) return 0;
        if (e != EINTR) return e;
    }
}

#if defined(__APPLE__)
/* Plain fsync on Darwin stops at the drive cache; F_FULLFSYNC is the actual
   durability barrier (ADR-0019). */
static int tl_sync_attempt_full(int fd, void *state) {
    (void)state;
    return fcntl(fd, F_FULLFSYNC) == 0 ? 0 : errno;
}
#define TL_SYNC_PLATFORM_FULL tl_sync_attempt_full
#else
/* Elsewhere fsync is the platform's barrier, so there is nothing to fall back
   from and nothing to attempt first. */
#define TL_SYNC_PLATFORM_FULL NULL
#endif

/* One selector shared by both production callers and the test observation.
   A real-file success reports TL_SYNC_FULL under either platform shape, so the
   result alone cannot reveal that a Darwin build accidentally lost its
   F_FULLFSYNC attempt. */
static tl_sync_attempt tl_sync_platform_full(void) {
    return TL_SYNC_PLATFORM_FULL;
}

static int tl_sync_attempt_plain(int fd, void *state) {
    (void)state;
    return fsync(fd) == 0 ? 0 : errno;
}

LEAN_EXPORT lean_obj_res tl_sys_sync(uint32_t fd, lean_obj_arg w) {
    (void)w;
    uint32_t strength = TL_SYNC_FULL;
    int e = tl_sync_barrier((int)fd, tl_sync_platform_full(), tl_sync_attempt_plain,
                            NULL, &strength);
    if (e != 0) return tl_sys_err("sync", e);
    return lean_io_result_mk_ok(lean_box(strength));
}

/*
 * Which barrier shape this build compiled to: 1 = a full barrier is attempted
 * before any fall-back, 0 = ordinary fsync already is the platform's barrier.
 *
 * A successful sync reports a full barrier either way, so a build that lost its
 * Darwin `F_FULLFSYNC` attempt would still satisfy every strength assertion a
 * test can make against a real file. This is what distinguishes the two, and it
 * pins the platform selection through the same `tl_sync_platform_full` selector
 * both production callers use.
 */
LEAN_EXPORT lean_obj_res tl_sys_has_full_barrier(lean_obj_arg w) {
    (void)w;
    tl_sync_attempt full = tl_sync_platform_full();
    return lean_io_result_mk_ok(lean_box(full != NULL ? 1 : 0));
}

/*
 * Drive the barrier policy against a scripted sequence of attempt results, so
 * the branches a real filesystem will not produce on demand — an interrupted
 * barrier, EIO, ENOSPC — are covered like every other one.
 *
 * Test-only by construction: no product or release Lean module binds this
 * symbol, and it holds no capability — it is passed no descriptor (-1) and the
 * scripted attempts never reach a syscall, so it can neither flush nor observe
 * anything. `has_full` selects the platform shape rather than inheriting it, so
 * the fall-back policy and the fsync-is-the-barrier policy are both exercised
 * on either platform. Failures render through the production path, which is
 * what makes the rendering itself covered.
 *
 * One symbolic code per attempt, consumed in call order. Running off the end of
 * the script is the test's own bug rather than a condition to retry, so it ends
 * the run under a name of its own instead of looping.
 */
#if defined(EOPNOTSUPP)
#define TL_SYNC_EOPNOTSUPP EOPNOTSUPP
#else
#define TL_SYNC_EOPNOTSUPP ENOTSUP
#endif

struct tl_sync_script { const uint8_t *codes; size_t len; size_t next; };

static int tl_sync_scripted(int fd, void *state) {
    (void)fd;
    struct tl_sync_script *s = (struct tl_sync_script *)state;
    if (s->next >= s->len) return TL_E_SCRIPT;
    switch (s->codes[s->next++]) {
    case 0: return 0;
    case 1: return EINTR;
    case 2: return ENOTSUP;
    case 3: return EINVAL;
    case 4: return ENOTTY;
    case 5: return TL_SYNC_EOPNOTSUPP;
    case 6: return EIO;
    case 7: return ENOSPC;
    case 8: return EACCES;
    case 9: return EBADF;
    case 10: return EROFS;
#ifdef EDQUOT
    case 11: return EDQUOT;
#else
    case 11: return TL_E_SCRIPT;
#endif
    case 12: return ENXIO;
    case 13: return ENODEV;
    default: return TL_E_SCRIPT;
    }
}

LEAN_EXPORT lean_obj_res tl_sys_sync_probe(uint8_t has_full, b_lean_obj_arg script,
                                           lean_obj_arg w) {
    (void)w;
    struct tl_sync_script s = { lean_sarray_cptr((lean_object *)script),
                                lean_sarray_size((lean_object *)script), 0 };
    uint32_t strength = TL_SYNC_FULL;
    int e = tl_sync_barrier(-1, has_full ? tl_sync_scripted : NULL, tl_sync_scripted,
                            &s, &strength);
    if (e != 0) return tl_sys_err("sync", e);
    return lean_io_result_mk_ok(lean_box(strength));
}

#ifdef TL_TEST_HOOKS
static int tl_test_notify_busy_lock;

LEAN_EXPORT lean_obj_res tl_test_arm_lock_notice(lean_obj_arg w) {
    (void)w;
    tl_test_notify_busy_lock = 1;
    return lean_io_result_mk_ok(lean_box(0));
}
#endif

LEAN_EXPORT lean_obj_res tl_sys_try_lock(uint32_t fd, uint8_t exclusive, lean_obj_arg w) {
    (void)w;
    int op = (exclusive ? LOCK_EX : LOCK_SH) | LOCK_NB;
    for (;;) {
        if (flock((int)fd, op) == 0) return lean_io_result_mk_ok(lean_box(1));
        if (errno == EWOULDBLOCK || errno == EAGAIN) {
#ifdef TL_TEST_HOOKS
            if (tl_test_notify_busy_lock) {
                tl_test_notify_busy_lock = 0;
                fputs("test worker reached a busy lock\n", stderr);
                fflush(stderr);
            }
#endif
            return lean_io_result_mk_ok(lean_box(0));
        }
        if (errno != EINTR) return tl_sys_err("try_lock", errno);
    }
}

LEAN_EXPORT lean_obj_res tl_sys_unlock(uint32_t fd, lean_obj_arg w) {
    (void)w;
    if (flock((int)fd, LOCK_UN) != 0) return tl_sys_err("unlock", errno);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res tl_sys_entropy(uint32_t n, lean_obj_arg w) {
    (void)w;
    lean_object *arr = lean_alloc_sarray(1, n, n);
    uint8_t *ptr = lean_sarray_cptr(arr);
    uint32_t off = 0;
    while (off < n) {
        /* getentropy is capped at 256 bytes per call */
        size_t chunk = (n - off > 256) ? 256 : (size_t)(n - off);
        if (getentropy(ptr + off, chunk) != 0) {
            int e = errno;
            lean_dec_ref(arr);
            return tl_sys_err("entropy", e);
        }
        off += (uint32_t)chunk;
    }
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res tl_sys_owned_by_caller(uint32_t fd, lean_obj_arg w) {
    (void)w;
    struct stat st;
    if (fstat((int)fd, &st) != 0) return tl_sys_err("owned_by_caller", errno);
    return lean_io_result_mk_ok(lean_box(st.st_uid == geteuid() ? 1 : 0));
}

/* The caller owns this process group and keeps its leader unreaped until
 * cleanup. Use the captured group id: the pinned runtime's takeStdin loses
 * the setsid flag, so Child.kill on that returned handle targets only one pid.
 * No Lean process-object layout is inspected here. False means no group was
 * signalled (invalid id, already gone, or an operational refusal); cleanup is
 * best-effort and must never extend the caller's expired waiting deadline. */
LEAN_EXPORT lean_obj_res tl_sys_terminate_group(uint32_t group, lean_obj_arg w) {
    (void)w;
    if (group <= 1 || group > INT_MAX)
        return lean_io_result_mk_ok(lean_box(0));
    if (kill(-(pid_t)group, SIGKILL) == 0)
        return lean_io_result_mk_ok(lean_box(1));
    /* The child may not yet have reached setsid. Its unreaped pid is still
       owned, so stop that child before it can start the requested program. */
    if (errno == ESRCH)
        return lean_io_result_mk_ok(lean_box(kill((pid_t)group, SIGKILL) == 0));
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res tl_sys_close(uint32_t fd, lean_obj_arg w) {
    (void)w;
    if (close((int)fd) != 0 && errno != EINTR) return tl_sys_err("close", errno);
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * ============================================================================
 * Release administration's atomic evidence write (ADR-0028).
 *
 * Separate from everything above, and deliberately shaped differently. The
 * product's primitives hand a formatted userError back to Lean and let the
 * caller recover a class from the token in it. This one reports a row of
 * numbers, because release policy branches on which phase failed and on
 * whether the write committed, and a classification that reads a message
 * string makes rewording that string a silent behaviour change.
 *
 * The row is nine slots, and release/Write.lean is the other half of the
 * contract:
 *
 *   0 tag          0 committed, 1 failed before the commit
 *   1 strength     committed: 0 full barrier, 1 ordinary fsync; failed: 0
 *   2 disposition  committed: 0 synced, 1 unsynced
 *                  failed:    0 nothing created, 1 removed, 2 retained
 *   3..5           committed: the directory sync's error, iff unsynced
 *                  failed:    the failing phase's error, always
 *   6..8           committed: nothing; failed: the cleanup error, iff retained
 *
 * A triple is (phase, errno code, raw errno), and (0, 0, 0) means "no error
 * here". Only an errno this file cannot name carries a raw number; a named one
 * carries zero, so one outcome has exactly one row.
 *
 * The base is opened with ordinary symlink semantics, on purpose: it is the
 * directory the operator named, and applying no-follow to it would refuse a
 * macOS /var temporary directory, a symlinked home, and most container mounts.
 * The no-follow and ownership walk starts at the first component BENEATH the
 * held base descriptor. Everything after that is done through descriptors, so
 * renaming an ancestor mid-run cannot move where the bytes land.
 * ============================================================================
 */

/* Phase codes — keep in sync with `Operation.code` in release/Write.lean. */
#define TL_W_OPEN_BASE 1
#define TL_W_OWN_BASE 2
#define TL_W_WALK_DIRECTORY 3
#define TL_W_OWN_DIRECTORY 4
#define TL_W_CREATE_STAGING 5
#define TL_W_WRITE_BYTES 6
#define TL_W_SYNC_FILE 7
#define TL_W_CLOSE_FILE 8
#define TL_W_RENAME 9
#define TL_W_SYNC_DIRECTORY 10
#define TL_W_REMOVE_STAGING 11

/* Errno codes — keep in sync with `Errno.code` in release/Write.lean. */
#define TL_W_ENOTOWNED 21
#define TL_W_EOTHER 99

/* The suffix the staging sibling gets. release/Write.lean renders the same
   name for the message an operator has to act on, so the two must agree. */
#define TL_W_STAGING_SUFFIX ".tmp"

/* An errno as the closed code release/Write.lean knows, or 0 if it has no
   name there — in which case the raw number travels in the next slot rather
   than being folded into a name that would read like a diagnosis. */
static uint32_t tl_release_errno_code(int e) {
    switch (e) {
    case EACCES: return 1;
    case EPERM: return 2;
    case EEXIST: return 3;
    case ENOENT: return 4;
    case ENOTDIR: return 5;
    case EISDIR: return 6;
    case ELOOP: return 7;
    case EINVAL: return 8;
    case EIO: return 9;
    case ENOSPC: return 10;
    case EROFS: return 11;
#ifdef EDQUOT
    case EDQUOT: return 12;
#endif
    case EMFILE: return 13;
    case ENFILE: return 14;
    case ENOMEM: return 15;
    case EBADF: return 16;
    case ENAMETOOLONG: return 17;
    case EBUSY: return 18;
    case EINTR: return 19;
    case ENOTSUP: return 20;
#if defined(EOPNOTSUPP) && EOPNOTSUPP != ENOTSUP
    case EOPNOTSUPP: return 20;
#endif
    default: return 0;
    }
}

/* One error triple, written into `row` at `at`. `e` is a real errno, or the
   synthetic ownership refusal, which has no errno because it is this
   pipeline's rule rather than the kernel's. */
static void tl_release_put_error(uint32_t *row, size_t at, uint32_t phase, int e) {
    row[at] = phase;
    if (e == TL_E_NOTOWNED) {
        row[at + 1] = TL_W_ENOTOWNED;
        row[at + 2] = 0;
        return;
    }
    uint32_t code = tl_release_errno_code(e);
    if (code == 0) {
        row[at + 1] = TL_W_EOTHER;
        row[at + 2] = (e > 0) ? (uint32_t)e : 0;
    } else {
        row[at + 1] = code;
        row[at + 2] = 0;
    }
}

static lean_obj_res tl_release_row(const uint32_t *row) {
    lean_object *array = lean_alloc_array(9, 9);
    for (size_t i = 0; i < 9; i++)
        lean_array_set_core(array, i, lean_box_uint32(row[i]));
    return lean_io_result_mk_ok(array);
}

/* A write that never reached the rename. `created` says whether this
   invocation is the one that made the staging sibling, which is the only thing
   that entitles it to remove one: an occupied staging path is evidence, and
   removing another run's file would destroy it. */
static lean_obj_res tl_release_failed(uint32_t phase, int e, int dirfd,
                                      const char *staging, int created) {
    uint32_t row[9] = {1, 0, 0, 0, 0, 0, 0, 0, 0};
    tl_release_put_error(row, 3, phase, e);
    if (created) {
        if (unlinkat(dirfd, staging, 0) == 0) {
            row[2] = 1;
        } else {
            row[2] = 2;
            tl_release_put_error(row, 6, TL_W_REMOVE_STAGING, errno);
        }
    }
    return tl_release_row(row);
}

/*
 * Flush the staging file's bytes. Returns 0 on success with *strength set, or
 * the errno to refuse with.
 *
 * The barrier and its fall-back policy are `tl_sync_barrier`'s, shared with the
 * product's `tl_sys_sync`: retry an interrupted attempt, fall back only on a
 * documented "this filesystem does not do that", propagate everything else.
 * What release administration does with the answer is its own — the achieved
 * strength becomes a field of the evidence row rather than being discarded.
 */
static int tl_release_sync_file(int fd, uint32_t *strength) {
    return tl_sync_barrier(fd, tl_sync_platform_full(), tl_sync_attempt_plain,
                           NULL, strength);
}

LEAN_EXPORT lean_obj_res tl_release_write_atomic(b_lean_obj_arg base, b_lean_obj_arg components,
                                          b_lean_obj_arg contents, lean_obj_arg w) {
    (void)w;
    uint32_t row[9] = {1, 0, 0, 0, 0, 0, 0, 0, 0};
    size_t count = lean_array_size((lean_object *)components);
    if (count == 0) {
        /* release/Write.lean's output name cannot be empty by construction, so
           this is unreachable from the Lean side and is answered rather than
           assumed away. */
        tl_release_put_error(row, 3, TL_W_OPEN_BASE, EINVAL);
        return tl_release_row(row);
    }

    int dirfd = open(lean_string_cstr(base), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dirfd < 0) {
        tl_release_put_error(row, 3, TL_W_OPEN_BASE, errno);
        return tl_release_row(row);
    }
    int owned = tl_owned_by_caller(dirfd);
    if (owned != 1) {
        int e = (owned == 0) ? TL_E_NOTOWNED : errno;
        close(dirfd);
        tl_release_put_error(row, 3, TL_W_OWN_BASE, e);
        return tl_release_row(row);
    }

    /* Everything before the last component is a directory to descend into,
       no-follow and ownership-checked. The components arrive as an array and
       are used one at a time: nothing here re-splits a path string, so there
       is no second parser to disagree with the one that validated them. */
    for (size_t i = 0; i + 1 < count; i++) {
        const char *component = lean_string_cstr(lean_array_get_core((lean_object *)components, i));
        int next = openat(dirfd, component, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int e = errno;
        close(dirfd);
        if (next < 0) {
            tl_release_put_error(row, 3, TL_W_WALK_DIRECTORY, e);
            return tl_release_row(row);
        }
        dirfd = next;
        owned = tl_owned_by_caller(dirfd);
        if (owned != 1) {
            int oe = (owned == 0) ? TL_E_NOTOWNED : errno;
            close(dirfd);
            tl_release_put_error(row, 3, TL_W_OWN_DIRECTORY, oe);
            return tl_release_row(row);
        }
    }

    const char *leaf = lean_string_cstr(lean_array_get_core((lean_object *)components, count - 1));
    size_t staging_len = strlen(leaf) + sizeof TL_W_STAGING_SUFFIX;
    char *staging = malloc(staging_len);
    if (!staging) {
        close(dirfd);
        tl_release_put_error(row, 3, TL_W_CREATE_STAGING, ENOMEM);
        return tl_release_row(row);
    }
    snprintf(staging, staging_len, "%s%s", leaf, TL_W_STAGING_SUFFIX);

    /* Exclusive and no-follow: every pre-existing object at the staging name
       refuses the write before a byte is written, including a dangling symlink
       an existence check cannot see. */
    int fd = openat(dirfd, staging, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0644);
    if (fd < 0) {
        int e = errno;
        lean_obj_res result = tl_release_failed(TL_W_CREATE_STAGING, e, dirfd, staging, 0);
        close(dirfd);
        free(staging);
        return result;
    }

    const uint8_t *bytes = lean_sarray_cptr((lean_object *)contents);
    size_t length = lean_sarray_size((lean_object *)contents);
    size_t written = 0;
    int failure = 0;
    uint32_t phase = TL_W_WRITE_BYTES;
    while (written < length) {
        ssize_t n = write(fd, bytes + written, length - written);
        if (n < 0) {
            if (errno == EINTR) continue;
            failure = errno;
            break;
        }
        if (n == 0) {
            /* A regular file write returning zero is not a short write to
               retry; nothing is making progress and looping would hang. */
            failure = EIO;
            break;
        }
        written += (size_t)n;
    }

    uint32_t strength = 0;
    if (failure == 0) {
        failure = tl_release_sync_file(fd, &strength);
        if (failure != 0) phase = TL_W_SYNC_FILE;
    }

    /* Closed either way: the descriptor is this function's to release. A close
       error is only the write's error when nothing has failed yet, since it can
       be the first report of a deferred write failure. */
    if (close(fd) != 0 && failure == 0 && errno != EINTR) {
        failure = errno;
        phase = TL_W_CLOSE_FILE;
    }

    if (failure != 0) {
        lean_obj_res result = tl_release_failed(phase, failure, dirfd, staging, 1);
        close(dirfd);
        free(staging);
        return result;
    }

    if (renameat(dirfd, staging, dirfd, leaf) != 0) {
        lean_obj_res result = tl_release_failed(TL_W_RENAME, errno, dirfd, staging, 1);
        close(dirfd);
        free(staging);
        return result;
    }
    free(staging);

    /* Past here the replacement has happened and every later open in this run
       reads the new bytes, so a directory-sync failure is reported as an
       unsynced commit rather than as a write that did not occur. */
    row[0] = 0;
    row[1] = strength;
    row[2] = 0;
    for (size_t i = 3; i < 9; i++) row[i] = 0;
    for (;;) {
        if (fsync(dirfd) == 0) break;
        if (errno == EINTR) continue;
        row[2] = 1;
        tl_release_put_error(row, 3, TL_W_SYNC_DIRECTORY, errno);
        break;
    }
    close(dirfd);
    return tl_release_row(row);
}

#endif /* POSIX */

/*
 * The test worker can arm one process-local stop after a completed storage
 * write. The shipped shim contains no arming symbol and reads no environment.
 * _Exit deliberately bypasses Lean cleanup, just like a process interruption.
 */
#ifdef TL_TEST_HOOKS
static char tl_test_crash_path[1024];
static uint8_t tl_test_crash_kind;

LEAN_EXPORT lean_obj_res tl_test_arm_crash(uint8_t kind, b_lean_obj_arg path, lean_obj_arg w) {
    (void)w;
    const char *rel = lean_string_cstr(path);
    size_t length = strlen(rel);
    if (length == 0 || length >= sizeof tl_test_crash_path) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    memcpy(tl_test_crash_path, rel, length + 1);
    tl_test_crash_kind = kind;
    return lean_io_result_mk_ok(lean_box(1));
}
#endif

LEAN_EXPORT lean_obj_res tl_sys_after_storage_write(uint8_t kind, b_lean_obj_arg path, lean_obj_arg w) {
    (void)w;
#ifdef TL_TEST_HOOKS
    if (kind == tl_test_crash_kind && tl_test_crash_path[0] != '\0' &&
        strcmp(tl_test_crash_path, lean_string_cstr(path)) == 0) {
        _Exit(86);
    }
#else
    (void)kind; (void)path;
#endif
    return lean_io_result_mk_ok(lean_box(0));
}
