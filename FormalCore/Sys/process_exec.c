/* Process spawning in a new process group, pipe capture, and exit waiting
 * for the full-comparison tools (`FormalCore/Sys/ProcessExec.lean`).
 *
 * `benitoite_spawn_pgrp` starts the command directly in its own process
 * group and returns the child pid at once. No wrapper process is involved,
 * so the returned pid is the process-group id from the start. The command
 * is searched in the *child's* `PATH` (from the built environment) and
 * resolved to a concrete executable path in the parent before spawning,
 * mirroring `execvp`'s search: empty PATH components mean the current
 * directory, a present but non-executable candidate is remembered as
 * `EACCES` while the search continues, directories are skipped the same
 * way, and an executable whose format the kernel rejects (`ENOEXEC`) is
 * run through `/bin/sh` with the file as its first argument. When the
 * child environment has no `PATH` at all, the `execvp` default
 * (`/bin:/usr/bin`) is used.
 *
 * On macOS the spawn is `posix_spawn` with `POSIX_SPAWN_SETPGROUP`,
 * `POSIX_SPAWN_SETSIGMASK` (empty mask), `POSIX_SPAWN_SETSIGDEF` (every
 * signal's disposition reset to the default, so a disposition the parent
 * inherited as ignored — such as `SIGPIPE` — is not carried into the
 * child), `POSIX_SPAWN_CLOEXEC_DEFAULT`, and
 * `posix_spawn_file_actions_addchdir_np` for the working directory.
 *
 * On Linux the same visible behaviour is produced with `fork`/`execve`,
 * because the Lean toolchain links against its bundled glibc 2.26, which
 * predates `posix_spawn_file_actions_addchdir_np` (glibc 2.29). Before
 * forking, the parent blocks all signals in the calling thread; the child
 * then uses only async-signal-safe calls (`signal` to reset every
 * disposition, `setpgid`, `dup2`, `open`, `close`, `chdir`,
 * `sigprocmask`, `execve`, `write`, `_exit`) — never `malloc` — to enter
 * its own group, reset signals, wire the pipes, change directory, and
 * exec. Setup or exec failure is reported to the parent as an errno over
 * a close-on-exec pipe (EOF with no data means the exec succeeded and
 * closed the pipe), and the parent reaps the failed child before
 * reporting the spawn error. Command resolution happens entirely in the
 * parent, before the fork.
 *
 * `benitoite_wait_exited` blocks until the child has exited without
 * reaping it (`waitid` with `WEXITED | WNOWAIT`), so the caller can stop
 * its watcher and sweep the group while the pid is still owned (a zombie
 * keeps its pid reserved). `benitoite_wait4_rusage` then reaps the child
 * and reports the exit code together with the kernel's peak RSS
 * (`ru_maxrss`, converted to bytes: macOS reports bytes, Linux KiB).
 *
 * `benitoite_kill_pgrp` kills a whole process group. `benitoite_read_all`
 * and `benitoite_write_all` move pipe bytes; a read failure (allocation,
 * `read`, or invalid UTF-8) is reported as an IO error rather than a
 * truncated string, matching the previous `Handle.readToEnd` behaviour.
 * `benitoite_dup_fd` duplicates a capture fd so a reader task owns a
 * private descriptor that the caller never closes underneath it; the
 * duplicate is close-on-exec, so no later spawn on any thread can inherit
 * it. On Linux the forked child closes every inherited fd above the
 * standard three before `execve` — atomically with
 * `syscall(SYS_close_range, …)` where the kernel provides it, falling
 * back (on `ENOSYS` only) to the parent's `/proc/self/fd` listing taken
 * before the fork, or to the `RLIMIT_NOFILE` bound — matching the macOS
 * `POSIX_SPAWN_CLOEXEC_DEFAULT` behaviour. (`syscall` itself is a
 * `GLIBC_2.2.5` symbol in the bundled glibc 2.26.)
 *
 * Handles are heap structs whose address is passed to Lean as a UInt64;
 * the fds inside stay owned by the caller and are closed there.
 */
#define _GNU_SOURCE 1
#define _DEFAULT_SOURCE 1
#define _DARWIN_C_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#if defined(__linux__) && defined(_FILE_OFFSET_BITS) && (_FILE_OFFSET_BITS == 64)
/* With 64-bit file offsets the glibc headers redirect `fcntl` to
 * `fcntl64@GLIBC_2.28`, which the glibc 2.26 bundled with the Lean
 * toolchain does not export, so the link would fail there instead.
 * Fail at compile time with the reason instead. */
#error "_FILE_OFFSET_BITS=64 is not supported: it redirects fcntl to fcntl64@GLIBC_2.28, absent from the bundled glibc 2.26"
#endif
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#if defined(__linux__)
#include <dirent.h>
#include <sys/syscall.h>
#endif
#include <lean/lean.h>

#if defined(__APPLE__)
#include <spawn.h>
#endif

extern char **environ;

/* `F_DUPFD_CLOEXEC` is used directly, with no fallback to plain
 * `F_DUPFD`: both supported platforms define it, and silently dropping
 * the close-on-exec flag would leak the duplicate into later spawns. */
#ifndef NSIG
#define NSIG 64
#endif

typedef struct {
  pid_t pid;
  int stdin_fd;   /* write end owned by the caller, or -1 */
  int stdout_fd;  /* read end owned by the caller */
  int stderr_fd;  /* read end owned by the caller */
} benitoite_child_t;

static lean_obj_res io_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res io_u32(uint32_t v) {
  return lean_io_result_mk_ok(lean_box_uint32(v));
}

static lean_obj_res io_u64(uint64_t v) {
  return lean_io_result_mk_ok(lean_box_uint64(v));
}

static lean_obj_res io_str(const char *s) {
  return lean_io_result_mk_ok(lean_mk_string(s));
}

static void close_quiet(int fd) {
  if (fd >= 0) close(fd);
}

/* Raise an fd above 2 (the standard-stream slots) so the child-side
 * wiring never has to reason about a pipe end sitting in a standard
 * slot. Returns 0 on success. */
static int raise_fd(int *fd) {
  if (*fd < 0 || *fd > 2) return 0;
  int nfd = fcntl(*fd, F_DUPFD_CLOEXEC, 3);
  if (nfd < 0) return -1;
  close(*fd);
  *fd = nfd;
  return 0;
}

/* Pipes are born close-on-exec where the platform allows it, so a
 * concurrent spawn on another thread can never inherit a pipe end and
 * block the reader in this process. (macOS has no `pipe2`; there the
 * `POSIX_SPAWN_CLOEXEC_DEFAULT` spawn flag closes every inherited fd
 * above the standard three in the child.) */
static int make_pipe(int fds[2]) {
#if defined(__linux__)
  if (pipe2(fds, O_CLOEXEC) != 0) return -1;
#else
  if (pipe(fds) != 0) return -1;
  fcntl(fds[0], F_SETFD, FD_CLOEXEC);
  fcntl(fds[1], F_SETFD, FD_CLOEXEC);
#endif
  if (raise_fd(&fds[0]) != 0 || raise_fd(&fds[1]) != 0) {
    int e = errno;
    close_quiet(fds[0]);
    close_quiet(fds[1]);
    errno = e;
    return -1;
  }
  return 0;
}

/* An env entry matches `key` only when the `keylen` bytes before its `=`
 * are exactly `key`: comparing the length alone would let any variable
 * of the same length (HOME for PATH, for instance) be read or rewritten
 * in its place. */
static int key_matches(const char *entry, const char *key, size_t keylen) {
  size_t i = 0;
  while (entry[i] && entry[i] != '=' && i < keylen) i++;
  return i == keylen && entry[i] == '=' && strncmp(entry, key, keylen) == 0;
}

static void free_envp_upto(char **envp, size_t n) {
  if (!envp) return;
  for (size_t i = 0; i < n; i++) free(envp[i]);
  free(envp);
}

/* Build the child environment: a copy of `environ` with each modification
 * applied, or, when `clear_env` is non-zero, an empty environment with the
 * modifications applied (so only the "KEY=value" entries reach the child
 * and nothing of this process's environment is copied). A modification is
 * "KEY=value" (set) or "-KEY" (unset). */
static char **build_envp(b_lean_obj_arg mods, uint32_t clear_env) {
  size_t nenv = 0;
  if (!clear_env) {
    while (environ && environ[nenv]) nenv++;
  }
  size_t cap = nenv + lean_array_size(mods) + 1;
  char **envp = malloc(cap * sizeof(char *));
  if (!envp) return NULL;
  size_t n = 0;
  for (size_t i = 0; i < nenv; i++) {
    envp[n] = strdup(environ[i]);
    if (!envp[n]) { free_envp_upto(envp, n); return NULL; }
    n++;
  }
  for (size_t m = 0; m < lean_array_size(mods); m++) {
    const char *mod = lean_string_cstr(lean_array_get_core(mods, m));
    if (mod[0] == '-' && !strchr(mod, '=')) {
      const char *key = mod + 1;
      size_t keylen = strlen(key);
      size_t w = 0;
      for (size_t i = 0; i < n; i++) {
        if (key_matches(envp[i], key, keylen)) {
          free(envp[i]);
        } else {
          envp[w++] = envp[i];
        }
      }
      n = w;
    } else {
      const char *eq = strchr(mod, '=');
      size_t keylen = eq ? (size_t)(eq - mod) : strlen(mod);
      int replaced = 0;
      for (size_t i = 0; i < n; i++) {
        if (key_matches(envp[i], mod, keylen)) {
          char *copy = strdup(mod);
          if (!copy) { free_envp_upto(envp, n); return NULL; }
          free(envp[i]);
          envp[i] = copy;
          replaced = 1;
          break;
        }
      }
      if (!replaced) {
        envp[n] = strdup(mod);
        if (!envp[n]) { free_envp_upto(envp, n); return NULL; }
        n++;
      }
    }
  }
  envp[n] = NULL;
  return envp;
}

static void free_envp(char **envp) {
  if (!envp) return;
  for (size_t i = 0; envp[i]; i++) free(envp[i]);
  free(envp);
}

#if defined(__APPLE__)
/* The set of signals whose disposition the child must reset to the
 * default: every signal except the uncatchable SIGKILL/SIGSTOP.
 * Caught dispositions reset on exec anyway; ignored ones (the parent's
 * SIGPIPE, for instance) only reset when named here. Only the macOS
 * spawn path uses this helper. */
static int build_default_sigset(sigset_t *set) {
  if (sigemptyset(set) != 0) return -1;
  if (sigfillset(set) != 0) {
    static const int common[] = {SIGPIPE, SIGINT, SIGQUIT, SIGTERM, SIGCHLD,
                                 SIGHUP, SIGUSR1, SIGUSR2, SIGALRM, SIGCONT};
    for (size_t i = 0; i < sizeof(common) / sizeof(common[0]); i++)
      sigaddset(set, common[i]);
    return 0;
  }
  sigdelset(set, SIGKILL);
  sigdelset(set, SIGSTOP);
  return 0;
}
#endif

static char *join_candidate(const char *dir, size_t dlen, const char *cmd) {
  size_t clen = strlen(cmd);
  char *out = malloc(dlen + 1 + clen + 1);
  if (!out) return NULL;
  memcpy(out, dir, dlen);
  out[dlen] = '/';
  memcpy(out + dlen + 1, cmd, clen + 1);
  return out;
}

/* Join `a`/`b`/`c` (the first two given with lengths) into one path. */
static char *join3_candidate(const char *a, size_t alen, const char *b,
                             size_t blen, const char *c) {
  size_t clen = strlen(c);
  char *out = malloc(alen + 1 + blen + 1 + clen + 1);
  if (!out) return NULL;
  memcpy(out, a, alen);
  out[alen] = '/';
  memcpy(out + alen + 1, b, blen);
  out[alen + 1 + blen] = '/';
  memcpy(out + alen + 1 + blen + 1, c, clen + 1);
  return out;
}

/*
 * Resolve `cmd` to the concrete path to exec, in the parent, following
 * `execvp`'s search in the child's PATH (the `PATH` entry of `envp`, or
 * the `execvp` default `/bin:/usr/bin` when the child environment has
 * none; an empty component means the current directory). A candidate
 * that exists but is not an executable regular file is skipped and
 * remembered as EACCES, so if nothing executable is found the error is
 * EACCES when such a candidate was seen and ENOENT otherwise. Commands
 * containing a slash are used as given. A relative PATH component (or an
 * empty one) is resolved against the child's working directory `cwd_s`
 * (the parent's when `cwd_s` is empty), and the candidate returned is
 * absolute in that case, so the path stays valid after the child changes
 * directory. On success returns 0 and sets `*out_path` (owned by the
 * caller); on failure returns the errno.
 */
static int resolve_executable(const char *cmd, char **envp, const char *cwd_s, char **out_path) {
  if (strchr(cmd, '/') != NULL) {
    *out_path = strdup(cmd);
    return *out_path ? 0 : ENOMEM;
  }
  const char *child_path = NULL;
  for (size_t i = 0; envp[i]; i++) {
    if (key_matches(envp[i], "PATH", 4)) { child_path = envp[i] + 5; break; }
  }
  if (!child_path) child_path = "/bin:/usr/bin";
  int remembered = 0;
  const char *p = child_path;
  for (;;) {
    const char *colon = strchr(p, ':');
    size_t dlen = colon ? (size_t)(colon - p) : strlen(p);
    const char *dir = dlen ? p : ".";
    size_t efflen = dlen ? dlen : 1;
    char *cand = NULL;
    if (efflen > 0 && dir[0] == '/') {
      cand = join_candidate(dir, efflen, cmd);
    } else {
      /* Relative component: resolve against the child's directory, not
       * the parent's, and return an absolute candidate. */
      const char *base = (cwd_s && cwd_s[0]) ? cwd_s : ".";
      if (base[0] == '/') {
        cand = join3_candidate(base, strlen(base), dir, efflen, cmd);
      } else {
        char cwdbuf[4096];
        if (!getcwd(cwdbuf, sizeof(cwdbuf))) return ENOMEM;
        char *absbase = NULL;
        if (base[0] == '.' && base[1] == '\0') {
          absbase = strdup(cwdbuf);
        } else {
          absbase = join_candidate(cwdbuf, strlen(cwdbuf), base);
        }
        if (!absbase) return ENOMEM;
        cand = join3_candidate(absbase, strlen(absbase), dir, efflen, cmd);
        free(absbase);
      }
    }
    if (!cand) return ENOMEM;
    struct stat st;
    if (stat(cand, &st) != 0) {
      if (errno == EACCES && !remembered) remembered = EACCES;
      free(cand);
    } else if (!S_ISREG(st.st_mode)) {
      if (!remembered) remembered = EACCES;
      free(cand);
    } else if (access(cand, X_OK) != 0) {
      if (errno == EACCES && !remembered) remembered = EACCES;
      free(cand);
    } else {
      *out_path = cand;
      return 0;
    }
    if (!colon) break;
    p = colon + 1;
  }
  return remembered ? remembered : ENOENT;
}

/* Build the `execvp` shell-fallback argv for an `ENOEXEC` file:
 * ["/bin/sh", exec_path, args[1], ..., args[nargs], NULL], where the
 * caller's `args` is [command as typed, its arguments...]. The strings
 * are borrowed (exec_path and the argument strings are owned elsewhere);
 * only the array is allocated. */
static char **build_sh_args(const char *exec_path, char **args, size_t nargs) {
  char **sh = malloc((nargs + 3) * sizeof(char *));
  if (!sh) return NULL;
  sh[0] = (char *)"/bin/sh";
  sh[1] = (char *)exec_path;
  for (size_t i = 1; i <= nargs; i++) sh[i + 1] = args[i];
  sh[nargs + 2] = NULL;
  return sh;
}

#if defined(__APPLE__)
/* Record the first spawn-API error; later calls still run so cleanup and
 * diagnostics stay simple, but the first failure wins. */
static void note_rc(int *rc, int v) {
  if (*rc == 0 && v != 0) *rc = v;
}

/* Close a pipe fd in the child only when it is a real, non-standard fd:
 * absent streams are -1 (closing one is an error) and fds 0..2 are the
 * standard streams the child must keep. */
static void add_close_if_any(posix_spawn_file_actions_t *actions, int *rc, int fd) {
  if (fd > 2) note_rc(rc, posix_spawn_file_actions_addclose(actions, fd));
}

/* macOS spawn: `posix_spawn` in a new process group with the prepared
 * pipes, working directory, signal mask/dispositions, and environment.
 * On ENOEXEC the file is retried through /bin/sh (the execvp script
 * fallback). Returns 0 with *out_pid set, or the spawn errno. */
static int spawn_with_posix_spawn(const char *exec_path, char **args, char **sh_args,
                                  char **envp, uint32_t has_stdin,
                                  int inpipe[2], int outpipe[2], int errpipe[2],
                                  const char *cwd_s, pid_t *out_pid) {
  posix_spawn_file_actions_t actions;
  posix_spawnattr_t attr;
  int rc = 0;
  /* A failed init leaves the structure uninitialized; destroying it
   * would be undefined, so each destroy below is gated on its init
   * having succeeded. */
  int actions_ready = 0, attr_ready = 0;
  {
    int v = posix_spawn_file_actions_init(&actions);
    if (v == 0) actions_ready = 1;
    note_rc(&rc, v);
  }
  {
    int v = posix_spawnattr_init(&attr);
    if (v == 0) attr_ready = 1;
    note_rc(&rc, v);
  }
  if (rc == 0) {
    sigset_t empty, defset;
    sigemptyset(&empty);
    if (build_default_sigset(&defset) != 0) rc = EINVAL;
    note_rc(&rc, posix_spawnattr_setpgroup(&attr, 0));
    int flags = POSIX_SPAWN_SETPGROUP | POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF |
                POSIX_SPAWN_CLOEXEC_DEFAULT;
    note_rc(&rc, posix_spawnattr_setflags(&attr, (short)flags));
    note_rc(&rc, posix_spawnattr_setsigmask(&attr, &empty));
    note_rc(&rc, posix_spawnattr_setsigdefault(&attr, &defset));
  }
  if (rc == 0 && cwd_s && cwd_s[0]) {
    /* macOS declares the `_np` form (replaced by the standardized
     * `addchdir` in newer SDKs); the glibc 2.29+ form is never referenced
     * from Linux code (see the fork path below). The non-`_np` name is
     * only declared by SDKs for macOS 26 and later, so the reference to
     * it must not even appear when compiling against an older SDK
     * (`__builtin_available` alone guards the runtime, not the
     * declaration): the preprocessor guard below drops it there, and
     * the `_np` form is used unconditionally. */
#if defined(__clang__) && defined(__MAC_OS_X_VERSION_MAX_ALLOWED) && \
    __MAC_OS_X_VERSION_MAX_ALLOWED >= 260000
    if (__builtin_available(macos 26.0, *)) {
      note_rc(&rc, posix_spawn_file_actions_addchdir(&actions, cwd_s));
    } else
#endif
    {
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif
      note_rc(&rc, posix_spawn_file_actions_addchdir_np(&actions, cwd_s));
#if defined(__clang__)
#pragma clang diagnostic pop
#endif
    }
  }
  if (rc == 0) {
    if (has_stdin) {
      note_rc(&rc, posix_spawn_file_actions_adddup2(&actions, inpipe[0], 0));
    } else {
      note_rc(&rc, posix_spawn_file_actions_addopen(&actions, 0, "/dev/null", O_RDONLY, 0));
    }
    note_rc(&rc, posix_spawn_file_actions_adddup2(&actions, outpipe[1], 1));
    note_rc(&rc, posix_spawn_file_actions_adddup2(&actions, errpipe[1], 2));
    add_close_if_any(&actions, &rc, inpipe[0]);
    add_close_if_any(&actions, &rc, inpipe[1]);
    add_close_if_any(&actions, &rc, outpipe[0]);
    add_close_if_any(&actions, &rc, outpipe[1]);
    add_close_if_any(&actions, &rc, errpipe[0]);
    add_close_if_any(&actions, &rc, errpipe[1]);
  }
  pid_t pid = 0;
  if (rc == 0) {
    rc = posix_spawn(&pid, exec_path, &actions, &attr, args, envp);
    if (rc == ENOEXEC && sh_args) {
      pid_t sh_pid = 0;
      int src = posix_spawn(&sh_pid, "/bin/sh", &actions, &attr, sh_args, envp);
      if (src == 0) { pid = sh_pid; rc = 0; }
    }
  }
  if (actions_ready) {
    int drc = posix_spawn_file_actions_destroy(&actions);
    if (rc == 0 && drc != 0) drc = 0; /* a started child is not orphaned over destroy */
    note_rc(&rc, drc);
  }
  if (attr_ready) {
    int drc = posix_spawnattr_destroy(&attr);
    if (rc == 0 && drc != 0) drc = 0;
    note_rc(&rc, drc);
  }
  if (rc == 0) *out_pid = pid;
  return rc;
}
#else
/* List this process's open fd numbers from `/proc/self/fd` (Linux only).
 * Runs in the parent before the fork; the child then only calls `close`
 * on the inherited array. Returns a malloc'd array (owned by the caller)
 * or NULL when the listing is unavailable. The directory's own fd is
 * excluded; it is closed by `closedir` before the fork in any case. */
static int *list_open_fds(size_t *out_n) {
  *out_n = 0;
  DIR *d = opendir("/proc/self/fd");
  if (!d) return NULL;
  int dfd = dirfd(d);
  size_t cap = 256, n = 0;
  int *arr = malloc(cap * sizeof(int));
  if (!arr) { closedir(d); return NULL; }
  struct dirent *e;
  while ((e = readdir(d)) != NULL) {
    if (e->d_name[0] == '.') continue;
    /* Parse the decimal name by hand: with newer glibc headers `strtol`
     * is redirected to `__isoc23_strtol` (glibc 2.38), which the glibc
     * bundled with the Lean toolchain (2.26) does not export. */
    long v = 0;
    const char *q = e->d_name;
    int ok = (*q != '\0');
    for (; *q; q++) {
      if (*q < '0' || *q > '9' || v >= (1L << 28)) { ok = 0; break; }
      v = v * 10 + (*q - '0');
    }
    if (!ok || v >= (1L << 28) || v == dfd) continue;
    if (n == cap) {
      cap *= 2;
      int *na = realloc(arr, cap * sizeof(int));
      if (!na) { free(arr); closedir(d); return NULL; }
      arr = na;
    }
    arr[n++] = (int)v;
  }
  closedir(d);
  *out_n = n;
  return arr;
}

/* Linux spawn: fork + execve with only async-signal-safe calls between
 * fork and exec (the parent resolves the command and blocks all signals
 * in this thread before forking, so no allocation or locking happens in
 * the child). On ENOEXEC the child retries through /bin/sh with the
 * prebuilt argv (the execvp script fallback). Setup/exec failure is
 * reported as an errno over the close-on-exec error pipe; EOF with no
 * data means the exec succeeded. Returns 0 with *out_pid set, or the
 * errno to report (the failed child is reaped before returning). */
static int spawn_with_fork(const char *exec_path, char **args, char **sh_args,
                           char **envp, uint32_t has_stdin,
                           int inpipe[2], int outpipe[2], int errpipe[2],
                           const char *cwd_s, pid_t *out_pid) {
  int experr[2] = {-1, -1};
  if (make_pipe(experr) != 0) return errno ? errno : EIO;
  /* Snapshot the open fds and the NOFILE bound in the parent; the child
   * closes every inherited fd above 2 (except the error pipe's write
   * end, which close-on-exec drops at exec) so no parent descriptor
   * leaks into the command, matching POSIX_SPAWN_CLOEXEC_DEFAULT. */
  size_t open_fds_n = 0;
  int *open_fds = list_open_fds(&open_fds_n);
  unsigned long fd_limit = 65536;
  {
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) {
      fd_limit = rl.rlim_cur < 1048576UL ? (unsigned long)rl.rlim_cur : 1048576UL;
    }
  }
  sigset_t allset, oldset;
  sigfillset(&allset);
  if (sigprocmask(SIG_BLOCK, &allset, &oldset) != 0) {
    int e = errno;
    free(open_fds);
    close_quiet(experr[0]);
    close_quiet(experr[1]);
    return e ? e : EIO;
  }
  pid_t pid = fork();
  if (pid == 0) {
    /* Child: async-signal-safe calls only from here to exec/_exit. */
    int fail = 0;
    for (int s = 1; s < NSIG; s++) {
      if (s == SIGKILL || s == SIGSTOP) continue;
      signal(s, SIG_DFL);
    }
    if (setpgid(0, 0) != 0) fail = errno;
    if (!fail) {
      if (has_stdin) {
        if (dup2(inpipe[0], 0) < 0) fail = errno;
      } else {
        int fd = open("/dev/null", O_RDONLY);
        if (fd < 0) { fail = errno; }
        else if (fd != 0) {
          if (dup2(fd, 0) < 0) fail = errno;
          close(fd);
        }
      }
    }
    if (!fail && dup2(outpipe[1], 1) < 0) fail = errno;
    if (!fail && dup2(errpipe[1], 2) < 0) fail = errno;
    close(inpipe[0]);
    close(inpipe[1]);
    close(outpipe[0]);
    close(outpipe[1]);
    close(errpipe[0]);
    close(errpipe[1]);
    /* Close every other inherited fd above 2. The error pipe's write
     * end stays open until exec drops it via its close-on-exec flag.
     * No fd is opened after this point, so a closed number cannot be
     * reused underneath the closing. Where the kernel provides
     * `close_range` this is done in the child with two `syscall` calls
     * split around the error pipe's write end, which closes every fd
     * atomically at exec time — including fds another thread may have
     * opened between the parent's listing and this fork (the listing
     * taken before the fork cannot cover those). `syscall` is an
     * async-signal-safe wrapper and a `GLIBC_2.2.5` symbol in the
     * bundled glibc 2.26, so no new glibc symbol is needed; the syscall
     * number comes from the headers (`SYS_close_range`). Only
     * `ENOSYS` (a kernel older than the syscall) falls back to the
     * parent-side closing loops (`close` is async-signal-safe; the
     * numbers were listed in the parent before the fork). */
    {
      int use_fallback = 0;
#if defined(SYS_close_range)
      if (experr[1] > 3) {
        if (syscall(SYS_close_range, 3u, (unsigned int)(experr[1] - 1), 0u) != 0 &&
            errno == ENOSYS)
          use_fallback = 1;
      }
      if (!use_fallback &&
          syscall(SYS_close_range, (unsigned int)(experr[1] + 1), ~0u, 0u) != 0 &&
          errno == ENOSYS)
        use_fallback = 1;
#else
      use_fallback = 1;
#endif
      if (use_fallback) {
        if (open_fds) {
          for (size_t i = 0; i < open_fds_n; i++) {
            int fd = open_fds[i];
            if (fd > 2 && fd != experr[1]) close(fd);
          }
        } else {
          for (unsigned long fd = 3; fd < fd_limit; fd++) {
            if (fd != (unsigned long)experr[1]) close((int)fd);
          }
        }
      }
    }
    if (!fail && cwd_s && cwd_s[0]) {
      if (chdir(cwd_s) != 0) fail = errno;
    }
    if (!fail) {
      sigset_t empty;
      sigemptyset(&empty);
      sigprocmask(SIG_SETMASK, &empty, NULL);
      execve(exec_path, args, envp);
      fail = errno;
      if (fail == ENOEXEC && sh_args) {
        execve("/bin/sh", sh_args, envp);
        fail = errno;
      }
    }
    {
      int e = fail ? fail : EIO;
      ssize_t w = write(experr[1], &e, sizeof(e));
      (void)w;
    }
    _exit(127);
  }
  sigprocmask(SIG_SETMASK, &oldset, NULL);
  free(open_fds);
  if (pid < 0) {
    int e = errno;
    close_quiet(experr[0]);
    close_quiet(experr[1]);
    return e ? e : EIO;
  }
  /* Race the child's setpgid; either side establishes the group and a
   * duplicate setpgid to the same group succeeds, so ignore the result. */
  (void)setpgid(pid, pid);
  close_quiet(experr[1]);
  int child_err = 0;
  size_t got = 0;
  char buf[sizeof(int)];
  for (;;) {
    ssize_t nr = read(experr[0], buf + got, sizeof(buf) - got);
    if (nr > 0) {
      got += (size_t)nr;
      if (got >= sizeof(buf)) break;
    } else if (nr == 0) {
      break;
    } else if (errno == EINTR) {
      continue;
    } else {
      break;
    }
  }
  close_quiet(experr[0]);
  if (got == sizeof(buf)) {
    memcpy(&child_err, buf, sizeof(child_err));
    int status = 0;
    pid_t w;
    do { w = waitpid(pid, &status, 0); } while (w == -1 && errno == EINTR);
    (void)w;
    return child_err ? child_err : EIO;
  }
  if (got != 0) {
    int status = 0;
    pid_t w;
    do { w = waitpid(pid, &status, 0); } while (w == -1 && errno == EINTR);
    (void)w;
    return EIO;
  }
  *out_pid = pid;
  return 0;
}
#endif

/*
 * benitoite_spawn_pgrp(cmd, argv, cwd, env_mods, has_stdin) : IO UInt64
 * Spawns `cmd` (searched in the child's PATH when it contains no slash)
 * with `argv` (without argv[0]), in `cwd` (empty means inherit), with the
 * environment modifications applied to a copy of this process's
 * environment (or to an empty one when clear_env != 0), and with stdin
 * from a pipe (when has_stdin != 0) or /dev/null, and stdout and stderr to
 * pipes. Returns the child handle, or an IO error.
 */
lean_obj_res benitoite_spawn_pgrp(b_lean_obj_arg cmd, b_lean_obj_arg argv,
                                  b_lean_obj_arg cwd, b_lean_obj_arg env_mods,
                                  uint32_t clear_env, uint32_t has_stdin,
                                  lean_obj_arg w_or_s) {
  (void)w_or_s;
  const char *cmd_s = lean_string_cstr(cmd);
  const char *cwd_s = lean_string_cstr(cwd);
  size_t nargs = lean_array_size(argv);
  char **args = malloc((nargs + 2) * sizeof(char *));
  char **envp = build_envp(env_mods, clear_env);
  int inpipe[2] = {-1, -1}, outpipe[2] = {-1, -1}, errpipe[2] = {-1, -1};
  benitoite_child_t *child = NULL;
  char *exec_path = NULL;
  char **sh_args = NULL;
  char errbuf[256];
  int rc = 0;

  if (!args || !envp) { rc = ENOMEM; goto fail_early; }
  args[0] = (char *)cmd_s;
  for (size_t i = 0; i < nargs; i++) {
    args[i + 1] = (char *)lean_string_cstr(lean_array_get_core(argv, i));
  }
  args[nargs + 1] = NULL;

  if (make_pipe(outpipe) != 0 || make_pipe(errpipe) != 0 ||
      (has_stdin && make_pipe(inpipe) != 0)) {
    rc = errno ? errno : EIO;
    goto fail_early;
  }

  /* Resolve the executable and prepare the shell-fallback argv in the
   * parent; the Linux child must not allocate between fork and exec. */
  rc = resolve_executable(cmd_s, envp, cwd_s, &exec_path);
  if (rc == 0) {
    sh_args = build_sh_args(exec_path, args, nargs);
    if (!sh_args) rc = ENOMEM;
  }

  child = malloc(sizeof(benitoite_child_t));
  if (!child && rc == 0) rc = ENOMEM;

  if (rc == 0) {
    pid_t pid = 0;
#if defined(__APPLE__)
    rc = spawn_with_posix_spawn(exec_path, args, sh_args, envp, has_stdin,
                                inpipe, outpipe, errpipe, cwd_s, &pid);
#else
    rc = spawn_with_fork(exec_path, args, sh_args, envp, has_stdin,
                         inpipe, outpipe, errpipe, cwd_s, &pid);
#endif
    if (rc == 0) child->pid = pid;
  }

  if (rc != 0) {
    snprintf(errbuf, sizeof(errbuf), "failed to spawn '%s': %s", cmd_s, strerror(rc));
    free(child);
    free(exec_path);
    free(sh_args);
    close_quiet(inpipe[0]); close_quiet(inpipe[1]);
    close_quiet(outpipe[0]); close_quiet(outpipe[1]);
    close_quiet(errpipe[0]); close_quiet(errpipe[1]);
    free(args);
    free_envp(envp);
    return io_error(errbuf);
  }

  /* Parent keeps the stdin write end (if any) and both read ends. */
  close_quiet(inpipe[0]);
  close_quiet(outpipe[1]);
  close_quiet(errpipe[1]);
  child->stdin_fd = has_stdin ? inpipe[1] : -1;
  child->stdout_fd = outpipe[0];
  child->stderr_fd = errpipe[0];
  free(args);
  free_envp(envp);
  free(exec_path);
  free(sh_args);
  return io_u64((uint64_t)(uintptr_t)child);

fail_early:
  snprintf(errbuf, sizeof(errbuf), "failed to spawn '%s': %s", cmd_s, strerror(rc ? rc : errno));
  close_quiet(inpipe[0]); close_quiet(inpipe[1]);
  close_quiet(outpipe[0]); close_quiet(outpipe[1]);
  close_quiet(errpipe[0]); close_quiet(errpipe[1]);
  free(args);
  free_envp(envp);
  free(exec_path);
  free(sh_args);
  return io_error(errbuf);
}

static benitoite_child_t *to_child(uint64_t h) {
  return (benitoite_child_t *)(uintptr_t)h;
}

/* benitoite_child_pid(handle) : IO UInt32 (0xFFFFFFFF for a null handle) */
lean_obj_res benitoite_child_pid(uint64_t h, lean_obj_arg w_or_s) {
  (void)w_or_s;
  benitoite_child_t *c = to_child(h);
  return io_u32(c ? (uint32_t)c->pid : 0xFFFFFFFFu);
}

/* benitoite_child_fd(handle, which) : IO UInt32
 * which: 0 = stdin write end, 1 = stdout read end, 2 = stderr read end.
 * Absent streams report 0xFFFFFFFF. */
lean_obj_res benitoite_child_fd(uint64_t h, uint32_t which, lean_obj_arg w_or_s) {
  (void)w_or_s;
  benitoite_child_t *c = to_child(h);
  int fd = -1;
  if (c) {
    if (which == 0) fd = c->stdin_fd;
    else if (which == 1) fd = c->stdout_fd;
    else if (which == 2) fd = c->stderr_fd;
  }
  return io_u32(fd >= 0 ? (uint32_t)fd : 0xFFFFFFFFu);
}

/* benitoite_free_child(handle) : IO UInt32 (frees the handle struct only) */
lean_obj_res benitoite_free_child(uint64_t h, lean_obj_arg w_or_s) {
  (void)w_or_s;
  free(to_child(h));
  return io_u32(1);
}

/*
 * benitoite_wait_exited(pid) : IO UInt32
 * Blocks until the child exits, WITHOUT reaping it (`waitid` with
 * `WEXITED | WNOWAIT`): the child remains a zombie whose pid stays
 * reserved, so no other process can reuse the pid (or the process-group
 * id) while the caller stops its watcher and sweeps the group. Returns 1
 * when the exit was observed, 0 on error.
 */
lean_obj_res benitoite_wait_exited(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
  siginfo_t si;
  memset(&si, 0, sizeof(si));
  int r;
  do {
    r = waitid(P_PID, (pid_t)pid, &si, WEXITED | WNOWAIT);
  } while (r == -1 && errno == EINTR);
  return io_u32(r == 0 ? 1u : 0u);
}

/*
 * benitoite_wait4_rusage(pid) : IO String
 * Blocks until the child exits, then returns "<exitCode>:<peakRssBytes>"
 * (exitCode is 128+signal when killed by a signal), or "error:<errno>".
 * Peak RSS comes from `wait4`'s rusage: bytes on macOS, KiB on Linux.
 * This call reaps the child; use `benitoite_wait_exited` first when the
 * caller must finish its watcher before reaping.
 */
lean_obj_res benitoite_wait4_rusage(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
  int status = 0;
  struct rusage ru;
  memset(&ru, 0, sizeof(ru));
  pid_t r;
  do {
    r = wait4((pid_t)pid, &status, 0, &ru);
  } while (r == -1 && errno == EINTR);
  if (r == -1) {
    char buf[64];
    snprintf(buf, sizeof(buf), "error:%d", errno);
    return io_str(buf);
  }
  int code;
  if (WIFEXITED(status)) code = WEXITSTATUS(status);
  else if (WIFSIGNALED(status)) code = 128 + WTERMSIG(status);
  else code = 1;
  unsigned long long peak;
#ifdef __APPLE__
  peak = (unsigned long long)ru.ru_maxrss;
#else
  peak = (unsigned long long)ru.ru_maxrss * 1024ULL;
#endif
  if (ru.ru_maxrss < 0) peak = 0;
  char buf[96];
  snprintf(buf, sizeof(buf), "%d:%llu", code, peak);
  return io_str(buf);
}

/* benitoite_getpgrp() : IO UInt32, the caller's own process group. */
lean_obj_res benitoite_getpgrp(lean_obj_arg w_or_s) {
  (void)w_or_s;
  return io_u32((uint32_t)getpgrp());
}

/* benitoite_kill_pgrp(pid) : IO UInt32 (1 when the group was signalled or
 * already gone, 0 on other errors). Callers must only use it while the
 * child is unreaped (running or a zombie reserving the pid), never after
 * `benitoite_wait4_rusage` has reaped it. The ids 0 and 1 (and anything
 * that is not a positive pid) are refused with 0 and nothing is
 * signalled: `kill(0, …)` would hit the caller's own group and
 * `kill(-1, …)` every process the user may signal. */
lean_obj_res benitoite_kill_pgrp(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
  if ((pid_t)pid <= 1) return io_u32(0);
  if (kill(-(pid_t)pid, SIGKILL) == 0) return io_u32(1);
  return io_u32(errno == ESRCH ? 1 : 0);
}

/* Strict UTF-8 validation (rejects overlong forms, surrogates, truncated
 * sequences, and code points above U+10FFFF), so captured output is
 * checked exactly like the previous `Handle.readToEnd` checked it. */
static int valid_utf8(const unsigned char *s, size_t len) {
  size_t i = 0;
  while (i < len) {
    unsigned char c = s[i];
    if (c < 0x80) { i++; continue; }
    uint32_t cp;
    size_t need;
    if ((c & 0xE0) == 0xC0) { cp = c & 0x1F; need = 1; if (cp < 2) return 0; }
    else if ((c & 0xF0) == 0xE0) { cp = c & 0x0F; need = 2; }
    else if ((c & 0xF8) == 0xF0) { cp = c & 0x07; need = 3; }
    else return 0;
    if (i + need >= len) return 0;
    for (size_t j = 1; j <= need; j++) {
      unsigned char cc = s[i + j];
      if ((cc & 0xC0) != 0x80) return 0;
      cp = (cp << 6) | (cc & 0x3F);
    }
    if (need == 2 && cp < 0x800) return 0;
    if (need == 3 && cp < 0x10000) return 0;
    if (cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0;
    i += need + 1;
  }
  return 1;
}

/* benitoite_read_all(fd) : IO String (reads until EOF). Allocation and
 * read failures, and invalid UTF-8, are IO errors: a truncated or
 * repaired capture must never be compared as if it were the output. */
lean_obj_res benitoite_read_all(uint32_t fd, lean_obj_arg w_or_s) {
  (void)w_or_s;
  size_t cap = 16384, len = 0;
  char *buf = malloc(cap);
  if (!buf) return io_error("failed to allocate capture buffer");
  for (;;) {
    if (len == cap) {
      size_t ncap = cap * 2;
      char *nbuf = realloc(buf, ncap);
      if (!nbuf) { free(buf); return io_error("failed to grow capture buffer"); }
      buf = nbuf;
      cap = ncap;
    }
    ssize_t nr = read((int)fd, buf + len, cap - len);
    if (nr > 0) {
      len += (size_t)nr;
    } else if (nr == 0) {
      break;
    } else if (errno == EINTR) {
      continue;
    } else {
      int e = errno;
      free(buf);
      char msg[128];
      snprintf(msg, sizeof(msg), "failed to read captured output: %s", strerror(e));
      return io_error(msg);
    }
  }
  if (!valid_utf8((const unsigned char *)buf, len)) {
    free(buf);
    return io_error("captured output is not valid UTF-8");
  }
  lean_obj_res s = lean_mk_string_from_bytes(buf, len);
  free(buf);
  return lean_io_result_mk_ok(s);
}

/* benitoite_write_all(fd, data) : IO UInt32 (1 on success, 0 on error).
 * `lean_string_size` includes the terminating NUL, which is not part of
 * the data and must not be written. */
lean_obj_res benitoite_write_all(uint32_t fd, b_lean_obj_arg data, lean_obj_arg w_or_s) {
  (void)w_or_s;
  const char *s = lean_string_cstr(data);
  size_t total = lean_string_size(data);
  size_t left = total > 0 ? total - 1 : 0;
  const char *p = s;
  while (left > 0) {
    ssize_t nw = write((int)fd, p, left);
    if (nw > 0) {
      p += (size_t)nw;
      left -= (size_t)nw;
    } else if (nw < 0 && errno == EINTR) {
      continue;
    } else {
      return io_u32(0);
    }
  }
  return io_u32(1);
}

/* benitoite_close_fd(fd) : IO UInt32 (always 1; closing is best-effort) */
lean_obj_res benitoite_close_fd(uint32_t fd, lean_obj_arg w_or_s) {
  (void)w_or_s;
  close((int)fd);
  return io_u32(1);
}

/* benitoite_dup_fd(fd) : IO UInt32 (the duplicate, or 0xFFFFFFFF on
 * error/absent). Reader tasks read from their own duplicate so the
 * caller closing the original capture fd (on the incomplete-capture
 * path) can never let a still-running reader consume a reused fd
 * number belonging to another task. The duplicate is close-on-exec
 * (`F_DUPFD_CLOEXEC` with a floor of 3, the first non-standard slot),
 * so a concurrent spawn can never inherit it. There is deliberately
 * no fallback to plain `dup`: a duplicate without the flag could leak
 * into a later spawn, so any failure is reported as an error instead. */
lean_obj_res benitoite_dup_fd(uint32_t fd, lean_obj_arg w_or_s) {
  (void)w_or_s;
  if (fd == 0xFFFFFFFFu) return io_u32(0xFFFFFFFFu);
  int r = fcntl((int)fd, F_DUPFD_CLOEXEC, 3);
  return io_u32(r >= 0 ? (uint32_t)r : 0xFFFFFFFFu);
}

/* benitoite_fd_cloexec(fd) : IO UInt32 — test support: 1 when the
 * close-on-exec flag is set, 0 when clear, 0xFFFFFFFF on error. Lets
 * the self-test prove a duplicate is close-on-exec directly (on macOS
 * the spawn flag would hide a missing flag on the duplicate). */
lean_obj_res benitoite_fd_cloexec(uint32_t fd, lean_obj_arg w_or_s) {
  (void)w_or_s;
  int fl = fcntl((int)fd, F_GETFD);
  if (fl < 0) return io_u32(0xFFFFFFFFu);
  return io_u32(fl & FD_CLOEXEC ? 1u : 0u);
}

/* benitoite_ignore_sigpipe() : IO UInt32 — test support: ignore SIGPIPE
 * in this process so a child spawned afterwards can be checked for
 * having the default disposition restored. (The probe child must not be
 * a Lean program: the Lean runtime ignores SIGPIPE again at startup,
 * which would mask the engine's reset — the self-test uses /bin/sh
 * sending itself SIGPIPE instead.) */
lean_obj_res benitoite_ignore_sigpipe(lean_obj_arg w_or_s) {
  (void)w_or_s;
  signal(SIGPIPE, SIG_IGN);
  return io_u32(1);
}

/* benitoite_open_no_cloexec(path) : IO UInt32 — test support: open
 * `path` read-only WITHOUT close-on-exec and return the fd (or
 * 0xFFFFFFFF). Lets the self-test hold a deliberately leaky fd in the
 * parent and prove a managed child does not inherit it. */
lean_obj_res benitoite_open_no_cloexec(b_lean_obj_arg path, lean_obj_arg w_or_s) {
  (void)w_or_s;
  int fd = open(lean_string_cstr(path), O_RDONLY);
  return io_u32(fd >= 0 ? (uint32_t)fd : 0xFFFFFFFFu);
}

/* benitoite_resume_pid(pid) : IO UInt32 (1 when SIGCONT was delivered,
 * 0 otherwise). Used to resume a child started stopped by
 * `benitoite_spawn_stopped` once it has been moved into its cgroup. The
 * ids 0 and 1 (and anything that is not a positive pid) are refused with
 * 0, as in `benitoite_kill_pgrp`. */
lean_obj_res benitoite_resume_pid(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
  if ((pid_t)pid <= 1) return io_u32(0);
  return io_u32(kill((pid_t)pid, SIGCONT) == 0 ? 1u : 0u);
}

/* benitoite_kill_pid(pid) : IO UInt32 (1 when SIGKILL was delivered or
 * the process is already gone, 0 on other errors). Single-process
 * counterpart of `benitoite_kill_pgrp`, for cgroup cleanup loops that
 * read pids from `cgroup.procs`. The ids 0 and 1 (and anything that is not
 * a positive pid) are refused with 0, as in `benitoite_kill_pgrp`. */
lean_obj_res benitoite_kill_pid(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
  if ((pid_t)pid <= 1) return io_u32(0);
  if (kill((pid_t)pid, SIGKILL) == 0) return io_u32(1);
  return io_u32(errno == ESRCH ? 1 : 0);
}

/* A command named by a path (it contains '/') is not searched on PATH, so
 * `resolve_executable` returns it as given. `benitoite_spawn_stopped`
 * cannot report an `execve` failure to the parent (the child execs after
 * it is resumed), so it checks such a path before the fork, as the PATH
 * search checks its candidates: it must name an existing regular file
 * this process may execute. Returns 0 or the errno to report. */
static int __attribute__((unused)) check_named_executable(const char *path) {
  struct stat st;
  if (stat(path, &st) != 0) return errno ? errno : ENOENT;
  if (!S_ISREG(st.st_mode)) return EACCES;
  if (access(path, X_OK) != 0) return errno ? errno : EACCES;
  return 0;
}

#if defined(__linux__)
/*
 * benitoite_spawn_stopped(cmd, args, env_mods, clear_env) : IO UInt32
 *
 * Fork and stop a child that inherits this process's standard streams,
 * resets every signal disposition to the default (so an inherited
 * ignored `SIGPIPE` does not leak through a Lean helper process), closes
 * every inherited fd above the standard three, and then stops itself
 * with SIGSTOP before `execve`. The parent waits (with
 * `waitpid(WUNTRACED)`) until the stop is observed and returns the
 * child's pid at once; the caller moves the stopped pid into its target
 * cgroup and resumes it with `benitoite_resume_pid`, so the command
 * allocates nothing before it is inside the cgroup — no pid file,
 * polling, or shell shim is involved. The child is also placed in its
 * own process group: it calls `setpgid(0, 0)` before unblocking signals
 * and the parent calls `setpgid(pid, pid)` after the fork, so the group
 * exists whichever runs first. Command resolution and the `ENOEXEC`
 * shell fallback match `benitoite_spawn_pgrp`; a command named by a path
 * must also name an existing regular file this process may execute
 * (`check_named_executable`). Resolution failures are reported to the
 * caller as spawn errors before the fork; if the final `execve` still
 * fails, the child exits 127. Between fork and exec the child calls
 * only async-signal-safe functions (`signal`, `setpgid`, `sigprocmask`,
 * `kill`, `getpid`, `syscall`/`close`, `execve`, `_exit`); all
 * allocation happens in the parent. Linux only: the
 * cgroup helper that needs this exists only there.
 */
lean_obj_res benitoite_spawn_stopped(b_lean_obj_arg cmd, b_lean_obj_arg argv,
                                     b_lean_obj_arg env_mods, uint32_t clear_env,
                                     lean_obj_arg w_or_s) {
  (void)w_or_s;
  const char *cmd_s = lean_string_cstr(cmd);
  size_t nargs = lean_array_size(argv);
  char **args = malloc((nargs + 2) * sizeof(char *));
  char **envp = build_envp(env_mods, clear_env);
  char **sh_args = NULL;
  char *exec_path = NULL;
  char errbuf[256];
  int rc = 0;
  unsigned long fd_limit = 65536;
  if (!args || !envp) { rc = ENOMEM; goto stopped_fail; }
  args[0] = (char *)cmd_s;
  for (size_t i = 0; i < nargs; i++) {
    args[i + 1] = (char *)lean_string_cstr(lean_array_get_core(argv, i));
  }
  args[nargs + 1] = NULL;
  rc = resolve_executable(cmd_s, envp, "", &exec_path);
  if (rc == 0 && strchr(cmd_s, '/') != NULL) rc = check_named_executable(exec_path);
  if (rc == 0) {
    sh_args = build_sh_args(exec_path, args, nargs);
    if (!sh_args) rc = ENOMEM;
  }
  {
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) {
      fd_limit = rl.rlim_cur < 1048576UL ? (unsigned long)rl.rlim_cur : 1048576UL;
    }
  }
  if (rc != 0) goto stopped_fail;
  {
    sigset_t allset, oldset;
    sigfillset(&allset);
    if (sigprocmask(SIG_BLOCK, &allset, &oldset) != 0) {
      rc = errno ? errno : EIO;
      goto stopped_fail;
    }
    pid_t pid = fork();
    if (pid == 0) {
      /* Child: async-signal-safe calls only from here to exec/_exit. */
      for (int s = 1; s < NSIG; s++) {
        if (s == SIGKILL || s == SIGSTOP) continue;
        signal(s, SIG_DFL);
      }
#if defined(SYS_close_range)
      if (syscall(SYS_close_range, 3u, ~0u, 0u) != 0 && errno == ENOSYS) {
        for (unsigned long fd = 3; fd < fd_limit; fd++) close((int)fd);
      }
#else
      for (unsigned long fd = 3; fd < fd_limit; fd++) close((int)fd);
#endif
      (void)setpgid(0, 0);
      {
        sigset_t empty;
        sigemptyset(&empty);
        sigprocmask(SIG_SETMASK, &empty, NULL);
      }
      (void)kill(getpid(), SIGSTOP);
      execve(exec_path, args, envp);
      if (errno == ENOEXEC && sh_args) execve("/bin/sh", sh_args, envp);
      _exit(127);
    }
    sigprocmask(SIG_SETMASK, &oldset, NULL);
    if (pid < 0) {
      rc = errno ? errno : EIO;
      goto stopped_fail;
    }
    /* The child also calls setpgid(0, 0); whichever runs first sets up
     * the group. */
    (void)setpgid(pid, pid);
    {
      int status = 0;
      pid_t w;
      do { w = waitpid(pid, &status, WUNTRACED); } while (w == -1 && errno == EINTR);
      int stopped = (w == pid && WIFSTOPPED(status));
      if (!stopped) {
        /* The child exited (or could not be waited for) before stopping;
         * `waitpid` above already reaped it when it exited. */
        free(args);
        free_envp(envp);
        free(exec_path);
        free(sh_args);
        return io_error("failed to start stopped child: child did not stop");
      }
    }
    free(args);
    free_envp(envp);
    free(exec_path);
    free(sh_args);
    return io_u32((uint32_t)pid);
  }
stopped_fail:
  snprintf(errbuf, sizeof(errbuf), "failed to spawn stopped '%s': %s",
           cmd_s, strerror(rc ? rc : errno));
  free(args);
  free_envp(envp);
  free(exec_path);
  free(sh_args);
  return io_error(errbuf);
}
#else
lean_obj_res benitoite_spawn_stopped(b_lean_obj_arg cmd, b_lean_obj_arg argv,
                                     b_lean_obj_arg env_mods, uint32_t clear_env,
                                     lean_obj_arg w_or_s) {
  (void)cmd;
  (void)argv;
  (void)env_mods;
  (void)clear_env;
  (void)w_or_s;
  return io_error("benitoite_spawn_stopped is only available on Linux");
}
#endif
