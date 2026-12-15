/* Process spawning in a new process group, pipe capture, and exit waiting
 * for the full-comparison tools (`FormalCore/Sys/ProcessExec.lean`).
 *
 * `benitoite_spawn_pgrp` starts the command directly with `posix_spawn`
 * in a new process group (`POSIX_SPAWN_SETPGROUP`), wiring its standard
 * streams to pipes owned by the caller and returning the child pid at
 * once. No wrapper process is involved, so the returned pid is the
 * process-group id from the start. The command is searched in the
 * *child's* `PATH` (from the built environment), matching the search the
 * previous wrapper-based launcher performed.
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
 *
 * Handles are heap structs whose address is passed to Lean as a UInt64;
 * the fds inside stay owned by the caller and are closed there.
 */
#define _GNU_SOURCE 1
#define _DEFAULT_SOURCE 1
#define _DARWIN_C_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <lean/lean.h>

extern char **environ;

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

/* Pipes are born close-on-exec where the platform allows it, so a
 * concurrent spawn on another thread can never inherit a pipe end and
 * block the reader in this process. (macOS has no `pipe2`; there the
 * `POSIX_SPAWN_CLOEXEC_DEFAULT` spawn flag closes every inherited fd
 * above the standard three in the child.) */
static int make_pipe(int fds[2]) {
#if defined(__linux__)
  return pipe2(fds, O_CLOEXEC);
#else
  if (pipe(fds) != 0) return -1;
  fcntl(fds[0], F_SETFD, FD_CLOEXEC);
  fcntl(fds[1], F_SETFD, FD_CLOEXEC);
  return 0;
#endif
}

static int key_matches(const char *entry, const char *key, size_t keylen) {
  size_t i = 0;
  while (entry[i] && entry[i] != '=' && i < keylen) i++;
  return i == keylen && entry[i] == '=';
}

static void free_envp_upto(char **envp, size_t n) {
  if (!envp) return;
  for (size_t i = 0; i < n; i++) free(envp[i]);
  free(envp);
}

/* Build the child environment: a copy of `environ` with each modification
 * applied. A modification is "KEY=value" (set) or "-KEY" (unset). */
static char **build_envp(b_lean_obj_arg mods) {
  size_t nenv = 0;
  while (environ && environ[nenv]) nenv++;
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

static int add_chdir(posix_spawn_file_actions_t *actions, const char *cwd) {
  if (!cwd || !cwd[0]) return 0;
  /* macOS and glibc (2.29 or later) both provide the `_np` form; glibc 2.41
   * still declares only that form. */
  return posix_spawn_file_actions_addchdir_np(actions, cwd);
}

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

/*
 * benitoite_spawn_pgrp(cmd, argv, cwd, env_mods, has_stdin) : IO UInt64
 * Spawns `cmd` (searched in the child's PATH when it contains no slash)
 * with `argv` (without argv[0]), in `cwd` (empty means inherit), with the
 * environment modifications, and with stdin from a pipe (when has_stdin
 * != 0) or /dev/null, and stdout and stderr to pipes. Returns the child
 * handle, or an IO error.
 */
lean_obj_res benitoite_spawn_pgrp(b_lean_obj_arg cmd, b_lean_obj_arg argv,
                                  b_lean_obj_arg cwd, b_lean_obj_arg env_mods,
                                  uint32_t has_stdin, lean_obj_arg w_or_s) {
  (void)w_or_s;
  const char *cmd_s = lean_string_cstr(cmd);
  const char *cwd_s = lean_string_cstr(cwd);
  size_t nargs = lean_array_size(argv);
  char **args = malloc((nargs + 2) * sizeof(char *));
  char **envp = build_envp(env_mods);
  int inpipe[2] = {-1, -1}, outpipe[2] = {-1, -1}, errpipe[2] = {-1, -1};
  benitoite_child_t *child = NULL;
  posix_spawn_file_actions_t actions;
  posix_spawnattr_t attr;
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

  note_rc(&rc, posix_spawn_file_actions_init(&actions));
  note_rc(&rc, posix_spawnattr_init(&attr));
  if (rc == 0) {
    sigset_t empty;
    sigemptyset(&empty);
    note_rc(&rc, posix_spawnattr_setpgroup(&attr, 0));
    /* CLOEXEC_DEFAULT (macOS) closes inherited pipe fds in the child even
     * if they were created after the last `fcntl`; SETSIGMASK/SETSIGDEF
     * with empty sets give the child the default signal mask and
     * dispositions instead of the parent's. */
    int flags = POSIX_SPAWN_SETPGROUP | POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF;
#if defined(__APPLE__)
    flags |= POSIX_SPAWN_CLOEXEC_DEFAULT;
#endif
    note_rc(&rc, posix_spawnattr_setflags(&attr, (short)flags));
    note_rc(&rc, posix_spawnattr_setsigmask(&attr, &empty));
    note_rc(&rc, posix_spawnattr_setsigdefault(&attr, &empty));
  }
  if (rc == 0) note_rc(&rc, add_chdir(&actions, cwd_s));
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

  child = malloc(sizeof(benitoite_child_t));
  if (!child && rc == 0) rc = ENOMEM;

  if (rc == 0) {
    pid_t pid = 0;
    if (strchr(cmd_s, '/') != NULL) {
      rc = posix_spawn(&pid, cmd_s, &actions, &attr, args, envp);
    } else {
      /* Search the child's PATH: `posix_spawnp` would use the parent's. */
      const char *child_path = NULL;
      for (size_t i = 0; envp[i]; i++) {
        if (key_matches(envp[i], "PATH", 4)) { child_path = envp[i] + 5; break; }
      }
      if (!child_path) {
        rc = posix_spawnp(&pid, cmd_s, &actions, &attr, args, envp);
      } else {
        rc = ENOENT;
        const char *p = child_path;
        for (;;) {
          const char *colon = strchr(p, ':');
          size_t dlen = colon ? (size_t)(colon - p) : strlen(p);
          char cand[4096];
          int w;
          if (dlen == 0) {
            w = snprintf(cand, sizeof(cand), "./%s", cmd_s);
          } else {
            w = snprintf(cand, sizeof(cand), "%.*s/%s", (int)dlen, p, cmd_s);
          }
          if (w >= 0 && (size_t)w < sizeof(cand)) {
            pid_t cand_pid = 0;
            int crc = posix_spawn(&cand_pid, cand, &actions, &attr, args, envp);
            if (crc == 0) { pid = cand_pid; rc = 0; break; }
            rc = crc;
            if (crc != ENOENT && crc != ENOTDIR) break;
          } else {
            rc = ENAMETOOLONG;
            break;
          }
          if (!colon) break;
          p = colon + 1;
        }
      }
    }
    if (rc == 0) child->pid = pid;
  }
  note_rc(&rc, posix_spawn_file_actions_destroy(&actions));
  note_rc(&rc, posix_spawnattr_destroy(&attr));

  if (rc != 0) {
    snprintf(errbuf, sizeof(errbuf), "failed to spawn '%s': %s", cmd_s, strerror(rc));
    free(child);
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
  return io_u64((uint64_t)(uintptr_t)child);

fail_early:
  snprintf(errbuf, sizeof(errbuf), "failed to spawn '%s': %s", cmd_s, strerror(rc ? rc : errno));
  close_quiet(inpipe[0]); close_quiet(inpipe[1]);
  close_quiet(outpipe[0]); close_quiet(outpipe[1]);
  close_quiet(errpipe[0]); close_quiet(errpipe[1]);
  free(args);
  free_envp(envp);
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

/* benitoite_kill_pgrp(pid) : IO UInt32 (1 when the group was signalled or
 * already gone, 0 on other errors) */
lean_obj_res benitoite_kill_pgrp(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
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
