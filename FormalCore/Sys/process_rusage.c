/* Process spawning in a new process group and kernel peak-RSS recovery
 * for the full-comparison tools (`FormalCore/Sys/Process.lean`).
 *
 * `benitoite_spawn_pgrp` starts the command directly with `posix_spawnp`
 * in a new process group (`POSIX_SPAWN_SETPGROUP`), wiring its standard
 * streams to pipes owned by the caller and returning the child pid at
 * once. No wrapper process is involved, so the returned pid is the
 * process-group id from the start.
 *
 * `benitoite_wait4_rusage` reaps the child with `wait4` and reports the
 * exit code together with the kernel's peak RSS (`ru_maxrss`, converted
 * to bytes: macOS reports bytes, Linux reports KiB). Even a command that
 * finishes before the first monitoring sample therefore has a measured
 * peak.
 *
 * `benitoite_kill_pgrp` kills a whole process group.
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

static int make_pipe(int fds[2]) {
  if (pipe(fds) != 0) return -1;
  fcntl(fds[0], F_SETFD, FD_CLOEXEC);
  fcntl(fds[1], F_SETFD, FD_CLOEXEC);
  return 0;
}

static int key_matches(const char *entry, const char *key, size_t keylen) {
  size_t i = 0;
  while (entry[i] && entry[i] != '=' && i < keylen) i++;
  return i == keylen && entry[i] == '=';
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
    if (!envp[n]) { free(envp); return NULL; }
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
          if (!copy) { for (size_t j = 0; j < n; j++) free(envp[j]); free(envp); return NULL; }
          free(envp[i]);
          envp[i] = copy;
          replaced = 1;
          break;
        }
      }
      if (!replaced) {
        envp[n] = strdup(mod);
        if (!envp[n]) { for (size_t j = 0; j < n; j++) free(envp[j]); free(envp); return NULL; }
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

/*
 * benitoite_spawn_pgrp(cmd, argv, cwd, env_mods, has_stdin) : IO UInt64
 * Spawns `cmd` (PATH-searched like `execvp`) with `argv` (without argv[0]),
 * in `cwd` (empty means inherit), with the environment modifications, and
 * with stdin from a pipe (when has_stdin != 0) or /dev/null, and stdout and
 * stderr to pipes. Returns the child handle, or an IO error.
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
    rc = errno;
    goto fail_early;
  }

  posix_spawn_file_actions_init(&actions);
  posix_spawnattr_init(&attr);
  posix_spawnattr_setpgroup(&attr, 0);
  posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
  rc = add_chdir(&actions, cwd_s);
  if (rc == 0) {
    if (has_stdin) {
      posix_spawn_file_actions_adddup2(&actions, inpipe[0], 0);
    } else {
      posix_spawn_file_actions_addopen(&actions, 0, "/dev/null", O_RDONLY, 0);
    }
    posix_spawn_file_actions_adddup2(&actions, outpipe[1], 1);
    posix_spawn_file_actions_adddup2(&actions, errpipe[1], 2);
    posix_spawn_file_actions_addclose(&actions, inpipe[0]);
    posix_spawn_file_actions_addclose(&actions, inpipe[1]);
    posix_spawn_file_actions_addclose(&actions, outpipe[0]);
    posix_spawn_file_actions_addclose(&actions, outpipe[1]);
    posix_spawn_file_actions_addclose(&actions, errpipe[0]);
    posix_spawn_file_actions_addclose(&actions, errpipe[1]);
  }

  child = malloc(sizeof(benitoite_child_t));
  if (!child && rc == 0) rc = ENOMEM;

  if (rc == 0) {
    pid_t pid = 0;
    rc = posix_spawnp(&pid, cmd_s, &actions, &attr, args, envp);
    if (rc == 0) child->pid = pid;
  }
  posix_spawn_file_actions_destroy(&actions);
  posix_spawnattr_destroy(&attr);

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
 * benitoite_wait4_rusage(pid) : IO String
 * Blocks until the child exits, then returns "<exitCode>:<peakRssBytes>"
 * (exitCode is 128+signal when killed by a signal), or "error:<errno>".
 * Peak RSS comes from `wait4`'s rusage: bytes on macOS, KiB on Linux.
 */
lean_obj_res benitoite_wait4_rusage(uint32_t pid, lean_obj_arg w_or_s) {
  (void)w_or_s;
  int status = 0;
  struct rusage ru;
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

/* benitoite_read_all(fd) : IO String (reads until EOF; a non-EINTR read
 * error ends the read with whatever was gathered) */
lean_obj_res benitoite_read_all(uint32_t fd, lean_obj_arg w_or_s) {
  (void)w_or_s;
  size_t cap = 16384, len = 0;
  char *buf = malloc(cap);
  if (!buf) return io_str("");
  for (;;) {
    if (len == cap) {
      size_t ncap = cap * 2;
      char *nbuf = realloc(buf, ncap);
      if (!nbuf) break;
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
      break;
    }
  }
  lean_obj_res s = lean_mk_string_from_bytes(buf, len);
  free(buf);
  return lean_io_result_mk_ok(s);
}

/* benitoite_write_all(fd, data) : IO UInt32 (1 on success, 0 on error) */
lean_obj_res benitoite_write_all(uint32_t fd, b_lean_obj_arg data, lean_obj_arg w_or_s) {
  (void)w_or_s;
  const char *s = lean_string_cstr(data);
  size_t left = lean_string_size(data);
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
