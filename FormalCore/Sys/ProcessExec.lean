/-
Subprocess execution without resource monitoring: spawning a command in
its own process group, capturing stdin/stdout/stderr through pipes,
waiting for exit, and decoding the exit code and the kernel's peak RSS
record (`wait4` rusage). Killing a run (`killProcessTree`) samples the
process tree *before* any kill — while the unreaped root still anchors
its descendants' parent links — and kills every descendant process
group first, the root's own group last, so descendants that entered a
group of their own (a `formalSuite` child run through
`benitoite_spawn_pgrp`, for instance) die with their root.

A managed process is started directly in its own process group by the C
helper in `process_exec.c` (`posix_spawn` on macOS, `fork`/`execve` on
Linux — the toolchain's glibc 2.26 has no `addchdir_np`), so its pid and
group are known at once; no wrapper process or pid file is involved.
Exit is awaited in two steps: `waitid` with `WEXITED | WNOWAIT`
observes the exit without reaping (the zombie keeps the pid and group id
reserved), and `wait4` then reaps the child and yields the exit code and
`ru_maxrss`. Every group kill happens before that reap, while the pid
cannot have been reused. Because comparison tools decide their verdicts
from the captured streams, the exit code, and the timeout flag, this
module is part of every semantic task key that reaches it; the
RSS-sampling monitor in `FormalCore/Sys/ProcessMonitor.lean` is the
part kept out.
-/
import Lean.Data.Json
import Std.Data.HashMap

namespace FormalCore.Sys.Process
open Lean

structure CmdSpec where
  cmd : String
  args : Array String := #[]
  cwd : Option System.FilePath := none
  env : Array (String × Option String) := #[]
  /-- Start the child from an empty environment with the entries of `env`
      applied in order (`some` sets the variable, `none` removes it),
      instead of a copy of this process's environment with `env` applied.
      The command is then searched in the `PATH` of that environment. -/
  clearEnv : Bool := false
  stdinData : Option String := none
  timeoutSec : Option Nat := none
  memoryLimitBytes : Option Nat := none
  /-- Test-only hook: fail the run as if RSS measurement itself had failed,
      so the fail-closed path can be exercised. Never set outside tests. -/
  simulateMeasurementFailure : Bool := false
  deriving Inhabited

structure CmdResult where
  exitCode : Nat
  stdout : String
  stderr : String
  elapsedMs : Nat
  peakRssBytes : Option Nat := none
  timedOut : Bool := false
  oomKilled : Bool := false
  processGroup : Bool := false
  memoryMeasured : Bool := false
  measurementError? : Option String := none
  deriving Repr, ToJson, FromJson

def detectOS : IO String := do
  let r ← IO.Process.output { cmd := "uname", args := #["-s"] }
  return r.stdout.trimAscii.toString

def detectArch : IO String := do
  let r ← IO.Process.output { cmd := "uname", args := #["-m"] }
  return r.stdout.trimAscii.toString

def detectHost : IO String := do
  let r ← IO.Process.output { cmd := "hostname", args := #[] }
  return r.stdout.trimAscii.toString

/-- Sentinel for an absent stream in the C helper's fd accessors. -/
def noFd : UInt32 := 0xFFFFFFFF

@[extern "benitoite_spawn_pgrp"]
def spawnPgrp (cmd : @& String) (args : @& Array String) (cwd : @& String)
    (envMods : @& Array String) (clearEnv : UInt32) (hasStdin : UInt32) : IO UInt64 :=
  panic! "benitoite_spawn_pgrp extern"

@[extern "benitoite_child_pid"]
def childPid (handle : UInt64) : IO UInt32 :=
  panic! "benitoite_child_pid extern"

@[extern "benitoite_child_fd"]
def childFd (handle : UInt64) (which : UInt32) : IO UInt32 :=
  panic! "benitoite_child_fd extern"

@[extern "benitoite_free_child"]
def freeChild (handle : UInt64) : IO UInt32 :=
  panic! "benitoite_free_child extern"

@[extern "benitoite_wait_exited"]
def waitExited (pid : UInt32) : IO UInt32 :=
  panic! "benitoite_wait_exited extern"

@[extern "benitoite_wait4_rusage"]
def wait4Rusage (pid : UInt32) : IO String :=
  panic! "benitoite_wait4_rusage extern"

/-- SIGKILL the process group `pid` (1 when signalled or already gone,
    0 otherwise). The ids 0 and 1 are refused (0 is returned without
    signalling): `kill(0, …)` would hit this process's own group and
    `kill(-1, …)` every process this user may signal. -/
@[extern "benitoite_kill_pgrp"]
def killPgrp (pid : UInt32) : IO UInt32 :=
  panic! "benitoite_kill_pgrp extern"

/-- The process group id of this process (`getpgrp`). -/
@[extern "benitoite_getpgrp"]
def getPgrp : IO UInt32 :=
  panic! "benitoite_getpgrp extern"

@[extern "benitoite_read_all"]
def readAllFd (fd : UInt32) : IO String :=
  panic! "benitoite_read_all extern"

@[extern "benitoite_write_all"]
def writeAllFd (fd : UInt32) (data : @& String) : IO UInt32 :=
  panic! "benitoite_write_all extern"

@[extern "benitoite_close_fd"]
def closeFd (fd : UInt32) : IO UInt32 :=
  panic! "benitoite_close_fd extern"

@[extern "benitoite_dup_fd"]
def dupFd (fd : UInt32) : IO UInt32 :=
  panic! "benitoite_dup_fd extern"

/-- Test support: 1 when `fd`'s close-on-exec flag is set, 0 when clear,
    `0xFFFFFFFF` on error (see the C helper). -/
@[extern "benitoite_fd_cloexec"]
def fdCloexecFlag (fd : UInt32) : IO UInt32 :=
  panic! "benitoite_fd_cloexec extern"

/-- Test support: ignore `SIGPIPE` in this process (see the C helper). -/
@[extern "benitoite_ignore_sigpipe"]
def ignoreSigpipe : IO UInt32 :=
  panic! "benitoite_ignore_sigpipe extern"

/-- Test support: open a file without close-on-exec (see the C helper),
    so the self-test can hold a deliberately leaky parent fd. -/
@[extern "benitoite_open_no_cloexec"]
def openNoCloexec (path : @& String) : IO UInt32 :=
  panic! "benitoite_open_no_cloexec extern"

/-- Spawn a command that inherits this process's standard streams,
    resets every signal disposition to the default, closes inherited
    fds above the standard three, and stops itself (SIGSTOP) before
    exec; returns its pid once the stop is observed (see the C helper).
    Linux only (the cgroup helper). -/
@[extern "benitoite_spawn_stopped"]
def spawnStopped (cmd : @& String) (args : @& Array String)
    (envMods : @& Array String) (clearEnv : UInt32) : IO UInt32 :=
  panic! "benitoite_spawn_stopped extern"

/-- Resume a stopped child with SIGCONT (1 when delivered, 0 otherwise).
    The ids 0 and 1 are refused (0 is returned without signalling), as in
    `killPgrp`. -/
@[extern "benitoite_resume_pid"]
def resumePid (pid : UInt32) : IO UInt32 :=
  panic! "benitoite_resume_pid extern"

/-- SIGKILL one pid (1 when delivered or already gone, 0 otherwise). The
    ids 0 and 1 are refused (0 is returned without signalling), as in
    `killPgrp`. -/
@[extern "benitoite_kill_pid"]
def killPid (pid : UInt32) : IO UInt32 :=
  panic! "benitoite_kill_pid extern"

/-- The arguments that carry an empty-environment request through the
    Linux cgroup helper (`formalPlan _scope-child`): `--clear-env <n>`
    followed by the `n` entries of `env` in order, `KEY=value` for a
    `some` value and `-KEY` for `none` — the same entries the other paths
    hand to the spawn helper, which applies them in order to the empty
    environment (`-KEY` removes an earlier `KEY`). `systemd-run` itself
    keeps this process's environment (it needs the user session's
    variables); the helper starts the command from these entries alone. -/
def clearEnvHelperArgs (env : Array (String × Option String)) : Array String :=
  let kvs := env.map fun (k, v) =>
    match v with
    | some val => s!"{k}={val}"
    | none => s!"-{k}"
  #["--clear-env", toString kvs.size] ++ kvs

/-- Split the helper arguments written by `clearEnvHelperArgs` from the
    command that follows them: `(some entries, command and arguments)`, or
    `(none, args)` when the arguments do not start with `--clear-env`. -/
def splitClearEnvHelperArgs : List String → Except String (Option (Array String) × List String)
  | "--clear-env" :: nStr :: more =>
    match nStr.toNat? with
    | some n =>
      if more.length < n then
        .error s!"--clear-env {n}: only {more.length} arguments follow"
      else .ok (some (more.take n).toArray, more.drop n)
    | none => .error s!"--clear-env: invalid entry count '{nStr}'"
  | args => .ok (none, args)

/-- Parse a `benitoite_wait4_rusage` result into `(exitCode, kernelPeakBytes)`.
    `error:<errno>` and any malformed shape are measurement errors. -/
def parseWait4Result (waitStr : String) (rootPid : Nat) : Except String (Nat × Nat) :=
  match waitStr.splitOn ":" with
  | ["error", errnoStr] =>
    .error s!"wait4 failed for child {rootPid} (errno {errnoStr})"
  | [codeStr, peakStr] =>
    match codeStr.toNat?, peakStr.toNat? with
    | some c, some pk => .ok (c, pk)
    | _, _ => .error s!"unparseable wait4 result '{waitStr}' for child {rootPid}"
  | _ =>
    .error s!"unparseable wait4 result '{waitStr}' for child {rootPid}"

/-- Split a `ps` output line on runs of spaces and tabs. -/
def splitPsLine (line : String) : List String :=
  ((line.replace "\t" " ").splitOn " ").filter (fun s => !s.isEmpty)

/-- Parse `ps -A -o pid=,ppid=,pgid=,rss=` rows; unparseable lines are
    skipped here and reported by the caller when nothing parsed at all. -/
def parsePsRows (stdout : String) : Array (Nat × Nat × Nat × Nat) := Id.run do
  let mut rows : Array (Nat × Nat × Nat × Nat) := #[]
  for line in stdout.splitOn "\n" do
    match splitPsLine line with
    | [pStr, ppStr, pgStr, rStr] =>
      match pStr.toNat?, ppStr.toNat?, pgStr.toNat?, rStr.toNat? with
      | some p, some pp, some pg, some r => rows := rows.push (p, pp, pg, r)
      | _, _, _, _ => pure ()
    | _ => pure ()
  return rows

/--
Summarize one `ps -A -o pid=,ppid=,pgid=,rss=` sample (pure):
1. Total RSS (in bytes) across the entire process tree rooted at `rootPid` (all processes with
   `pgid == rootPid` OR reachable from `rootPid` via `ppid` links).
2. All `(pid, pgid)` pairs in that tree so whole-tree termination never
   leaves grandchildren holding stdout pipes, and so killers can tell
   group members (whose group the group kill already covers) from
   descendants that escaped the group.
3. Whether the root pid itself appeared in the sample.

Returns `.error` when the output is non-empty but no row parses, so
memory limits can never silently degrade.
-/
def summarizePsOutputFull (stdout : String) (rootPid : Nat) :
    Except String (Nat × Array (Nat × Nat) × Bool) := do
  let rows := parsePsRows stdout
  if !stdout.trimAscii.toString.isEmpty && rows.isEmpty then
    throw "process tree RSS measurement failed: '/bin/ps -A' output contained no parseable rows"
  -- Fixed-point closure over `pgid == rootPid` and `ppid ∈ tree`
  let mut inTree : Std.HashMap Nat Unit := ({} : Std.HashMap Nat Unit).insert rootPid ()
  let mut rootSeen := false
  for (p, _, pg, _) in rows do
    if p == rootPid then rootSeen := true
    if pg == rootPid then
      inTree := inTree.insert p ()
  let mut changed := true
  while changed do
    changed := false
    for (p, pp, _, _) in rows do
      if inTree.contains pp && !inTree.contains p then
        inTree := inTree.insert p ()
        changed := true
  let mut totalKib : Nat := 0
  let mut pairs : Array (Nat × Nat) := #[]
  for (p, _, pg, r) in rows do
    if inTree.contains p then
      totalKib := totalKib + r
      pairs := pairs.push (p, pg)
  return (totalKib * 1024, pairs, rootSeen)

/-- `summarizePsOutputFull` without the process-group column. -/
def summarizePsOutput (stdout : String) (rootPid : Nat) :
    Except String (Nat × Array Nat × Bool) :=
  (summarizePsOutputFull stdout rootPid).map fun (b, pairs, rootSeen) =>
    (b, pairs.map Prod.fst, rootSeen)

/-- Kill the whole tree under the (still unreaped) root: sample the tree
    first, kill every descendant process group found in the sample,
    then kill the root's own group last. Only ever called before the
    child is reaped (while it is running or a zombie whose pid is still
    reserved), and no process is ever signalled by bare pid: a group id
    in the sample names the group itself, so killing the group cannot
    hit a reused pid the way killing sampled descendants by pid could.
    The sample is taken before any kill because the root's group kill
    would reparent escaped descendants to init in the same instant,
    hiding them from any later sample (an escaped descendant — a
    `formalSuite` child in its own group, for instance — would then
    survive the timeout or OOM kill of its root).

    The root's own pid is never signalled directly either: the group
    kill covers it. Descendant groups are the distinct pgids of tree
    members other than the root's group, excluding this process's own
    group and the reserved low ids. Residual window, kept as small as
    one sample plus a handful of direct `kill` calls: a descendant
    could spawn a new group after the sample, or a group leader could
    exit, be reaped by its (still living) parent, and have its pgid
    reused between the sample and that group's kill; and a descendant
    whose ancestor chain already broke before the sample (the root had
    exited and the descendant was reparented to init) is invisible to
    the sample if it also left the root's group — such a survivor can
    only be reported through the incomplete-capture path, never killed
    by a guessed pid. A failed sample degrades to the root group kill
    alone. -/
def killProcessTree (pidU32 : UInt32) (rootPid : Nat) : IO Unit := do
  try
    -- This process's own group, read directly rather than from the sample,
    -- so it is excluded even when the sample does not show this process.
    let ownPg := (← getPgrp).toNat
    let ps ← IO.Process.output
      { cmd := "/bin/ps", args := #["-A", "-o", "pid=,ppid=,pgid=,rss="] }
    if ps.exitCode == 0 then
      match summarizePsOutputFull ps.stdout rootPid with
      | .ok (_, pairs, _) =>
        let mut killed : List Nat := []
        for (_, pg) in pairs do
          if pg != rootPid && pg > 1 && pg != ownPg && !killed.contains pg then
            killed := pg :: killed
            let _ ← killPgrp pg.toUInt32
      | .error _ => pure ()
  catch _ => pure ()
  let _ ← killPgrp pidU32

/-- One watcher-tick decision for `runWithWatch`: keep watching after the
    given sleep, or kill the group and stop watching. -/
inductive WatchDecision where
  | continue (sleepMs : Nat)
  | killAndStop
  deriving Repr

/-- Append a message to an accumulated measurement error, if any. -/
def appendErr (existing : Option String) (next : String) : Option String :=
  some (match existing with | some e => e ++ "; " ++ next | none => next)

/-- Run a command in its own process group with pipe capture, an optional
    deadline, and a watcher hook invoked once per tick while the child
    runs. The hook receives the tick counter and a done-flag probe; the
    engine enforces `spec.timeoutSec` itself and calls `killTree` (still
    before reaping, so the pid cannot have been reused) whenever the
    deadline expires, the hook requests a kill, or a grandchild keeps a
    capture pipe open after the child exits.

    Exit is observed with `waitid(WNOWAIT)` first; only after the watcher
    has stopped and any pre-reap sweep ran does `wait4` reap the child.
    Capture readers are awaited with a bound derived from the time limit,
    still before reaping: a descendant that keeps stdout/stderr open
    after the child exits is swept pre-reap, and if the pipes still do
    not reach EOF by the deadline the group is killed (again pre-reap,
    while the zombie keeps the group id reserved) and the capture is
    reported incomplete (a measurement error with exit code raised to 1
    for the managed path) instead of waiting forever. No kill is ever
    sent after `wait4` has reaped the child. Each reader owns a duplicate
    of its capture fd, so closing the originals on the incomplete path
    cannot leave a stranded reader reading a reused fd number. A
    descendant that escaped the group while holding a pipe can still
    strand its reader task on that duplicate; the run then returns the
    incomplete-capture error without waiting for it. -/
def runWithWatch (spec : CmdSpec)
    (hook : Nat → Nat → IO Bool → IO WatchDecision)
    (killTree : UInt32 → Nat → IO Unit) : IO CmdResult := do
  let t0 ← IO.monoMsNow
  let envMods : Array String := spec.env.map fun (k, v) =>
    match v with
    | some val => s!"{k}={val}"
    | none => s!"-{k}"
  let cwdStr := (spec.cwd.map (·.toString)).getD ""
  let hasStdin : UInt32 := if spec.stdinData.isSome then 1 else 0
  let handle ← spawnPgrp spec.cmd spec.args cwdStr envMods
    (if spec.clearEnv then 1 else 0) hasStdin
  let pidU32 ← childPid handle
  let rootPid := pidU32.toNat
  let stdinFd ← childFd handle 0
  let stdoutFd ← childFd handle 1
  let stderrFd ← childFd handle 2
  -- The reader tasks themselves record completion: extra finisher tasks
  -- blocking on `Task.get` would occupy the dedicated pool and can starve
  -- the watcher task entirely.
  let outRef ← IO.mkRef (none : Option (Except IO.Error String))
  let errRef ← IO.mkRef (none : Option (Except IO.Error String))
  let outDoneRef ← IO.mkRef false
  let errDoneRef ← IO.mkRef false
  -- Each reader reads from its own duplicate of the capture fd and closes
  -- only that duplicate, so the truncation path below (closing the
  -- originals while a descendant still holds a pipe) can never leave a
  -- reader consuming a reused fd number.
  let outDup ← dupFd stdoutFd
  let errDup ← dupFd stderrFd
  let _outTask ← IO.asTask (prio := .dedicated) do
    if outDup == noFd then
      outRef.set (some (.error (IO.userError "failed to duplicate stdout capture fd")))
    else
      try
        let s ← readAllFd outDup
        outRef.set (some (.ok s))
      catch e =>
        outRef.set (some (.error e))
      let _ ← closeFd outDup
    outDoneRef.set true
  let _errTask ← IO.asTask (prio := .dedicated) do
    if errDup == noFd then
      errRef.set (some (.error (IO.userError "failed to duplicate stderr capture fd")))
    else
      try
        let s ← readAllFd errDup
        errRef.set (some (.ok s))
      catch e =>
        errRef.set (some (.error e))
      let _ ← closeFd errDup
    errDoneRef.set true
  let readersDone : IO Bool := do
    return (← outDoneRef.get) && (← errDoneRef.get)
  -- Poll both reader finishers until done or `budgetMs` elapses.
  let pollReaders (budgetMs : Nat) : IO Bool := do
    let start ← IO.monoMsNow
    let mut done ← readersDone
    while !done && (← IO.monoMsNow) - start < budgetMs do
      IO.sleep 10
      done ← readersDone
    return done
  -- The watcher starts before stdin is written, so the deadline and the
  -- hook's kill decisions are enforced while a large stdin transfer is
  -- blocked on a child that is not reading: the timed-out (or hook-killed)
  -- group dies, the blocked write fails, and the run falls through to the
  -- ordinary reap below with its timeout/kill flags recorded instead of
  -- hanging until the child finishes on its own. Only a write failure
  -- with no deadline/kill behind it is reported as a stdin failure.
  let doneRef ← IO.mkRef false
  let timedOutRef ← IO.mkRef false
  let watchKillRef ← IO.mkRef false
  let watchErrRef ← IO.mkRef (none : Option String)
  let watchTask ← IO.asTask (prio := .dedicated) do
    try
      let mut tick : Nat := 0
      repeat do
        if (← doneRef.get) then break
        if let some limitSec := spec.timeoutSec then
          if (← IO.monoMsNow) - t0 > limitSec * 1000 then
            timedOutRef.set true
            killTree pidU32 rootPid
            break
        match ← hook tick rootPid doneRef.get with
        | .killAndStop =>
          watchKillRef.set true
          killTree pidU32 rootPid
          break
        | .continue sleepMs =>
          let mut remain := sleepMs
          while remain > 0 do
            if (← doneRef.get) then break
            let chunk := min remain 10
            IO.sleep (chunk.toUInt32)
            remain := remain - chunk
          tick := tick + 1
    catch e =>
      watchErrRef.set (some s!"watcher failed: {e}")
      try
        killTree pidU32 rootPid
      catch _ => pure ()
  if let some data := spec.stdinData then
    let wrote ← writeAllFd stdinFd data
    if stdinFd != noFd then
      let _ ← closeFd stdinFd
    if wrote == 0 && !(← timedOutRef.get) && !(← watchKillRef.get) then
      -- Failure cleanup: stop the watcher, kill the group, observe the
      -- exit, drain or abandon the readers, and only then reap — every
      -- kill happens while the child is unreaped and its pid/group id
      -- are reserved. (When the write failed because the deadline or
      -- the hook killed the group above, fall through instead: the
      -- ordinary path reaps and records the timeout/kill.)
      doneRef.set true
      let _ ← IO.wait watchTask
      killTree pidU32 rootPid
      let _ ← waitExited pidU32
      if !(← pollReaders 2000) then
        killTree pidU32 rootPid
        let _ ← pollReaders 1000
      let _ ← wait4Rusage pidU32
      if stdoutFd != noFd then
        let _ ← closeFd stdoutFd
      if stderrFd != noFd then
        let _ ← closeFd stderrFd
      let _ ← freeChild handle
      throw (IO.userError s!"failed to write stdin of '{spec.cmd}'")
  let exited ← waitExited pidU32
  doneRef.set true
  let _ ← IO.wait watchTask
  let mut engineErr : Option String :=
    if exited == 0 then some s!"waitid failed for child {rootPid}" else none
  if let some we := (← watchErrRef.get) then
    engineErr := appendErr engineErr we
  -- Pre-reap sweep: the child is still a zombie, so its pid (and group id)
  -- cannot have been reused. Kill by group here, never by bare pid.
  let mut killFired : Bool :=
    (← timedOutRef.get) || (← watchKillRef.get) || engineErr.isSome
  if killFired then
    killTree pidU32 rootPid
  -- A grandchild still holding a capture pipe keeps the sweep busy too:
  -- give the readers a short grace to reach EOF, then sweep pre-reap.
  if !(← readersDone) then
    if !(← pollReaders 250) then
      killTree pidU32 rootPid
      killFired := true
  -- Bound the reader wait by the time limit, still pre-reap: the child
  -- is a zombie whose pid/group id stay reserved, so a group kill here
  -- can never hit a reused group. Only after the readers finish (or are
  -- abandoned as incomplete) does `wait4` reap the child. Once a kill
  -- has already fired, the remaining wait is only a short grace: the
  -- kill either drained the pipes by now or it never will (a survivor
  -- outside every sampled group), and waiting out a long time limit
  -- would just occupy the worker slot for minutes or hours.
  let reapNow ← IO.monoMsNow
  let baseDeadlineMs := match spec.timeoutSec with
    | some lim => max (t0 + lim * 1000) (reapNow + 2000)
    | none => reapNow + 30000
  let deadlineMs := if killFired then min baseDeadlineMs (reapNow + 5000)
    else baseDeadlineMs
  let mut incomplete := false
  if !(← readersDone) then
    let mut doneNow ← readersDone
    while !doneNow && (← IO.monoMsNow) < deadlineMs do
      IO.sleep 10
      doneNow ← readersDone
    if !doneNow then
      killTree pidU32 rootPid
      doneNow ← pollReaders 5000
    if !doneNow then
      incomplete := true
  let waitStr ← wait4Rusage pidU32
  if incomplete then
    engineErr := appendErr engineErr
      s!"captured output incomplete: a descendant of {rootPid} kept a pipe open"
  if stdoutFd != noFd then
    let _ ← closeFd stdoutFd
  if stderrFd != noFd then
    let _ ← closeFd stderrFd
  let _ ← freeChild handle
  let t1 ← IO.monoMsNow
  let mut exitCode : Nat := 0
  let mut kernelPeak : Nat := 0
  match parseWait4Result waitStr rootPid with
  | .ok (c, pk) =>
    exitCode := c
    kernelPeak := pk
  | .error e =>
    engineErr := appendErr engineErr e
  let mut stdout : String := ""
  if !incomplete then
    match (← outRef.get) with
    | some (.ok s) => stdout := s
    | some (.error e) =>
      engineErr := appendErr engineErr s!"failed to read captured stdout: {e}"
    | none => pure ()
  let mut stderr : String := ""
  if !incomplete then
    match (← errRef.get) with
    | some (.ok s) => stderr := s
    | some (.error e) =>
      engineErr := appendErr engineErr s!"failed to read captured stderr: {e}"
    | none => pure ()
  return {
    exitCode := if engineErr.isSome && exitCode == 0 then 1 else exitCode
    stdout := stdout
    stderr := stderr
    elapsedMs := t1 - t0
    peakRssBytes := if kernelPeak > 0 then some kernelPeak else none
    timedOut := (← timedOutRef.get)
    processGroup := true
    measurementError? := engineErr
  }

/-- Run a command capturing stdout, stderr, and the exit code, with the
    deadline from `spec.timeoutSec` enforced by killing the whole
    process tree (`killProcessTree`). No memory limit is enforced here; memory limits belong to the
    monitor (`FormalCore/Sys/ProcessMonitor.runManaged`), and passing one
    is an error rather than a silently ignored limit.

    A capture/measurement failure (incomplete pipes, a failed read,
    invalid UTF-8, a failed exit wait) is thrown, not folded into exit
    code 1: comparison callers routinely expect exit code 1 from the
    *child* for negative cases, and silently rewriting a capture failure
    to 1 would let it be misread as the expected rejection. The managed
    path (`runManaged`) keeps the error in the result instead, where the
    runner's gate (`ResultEval.gateError`) rejects it before any
    exit-code comparison. -/
def runTimed (spec : CmdSpec) : IO CmdResult := do
  if spec.memoryLimitBytes.isSome then
    throw (IO.userError
      "runTimed does not enforce memory limits; use FormalCore.Sys.ProcessMonitor.runManaged")
  let res ← runWithWatch spec (fun _ _ _ => pure (.continue 10))
    killProcessTree
  match res.measurementError? with
  | some e =>
    throw (IO.userError s!"runTimed: failed to capture process output: {e}")
  | none => pure res

/-- Run a command capturing stdout, stderr, exit code, and wall time without
    a watchdog: no process group, no deadline, straight through
    `IO.Process.output`. -/
def runSimple (spec : CmdSpec) : IO CmdResult := do
  if spec.clearEnv then
    throw (IO.userError
      "runSimple cannot start a command from an empty environment; use runTimed or FormalCore.Sys.ProcessMonitor.runManaged")
  let t0 ← IO.monoMsNow
  let out ← IO.Process.output {
    cmd := spec.cmd
    args := spec.args
    cwd := spec.cwd
    env := spec.env
  } spec.stdinData
  let t1 ← IO.monoMsNow
  return {
    exitCode := out.exitCode.toNat
    stdout := out.stdout
    stderr := out.stderr
    elapsedMs := t1 - t0
  }

/-- Bounded-concurrency parallel task executor using Lean `IO.asTask`. -/
def runParallel (maxJobs : Nat) (tasks : Array (IO α)) : IO (Array α) := do
  let jobs := max 1 maxJobs
  if jobs == 1 || tasks.size <= 1 then
    tasks.mapM id
  else
    let nextIdx ← IO.mkRef (0 : Nat)
    let results ← IO.mkRef (Array.replicate tasks.size (none : Option α))
    let errRef ← IO.mkRef (none : Option IO.Error)
    let mut workers : Array (Task (Except IO.Error Unit)) := Array.mkEmpty jobs
    for _ in [:min jobs tasks.size] do
      let w ← IO.asTask (prio := .dedicated) do
        repeat do
          if (← errRef.get).isSome then break
          let i ← nextIdx.modifyGet fun n => (n, n + 1)
          if i >= tasks.size then break
          try
            let v ← tasks[i]!
            results.modify fun arr => arr.set! i (some v)
          catch e =>
            errRef.modify fun prev => prev.orElse (fun _ => some e)
            break
      workers := workers.push w
    for w in workers do
      let _ ← IO.ofExcept w.get
    if let some e := (← errRef.get) then throw e
    let arr ← results.get
    return arr.filterMap id

end FormalCore.Sys.Process
