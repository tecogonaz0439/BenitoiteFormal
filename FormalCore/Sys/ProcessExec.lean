/-
Subprocess execution without resource monitoring: spawning a command in
its own process group, capturing stdin/stdout/stderr through pipes,
waiting for exit, and decoding the exit code and the kernel's peak RSS
record (`wait4` rusage).

A managed process is started directly in its own process group by the C
helper in `process_exec.c` (`posix_spawn` with `POSIX_SPAWN_SETPGROUP`),
so its pid and group are known at once; no wrapper process or pid file is
involved. Exit is awaited in two steps: `waitid` with `WEXITED | WNOWAIT`
observes the exit without reaping (the zombie keeps the pid and group id
reserved), and `wait4` then reaps the child and yields the exit code and
`ru_maxrss`. Because comparison tools decide their verdicts from the
captured streams, the exit code, and the timeout flag, this module is
part of every semantic task key that reaches it; the RSS-sampling
monitor in `FormalCore/Sys/ProcessMonitor.lean` is the part kept out.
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
    (envMods : @& Array String) (hasStdin : UInt32) : IO UInt64 :=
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

@[extern "benitoite_kill_pgrp"]
def killPgrp (pid : UInt32) : IO UInt32 :=
  panic! "benitoite_kill_pgrp extern"

@[extern "benitoite_read_all"]
def readAllFd (fd : UInt32) : IO String :=
  panic! "benitoite_read_all extern"

@[extern "benitoite_write_all"]
def writeAllFd (fd : UInt32) (data : @& String) : IO UInt32 :=
  panic! "benitoite_write_all extern"

@[extern "benitoite_close_fd"]
def closeFd (fd : UInt32) : IO UInt32 :=
  panic! "benitoite_close_fd extern"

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
    Capture readers are awaited with a bound derived from the time limit:
    a descendant that keeps stdout/stderr open after the child exits is
    swept (pre-reap), and if the pipes still do not reach EOF by the
    deadline the group is killed and the capture is reported incomplete
    (a measurement error with exit code raised to 1) instead of waiting
    forever. A descendant that escaped the group and the pre-reap sweep
    while holding a pipe can still strand its reader task; the run then
    returns the incomplete-capture error without waiting for it. -/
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
  let handle ← spawnPgrp spec.cmd spec.args cwdStr envMods hasStdin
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
  let _outTask ← IO.asTask (prio := .dedicated) do
    try
      let s ← readAllFd stdoutFd
      outRef.set (some (.ok s))
    catch e =>
      outRef.set (some (.error e))
    outDoneRef.set true
  let _errTask ← IO.asTask (prio := .dedicated) do
    try
      let s ← readAllFd stderrFd
      errRef.set (some (.ok s))
    catch e =>
      errRef.set (some (.error e))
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
  if let some data := spec.stdinData then
    let wrote ← writeAllFd stdinFd data
    if stdinFd != noFd then
      let _ ← closeFd stdinFd
    if wrote == 0 then
      -- Failure cleanup: kill the group, reap, drain or abandon the
      -- readers, close every fd, and release the handle before throwing.
      killTree pidU32 rootPid
      let _ ← waitExited pidU32
      let _ ← wait4Rusage pidU32
      if !(← pollReaders 2000) then
        let _ ← killPgrp pidU32
        let _ ← pollReaders 1000
      if stdoutFd != noFd then
        let _ ← closeFd stdoutFd
      if stderrFd != noFd then
        let _ ← closeFd stderrFd
      let _ ← freeChild handle
      throw (IO.userError s!"failed to write stdin of '{spec.cmd}'")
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
  let exited ← waitExited pidU32
  doneRef.set true
  let _ ← IO.wait watchTask
  let mut engineErr : Option String :=
    if exited == 0 then some s!"waitid failed for child {rootPid}" else none
  if let some we := (← watchErrRef.get) then
    engineErr := appendErr engineErr we
  -- Pre-reap sweep: the child is still a zombie, so its pid (and group id)
  -- cannot have been reused. Kill by group here, never by bare pid.
  if (← timedOutRef.get) || (← watchKillRef.get) || engineErr.isSome then
    killTree pidU32 rootPid
  -- A grandchild still holding a capture pipe keeps the sweep busy too:
  -- give the readers a short grace to reach EOF, then sweep pre-reap.
  if !(← readersDone) then
    if !(← pollReaders 250) then
      killTree pidU32 rootPid
  let waitStr ← wait4Rusage pidU32
  -- Bound the post-reap wait by the time limit (with a small grace so a
  -- just-killed group can drain), then kill the group and give the
  -- readers a final bounded chance before reporting incomplete capture.
  let reapNow ← IO.monoMsNow
  let deadlineMs := match spec.timeoutSec with
    | some lim => max (t0 + lim * 1000) (reapNow + 2000)
    | none => reapNow + 30000
  let mut incomplete := false
  if !(← readersDone) then
    let mut doneNow ← readersDone
    while !doneNow && (← IO.monoMsNow) < deadlineMs do
      IO.sleep 10
      doneNow ← readersDone
    if !doneNow then
      let _ ← killPgrp pidU32
      doneNow ← pollReaders 5000
    if !doneNow then
      incomplete := true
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
    deadline from `spec.timeoutSec` enforced by killing the process
    group. No memory limit is enforced here; memory limits belong to the
    monitor (`FormalCore/Sys/ProcessMonitor.runManaged`), and passing one
    is an error rather than a silently ignored limit. -/
def runTimed (spec : CmdSpec) : IO CmdResult := do
  if spec.memoryLimitBytes.isSome then
    throw (IO.userError
      "runTimed does not enforce memory limits; use FormalCore.Sys.ProcessMonitor.runManaged")
  runWithWatch spec (fun _ _ _ => pure (.continue 10))
    (fun pidU _rootPid => do
      let _ ← killPgrp pidU
      pure ())

/-- Run a command capturing stdout, stderr, exit code, and wall time without
    a watchdog: no process group, no deadline, straight through
    `IO.Process.output`. -/
def runSimple (spec : CmdSpec) : IO CmdResult := do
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
