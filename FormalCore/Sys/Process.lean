/-
Subprocess execution, bounded parallel task pools, timeout & memory-limit enforcement
(Linux `systemd-run --user --scope` + cgroup v2 `memory.peak`, macOS process-group
descendant RSS monitoring and whole-group termination).

A managed process is started directly in its own process group by the C
helper in `process_rusage.c` (`posix_spawn` with `POSIX_SPAWN_SETPGROUP`),
so its pid and group are known at once; no wrapper process or pid file is
involved. While it runs, the process tree's RSS is sampled and the group
is killed on timeout or limit excess. When it exits, the kernel's own
peak RSS is read back with `wait4` rusage, so even a command that finishes
before the first sample has a measured peak: `peakRssBytes` is the larger
of the two, and `memoryMeasured` means the kernel returned a peak and the
monitor saw no error.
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
private def noFd : UInt32 := 0xFFFFFFFF

@[extern "benitoite_spawn_pgrp"]
private def spawnPgrp (cmd : @& String) (args : @& Array String) (cwd : @& String)
    (envMods : @& Array String) (hasStdin : UInt32) : IO UInt64 :=
  panic! "benitoite_spawn_pgrp extern"

@[extern "benitoite_child_pid"]
private def childPid (handle : UInt64) : IO UInt32 :=
  panic! "benitoite_child_pid extern"

@[extern "benitoite_child_fd"]
private def childFd (handle : UInt64) (which : UInt32) : IO UInt32 :=
  panic! "benitoite_child_fd extern"

@[extern "benitoite_free_child"]
private def freeChild (handle : UInt64) : IO UInt32 :=
  panic! "benitoite_free_child extern"

@[extern "benitoite_wait4_rusage"]
private def wait4Rusage (pid : UInt32) : IO String :=
  panic! "benitoite_wait4_rusage extern"

@[extern "benitoite_kill_pgrp"]
private def killPgrp (pid : UInt32) : IO UInt32 :=
  panic! "benitoite_kill_pgrp extern"

@[extern "benitoite_read_all"]
private def readAllFd (fd : UInt32) : IO String :=
  panic! "benitoite_read_all extern"

@[extern "benitoite_write_all"]
private def writeAllFd (fd : UInt32) (data : @& String) : IO UInt32 :=
  panic! "benitoite_write_all extern"

@[extern "benitoite_close_fd"]
private def closeFd (fd : UInt32) : IO UInt32 :=
  panic! "benitoite_close_fd extern"

/--
Parse `ps -A -o pid=,ppid=,pgid=,rss=` output and compute:
1. Total RSS (in bytes) across the entire process tree rooted at `rootPid` (all processes with
   `pgid == rootPid` OR reachable from `rootPid` via `ppid` links).
2. All PIDs in that tree so whole-tree termination never leaves grandchildren holding stdout pipes.
Returns `.error` if `ps -A` fails so memory limits can never silently degrade.
-/
private def measureProcessTree (rootPid : Nat) : IO (Except String (Nat × Array Nat)) := do
  let ps ← IO.Process.output { cmd := "/bin/ps", args := #["-A", "-o", "pid=,ppid=,pgid=,rss="] }
  if ps.exitCode != 0 then
    return .error s!"process tree RSS measurement failed: '/bin/ps -A' exited {ps.exitCode}: {ps.stderr.trimAscii.toString}"
  let mut rows : Array (Nat × Nat × Nat × Nat) := #[] -- (pid, ppid, pgid, rssKib)
  for line in ps.stdout.splitOn "\n" do
    let toks := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
    match toks with
    | [pStr, ppStr, pgStr, rStr] =>
      match pStr.toNat?, ppStr.toNat?, pgStr.toNat?, rStr.toNat? with
      | some p, some pp, some pg, some r => rows := rows.push (p, pp, pg, r)
      | _, _, _, _ => pure ()
    | _ => pure ()
  -- Fixed-point closure over `pgid == rootPid` and `ppid ∈ tree`
  let mut inTree : Std.HashMap Nat Unit := ({} : Std.HashMap Nat Unit).insert rootPid ()
  for (p, _, pg, _) in rows do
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
  let mut pids : Array Nat := #[]
  for (p, _, _, r) in rows do
    if inTree.contains p then
      totalKib := totalKib + r
      pids := pids.push p
  return .ok (totalKib * 1024, pids)

/-- Verify `/bin/ps -A` is functional in this environment before enforcing resource limits. -/
def probeProcessMeasurement : IO (Except String Unit) := do
  let ps ← IO.Process.output { cmd := "/bin/ps", args := #["-A", "-o", "pid=,ppid=,pgid=,rss="] }
  if ps.exitCode != 0 then
    return .error s!"process RSS monitor unavailable: '/bin/ps -A' exited {ps.exitCode}: {ps.stderr.trimAscii.toString}"
  return .ok ()

/-- Terminate the entire process group `-rootPid` plus any surviving descendants. -/
private def killProcessTree (rootPid : Nat) : IO Unit := do
  -- Kill process group first (the child was started as group leader)
  let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", s!"-{rootPid}"] }
  match ← measureProcessTree rootPid with
  | .ok (_, pids) =>
    for p in pids do
      if p != rootPid then
        let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", toString p] }
  | .error _ => pure ()
  let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", toString rootPid] }

private def spawnAndMonitor (spec : CmdSpec) : IO CmdResult := do
  let t0 ← IO.monoMsNow
  let needWatch := spec.timeoutSec.isSome || spec.memoryLimitBytes.isSome
  if !needWatch then
    -- Fast path without watchdog: delegate directly to `IO.Process.output` so no extra
    -- process-group wrapper or child-handle references are retained.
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
  match ← probeProcessMeasurement with
  | .ok () => pure ()
  | .error err =>
    throw (IO.userError s!"resource-limited execution aborted because process-tree RSS measurement is unavailable: {err}")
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
  let terminateTree : IO Unit := do
    let _ ← killPgrp pidU32
    killProcessTree rootPid
  let outTask ← IO.asTask (prio := .dedicated) (readAllFd stdoutFd)
  let errTask ← IO.asTask (prio := .dedicated) (readAllFd stderrFd)
  if let some data := spec.stdinData then
    let wrote ← writeAllFd stdinFd data
    let _ ← closeFd stdinFd
    if wrote == 0 then
      terminateTree
      throw (IO.userError s!"failed to write stdin of '{spec.cmd}'")
  let doneRef ← IO.mkRef false
  let peakRef ← IO.mkRef (0 : Nat)
  let measuredRef ← IO.mkRef false
  let measErrRef ← IO.mkRef (none : Option String)
  let timedOutRef ← IO.mkRef false
  let oomRef ← IO.mkRef false
  let watchTask ← IO.asTask (prio := .dedicated) do
    let mut tick : Nat := 0
    repeat do
      if (← doneRef.get) then break
      if spec.simulateMeasurementFailure then
        measErrRef.set (some "simulated process-tree RSS measurement failure (self-test hook)")
        terminateTree
        break
      let now ← IO.monoMsNow
      if let some limitSec := spec.timeoutSec then
        if now - t0 > limitSec * 1000 then
          timedOutRef.set true
          terminateTree
          break
      match ← measureProcessTree rootPid with
      | .error err =>
        measuredRef.set false
        measErrRef.set (some err)
        killProcessTree rootPid
        break
      | .ok (bytes, pids) =>
        -- Only mark sampled when at least one live process in the group was observed
        if !pids.isEmpty then
          measuredRef.set true
        if bytes > 0 then
          let prev ← peakRef.get
          if bytes > prev then peakRef.set bytes
          if let some cap := spec.memoryLimitBytes then
            if bytes > cap then
              oomRef.set true
              terminateTree
              break
      let sleepMs : UInt32 := if tick < 10 then 5 else if tick < 20 then 50 else 150
      tick := tick + 1
      IO.sleep sleepMs
  let waitTask ← IO.asTask (prio := .dedicated) (wait4Rusage pidU32)
  let waitStr ← IO.ofExcept waitTask.get
  doneRef.set true
  let _ := watchTask.get
  -- Ensure no orphan grandchildren keep stdout/stderr pipes open after abnormal exit
  if (← timedOutRef.get) || (← oomRef.get) || (← measErrRef.get).isSome then
    terminateTree
  let stdout ← IO.ofExcept outTask.get
  let stderr ← IO.ofExcept errTask.get
  if stdoutFd != noFd then
    let _ ← closeFd stdoutFd
  if stderrFd != noFd then
    let _ ← closeFd stderrFd
  let _ ← freeChild handle
  let t1 ← IO.monoMsNow
  let sampledPeak ← peakRef.get
  let sampledMeasured ← measuredRef.get
  let mut measErr ← measErrRef.get
  let mut exitCode : Nat := 0
  let mut kernelPeak : Nat := 0
  match waitStr.splitOn ":" with
  | ["error", errnoStr] =>
    measErr := some s!"wait4 failed for child {rootPid} (errno {errnoStr})"
  | [codeStr, peakStr] =>
    match codeStr.toNat?, peakStr.toNat? with
    | some c, some pk =>
      exitCode := c
      kernelPeak := pk
    | _, _ =>
      measErr := some s!"unparseable wait4 result '{waitStr}' for child {rootPid}"
  | _ =>
    measErr := some s!"unparseable wait4 result '{waitStr}' for child {rootPid}"
  let peak := max sampledPeak kernelPeak
  let postOom : Bool := match spec.memoryLimitBytes with
    | some cap => peak > cap
    | none => false
  let memOk := measErr.isNone && (kernelPeak > 0 || sampledMeasured)
  return {
    exitCode := if measErr.isSome && exitCode == 0 then 1 else exitCode
    stdout := stdout
    stderr := stderr
    elapsedMs := t1 - t0
    peakRssBytes := if peak > 0 then some peak else none
    timedOut := (← timedOutRef.get)
    oomKilled := (← oomRef.get) || postOom
    processGroup := true
    memoryMeasured := memOk
    measurementError? := measErr
  }

/-- Run a command capturing stdout, stderr, exit code, and wall time without watchdog overhead. -/
def runSimple (spec : CmdSpec) : IO CmdResult :=
  spawnAndMonitor { spec with timeoutSec := none, memoryLimitBytes := none }

/--
Run a command with optional timeout and memory cap.
On Linux with `memoryLimitBytes` and `scopeHelperExe`, enforces hard cgroup v2 `MemoryMax`
via `systemd-run --user --scope` and reads `memory.peak`.
On macOS, monitors descendant RSS sum across the process group and kills the whole group on limit/timeout.
-/
def runManaged (spec : CmdSpec) (scopeHelperExe : Option System.FilePath := none)
    (peakDir : Option System.FilePath := none) : IO CmdResult := do
  let os ← detectOS
  let t0 ← IO.monoMsNow
  if os == "Linux" && spec.memoryLimitBytes.isSome && scopeHelperExe.isSome then
    let limit := spec.memoryLimitBytes.get!
    let helper := scopeHelperExe.get!
    let unitName := s!"benitoite-formal-{t0}-{← IO.monoNanosNow}"
    let evRoot := peakDir.getD (System.FilePath.mk "/tmp")
    IO.FS.createDirAll evRoot
    let evFile : System.FilePath := evRoot / s!"{unitName}.peak"
    let mut sdArgs : Array String := #[
      "--user", "--scope", "--quiet", "--collect",
      s!"--unit={unitName}",
      "-p", s!"MemoryMax={limit}",
      "-p", "MemorySwapMax=0",
      "-p", "OOMPolicy=stop",
      "--", helper.toString, "_scope-child", unitName, evFile.toString, spec.cmd
    ]
    sdArgs := sdArgs ++ spec.args
    let res ← spawnAndMonitor { spec with cmd := "systemd-run", args := sdArgs, memoryLimitBytes := none }
    let peak ← if (← evFile.pathExists) then
      let txt := (← IO.FS.readFile evFile).trimAscii.toString
      try IO.FS.removeFile evFile catch _ => pure ()
      pure txt.toNat?
    else pure none
    let combinedPeak : Option Nat := match peak, res.peakRssBytes with
      | some a, some b => some (max a b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    let peakOverLimit : Bool := match combinedPeak with
      | some pk => pk > limit
      | none => false
    return { res with
      peakRssBytes := combinedPeak
      oomKilled := res.oomKilled || (!res.timedOut && res.exitCode == 137) || peakOverLimit
      memoryMeasured := peak.isSome && res.memoryMeasured }
  spawnAndMonitor spec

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
