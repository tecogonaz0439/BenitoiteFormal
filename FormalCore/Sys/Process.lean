/-
Subprocess execution, bounded parallel task pools, timeout & memory-limit enforcement
(Linux `systemd-run --user --scope` + cgroup v2 `memory.peak`, macOS process-group
descendant RSS monitoring and whole-group termination).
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
  pidWaitTimeoutMs : Nat := 10000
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
  -- Kill process group first (requires process launched with `setpgrp(0, 0)`)
  let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", s!"-{rootPid}"] }
  match ← measureProcessTree rootPid with
  | .ok (_, pids) =>
    for p in pids do
      if p != rootPid then
        let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", toString p] }
  | .error _ => pure ()
  let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", toString rootPid] }

private def spawnAndMonitor (spec : CmdSpec) (pidFileOverride? : Option System.FilePath := none) : IO CmdResult := do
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
  if !(← System.FilePath.mk "/usr/bin/perl" |>.pathExists) then
    throw (IO.userError "resource-limited execution requires /usr/bin/perl for process-group isolation, but /usr/bin/perl is missing")
  match ← probeProcessMeasurement with
  | .ok () => pure ()
  | .error err =>
    throw (IO.userError s!"resource-limited execution aborted because process-tree RSS measurement is unavailable: {err}")
  let pidFile ← match pidFileOverride? with
    | some pf => pure pf
    | none => do
      let (_, pf) ← IO.FS.createTempFile
      try IO.FS.removeFile pf catch _ => pure ()
      pure pf
  let pidTmpFile := System.FilePath.mk (pidFile.toString ++ ".tmp")
  try
    let perlProg :=
      "setpgrp(0,0); my $pf = shift @ARGV; " ++
      "open(my $fh, '>', \"$pf.tmp\") or die \"pidfile open failed: $!\"; " ++
      "print $fh \"$$\\n\"; " ++
      "close($fh) or die \"pidfile close failed: $!\"; " ++
      "rename(\"$pf.tmp\", $pf) or die \"pidfile rename failed: $!\"; " ++
      "exec { $ARGV[0] } @ARGV"
    let actualCmd := "/usr/bin/perl"
    let actualArgs := #["-e", perlProg, "--", pidFile.toString, spec.cmd] ++ spec.args
    let child ← match spec.stdinData with
      | some data =>
        let c0 ← IO.Process.spawn {
          cmd := actualCmd
          args := actualArgs
          cwd := spec.cwd
          env := spec.env
          stdin := .piped
          stdout := .piped
          stderr := .piped
        }
        let (h, c1) ← c0.takeStdin
        h.putStr data
        h.flush
        pure c1
      | none =>
        IO.Process.spawn {
          cmd := actualCmd
          args := actualArgs
          cwd := spec.cwd
          env := spec.env
          stdin := .null
          stdout := .piped
          stderr := .piped
        }
    let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
    let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
    let doneRef ← IO.mkRef false
    let rootPidRef ← IO.mkRef (none : Option Nat)
    let peakRef ← IO.mkRef (0 : Nat)
    let measuredRef ← IO.mkRef false
    let measErrRef ← IO.mkRef (none : Option String)
    let timedOutRef ← IO.mkRef false
    let oomRef ← IO.mkRef false
    let readRootPid : IO (Option Nat) := do
      if let some p := ← rootPidRef.get then
        return some p
      if (← pidFile.pathExists) then
        try
          let txt := (← IO.FS.readFile pidFile).trimAscii.toString
          if let some p := txt.toNat? then
            rootPidRef.set (some p)
            return some p
        catch _ => pure ()
      return none
    let terminateTree : IO Unit := do
      match ← readRootPid with
      | some p => killProcessTree p
      | none =>
        try child.kill catch _ => pure ()
    let watchTask ← IO.asTask (prio := .dedicated) do
      let mut tick : Nat := 0
      repeat do
        if (← doneRef.get) then break
        let now ← IO.monoMsNow
        if let some limitSec := spec.timeoutSec then
          if now - t0 > limitSec * 1000 then
            timedOutRef.set true
            terminateTree
            break
        match ← readRootPid with
        | some rootPid =>
          match ← measureProcessTree rootPid with
          | .error err =>
            measuredRef.set false
            measErrRef.set (some err)
            killProcessTree rootPid
            break
          | .ok (bytes, pids) =>
            -- Only mark measured when at least one live process in the group was observed
            if !pids.isEmpty then
              measuredRef.set true
            if bytes > 0 then
              let prev ← peakRef.get
              if bytes > prev then peakRef.set bytes
              if let some cap := spec.memoryLimitBytes then
                if bytes > cap then
                  oomRef.set true
                  killProcessTree rootPid
                  break
        | none =>
          if now - t0 > spec.pidWaitTimeoutMs then
            measuredRef.set false
            measErrRef.set (some s!"child pid file not readable within {spec.pidWaitTimeoutMs}ms")
            terminateTree
            break
        let sleepMs : UInt32 := if tick < 10 then 5 else if tick < 20 then 50 else 150
        tick := tick + 1
        IO.sleep sleepMs
    let code ← child.wait
    doneRef.set true
    let _ := watchTask.get
    -- Ensure no orphan grandchildren keep stdout/stderr pipes open after abnormal exit
    if (← timedOutRef.get) || (← oomRef.get) || (← measErrRef.get).isSome then
      terminateTree
    -- If the child finished before any live sample, verify pid recording without claiming measurement
    if !(← measuredRef.get) && (← measErrRef.get).isNone then
      match ← readRootPid with
      | some _ => pure ()
      | none =>
        measErrRef.set (some "child exited without recording pid file")
    let stdout ← IO.ofExcept outTask.get
    let stderr ← IO.ofExcept errTask.get
    let t1 ← IO.monoMsNow
    let peak ← peakRef.get
    let measErr ← measErrRef.get
    let memOk := (← measuredRef.get) && measErr.isNone
    return {
      exitCode := if measErr.isSome && code.toNat == 0 then 1 else code.toNat
      stdout := stdout
      stderr := stderr
      elapsedMs := t1 - t0
      peakRssBytes := if peak > 0 then some peak else none
      timedOut := (← timedOutRef.get)
      oomKilled := (← oomRef.get)
      processGroup := true
      memoryMeasured := memOk
      measurementError? := measErr
    }
  finally
    try if (← pidFile.pathExists) then IO.FS.removeFile pidFile catch _ => pure ()
    try if (← pidTmpFile.pathExists) then IO.FS.removeFile pidTmpFile catch _ => pure ()

/-- Run a command capturing stdout, stderr, exit code, and wall time without watchdog overhead. -/
def runSimple (spec : CmdSpec) : IO CmdResult :=
  spawnAndMonitor { spec with timeoutSec := none, memoryLimitBytes := none }

/--
Run a command with optional timeout and memory cap.
On Linux with `memoryLimitBytes` and `scopeHelperExe`, enforces hard cgroup v2 `MemoryMax`
via `systemd-run --user --scope` and reads `memory.peak`.
On macOS, monitors descendant RSS sum across the process group and kills the whole group on limit/timeout.
`pidFileOverride?` is reserved exclusively for unit/self-tests exercising pid-file failure paths.
-/
def runManaged (spec : CmdSpec) (scopeHelperExe : Option System.FilePath := none)
    (peakDir : Option System.FilePath := none)
    (pidFileOverride? : Option System.FilePath := none) : IO CmdResult := do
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
    return { res with
      peakRssBytes := peak
      oomKilled := !res.timedOut && res.exitCode == 137
      memoryMeasured := peak.isSome || res.memoryMeasured }
  spawnAndMonitor spec pidFileOverride?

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
