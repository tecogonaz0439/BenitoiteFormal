/-
Process-tree memory monitoring for resource-limited runs: RSS sampling
of the child's whole group, memory-limit enforcement, the
`memoryMeasured`/`oomKilled` verdict, and the Linux cgroup v2 scope path.

The execution engine (spawn, pipe capture, exit waiting) lives in
`FormalCore.Sys.ProcessExec`. This module supplies only the watcher hook:
while a command runs, the whole process tree's RSS is sampled from
`/bin/ps` and the group is killed on limit excess; afterwards the higher
of the sampled peak and the kernel's `ru_maxrss` record is the peak.
`memoryMeasured` requires all of: the kernel returned a peak, no
measurement error occurred, and the watcher demonstrably worked — either
it observed the root pid in a live sample, or it never completed a sample
before the child was reaped (a command that finished before the first
tick). A sample that does not contain the root pid, output that parses
to no rows, or a watcher failure is a measurement error, so a silently
broken monitor fails closed instead of passing on the kernel peak alone.
Changing this module does not change any stage's task key (except
`policy-selftest`, which exercises the whole tool); the final `--fresh`
execution exercises it.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Sys.ProcessExec

namespace FormalCore.Sys.ProcessMonitor
open Lean
open FormalCore.Sys.Process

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

/-- A `ps` sample source: the raw stdout of `/bin/ps -A`, or why it
    could not be obtained. Tests inject broken/exceptional samples here
    to exercise the fail-closed synthesis through the real watcher path;
    production uses `realPsSampler`. -/
abbrev PsSampler := IO (Except String String)

/-- The production sampler: run `/bin/ps -A` and report its stdout. -/
def realPsSampler : PsSampler := do
  let ps ← IO.Process.output { cmd := "/bin/ps", args := #["-A", "-o", "pid=,ppid=,pgid=,rss="] }
  if ps.exitCode != 0 then
    return .error s!"process tree RSS measurement failed: '/bin/ps -A' exited {ps.exitCode}: {ps.stderr.trimAscii.toString}"
  return .ok ps.stdout

/-- Sample with `sampler` and parse its rows, or explain why that failed.
    Output that is non-empty yet yields no parseable row is an error, so
    a silently broken `ps` cannot masquerade as an empty process tree. -/
private def psRowsWith (sampler : PsSampler) :
    IO (Except String (Array (Nat × Nat × Nat × Nat))) := do
  match ← sampler with
  | .error e => return .error e
  | .ok stdout =>
    let rows := parsePsRows stdout
    if !stdout.trimAscii.toString.isEmpty && rows.isEmpty then
      return .error "process tree RSS measurement failed: '/bin/ps -A' output contained no parseable rows"
    return .ok rows

private def psRows : IO (Except String (Array (Nat × Nat × Nat × Nat))) :=
  psRowsWith realPsSampler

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

/-- Measure the process tree from one sample obtained with `sampler`,
    keeping each tree member's process group. A sampler that throws is
    reported as a measurement error, never propagated, so the watcher
    hook can fail closed on it. -/
def measureProcessTreeFullWithSampler (sampler : PsSampler) (rootPid : Nat) :
    IO (Except String (Nat × Array (Nat × Nat) × Bool)) := do
  try
    match ← sampler with
    | .error e => return .error e
    | .ok stdout => return summarizePsOutputFull stdout rootPid
  catch e =>
    return .error s!"process tree RSS measurement failed: sampler threw: {e}"

/-- Measure the process tree from one sample obtained with `sampler`.
    A sampler that throws is reported as a measurement error, never
    propagated, so the watcher hook can fail closed on it. -/
def measureProcessTreeWithSampler (sampler : PsSampler) (rootPid : Nat) :
    IO (Except String (Nat × Array Nat × Bool)) := do
  return (← measureProcessTreeFullWithSampler sampler rootPid).map
    fun (b, pairs, rootSeen) => (b, pairs.map Prod.fst, rootSeen)

private def measureProcessTree (rootPid : Nat) :
    IO (Except String (Nat × Array (Nat × Nat) × Bool)) :=
  measureProcessTreeFullWithSampler realPsSampler rootPid

/-- Verify `/bin/ps -A` is functional in this environment before enforcing
    resource limits: it must exit 0 and produce at least one parseable row. -/
def probeProcessMeasurement : IO (Except String Unit) := do
  match ← psRows with
  | .error e => return .error s!"process RSS monitor unavailable: {e}"
  | .ok rows =>
    if rows.isEmpty then
      return .error "process RSS monitor unavailable: '/bin/ps -A' produced no parseable rows"
    return .ok ()

/-- Terminate the whole process group plus surviving group members
    named by a fresh sample. Only ever called before the child is reaped
    (while it is running or a zombie whose pid is still reserved), and
    the root pid itself is never signalled directly: the group kill
    covers it. Individual kills are limited to pids the fresh sample
    still shows in the root's group. That reservation covers only the
    root: a descendant that escaped the group could exit, be reaped by
    init, and have its pid reused between the sample and the kill, so
    escaped descendants are no longer signalled by bare pid — the
    pre-reap group kill covers group members, and an escaped descendant
    still holding a capture pipe is handled by the incomplete-capture
    path instead. Even for group members a pid sampled moments earlier
    carries a residual reuse window; the sample is taken immediately
    before the kills, which keeps that window to the length of one
    `/bin/kill` spawn per pid. -/
private def killTreePreReap (pidU32 : UInt32) (rootPid : Nat) : IO Unit := do
  let _ ← killPgrp pidU32
  match ← measureProcessTree rootPid with
  | .ok (_, pairs, _) =>
    for (p, pg) in pairs do
      if p != rootPid && pg == rootPid then
        let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-9", toString p] }
  | .error _ => pure ()

private def runMonitored (spec : CmdSpec) (sampleIntervalMs : Option Nat)
    (forceManaged : Bool) (samplerOverride : Option PsSampler := none) : IO CmdResult := do
  let needWatch := forceManaged || spec.timeoutSec.isSome || spec.memoryLimitBytes.isSome
  if !needWatch then
    return ← runSimple spec
  -- With a test sampler override the probe is skipped: the override is
  -- the behaviour under test, and broken samples must reach the watcher
  -- synthesis (`memoryMeasured = false`) instead of aborting beforehand.
  match samplerOverride with
  | some _ => pure ()
  | none =>
    match ← probeProcessMeasurement with
    | .ok () => pure ()
    | .error err =>
      throw (IO.userError s!"resource-limited execution aborted because process-tree RSS measurement is unavailable: {err}")
  let sampler : PsSampler := samplerOverride.getD realPsSampler
  let hookStartMs ← IO.monoMsNow
  let peakRef ← IO.mkRef (0 : Nat)
  let rootSeenRef ← IO.mkRef false
  let sampleAttemptedRef ← IO.mkRef false
  let measErrRef ← IO.mkRef (none : Option String)
  let oomRef ← IO.mkRef false
  let hook : Nat → Nat → IO Bool → IO WatchDecision := fun tick rootPid isDone => do
    if spec.simulateMeasurementFailure then
      measErrRef.set (some "simulated process-tree RSS measurement failure (self-test hook)")
      return .killAndStop
    if tick == 0 then
      match sampleIntervalMs with
      | some ms =>
        -- Test hook: delay the first sample so a short-lived command is
        -- guaranteed to finish before any sample is taken. The sleep is
        -- chunked so the watcher still stops promptly at exit, and the
        -- delay also ends once the run's own deadline has passed, so a
        -- hanging command is never left unenforced for the whole delay:
        -- returning here lets the engine's timeout check fire next tick.
        let mut remain := ms
        let mut delayAborted := false
        while remain > 0 && !delayAborted do
          if (← isDone) then break
          if let some limSec := spec.timeoutSec then
            if (← IO.monoMsNow) - hookStartMs > limSec * 1000 then
              delayAborted := true
          if delayAborted then break
          let chunk := min remain 10
          IO.sleep (chunk.toUInt32)
          remain := remain - chunk
        if delayAborted || (← isDone) then
          return .continue 0
      | none => pure ()
    match ← measureProcessTreeWithSampler sampler rootPid with
    | .error err =>
      measErrRef.set (some err)
      return .killAndStop
    | .ok (bytes, pids, rootSeen) =>
      sampleAttemptedRef.set true
      if rootSeen then
        rootSeenRef.set true
      else
        -- A completed sample taken before reaping must contain the root
        -- pid (running, or zombie after `waitid` WNOWAIT): its absence
        -- means the sampler is broken, not that the child vanished.
        measErrRef.set (some s!"process tree sample did not contain root pid {rootPid}")
        return .killAndStop
      if bytes > 0 then
        let prev ← peakRef.get
        if bytes > prev then peakRef.set bytes
        if let some cap := spec.memoryLimitBytes then
          if bytes > cap then
            oomRef.set true
            return .killAndStop
      let sleepMs : Nat := if tick < 10 then 5 else if tick < 20 then 50 else 150
      return .continue sleepMs
  let res ← runWithWatch spec hook (fun pidU rootPid => killTreePreReap pidU rootPid)
  let sampledPeak ← peakRef.get
  let sampledMeasured ← rootSeenRef.get
  let sampleAttempted ← sampleAttemptedRef.get
  let hookErr ← measErrRef.get
  let measErr : Option String := match hookErr, res.measurementError? with
    | some a, some b => some (a ++ "; " ++ b)
    | some a, none => some a
    | none, b => b
  let kernelPeak := res.peakRssBytes.getD 0
  let peak := max sampledPeak kernelPeak
  let postOom : Bool := match spec.memoryLimitBytes with
    | some cap => peak > cap
    | none => false
  let memOk := measErr.isNone && kernelPeak > 0 && (sampledMeasured || !sampleAttempted)
  return { res with
    exitCode := if measErr.isSome && res.exitCode == 0 then 1 else res.exitCode
    peakRssBytes := if peak > 0 then some peak else none
    oomKilled := (← oomRef.get) || postOom
    processGroup := true
    memoryMeasured := memOk
    measurementError? := measErr }

/-- The kernel record the cgroup helper (`formalPlan _scope-child`) hands
    back for one run: the `memory.peak` and `memory.events` `oom_kill`
    count of the child's own cgroup, or the reason the record could not
    be produced. -/
structure CgroupEvidence where
  peak : Option Nat := none
  oomKill : Option Nat := none
  error : Option String := none
  deriving Repr, Inhabited

/-- Parse a helper evidence file (`peak=<n|none>`, `oom_kill=<n|none>`,
    `error=<text>` lines). A `none` value and a missing key both stay
    `none` (unmeasured); unknown lines are ignored. -/
def parseCgroupEvidence (txt : String) : CgroupEvidence := Id.run do
  let mut ev : CgroupEvidence := {}
  for line in txt.splitOn "\n" do
    match line.splitOn "=" with
    | ["peak", v] => ev := { ev with peak := v.trimAscii.toString.toNat? }
    | ["oom_kill", v] => ev := { ev with oomKill := v.trimAscii.toString.toNat? }
    | "error" :: rest => ev := { ev with error := some (String.intercalate "=" rest) }
    | _ => pure ()
  return ev

/-- The peak / OOM / measured verdict composed from one cgroup evidence
    record (pure). The kernel's `oom_kill` count and a peak over the
    limit are the only OOM witnesses besides the outer monitor's own:
    the exit code alone (137 included) never proves an OOM kill. A
    missing or half-written record is unmeasured — never OOM by
    guesswork — while a record that does carry `oom_kill > 0` still
    proves the OOM even when the peak itself is missing. -/
def cgroupVerdict (limit : Nat) (ev : Option CgroupEvidence)
    (outerMeasured outerOom : Bool) :
    (Option Nat × Bool × Bool × Option String) :=
  match ev with
  | none =>
    (none, outerOom, false,
      some "linux cgroup evidence missing: the scope helper produced no record")
  | some e =>
    let peakOver := match e.peak with | some pk => pk > limit | none => false
    let kernelOom := match e.oomKill with | some n => n > 0 | none => false
    let complete := e.error.isNone && e.peak.isSome && e.oomKill.isSome
    (e.peak, outerOom || kernelOom || peakOver, complete && outerMeasured,
      if complete then none
      else some (e.error.getD "linux cgroup evidence incomplete: peak or oom_kill record missing"))

/-- Run a command with optional timeout and memory cap.
On Linux with `memoryLimitBytes` and `scopeHelperExe`, enforces hard cgroup v2 `MemoryMax`
via `systemd-run --user --scope`: the helper (`Runner.scopeChild`) places
only the command in a child cgroup under its scope, sets `MemoryMax`
there, and reads `memory.peak`/`memory.events` from outside the limited
cgroup, so a kernel OOM kill of the command cannot destroy the record
with it. The cgroup path always runs through the monitor, even without
a timeout. The verdict is composed by `cgroupVerdict` from that kernel
record alone. On other systems the process group's RSS is sampled and
the group is killed on limit/timeout (see `FormalCore.Sys.Process` for
the execution half).

`sampleIntervalMs` is a test-only hook delaying the first sample (see
`runMonitored`); never set outside tests. `psSamplerOverride` is a
test-only hook replacing the `ps` sample source (see `PsSampler`); never
set outside tests. -/
def runManaged (spec : CmdSpec) (scopeHelperExe : Option System.FilePath := none)
    (peakDir : Option System.FilePath := none) (sampleIntervalMs : Option Nat := none)
    (psSamplerOverride : Option PsSampler := none) :
    IO CmdResult := do
  let os ← detectOS
  let t0 ← IO.monoMsNow
  if os == "Linux" && spec.memoryLimitBytes.isSome && scopeHelperExe.isSome then
    let limit := spec.memoryLimitBytes.get!
    let helper := scopeHelperExe.get!
    let unitName := s!"benitoite-formal-{t0}-{← IO.monoNanosNow}"
    let evRoot := peakDir.getD (System.FilePath.mk "/tmp")
    IO.FS.createDirAll evRoot
    let evFile : System.FilePath := evRoot / s!"{unitName}.peak"
    -- No limit on the scope itself: the helper sets MemoryMax on the
    -- child's own cgroup and stays outside it (OOMPolicy=continue keeps
    -- systemd from stopping the helper's scope when the kernel kills
    -- the command), so the kernel record survives an OOM kill.
    let mut sdArgs : Array String := #[
      "--user", "--scope", "--quiet", "--collect",
      s!"--unit={unitName}",
      "-p", "OOMPolicy=continue",
      "--", helper.toString, "_scope-child", unitName, evFile.toString, toString limit, spec.cmd
    ]
    sdArgs := sdArgs ++ spec.args
    let res ← runMonitored { spec with cmd := "systemd-run", args := sdArgs, memoryLimitBytes := none }
      sampleIntervalMs true psSamplerOverride
    let evOpt : Option CgroupEvidence ←
      if (← evFile.pathExists) then
        try
          let txt ← IO.FS.readFile evFile
          try IO.FS.removeFile evFile catch _ => pure ()
          pure (some (parseCgroupEvidence txt))
        catch _ => pure none
      else pure none
    let (peak, oomKilled, cgMeasured, cgErr) :=
      cgroupVerdict limit evOpt res.memoryMeasured res.oomKilled
    let measErr : Option String := match res.measurementError?, cgErr with
      | some a, some b => some (a ++ "; " ++ b)
      | some a, none => some a
      | none, b => b
    return { res with
      exitCode := if measErr.isSome && res.exitCode == 0 then 1 else res.exitCode
      peakRssBytes := peak
      oomKilled := oomKilled
      memoryMeasured := cgMeasured
      measurementError? := measErr }
  runMonitored spec sampleIntervalMs false psSamplerOverride
