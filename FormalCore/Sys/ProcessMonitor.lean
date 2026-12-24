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

/-- Verify `/bin/ps -A` is functional in this environment before enforcing
    resource limits: it must exit 0 and produce at least one parseable row. -/
def probeProcessMeasurement : IO (Except String Unit) := do
  match ← psRows with
  | .error e => return .error s!"process RSS monitor unavailable: {e}"
  | .ok rows =>
    if rows.isEmpty then
      return .error "process RSS monitor unavailable: '/bin/ps -A' produced no parseable rows"
    return .ok ()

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
  let res ← runWithWatch spec hook killProcessTree
  -- The simulated failure must not depend on whether the watcher reached its first check before
  -- a short command exited (then the hook never ran): it is recorded after the run as well.
  if spec.simulateMeasurementFailure && (← measErrRef.get).isNone then
    measErrRef.set (some "simulated process-tree RSS measurement failure (self-test hook)")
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
    -- `peak > 0` is required, not merely a present peak: a helper that
    -- failed to move the command into the child cgroup would leave
    -- `memory.peak = 0` with `oom_kill = 0`, and must read as
    -- unmeasured rather than pass as a within-limit run. Any real
    -- command running in the cgroup records a positive peak.
    let complete := e.error.isNone && e.peak.any (· > 0) && e.oomKill.isSome
    (e.peak, outerOom || kernelOom || peakOver, complete && outerMeasured,
      if complete then none
      else some (e.error.getD "linux cgroup evidence incomplete: peak or oom_kill record missing"))

/-- The systemd version from the first line of `systemd-run --version`
    (`systemd <N> (<package version>)`), or `none` when the line does not
    have that shape. -/
def parseSystemdVersion (firstLine : String) : Option Nat :=
  match (firstLine.trimAscii.toString.splitOn " ").filter (!·.isEmpty) with
  | "systemd" :: n :: _ => n.toNat?
  | _ => none

/-- The `systemd-run` options that stop it from expanding `$` in the
    command line it is given. systemd 254 added `--expand-environment`; from
    then on `systemd-run --scope` may expand `${VAR}`, `$VAR`, and `$$` in its
    command arguments itself, from its own environment. Whether `--scope`
    expands by default depends on the version (257 does not, 262 does), so
    the option is passed from 254 on and the command line arrives unchanged
    either way. Older versions neither expand nor know the option, so it is
    not passed. -/
def systemdRunNoExpandArgs (version : Nat) : Array String :=
  if version ≥ 254 then #["--expand-environment=no"] else #[]

private unsafe def systemdRunVersionCacheImpl : IO.Ref (Option (Except String Nat)) :=
  unsafeBaseIO (IO.mkRef none)

/-- The `systemd-run` version read once per process (or why it could not
    be read), so a run of many stages starts `systemd-run --version` once.
    A process-wide reference made when the module is loaded (a nullary
    constant is evaluated once); a module initializer is not used, since
    the import-closure scan treats initializers as compile-time code. -/
@[implemented_by systemdRunVersionCacheImpl]
opaque systemdRunVersionCache : IO.Ref (Option (Except String Nat))

/-- The version of `systemd-run`, from the first line of its `--version`
    output, read once per process. A version that cannot be read is an
    error, never guessed. -/
def systemdRunVersion : IO (Except String Nat) := do
  if let some v ← systemdRunVersionCache.get then return v
  let v : Except String Nat ← try
      let out ← IO.Process.output { cmd := "systemd-run", args := #["--version"] }
      let first := ((out.stdout.splitOn "\n").headD "").trimAscii.toString
      if out.exitCode != 0 then
        pure (.error s!"'systemd-run --version' exited {out.exitCode}: {out.stderr.trimAscii}")
      else
        match parseSystemdVersion first with
        | some n => pure (.ok n)
        | none => pure (.error s!"cannot read the systemd version from 'systemd-run --version': '{first}'")
    catch e => pure (.error s!"'systemd-run --version' could not be run: {e}")
  systemdRunVersionCache.set (some v)
  return v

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
    -- `systemd-run` must hand the command line over unchanged: a version
    -- that cannot be read refuses the run instead of guessing whether
    -- `$` would be expanded.
    let mut noExpand : Array String := #[]
    match ← systemdRunVersion with
    | .ok v => noExpand := systemdRunNoExpandArgs v
    | .error e =>
      let msg := s!"linux cgroup path refused: {e}"
      return { exitCode := 1, stdout := "", stderr := msg, elapsedMs := (← IO.monoMsNow) - t0,
               measurementError? := some msg }
    let unitName := s!"benitoite-formal-{t0}-{← IO.monoNanosNow}"
    let evRoot := peakDir.getD (System.FilePath.mk "/tmp")
    IO.FS.createDirAll evRoot
    let evFile : System.FilePath := evRoot / s!"{unitName}.peak"
    -- No limit on the scope itself: the helper sets MemoryMax on the
    -- child's own cgroup and stays outside it (OOMPolicy=continue keeps
    -- systemd from stopping the helper's scope when the kernel kills
    -- the command), so the kernel record survives an OOM kill.
    let mut sdArgs : Array String := #[
      "--user", "--scope", "--quiet", "--collect"] ++ noExpand ++ #[
      s!"--unit={unitName}",
      "-p", "OOMPolicy=continue",
      -- Delegate=yes: per `systemd.resource-control(5)`, delegation is
      -- what entitles the unit's own processes to create and manage
      -- child cgroups (`helper/` and `child/`) under the scope without
      -- systemd resetting the subtree between writes. The helper's own
      -- `+memory` enablement stays in place and is idempotent.
      "-p", "Delegate=yes",
      "--", helper.toString, "_scope-child", unitName, evFile.toString, toString limit
    ]
    -- An empty-environment request is carried to the helper, which starts
    -- the command from those entries alone; `systemd-run` itself keeps
    -- this process's environment, since it needs the user session's
    -- variables (`XDG_RUNTIME_DIR`, `DBUS_SESSION_BUS_ADDRESS`).
    if spec.clearEnv then
      sdArgs := sdArgs ++ clearEnvHelperArgs spec.env
    sdArgs := sdArgs.push spec.cmd ++ spec.args
    let sdSpec : CmdSpec :=
      if spec.clearEnv then
        { spec with cmd := "systemd-run", args := sdArgs, memoryLimitBytes := none,
                    clearEnv := false, env := #[] }
      else
        { spec with cmd := "systemd-run", args := sdArgs, memoryLimitBytes := none }
    let res ← runMonitored sdSpec sampleIntervalMs true psSamplerOverride
    -- The helper normally exits through `systemd-run` and the unit is
    -- collected. If the helper was killed from outside (the monitor's
    -- tree kill on timeout/OOM), it cannot clean up after itself:
    -- kill and stop the unit from here so no scope, child cgroup, or
    -- escaped descendant in it survives the run. Best-effort — a unit
    -- that is already gone simply errors and is ignored.
    try
      let _ ← IO.Process.output
        { cmd := "systemctl", args := #["--user", "kill", "-s", "KILL", s!"{unitName}.scope"] }
      let _ ← IO.Process.output
        { cmd := "systemctl", args := #["--user", "stop", s!"{unitName}.scope"] }
    catch _ => pure ()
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
