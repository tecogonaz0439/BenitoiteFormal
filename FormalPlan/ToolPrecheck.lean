/-
Checks made before any stage or bundle export starts. They refuse a run
whose toolchains, components, or Cargo dependencies are not already in
place, or which would read build settings outside its keys; they do not
block the network.

A stage starts from an empty environment (`FormalPlan.StageEnv`) and is
given the parent's toolchain homes (`CARGO_HOME`, `RUSTUP_HOME`,
`ELAN_HOME`). rustup, elan, and Cargo install or download what is missing
from those homes on first use: a missing toolchain named by the
processor's `rust-toolchain.toml` or the formal tree's `lean-toolchain`, a
missing toolchain component, or a missing dependency source. Cargo's
offline mode (`--offline` and `CARGO_NET_OFFLINE=true`) stops only Cargo's
own downloads, so the toolchains are checked here, before the first stage
(and, for `prepare` and `attest-self` without a store receipt, before the
first `lake`), and a run refuses with a message naming what is missing
instead of installing it. The check returns the `bin` directories of the
toolchains it checked, and the stages start those executables by their
absolute paths with those directories leading `PATH`
(`FormalPlan.StageEnv.Tools`). Each executable checked must be a regular,
executable file in the checked `bin` (a symbolic link only to another file
of that `bin`), so that a command a stage starts by name (`rustc` from
`cargo`, `lean` from `lake`) finds the checked one before any proxy later
on `PATH`; the executables a selected stage's cargo subcommand needs
(`cargo clippy`) are checked as well. A toolchain name must be one
directory name, the toolchain directory must lie in its home, and a
toolchain home must be an absolute path whose `bin` directories can be
entries of `PATH`, so that the check and every process read the same
directories. The tool versions recorded in a run's audit provenance are
taken once from the checked executables (`toolVersions`).

Cargo also reads configuration that no key covers: `config` and
`config.toml` in `CARGO_HOME`, and `.cargo/config` and `.cargo/config.toml`
in every directory above the working directory. The configuration inside
the processor tree is part of the Rust workspace closure; any outside the
tree is refused here. Two kinds of directories are checked: a tree root
(the processor tree), whose own `.cargo` is in the closure, so only the
directories above it are checked; and a directory that holds copies of the
tree (the store's `isolated-proc`, the bundle directory that holds
`.prepare-worktree`), whose own `.cargo` is in no closure, so it is checked
together with the directories above it. The directories above are those of
the real path (symbolic links resolved; for a directory that does not exist
yet, those of its nearest existing parent).

These checks only admit or refuse an invocation; they are not semantic
roots of ordinary stage or export keys. The rules that choose which
executables a stage starts are in `FormalPlan.StageEnv`, which is in those
keys. The policy self-test covers this module through the full tool
closure.
-/
import Lean.Data.Json
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalPlan.StageEnv
import FormalPlan.LakeArgs

namespace FormalPlan.ToolPrecheck
open Lean
open FormalCore.Sys.Process
open FormalCore.Sys.Fs (withRemovedAfter)

/-- What to check before a run or a bundle export. -/
structure Request where
  processorRoot : System.FilePath
  formalRoot : System.FilePath
  /-- Roots of the trees in which Cargo runs whose own `.cargo` is part of
      the Rust workspace closure (the processor tree); the directories
      above each must hold no Cargo configuration. -/
  cargoTreeRoots : List System.FilePath := []
  /-- Directories that hold copies of the processor tree in which Cargo
      runs (the store's `isolated-proc`, the bundle directory holding
      `.prepare-worktree`); each, and the directories above it, must hold
      no Cargo configuration. -/
  cargoTreeParents : List System.FilePath := []
  /-- Check the Rust toolchain, `CARGO_HOME`, and the Cargo dependencies. -/
  checkRust : Bool := true
  /-- Check the Lean toolchain and the Lake packages. -/
  checkLean : Bool := true
  /-- Resolve the Cargo dependencies offline (`cargo metadata`). -/
  runCargoMetadata : Bool := true
  /-- A new directory for the temporary home of `cargo metadata`; removed
      afterwards. -/
  scratch : System.FilePath
  /-- The parent's values of `StageEnv.parentEnvReads`. -/
  parent : List (String × String)
  /-- The parent's `BENITOITE_LAKE_CMD`, if set: it must name the checked
      Lean toolchain's own `lake`. -/
  lakeCmd? : Option String := none
  /-- Executables of the Rust toolchain that the selected stages start
      besides `cargo`, `rustc`, and the components' (for example
      `cargo-clippy` and `clippy-driver` for `cargo clippy`), checked
      whatever the toolchain file's `components` say. -/
  requiredRustBins : List String := []

/-- The directories strictly above `root`, nearest first. -/
partial def ancestorsOf (root : System.FilePath) : List System.FilePath :=
  match root.parent with
  | some p => if p == root then [] else p :: ancestorsOf p
  | none => []

/-- The real path of `p` (symbolic links resolved); for a path that does
    not exist yet, the real path of its nearest existing parent with the
    remaining names appended. -/
partial def realPathOfExisting (p : System.FilePath) : IO System.FilePath := do
  if ← p.pathExists then
    IO.FS.realPath p
  else
    match p.parent, p.fileName with
    | some par, some name =>
      if par == p then pure p else return (← realPathOfExisting par) / name
    | _, _ => pure p

/-- Cargo configuration files in `dirs`. -/
private def cargoConfigsIn (dirs : List System.FilePath) : IO (Array System.FilePath) := do
  let mut found : Array System.FilePath := #[]
  for d in dirs do
    for name in ["config", "config.toml"] do
      let p := d / ".cargo" / name
      if ← p.pathExists then
        found := found.push p
  return found

/-- Cargo configuration files in the directories above the tree root
    `treeRoot` (its own `.cargo` is in the workspace closure). -/
def outerCargoConfigs (treeRoot : System.FilePath) : IO (Array System.FilePath) := do
  cargoConfigsIn (ancestorsOf (← realPathOfExisting treeRoot))

/-- Cargo configuration files in `container` (a directory holding copies of
    the tree) and in the directories above it. -/
def containerCargoConfigs (container : System.FilePath) : IO (Array System.FilePath) := do
  let real ← realPathOfExisting container
  cargoConfigsIn (real :: ancestorsOf real)

/-- Cargo configuration files in `cargoHome`. -/
def cargoHomeConfigs (cargoHome : System.FilePath) : IO (Array System.FilePath) := do
  let mut found : Array System.FilePath := #[]
  for name in ["config", "config.toml"] do
    let p := cargoHome / name
    if ← p.pathExists then
      found := found.push p
  return found

/-- The value of a `key = "value"` line of a TOML file, if any. -/
private def tomlString (line key : String) : Option String :=
  let t := line.trimAscii.toString
  if t.startsWith key then
    let rest := (t.drop key.length).trimAscii.toString
    if rest.startsWith "=" then
      let v := (rest.drop 1).trimAscii.toString
      if v.length ≥ 2 && v.startsWith "\"" && v.endsWith "\"" then
        some ((v.drop 1).take (v.length - 2)).toString
      else none
    else none
  else none

/-- The strings of a `key = ["a", "b"]` line of a TOML file: `none` when
    the line is not that key, an error when the value is not a one-line
    array of double-quoted strings (an entry the check cannot read is
    refused, not dropped, so a missing component is never overlooked). -/
private def tomlStringList (line key : String) : Option (Except String (List String)) :=
  let t := line.trimAscii.toString
  if t.startsWith key then
    let rest := (t.drop key.length).trimAscii.toString
    if rest.startsWith "=" then
      let v := (rest.drop 1).trimAscii.toString
      if v.startsWith "[" && v.endsWith "]" then
        let inner := ((v.drop 1).take (v.length - 2)).toString
        if inner.trimAscii.isEmpty then some (.ok [])
        else some ((inner.splitOn ",").mapM fun raw =>
          let s := raw.trimAscii.toString
          if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then
            .ok ((s.drop 1).take (s.length - 2)).toString
          else .error s!"unsupported {key} entry '{s}' (only double-quoted strings are read)")
      else some (.error s!"unsupported {key} value '{v}' (only a one-line array is read)")
    else none
  else none

/-- The toolchain the processor's `rust-toolchain.toml` (or `rust-toolchain`)
    names, as `(channel, components)`; `none` when the tree has neither
    file. A key other than `channel`, `components`, and `profile` is
    refused, since rustup would install what it names. -/
def rustToolchainSpec (processorRoot : System.FilePath) :
    IO (Option (String × List String)) := do
  let tomlPath := processorRoot / "rust-toolchain.toml"
  let plainPath := processorRoot / "rust-toolchain"
  if (← tomlPath.pathExists) && (← plainPath.pathExists) then
    throw (IO.userError s!"tool check: both {tomlPath} and {plainPath} exist; keep one, so the toolchain the check reads is the one rustup would choose")
  let path? ← if ← tomlPath.pathExists then pure (some tomlPath)
    else if ← plainPath.pathExists then pure (some plainPath) else pure none
  let some path := path? | return none
  let text ← IO.FS.readFile path
  let lines := (text.splitOn "\n").map (·.trimAscii.toString) |>.filter fun l =>
    !l.isEmpty && !l.startsWith "#"
  if !lines.any (· == "[toolchain]") then
    -- The legacy one-line form names only the channel.
    match lines with
    | [channel] => return some (channel, [])
    | _ => throw (IO.userError s!"tool check: cannot read the toolchain file {path}")
  let mut channel : Option String := none
  let mut components : List String := []
  for l in lines do
    if l == "[toolchain]" then continue
    if let some c := tomlString l "channel" then
      channel := some c
    else if let some cs := tomlStringList l "components" then
      match cs with
      | .ok cs => components := cs
      | .error e => throw (IO.userError s!"tool check: {e} in {path}")
    else if (tomlString l "profile").isSome then
      pure ()
    else
      throw (IO.userError s!"tool check: unsupported line in {path}: '{l}' (only channel, components, and profile are checked)")
  match channel with
  | some c => return some (c, components)
  | none => throw (IO.userError s!"tool check: {path} names no channel")

/-- The Rust host triple of this machine, from `uname`. -/
def rustHostTriple : IO String := do
  let os ← detectOS
  let arch ← detectArch
  match os, arch with
  | "Darwin", "arm64" => pure "aarch64-apple-darwin"
  | "Darwin", "x86_64" => pure "x86_64-apple-darwin"
  | "Linux", "x86_64" => pure "x86_64-unknown-linux-gnu"
  | "Linux", "aarch64" => pure "aarch64-unknown-linux-gnu"
  | _, _ => throw (IO.userError s!"tool check: no Rust host triple known for {os} {arch}")

/-- The executables a rustup component puts in the toolchain's `bin`. -/
def componentBinaries (component : String) : List String :=
  match component with
  | "clippy" => ["cargo-clippy", "clippy-driver"]
  | "rustfmt" => ["rustfmt", "cargo-fmt"]
  | _ => []

/-- Whether `s` can be the name of a toolchain directory: not empty, not
    `.` or `..`, and free of `/`, `:`, and line breaks. A toolchain file
    naming anything else is refused, so the directory the check reads is
    the one its name says (`..` would name the toolchain home's own `bin`,
    where the rustup and elan proxies are). -/
def validToolDirName (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." &&
  !s.contains '/' && !s.contains ':' && !s.contains '\n' && !s.contains '\r'

/-- Why the checked toolchain directory `binDir` (`<home>/toolchains/<name>/bin`)
    cannot be used, or `none`: its path cannot be one entry of `PATH`
    (it contains `:`), or its real path is not `<real home>/toolchains/<name>/bin`. -/
def toolchainBinProblem (home : System.FilePath) (name : String)
    (binDir : System.FilePath) : IO (Option String) := do
  if binDir.toString.contains ':' then
    return some s!"toolchain directory {binDir} contains ':' and cannot be one entry of PATH"
  let realOf (q : System.FilePath) : IO (Except String System.FilePath) := do
    match ← ((IO.FS.realPath q).toBaseIO) with
    | .ok r => pure (.ok r)
    | .error e => pure (.error s!"the real path of {q} cannot be read ({e})")
  let expected ← match ← realOf home with
    | .ok r => pure (r / "toolchains" / name / "bin")
    | .error e => return some e
  let real ← match ← realOf binDir with
    | .ok r => pure r
    | .error e => return some e
  if real != expected then
    return some s!"toolchain directory {binDir} resolves to {real}, outside {expected}"
  return none

/-- Why a toolchain's `bin` directory `d` cannot be used, or `none` when it
    is a directory (symbolic links followed). `"missing"` means only that
    no entry is there (the toolchain is not installed); a broken symbolic
    link, a `d` that is not a directory, or one whose attributes cannot be
    read (no permission on a parent, a loop of links, a path through a
    file), is a problem of its own, named with the error. -/
def binDirProblem (d : System.FilePath) : IO (Option String) := do
  match ← d.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return some "missing"
  | .error e => return some s!"{d} cannot be checked (reading its attributes: {e})"
  | .ok _ => pure ()
  match ← d.metadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return some s!"{d} is a broken symbolic link"
  | .error e => return some s!"{d} cannot be checked (reading what it names: {e})"
  | .ok m =>
    if m.type == .dir then return none
    return some s!"{d} is not a directory"

/-- Why `binDir / name` cannot be started as the checked executable, or
    `none` when it is present and usable: it must resolve (symbolic links
    followed) to a regular, executable file whose real directory is the
    real `binDir`. A file that is missing, not executable, or a link out
    of `binDir` would let a command that looks the name up on `PATH` pass
    over it to a later entry (a rustup or elan proxy). The only command
    started is `/bin/sh`'s `test -x`; no toolchain command starts.
    `"missing"` means only that no entry is there; an entry whose
    attributes or real path cannot be read (no permission, a loop of
    links, a path through a file) is a problem of its own, named with the
    error, and does not stop the other checks. -/
def toolExecutableProblem (binDir : System.FilePath) (name : String) : IO (Option String) := do
  let p := binDir / name
  let cannot (what : String) (e : IO.Error) : Option String :=
    some s!"{p} cannot be checked ({what}: {e})"
  match ← (p.symlinkMetadata.toBaseIO) with
  | .error (.noFileOrDirectory ..) => return some "missing"
  | .error e => return cannot "reading its attributes" e
  | .ok _ => pure ()
  match ← (p.metadata.toBaseIO) with
  | .error (.noFileOrDirectory ..) => return some s!"{p} is a broken symbolic link"
  | .error e => return cannot "reading what it names" e
  | .ok _ => pure ()
  let real ← match ← ((IO.FS.realPath p).toBaseIO) with
    | .ok r => pure r
    | .error e => return cannot "resolving its real path" e
  let realBin ← match ← ((IO.FS.realPath binDir).toBaseIO) with
    | .ok r => pure r
    | .error e => return cannot s!"resolving the real path of {binDir}" e
  if real.parent != some realBin then
    return some s!"{p} resolves to {real}, outside the checked toolchain's bin {realBin}"
  match ← (real.metadata.toBaseIO) with
  | .error e => return cannot "reading its attributes" e
  | .ok m =>
    if m.type != .file then
      return some s!"{p} is not a regular file"
  let r ← IO.Process.output { cmd := "/bin/sh", args := #["-c", "test -x \"$1\"", "sh", real.toString] }
  if r.exitCode != 0 then
    return some s!"{p} is not executable"
  return none

/-- Problems found without starting any toolchain command, in a fixed
    order, and the `bin` directories of the toolchains checked. -/
def staticProblems (req : Request) : IO (Array String × StageEnv.Tools) := do
  let mut problems : Array String := #[]
  let mut tools : StageEnv.Tools := {}
  let homes := StageEnv.toolHomes req.parent
  let homeOf (k : String) : Option System.FilePath :=
    (homes.find? (·.1 == k)).map (System.FilePath.mk ·.2)
  let needed : List String :=
    (if req.checkRust then ["CARGO_HOME", "RUSTUP_HOME"] else []) ++
    (if req.checkLean then ["ELAN_HOME"] else [])
  for k in needed do
    match homeOf k with
    | none => problems := problems.push s!"{k} is unset and the parent has no HOME to resolve it"
    | some d =>
      if !d.isAbsolute then
        problems := problems.push s!"{k} {d} is not an absolute path (a relative home would be read against each process's own working directory)"
      else if !(← d.isDir) then
        problems := problems.push s!"{k} {d} is not an existing directory (prepare the toolchains before the run)"
  -- A relative home is refused above; nothing below reads one.
  let homeOf (k : String) : Option System.FilePath :=
    (homeOf k).filter (·.isAbsolute)
  if req.checkRust then
    -- The Rust toolchain is checked when a selected stage starts Cargo or
    -- runs in the processor tree or a copy of it (where it may start
    -- Cargo), so the tree must be a Cargo workspace; without `Cargo.toml`
    -- the dependency check below would have nothing to resolve.
    if !(← (req.processorRoot / "Cargo.toml").pathExists) then
      problems := problems.push s!"the processor tree {req.processorRoot} has no Cargo.toml, and a selected stage starts Cargo or runs in that tree or a copy of it"
    if let some cargoHome := homeOf "CARGO_HOME" then
      for p in ← cargoHomeConfigs cargoHome do
        problems := problems.push s!"Cargo configuration {p} in CARGO_HOME would change the stages outside their keys; remove or move it"
    for treeRoot in req.cargoTreeRoots do
      for p in ← outerCargoConfigs treeRoot do
        problems := problems.push s!"Cargo configuration {p} above {treeRoot} would change the stages outside their keys; remove or move it"
    for container in req.cargoTreeParents do
      for p in ← containerCargoConfigs container do
        problems := problems.push s!"Cargo configuration {p} in or above {container} would change the stages outside their keys; remove or move it"
    if let some rustupHome := homeOf "RUSTUP_HOME" then
      if ← rustupHome.isDir then
        match ← rustToolchainSpec req.processorRoot with
        | none =>
          problems := problems.push s!"the processor names no Rust toolchain (rust-toolchain.toml), so the run cannot choose the checked toolchain"
        | some (channel, components) =>
          let host ← rustHostTriple
          let binDir := System.FilePath.mk (StageEnv.rustToolchainBin rustupHome.toString channel host)
          if !validToolDirName channel then
            problems := problems.push s!"Rust toolchain channel '{channel}' of the processor's toolchain file is not a toolchain directory name (empty, '.', '..', or containing '/', ':', or a line break)"
          else if let some e ← binDirProblem binDir then
            if e == "missing" then
              problems := problems.push s!"Rust toolchain {channel}-{host} named by the processor's toolchain file is not installed in {rustupHome}"
            else
              problems := problems.push s!"Rust toolchain {channel}-{host}: {e}"
          else if let some e ← toolchainBinProblem rustupHome s!"{channel}-{host}" binDir then
            problems := problems.push s!"Rust toolchain {channel}-{host}: {e}"
          else
            let before := problems.size
            let bins := (["cargo", "rustc"] ++ components.flatMap componentBinaries ++
              req.requiredRustBins).eraseDups
            for bin in bins do
              match ← toolExecutableProblem binDir bin with
              | none => pure ()
              | some "missing" =>
                problems := problems.push s!"Rust toolchain {channel}-{host} lacks {bin} (component of the processor's toolchain file, or needed by a selected stage)"
              | some e =>
                problems := problems.push s!"Rust toolchain {channel}-{host} has {bin}, but {e}"
            for c in components do
              if componentBinaries c |>.isEmpty then
                problems := problems.push s!"Rust component '{c}' of the processor's toolchain file is not one this check knows (clippy, rustfmt)"
            if problems.size == before then
              tools := { tools with rustBin := some binDir.toString }
    if let some cargoHome := homeOf "CARGO_HOME" then
      if ← cargoHome.isDir then
        let lockPath := req.processorRoot / "Cargo.lock"
        if ← lockPath.pathExists then
          let lock ← IO.FS.readFile lockPath
          if (lock.splitOn "source = \"registry+").length > 1 then
            for sub in ["registry/index", "registry/cache"] do
              if !(← (cargoHome / sub).isDir) then
                problems := problems.push s!"Cargo.lock uses registry packages but {cargoHome / sub} is missing (fetch the dependencies before the run)"
          if (lock.splitOn "source = \"git+").length > 1 then
            if !(← (cargoHome / "git" / "db").isDir) then
              problems := problems.push s!"Cargo.lock uses git packages but {cargoHome / "git" / "db"} is missing (fetch the dependencies before the run)"
  if req.checkLean then
    let tcPath := req.formalRoot / "lean-toolchain"
    if !(← tcPath.pathExists) then
      problems := problems.push s!"the formal tree names no Lean toolchain ({tcPath} is missing), so the run cannot choose the checked toolchain"
    else
      let tc := (← IO.FS.readFile tcPath).trimAscii.toString
      if let some elanHome := homeOf "ELAN_HOME" then
        if ← elanHome.isDir then
          let binDir := System.FilePath.mk (StageEnv.leanToolchainBin elanHome.toString tc)
          let tcDir := StageEnv.elanToolchainDir tc
          let before := problems.size
          if !validToolDirName tcDir then
            problems := problems.push s!"Lean toolchain '{tc}' of lean-toolchain does not give a toolchain directory name ('{tcDir}' is empty, '.', '..', or contains '/', ':', or a line break)"
          else
            match ← binDirProblem binDir with
            -- A missing bin is reported below, as the missing `lean`.
            | some "missing" => pure ()
            | some e => problems := problems.push s!"Lean toolchain {tc}: {e}"
            | none =>
              if let some e ← toolchainBinProblem elanHome tcDir binDir then
                problems := problems.push s!"Lean toolchain {tc}: {e}"
          if problems.size == before then
            for bin in ["lean", "lake"] do
              match ← toolExecutableProblem binDir bin with
              | none => pure ()
              | some "missing" =>
                problems := problems.push s!"Lean toolchain {tc} named by lean-toolchain is not installed in {elanHome} (missing {binDir / bin})"
              | some e =>
                problems := problems.push s!"Lean toolchain {tc} has {bin}, but {e}"
          if problems.size == before then
            -- `BENITOITE_LAKE_CMD` may name where `lake` is, but it must be
            -- the checked toolchain's own `lake`: a different one (an elan
            -- proxy, another toolchain) would run unchecked.
            match req.lakeCmd? with
            | some c =>
              if c.isEmpty then
                tools := { tools with leanBin := some binDir.toString }
              else
                let p := System.FilePath.mk c
                -- The real paths are read as results, so a failure is a
                -- problem of the list rather than an exception that stops it.
                -- Only a path with nothing there (or a link to nothing) is
                -- "not the same"; one whose attributes cannot be read for
                -- another reason (a loop of links, a path through a file,
                -- no permission) cannot be checked. The attributes are read
                -- first because a failed `realPath` does not tell these
                -- apart (it reports every failure as a missing file).
                let cannot (what : String) (e : IO.Error) : Except String Bool :=
                  .error s!"BENITOITE_LAKE_CMD {c} cannot be checked ({what}: {e})"
                let same : Except String Bool ← if p.isAbsolute then
                    match ← p.symlinkMetadata.toBaseIO with
                    | .error (.noFileOrDirectory ..) => pure (.ok false)
                    | .error e => pure (cannot "reading its attributes" e)
                    | .ok _ =>
                      match ← p.metadata.toBaseIO with
                      | .error (.noFileOrDirectory ..) => pure (.ok false)
                      | .error e => pure (cannot "reading what it names" e)
                      | .ok _ =>
                        match ← (IO.FS.realPath p).toBaseIO with
                        | .error e => pure (cannot "resolving its real path" e)
                        | .ok a =>
                          match ← (IO.FS.realPath (binDir / "lake")).toBaseIO with
                          | .ok b => pure (.ok (a == b))
                          | .error e => pure (cannot s!"resolving the real path of {binDir / "lake"}" e)
                  else pure (.ok false)
                match same with
                | .ok true => tools := { tools with leanBin := some binDir.toString }
                | .ok false =>
                  problems := problems.push s!"BENITOITE_LAKE_CMD {c} is not the checked Lean toolchain's lake {binDir / "lake"} (unset it, or name that executable by its absolute path)"
                | .error e => problems := problems.push e
            | none => tools := { tools with leanBin := some binDir.toString }
    -- The formal tree has no external Lake package. Such a package is
    -- refused rather than checked: a package directory may hold another
    -- revision than the manifest names, and Lake would then update it.
    let manifestPath := req.formalRoot / "lake-manifest.json"
    if !(← manifestPath.pathExists) then
      problems := problems.push s!"{manifestPath} is missing (Lake would resolve the packages itself)"
    else
      match Json.parse (← IO.FS.readFile manifestPath) with
      | .error e => problems := problems.push s!"cannot read {manifestPath}: {e}"
      | .ok j =>
        match j.getObjValAs? (Array Json) "packages" with
        | .error _ => problems := problems.push s!"{manifestPath} has no 'packages' array"
        | .ok pkgs =>
          for p in pkgs do
            let name := (p.getObjValAs? String "name").toOption.getD ""
            problems := problems.push s!"Lake package '{name}' of lake-manifest.json: the offline check does not verify external Lake packages (Lake could fetch or update it)"
  return (problems, tools)

/-- Refuse, before any stage or export starts, when a toolchain home, a
    toolchain, a component, or a dependency a stage would fetch is missing,
    or when Cargo configuration outside the keys exists; otherwise return
    the `bin` directories of the checked toolchains, which the stages
    start. The Cargo dependencies are resolved last with the checked
    toolchain's `cargo metadata --offline --locked` in the processor tree,
    started like a stage (empty environment, temporary home, the checked
    toolchain leading `PATH`); `--locked` keeps the check from rewriting
    the processor's `Cargo.lock`. -/
def run (req : Request) : IO StageEnv.Tools := do
  let (problems, tools) ← staticProblems req
  if !problems.isEmpty then
    throw (IO.userError s!"tool check refused the run before any stage started:\n  - {String.intercalate "\n  - " problems.toList}")
  if req.checkRust && req.runCargoMetadata then
    let cargo ← IO.ofExcept ((StageEnv.stageCommand tools "cargo").mapError IO.userError)
    let home := req.scratch / "home"
    let tmp := req.scratch / "tmp"
    -- A scratch directory that cannot be removed fails the check (after
    -- the check's own failure, if any, which is kept).
    withRemovedAfter req.scratch do
      IO.FS.createDirAll home
      IO.FS.createDirAll tmp
      let env := StageEnv.stageEnv req.processorRoot.toString req.formalRoot.toString
        tmp.toString (req.scratch / "target").toString home.toString req.parent tools
      let res ← runTimed {
        cmd := cargo, args := #["metadata", "--offline", "--locked", "--format-version", "1"],
        cwd := some req.processorRoot, env := env, clearEnv := true, timeoutSec := some 300 }
      if res.exitCode != 0 then
        throw (IO.userError s!"tool check refused the run before any stage started: the Cargo dependencies do not resolve offline ('cargo metadata --offline --locked' exited {res.exitCode}):\n{res.stderr}")
  return tools

/-- The version lines of the checked toolchains, recorded in the audit
    provenance of a run's results (never in a key). An empty value means
    the run did not check that toolchain, so no version was taken. -/
structure ToolVersions where
  lean : String := ""
  rustc : String := ""
  deriving Inhabited, Repr, BEq

/-- The executables of the Rust toolchain a cargo subcommand of a stage
    starts besides `cargo` and `rustc`. -/
def cargoSubcommandBins (args : Array String) : List String :=
  match args[0]? with
  | some "clippy" => ["cargo-clippy", "clippy-driver"]
  | some "fmt" => ["cargo-fmt", "rustfmt"]
  | _ => []

/-- Take the version lines of the toolchains `tools` names, once per run,
    by starting the checked executables (`rustc --version`,
    `lean --version`) by their absolute paths, like a stage (empty
    environment, temporary home, the checked toolchains leading `PATH`).
    A toolchain the run did not check is not started and its version is
    left empty. A checked toolchain whose version cannot be read refuses
    the run, so an audit record never holds a silently empty version for a
    toolchain that ran. -/
def toolVersions (req : Request) (tools : StageEnv.Tools) : IO ToolVersions := do
  let home := req.scratch / "home"
  let tmp := req.scratch / "tmp"
  withRemovedAfter req.scratch do
    IO.FS.createDirAll home
    IO.FS.createDirAll tmp
    let env := StageEnv.stageEnv req.processorRoot.toString req.formalRoot.toString
      tmp.toString (req.scratch / "target").toString home.toString req.parent tools
    let versionOf (bin : Option String) (name : String) : IO String := do
      match bin with
      | none => pure ""
      | some b =>
        let exe := System.FilePath.mk b / name
        let res ← runTimed {
          cmd := exe.toString, args := #["--version"], cwd := some tmp,
          env := env, clearEnv := true, timeoutSec := some 60 }
        if res.exitCode != 0 then
          throw (IO.userError s!"tool check refused the run before any stage started: '{exe} --version' exited {res.exitCode}:\n{res.stderr}")
        let line := ((res.stdout.splitOn "\n").headD "").trimAscii.toString
        if line.isEmpty then
          throw (IO.userError s!"tool check refused the run before any stage started: '{exe} --version' printed no version")
        pure line
    let lean ← versionOf tools.leanBin "lean"
    let rustc ← versionOf tools.rustBin "rustc"
    return { lean, rustc }

/-- The check before a command starts `lake` itself (`prepare` and
    `attest-self` without a store receipt): the Lean toolchain only, with
    the parent's `BENITOITE_LAKE_ARGS` refused and `BENITOITE_LAKE_CMD`
    checked. Returns the checked toolchain's own `lake`. -/
def checkedLake (processorRoot formalRoot : System.FilePath) : IO String := do
  LakeArgs.refuseParentLakeArgs
  let tools ← run {
    processorRoot := processorRoot, formalRoot := formalRoot,
    checkRust := false, checkLean := true, runCargoMetadata := false,
    scratch := formalRoot / ".lake" / "tmp" / "tool-precheck-unused",
    parent := ← StageEnv.readParentEnv,
    lakeCmd? := ← IO.getEnv "BENITOITE_LAKE_CMD" }
  IO.ofExcept ((StageEnv.lakeCommand tools).mapError IO.userError)

/-- `lake build --no-build formalPlan` in the formal tree, for the
    self-check of `prepare` and `attest-self` without a store receipt:
    `checkedLake` first, then the checked toolchain's own `lake` started
    like a stage (empty environment, a temporary home and directory under
    the formal tree's `.lake/tmp`, removed afterwards, the checked Lean
    toolchain leading `PATH`), so the parent's Lean and Lake variables do
    not reach it. -/
def checkedSelfBuild (processorRoot formalRoot : System.FilePath) : IO CmdResult := do
  let lakeCmd ← checkedLake processorRoot formalRoot
  let nonce ← IO.monoNanosNow
  let scratch := formalRoot / ".lake" / "tmp" / s!"self-check-{nonce}"
  let home := scratch / "home"
  let tmp := scratch / "tmp"
  withRemovedAfter scratch do
    IO.FS.createDirAll home
    IO.FS.createDirAll tmp
    let leanBin := (System.FilePath.mk lakeCmd).parent.map (·.toString)
    let env := StageEnv.stageEnv processorRoot.toString formalRoot.toString
      tmp.toString (scratch / "target").toString home.toString (← StageEnv.readParentEnv)
      { leanBin := leanBin }
    runTimed {
      cmd := lakeCmd, args := #["build", "--no-build", "formalPlan"],
      cwd := some formalRoot, env := env, clearEnv := true, timeoutSec := some 600 }

end FormalPlan.ToolPrecheck
