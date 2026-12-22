/-
Checks made before any stage or bundle export starts, so that a run never
fetches from the network and never reads build settings outside its keys.

A stage starts from an empty environment (`FormalPlan.StageEnv`) and is
given the parent's toolchain homes (`CARGO_HOME`, `RUSTUP_HOME`,
`ELAN_HOME`). rustup, elan, and Cargo install or download what is missing
from those homes on first use: a missing toolchain named by the
processor's `rust-toolchain.toml` or the formal tree's `lean-toolchain`, a
missing toolchain component, or a missing dependency source. Cargo's
offline mode (`--offline` and `CARGO_NET_OFFLINE=true`) stops only Cargo's
own downloads, so the toolchains are checked here, before the first stage,
and a run refuses with a message naming what is missing instead of
installing it.

Cargo also reads configuration that no key covers: `config` and
`config.toml` in `CARGO_HOME`, and `.cargo/config` and `.cargo/config.toml`
in every directory above the working directory. The configuration inside
the processor tree is part of the Rust workspace closure; any outside the
tree is refused here.

Nothing here decides a stage's result, so this module is in no key.
-/
import Lean.Data.Json
import FormalCore.Sys.ProcessExec
import FormalPlan.StageEnv

namespace FormalPlan.ToolPrecheck
open Lean
open FormalCore.Sys.Process

/-- What to check before a run or a bundle export. -/
structure Request where
  processorRoot : System.FilePath
  formalRoot : System.FilePath
  /-- Roots of the trees in which Cargo runs (the processor tree and the
      directory holding isolated copies of it); the directories above each
      must hold no Cargo configuration. -/
  cargoTreeRoots : List System.FilePath := []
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

/-- The directories strictly above `root`, nearest first. -/
partial def ancestorsOf (root : System.FilePath) : List System.FilePath :=
  match root.parent with
  | some p => if p == root then [] else p :: ancestorsOf p
  | none => []

/-- Cargo configuration files in the directories above `treeRoot`. -/
def outerCargoConfigs (treeRoot : System.FilePath) : IO (Array System.FilePath) := do
  let root ← if ← treeRoot.pathExists then IO.FS.realPath treeRoot else pure treeRoot
  let mut found : Array System.FilePath := #[]
  for d in ancestorsOf root do
    for name in ["config", "config.toml"] do
      let p := d / ".cargo" / name
      if ← p.pathExists then
        found := found.push p
  return found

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

/-- The strings of a `key = ["a", "b"]` line of a TOML file, if any. -/
private def tomlStringList (line key : String) : Option (List String) :=
  let t := line.trimAscii.toString
  if t.startsWith key then
    let rest := (t.drop key.length).trimAscii.toString
    if rest.startsWith "=" then
      let v := (rest.drop 1).trimAscii.toString
      if v.startsWith "[" && v.endsWith "]" then
        let inner := ((v.drop 1).take (v.length - 2)).toString
        some ((inner.splitOn ",").filterMap fun s =>
          let s := s.trimAscii.toString
          if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then
            some ((s.drop 1).take (s.length - 2)).toString
          else none)
      else none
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
      components := cs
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

/-- The directory name elan gives a toolchain (`leanprover/lean4:v4.34.1`
    becomes `leanprover--lean4---v4.34.1`). -/
def elanToolchainDir (toolchain : String) : String :=
  (toolchain.replace "/" "--").replace ":" "---"

/-- Problems found without starting any command, in a fixed order. -/
def staticProblems (req : Request) : IO (Array String) := do
  let mut problems : Array String := #[]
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
      if !(← d.isDir) then
        problems := problems.push s!"{k} {d} is not an existing directory (prepare the toolchains before the run)"
  if req.checkRust then
    if let some cargoHome := homeOf "CARGO_HOME" then
      for p in ← cargoHomeConfigs cargoHome do
        problems := problems.push s!"Cargo configuration {p} in CARGO_HOME would change the stages outside their keys; remove or move it"
    for treeRoot in req.cargoTreeRoots do
      for p in ← outerCargoConfigs treeRoot do
        problems := problems.push s!"Cargo configuration {p} above {treeRoot} would change the stages outside their keys; remove or move it"
    if let some rustupHome := homeOf "RUSTUP_HOME" then
      if ← rustupHome.isDir then
        if let some (channel, components) ← rustToolchainSpec req.processorRoot then
          let host ← rustHostTriple
          let tcDir := rustupHome / "toolchains" / s!"{channel}-{host}"
          if !(← tcDir.isDir) then
            problems := problems.push s!"Rust toolchain {channel}-{host} named by the processor's toolchain file is not installed in {rustupHome}"
          else
            for bin in ["cargo", "rustc"] ++ components.flatMap componentBinaries do
              if !(← (tcDir / "bin" / bin).pathExists) then
                problems := problems.push s!"Rust toolchain {channel}-{host} lacks {bin} (component of the processor's toolchain file)"
            for c in components do
              if componentBinaries c |>.isEmpty then
                problems := problems.push s!"Rust component '{c}' of the processor's toolchain file is not one this check knows (clippy, rustfmt)"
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
    if ← tcPath.pathExists then
      let tc := (← IO.FS.readFile tcPath).trimAscii.toString
      if let some elanHome := homeOf "ELAN_HOME" then
        if ← elanHome.isDir then
          let dir := elanHome / "toolchains" / elanToolchainDir tc
          for bin in ["lean", "lake"] do
            if !(← (dir / "bin" / bin).pathExists) then
              problems := problems.push s!"Lean toolchain {tc} named by lean-toolchain is not installed in {elanHome} (missing {dir / "bin" / bin})"
    let manifestPath := req.formalRoot / "lake-manifest.json"
    if ← manifestPath.pathExists then
      match Json.parse (← IO.FS.readFile manifestPath) with
      | .error e => problems := problems.push s!"cannot read {manifestPath}: {e}"
      | .ok j =>
        let pkgDir := (j.getObjValAs? String "packagesDir").toOption.getD ".lake/packages"
        let pkgs := (j.getObjValAs? (Array Json) "packages").toOption.getD #[]
        for p in pkgs do
          let name := (p.getObjValAs? String "name").toOption.getD ""
          if name.isEmpty || !(← (req.formalRoot / pkgDir / name).isDir) then
            problems := problems.push s!"Lake package '{name}' of lake-manifest.json is not in {pkgDir} (Lake would fetch it)"
  return problems

/-- Refuse, before any stage or export starts, when a toolchain home, a
    toolchain, a component, or a dependency a stage would fetch is missing,
    or when Cargo configuration outside the keys exists. The Cargo
    dependencies are resolved last with `cargo metadata --offline --locked`
    in the processor tree, started like a stage (empty environment,
    temporary home); `--locked` keeps the check from rewriting the
    processor's `Cargo.lock`. -/
def run (req : Request) : IO Unit := do
  let problems ← staticProblems req
  if !problems.isEmpty then
    throw (IO.userError s!"tool check refused the run before any stage started:\n  - {String.intercalate "\n  - " problems.toList}")
  if req.checkRust && req.runCargoMetadata && (← (req.processorRoot / "Cargo.toml").pathExists) then
    let home := req.scratch / "home"
    let tmp := req.scratch / "tmp"
    IO.FS.createDirAll home
    IO.FS.createDirAll tmp
    try
      let env := StageEnv.stageEnv req.processorRoot.toString req.formalRoot.toString
        tmp.toString (req.scratch / "target").toString home.toString req.parent
      let res ← runTimed {
        cmd := "cargo", args := #["metadata", "--offline", "--locked", "--format-version", "1"],
        cwd := some req.processorRoot, env := env, clearEnv := true, timeoutSec := some 300 }
      if res.exitCode != 0 then
        throw (IO.userError s!"tool check refused the run before any stage started: the Cargo dependencies do not resolve offline ('cargo metadata --offline --locked' exited {res.exitCode}):\n{res.stderr}")
    finally
      let _ ← IO.Process.output { cmd := "rm", args := #["-rf", req.scratch.toString] }

end FormalPlan.ToolPrecheck
