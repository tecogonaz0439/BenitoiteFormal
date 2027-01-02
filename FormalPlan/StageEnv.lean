/-
The environment of every process the tool starts for a stage or a bundle
export: the fixed variables, the stage's own temporary directory and empty
home, and the allowlisted variables copied from the parent.

This module is deliberately tiny and imports nothing of the tool. Both
`FormalPlan.ResultEval` (whose closure enters every stage's task key) and
`FormalPlan.ExportRun` (whose closure enters every export stage's
freshness key) import it, so changing a rule here invalidates every stage
result and every bundle, while changing the other evaluation rules of
`ResultEval` does not change an export key.

The rules that choose the toolchain executables a stage starts are here
too: a run checks the toolchains named by the processor's toolchain file
and the formal tree's `lean-toolchain` before it starts
(`FormalPlan.ToolPrecheck`), and a stage then starts the executables of
exactly those toolchains (their `bin` directories lead `PATH`, `cargo` is
the checked toolchain's own `cargo`, and `$LAKE` the checked toolchain's
own `lake`), never a rustup or elan proxy that could install a missing
toolchain. The directories themselves are the machine's own and stay out
of every key.
-/

namespace FormalPlan.StageEnv

/-- The fixed environment of every stage process: the two repository roots,
    the stage's temporary directory, the Cargo target directory for the
    stage, disabled Cargo incrementality, and Cargo's offline mode (a stage
    never fetches from the network; the toolchains and the dependencies are
    prepared before a run and checked by `FormalPlan.ToolPrecheck`). Values
    are paths supplied by the caller; the names and the fixed
    `CARGO_INCREMENTAL=0` and `CARGO_NET_OFFLINE=true` are the convention
    decided here. -/
def fixedEnv (processorRoot formalRoot tmpDir cargoTargetDir : String) :
    Array (String × Option String) := #[
  ("BENITOITE_REPO", some processorRoot),
  ("BENITOITE_FORMAL_REPO", some formalRoot),
  ("BENITOITE_FORMAL_TMP", some tmpDir),
  ("CARGO_TARGET_DIR", some cargoTargetDir),
  ("CARGO_INCREMENTAL", some "0"),
  ("CARGO_NET_OFFLINE", some "true")
]

/-- The variables of the user's login session that `systemd-run --user`
    needs to reach the user's service manager. A stage that itself runs
    the tool's memory-limited path on Linux (the `policy-selftest` stage
    runs `formalPlan self-test`, whose suites start tasks with a memory
    limit) starts `systemd-run --user` from the stage environment, which
    fails without them (`FormalCore.Sys.ProcessMonitor.runManaged`). They
    are inherited like the other names of `inheritedEnvNames`: they pass
    only when the parent has them, so a parent without a session (macOS,
    or a Linux shell outside a login session) composes the same
    environment as before, and their values stay out of every key. -/
def sessionEnvNames : List String := ["XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"]

/-- Variables a stage process receives from the parent's environment when
    the parent has them (by name only; the values are the machine's own and
    stay out of every key). `CARGO_HOME`, `RUSTUP_HOME`, and `ELAN_HOME`
    fall back to the parent's `HOME` (`toolHomes`); the user session's
    variables (`sessionEnvNames`) come last; nothing else of the
    parent's environment reaches a stage (no `RUSTFLAGS`,
    `CARGO_ENCODED_RUSTFLAGS`, `RUST_TEST_THREADS`, or further `BENITOITE_*`). -/
def inheritedEnvNames : List String :=
  ["PATH", "CARGO_HOME", "RUSTUP_HOME", "ELAN_HOME", "SDKROOT", "DEVELOPER_DIR"] ++ sessionEnvNames

/-- The parent variables `stageEnv` reads: the inherited names and `HOME`
    (only to locate the toolchain homes). -/
def parentEnvReads : List String := inheritedEnvNames ++ ["HOME"]

/-- The three toolchain homes and the directory under `HOME` where the
    toolchain installers put each one when the variable is unset. -/
def toolHomeDefaults : List (String × String) :=
  [("CARGO_HOME", ".cargo"), ("RUSTUP_HOME", ".rustup"), ("ELAN_HOME", ".elan")]

/-- The value of `k` in `parent`; an empty value counts as missing. -/
def lookParent (parent : List (String × String)) (k : String) : Option String :=
  match parent.find? (·.1 == k) with
  | some (_, v) => if v.isEmpty then none else some v
  | none => none

/-- The three toolchain homes a stage uses, as `(name, directory)`: the
    parent's value, else the default directory under the parent's `HOME`.
    A home that neither gives is left out. -/
def toolHomes (parent : List (String × String)) : List (String × String) :=
  toolHomeDefaults.filterMap fun (k, sub) =>
    match lookParent parent k, lookParent parent "HOME" with
    | some v, _ => some (k, v)
    | none, some home => some (k, s!"{home}/{sub}")
    | none, none => none

/-- The `bin` directories of the toolchains a run checked before it
    started; a stage starts these executables (see the module header).
    `none` when the run did not check that toolchain. -/
structure Tools where
  rustBin : Option String := none
  leanBin : Option String := none
  deriving Inhabited, Repr, BEq

/-- The `bin` directory rustup gives the toolchain `channel` for `host`. -/
def rustToolchainBin (rustupHome channel host : String) : String :=
  s!"{rustupHome}/toolchains/{channel}-{host}/bin"

/-- The directory name elan gives a toolchain (`leanprover/lean4:v4.34.1`
    becomes `leanprover--lean4---v4.34.1`). -/
def elanToolchainDir (toolchain : String) : String :=
  (toolchain.replace "/" "--").replace ":" "---"

/-- The `bin` directory elan gives the toolchain `toolchain`. -/
def leanToolchainBin (elanHome toolchain : String) : String :=
  s!"{elanHome}/toolchains/{elanToolchainDir toolchain}/bin"

/-- The executable that starts a stage command: `cargo` is the checked Rust
    toolchain's own `cargo`; other commands are unchanged (`$LAKE` is
    expanded to `lakeCommand`). A `cargo` command without a checked Rust
    toolchain is refused rather than looked up on `PATH`. -/
def stageCommand (tools : Tools) (cmd : String) : Except String String :=
  if cmd == "cargo" then
    match tools.rustBin with
    | some b => .ok s!"{b}/cargo"
    | none => .error "a cargo command needs the checked Rust toolchain, and this run checked none"
  else .ok cmd

/-- The `lake` that `$LAKE` names: the checked Lean toolchain's own. -/
def lakeCommand (tools : Tools) : Except String String :=
  match tools.leanBin with
  | some b => .ok s!"{b}/lake"
  | none => .error "a $LAKE command needs the checked Lean toolchain, and this run checked none"

/-- A stage's `PATH`: the checked toolchains' `bin` directories (Rust
    first), then the parent's `PATH`. -/
def stagePath (tools : Tools) (parentPath : Option String) : Option String :=
  let bins := tools.rustBin.toList ++ tools.leanBin.toList
  match bins, parentPath with
  | [], p => p
  | bs, some p => some (String.intercalate ":" (bs ++ [p]))
  | bs, none => some (String.intercalate ":" bs)

/-- The whole environment of a stage process, which starts from an empty
    environment: `fixedEnv` (with the stage's own temporary directory as
    `BENITOITE_FORMAL_TMP`), the same directory as `TMPDIR`, `TMP`, and
    `TEMP`, the stage's empty directory as `HOME`, the fixed `LANG=C.UTF-8`
    and `TZ=UTC`, and the `inheritedEnvNames` the parent has (`parent`
    lists the parent's values for `parentEnvReads`), with the toolchain
    homes resolved by `toolHomes` and `PATH` led by the checked toolchains
    (`stagePath`). -/
def stageEnv (processorRoot formalRoot tmpDir cargoTargetDir homeDir : String)
    (parent : List (String × String)) (tools : Tools := {}) :
    Array (String × Option String) := Id.run do
  let mut env := fixedEnv processorRoot formalRoot tmpDir cargoTargetDir ++ #[
    ("TMPDIR", some tmpDir), ("TMP", some tmpDir), ("TEMP", some tmpDir),
    ("HOME", some homeDir),
    ("LANG", some "C.UTF-8"),
    ("TZ", some "UTC")
  ]
  let homes := toolHomes parent
  for k in inheritedEnvNames do
    let v? := match lookParent parent k, homes.find? (·.1 == k) with
      | some v, _ => some v
      | none, some (_, v) => some v
      | none, none => none
    let v? := if k == "PATH" then stagePath tools v? else v?
    if let some v := v? then
      env := env.push (k, some v)
  return env

/-- Read the parent's values of `parentEnvReads` from this process's
    environment. -/
def readParentEnv : IO (List (String × String)) := do
  let mut parent : List (String × String) := []
  for k in parentEnvReads do
    if let some v ← IO.getEnv k then
      parent := parent ++ [(k, v)]
  return parent

end FormalPlan.StageEnv
