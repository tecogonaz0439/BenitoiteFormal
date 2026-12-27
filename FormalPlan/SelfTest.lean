/-
Comprehensive self-test suite for `formalPlan` (`FormalCore` + `FormalPlan`).
Verifies:
1. Pure Lean 4 SHA-256 against NIST FIPS 180-4 vectors.
2. Strict JSON duplicate-key rejection & canonical JSON determinism.
3. Streaming JSON array scanner (including multi-MB input & sharded `interval-source-index`).
4. Lean `import` closure (multi-module imports, `include_str`, elaborator `IO.FS.readFile`)
   and full Rust workspace closure (`Cargo.toml` workspace members).
5. Content-Addressed Store (CAS) positive & negative cache guarantees, isolated input copies,
   pre-run input tamper detection, machine-local build attestation & stale binary rejection,
   bundle-to-processor source closure binding, missing declared input rejection,
   `--final` rejecting `fast` plans & session-based `--fresh` tracking,
   disabled `dispatch`, forged `importStore` rejection, and a `--fresh`
   execution's agreement (verdict and counts) with the passing entry stored
   under its task key.
6. Axiom audit negative cases.
7. `checkActions` ticket lifecycle (1 positive + 4 negative cases).
8. `surface-all` sharding: single-row isolation + top-level header mutation invalidation
   + `ProofConfig`-derived CLI args.
9. `gen-catalog` end-to-end + duplicate/order validation.
10. Repository-path redaction with prefix-related roots.
11. Semantic task-key partition (monitor/catalog edits do not invalidate
    unrelated stage keys; result-deciding edits invalidate exactly the
    stages that run them), `formalSuite` routing vs. catalog-root
    agreement, export-stage freshness keys (execution-side edits
    invalidate, monitor/catalog edits do not), duplicate tool-name
    rejection, local freshness rejection, and `cas-invalidate`.
12. Short-lived process measurement (kernel peak for commands that finish
    before the first sample, post-exit spike detection, grandchild sweep,
    byte-exact streams, fail-closed spawn errors, broken-`ps` synthesis
    (unparseable/rootless/empty/throwing samples), SIGPIPE disposition
    reset, environment-variable matching by name and child `PATH`
    lookup, no leaked parent fds in a managed child, a deadline bound
    on a blocked stdin transfer, and the Linux cgroup scope path —
    within-limit, OOM, and unmeasured — when on Linux, with the pure
    cgroup verdict exercised everywhere).
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalCore.Repo.ImportClosure
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalCore.Sys.ProcessMonitor
import FormalCore.Surface.IndependentBatch
import FormalCore.Surface.ExpectationScope
import FormalPlan.InputSlice
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Catalog
import FormalPlan.Prepare
import FormalPlan.Runner
import FormalPlan.Queue
import FormalPlan.Finalize
import FormalPlan.Checks
import FormalPlan.InputMutation
import FormalPlan.Generators
import FormalPlan.ExportRun
import FormalPlan.StageEnv
import FormalPlan.LakeArgs
import FormalPlan.ToolPrecheck

namespace FormalPlan.SelfTest
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalCore.Repo.ImportClosure
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalCore.Sys.ProcessMonitor
open FormalCore.Surface.IndependentBatch
open FormalPlan.Types
open FormalPlan.Cas
open FormalPlan.Finalize
open FormalPlan.Checks

private def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[self-test] {label}: expected {repr expected}, got {repr actual}")

private def assertThrows (label : String) (needle : String) (act : IO α) : IO Unit := do
  let mut caught : Option String := none
  try
    let _ ← act
  catch e =>
    caught := some (toString e)
  match caught with
  | none => throw (IO.userError s!"[self-test] {label}: expected error containing '{needle}', but succeeded")
  | some msg =>
    if !needle.isEmpty && (msg.splitOn needle).length < 2 then
      throw (IO.userError s!"[self-test] {label}: expected '{needle}' in error '{msg}'")

private def testSha256 : IO Unit := do
  assertEq "sha256 empty" (hashString "")
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  assertEq "sha256 abc" (hashString "abc")
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  assertEq "sha256 448-bit" (hashString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  assertEq "sha256 896-bit" (hashString "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

private def testStrictJson : IO Unit := do
  match parseStrict "{\"a\":1,\"a\":2}" with
  | .ok _ => throw (IO.userError "strict JSON failed to reject duplicate key")
  | .error _ => pure ()
  let j1 ← IO.ofExcept (parseStrict "{\"b\":1,\"a\":{\"y\":true,\"x\":[3,2,1]}}")
  let j2 ← IO.ofExcept (parseStrict "{\"a\":{\"x\":[3,2,1],\"y\":true},\"b\":1}")
  assertEq "canonical json determinism" (canonical j1) (canonical j2)
  assertEq "canonical sha256 determinism" (canonicalSha256 j1) (canonicalSha256 j2)

private def testStreamingJson (tmpRoot : System.FilePath) : IO Unit := do
  let dir := tmpRoot / "stream"
  IO.FS.createDirAll dir
  let pad := String.ofList (List.replicate 4000 'a')
  let makeShard (name : String) (baseIdx count : Nat) : IO Unit := do
    let mut elems : Array String := Array.mkEmpty count
    for i in [:count] do
      elems := elems.push s!"\{\"id\":{baseIdx + i},\"text\":\"{pad}\"}"
    let body := "{\"version\":3,\"inputs\":[" ++ String.intercalate "," elems.toList ++ "],\"tail\":true}\n"
    IO.FS.writeFile (dir / name) body
  makeShard "shard0.json" 0 300
  makeShard "shard1.json" 300 300
  let idxJson := Json.mkObj [
    ("kind", toJson "interval-source-index"),
    ("version", toJson (1 : Nat)),
    ("sources", toJson #["shard0.json", "shard1.json"])
  ]
  writePretty (dir / "index.json") idxJson
  let countRef ← IO.mkRef (0 : Nat)
  let sumRef ← IO.mkRef (0 : Nat)
  let hdr ← streamInputs (dir / "index.json") "inputs" fun idx elem => do
    let idVal ← IO.ofExcept (reqNat elem "id" "stream elem")
    if idVal != idx then
      throw (IO.userError s!"stream index mismatch: {idVal} != {idx}")
    countRef.modify (· + 1)
    sumRef.modify (· + idVal)
  assertEq "stream total count" (← countRef.get) 600
  assertEq "stream id sum" (← sumRef.get) (599 * 600 / 2)
  assertEq "stream header version" ((hdr.get? "version").map Json.compress) (some "3")
  IO.FS.writeFile (dir / "bad.json") "{\"inputs\":[{\"k\":1,\"k\":2}]}\n"
  assertThrows "duplicate key inside streamed element" ""
    (streamInputs (dir / "bad.json") "inputs" fun _ _ => pure ())

private def testImportAndWorkspaceClosures (tmpRoot : System.FilePath) : IO Unit := do
  -- 1. Lean closure: multi-module import, include_str & IO.FS.readFile embedded data
  let fakeFormal := tmpRoot / "fake-formal"
  IO.FS.createDirAll (fakeFormal / "Mod" / "data")
  IO.FS.writeFile (fakeFormal / "lean-toolchain") "leanprover/lean4:v4.34.1\n"
  IO.FS.writeFile (fakeFormal / "lakefile.lean") "name = \"test\"\n"
  IO.FS.writeFile (fakeFormal / "lake-manifest.json") "{}\n"
  IO.FS.writeFile (fakeFormal / "Mod" / "Root.lean") "import Mod.DepA Mod.DepB\ndef r := 1\n"
  IO.FS.writeFile (fakeFormal / "Mod" / "DepA.lean") "def a := include_str \"data/certs.json\"\n"
  IO.FS.writeFile (fakeFormal / "Mod" / "DepB.lean") "local elab \"embedCat\" : term => do\n let _ ← IO.FS.readFile (dir / \"data\" / \"catalog.json\")\n"
  IO.FS.writeFile (fakeFormal / "Mod" / "data" / "certs.json") "{\"c\":1}\n"
  IO.FS.writeFile (fakeFormal / "Mod" / "data" / "catalog.json") "{\"k\":1}\n"
  IO.FS.writeFile (fakeFormal / "Mod" / "Unrelated.lean") "def u := 3\n"
  IO.FS.writeFile (fakeFormal / "README.md") "hello\n"
  let (h0, fps0) ← leanSourceClosure fakeFormal ["Mod.Root"]
  assertEq "closure file count (3 cfg + 3 lean + 2 embedded)" fps0.size 8
  -- Repository-path redaction replaces the longer of two prefix-related roots first,
  -- in either direction, so the shorter root cannot partially redact the longer one.
  assertEq "redaction with prefix roots (formal longer)"
    (redactRepositoryPaths (System.FilePath.mk "/repo/formal") (System.FilePath.mk "/repo")
      "in /repo/formal/x and /repo/y")
    "in <formal>/x and <wt>/y"
  assertEq "redaction with prefix roots (processor longer)"
    (redactRepositoryPaths (System.FilePath.mk "/repo") (System.FilePath.mk "/repo/formal-proc")
      "in /repo/formal-proc/x and /repo/y")
    "in <wt>/x and <formal>/y"
  -- Positive: unrelated .lean and README.md do NOT change closure digest
  IO.FS.writeFile (fakeFormal / "Mod" / "Unrelated.lean") "def u := 999\n"
  IO.FS.writeFile (fakeFormal / "README.md") "changed docs\n"
  let (h1, _) ← leanSourceClosure fakeFormal ["Mod.Root"]
  assertEq "unrelated edits do not change Lean closure" h1 h0
  -- Negative: changing multi-imported DepB.lean changes closure
  IO.FS.writeFile (fakeFormal / "Mod" / "DepB.lean") "local elab \"embedCat\" : term => do\n let _ ← IO.FS.readFile (dir / \"data\" / \"catalog.json\") -- edited\n"
  let (h2, _) ← leanSourceClosure fakeFormal ["Mod.Root"]
  if h2 == h0 then throw (IO.userError "changing multi-imported DepB.lean did not invalidate closure")
  -- Negative: changing include_str embedded file changes closure
  IO.FS.writeFile (fakeFormal / "Mod" / "data" / "certs.json") "{\"c\":2}\n"
  let (h3, _) ← leanSourceClosure fakeFormal ["Mod.Root"]
  if h3 == h2 then throw (IO.userError "changing include_str data/certs.json did not invalidate closure")
  -- Negative: changing IO.FS.readFile embedded file changes closure
  IO.FS.writeFile (fakeFormal / "Mod" / "data" / "catalog.json") "{\"k\":2}\n"
  let (h4, _) ← leanSourceClosure fakeFormal ["Mod.Root"]
  if h4 == h3 then throw (IO.userError "changing IO.FS.readFile data/catalog.json did not invalidate closure")
  -- 1b. `leanFileClosure` traces imports starting from an audit `.lean` file directly
  IO.FS.createDirAll (fakeFormal / "tests")
  IO.FS.writeFile (fakeFormal / "tests" / "AuditDemo.lean") "import Mod.Root\n#print axioms r\n"
  let (af0, _) ← leanFileClosure fakeFormal ["tests/AuditDemo.lean"]
  IO.FS.writeFile (fakeFormal / "Mod" / "data" / "catalog.json") "{\"k\":3}\n"
  let (af1, _) ← leanFileClosure fakeFormal ["tests/AuditDemo.lean"]
  if af1 == af0 then throw (IO.userError "mutating transitive embedded data did not invalidate leanFileClosure")
  -- 1c. unparseable compile-time include_str, IO.FS.readFile, and unallowlisted IO.Process MUST fail loudly
  IO.FS.writeFile (fakeFormal / "Mod" / "BadInc.lean") "def x := include_str dynamicPath\n"
  assertThrows "unparseable non-literal include_str rejected" "unparseable non-literal include_str"
    (leanSourceClosure fakeFormal ["Mod.BadInc"])
  IO.FS.writeFile (fakeFormal / "Mod" / "BadRead.lean") "local elab \"bad\" : term => do\n let _ ← IO.FS.readFile someVar\n"
  assertThrows "unparseable compile-time IO.FS.readFile rejected" "unparseable compile-time IO.FS.readFile"
    (leanSourceClosure fakeFormal ["Mod.BadRead"])
  IO.FS.writeFile (fakeFormal / "Mod" / "BadProc.lean") "local elab \"badp\" : term => do\n let _ ← IO.Process.run { cmd := \"date\" }\n"
  assertThrows "unallowlisted compile-time IO.Process rejected" "unallowlisted compile-time IO.Process"
    (leanSourceClosure fakeFormal ["Mod.BadProc"])
  -- 1d. strict call-shape+count allowlist & broader metaprogramming/IO markers
  IO.FS.writeFile (fakeFormal / "Mod" / "BadElabRules.lean")
    "elab_rules : term\n | `(foo) => do let _ ← IO.FS.lines \"x\"\n"
  assertThrows "elab_rules + IO.FS.lines rejected" "unparseable compile-time IO.FS.lines"
    (leanSourceClosure fakeFormal ["Mod.BadElabRules"])
  IO.FS.writeFile (fakeFormal / "Mod" / "BadBuiltinInit.lean")
    "builtin_initialize x : Nat ← do let _ ← IO.FS.Handle.mk \"x\" .read; return 0\n"
  assertThrows "builtin_initialize + IO.FS.Handle.mk rejected" "unparseable compile-time IO.FS.Handle.mk"
    (leanSourceClosure fakeFormal ["Mod.BadBuiltinInit"])
  IO.FS.writeFile (fakeFormal / "Mod" / "BadOpenFs.lean")
    "open IO.FS\n#eval show IO Unit from do let _ ← readFile \"secret.txt\"\n"
  assertThrows "open IO.FS + unqualified readFile rejected" "unparseable compile-time readFile"
    (leanSourceClosure fakeFormal ["Mod.BadOpenFs"])
  -- moving an IO.FS.readFile outside the BENITOITE_MEASURE_FIXTURE guarded branch MUST fail loudly!
  let certEscaped :=
    "#eval show IO Unit from do\n" ++
    " let _ ← IO.FS.readFile (root / \"escaped\")\n" ++
    " let directory ← IO.getEnv \"BENITOITE_MEASURE_FIXTURE\"\n" ++
    " if let some root := directory then\n" ++
    " let _ ← IO.FS.readFile (root / \"b\")\n" ++
    " let _ ← IO.FS.readFile (root / \"c\")\n"
  assertThrows "readFile moved outside BENITOITE_MEASURE_FIXTURE guard rejected" "outside guarded branch"
    (IO.ofExcept (parseEmbeddedDataPaths "tests/CertificateScan.lean" certEscaped))
  -- local variable named `lines` after `open IO.FS` must NOT trigger false positive!
  let openFsLocalLines :=
    "open IO.FS\n#eval show IO Unit from do\n let lines := [\"a\", \"b\"]\n IO.println lines.length\n"
  let _ ← IO.ofExcept (parseEmbeddedDataPaths "Mod/OkOpenFs.lean" openFsLocalLines)
  -- negative: adding a 4th readFile to allowlisted `tests/CertificateScan.lean` MUST fail loudly!
  let cert4 :=
    "#eval show IO Unit from do\n" ++
    " let d ← IO.getEnv \"BENITOITE_MEASURE_FIXTURE\"\n" ++
    " let _ ← IO.FS.readFile (root / \"a\")\n" ++
    " let _ ← IO.FS.readFile (root / \"b\")\n" ++
    " let _ ← IO.FS.readFile (root / \"c\")\n" ++
    " let _ ← IO.FS.readFile (root / \"d\")\n"
  assertThrows "4th readFile in CertificateScan.lean rejected" "expected exactly 3"
    (IO.ofExcept (parseEmbeddedDataPaths "tests/CertificateScan.lean" cert4))
  -- negative: adding a 2nd IO.Process.run to allowlisted `Benitoite/Exchange/StandardSource.lean` MUST fail!
  let std2 :=
    "local elab \"x\" : term => do\n" ++
    " let _ ← IO.Process.run {cmd := \"sha256sum\"} none\n" ++
    " let _ ← IO.Process.run {cmd := \"date\"} none\n"
  assertThrows "2nd IO.Process.run in StandardSource.lean rejected" "expected exactly 1"
    (IO.ofExcept (parseEmbeddedDataPaths "Benitoite/Exchange/StandardSource.lean" std2))
  -- 2. Rust workspace closure (`.cargo/**` + `include_str!` outside members + `concat!(env!("CARGO_MANIFEST_DIR"), ...)`)
  let fakeProc := tmpRoot / "fake-proc"
  IO.FS.createDirAll (fakeProc / ".cargo")
  IO.FS.createDirAll (fakeProc / "crates" / "crate-a" / "src")
  IO.FS.createDirAll (fakeProc / "crates" / "crate-b" / "src")
  IO.FS.writeFile (fakeProc / "Cargo.toml") "[workspace]\nmembers = [\n \"crates/crate-a\",\n \"crates/crate-b\",\n]\n"
  IO.FS.writeFile (fakeProc / "Cargo.lock") "version = 4\n"
  IO.FS.writeFile (fakeProc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.95.0\"\n"
  IO.FS.writeFile (fakeProc / ".cargo" / "config.toml") "[build]\nwarnings = \"deny\"\n"
  IO.FS.writeFile (fakeProc / "LICENSE-DEMO") "Apache-2.0\n"
  IO.FS.writeFile (fakeProc / "crates" / "crate-a" / "src" / "lib.rs")
    "pub const LIC: &str = include_str!(\"../../../LICENSE-DEMO\");\npub const B: &str = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/../crate-b/src/lib.rs\"));\npub fn a() -> i32 { 1 }\n"
  IO.FS.writeFile (fakeProc / "crates" / "crate-b" / "src" / "lib.rs") "pub fn b() -> i32 { 2 }\n"
  IO.FS.writeFile (fakeProc / "NOTES.md") "docs\n"
  let (rh0, _) ← rustWorkspaceClosure fakeProc
  IO.FS.writeFile (fakeProc / "NOTES.md") "edited docs\n"
  let (rh1, _) ← rustWorkspaceClosure fakeProc
  assertEq "unrelated doc does not change Rust workspace closure" rh1 rh0
  IO.FS.writeFile (fakeProc / ".cargo" / "config.toml") "[build]\nwarnings = \"warn\"\n"
  let (rhCfg, _) ← rustWorkspaceClosure fakeProc
  if rhCfg == rh0 then throw (IO.userError "changing .cargo/config.toml did not invalidate Rust closure")
  IO.FS.writeFile (fakeProc / "LICENSE-DEMO") "MIT\n"
  let (rhLic, _) ← rustWorkspaceClosure fakeProc
  if rhLic == rhCfg then throw (IO.userError "changing out-of-member include_str! LICENSE-DEMO did not invalidate Rust closure")
  IO.FS.writeFile (fakeProc / "crates" / "crate-b" / "src" / "lib.rs") "pub fn b() -> i32 { 99 }\n"
  let (rh2, _) ← rustWorkspaceClosure fakeProc
  if rh2 == rhLic then throw (IO.userError "changing workspace member crate-b did not invalidate Rust closure")
  -- negative: unparseable include_str! argument MUST fail loudly
  IO.FS.writeFile (fakeProc / "crates" / "crate-b" / "src" / "bad.rs") "pub const X: &str = include_str!(some_macro!());\n"
  assertThrows "unparseable Rust include_str! rejected" "unparseable include_str!/include_bytes!"
    (rustWorkspaceClosure fakeProc)

private def writeTestLimits (formalDir : System.FilePath) (extraOverrides : String := "") : IO Unit := do
  IO.FS.createDirAll (formalDir / "FormalPlan")
  let base :=
    "\"policy-selftest\":{\"memoryRole\":\"lean\",\"timeoutSec\":60}," ++
    "\"coverage-total\":{\"memoryRole\":\"lean\",\"timeoutSec\":60}," ++
    "\"gen-cert-scan-check\":{\"memoryRole\":\"lean\",\"timeoutSec\":60}," ++
    "\"check-evidence\":{\"memoryRole\":\"lean\",\"timeoutSec\":60}," ++
    "\"exchange-tests\":{\"memoryRole\":\"lean\",\"timeoutSec\":60}," ++
    "\"surface-all\":{\"memoryRole\":\"suite\",\"timeoutSec\":600}," ++
    "\"proof-rust-test\":{\"memoryRole\":\"none\",\"timeoutSec\":600}," ++
    "\"formal-check-test\":{\"memoryRole\":\"none\",\"timeoutSec\":600}"
  let overrides := if extraOverrides.isEmpty then base else base ++ "," ++ extraOverrides
  let content :=
    "{\"memoryRoles\":{\"none\":null,\"answerer\":2147483648,\"lean\":8589934592,\"suite\":10737418240}," ++
    "\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":60,\"stageOverrides\":{" ++ overrides ++ "}}\n"
  IO.FS.writeFile (formalDir / "FormalPlan" / "limits.json") content

private def testCasReceiptsTamperAndFinal (tmpRoot : System.FilePath) : IO Unit := do
  writeTestLimits tmpRoot
  let store := tmpRoot / "cas-store"
  let bundle := tmpRoot / "bundle"
  IO.FS.createDirAll bundle
  let inpFile := bundle / "input.json"
  IO.FS.writeFile inpFile "{\"v\":1}\n"
  let (sz, sha) ← hashFile inpFile
  let makeTask (inpSha cfgVal toolSha : String) (counterFile : System.FilePath)
      (reqTools : Array ToolBinding := #[]) : PlanTask :=
    let key : TaskKey := ({
      stage := "demo-stage"
      inputs := #[{ logicalName := "input.json", bytes := sz, sha256 := inpSha }]
      tools := #[{ name := "lean:Demo", sourceDigest := toolSha }]
      config := Json.mkObj [("proofSteps", toJson cfgVal)]
    } : TaskKey).normalize
    { id := "demo-stage-0000"
      stage := "demo-stage"
      taskKey := key
      taskDigest := key.digest
      cmd := "/bin/sh"
      args := #["-c", s!"sleep 0.05; printf '1\\n' >> '{counterFile}'; cp \"$1/input.json\" \"$2/echo.json\"", "--", "$SANDBOX", "$OUT"]
      cwdRole := "sandbox"
      isolatedInputs := #[{ logicalName := "input.json", sourcePath := inpFile.toString }]
      requiredTools := reqTools }
  let counter := tmpRoot / "exec-count.txt"
  let fakeProcDir := tmpRoot / "fake-proc-root"
  IO.FS.createDirAll fakeProcDir
  let fakeRoots : RepoRoots := { formal := tmpRoot, processor := fakeProcDir }
  let opts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan"
    suiteExe := tmpRoot / "dummy-suite"
    machineName := some "machine-a"
  }
  -- 1. Cold execution runs once and populates CAS
  let t1 := makeTask sha "4096" "tool-v1" counter
  -- Refusing Cargo target inside processor tree
  assertThrows "cargo-target inside processor repository rejected" "refusing to write Cargo build artifacts inside processor repository"
    (Runner.runTask fakeRoots store t1 { opts with fresh := true, cargoTargetDir := some (fakeProcDir / "target") })
  let (r1, c1) ← Runner.runTask fakeRoots store t1 opts
  assertEq "cold run passed" r1.status "passed"
  assertEq "cold run not cached" c1 false
  assertEq "cold run recorded processGroup=true" r1.processGroup true
  assertEq "cold run recorded memoryMeasured=true" r1.memoryMeasured true
  -- 2. Re-running with different provenance (different machine) hits CAS with ZERO executions!
  let (r2, c2) ← Runner.runTask fakeRoots store t1 { opts with machineName := some "machine-b" }
  assertEq "warm run cached across machine change" c2 true
  assertEq "warm run preserves originMachine" r2.provenance.machine "machine-a"
  -- 3. `finalize --final` rejects `fast` profile!
  let fastPlan : ExecutionPlan := { profile := "fast", storeDir := store.toString, tasks := #[t1] }
  assertThrows "finalize --final rejects fast plan" "non-full profile"
    (finalizeRun fastPlan store (tmpRoot / "bad-fast-final") (isFinal := true))
  -- 4. Session-recorded `cached=false` allows `finalize --fresh` + cross-machine Provenance independence!
  let plan1 : ExecutionPlan := {
    profile := "full", storeDir := store.toString, bundleDir := "/machine-a/bundle", tasks := #[t1],
    processorSourceDigest := some "proc-v1", bundleManifestDigest := some "bman-v1",
    provenance := { formalCommit := "bbbb", processorCommit := "cccc", machine := "machine-a", os := "darwin", arch := "arm64", timestampMs := 100 }
  }
  let plan2DiffProv : ExecutionPlan := {
    plan1 with
    storeDir := "/machine-b/store",
    bundleDir := "/machine-b/bundle",
    provenance := { formalCommit := "zzzz", processorCommit := "9999", formalDirty := true, processorDirty := true, machine := "machine-b", os := "linux", arch := "x86_64", leanVersion := "4.34.1-linux", rustcVersion := "1.100.1-linux", timestampMs := 999999 }
  }
  assertEq "semanticDigest ignores Provenance and physical paths" plan1.semanticDigest plan2DiffProv.semanticDigest
  let planDigest := plan1.semanticDigest
  let _ ← saveRunSession store planDigest #[{
    id := t1.id, stage := t1.stage, taskDigest := t1.taskDigest,
    cached := false, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  let freshOut := tmpRoot / "fresh-run"
  let freshMan ← finalizeRun plan1 store freshOut (isFinal := true) (isFresh := true)
  assertEq "session-tracked fresh run marks cached=false" freshMan.tasks[0]!.cached false
  let _ ← verifyRun (freshOut / "execution-plan.json") freshOut store (requireFinal := true) (requireFresh := true)
  -- negative: tampering `cached` in `run-manifest.json` against the recorded session MUST fail verify!
  let s4Plan : ExecutionPlan := { plan1 with tasks := #[{ t1 with id := "s4-0000", stage := "coverage-total" }] }
  let s4Sid ← saveRunSession store s4Plan.semanticDigest #[{
    id := "s4-0000", stage := "coverage-total", taskDigest := t1.taskDigest,
    cached := true, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  let s4Out := tmpRoot / "s4-run"
  let s4Man ← finalizeRun s4Plan store s4Out (isFinal := true) (isFresh := false) (sessionId? := some s4Sid)
  assertEq "explicitSession recorded" s4Man.explicitSession true
  -- Forge `cached := false` in `run-manifest.json` while session still has `cached := true`
  let forgedMan : RunManifest := { s4Man with tasks := s4Man.tasks.map (fun r => { r with cached := false }) }
  writePretty (s4Out / "run-manifest.json") (toJson forgedMan)
  assertThrows "verify --fresh catches manifest cached tampering against session" "disagrees with session"
    (verifyRun (s4Out / "execution-plan.json") s4Out store (requireFinal := true) (requireFresh := true))
  -- Forge nonexistent sessionId
  let badSidMan : RunManifest := { s4Man with sessionId := "nonexistent-session-999" }
  writePretty (s4Out / "run-manifest.json") (toJson badSidMan)
  assertThrows "verify --final rejects nonexistent sessionId" "not found in store"
    (verifyRun (s4Out / "execution-plan.json") s4Out store (requireFinal := true))
  -- A `--session` that names no session of the plan is refused also without --final or --fresh.
  assertThrows "finalize without --final rejects a nonexistent --session" "session 'nonexistent-session-999' not found"
    (finalizeRun s4Plan store (tmpRoot / "s4-bad-session") (isFinal := false) (isFresh := false)
      (sessionId? := some "nonexistent-session-999"))
  -- positive: verifying with plan rebuilt on another machine/commit/schemaVersion
  -- passes BOTH without roots and WITH `roots? := some ...` + `bundleOverride? := some ...`!
  let l2Proc := tmpRoot / "l2-proc"
  IO.FS.createDirAll (l2Proc / "crates" / "benitoite-cli" / "src")
  IO.FS.writeFile (l2Proc / "Cargo.toml") "[workspace]\nmembers = [\"crates/benitoite-cli\"]\n"
  IO.FS.writeFile (l2Proc / "Cargo.lock") "# lock\n"
  IO.FS.writeFile (l2Proc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.93.0\"\n"
  IO.FS.writeFile (l2Proc / "crates" / "benitoite-cli" / "Cargo.toml") "[package]\nname = \"benitoite-cli\"\nversion = \"0.0.15\"\n"
  IO.FS.writeFile (l2Proc / "crates" / "benitoite-cli" / "src" / "main.rs") "fn main() {}\n"
  let (l2ProcDig, _) ← rustWorkspaceClosure l2Proc
  let l2BunB := tmpRoot / "l2-bundle-machine-b"
  IO.FS.createDirAll l2BunB
  IO.FS.writeFile (l2BunB / "x.json") "{\"ok\":true}\n"
  let (xsz, xsha) ← hashFile (l2BunB / "x.json")
  let l2BMan : BundleManifest := {
    processorSourceDigest := l2ProcDig, exports := #["coverage-export"],
    files := #[{ path := "x.json", bytes := xsz, sha256 := xsha }]
  }
  writePretty (l2BunB / "bundle-manifest.json") (toJson l2BMan)
  let planL2A : ExecutionPlan := {
    plan1 with
    bundleDir := "/nonexistent-machine-a/bundle",
    processorSourceDigest := some l2ProcDig,
    bundleManifestDigest := some l2BMan.semanticDigest
  }
  let _ ← saveRunSession store planL2A.semanticDigest #[{
    id := t1.id, stage := t1.stage, taskDigest := t1.taskDigest,
    cached := false, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  let freshOutL2 := tmpRoot / "fresh-run-l2"
  let _ ← finalizeRun planL2A store freshOutL2 (isFinal := true) (isFresh := true)
  let plan2Path := tmpRoot / "plan-other-machine.json"
  let plan2L2 : ExecutionPlan := {
    plan2DiffProv with
    schemaVersion := 999,
    bundleDir := "/nonexistent-machine-a/bundle",
    processorSourceDigest := some l2ProcDig,
    bundleManifestDigest := some l2BMan.semanticDigest
  }
  writePretty plan2Path (toJson plan2L2)
  let l2Roots : RepoRoots := { formal := tmpRoot, processor := l2Proc }
  assertThrows "verify with roots fails when machine-A bundleDir is missing and --bundle is omitted" "bundle-manifest.json"
    (verifyRun plan2Path freshOutL2 store (requireFinal := false) (requireFresh := true) (roots? := some l2Roots))
  let _ ← verifyRun plan2Path freshOutL2 store (requireFinal := false) (requireFresh := true)
    (roots? := some l2Roots) (bundleOverride? := some l2BunB)
  -- Also verify original plan1 without roots
  let plan1OtherPath := tmpRoot / "plan1-other-machine.json"
  writePretty plan1OtherPath (toJson { plan2DiffProv with schemaVersion := 999 })
  let _ ← verifyRun plan1OtherPath freshOut store (requireFinal := true) (requireFresh := true)
  -- negative: separate per-run session where a `neverReuse` task was NOT run fresh MUST be rejected by `finalize --final`,
  -- AND tampering `neverReuse := false` on `lean-build` MUST STILL be rejected by both `checkPlanTaskGuards` and `finalize --final`!
  let nrTask : PlanTask := { t1 with id := "nr-0000", stage := "lean-build", neverReuse := true }
  let nrPlan : ExecutionPlan := { plan1 with tasks := #[nrTask, { t1 with id := "other-0000", stage := "coverage-total", neverReuse := false }] }
  let _ ← saveRunSession store nrPlan.semanticDigest #[{
    id := nrTask.id, stage := nrTask.stage, taskDigest := nrTask.taskDigest,
    cached := false, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  let _ ← saveRunSession store nrPlan.semanticDigest #[{
    id := "other-0000", stage := "coverage-total", taskDigest := t1.taskDigest,
    cached := false, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  assertThrows "finalize --final rejects neverReuse task not run in current session" "must run fresh in this session"
    (finalizeRun nrPlan store (tmpRoot / "bad-n3-final") (isFinal := true))
  assertThrows "finalize --fresh rejects split-across-two-runs sessions" "not executed fresh in this run's session"
    (finalizeRun nrPlan store (tmpRoot / "bad-l3-fresh") (isFinal := false) (isFresh := true))
  -- negative: tamper `neverReuse := false` on `lean-build` and strip `requiredClosureBuilds`
  let nrTampered : PlanTask := { nrTask with neverReuse := false }
  assertThrows "checkPlanTaskGuards rejects tampered neverReuse=false" "neverReuse=false, expected true"
    (IO.ofExcept (checkPlanTaskGuards nrTask nrTampered))
  let reqCbTask : PlanTask := { t1 with requiredClosureBuilds := #[{ buildToolName := "lean:lean-build", expectedBuildDigest := "d1", requiredFiles := #["Benitoite.lean"] }] }
  assertThrows "checkPlanTaskGuards rejects stripped requiredClosureBuilds" "requiredClosureBuilds differs"
    (IO.ofExcept (checkPlanTaskGuards reqCbTask { reqCbTask with requiredClosureBuilds := #[] }))
  -- Full PlanTask tampering checks: verifyLeanBuild, args, memoryLimitBytes, timeoutSec, isolateProcessorWorktree
  let lbTask : PlanTask := { nrTask with verifyLeanBuild := true, args := #["build", "Benitoite"], memoryLimitBytes := some 4294967296 }
  assertThrows "checkPlanTaskGuards rejects tampered verifyLeanBuild=false" "verifyLeanBuild/verifyCargoTests differs"
    (IO.ofExcept (checkPlanTaskGuards lbTask { lbTask with verifyLeanBuild := false }))
  assertThrows "checkPlanTaskGuards rejects tampered args" "cmd/args/cwdRole differs"
    (IO.ofExcept (checkPlanTaskGuards lbTask { lbTask with args := #["build"] }))
  assertThrows "checkPlanTaskGuards rejects tampered timeoutSec" "memoryLimitBytes/timeoutSec/memoryClass differs"
    (IO.ofExcept (checkPlanTaskGuards lbTask { lbTask with timeoutSec := 99999 }))
  assertThrows "checkPlanTaskGuards rejects tampered memoryLimitBytes" "memoryLimitBytes/timeoutSec/memoryClass differs"
    (IO.ofExcept (checkPlanTaskGuards lbTask { lbTask with memoryLimitBytes := none }))
  assertThrows "checkPlanTaskGuards rejects tampered isolateProcessorWorktree" "isolateProcessorWorktree"
    (IO.ofExcept (checkPlanTaskGuards { lbTask with isolateProcessorWorktree := true } { lbTask with isolateProcessorWorktree := false }))
  let tamperedPlan : ExecutionPlan := { plan1 with tasks := #[nrTampered] }
  let _ ← saveRunSession store tamperedPlan.semanticDigest #[{
    id := nrTampered.id, stage := nrTampered.stage, taskDigest := nrTampered.taskDigest,
    cached := true, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  assertThrows "finalize --final rejects tampered neverReuse=false on lean-build via catalog policy" "must run fresh in this session"
    (finalizeRun tamperedPlan store (tmpRoot / "bad-t2-final") (isFinal := true))
  -- Reject --final when CAS result lacks processGroup or memoryMeasured
  let unmeasKey : TaskKey := ({ t1.taskKey with stage := "unmeasured-stage", inputs := #[] } : TaskKey).normalize
  let unmeasTask : PlanTask := { t1 with id := "unmeasured-0000", stage := "unmeasured-stage", taskKey := unmeasKey, taskDigest := unmeasKey.digest, isolatedInputs := #[] }
  storePassed store { r1 with stage := "unmeasured-stage", taskKey := unmeasKey, taskDigest := unmeasKey.digest, processGroup := false, memoryMeasured := false, artifacts := #[] } (tmpRoot / "empty-art-dir")
  let unmeasPlan : ExecutionPlan := { plan1 with tasks := #[unmeasTask] }
  let _ ← saveRunSession store unmeasPlan.semanticDigest #[{
    id := unmeasTask.id, stage := unmeasTask.stage, taskDigest := unmeasTask.taskDigest,
    cached := false, originMachine := "machine-a", status := "passed", elapsedMs := 1
  }] "machine-a"
  assertThrows "finalize --final rejects result without processGroup/memoryMeasured" "process-group isolation or RSS measurement was inactive"
    (finalizeRun unmeasPlan store (tmpRoot / "bad-unmeas-final") (isFinal := true))
  -- Changing external `FormalPlan/limits.json` (`memoryLimitBytes` / `timeoutSec`) leaves `TaskKey.digest` unchanged
  let limFormal := tmpRoot / "limits-formal"
  IO.FS.createDirAll (limFormal / "FormalPlan")
  IO.FS.writeFile (limFormal / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592,\"none\":null},\"defaultTimeoutSec\":600,\"perCaseTimeoutSec\":60,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\",\"timeoutSec\":300}}}\n"
  let limRoots : RepoRoots := { formal := limFormal, processor := fakeProcDir }
  let limSpec : Catalog.StageSpec := { name := "policy-selftest", category := "fast-formal", cmdTemplate := "true", argsTemplate := [] }
  let limTask1 ← Prepare.materializeStage limRoots none limSpec {}
  assertEq "limits.json loaded timeoutSec=300" limTask1.timeoutSec 300
  assertEq "limits.json loaded mem=8GiB" limTask1.memoryLimitBytes (some 8589934592)
  IO.FS.writeFile (limFormal / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":4294967296,\"none\":null},\"defaultTimeoutSec\":120,\"perCaseTimeoutSec\":60,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\",\"timeoutSec\":45}}}\n"
  let limTask2 ← Prepare.materializeStage limRoots none limSpec {}
  assertEq "updated timeoutSec=45" limTask2.timeoutSec 45
  assertEq "updated mem=4GiB" limTask2.memoryLimitBytes (some 4294967296)
  assertEq "changing limits.json does NOT change TaskKey.digest" limTask1.taskDigest limTask2.taskDigest
  -- A `$PLAN` stage built on the whole-engine bin keys on the handler's
  -- closure (`CertScanGen.lean` edit below), AND `runLocal` stops without `lean:formalPlan` receipt
  let n1Formal := tmpRoot / "n1-formal"
  writeTestLimits n1Formal
  IO.FS.writeFile (n1Formal / "lean-toolchain") "leanprover/lean4:v4.34.1\n"
  IO.FS.writeFile (n1Formal / "lakefile.lean") "name = \"n1\"\n"
  IO.FS.writeFile (n1Formal / "lake-manifest.json") "{}\n"
  IO.FS.writeFile (n1Formal / "FormalPlan" / "CertScanGen.lean") "def rule := 1\n"
  IO.FS.writeFile (n1Formal / "FormalPlan" / "ResultEval.lean") "def stub := 1\n"
  IO.FS.writeFile (n1Formal / "FormalPlan" / "Main.lean") "import FormalPlan.CertScanGen\ndef main := rule\n"
  let n1Roots : RepoRoots := { formal := n1Formal, processor := fakeProcDir }
  let planStageSpec : Catalog.StageSpec := {
    name := "gen-cert-scan-check", category := "fast-formal",
    requiredLeanBins := [Catalog.binFormalPlan], cmdTemplate := "$PLAN", argsTemplate := ["gen-cert-scan", "--check"]
  }
  let pt1 ← Prepare.materializeStage n1Roots none planStageSpec {}
  IO.FS.writeFile (n1Formal / "FormalPlan" / "CertScanGen.lean") "def rule := 2\n"
  let pt2 ← Prepare.materializeStage n1Roots none planStageSpec {}
  if pt1.taskDigest == pt2.taskDigest then
    throw (IO.userError "editing CertScanGen.lean did not invalidate $PLAN stage TaskKey.digest")
  let n1Plan : ExecutionPlan := { profile := "fast", storeDir := (tmpRoot / "n1-store").toString, tasks := #[pt2] }
  assertThrows "runLocal without matching formalPlan binary/receipt rejected" "formalPlan self-check"
    (Runner.runLocal n1Roots n1Plan { opts with skipSelfAttest := false })
  -- Running an axiom audit task without a fresh `lean:lean-build` closure receipt MUST stop
  let n2Key : TaskKey := ({ t1.taskKey with stage := "refinement-axioms", inputs := #[] } : TaskKey).normalize
  let n2Task : PlanTask := {
    t1 with
    id := "refinement-axioms-0000", stage := "refinement-axioms",
    taskKey := n2Key, taskDigest := n2Key.digest, isolatedInputs := #[],
    requiredClosureBuilds := #[{ buildToolName := "lean:lean-build", expectedBuildDigest := "lb-v1", requiredFiles := #["Benitoite.lean"] }]
  }
  assertThrows "axiom audit without lean-build receipt rejected" "missing local closure build receipt for 'lean:lean-build'"
    (Runner.runTask fakeRoots store n2Task opts)
  let _ ← recordClosureBuild store "machine-a" "lean:lean-build" "lb-v1" #["Other.lean"]
  assertThrows "axiom audit with uncovered imported module rejected" "does not cover required file 'Benitoite.lean'"
    (Runner.runTask fakeRoots store n2Task opts)
  -- 5. Negative: pre-run input tampering between `plan` and `run` MUST be rejected!
  IO.FS.writeFile inpFile "{\"v\":9}\n"
  assertThrows "pre-run input tampering rejected" "pre-run input tampered"
    (Runner.runTask fakeRoots store t1 { opts with fresh := true })
  -- Restore original input
  IO.FS.writeFile inpFile "{\"v\":1}\n"
  -- 6. Negative: machine-local build attestation catches missing receipt, stale sourceDigest, and altered binary!
  let dummyBin := tmpRoot / "demo-bin"
  IO.FS.writeFile dummyBin "binary-bytes-v1"
  let reqV1 : ToolBinding := { toolName := "lean:Demo", sourceDigest := "tool-v1", binaryTemplate := dummyBin.toString }
  let tWithReq := makeTask sha "4096" "tool-v1" counter #[reqV1]
  -- TaskKey digest is IDENTICAL with or without `requiredTools` (cross-arch CAS invariant!)
  assertEq "requiredTools does not pollute TaskKey.digest" tWithReq.taskDigest t1.taskDigest
  -- Missing receipt -> rejected on --fresh execution
  assertThrows "missing local build receipt rejected" "missing local build receipt"
    (Runner.runTask fakeRoots store tWithReq { opts with fresh := true })
  -- Record valid receipt -> succeeds!
  let _ ← recordLocalBuild store "machine-a" "lean:Demo" "tool-v1" dummyBin
  let (rRec, _) ← Runner.runTask fakeRoots store tWithReq { opts with fresh := true }
  assertEq "valid local build receipt accepted" rRec.status "passed"
  -- Alter binary bytes on disk -> rejected!
  IO.FS.writeFile dummyBin "binary-bytes-TAMPERED"
  assertThrows "altered local binary rejected" "changed after build receipt"
    (Runner.runTask fakeRoots store tWithReq { opts with fresh := true })
  -- Stale sourceClosureDigest in receipt -> rejected!
  IO.FS.writeFile dummyBin "binary-bytes-v1"
  let _ ← recordLocalBuild store "machine-a" "lean:Demo" "tool-v1" dummyBin
  let reqV2 : ToolBinding := { toolName := "lean:Demo", sourceDigest := "tool-v2", binaryTemplate := dummyBin.toString }
  let tStale := makeTask sha "4096" "tool-v2" counter #[reqV2]
  assertThrows "stale local build receipt rejected" "stale local build"
    (Runner.runTask fakeRoots store tStale opts)
  -- 7. Negative: Bundle-to-processor & per-export-stage freshness binding
  let bunDir := tmpRoot / "bound-bundle"
  IO.FS.createDirAll (bunDir / "sub")
  IO.FS.writeFile (bunDir / "data.json") "{\"x\":1}\n"
  IO.FS.writeFile (bunDir / "unmanifested.json") "{\"extra\":true}\n"
  IO.FS.writeFile (bunDir / "sub" / "a.json") "{\"a\":1}\n"
  let (dsz, dsha) ← hashFile (bunDir / "data.json")
  let (asz, asha) ← hashFile (bunDir / "sub" / "a.json")
  let bMan : BundleManifest := {
    processorSourceDigest := "proc-closure-v1"
    exports := #["coverage-export"]
    exportKeys := #[{ stage := "coverage-export", key := "export-key-v1" }]
    files := #[
      { path := "data.json", bytes := dsz, sha256 := dsha },
      { path := "sub/a.json", bytes := asz, sha256 := asha }
    ]
  }
  writePretty (bunDir / "bundle-manifest.json") (toJson bMan)
  let expKeysV1 : Std.HashMap String String := ({} : Std.HashMap String String).insert "coverage-export" "export-key-v1"
  let expKeysV2 : Std.HashMap String String := ({} : Std.HashMap String String).insert "coverage-export" "export-key-v2"
  let _ ← Prepare.verifyBundleManifest bunDir "proc-closure-v1" (some expKeysV1)
  assertThrows "stale processorSourceDigest rejected" "processorSourceDigest mismatch"
    (Prepare.verifyBundleManifest bunDir "proc-closure-v2" (some expKeysV1))
  assertThrows "stale export key rejected" "freshness key mismatch"
    (Prepare.verifyBundleManifest bunDir "proc-closure-v1" (some expKeysV2))
  -- materializeStage rejects bundle file not listed in bundle-manifest.json
  let unmanSpec : Catalog.StageSpec := {
    name := "coverage-total", category := "full-compare",
    bundleInputs := ["unmanifested.json"], cmdTemplate := "true", argsTemplate := []
  }
  assertThrows "unmanifested bundle file rejected" "not listed in bundle-manifest.json"
    (Prepare.materializeStage fakeRoots (some bunDir) unmanSpec {} none (some bMan))
  -- prepareBundle rejects non-empty output dir & refuses staging outside processor/target without flag
  assertThrows "prepare rejects existing non-empty dir" "is not empty"
    (Prepare.prepareBundle fakeRoots bunDir (tmpRoot / "dummy-plan") ["coverage-export"] none true)
  assertThrows "prepare refuses staging outside processor/target without flag" "allow-processor-target-staging"
    (Prepare.prepareBundle fakeRoots (tmpRoot / "fresh-outside-bundle") (tmpRoot / "dummy-plan") ["coverage-export"] none false)
  IO.FS.writeFile (bunDir / "data.json") "{\"x\":2}\n"
  assertThrows "tampered bundle file rejected" "bundle file tampered"
    (Prepare.verifyBundleManifest bunDir "proc-closure-v1" (some expKeysV1))
  -- 7b. pre-run and post-run live source-closure checks reject source drift (never writing receipt or CAS!)
  let liveFormal := tmpRoot / "live-r1-formal"
  IO.FS.createDirAll (liveFormal / "Live")
  IO.FS.writeFile (liveFormal / "lean-toolchain") "leanprover/lean4:v4.34.1\n"
  IO.FS.writeFile (liveFormal / "lakefile.lean") "name = \"live\"\n"
  IO.FS.writeFile (liveFormal / "lake-manifest.json") "{}\n"
  IO.FS.writeFile (liveFormal / "Live" / "Mod.lean") "def v := 1\n"
  writeTestLimits liveFormal
  let (liveDig0, _) ← leanSourceClosure liveFormal ["Live.Mod"]
  let liveRoots : RepoRoots := { formal := liveFormal, processor := fakeProcDir }
  let preBadTask : PlanTask := {
    t1 with
    id := "r1-pre-0000", stage := "r1-pre", neverReuse := true,
    sourceChecks := #[{ toolName := "lean:Live", kind := "lean-mod", roots := #["Live.Mod"], expectedDigest := "stale-expected-digest" }]
  }
  assertThrows "pre-run source closure mismatch rejected" "pre-run source closure mismatch"
    (Runner.runTask liveRoots store preBadTask opts)
  let postKey : TaskKey := ({ t1.taskKey with stage := "r1-post", inputs := #[] } : TaskKey).normalize
  let postMutTask : PlanTask := {
    t1 with
    id := "r1-post-0000", stage := "r1-post", neverReuse := true,
    taskKey := postKey,
    taskDigest := postKey.digest,
    cmd := "/bin/sh",
    args := #["-c", s!"sleep 0.05; printf 'def v := 2\\n' > '{liveFormal}/Live/Mod.lean'"],
    cwdRole := "sandbox",
    isolatedInputs := #[],
    producesTool := some { toolName := "lean:LivePost", sourceDigest := liveDig0, binaryTemplate := dummyBin.toString },
    sourceChecks := #[{ toolName := "lean:LivePost", kind := "lean-mod", roots := #["Live.Mod"], expectedDigest := liveDig0 }]
  }
  let (rPost, _) ← Runner.runTask liveRoots store postMutTask opts
  assertEq "post-run source mutation fails task" rPost.status "failed"
  assertThrows "post-run mutation did not write build receipt" "missing local build receipt"
    (verifyLocalBuild store "machine-a" "lean:LivePost" liveDig0 dummyBin)
  assertEq "post-run mutation did not write CAS entry" (← lookupPassed store postMutTask.taskDigest postMutTask.taskKey).isNone true
  -- 7c. changing launch spec (`argsTemplate`, `verifyCargoTests`, `cwdRole`) invalidates `TaskKey.digest`
  let specA : Catalog.StageSpec := {
    name := "exchange-tests", category := "fast-formal", cmdTemplate := "echo", argsTemplate := ["v1"], cwdRole := "formal"
  }
  let specB : Catalog.StageSpec := { specA with argsTemplate := ["v2"] }
  let specC : Catalog.StageSpec := { specA with verifyCargoTests := true }
  let taskA ← Prepare.materializeStage fakeRoots none specA {}
  let taskB ← Prepare.materializeStage fakeRoots none specB {}
  let taskC ← Prepare.materializeStage fakeRoots none specC {}
  if taskA.taskDigest == taskB.taskDigest then
    throw (IO.userError "changing argsTemplate did not invalidate TaskKey.digest")
  if taskA.taskDigest == taskC.taskDigest then
    throw (IO.userError "changing verifyCargoTests did not invalidate TaskKey.digest")
  -- 8. Negative: missing declared input in materializeStage MUST throw
  let badSpec : Catalog.StageSpec := {
    name := "check-evidence", category := "fast-formal",
    formalInputs := ["does-not-exist.json"], cmdTemplate := "true", argsTemplate := []
  }
  assertThrows "missing declared input rejected" "declared task input missing"
    (Prepare.materializeStage fakeRoots none badSpec {})
  -- 9. Negative: disabled dispatch & pack & forged importStore & non-reusable import skip
  assertThrows "dispatch disabled" "dispatch is disabled"
    (Queue.dispatchQueue fakeRoots plan1 #[] opts)
  assertThrows "pack disabled" "pack is disabled"
    (Queue.packDelta plan1 store (tmpRoot / "pack-out"))
  let buildImportSrc := tmpRoot / "build-import-src"
  let bDig := nrTask.taskDigest
  let bDir := buildImportSrc / "tasks" / bDig
  IO.FS.createDirAll (bDir / "artifacts")
  writePretty (bDir / "result.json") (toJson { r1 with stage := "lean-build", taskDigest := bDig, taskKey := nrTask.taskKey, artifacts := #[] })
  let (impBuildN, _) ← Queue.importStore buildImportSrc (tmpRoot / "build-import-dst")
  assertEq "importStore skips build stages" impBuildN 0
  -- Non-build CLI/bundle stages are CAS-reusable and importable
  let reuseKey : TaskKey := ({ t1.taskKey with stage := "record-projection", inputs := #[] } : TaskKey).normalize
  let reuseDig := reuseKey.digest
  let reuseImportSrc := tmpRoot / "reuse-import-src"
  let reuseDir := reuseImportSrc / "tasks" / reuseDig
  IO.FS.createDirAll (reuseDir / "artifacts")
  writePretty (reuseDir / "result.json") (toJson { r1 with stage := "record-projection", taskDigest := reuseDig, taskKey := reuseKey, artifacts := #[] })
  let (impReuseN, _) ← Queue.importStore reuseImportSrc (tmpRoot / "reuse-import-dst")
  assertEq "importStore accepts reusable non-build stage (record-projection)" impReuseN 1
  -- End-to-end CAS reuse for non-build CLI/responder stage, invalidation on Rust closure edit, and --fresh override
  let reuseStore := tmpRoot / "reuse-store"
  let cliTask : PlanTask := {
    t1 with
    id := "list-value-length-0000", stage := "list-value-length",
    taskKey := ({ t1.taskKey with stage := "list-value-length" } : TaskKey).normalize,
    taskDigest := ({ t1.taskKey with stage := "list-value-length" } : TaskKey).normalize.digest,
    neverReuse := false
  }
  let (dr1, dc1) ← Runner.runTask fakeRoots reuseStore cliTask opts
  assertEq "CLI-class stage cold run passes" dr1.status "passed"
  assertEq "CLI-class stage cold run not cached" dc1 false
  let (_, dc2) ← Runner.runTask fakeRoots reuseStore cliTask opts
  assertEq "CLI-class stage warm run hits CAS" dc2 true
  let (_, dcFresh) ← Runner.runTask fakeRoots reuseStore cliTask { opts with fresh := true }
  assertEq "CLI-class stage --fresh bypasses CAS" dcFresh false
  let cliTaskChanged : PlanTask := {
    cliTask with
    taskKey := ({ cliTask.taskKey with tools := #[{ name := "rust:benitoite-cli", sourceDigest := "cli-v2" }] } : TaskKey).normalize,
    taskDigest := ({ cliTask.taskKey with tools := #[{ name := "rust:benitoite-cli", sourceDigest := "cli-v2" }] } : TaskKey).normalize.digest
  }
  let (_, dcChanged) ← Runner.runTask fakeRoots reuseStore cliTaskChanged opts
  assertEq "CLI-class stage re-executes when Rust CLI closure changes" dcChanged false
  let buildKey : TaskKey := ({ cliTask.taskKey with stage := "build-cli" } : TaskKey).normalize
  let buildTask : PlanTask := {
    cliTask with
    id := "build-cli-0000"
    stage := "build-cli"
    neverReuse := true
    taskKey := buildKey
    taskDigest := buildKey.digest
  }
  let (_, db1) ← Runner.runTask fakeRoots reuseStore buildTask opts
  let (_, db2) ← Runner.runTask fakeRoots reuseStore buildTask opts
  assertEq "build stage cold run not cached" db1 false
  assertEq "build stage second run never reuses CAS" db2 false
  -- Value-passing downstream stage reuses CAS independently when upstream digest matches
  let upOutDir := tmpRoot / "up-art-src"
  IO.FS.createDirAll upOutDir
  IO.FS.writeFile (upOutDir / "audit.log") "clean\n"
  let upArts ← inventoryArtifacts upOutDir
  let upKey : TaskKey := ({ stage := "refinement-axioms", inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
  storePassed reuseStore { r1 with stage := "refinement-axioms", taskKey := upKey, taskDigest := upKey.digest, artifacts := upArts } upOutDir
  let dnKey : TaskKey := ({ stage := "check-axioms", inputs := #[], tools := #[], config := Json.mkObj [("upstream", toJson upKey.digest)] } : TaskKey).normalize
  -- Runner tasks in these tests sleep briefly so the monitor takes a live
  -- sample of the process group; a run counts as measured when the kernel
  -- returned a peak with no measurement error (a sample that completed
  -- must have contained the root pid).
  let dnTask : PlanTask := {
    id := "check-axioms-0000", stage := "check-axioms", taskKey := dnKey, taskDigest := dnKey.digest,
    cmd := "/bin/sh", args := #["-c", "sleep 0.05; test -f \"$1/refinement-type-audit.log\"", "--", "$SANDBOX"],
    cwdRole := "sandbox", upstreamArtifact := some (upKey.digest, "audit.log", "refinement-type-audit.log")
  }
  let (dnr1, dnc1) ← Runner.runTask fakeRoots reuseStore dnTask opts
  assertEq "downstream value-passing stage cold run passes" dnr1.status "passed"
  assertEq "downstream value-passing stage cold run not cached" dnc1 false
  let (_, dnc2) ← Runner.runTask fakeRoots reuseStore dnTask opts
  assertEq "downstream value-passing stage warm run hits CAS independently" dnc2 true
  -- Nested subdirectories with hyphen/slash prefix ordering (`a` vs `a-b`) must hit CAS cleanly
  let nestKey : TaskKey := ({ stage := "entry-acceptance", inputs := #[], tools := #[], config := Json.mkObj [("nested", toJson true)] } : TaskKey).normalize
  let nestTask : PlanTask := {
    id := "entry-acceptance-nested-0000", stage := "entry-acceptance", taskKey := nestKey, taskDigest := nestKey.digest,
    cmd := "/bin/sh",
    args := #["-c", "sleep 0.05; mkdir -p \"$1/case\" \"$1/case-neg\" && echo ok > \"$1/case/a.json\" && echo ok > \"$1/case-neg/b.json\" && echo ok > \"$1/case.json\"", "--", "$OUT"],
    cwdRole := "sandbox"
  }
  let (nr1, nc1) ← Runner.runTask fakeRoots reuseStore nestTask opts
  assertEq "nested-subdir artifact cold run passes" nr1.status "passed"
  assertEq "nested-subdir artifact cold run not cached" nc1 false
  assertEq "nested-subdir artifact count == 5" nr1.artifacts.size 5
  let (_, nc2) ← Runner.runTask fakeRoots reuseStore nestTask opts
  assertEq "nested-subdir artifact warm run hits CAS" nc2 true
  let badImport := tmpRoot / "forged-store"
  let forgedDir := badImport / "tasks" / "deadbeef"
  IO.FS.createDirAll (forgedDir / "artifacts")
  writePretty (forgedDir / "result.json") (toJson { r1 with taskDigest := "deadbeef" })
  assertThrows "forged importStore digest rejected" "forged taskDigest"
    (Queue.importStore badImport (tmpRoot / "dst-store"))
  -- 10. Negative: tampering stored CAS artifact detected by verifyRun
  let artPath := taskArtifactsDir store t1.taskDigest / "echo.json"
  IO.FS.writeFile artPath "TAMPERED\n"
  assertThrows "tampered CAS artifact detected" "artifact tampered"
    (verifyRun (freshOut / "execution-plan.json") freshOut store (requireFinal := true))

private def testIsolationAndCliPlanInvalidation (tmpRoot : System.FilePath) : IO Unit := do
  -- Isolated formal input: live mutation during execution does NOT affect the frozen `$SANDBOX` copy or CAS result
  let store := tmpRoot / "iso-cli-store"
  let fakeProcDir := tmpRoot / "iso-cli-fake-proc"
  IO.FS.createDirAll fakeProcDir
  let opts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan"
    suiteExe := tmpRoot / "dummy-suite"
    machineName := some "machine-a"
  }
  let isoFormal := tmpRoot / "iso-formal"
  writeTestLimits isoFormal
  IO.FS.createDirAll (isoFormal / "data")
  let isoLiveFile := isoFormal / "data" / "cfg.json"
  IO.FS.writeFile isoLiveFile "{\"v\":1}\n"
  let (isoSz, isoSha) ← hashFile isoLiveFile
  let isoKey : TaskKey := ({
    stage := "isolated-formal-demo"
    inputs := #[{ logicalName := "data/cfg.json", bytes := isoSz, sha256 := isoSha }]
    tools := #[]
    config := Json.null
  } : TaskKey).normalize
  let isoTask : PlanTask := {
    id := "isolated-formal-demo-0000"
    stage := "isolated-formal-demo"
    taskKey := isoKey
    taskDigest := isoKey.digest
    cmd := "/bin/sh"
    args := #["-c", s!"sleep 0.05; printf '\{\"v\":999}\\n' > '{isoLiveFile}' && cp \"$1/data/cfg.json\" \"$2/seen.json\"", "--", "$SANDBOX", "$OUT"]
    cwdRole := "sandbox"
    isolatedInputs := #[{ logicalName := "data/cfg.json", sourcePath := isoLiveFile.toString }]
  }
  let isoRoots : RepoRoots := { formal := isoFormal, processor := fakeProcDir }
  let (rIso, cIso) ← Runner.runTask isoRoots store isoTask opts
  assertEq "isolated formal input run passes despite mid-run live edit" rIso.status "passed"
  assertEq "isolated formal input run cold" cIso false
  let isoSeen ← IO.FS.readFile (taskArtifactsDir store isoTask.taskDigest / "seen.json")
  assertEq "sandbox task read frozen formal input instead of mutated live file" isoSeen "{\"v\":1}\n"
  -- Planning invalidation: `materializeStage` on real Catalog specs propagates a 1-line `.rs` edit to CLI/responder stages
  -- while leaving pure-Lean stages (`p1-scope`, `coverage-total`) unchanged!
  let realRootsCli ← resolveRoots
  let cliProc := tmpRoot / "cli-edit-proc"
  IO.FS.createDirAll (cliProc / "crates" / "benitoite-cli" / "src")
  IO.FS.createDirAll (cliProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "entry-acceptance")
  IO.FS.createDirAll (cliProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources")
  IO.FS.writeFile (cliProc / "Cargo.toml") "[workspace]\nmembers = [\"crates/benitoite-cli\"]\n"
  IO.FS.writeFile (cliProc / "Cargo.lock") "version = 4\n"
  IO.FS.writeFile (cliProc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.95.0\"\n"
  IO.FS.writeFile (cliProc / "crates" / "benitoite-cli" / "Cargo.toml") "[package]\nname = \"benitoite-cli\"\nversion = \"0.0.15\"\n"
  IO.FS.writeFile (cliProc / "crates" / "benitoite-cli" / "src" / "main.rs") "fn main() { let _ = 1; }\n"
  IO.FS.writeFile (cliProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "entry-acceptance" / "cases.json") "[]\n"
  IO.FS.writeFile (cliProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "entry-acceptance" / "controls.json") "[]\n"
  IO.FS.writeFile (cliProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources" / "expected.json") "{}\n"
  let cliBun := tmpRoot / "cli-edit-bundle"
  let cliRoots : RepoRoots := { formal := realRootsCli.formal, processor := cliProc }
  let findRealSpec (nm : String) : IO Catalog.StageSpec := do
    match (Catalog.fastStages ++ Catalog.fullOnlyStages).find? (·.name == nm) with
    | some s => pure s
    | none => throw (IO.userError s!"missing real catalog spec: {nm}")
  let spCli ← findRealSpec "list-value-length"
  let spEntry ← findRealSpec "entry-acceptance"
  let spP1 ← findRealSpec "p1-scope"
  let spCov ← findRealSpec "coverage-total"
  for sp in [spCli, spEntry, spP1, spCov] do
    for rel in sp.bundleInputs do
      let p := cliBun / rel
      if rel.endsWith ".json" then
        if let some par := p.parent then IO.FS.createDirAll par
        IO.FS.writeFile p "{}\n"
      else
        IO.FS.createDirAll p
        IO.FS.writeFile (p / "stub.json") "{}\n"
  let matCli (sp : Catalog.StageSpec) : IO PlanTask := Prepare.materializeStage cliRoots (some cliBun) sp {}
  let tCli1 ← matCli spCli
  let tEntry1 ← matCli spEntry
  let tP1_1 ← matCli spP1
  let tCov1 ← matCli spCov
  IO.FS.writeFile (cliProc / "crates" / "benitoite-cli" / "src" / "main.rs") "fn main() { let _ = 2; }\n"
  let tCli2 ← matCli spCli
  let tEntry2 ← matCli spEntry
  let tP1_2 ← matCli spP1
  let tCov2 ← matCli spCov
  if tCli1.taskDigest == tCli2.taskDigest then
    throw (IO.userError "editing crates/benitoite-cli/src/main.rs did not invalidate list-value-length TaskKey.digest")
  if tEntry1.taskDigest == tEntry2.taskDigest then
    throw (IO.userError "editing crates/benitoite-cli/src/main.rs did not invalidate entry-acceptance TaskKey.digest")
  assertEq "p1-scope TaskKey.digest unchanged by processor .rs edit" tP1_1.taskDigest tP1_2.taskDigest
  assertEq "coverage-total TaskKey.digest unchanged by processor .rs edit" tCov1.taskDigest tCov2.taskDigest

private def testAxiomAudit : IO Unit := do
  let good :=
    "Benitoite axiom scan: 4200 constants; axioms: [propext, Classical.choice, Quot.sound]\n" ++
    "'Benitoite.Release.Refinement.config_progress' depends on axioms: [propext, Classical.choice, Quot.sound]\n" ++
    "'Benitoite.Pure' does not depend on any axioms\n"
  assertEq "good axiom log passes" (auditAxiomLog good).passed true
  let badCases : List (String × Bool) := [
    ("Benitoite axiom scan: 10 constants; axioms: [propext, sorryAx]\n'T' depends on axioms: [propext]\n", false),
    ("declaration uses 'sorry'\nBenitoite axiom scan: 10 constants; axioms: [propext]\n'T' depends on axioms: [propext]\n", false),
    ("warning: Probe.lean:1:8: declaration uses `sorry`\nBenitoite axiom scan: 10 constants; axioms: [propext]\n'T' depends on axioms: [propext]\n", false),
    ("Benitoite axiom scan: 10 constants; axioms: [propext]\n'T' depends on axioms: [Lean.ofReduceBool]\n", false),
    ("Benitoite axiom scan: 0 constants; axioms: []\n'T' does not depend on any axioms\n", false),
    ("'T' does not depend on any axioms\n", false),
    ("Benitoite axiom scan: 10 constants; axioms: [propext]\n", false),
    ("'T' depends on axioms: [propext\n", true),
    ("Benitoite axiom scan: 10 constants; axioms: [propext]\n'T' depends on axioms: propext\n", false),
    ("Benitoite axiom scan: 010 constants; axioms: [propext]\n'T' does not depend on any axioms\n", false),
    ("", true)
  ]
  let mut idx : Nat := 0
  for (sample, loc) in badCases do
    if (auditAxiomLog sample loc).passed then
      throw (IO.userError s!"axiom audit accepted invalid sample #{idx}")
    idx := idx + 1

/-- `surface-all` shards by input name, with the key and sandbox carrying only the parts of the
    expectations table and the bundle files the shard reads (`InputSlice`):
    (a) adding, removing, or changing an expectation row changes only the key of the shard of
        that row's input;
    (b) a shard with no expectation row still carries its (empty) part, so adding a row for one
        of its inputs changes its key;
    (c) a row naming no compared input is found by the orphan check `named-final` runs;
    (d) `verifyIsolatedInputs` refuses a staged input the key does not count, an undeclared
        file in the sandbox, and a changed part;
    (e) changing a bundle row outside a shard leaves that shard's key alone, while a header field
        changes every shard;
    (f) inserting an input in the middle of the corpus changes only the key of its own shard. -/
private def testSurfaceAllShardingAndHeader (tmpRoot : System.FilePath) : IO Unit := do
  let fakeFormal := tmpRoot / "shard-formal"
  let fakeProc := tmpRoot / "shard-proc"
  let bundle := tmpRoot / "shard-bundle"
  writeTestLimits fakeFormal
  IO.FS.createDirAll (fakeFormal / "Benitoite")
  IO.FS.createDirAll (fakeFormal / "scripts" / "check" / "fixtures")
  IO.FS.createDirAll (fakeProc / "crates")
  IO.FS.createDirAll (bundle / "desugar")
  IO.FS.writeFile (fakeFormal / "lean-toolchain") "leanprover/lean4:v4.34.1\n"
  IO.FS.writeFile (fakeFormal / "lakefile.lean") "name = \"t\"\n"
  IO.FS.writeFile (fakeFormal / "lake-manifest.json") "{}\n"
  IO.FS.writeFile (fakeFormal / "Benitoite" / "Dummy.lean") "def x := 1\n"
  let count := 4
  let names : Array String := (Array.range 12).map (s!"p{·}")
  let bucket (n : String) : Nat := InputSlice.bucketOf "golden" n count
  let row (n : String) (v : Nat) : Json :=
    Json.mkObj [("group", toJson "golden"), ("name", toJson n), ("val", toJson v)]
  let mkDoc (ver : Nat) (ns : Array String) (vals : String → Nat) (annotations : Bool) : Json :=
    Json.mkObj ([("version", toJson ver), ("inputs", Json.arr (ns.map fun n => row n (vals n)))] ++
      (if annotations then [("annotations", Json.mkObj [("tailMatch", toJson #[ns.size, 0])])] else []))
  let writeBundle (ver : Nat) (ns : Array String) (vals : String → Nat) : IO Unit := do
    writePretty (bundle / "desugar" / "named-programs-corpus.json") (mkDoc ver ns vals true)
    writePretty (bundle / "desugar" / "named-programs-builtins.json") (mkDoc 10 ns (fun _ => 1) false)
    writePretty (bundle / "desugar" / "named-programs-stdlib.json") (mkDoc 10 ns (fun _ => 2) false)
  let expRowK (n : String) (kind : String) (reason : String) : Json :=
    Json.mkObj [
      ("key", Json.mkObj [("group", toJson "golden"), ("input", toJson n), ("kind", toJson kind),
        ("name", if kind == "program" then Json.null else toJson "f")]),
      ("comparison", toJson "excluded"), ("reason", toJson reason)]
  let expRow (n : String) (reason : String) : Json := expRowK n "program" reason
  let expPath := fakeFormal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let writeExp (rows : Array Json) : IO Unit := writePretty expPath (Json.arr rows)
  let roots : RepoRoots := { formal := fakeFormal, processor := fakeProc }
  let spec : Catalog.StageSpec := {
    name := "surface-all", category := "full-compare", memoryClass := .high,
    requiredLeanBins := [{ toolName := "dummy", binaryTemplate := "$SUITE", rootModules := ["Benitoite.Dummy"] }],
    formalInputs := ["scripts/check/fixtures/formal-surface-expectations.json"],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json"
    ],
    usesProofConfig := true, passProofArgs := true,
    cmdTemplate := "$SUITE", argsTemplate := ["surface-all"]
  }
  let cfg : Catalog.ProofConfig := { proofSteps := 8192, proofMultiplier := 12, maxRounds := 2 }
  let plan : IO (Std.HashMap String PlanTask) := do
    let ts ← Prepare.shardSurfaceAll roots bundle spec cfg count
    return ts.foldl (fun m t => m.insert t.id t) {}
  let shardId (b : Nat) : String := s!"surface-all-000{b}"
  -- Only the shards of the given buckets differ between two plans (a new or vanished shard counts
  -- as differing).
  let onlyChanged (label : String) (p q : Std.HashMap String PlanTask) (changed : List Nat) : IO Unit := do
    for b in [:count] do
      let d1 := (p[shardId b]?).map (·.taskDigest)
      let d2 := (q[shardId b]?).map (·.taskDigest)
      if changed.contains b then
        if d1 == d2 then throw (IO.userError s!"[self-test] {label}: shard {b} did not change")
      else
        assertEq s!"{label}: shard {b} unchanged" d2 d1
  let nonEmpty := (List.range count).filter fun b => names.any (bucket · == b)
  if nonEmpty.length < 2 then
    throw (IO.userError "[self-test] surface-sharding: the test names fall in fewer than two buckets")
  -- Bucket A holds at least two inputs, so a second row can be added for another of its inputs.
  let some bA := nonEmpty.find? (fun b => (names.filter (bucket · == b)).size ≥ 2)
    | throw (IO.userError "[self-test] surface-sharding: no bucket holds two of the test names")
  let some bB := nonEmpty.find? (· != bA) | throw (IO.userError "internal")
  let some nA := names.find? (bucket · == bA) | throw (IO.userError "internal")
  let some nB := names.find? (bucket · == bB) | throw (IO.userError "internal")
  writeBundle 21 names (fun _ => 0)
  writeExp #[expRow nA "rustDiagnostic"]
  let p0 ← plan
  assertEq "one shard per non-empty bucket" p0.size nonEmpty.length
  let some tA := p0[shardId bA]? | throw (IO.userError "[self-test] missing shard of bucket A")
  assertEq "proofSteps arg propagated" (tA.args.contains "8192") true
  assertEq "proofMultiplier arg propagated" (tA.args.contains "12") true
  assertEq "no positional range args" (tA.args.contains "--first") false
  assertEq "shard key names the bucket" (canonical tA.itemKey) (canonical (Json.mkObj [("shard", toJson bA), ("shards", toJson count)]))
  for d in tA.taskKey.inputs do
    if d.logicalName.endsWith ".json" then
      throw (IO.userError s!"[self-test] shard key carries the whole file '{d.logicalName}'")
  -- (a) change, add, and remove a row of an input of bucket A: only shard A changes.
  writeExp #[expRow nA "noMainFile"]
  let p1 ← plan
  onlyChanged "(a) changed row" p0 p1 [bA]
  let some nA2 := names.reverse.find? (bucket · == bA) | throw (IO.userError "internal")
  if nA2 == nA then throw (IO.userError "[self-test] surface-sharding: bucket A has one input")
  writeExp #[expRow nA "rustDiagnostic", expRow nA2 "noMainFile"]
  let p2 ← plan
  onlyChanged "(a) added row" p0 p2 [bA]
  -- A row of another kind than `program` for an input of bucket A is also in shard A's part.
  writeExp #[expRow nA "rustDiagnostic", expRowK nA "definition" "noMainFile"]
  let p2k ← plan
  onlyChanged "(a) added row of kind definition" p0 p2k [bA]
  writeExp #[]
  let p3 ← plan
  onlyChanged "(a) removed row" p0 p3 [bA]
  -- (b) bucket B has no rows; adding one changes only shard B.
  writeExp #[expRow nA "rustDiagnostic", expRow nB "noMainFile"]
  let p4 ← plan
  onlyChanged "(b) row added to an empty part" p0 p4 [bB]
  writeExp #[expRow nA "rustDiagnostic"]
  -- (e) a bundle row of bucket B changes only shard B; a corpus header field changes all.
  writeBundle 21 names (fun n => if n == nB then 7 else 0)
  let p5 ← plan
  onlyChanged "(e) bundle row of another shard" p0 p5 [bB]
  writeBundle 22 names (fun _ => 0)
  let p6 ← plan
  onlyChanged "(e) header field" p0 p6 nonEmpty
  -- (f) insert an input in the middle of the corpus: only its own shard changes.
  let newName := "q-inserted"
  let inserted := (names.extract 0 5).push newName ++ names.extract 5 names.size
  writeBundle 21 inserted (fun _ => 0)
  let p7 ← plan
  onlyChanged "(f) inserted input" p0 p7 [bucket newName]
  writeBundle 21 names (fun _ => 0)
  -- The sandbox holds exactly the parts the key names.
  let sandbox := tmpRoot / "shard-sandbox"
  prepareIsolatedInputs sandbox tA.isolatedInputs
  verifyIsolatedInputs sandbox tA.isolatedInputs tA.taskKey (exactSandbox := true)
  let stagedExp ← readFileStrict (sandbox / "scripts/check/fixtures/formal-surface-expectations.json")
  assertEq "sandbox expectations hold bucket A's rows" (canonical stagedExp) (canonical (Json.arr #[expRow nA "rustDiagnostic"]))
  let stagedRows ← IO.mkRef (#[] : Array String)
  let stagedHdr ← streamArrayFile (sandbox / "desugar/named-programs-corpus.json") "inputs" fun _ _ raw => do
    let j ← IO.ofExcept (parseStrict (String.fromUTF8! raw))
    stagedRows.modify (·.push ((j.getObjValAs? String "name").toOption.getD ""))
  assertEq "sandbox corpus holds bucket A's inputs in order" (← stagedRows.get) (names.filter (bucket · == bA))
  assertEq "sandbox corpus keeps the version" ((stagedHdr.get? "version").map canonical) (some "21")
  assertEq "sandbox corpus blanks the whole-corpus annotations" ((stagedHdr.get? "annotations").map canonical) (some "{}")
  -- (d) refusals.
  IO.FS.writeFile (sandbox / "extra.json") "{}\n"
  assertThrows "(d) undeclared sandbox file" "undeclared file"
    (verifyIsolatedInputs sandbox tA.isolatedInputs tA.taskKey (exactSandbox := true))
  -- An upstream artifact staged at an input's path, or at another path, is refused or allowed.
  let inRel := (tA.isolatedInputs[0]!).logicalName
  assertThrows "(d) upstream artifact over an isolated input" "upstream artifact staged over the isolated input"
    (verifyIsolatedInputs sandbox tA.isolatedInputs tA.taskKey (exactSandbox := true) (extraStaged := #[inRel]))
  verifyIsolatedInputs sandbox tA.isolatedInputs tA.taskKey (exactSandbox := true) (extraStaged := #["extra.json"])
  IO.FS.removeFile (sandbox / "extra.json")
  -- A key input that is not an isolated input of the task (for example one an upstream artifact
  -- would fill) is refused.
  let fewer := tA.isolatedInputs.filter (·.logicalName != inRel)
  assertThrows "(d) key input that is not an isolated input" "is not an isolated input of the task"
    (verifyIsolatedInputs sandbox fewer tA.taskKey (exactSandbox := true) (extraStaged := #[inRel]))
  let uncounted := tA.isolatedInputs.push { logicalName := "lakefile.lean", sourcePath := (fakeFormal / "lakefile.lean").toString }
  prepareIsolatedInputs sandbox uncounted
  assertThrows "(d) staged input not in the key" "not counted in the task key"
    (verifyIsolatedInputs sandbox uncounted tA.taskKey)
  IO.FS.removeFile (sandbox / "lakefile.lean")
  let wholeStaged := tA.isolatedInputs.map fun i => { i with slice := none }
  assertThrows "(d) whole file staged where the key names a part" "is counted in the task key as"
    (verifyIsolatedInputs sandbox wholeStaged tA.taskKey)
  IO.FS.writeFile (sandbox / "scripts/check/fixtures/formal-surface-expectations.json") "[]\n"
  assertThrows "(d) changed part" "pre-run input tampered"
    (verifyIsolatedInputs sandbox tA.isolatedInputs tA.taskKey)
  -- The input-mutation test of `named-final` expects the error for the input it tampers with,
  -- which with shards by input name is not a fixed input.
  let some (_, mutNeedles) := FormalPlan.InputMutation.inputMutationReason? "named-final" "tamper-proof-report"
    | throw (IO.userError "[self-test] tamper-proof-report is not registered")
  let tamperedNeedle := FormalPlan.InputMutation.namedFinalProofReportNeedle "golden" nB
  for nd in mutNeedles do
    if (tamperedNeedle.splitOn nd).length < 2 then
      throw (IO.userError s!"[self-test] tamper-proof-report needle '{nd}' is not in the error for the tampered input")
  assertEq "tamper-proof-report expects the error named-final reports for the tampered input" tamperedNeedle
    s!"named-final: shard excluded/outside input (golden, {nB}) has non-null surface run"
  -- (c) orphan rows.
  let corpus : (String × String) → Bool := fun (g, n) => g == "golden" && names.contains n
  let budgetRow (kind : String) (nm : Json) : Json :=
    Json.mkObj [("key", Json.mkObj [("group", toJson "golden"), ("input", toJson "budget-whole-inner"),
      ("kind", toJson kind), ("name", nm)])]
  assertEq "(c) rows of corpus inputs and the budget program row are not orphans"
    (FormalCore.Surface.ExpectationScope.orphanExpectationRow? #[expRow nA "x", budgetRow "program" Json.null] corpus).isSome false
  assertEq "(c) a row of a non-corpus input is an orphan"
    (FormalCore.Surface.ExpectationScope.orphanExpectationRow? #[expRow nA "x", expRow "gone" "x"] corpus).isSome true
  assertEq "(c) a non-program row of budget-whole-inner is an orphan"
    (FormalCore.Surface.ExpectationScope.orphanExpectationRow? #[budgetRow "binding" (toJson "f")] corpus).isSome true
  -- The other parts: a manifest's `named` element, chosen object fields, outOfScope rows.
  let render (doc : Json) (sp : InputSlice.SliceSpec) : Option String :=
    (InputSlice.renderFromDocument doc sp).toOption.map String.fromUTF8!
  let manifest := Json.mkObj [
    ("named", Json.arr #[Json.mkObj [("stem", toJson "a"), ("x", toJson 1)], Json.mkObj [("stem", toJson "b")]]),
    ("programs", Json.arr #[]), ("other", toJson 3)]
  assertEq "named stem part"
    (render manifest (.manifestNamedStem "a"))
    (some (canonical (Json.mkObj [("named", Json.arr #[Json.mkObj [("stem", toJson "a"), ("x", toJson 1)]])]) ++ "\n"))
  assertEq "object fields part"
    (render manifest (.objectFields #["programs", "missing"]))
    (some (canonical (Json.mkObj [("programs", Json.arr #[])]) ++ "\n"))
  let dupManifest := Json.mkObj [("named", Json.arr #[Json.mkObj [("stem", toJson "a")], Json.mkObj [("stem", toJson "a")]])]
  assertEq "duplicate named stem refused"
    ((InputSlice.renderFromDocument dupManifest (.manifestNamedStem "a")).toOption.isSome) false
  let oos := Json.mkObj [("key", Json.mkObj [("group", toJson "g"), ("input", toJson "i"), ("kind", toJson "program"), ("name", Json.null)]),
    ("comparison", toJson "notComparable"), ("reason", toJson "outOfScope"), ("rust", toJson 1)]
  assertEq "outOfScope part keeps key, comparison, reason"
    (render (Json.arr #[oos, expRow nA "x"]) .expectationOutOfScope)
    (some (canonical (Json.arr #[Json.mkObj [
      ("key", Json.mkObj [("group", toJson "g"), ("input", toJson "i"), ("kind", toJson "program"), ("name", Json.null)]),
      ("comparison", toJson "notComparable"), ("reason", toJson "outOfScope")]]) ++ "\n"))

private def testGenCatalog (tmpRoot : System.FilePath) : IO Unit := do
  let catDir := tmpRoot / "cat-test"
  let outDir := catDir / "Exchange" / "standard"
  IO.FS.createDirAll outDir
  let capture := Json.mkObj [
    ("bindings", Json.arr #[
      Json.mkObj [("local", toJson "d0"), ("source", toJson "Benitoite.MyData"), ("kind", toJson "data"), ("public", toJson true)],
      Json.mkObj [("local", toJson "c0"), ("source", toJson "Benitoite.MyData.Mk"), ("kind", toJson "constructor"), ("public", toJson true)],
      Json.mkObj [("local", toJson "a0"), ("source", toJson "Benitoite.MyData#accessor/0"), ("kind", toJson "accessor"), ("public", toJson true)],
      Json.mkObj [("local", toJson "cls0"), ("source", toJson "Benitoite.Trait.Show"), ("kind", toJson "class"), ("public", toJson true)],
      Json.mkObj [("local", toJson "m0"), ("source", toJson "Benitoite.Trait.Show#method/0"), ("kind", toJson "method"), ("label", toJson "show"), ("public", toJson true)],
      Json.mkObj [("local", toJson "f0"), ("source", toJson "Benitoite.Core.id"), ("kind", toJson "function"), ("public", toJson true)]
    ]),
    ("implementations", Json.arr #[
      Json.mkObj [
        ("local", toJson "imp0"), ("class", toJson "cls0"), ("display", toJson "Show[Integer]"),
        ("module", toJson "Core"), ("methods", toJson #["m0"]), ("members", toJson #["mem0"]), ("supers", Json.arr #[])
      ]
    ]),
    ("opaque", Json.arr #[
      Json.mkObj [("id", toJson (0 : Nat)), ("name", toJson "IO.File.Reader"), ("arity", toJson (0 : Nat))]
    ]),
    ("effectAliases", Json.arr #[]), ("operators", Json.arr #[]), ("aliases", Json.arr #[]),
    ("table", Json.mkObj [
      ("prims", Json.arr #[]), ("effects", Json.arr #[]),
      ("statePure", Json.arr #[]), ("effKinds", Json.arr #[]), ("valKinds", Json.arr #[]),
      ("admitsR", Json.arr #[]), ("valContents", Json.arr #[]),
      ("dataDecls", Json.arr #[
        Json.mkObj [
          ("name", toJson "d0"), ("extensible", toJson true), ("package", toJson "std"),
          ("ctors", Json.arr #[Json.mkObj [("name", toJson "c0")]])
        ]
      ])
    ])
  ]
  let bodies := Json.mkObj [
    ("classes", Json.arr #[]), ("constants", Json.arr #[]), ("impls", Json.arr #[]),
    ("records", Json.arr #[
      Json.mkObj [("constructor", toJson "c0"), ("fields", Json.arr #[Json.arr #[toJson "x", Json.mkObj [("opaque", Json.mkObj [("name", toJson "0:[]"), ("ix", toJson "top")])]]])]
    ]),
    ("definitions", Json.arr #[
      Json.mkObj [
        ("name", toJson "Core.id (f0)"),
        ("scope", Json.mkObj [("inScope", Json.mkObj [("surface", Json.mkObj [("package", toJson "app"), ("coverageView", Json.arr #[])])])])
      ]
    ])
  ]
  let keys := Json.mkObj [
    ("primitives", Json.arr #[]), ("effects", Json.arr #[]), ("coreNames", Json.arr #[]), ("outside", Json.arr #[]),
    ("data", Json.arr #[
      Json.mkObj [
        ("source", toJson "Benitoite.MyData"), ("key", toJson "MyData"),
        ("constructors", toJson #["MyData.Mk"]),
        ("accessors", Json.arr #[Json.arr #[toJson (0 : Nat), toJson "MyData.x"]])
      ]
    ])
  ]
  writePretty (catDir / "capture.json") capture
  writePretty (catDir / "bodies.json") bodies
  writePretty (catDir / "keys.json") keys
  let outCatalog := outDir / "catalog.json"
  let rc ← Generators.runGenCatalog (catDir / "capture.json") (catDir / "bodies.json") (catDir / "keys.json") outCatalog
  assertEq "gen-catalog exit 0" rc 0
  let wire ← IO.FS.readFile outCatalog
  let dig := hashString wire
  let digFile ← IO.FS.readFile (catDir / "Exchange" / "StandardDigest.lean")
  if (digFile.splitOn dig).length < 2 then
    throw (IO.userError s!"StandardDigest.lean missing catalog SHA-256 {dig}")

private def testRustCheckAudit (tmpRoot : System.FilePath) : IO Unit := do
  let realRoots ← resolveRoots
  -- Positive: real workspace Rust check closures pass full mod/#[path] runtime-read audit
  let visitedProof ← FormalPlan.RustCheckAudit.auditRustCheckRuntimeReads realRoots.processor "crates/benitoite-cli" "crates/benitoite-cli/examples/answer_proof_queries.rs"
  if visitedProof.size < 2 then
    throw (IO.userError s!"proof-rust-test audit expected >= 2 files in mod/#[path] closure, got {visitedProof.size}")
  let visitedCli ← FormalPlan.RustCheckAudit.auditRustCheckRuntimeReads realRoots.processor "crates/benitoite-cli" "crates/benitoite-cli/tests/cli_process.rs"
  if visitedCli.size < 2 then
    throw (IO.userError s!"formal-check-test audit expected >= 2 files in mod/#[path] closure, got {visitedCli.size}")
  -- Helper: construct a minimal fake Rust workspace with `tests/cli_process.rs` + `tests/cli_process/formal_check.rs`
  let mkFakeWs (sub : String) (cliProcessSrc formalCheckSrc : String) : IO RepoRoots := do
    let fDir := tmpRoot / s!"t1-formal-{sub}"
    let pDir := tmpRoot / s!"t1-proc-{sub}"
    writeTestLimits fDir
    IO.FS.createDirAll (pDir / "crates" / "benitoite-cli" / "tests" / "cli_process")
    IO.FS.writeFile (pDir / "Cargo.toml") "[workspace]\nmembers = [\"crates/benitoite-cli\"]\n"
    IO.FS.writeFile (pDir / "Cargo.lock") "version = 4\n"
    IO.FS.writeFile (pDir / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.95.0\"\n"
    IO.FS.writeFile (pDir / "crates" / "benitoite-cli" / "Cargo.toml") "[package]\nname = \"benitoite-cli\"\nversion = \"0.0.15\"\n"
    IO.FS.writeFile (pDir / "crates" / "benitoite-cli" / "tests" / "cli_process.rs") cliProcessSrc
    IO.FS.writeFile (pDir / "crates" / "benitoite-cli" / "tests" / "cli_process" / "formal_check.rs") formalCheckSrc
    return { formal := fDir, processor := pDir }
  let fcSpec : Catalog.StageSpec := {
    name := "formal-check-test", category := "rust-check",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    rustCheckAuditTargets := [("crates/benitoite-cli", "crates/benitoite-cli/tests/cli_process.rs")],
    cmdTemplate := "cargo", argsTemplate := ["test"], cwdRole := "processor"
  }
  -- Negative: fake `formal_check.rs` with multi-step `.join("../..").join("docs")` MUST block planning
  let rootsBadSub ← mkFakeWs "bad-sub"
    "mod formal_check;\n"
    "use std::path::PathBuf;\nfn f() { let _ = PathBuf::from(env!(\"CARGO_MANIFEST_DIR\")).join(\"../..\").join(\"docs\").join(\"design\"); }\n"
  assertThrows "escaping CARGO_MANIFEST_DIR in formal_check.rs rejected during plan" "escapes workspace members"
    (Prepare.materializeStage rootsBadSub none fcSpec {})
  -- Negative: fake `cli_process.rs` helper function with `.join("../..").join("docs")` MUST block planning
  let rootsBadRoot ← mkFakeWs "bad-root"
    "mod formal_check;\nfn helper() { let _ = std::path::Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"../..\").join(\"docs\"); }\n"
    "fn ok() {}\n"
  assertThrows "escaping CARGO_MANIFEST_DIR in cli_process.rs helper rejected during plan" "escapes workspace members"
    (Prepare.materializeStage rootsBadRoot none fcSpec {})
  -- Negative: dynamic `env::var` path lookup in audited test closure MUST block planning
  let rootsBadEnv ← mkFakeWs "bad-env"
    "mod formal_check;\n"
    "fn f() { let _ = std::env::var(\"OUTSIDE_FILE\"); }\n"
  assertThrows "dynamic env::var in formal_check.rs rejected during plan" "unallowlisted runtime env::var"
    (Prepare.materializeStage rootsBadEnv none fcSpec {})
  -- Two audit roots: each root gets its own source check, and an unallowlisted
  -- `env::var` in the second root is rejected both while planning and when the
  -- plan's checks are re-run before/after execution.
  let twoRootSpec : Catalog.StageSpec := {
    name := "proof-rust-test", category := "rust-check",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    rustCheckAuditTargets := [
      ("crates/benitoite-cli", "crates/benitoite-cli/examples/first.rs"),
      ("crates/benitoite-cli", "crates/benitoite-cli/examples/second.rs")],
    cmdTemplate := "cargo", argsTemplate := ["test"], cwdRole := "processor"
  }
  let rootsTwo ← mkFakeWs "two-roots" "mod formal_check;\n" "fn ok() {}\n"
  let exDir := rootsTwo.processor / "crates" / "benitoite-cli" / "examples"
  IO.FS.createDirAll exDir
  IO.FS.writeFile (exDir / "first.rs") "fn main() {}\n"
  IO.FS.writeFile (exDir / "second.rs") "fn main() {}\n"
  let twoTask ← Prepare.materializeStage rootsTwo none twoRootSpec {}
  let twoAudits := twoTask.sourceChecks.filter (·.kind == "rust-check-audit")
  assertEq "two audit roots give two rust-check-audit source checks"
    (twoAudits.map (·.toolName)).toList
    ["rust-check-audit:proof-rust-test:crates/benitoite-cli/examples/first.rs",
     "rust-check-audit:proof-rust-test:crates/benitoite-cli/examples/second.rs"]
  assertEq "two audit roots: each check carries its own [memberDir, rootFile]"
    (twoAudits.map (·.roots.toList)).toList
    [["crates/benitoite-cli", "crates/benitoite-cli/examples/first.rs"],
     ["crates/benitoite-cli", "crates/benitoite-cli/examples/second.rs"]]
  Runner.verifySourceChecks rootsTwo twoTask.sourceChecks "[self-test pre-run]"
  IO.FS.writeFile (exDir / "second.rs") "fn main() { let _ = std::env::var(\"OUTSIDE_FILE\"); }\n"
  assertThrows "env::var in the second audit root rejected during plan" "unallowlisted runtime env::var"
    (Prepare.materializeStage rootsTwo none twoRootSpec {})
  -- Only the audit checks: the workspace-digest check would fail first on any edit.
  assertThrows "env::var in the second audit root rejected by the pre/post-run re-check" "unallowlisted runtime env::var"
    (Runner.verifySourceChecks rootsTwo twoAudits "[self-test pre-run]")
  IO.FS.writeFile (exDir / "second.rs") "fn main() {}\n"
  IO.FS.writeFile (exDir / "first.rs") "fn main() { let _ = std::env::var(\"OUTSIDE_FILE\"); }\n"
  assertThrows "env::var in the first audit root still rejected during plan" "unallowlisted runtime env::var"
    (Prepare.materializeStage rootsTwo none twoRootSpec {})
  -- Negative: missing test root file MUST fail loudly
  assertThrows "missing Rust test root file rejected" "missing"
    (FormalPlan.RustCheckAudit.auditRustCheckRuntimeReads rootsBadEnv.processor "crates/benitoite-cli" "crates/benitoite-cli/tests/nonexistent_test.rs")
  -- Negative: variable-bound CARGO_MANIFEST_DIR root (modeled on codegen.rs:124 + chained .parent())
  let rootsBadVar ← mkFakeWs "bad-var"
    "mod formal_check;\n"
    "fn f() { let root = std::path::Path::new(env!(\"CARGO_MANIFEST_DIR\")); let _ = root.join(\"../../docs/design\"); }\n"
  assertThrows "variable-bound CARGO_MANIFEST_DIR literal ../../docs rejected" "rust runtime-read audit"
    (Prepare.materializeStage rootsBadVar none fcSpec {})
  let rootsBadVarParent ← mkFakeWs "bad-var-parent"
    "mod formal_check;\n"
    "fn f() { let root = std::path::Path::new(env!(\"CARGO_MANIFEST_DIR\")); let _ = root.parent().unwrap().parent().unwrap().join(\"docs\"); }\n"
  assertThrows "variable-bound CARGO_MANIFEST_DIR .parent() chain escaping workspace rejected" "escapes workspace members"
    (Prepare.materializeStage rootsBadVarParent none fcSpec {})
  -- Negative: function-returned CARGO_MANIFEST_DIR root (modeled on skill_docs.rs:30 + chained .parent())
  let rootsBadFn ← mkFakeWs "bad-fn"
    "mod formal_check;\n"
    "fn crate_dir() -> std::path::PathBuf { std::path::PathBuf::from(env!(\"CARGO_MANIFEST_DIR\")) }\nfn f() { let _ = crate_dir().join(\"../../docs/design/01-spec/01-02-syntax.md\"); }\n"
  assertThrows "function-returned CARGO_MANIFEST_DIR literal ../../docs rejected" "rust runtime-read audit"
    (Prepare.materializeStage rootsBadFn none fcSpec {})
  let rootsBadFnParent ← mkFakeWs "bad-fn-parent"
    "mod formal_check;\n"
    "fn crate_dir() -> std::path::PathBuf { std::path::PathBuf::from(env!(\"CARGO_MANIFEST_DIR\")) }\nfn f() { let _ = crate_dir().parent().unwrap().parent().unwrap().join(\"docs\"); }\n"
  assertThrows "function-returned CARGO_MANIFEST_DIR .parent() chain escaping workspace rejected" "escapes workspace members"
    (Prepare.materializeStage rootsBadFnParent none fcSpec {})
  -- Negative: relative path string literal escaping crate root
  let rootsBadRel ← mkFakeWs "bad-rel"
    "mod formal_check;\n"
    "fn f() { let _ = std::fs::read_to_string(\"../../docs/design/x.md\"); }\n"
  assertThrows "parent-escaping relative path literal rejected" "parent-escaping relative path"
    (Prepare.materializeStage rootsBadRel none fcSpec {})
  -- Negative: concat! and format! combining CARGO_MANIFEST_DIR
  let rootsBadConcat ← mkFakeWs "bad-concat"
    "mod formal_check;\n"
    "fn f() { let _ = concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/../../docs\"); }\n"
  assertThrows "concat! with CARGO_MANIFEST_DIR rejected" "builds dynamic path from CARGO_MANIFEST_DIR"
    (Prepare.materializeStage rootsBadConcat none fcSpec {})
  let rootsBadFormat ← mkFakeWs "bad-format"
    "mod formal_check;\n"
    "fn f() { let _ = format!(\"{}/../../docs\", env!(\"CARGO_MANIFEST_DIR\")); }\n"
  assertThrows "format! with CARGO_MANIFEST_DIR rejected" "builds dynamic path from CARGO_MANIFEST_DIR"
    (Prepare.materializeStage rootsBadFormat none fcSpec {})
  -- Negative: include! escaping workspace members
  let rootsBadInc ← mkFakeWs "bad-inc"
    "mod formal_check;\n"
    "include!(\"../../../docs/outside.rs\");\n"
  assertThrows "include! escaping workspace members rejected" "outside workspace members"
    (Prepare.materializeStage rootsBadInc none fcSpec {})
  -- Positive: Rust module resolution checks <stem>/foo.rs before <parent>/foo.rs for non-mod.rs files
  let rootsModOrder ← mkFakeWs "mod-order"
    "mod formal_check;\n"
    "fn ok() {}\n"
  IO.FS.writeFile (rootsModOrder.processor / "crates" / "benitoite-cli" / "tests" / "formal_check.rs")
    "fn decoy() { let _ = std::env::var(\"DECOY\"); }\n"
  let auditedOrder ← FormalPlan.RustCheckAudit.auditRustCheckRuntimeReads rootsModOrder.processor "crates/benitoite-cli" "crates/benitoite-cli/tests/cli_process.rs"
  assertEq "non-mod.rs resolves stem/formal_check.rs before sibling formal_check.rs"
    (auditedOrder.contains "crates/benitoite-cli/tests/cli_process/formal_check.rs") true
  -- Isolated worktree closure includes tools/derive and excludes out-of-closure docs/
  IO.FS.createDirAll (rootsModOrder.processor / "tools" / "derive" / "examples")
  IO.FS.createDirAll (rootsModOrder.processor / "docs" / "design")
  IO.FS.writeFile (rootsModOrder.processor / "tools" / "derive" / "examples" / "People.bnt") "data People = P\n"
  IO.FS.writeFile (rootsModOrder.processor / "docs" / "design" / "outside.md") "outside\n"
  let (dDerive1, fpsDerive1) ← rustWorkspaceClosure rootsModOrder.processor
  IO.FS.writeFile (rootsModOrder.processor / "tools" / "derive" / "examples" / "People.bnt") "data People = Q\n"
  let (dDerive2, fpsDerive2) ← rustWorkspaceClosure rootsModOrder.processor
  if dDerive1 == dDerive2 then
    throw (IO.userError "editing tools/derive/examples/People.bnt did not change rustWorkspaceClosure digest")
  let isoDir ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor (tmpRoot / "iso-store") dDerive2 fpsDerive2
  assertEq "isolated worktree includes tools/derive/examples/People.bnt"
    (← (isoDir / "tools" / "derive" / "examples" / "People.bnt").pathExists) true
  assertEq "isolated worktree excludes out-of-closure docs/design/outside.md"
    (← (isoDir / "docs" / "design" / "outside.md").pathExists) false
  -- Stray files dropped into a cached isolated worktree (including under target/) MUST trigger clean rebuild
  IO.FS.createDirAll (isoDir / "target")
  IO.FS.writeFile (isoDir / "stray-outside.txt") "stray\n"
  IO.FS.writeFile (isoDir / "target" / "stale.o") "stale\n"
  let isoDir2 ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor (tmpRoot / "iso-store") dDerive2 fpsDerive2
  assertEq "isolated worktree reuse wiped stray-outside.txt"
    (← (isoDir2 / "stray-outside.txt").pathExists) false
  assertEq "isolated worktree reuse wiped target/stale.o"
    (← (isoDir2 / "target" / "stale.o").pathExists) false
  assertEq "isolated worktree still contains tools/derive/examples/People.bnt"
    (← (isoDir2 / "tools" / "derive" / "examples" / "People.bnt").pathExists) true
  -- Dedicated per-test-stage worktree slot is physically separate from the shared read-only slot
  let testSlot ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor (tmpRoot / "iso-store") dDerive2 fpsDerive2 (some "proof-rust-test")
  if testSlot == isoDir2 then
    throw (IO.userError "per-stage test worktree slot must differ from shared read-only worktree slot")
  IO.FS.createDirAll (testSlot / "target")
  IO.FS.writeFile (testSlot / "target" / "test-temp.o") "temp\n"
  let testSlot2 ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor (tmpRoot / "iso-store") dDerive2 fpsDerive2 (some "proof-rust-test")
  assertEq "per-stage test slot wiped target/test-temp.o"
    (← (testSlot2 / "target" / "test-temp.o").pathExists) false
  assertEq "shared read-only worktree untouched when test slot rebuilt"
    (← (isoDir2 / ".closure-digest").pathExists) true
  -- Invalid isolated worktree slot names rejected loudly
  assertThrows "isolated worktree rejects path traversal slot" "invalid isolated worktree slot name"
    (Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor (tmpRoot / "iso-store") dDerive2 fpsDerive2 (some "../escape"))
  assertThrows "isolated worktree rejects slash in slot" "invalid isolated worktree slot name"
    (Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor (tmpRoot / "iso-store") dDerive2 fpsDerive2 (some "bad/slot"))
  -- A slot that is a symbolic link to a correct copy below another parent
  -- (whose `.cargo` configuration the tool check never saw) is refused, not
  -- reused, for the shared slot and a test slot; so is a broken link.
  let linkStore := tmpRoot / "iso-link-store"
  let linkOther := tmpRoot / "iso-link-other"
  IO.FS.createDirAll (linkOther / ".cargo")
  IO.FS.writeFile (linkOther / ".cargo" / "config.toml") "[build]\nrustflags = [\"-Dwarnings\"]\n"
  for slot? in [none, some "proof-rust-test"] do
    let good ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor linkStore dDerive2 fpsDerive2 slot?
    let movedCopy := linkOther / (good.fileName.getD "slot")
    IO.FS.rename good movedCopy
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", movedCopy.toString, good.toString] }
    assertThrows s!"isolated slot {slot?} linking to a copy elsewhere is refused" "is a symbolic link"
      (Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor linkStore dDerive2 fpsDerive2 slot?)
    assertEq s!"isolated slot {slot?}: the linked copy is left alone" (← (movedCopy / ".closure-digest").pathExists) true
    IO.FS.removeFile good
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", (linkOther / "no-such").toString, good.toString] }
    assertThrows s!"isolated slot {slot?} as a broken link is refused" "is a symbolic link"
      (Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor linkStore dDerive2 fpsDerive2 slot?)
    IO.FS.removeFile good
    let again ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor linkStore dDerive2 fpsDerive2 slot?
    assertEq s!"isolated slot {slot?} is a fresh copy in the holder after the link is removed" again good
  -- End-to-end Runner.runTask on a verifyCargoTests stage uses its dedicated slot without touching the shared worktree
  let rtStore := tmpRoot / "iso-runtask-store"
  let sharedIso ← Prepare.ensureIsolatedProcessorWorktree rootsModOrder.processor rtStore dDerive2 fpsDerive2 none
  let rtKey : TaskKey := ({ stage := "proof-rust-test", inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
  let rtTask : PlanTask := {
    id := "proof-rust-test-0000", stage := "proof-rust-test", taskKey := rtKey, taskDigest := rtKey.digest,
    cmd := "/bin/sh",
    args := #["-c", "sleep 0.05; pwd > \"$1/cwd.txt\" && mkdir -p target && echo tmp > target/scratch.o && echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out'", "--", "$OUT"],
    cwdRole := "processor", isolateProcessorWorktree := true, verifyCargoTests := true
  }
  let rtOpts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan", suiteExe := tmpRoot / "dummy-suite",
    machineName := some "machine-a", cargoTargetDir := some (tmpRoot / "rt-cargo")
  }
  let (rtRes, _) ← Runner.runTask rootsModOrder rtStore rtTask rtOpts
  assertEq "runTask verifyCargoTests task passes" rtRes.status "passed"
  let rtCwd := (← IO.FS.readFile (taskArtifactsDir rtStore rtTask.taskDigest / "cwd.txt")).trimAscii.toString
  let expectedSlotSuffix := s!"-proof-rust-test"
  if !rtCwd.endsWith expectedSlotSuffix then
    throw (IO.userError s!"runTask verifyCargoTests ran in '{rtCwd}', expected suffix '{expectedSlotSuffix}'")
  assertEq "runTask verifyCargoTests cleaned target/scratch.o in its dedicated slot"
    (← (System.FilePath.mk rtCwd / "target" / "scratch.o").pathExists) false
  let (sharedDigAfter, _) ← rustWorkspaceClosure sharedIso
  assertEq "shared read-only worktree closure intact after runTask test stage" sharedDigAfter dDerive2
  let _ := fpsDerive1

private def testLimitsAndNonReusablePolicy (tmpRoot : System.FilePath) : IO Unit := do
  let realRoots ← resolveRoots
  -- positive: real FormalPlan/limits.json loads cleanly and covers ALL known stages in Catalog!
  let realCfg ← Prepare.loadLimitsConfig realRoots.formal
  for st in Catalog.allKnownStageNames do
    let _ ← IO.ofExcept (Prepare.resolveStageLimits realCfg st)
  -- negative: missing limits.json fails loudly
  assertThrows "missing limits.json rejected" "required limits configuration not found"
    (Prepare.loadLimitsConfig (tmpRoot / "no-limits-dir"))
  -- negative: unknown memoryRole fails loudly
  let badRoleDir := tmpRoot / "lim-bad-role"
  IO.FS.createDirAll (badRoleDir / "FormalPlan")
  IO.FS.writeFile (badRoleDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":60,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"Lean\"}}}\n"
  assertThrows "unknown memoryRole rejected" "unknown memoryRole"
    (Prepare.loadLimitsConfig badRoleDir)
  -- negative: unknown stage name in stageOverrides fails loudly
  let badStageDir := tmpRoot / "lim-bad-stage"
  IO.FS.createDirAll (badStageDir / "FormalPlan")
  IO.FS.writeFile (badStageDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":60,\"stageOverrides\":{\"typo-stage-xyz\":{\"memoryRole\":\"lean\"}}}\n"
  assertThrows "unknown stage name in stageOverrides rejected" "unknown stage name"
    (Prepare.loadLimitsConfig badStageDir)
  -- negative: stage missing from stageOverrides fails loudly in resolveStageLimits
  let partialDir := tmpRoot / "lim-partial"
  IO.FS.createDirAll (partialDir / "FormalPlan")
  IO.FS.writeFile (partialDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":60,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\"}}}\n"
  let partialCfg ← Prepare.loadLimitsConfig partialDir
  assertThrows "missing stage entry rejected by resolveStageLimits" "missing from FormalPlan/limits.json"
    (IO.ofExcept (Prepare.resolveStageLimits partialCfg "coverage-total"))
  -- negative: missing perCaseTimeoutSec in limits.json rejected loudly (no silent default)
  let noPctDir := tmpRoot / "lim-missing-pct"
  IO.FS.createDirAll (noPctDir / "FormalPlan")
  IO.FS.writeFile (noPctDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\"}}}\n"
  assertThrows "missing perCaseTimeoutSec rejected" "perCaseTimeoutSec"
    (Prepare.loadLimitsConfig noPctDir)
  -- perCaseTimeoutSec == 0 rejected loudly, and changing perCaseTimeoutSec updates expanded arg without altering TaskKey.digest
  let zeroPctDir := tmpRoot / "lim-zero-pct"
  IO.FS.createDirAll (zeroPctDir / "FormalPlan")
  IO.FS.writeFile (zeroPctDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":0,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\"}}}\n"
  assertThrows "perCaseTimeoutSec=0 rejected" "perCaseTimeoutSec"
    (Prepare.loadLimitsConfig zeroPctDir)
  let pctDir := tmpRoot / "lim-pct"
  IO.FS.createDirAll (pctDir / "FormalPlan")
  IO.FS.writeFile (pctDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":45,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\"}}}\n"
  let pctSpec : Catalog.StageSpec := { name := "policy-selftest", category := "fast-formal", cmdTemplate := "echo", argsTemplate := ["--per-case-timeout", "$PER_CASE_TIMEOUT"] }
  let pctRoots : RepoRoots := { formal := pctDir, processor := tmpRoot }
  let pctT1 ← Prepare.materializeStage pctRoots none pctSpec {}
  assertEq "perCaseTimeoutSec=45 expanded into args" pctT1.args #["--per-case-timeout", "45"]
  IO.FS.writeFile (pctDir / "FormalPlan" / "limits.json")
    "{\"memoryRoles\":{\"lean\":8589934592},\"defaultTimeoutSec\":300,\"perCaseTimeoutSec\":90,\"stageOverrides\":{\"policy-selftest\":{\"memoryRole\":\"lean\"}}}\n"
  let pctT2 ← Prepare.materializeStage pctRoots none pctSpec {}
  assertEq "perCaseTimeoutSec=90 expanded into args" pctT2.args #["--per-case-timeout", "90"]
  assertEq "changing perCaseTimeoutSec does NOT change TaskKey.digest" pctT1.taskDigest pctT2.taskDigest
  -- Verify non-reusable policy across ALL mandatoryFullStages: ONLY build stages are neverReuse;
  -- all non-build stages are CAS-reusable (and forced fresh under --fresh).
  for st in Catalog.mandatoryFullStages do
    let actual := Prepare.isNonReusableStageName st
    let expected := Prepare.buildStageNames.contains st
    assertEq s!"mandatory stage '{st}' non-reusable policy" actual expected
  for st in ["lean-build", "build-formalSuite", "proof-rust-build", "build-cli"] do
    assertEq s!"build stage '{st}' must be non-reusable" (Prepare.isNonReusableStageName st) true
  for st in ["record-projection", "proof-recheck", "surface-all", "entry-acceptance", "named-final",
             "p1-scope", "range-sources", "interval", "interval-vm", "list-value-length",
             "proof-rust-clippy", "proof-rust-test", "formal-check-test", "coverage-total",
             "coverage", "coverage-views", "width-independent", "range-independent",
             "refinement-axioms", "check-axioms", "standard-preparation", "resource-preparation",
             "resource-compare"] do
    assertEq s!"non-build stage '{st}' is CAS-reusable" (Prepare.isNonReusableStageName st) false
  -- verifyLeanBuildOutput requires jobs >= 1 and rejects 0 jobs / sorry
  assertThrows "verifyLeanBuildOutput rejects 0 jobs" "0 jobs"
    (IO.ofExcept (LeanBuildEval.verifyLeanBuildOutput "lean-build" "Build completed successfully (0 jobs)." ""))
  assertThrows "verifyLeanBuildOutput rejects sorry" "sorry"
    (IO.ofExcept (LeanBuildEval.verifyLeanBuildOutput "lean-build" "declaration uses 'sorry'\nBuild completed successfully (5 jobs)." ""))
  -- A replayed (cached) build log still carries its warnings; a replayed `sorry`
  -- warning after the `Replayed` line must be rejected, and a clean replay passes.
  assertThrows "verifyLeanBuildOutput rejects replayed sorry" "sorry"
    (IO.ofExcept (LeanBuildEval.verifyLeanBuildOutput "check-build"
      "⚠ [2/3] Replayed Probe\nwarning: Probe.lean:1:8: declaration uses `sorry`\nBuild completed successfully (3 jobs)." ""))
  let _ ← IO.ofExcept (LeanBuildEval.verifyLeanBuildOutput "check-build"
    "⚠ [2/3] Replayed Probe\nBuild completed successfully (3 jobs)." "")
  -- CLI numeric options are strict: a bad `--jobs` / `--probe` value is a usage
  -- error (exit 2 naming the option), never silently a default. Exercised through
  -- this executable itself, as a user would run it.
  let cliRoots ← resolveRoots
  let appPath ← IO.appPath
  let cliCases : List (List String × String) := [
    (["run", "--plan", "/nonexistent-plan.json", "--jobs", "0"], "--jobs"),
    (["run", "--plan", "/nonexistent-plan.json", "--jobs", "abc"], "--jobs"),
    (["gen-budget", (tmpRoot / "gen-budget-out").toString, "--probe", "abc"], "--probe"),
    (["check-build", "extra"], "check-build"),
    (["input-mutation-test", "--bundle", "/nonexistent-bundle",
      "--work", (tmpRoot / "mutation-guard-work").toString,
      "--only", "certificate-scan", "--only", "bogus-stage"], "--only")
  ]
  for (cliArgs, needle) in cliCases do
    let r ← runSimple {
      cmd := appPath.toString
      args := cliArgs.toArray
      cwd := some cliRoots.formal
      env := #[
        ("BENITOITE_REPO", some cliRoots.processor.toString),
        ("BENITOITE_FORMAL_REPO", some cliRoots.formal.toString)
      ]
    }
    if r.exitCode != 2 || (r.stderr.splitOn needle).length <= 1 then
      throw (IO.userError
        s!"CLI strictness case {cliArgs} expected exit 2 mentioning '{needle}', got exit={r.exitCode} stderr={r.stderr}")
  -- Input-unchanged guard of `input-mutation-test`: snapshot the staged real inputs,
  -- then change one of them in place on the real side (as a stage writing through
  -- its sandbox hardlink would); the guard must report exactly that path, and must
  -- report nothing while the inputs are unchanged.
  let guardRoot := tmpRoot / "mutation-guard-real"
  IO.FS.createDirAll (guardRoot / "sub")
  IO.FS.writeFile (guardRoot / "a.txt") "alpha\n"
  IO.FS.writeFile (guardRoot / "sub" / "b.txt") "beta\n"
  let guardInputs := [guardRoot / "a.txt", guardRoot / "sub"]
  let guardBefore ← FormalPlan.InputMutation.snapshotInputs guardInputs
  let guardSame ← FormalPlan.InputMutation.snapshotInputs guardInputs
  assertEq "mutation guard sees unchanged inputs"
    (FormalPlan.InputMutation.changedInputPaths guardBefore guardSame) []
  IO.FS.writeFile (guardRoot / "a.txt") "tampered\n"
  let guardAfter ← FormalPlan.InputMutation.snapshotInputs guardInputs
  assertEq "mutation guard detects a changed real input"
    (FormalPlan.InputMutation.changedInputPaths guardBefore guardAfter)
    [(guardRoot / "a.txt").toString]
  -- Unknown exchange roles are rejected loudly; known roles resolve.
  assertThrows "unknown exchange role rejected" "unknown exchange document role"
    (IO.ofExcept (exchangeVersionForRole "nonexistent-role"))
  let _ ← IO.ofExcept (exchangeVersionForRole "corpus")
  -- The plan's exchange versions: corpus 29 (corpus 21 is rejected), proof queries and responses 5.
  assertEq "corpus exchange version is 29" (← IO.ofExcept (exchangeVersionForRole "corpus")) 29
  assertEq "proof query exchange version is 5" (← IO.ofExcept (exchangeVersionForRole "proofQueries")) 5
  assertEq "proof response exchange version is 5" (← IO.ofExcept (exchangeVersionForRole "proofResponses")) 5
  -- The real proof query, response, and index documents that Lean wrote pass the version check that
  -- the proof exchange applies (queries and responses at the plan's version, the index envelope at 1);
  -- the same documents at version 1 are rejected.
  let fxDir := (← resolveRoots).formal / "scripts" / "check" / "fixtures"
  for (role, file) in [("proofQueries", "proof-queries-v5.json"), ("proofResponses", "proof-responses-v5.json")] do
    let want ← IO.ofExcept (exchangeVersionForRole role)
    let doc ← FormalCore.Json.Strict.readFileStrict (fxDir / file)
    assertEq s!"{file} passes the {role} version" ((doc.getObjValAs? Nat "version").toOption == some want) true
    let old := doc.setObjVal! "version" (toJson (1 : Nat))
    assertEq s!"{file} at version 1 is rejected" ((old.getObjValAs? Nat "version").toOption == some want) false
  let idxDoc ← FormalCore.Json.Strict.readFileStrict (fxDir / "proof-queries-index-v1.json")
  assertEq "proof query index envelope is at the index version" ((idxDoc.getObjValAs? Nat "version").toOption) (some FormalCore.Repo.Roots.proofIndexVersion)
  assertEq "proof query index has runs" ((idxDoc.getObjVal? "runs").toOption.isSome) true
  -- Verify OS SHA-256 fast path (>= 1 MiB) matches pure-Lean SHA-256 bit-for-bit
  let bigFile := tmpRoot / "sha-big-1m.bin"
  let chunk := String.ofList (List.replicate 1024 'A')
  let mut buf := ByteArray.empty
  for _ in [:1100] do
    buf := buf ++ chunk.toUTF8
  IO.FS.writeBinFile bigFile buf
  let (szOs, hexOs) ← hashFile bigFile
  let (szPure, hexPure) ← hashFilePureLean bigFile
  assertEq "large-file SHA-256 size matches pure Lean" szOs szPure
  assertEq "large-file SHA-256 digest matches pure Lean" hexOs hexPure

private def testProcessGroupTimeoutAndOom (tmpRoot : System.FilePath) : IO Unit := do
  let store := tmpRoot / "pg-store"
  let fakeProc := tmpRoot / "pg-proc"
  IO.FS.createDirAll fakeProc
  let fakeRoots : RepoRoots := { formal := tmpRoot, processor := fakeProc }
  writeTestLimits tmpRoot
  let opts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan"
    suiteExe := tmpRoot / "dummy-suite"
    machineName := some "machine-a"
  }
  -- Grandchild holding stdout open (`sleep 30 & wait`) MUST be killed promptly on timeout
  let tKey : TaskKey := ({ stage := "grandchild-timeout", inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
  let tTask : PlanTask := {
    id := "grandchild-timeout-0000", stage := "grandchild-timeout", timeoutSec := 1,
    taskKey := tKey, taskDigest := tKey.digest,
    cmd := "/bin/sh", args := #["-c", "sleep 30 & wait"], cwdRole := "sandbox"
  }
  let t0 ← IO.monoMsNow
  let (rTout, _) ← Runner.runTask fakeRoots store tTask opts
  let elapsed := (← IO.monoMsNow) - t0
  assertEq "grandchild timeout fails" rTout.status "failed"
  assertEq "grandchild timeout NOT cached in CAS" (← lookupPassed store tTask.taskDigest tTask.taskKey).isNone true
  if elapsed > 8000 then
    throw (IO.userError s!"grandchild timeout hung waiting on stdout pipe ({elapsed}ms > 8000ms)")
  -- True grandchild (`_oom-child ... & wait`, this executable allocating itself)
  -- allocating > 35 MiB under 25 MiB limit MUST be killed for OOM & NOT cached in CAS.
  -- Fails loudly (never silently skips) if process-tree RSS measurement is unavailable.
  match ← probeProcessMeasurement with
  | .error err =>
    throw (IO.userError s!"grandchild OOM test failed because process-tree RSS measurement is unavailable: {err}")
  | .ok () =>
    let appPath ← IO.appPath
    let oomKey : TaskKey := ({ stage := "grandchild-oom", inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
    let oomTask : PlanTask := {
      id := "grandchild-oom-0000", stage := "grandchild-oom",
      memoryLimitBytes := some (25 * 1024 * 1024), timeoutSec := 15,
      taskKey := oomKey, taskDigest := oomKey.digest,
      cmd := "/bin/sh",
      args := #["-c", "\"$1\" _oom-child 70 10 & wait", "--", appPath.toString],
      cwdRole := "sandbox"
    }
    let (rOom, _) ← Runner.runTask fakeRoots store oomTask opts
    assertEq "grandchild OOM fails" rOom.status "failed"
    assertEq "grandchild OOM reason" rOom.failureReason (some "memory limit exceeded (OOM)")
    assertEq "grandchild OOM NOT cached in CAS" (← lookupPassed store oomTask.taskDigest oomTask.taskKey).isNone true
    IO.println s!" [oom-check] true grandchild OOM verified (peakRss={rOom.peakRssBytes})"

def testSemanticEvidenceCheck (tmpRoot : System.FilePath) : IO Unit := do
  let root := tmpRoot / "evidence-semantic"
  let fRoot := root / "formal"
  let pRoot := root / "processor"
  IO.FS.createDirAll (fRoot / "scripts" / "check" / "fixtures")
  IO.FS.createDirAll (fRoot / "exchange" / "desugar_export")
  IO.FS.createDirAll (fRoot / "Benitoite" / "Exchange" / "standard")
  IO.FS.createDirAll (pRoot / "crates" / "benitoite-cli" / "testdata" / "sample")
  IO.FS.createDirAll (pRoot / "crates" / "benitoite-cli" / "testdata" / "nomain_dir")
  IO.FS.createDirAll (pRoot / "crates" / "benitoite-cli" / "tests" / "desugar_export")
  IO.FS.createDirAll (pRoot / "docs" / "notes")
  IO.FS.writeFile (fRoot / "scripts" / "check" / "fixtures" / "formal-surface-approval.md") "# Approval ledger\n"
  IO.FS.writeFile (pRoot / "docs" / "notes" / "old.md") "# Old doc\n"
  let roots : RepoRoots := { formal := fRoot, processor := pRoot }
  let dummySha := String.ofList (List.replicate 64 'a')
  let mkLoc (src : String) (st en : Nat) : Json :=
    Json.mkObj [("source", Json.str src), ("start", toJson st), ("end", toJson en), ("path", Json.null), ("index", Json.null)]
  let mkEv (repo path : String) (bytes : Nat := 1) : Json :=
    Json.mkObj [("repo", Json.str repo), ("path", Json.str path), ("bytes", toJson bytes), ("sha256", Json.str dummySha)]
  let mkApp (dRepo dPath : String) : Json :=
    Json.mkObj [("date", Json.str "2026-11-25"), ("reviewer", Json.str "取りまとめと独立のレビュー"),
                ("decision", Json.mkObj [("repo", Json.str dRepo), ("path", Json.str dPath)])]
  let mkDiagLine (sev code file : String) (st en : Nat) (msg : String) : String :=
    Json.compress (Json.mkObj [
      ("severity", Json.str sev), ("code", Json.str code), ("message", Json.str msg),
      ("primary", Json.mkObj [
        ("file", Json.str file),
        ("start", Json.mkObj [("offset", toJson st)]),
        ("end", Json.mkObj [("offset", toJson en)])
      ])
    ])

  -- Write fixture files for all evidence kinds (note bytes/sha intentionally differ from dummySha!)
  let diagRel := "crates/benitoite-cli/testdata/sample/err.diag.json"
  let modeRel := "crates/benitoite-cli/testdata/sample/err.mode"
  let bntRel := "crates/benitoite-cli/testdata/sample/frag.bnt"
  let fragModeRel := "crates/benitoite-cli/testdata/sample/frag.mode"
  let nomainModeRel := "crates/benitoite-cli/testdata/nomain_dir.mode"
  let routingRel := "crates/benitoite-cli/tests/desugar_export/routing-manifest.json"
  IO.FS.writeFile (pRoot / diagRel)
    (mkDiagLine "warning" "W0001" "testdata/sample/err.bnt" 0 3 "warn" ++ "\n" ++
     mkDiagLine "error" "E0401" "testdata/sample/err.bnt" 10 20 "reworded diagnostic message and help" ++ "\n")
  IO.FS.writeFile (pRoot / modeRel) "check\n"
  IO.FS.writeFile (pRoot / bntRel) "fn main() -> Int { 1 + 2 + 3 + 4 }\n"
  IO.FS.writeFile (pRoot / fragModeRel) "fmt-check\n"
  IO.FS.writeFile (pRoot / nomainModeRel) "run\n"
  writePretty (pRoot / routingRel) (Json.arr #[
    Json.mkObj [("group", Json.str "golden"), ("name", Json.str "testdata/sample/frag.bnt"),
                ("excluded", Json.arr #[Json.str "Some(E0469): fragment", Json.str "Some(E0414): missing main"])],
    Json.mkObj [("group", Json.str "golden"), ("name", Json.str "testdata/nomain_dir"),
                ("excluded", Json.arr #[Json.str "entry: NoMainFile testdata/nomain_dir"])]
  ])
  writePretty (fRoot / "scripts" / "check" / "fixtures" / "formal-fragment-rejections.json") (Json.arr #[
    Json.mkObj [("input", Json.str "testdata/sample/frag.bnt"), ("code", Json.str "E0469"),
                ("location", mkLoc "testdata/sample/frag.bnt" 3 10), ("reason", Json.str "fragment reason")]
  ])
  writePretty (fRoot / "scripts" / "check" / "fixtures" / "formal-fragment-order-approval.json") (Json.arr #[
    Json.mkObj [("input", Json.str "testdata/sample/frag.bnt"), ("firstCode", Json.str "E0469"),
                ("codes", Json.arr #[Json.str "E0469", Json.str "E0414"]),
                ("approvalDate", Json.str "2026-11-25"), ("reason", Json.str "ordered")]
  ])
  writePretty (fRoot / "scripts" / "check" / "fixtures" / "formal-budget-rejection-evidence.json") (Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "budget-whole-inner"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "expectedRejection"), ("reason", Json.str "budgetExceeded"), ("exitCode", toJson (1 : Nat)),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0519"), ("location", Json.null)]),
    ("lean", Json.mkObj [
      ("status", Json.str "rejected"), ("code", Json.str "E0519"), ("location", Json.null),
      ("ok", Json.bool false),
      ("cover", Json.mkObj [("reason", Json.str "budgetExceeded"), ("key", Json.mkObj [("definition", Json.str "fn:43"), ("surfacePreorder", toJson (82481 : Nat))])])
    ]),
    ("scopeRuns", Json.arr #[Json.mkObj [
      ("key", Json.mkObj [("definition", Json.str "fn:43"), ("surfacePreorder", toJson (0 : Nat))]),
      ("at", Json.mkObj [("stopped", Json.mkObj [("scope", Json.str "whole"), ("resource", Json.str "operations")]), ("wholeOperations", toJson (65536 : Nat))])
    ]])
  ])
  writePretty (fRoot / "exchange" / "desugar_export" / "exchange-manifest.json") (Json.mkObj [
    ("programs", Json.arr #[
      Json.mkObj [("group", Json.str "golden"), ("name", Json.str "testdata/sample/out.bnt"),
                  ("p1Outside", Json.arr #[Json.str "IO.Http.get"])]
    ]),
    ("p1OutsideByGroup", Json.mkObj [])
  ])
  writePretty (fRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json") (Json.mkObj [
    ("outside", Json.arr #[Json.str "IO.Http.get"]),
    ("definitions", Json.arr #[])
  ])

  let goodDiagRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/sample/err.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0401"), ("location", mkLoc "testdata/sample/err.bnt" 10 20)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic"),
    ("evidence", Json.arr #[mkEv "processor" diagRel 999999, mkEv "processor" modeRel 999999]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]
  let goodFragRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/sample/frag.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0469"), ("location", mkLoc "testdata/sample/frag.bnt" 3 10)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic"),
    ("evidence", Json.arr #[
      mkEv "formal" "scripts/check/fixtures/formal-fragment-rejections.json",
      mkEv "formal" "scripts/check/fixtures/formal-fragment-order-approval.json",
      mkEv "processor" routingRel, mkEv "processor" fragModeRel, mkEv "processor" bntRel
    ]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]
  let goodNoMainRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/nomain_dir"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.null), ("location", Json.null)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "noMainFile"),
    ("evidence", Json.arr #[mkEv "processor" routingRel, mkEv "processor" nomainModeRel]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]
  let goodOutsideRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/sample/out.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "notComparable"),
    ("rust", Json.mkObj [("status", Json.str "accepted"), ("code", Json.null), ("location", Json.null)]),
    ("lean", Json.mkObj [("status", Json.str "outOfScope"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "outOfScope"),
    ("evidence", Json.arr #[
      mkEv "formal" "exchange/desugar_export/exchange-manifest.json",
      mkEv "formal" "Benitoite/Exchange/standard/catalog.json"
    ]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]
  let goodBudgetRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "budget-whole-inner"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "expectedRejection"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0519"), ("location", Json.null)]),
    ("lean", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0519"), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "budgetExceeded"),
    ("evidence", Json.arr #[mkEv "formal" "scripts/check/fixtures/formal-budget-rejection-evidence.json"]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]

  -- Positive: all 5 evidence categories pass despite mismatched bytes/sha256 & reworded diag message
  let expGood := fRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  writePretty expGood (Json.arr #[goodDiagRow, goodFragRow, goodNoMainRow, goodOutsideRow, goodBudgetRow])
  let (cPos, dPos, errPos) ← Checks.checkEvidenceFile roots expGood
  assertEq "semantic evidence positive: refs count" cPos 12
  assertEq "semantic evidence positive: decisions count" dPos 1
  if !errPos.isEmpty then
    throw (IO.userError s!"semantic evidence positive failed unexpectedly: {errPos.toList}")

  let assertErrContainsMsg (label needle : String) (errs : Array String) : IO Unit := do
    let joined := String.intercalate " | " errs.toList
    if !errs.any (fun e => (e.splitOn needle).length > 1) then
      throw (IO.userError s!"{label}: expected error containing '{needle}', got: {joined}")

  -- Negative 1: .diag.json code mutated (E0401 -> E0402)
  IO.FS.writeFile (pRoot / diagRel)
    (mkDiagLine "error" "E0402" "testdata/sample/err.bnt" 10 20 "changed code" ++ "\n")
  let (_, _, errCode) ← Checks.checkEvidenceFile roots expGood
  assertErrContainsMsg "semantic evidence neg1 (diag code mismatch)" "diagnostic code mismatch" errCode

  -- Negative 2: .diag.json primary location mutated (10..20 -> 11..20)
  IO.FS.writeFile (pRoot / diagRel)
    (mkDiagLine "error" "E0401" "testdata/sample/err.bnt" 11 20 "changed location" ++ "\n")
  let (_, _, errLoc) ← Checks.checkEvidenceFile roots expGood
  assertErrContainsMsg "semantic evidence neg2 (diag primary location mismatch)" "primary location mismatch" errLoc

  -- Negative 3: .diag.json rejected diagnostic changed to accepted (warning only, no errors)
  IO.FS.writeFile (pRoot / diagRel)
    (mkDiagLine "warning" "W0001" "testdata/sample/err.bnt" 10 20 "accepted with warning only" ++ "\n")
  let (_, _, errAcc) ← Checks.checkEvidenceFile roots expGood
  assertErrContainsMsg "semantic evidence neg3 (diag rejected -> accepted)" "contains no error diagnostics" errAcc

  -- Restore valid diag.json for remaining negatives
  IO.FS.writeFile (pRoot / diagRel)
    (mkDiagLine "error" "E0401" "testdata/sample/err.bnt" 10 20 "restored" ++ "\n")

  -- Negative 4: approval.decision pointing under processor:docs/ (and case-insensitive processor:Docs/)
  let expBadDec := root / "exp-bad-decision.json"
  let badDecRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/sample/err.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0401"), ("location", mkLoc "testdata/sample/err.bnt" 10 20)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic"),
    ("evidence", Json.arr #[mkEv "processor" diagRel, mkEv "processor" modeRel]),
    ("approval", mkApp "processor" "Docs/notes/old.md")
  ]
  writePretty expBadDec (Json.arr #[badDecRow])
  let (_, _, errDec) ← Checks.checkEvidenceFile roots expBadDec
  assertErrContainsMsg "semantic evidence neg4 (processor:Docs/ approval decision)" "forbidden processor docs reference" errDec

  -- Negative 5: evidence pointing under processor:docs/
  let expBadEvDocs := root / "exp-bad-ev-docs.json"
  let badEvDocsRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/sample/err.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0401"), ("location", mkLoc "testdata/sample/err.bnt" 10 20)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic"),
    ("evidence", Json.arr #[mkEv "processor" "docs/notes/old.md"]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]
  writePretty expBadEvDocs (Json.arr #[badEvDocsRow])
  let (_, _, errEvDocs) ← Checks.checkEvidenceFile roots expBadEvDocs
  assertErrContainsMsg "semantic evidence neg5 (processor:docs/ evidence)" "forbidden processor docs reference" errEvDocs

  -- Negative 6: missing evidence file
  let expMissingEv := root / "exp-missing-ev.json"
  let missingEvRow : Json := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/sample/err.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0401"), ("location", mkLoc "testdata/sample/err.bnt" 10 20)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic"),
    ("evidence", Json.arr #[mkEv "processor" "crates/benitoite-cli/testdata/sample/does-not-exist.diag.json"]),
    ("approval", mkApp "formal" "scripts/check/fixtures/formal-surface-approval.md")
  ]
  writePretty expMissingEv (Json.arr #[missingEvRow])
  let (_, _, errMissing) ← Checks.checkEvidenceFile roots expMissingEv
  assertErrContainsMsg "semantic evidence neg6 (missing evidence file)" "does-not-exist.diag.json" errMissing

  -- Negative 7: invalid .mode content
  IO.FS.writeFile (pRoot / modeRel) "invalid-mode\n"
  let (_, _, errMode) ← Checks.checkEvidenceFile roots expGood
  assertErrContainsMsg "semantic evidence neg7 (invalid .mode content)" "invalid mode 'invalid-mode'" errMode
  IO.FS.writeFile (pRoot / modeRel) "check\n"

  -- Negative 8: fragment-order trailing code mismatch against routing-manifest excluded
  writePretty (pRoot / routingRel) (Json.arr #[
    Json.mkObj [("group", Json.str "golden"), ("name", Json.str "testdata/sample/frag.bnt"),
                ("excluded", Json.arr #[Json.str "Some(E0469): fragment", Json.str "Some(E0999): wrong"])],
    Json.mkObj [("group", Json.str "golden"), ("name", Json.str "testdata/nomain_dir"),
                ("excluded", Json.arr #[Json.str "entry: NoMainFile testdata/nomain_dir"])]
  ])
  let (_, _, errOrder) ← Checks.checkEvidenceFile roots expGood
  assertErrContainsMsg "semantic evidence neg8 (fragment order full codes mismatch)" "differ from routing-manifest excluded" errOrder

  -- Negative 9: `.mode` evidence whose path belongs to another input
  let otherModeRel := "crates/benitoite-cli/testdata/sample/other.mode"
  IO.FS.writeFile (pRoot / otherModeRel) "check\n"
  let expModePath := root / "exp-mode-path.json"
  writePretty expModePath (Json.arr #[goodDiagRow.setObjVal! "evidence" (Json.arr #[mkEv "processor" diagRel, mkEv "processor" otherModeRel])])
  let (_, _, errModePath) ← Checks.checkEvidenceFile roots expModePath
  assertErrContainsMsg "semantic evidence neg9 (.mode path of another input)" "does not correspond to input" errModePath

  -- Negative 10: `.mode` evidence on a row whose reason does not use `.mode` facts
  let expModeReason := root / "exp-mode-reason.json"
  writePretty expModeReason (Json.arr #[goodDiagRow.setObjVal! "reason" (Json.str "outOfScope")])
  let (_, _, errModeReason) ← Checks.checkEvidenceFile roots expModeReason
  assertErrContainsMsg "semantic evidence neg10 (.mode evidence for unknown reason)" "unexpected .mode evidence for reason 'outOfScope'" errModeReason

  -- Negatives 11-13: budget evidence `scopeRuns` empty, missing the cover definition, or not stopped on whole operations
  let budgetRel := fRoot / "scripts" / "check" / "fixtures" / "formal-budget-rejection-evidence.json"
  let budgetGood ← readFileStrict budgetRel
  let expBudget := root / "exp-budget.json"
  writePretty expBudget (Json.arr #[goodBudgetRow])
  let budgetRun (definition : String) (stopped : Json) : Json := Json.mkObj [
    ("key", Json.mkObj [("definition", Json.str definition), ("surfacePreorder", toJson (0 : Nat))]),
    ("at", Json.mkObj [("stopped", stopped), ("wholeOperations", toJson (65536 : Nat))])]
  let wholeOps := Json.mkObj [("scope", Json.str "whole"), ("resource", Json.str "operations")]
  for (label, runs, needle) in [
      ("neg11 (empty scopeRuns)", (#[] : Array Json), "scopeRuns must be non-empty"),
      ("neg12 (scopeRuns without the cover definition)", #[budgetRun "fn:44" wholeOps], "missing entry for cover definition 'fn:43'"),
      ("neg13 (scopeRuns not stopped on whole operations)",
        #[budgetRun "fn:43" (Json.mkObj [("scope", Json.str "definition"), ("resource", Json.str "operations")])],
        "did not stop on whole operations")] do
    writePretty budgetRel (budgetGood.setObjVal! "scopeRuns" (Json.arr runs))
    let (_, _, errBudget) ← Checks.checkEvidenceFile roots expBudget
    assertErrContainsMsg s!"semantic evidence {label}" needle errBudget
  writePretty budgetRel budgetGood
  let (_, _, errBudgetOk) ← Checks.checkEvidenceFile roots expBudget
  if !errBudgetOk.isEmpty then
    throw (IO.userError s!"restored budget evidence failed unexpectedly: {errBudgetOk.toList}")

  -- Negative 14: the `noMainFileDirs` snapshot (part of the `check-evidence` key) changes when `main.bnt` appears
  let snapBefore ← Checks.snapshotNoMainFileDirs roots
  let addedMain := pRoot / "crates" / "benitoite-cli" / "testdata" / "nomain_dir" / "main.bnt"
  IO.FS.writeFile addedMain "fn main() -> Unit { }\n"
  let snapAfter ← Checks.snapshotNoMainFileDirs roots
  IO.FS.removeFile addedMain
  if canonical snapBefore == canonical snapAfter then
    throw (IO.userError "noMainFileDirs snapshot did not change after adding main.bnt")
  let snapRestored ← Checks.snapshotNoMainFileDirs roots
  assertEq "noMainFileDirs snapshot restored after removing main.bnt" (canonical snapRestored) (canonical snapBefore)

/-- Suite 16: Upstream directory & multi-artifact CAS staging + tamper rejection, and
    process memory measurement failure guard (`memoryMeasured == false` when RSS measurement fails). -/
private def testUpstreamDirStagingAndMemoryGuard (tmpRoot : System.FilePath) : IO Unit := do
  -- Part A: Upstream directory & multi-artifact CAS staging + corruption rejection
  let root := tmpRoot / "upstream-dir-stage"
  let fRoot := root / "formal"
  let pRoot := root / "processor"
  let store := root / "store"
  IO.FS.createDirAll fRoot
  IO.FS.createDirAll pRoot
  IO.FS.createDirAll store
  writeTestLimits fRoot
  let roots : RepoRoots := { formal := fRoot, processor := pRoot }
  -- The upstream entry's digest is the digest of its own key, as `run` writes it: the runner
  -- accepts an upstream result under the same conditions as a reused one.
  let upKey : TaskKey := ({ stage := "up-dir" } : TaskKey).normalize
  let upDig := upKey.digest
  let upDir := Cas.taskDir store upDig
  IO.FS.createDirAll (upDir / "artifacts" / "programs")
  IO.FS.writeFile (upDir / "artifacts" / "programs" / "a.json") "{\"a\":1}\n"
  IO.FS.writeFile (upDir / "artifacts" / "programs" / "b.json") "{\"b\":2}\n"
  IO.FS.writeFile (upDir / "artifacts" / "manifest.json") "{\"ok\":true}\n"
  let (szA, shaA) ← hashFile (upDir / "artifacts" / "programs" / "a.json")
  let (szB, shaB) ← hashFile (upDir / "artifacts" / "programs" / "b.json")
  let (szM, shaM) ← hashFile (upDir / "artifacts" / "manifest.json")
  let upRes : TaskResult := {
    taskDigest := upDig
    taskKey := upKey
    stage := "up-dir"
    status := "passed"
    exitCode := 0
    elapsedMs := 1
    processGroup := true
    memoryMeasured := true
    artifacts := #[
      { path := "programs/a.json", bytes := szA, sha256 := shaA },
      { path := "programs/b.json", bytes := szB, sha256 := shaB },
      { path := "manifest.json", bytes := szM, sha256 := shaM }
    ]
  }
  writePretty (upDir / "result.json") (toJson upRes)
  let downKey : TaskKey := ({
    stage := "down-consumer"
    config := Json.mkObj [("upstreamDigest", Json.str upDig)]
  } : TaskKey).normalize
  let downTask : PlanTask := {
    id := "down-0000"
    stage := "down-consumer"
    taskKey := downKey
    taskDigest := downKey.digest
    cmd := "/bin/sh"
    args := #["-c", "sleep 0.2; test -f \"$1/interval/programs/a.json\" && test -f \"$1/interval/programs/b.json\" && test -f \"$1/interval/manifest.json\"", "--", "$SANDBOX"]
    cwdRole := "sandbox"
    upstreamArtifacts := #[
      (upDig, "programs", "interval/programs"),
      (upDig, "manifest.json", "interval/manifest.json")
    ]
    timeoutSec := 30
    memoryLimitBytes := some (512 * 1024 * 1024)
  }
  let opts : Runner.RunOptions := {
    fresh := true
    jobs := 1
    machineName := some "local"
    planExe := fRoot / "plan"
    suiteExe := fRoot / "suite"
  }
  let (refOk, _) ← Runner.runTask roots store downTask opts
  assertEq "upstream dir+multi staging succeeds" refOk.status "passed"
  -- Corrupt one file inside the upstream directory and verify downstream refuses it
  IO.FS.writeFile (upDir / "artifacts" / "programs" / "b.json") "{\"b\":999}\n"
  assertThrows "upstream dir file corruption rejected" "corrupted"
    (Runner.runTask roots store downTask opts)
  IO.FS.writeFile (upDir / "artifacts" / "programs" / "b.json") "{\"b\":2}\n"
  -- An upstream entry whose digest is not that of its own stored key is refused, as a reused
  -- result would be.
  let forgedDig := String.ofList (List.replicate 64 '1')
  IO.FS.createDirAll (Cas.taskDir store forgedDig)
  writePretty (Cas.taskDir store forgedDig / "result.json") (toJson { upRes with taskDigest := forgedDig })
  let forgedTask := { downTask with
    id := "down-forged-0000"
    upstreamArtifacts := #[(forgedDig, "manifest.json", "interval/manifest.json")] }
  assertThrows "upstream entry under a digest not its key's rejected" "stored task key has digest"
    (Runner.runTask roots store forgedTask opts)
  -- A stage run in the formal tree reads its inputs at their live paths: changing one during the
  -- run fails the task, while an unchanged one passes.
  let liveSrc := fRoot / "live-input.json"
  IO.FS.writeFile liveSrc "{\"v\":1}\n"
  let (liveSz, liveSha) ← hashFile liveSrc
  let liveKey (case : String) : TaskKey := ({
    stage := "live-input"
    config := Json.mkObj [("case", Json.str case)]
    inputs := #[{ logicalName := "live-input.json", bytes := liveSz, sha256 := liveSha }]
  } : TaskKey).normalize
  let liveTask (case : String) (script : String) : PlanTask := {
    id := s!"live-input-{case}-0000", stage := "live-input"
    taskKey := liveKey case, taskDigest := (liveKey case).digest
    cmd := "/bin/sh", args := #["-c", script, "--", liveSrc.toString]
    cwdRole := "formal"
    isolatedInputs := #[{ logicalName := "live-input.json", sourcePath := liveSrc.toString }]
    timeoutSec := 30
    memoryLimitBytes := some (256 * 1024 * 1024) }
  let (liveOk, _) ← Runner.runTask roots store (liveTask "same" "cat \"$1\" > /dev/null") opts
  assertEq "unchanged live input passes" liveOk.status "passed"
  let (liveBad, _) ← Runner.runTask roots store (liveTask "edited" "printf '{\"v\":2}\\n' > \"$1\"") opts
  assertEq "live input changed during the run fails" liveBad.status "failed"

  -- Part B: Memory measurement guard when RSS measurement itself fails
  -- (simulated through the monitor's test hook; a real monitor error takes
  -- the same path and must fail closed, never silently pass). The command
  -- outlives the watcher's first check, which stops it at once.
  let rFail ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/sh"
    args := #["-c", "sleep 5"]
    timeoutSec := some 10
    memoryLimitBytes := some (256 * 1024 * 1024)
    simulateMeasurementFailure := true
  }
  assertEq "measurement failure yields memoryMeasured=false" rFail.memoryMeasured false
  assertEq "measurement failure records measurementError" rFail.measurementError?.isSome true
  assertEq "measurement failure yields non-zero exit" (rFail.exitCode != 0) true

/-- Suite: a `run --fresh` execution must reproduce the passing entry already stored under its
    task key (verdict and counts, and the verdict fields of a stage's own report) and then replaces
    it; a differing one fails and leaves it; a broken entry is never passed over; a run without
    `--fresh` reuses that entry as before; and the store's readers and writers hold its lock. -/
private def testFreshStoreCheck (tmpRoot : System.FilePath) : IO Unit := do
  let root := tmpRoot / "fresh-store-check"
  let fRoot := root / "formal"
  let pRoot := root / "processor"
  let store := root / "store"
  IO.FS.createDirAll fRoot
  IO.FS.createDirAll pRoot
  IO.FS.createDirAll store
  writeTestLimits fRoot
  let roots : RepoRoots := { formal := fRoot, processor := pRoot }
  -- The command writes the count read from a control file outside the task key, so the same key
  -- can produce different results.
  let ctrl := root / "matched.txt"
  let key : TaskKey := ({ stage := "fresh-check", config := Json.mkObj [("case", Json.str "counts")] } : TaskKey).normalize
  let task : PlanTask := {
    id := "fresh-check-0000"
    stage := "fresh-check"
    taskKey := key
    taskDigest := key.digest
    cmd := "/bin/sh"
    args := #["-c", "printf '{\"matched\":%s,\"mismatched\":0}\\n' \"$(cat \"$2\")\" > \"$1/counts.json\"", "--", "$OUT", ctrl.toString]
    cwdRole := "sandbox"
    timeoutSec := 30
    memoryLimitBytes := some (256 * 1024 * 1024)
  }
  let opts (fresh : Bool) : Runner.RunOptions := {
    fresh := fresh
    jobs := 1
    machineName := some "local"
    planExe := fRoot / "plan"
    suiteExe := fRoot / "suite"
  }
  let resultText : IO String := IO.FS.readFile (Cas.taskResultFile store task.taskDigest)
  -- First run on an empty store: executed and stored.
  IO.FS.writeFile ctrl "3"
  let (r1, c1) ← Runner.runTask roots store task (opts false)
  assertEq "first run passes" r1.status "passed"
  assertEq "first run executed" c1 false
  assertEq "first run counts" r1.counts.matched 3
  let stored1 ← resultText
  -- Without `--fresh`, the stored entry is reused as before, whatever the command would now write.
  IO.FS.writeFile ctrl "5"
  let (r2, c2) ← Runner.runTask roots store task (opts false)
  assertEq "reuse without --fresh is a store hit" c2 true
  assertEq "reuse without --fresh returns the stored counts" r2.counts.matched 3
  -- What is left at the entry and in the store's scratch area after a publish: the entry holds
  -- only its result and artifacts, and no staged or replaced generation stays behind.
  let entryNames : IO (List String) := do
    let es ← (Cas.taskDir store task.taskDigest).readDir
    return (es.map (·.fileName)).qsort (· < ·) |>.toList
  let leftoverTmp : IO (List String) := do
    let tmp := store / "tmp"
    if !(← tmp.pathExists) then return []
    let es ← tmp.readDir
    return (es.toList.map (·.fileName)).filter fun n => n.startsWith "stage-" || n.startsWith "replaced-"
  let storedCanon : IO String := do
    return canonical (← readFileStrict (Cas.taskResultFile store task.taskDigest))
  let artInventory : IO String := do
    return (toJson (← inventoryArtifacts (Cas.taskArtifactsDir store task.taskDigest))).compress
  assertEq "first publish leaves only result and artifacts" (← entryNames) ["artifacts", "result.json"]
  assertEq "first publish leaves no staged directory" (← leftoverTmp) []
  -- `--fresh` with the same result passes and replaces the entry with this execution's result
  -- and artifacts.
  IO.FS.writeFile ctrl "3"
  let (r3, c3) ← Runner.runTask roots store task (opts true)
  assertEq "fresh run with the same result passes" r3.status "passed"
  assertEq "fresh run executed" c3 false
  assertEq "fresh run with the same result replaces the entry with the latest execution"
    (← storedCanon) (canonical (toJson r3))
  assertEq "fresh replacement changes the entry" ((← resultText) != stored1) true
  assertEq "fresh replacement keeps the artifacts of the latest execution"
    (← artInventory) (toJson r3.artifacts).compress
  assertEq "fresh replacement leaves only result and artifacts" (← entryNames) ["artifacts", "result.json"]
  assertEq "fresh replacement leaves no staged or replaced generation" (← leftoverTmp) []
  assertEq "fresh run with the same result records no attempt" (← loadAllAttempts store).size 0
  let stored3 ← resultText
  let arts3 ← artInventory
  -- `--fresh` with a different result under the same key fails, records the attempt, and leaves
  -- the stored entry as it was.
  IO.FS.writeFile ctrl "5"
  let (r4, c4) ← Runner.runTask roots store task (opts true)
  assertEq "fresh run with a different result fails" r4.status "failed"
  assertEq "fresh run with a different result executed" c4 false
  assertEq "fresh run with a different result reports the stored conflict"
    ((r4.failureReason.getD "").splitOn "differs from the stored passing entry with the same task key").length 2
  assertEq "fresh conflict names the counts"
    ((r4.failureReason.getD "").splitOn "counts {").length 2
  assertEq "fresh conflict keeps the new counts in the attempt" r4.counts.matched 5
  let atts ← loadAllAttempts store
  assertEq "fresh conflict records one attempt" atts.size 1
  assertEq "fresh conflict attempt cause"
    (((atts[0]?.map (·.cause)).getD "").splitOn "differs from the stored passing entry").length 2
  assertEq "fresh conflict leaves the stored result" (← resultText) stored3
  assertEq "fresh conflict leaves the stored artifacts" (← artInventory) arts3
  assertEq "fresh conflict leaves no staged directory" (← leftoverTmp) []
  let (r5, c5) ← Runner.runTask roots store task (opts false)
  assertEq "stored entry still reused after a fresh conflict" (c5, r5.counts.matched) (true, 3)
  -- The store function itself: with `requireSame` a differing result throws and stores nothing;
  -- without it (non-fresh executions of build stages, imports) the entry is kept; with it and the
  -- same result the entry is replaced.
  let some stored ← lookupPassed store task.taskDigest task.taskKey
    | throw (IO.userError "[self-test] fresh-store-check: stored entry missing")
  let empty := root / "empty-art"
  IO.FS.createDirAll empty
  assertThrows "storePassed requireSame rejects differing counts" "differs from the stored passing entry"
    (storePassed store { stored with counts := { matched := 7 } } empty (requireSame := true))
  assertEq "storePassed requireSame conflict leaves the entry" (← resultText) stored3
  storePassed store { stored with counts := { matched := 7 } } empty
  assertEq "storePassed without requireSame keeps the entry" (← resultText) stored3
  let artDir5 := root / "art5"
  IO.FS.createDirAll artDir5
  IO.FS.writeFile (artDir5 / "counts.json") "{\"matched\":3,\"mismatched\":0}\n"
  let arts5 ← inventoryArtifacts artDir5
  let later : TaskResult := { stored with elapsedMs := stored.elapsedMs + 1000, artifacts := arts5 }
  storePassed store later artDir5 (requireSame := true)
  assertEq "storePassed requireSame with the same result replaces the entry"
    (← storedCanon) (canonical (toJson later))
  assertEq "storePassed replacement carries the new artifacts" (← artInventory) (toJson arts5).compress
  assertEq "storePassed replacement leaves only result and artifacts" (← entryNames) ["artifacts", "result.json"]
  assertEq "storePassed replacement leaves no staged or replaced generation" (← leftoverTmp) []
  -- Renaming a directory onto a non-empty one fails, instead of moving it inside.
  let rnA := root / "rename-a"
  let rnB := root / "rename-b"
  IO.FS.createDirAll rnA
  IO.FS.createDirAll rnB
  IO.FS.writeFile (rnA / "a.txt") "a"
  IO.FS.writeFile (rnB / "b.txt") "b"
  match ← (IO.FS.rename rnB rnA).toBaseIO with
  | .ok () => throw (IO.userError "[self-test] fresh-store-check: rename onto a non-empty directory succeeded")
  | .error _ => pure ()
  assertEq "rename onto a non-empty directory does not nest" (← (rnA / "rename-b").pathExists) false
  -- A failed second rename puts the previous generation back and removes the staged one.
  let rbFinal := root / "rollback-final"
  IO.FS.createDirAll rbFinal
  IO.FS.writeFile (rbFinal / "result.json") "previous\n"
  let rbBackup := root / "rollback-backup"
  assertThrows "replaceEntryDir reports a failed placement" "the previous entry was restored"
    (replaceEntryDir rbFinal (root / "rollback-missing-staged") rbBackup)
  assertEq "replaceEntryDir restores the previous generation" (← IO.FS.readFile (rbFinal / "result.json")) "previous\n"
  assertEq "replaceEntryDir leaves no backup after restoring" (← rbBackup.pathExists) false
  -- A broken entry under the key is never passed over: a `result.json` that is not a pass, and
  -- an entry directory without one, fail the execution as an attempt, and the entry is left.
  let brokenTask (case : String) : PlanTask :=
    let k : TaskKey := ({ stage := "fresh-check", config := Json.mkObj [("case", Json.str case)] } : TaskKey).normalize
    { task with id := s!"fresh-check-{case}", taskKey := k, taskDigest := k.digest }
  let bt1 := brokenTask "failed-result"
  let bt1Dir := Cas.taskDir store bt1.taskDigest
  IO.FS.createDirAll bt1Dir
  let failedRes : TaskResult := { stored with taskKey := bt1.taskKey, taskDigest := bt1.taskDigest, status := "failed", artifacts := #[] }
  writePretty (bt1Dir / "result.json") (toJson failedRes)
  let bt1Text ← IO.FS.readFile (bt1Dir / "result.json")
  IO.FS.writeFile ctrl "3"
  let (rb1, _) ← Runner.runTask roots store bt1 (opts false)
  assertEq "a non-passing stored result fails the execution" rb1.status "failed"
  assertEq "a non-passing stored result is reported as broken"
    ((rb1.failureReason.getD "").splitOn "is broken").length 2
  assertEq "a non-passing stored result is left" (← IO.FS.readFile (bt1Dir / "result.json")) bt1Text
  let bt2 := brokenTask "empty-dir"
  IO.FS.createDirAll (Cas.taskDir store bt2.taskDigest)
  let (rb2, _) ← Runner.runTask roots store bt2 (opts true)
  assertEq "an entry directory without result.json fails a fresh execution" rb2.status "failed"
  assertEq "an entry directory without result.json is reported as broken"
    ((rb2.failureReason.getD "").splitOn "is broken").length 2
  assertEq "an entry directory without result.json is left" (← (Cas.taskDir store bt2.taskDigest).readDir).size 0
  assertThrows "storePassed refuses a broken entry without requireSame" "is broken"
    (storePassed store { stored with taskKey := bt2.taskKey, taskDigest := bt2.taskDigest } empty)
  -- Tampered stored artifacts fail a fresh execution the same way.
  let bt3 := brokenTask "tampered"
  let (rb3a, _) ← Runner.runTask roots store bt3 (opts false)
  assertEq "tamper case first run passes" rb3a.status "passed"
  IO.FS.writeFile (Cas.taskArtifactsDir store bt3.taskDigest / "counts.json") "{\"matched\":9}\n"
  let (rb3, _) ← Runner.runTask roots store bt3 (opts true)
  assertEq "tampered stored artifacts fail a fresh execution" rb3.status "failed"
  assertEq "tampered stored artifacts are reported"
    ((rb3.failureReason.getD "").splitOn "artifact integrity error").length 2
  assertEq "broken-entry cases leave no staged directory" (← leftoverTmp) []
  -- A broken symbolic link at an entry is a broken entry too, and `cas-invalidate --digest`
  -- discards it.
  let bt4 := brokenTask "dangling-link"
  let bt4Dir := Cas.taskDir store bt4.taskDigest
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (root / "no-such-entry").toString, bt4Dir.toString] }
  assertEq "broken symbolic link setup: the link is there" (← entryExists bt4Dir) true
  assertThrows "storePassed refuses a broken symbolic link entry" "is broken"
    (storePassed store { stored with taskKey := bt4.taskKey, taskDigest := bt4.taskDigest } empty)
  assertEq "cas-invalidate by digest removes a broken symbolic link entry"
    (← Cas.invalidatePassed store [] [bt4.taskDigest] false) 1
  assertEq "a broken symbolic link entry is gone after cas-invalidate" (← entryExists bt4Dir) false
  -- `surface-all` keeps its verdict and counts in `surface-report.json`: those fields must be
  -- reproduced, while its time fields and file references may differ.
  let surfCtrl := root / "surface-ctrl.json"
  let surfKey : TaskKey := ({ stage := "surface-all", config := Json.mkObj [("case", Json.str "report")] } : TaskKey).normalize
  let surfTask : PlanTask := {
    task with
    id := "surface-all-0000", stage := "surface-all", taskKey := surfKey, taskDigest := surfKey.digest
    args := #["-c", "cp \"$2\" \"$1/surface-report.json\"", "--", "$OUT", surfCtrl.toString] }
  let surfDoc (rowCount : Nat) (cmp : String) (nanos : Nat) : String :=
    (Json.mkObj [
      ("version", toJson (1 : Nat)), ("passed", Json.bool true), ("gateError", Json.str ""),
      ("inputCount", toJson (1 : Nat)), ("rowCount", toJson rowCount),
      ("inputs", Json.arr #[Json.mkObj [("key", Json.str "a"), ("elapsedNanos", toJson nanos)]]),
      ("counts", Json.mkObj [("matched", toJson (1 : Nat))]),
      ("comparisonCounts", Json.mkObj [("matched", toJson (1 : Nat))]),
      ("productionCounts", Json.mkObj [("initial", Json.mkObj [("acceptedAtBoth", toJson (1 : Nat))])]),
      ("proofRuns", Json.arr #[Json.mkObj [("checkNanos", toJson nanos)]]),
      ("rows", Json.arr #[Json.mkObj [("key", Json.str "a"), ("comparison", Json.str cmp),
        ("witnesses", Json.arr #[Json.mkObj [("bytes", toJson nanos)]])]])]).pretty ++ "\n"
  let surfReport : IO String := IO.FS.readFile (Cas.taskArtifactsDir store surfKey.digest / "surface-report.json")
  IO.FS.writeFile surfCtrl (surfDoc 1 "matched" 10)
  let (sr1, _) ← Runner.runTask roots store surfTask (opts false)
  assertEq "surface report case first run passes" sr1.status "passed"
  assertEq "surface-all counts are empty" (toJson sr1.counts).compress (toJson ({} : TaskCounts)).compress
  IO.FS.writeFile surfCtrl (surfDoc 1 "matched" 20)
  let (sr2, _) ← Runner.runTask roots store surfTask (opts true)
  assertEq "surface report differing only in time fields passes" sr2.status "passed"
  assertEq "surface report replaced by the latest execution" (← surfReport) (surfDoc 1 "matched" 20)
  IO.FS.writeFile surfCtrl (surfDoc 2 "matched" 20)
  let (sr3, _) ← Runner.runTask roots store surfTask (opts true)
  assertEq "surface report with another row count fails" sr3.status "failed"
  assertEq "surface report conflict names the field"
    ((sr3.failureReason.getD "").splitOn "surface-report.json rowCount 1 -> 2").length 2
  IO.FS.writeFile surfCtrl (surfDoc 1 "mismatched" 20)
  let (sr4, _) ← Runner.runTask roots store surfTask (opts true)
  assertEq "surface report with another row comparison fails" sr4.status "failed"
  assertEq "surface report row conflict is reported"
    ((sr4.failureReason.getD "").splitOn "surface-report.json rows differ").length 2
  assertEq "surface report conflicts leave the entry" (← surfReport) (surfDoc 1 "matched" 20)
  -- A report missing, or unreadable, on both sides is a difference: there is no verdict to
  -- reproduce.
  let noRepA := root / "no-report-a"
  let noRepB := root / "no-report-b"
  IO.FS.createDirAll noRepA
  IO.FS.createDirAll noRepB
  let noRepDiffs ← reportVerdictDiffs "surface-all" noRepA noRepB
  assertEq "surface reports missing on both sides differ" noRepDiffs.size 1
  assertEq "surface reports missing on both sides name the report"
    ((noRepDiffs.getD 0 "").splitOn "surface-report.json has no verdict on either side").length 2
  IO.FS.createDirAll (noRepA / "surface-report.json")
  IO.FS.createDirAll (noRepB / "surface-report.json")
  assertEq "surface reports unreadable on both sides differ"
    (← reportVerdictDiffs "surface-all" noRepA noRepB).size 1
  -- A report whose verdict fields are all null holds no verdict: it differs from an equally empty
  -- report, from a missing one, and from a full one, and a field present on one side only is a
  -- difference.
  let nullRepA := root / "null-report-a"
  let nullRepB := root / "null-report-b"
  let fullRep := root / "full-report"
  let missRep := root / "missing-report"
  for d in [nullRepA, nullRepB, fullRep, missRep] do IO.FS.createDirAll d
  IO.FS.writeFile (nullRepA / "surface-report.json") "{}\n"
  IO.FS.writeFile (nullRepB / "surface-report.json") "{}\n"
  IO.FS.writeFile (fullRep / "surface-report.json") (surfDoc 1 "matched" 20)
  let nullBoth ← reportVerdictDiffs "surface-all" nullRepA nullRepB
  assertEq "all-null surface reports on both sides differ" nullBoth.size 1
  assertEq "all-null surface reports on both sides name both sides"
    ((nullBoth.getD 0 "").splitOn "has no verdict fields on both sides").length 2
  assertEq "an all-null surface report differs from a full one"
    ((← reportVerdictDiffs "surface-all" nullRepA fullRep).getD 0 "" |>.splitOn "on the stored side").length 2
  assertEq "an all-null surface report differs from a missing one"
    (← reportVerdictDiffs "surface-all" missRep nullRepA).size 1
  assertEq "a full surface report agrees with itself"
    (← reportVerdictDiffs "surface-all" fullRep fullRep).size 0
  -- Through `runLocal`: the conflicting task is recorded as failed in the session, its dependent
  -- is not reached, and `finalize --fresh` and `finalize --final` refuse the run.
  let downKey : TaskKey := ({ stage := "fresh-check-down", config := Json.null } : TaskKey).normalize
  let downTask : PlanTask := {
    id := "fresh-check-down-0000", stage := "fresh-check-down", taskKey := downKey, taskDigest := downKey.digest
    cmd := "/bin/sh", args := #["-c", "true"], cwdRole := "sandbox", timeoutSec := 30
    memoryLimitBytes := some (256 * 1024 * 1024), dependsOn := #[task.id] }
  let localPlan : ExecutionPlan := { profile := "fast", storeDir := store.toString, tasks := #[task, downTask] }
  IO.FS.writeFile ctrl "5"
  let refs ← Runner.runLocal roots localPlan { opts true with skipSelfAttest := true }
  assertEq "runLocal records the conflicting task as failed"
    ((refs.find? (·.id == task.id)).map (·.status)) (some "failed")
  assertEq "runLocal does not reach the dependent of the conflicting task"
    ((refs.find? (·.id == downTask.id)).map (·.status)) (some "notReached")
  match ← loadRunSession store localPlan.semanticDigest with
  | some sess =>
    assertEq "the session records the conflicting task as failed"
      ((sess.tasks.find? (·.id == task.id)).map (·.status)) (some "failed")
  | none => throw (IO.userError "[self-test] fresh-store-check: runLocal recorded no session")
  assertEq "runLocal conflict leaves the stored result" (← storedCanon) (canonical (toJson later))
  assertThrows "finalize --fresh refuses the run with the conflicting task" "not executed fresh in this run's session"
    (finalizeRun localPlan store (root / "final-fresh-out") (isFresh := true))
  let fullPlan : ExecutionPlan := { profile := "full", storeDir := store.toString, tasks := #[task] }
  let _ ← Runner.runLocal roots fullPlan { opts true with skipSelfAttest := true }
  assertThrows "finalize --final refuses a task its session records as failed" "records it as failed"
    (finalizeRun fullPlan store (root / "final-out") (isFinal := true))
  assertThrows "finalize without --final refuses a task its session records as failed"
    s!"finalize rejected task '{task.id}': session"
    (finalizeRun localPlan store (root / "final-plain-out"))
  -- Every reader and writer of the store's entries holds its `run-worker.lock`.
  let lockDir := store / "run-worker.lock"
  IO.FS.createDir lockDir
  assertThrows "finalize refuses a held store lock" "lock already held"
    (finalizeRun localPlan store (root / "locked-final-out"))
  assertThrows "verify refuses a held store lock" "lock already held"
    (verifyRun (root / "no-plan.json") (root / "no-run") store)
  assertThrows "import refuses a held store lock" "lock already held"
    (Queue.importStore (root / "no-source-store") store)
  assertThrows "run refuses a held store lock" "lock already held"
    (Runner.runLocal roots localPlan { opts true with skipSelfAttest := true })
  assertThrows "plan refuses a held store lock" "lock already held"
    (Runner.cliMain "plan" ["--store", store.toString, "--output", (root / "locked-plan.json").toString])
  assertEq "plan refused under a held lock writes no plan" (← (root / "locked-plan.json").pathExists) false
  IO.FS.removeDir lockDir
  -- Which fields are compared: the per-run fields are not, the verdict, counts, and the
  -- conditions `finalize --final` reads are.
  let otherProv : Provenance := {
    machine := "other", os := "other", arch := "other", formalCommit := "x"
    processorCommit := "y", leanVersion := "z", rustcVersion := "w", timestampMs := 1 }
  let otherArts : Array ArtifactEntry := #[{ path := "stdout.log", bytes := 1, sha256 := "00" }]
  let perRun : TaskResult := { stored with
    elapsedMs := stored.elapsedMs + 1, peakRssBytes := some 1, memoryLimitBytes := none
    artifacts := otherArts, provenance := otherProv }
  assertEq "per-run fields are not compared" (reproducedFieldDiffs stored perRun).size 0
  let changed : List (String × TaskResult) := [
    ("stage", { stored with stage := "other" }),
    ("itemKey", { stored with itemKey := Json.str "other" }),
    ("status", { stored with status := "failed" }),
    ("exitCode", { stored with exitCode := 1 }),
    ("failureReason", { stored with failureReason := some "x" }),
    ("counts", { stored with counts := { stored.counts with excluded := 1 } }),
    ("attemptP1Violations", { stored with attemptP1Violations := 1 }),
    ("processGroup", { stored with processGroup := !stored.processGroup }),
    ("memoryMeasured", { stored with memoryMeasured := !stored.memoryMeasured })
  ]
  for (field, r) in changed do
    let diffs := reproducedFieldDiffs stored r
    assertEq s!"{field} is compared" (diffs.size, diffs.all (·.startsWith field)) (1, true)

/-- Suite: the full-plan external-round invariant (the designated independent batch input). -/
private def testFullPlanRounds (tmpRoot : System.FilePath) : IO Unit := do
  -- Full plans require the designated independent batch input to have been checked:
  -- one shard, strict and batch entries answered, no reuse, additional queries, production ran.
  let store := tmpRoot / "full-rounds-store"
  let mkReport (digest : String) (doc : Json) : IO Unit := do
    let dir := store / "tasks" / digest / "artifacts"
    IO.FS.createDirAll dir
    writePretty (dir / "surface-report.json") doc
  let (kg, ki) := independentBatchKey
  let keyJ := Json.mkObj [("group", Json.str kg), ("input", Json.str ki)]
  let otherKey := Json.mkObj [("group", Json.str "golden"), ("input", Json.str "testdata/other.bnt")]
  let round (n : Nat) (answered : Bool) : Json := Json.mkObj [
    ("round", toJson n), ("responses", if answered then Json.mkObj [("path", Json.str "r.json")] else Json.null)]
  let origEntry := Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]
  let defEntry := Json.mkObj [("mode", Json.str "definition"), ("target", Json.str "fn:43"), ("variant", Json.str "normalized")]
  let run (key entry : Json) (rounds : Array Json) : Json := Json.mkObj [
    ("key", key), ("entry", entry), ("rounds", Json.arr rounds)]
  let prod (n : Nat) : Json := Json.mkObj [
    ("initial", Json.mkObj [("acceptedAtBoth", toJson n)]), ("rechecked", Json.mkObj [("acceptedAtBoth", toJson n)])]
  let outcome (key : Json) (reused addl : Nat) : Json := Json.mkObj [
    ("key", key),
    ("original", Json.mkObj [("result", Json.mkObj [("ok", Json.bool true)]), ("reason", Json.null)]),
    ("batch", Json.mkObj [("reason", Json.null), ("reused", toJson reused), ("additionalQueries", toJson addl)])]
  let goodRuns := #[run keyJ origEntry #[round 1 true], run keyJ defEntry #[round 1 true]]
  let task (id digest : String) : PlanTask :=
    { id := id, stage := "surface-all", taskKey := { stage := "surface-all" }, taskDigest := digest, cmd := "/usr/bin/true" }
  let plan : ExecutionPlan := { profile := "full", tasks := #[task "surface-all-0000" "d0", task "surface-all-0001" "d1"] }
  let other := Json.mkObj [("inputs", Json.arr #[outcome otherKey 3 0]),
    ("proofRuns", Json.arr #[run otherKey origEntry #[round 1 true]]), ("productionCounts", prod 2)]
  mkReport "d0" other
  let designated (outcomes runs : Array Json) (p : Nat) : Json :=
    Json.mkObj [("inputs", Json.arr outcomes), ("proofRuns", Json.arr runs), ("productionCounts", prod p)]
  mkReport "d1" (designated #[outcome keyJ 0 11] goodRuns 3)
  verifyFullPlanSurfaceInvariants plan store
  -- The old reading looked for an entry whose mode is "batch"; real batch entries are definitions.
  mkReport "d1" (designated #[outcome keyJ 0 11] #[run keyJ origEntry #[round 1 true], run keyJ defEntry #[round 0 false, round 1 false]] 3)
  assertThrows "designated input without an answered batch round rejected" "nonempty proof exchange is required in both entries"
    (verifyFullPlanSurfaceInvariants plan store)
  mkReport "d1" (designated #[outcome keyJ 0 11] #[run keyJ defEntry #[round 1 true]] 3)
  assertThrows "designated input without an answered strict round rejected" "nonempty proof exchange is required in both entries"
    (verifyFullPlanSurfaceInvariants plan store)
  -- An answered round of another input does not stand in for the designated input.
  mkReport "d1" (designated #[outcome keyJ 0 11] #[run keyJ origEntry #[round 1 true], run otherKey defEntry #[round 1 true]] 3)
  assertThrows "answered batch round of another input rejected" "nonempty proof exchange is required in both entries"
    (verifyFullPlanSurfaceInvariants plan store)
  let rejectedOutcome := (outcome keyJ 0 11).setObjVal! "original"
    (Json.mkObj [("result", Json.mkObj [("ok", Json.bool false), ("cover", Json.mkObj [])]), ("reason", Json.null)])
  mkReport "d1" (designated #[rejectedOutcome] goodRuns 3)
  assertThrows "designated input whose strict entry rejected rejected" "strict entry did not accept"
    (verifyFullPlanSurfaceInvariants plan store)
  mkReport "d1" (designated #[outcome keyJ 2 11] goodRuns 3)
  assertThrows "designated input reusing round-0 certificates rejected" "reused round-0 certificates"
    (verifyFullPlanSurfaceInvariants plan store)
  mkReport "d1" (designated #[outcome keyJ 0 0] goodRuns 3)
  assertThrows "designated input without additional queries rejected" "sent no additional queries"
    (verifyFullPlanSurfaceInvariants plan store)
  mkReport "d1" (designated #[outcome keyJ 0 11] goodRuns 0)
  assertThrows "designated shard without production rejected" "production entry recorded no input in this shard"
    (verifyFullPlanSurfaceInvariants plan store)
  -- A plan that dropped the designated input is rejected even though every shard passed.
  mkReport "d1" (designated #[outcome otherKey 3 0] #[run otherKey origEntry #[round 1 true]] 3)
  assertThrows "plan without the designated input rejected" "must be checked by exactly one surface-all task"
    (verifyFullPlanSurfaceInvariants plan store)
  -- The designated input checked twice is also rejected.
  mkReport "d0" (designated #[outcome keyJ 0 11] goodRuns 3)
  mkReport "d1" (designated #[outcome keyJ 0 11] goodRuns 3)
  assertThrows "designated input in two shards rejected" "must be checked by exactly one surface-all task"
    (verifyFullPlanSurfaceInvariants plan store)
  mkReport "d0" other
  assertEq "non-full plans skip the round invariant" (← (verifyFullPlanSurfaceInvariants { plan with profile := "local" } store *> pure true)) true
  -- `surface-all` and `finalize --final` read one shared constant; `--final` requires the module
  -- that defines it in the source closure of the stage's executable (the closure its key carries).
  checkIndependentBatchKeyClosure (← resolveRoots).formal
  let fakeFormal := tmpRoot / "independent-key-formal"
  for f in ["lean-toolchain", "lakefile.lean", "lake-manifest.json"] do
    IO.FS.createDirAll fakeFormal
    IO.FS.writeFile (fakeFormal / f) "\n"
  let srcDir := fakeFormal / "FormalSuite" / "Proof"
  IO.FS.createDirAll srcDir
  IO.FS.createDirAll (fakeFormal / "FormalCore" / "Surface")
  IO.FS.writeFile (fakeFormal / "FormalCore" / "Surface" / "IndependentBatch.lean")
    s!"namespace FormalCore.Surface.IndependentBatch\ndef independentBatchKey : String × String := (\"{kg}\", \"{ki}\")\nend FormalCore.Surface.IndependentBatch\n"
  IO.FS.writeFile (srcDir / "SurfacePart.lean") "import FormalSuite.Proof.SurfaceAll\n"
  IO.FS.writeFile (srcDir / "SurfaceAll.lean")
    "import FormalCore.Surface.IndependentBatch\ndef batchWithoutReuseKey : (String × String) :=\n  FormalCore.Surface.IndependentBatch.independentBatchKey\n"
  checkIndependentBatchKeyClosure fakeFormal
  -- The layout of the definition does not matter (one line, no type annotation).
  IO.FS.writeFile (srcDir / "SurfaceAll.lean")
    "import FormalCore.Surface.IndependentBatch\ndef batchWithoutReuseKey := FormalCore.Surface.IndependentBatch.independentBatchKey\n"
  checkIndependentBatchKeyClosure fakeFormal
  -- A stage executable holding its own copy of the key, without the shared module, is rejected.
  IO.FS.writeFile (srcDir / "SurfaceAll.lean")
    s!"def batchWithoutReuseKey : (String × String) :=\n  (\"{kg}\", \"testdata/other.bnt\")\n"
  assertThrows "drifted independent batch key rejected" "does not read the shared independent batch key"
    (checkIndependentBatchKeyClosure fakeFormal)
  -- The check takes the executable from the stage's definition, and refuses a shared module that
  -- the semantic digest leaves out (changing it would not change the stage's key).
  let surfaceSpec ← match Catalog.fullOnlyStages.find? (·.name == "surface-all") with
    | some sp => pure sp
    | none => throw (IO.userError "[self-test] surface-all not in the catalog")
  assertEq "the surface-all executable comes from the stage definition"
    ((surfaceAllSuiteBin Catalog.fullOnlyStages).toOption == some Catalog.binFormalSuiteSurfaceAll) true
  assertThrows "a surface-all stage without its formalSuite executable is refused" "expected one"
    (IO.ofExcept (surfaceAllSuiteBin [{ surfaceSpec with requiredLeanBins := [] }]))
  assertThrows "a surface-all stage with two formalSuite executables is refused" "expected one"
    (IO.ofExcept (surfaceAllSuiteBin [{ surfaceSpec with
      requiredLeanBins := [Catalog.binFormalSuiteSurfaceAll, Catalog.binFormalSuite] }]))
  let realFormal := (← resolveRoots).formal
  let sharedRel := moduleToRelPath independentBatchKeyModule
  assertThrows "a semantically excluded shared key module is refused" "is excluded from the semantic digests"
    (checkIndependentBatchKeyClosure realFormal (excluded := fun r => r == sharedRel))
  assertEq "the shared key module is not semantically excluded" (semanticExcludedRelPath sharedRel) false

/-- The part of `text` following the first occurrence of `needle`, if any. -/
private def textAfterNeedle (text needle : String) : Option String :=
  match text.splitOn needle with
  | _ :: rest => some (String.intercalate needle rest)
  | [] => none

/-- Whether the routing arm introduced by `needle` in `FormalSuite/Main.lean`
    forwards to a `cliMain` of `module`: the first qualified name after
    the arm, minus its last component, must be exactly `module` (a mere
    prefix match would also accept a namespace above the real target,
    or a longer module sharing the name). -/
private def routesToModule (mainText needle module : String) : Bool :=
  match textAfterNeedle mainText needle with
  | some tail =>
    let trimmed := tail.trimAscii.toString
    let tok := (((trimmed.splitOn " ").head?.getD "").splitOn "\n").head?.getD ""
    let parts := tok.splitOn "."
    match parts.reverse with
    | [] => false
    | _last :: revInit =>
      parts.length >= 2 && (String.intercalate "." revInit.reverse) == module
  | none => false

/-- The value following `--flag` in a stage's argument template, if present. -/
private def argValueAfter (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

/-- Run `act` with one extra line appended to `path`, restoring the exact
    original contents afterwards (also when `act` throws). Only ever used
    on the copied tree in `testSemanticKeyPartition`, never on the real
    working tree (which other stages may be reading concurrently). -/
private def withMutatedFile {α : Type} (path : System.FilePath) (extra : String) (act : IO α) : IO α := do
  let orig ← IO.FS.readFile path
  try
    IO.FS.writeFile path (orig ++ extra)
    act
  finally
    IO.FS.writeFile path orig

/-- Top-level entries the semantic-key suite actually needs in its copy:
    every module tree a closure can reach, the embedded-data and fixture
    trees the materialized stages read, and the Lake configuration files.
    Everything else (`.lake`, `.git`, documents, agent configuration) is
    not copied, keeping the copy small and fast under parallel runs. -/
private def formalTreeCopyAllowlist : List String := FormalPlan.Cas.formalTreeEntries

/-- Recursive worker for `copyFormalTree`. -/
private partial def copyTreeGo (src dst : System.FilePath) (rel : String) : IO Unit := do
  let dir := if rel.isEmpty then src else src / rel
  let entries ← dir.readDir
  for e in entries do
    let childRel := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
    if rel.isEmpty && !formalTreeCopyAllowlist.contains e.fileName then
      pure ()
    else
      let md ← e.path.symlinkMetadata
      if md.type == .symlink then
        pure ()
      else if md.type == .dir then
        IO.FS.createDirAll (dst / childRel)
        copyTreeGo src dst childRel
      else if md.type == .file then
        copyFile e.path (dst / childRel)

/-- Copy only the allowlisted top-level entries of a formal tree (see
    `formalTreeCopyAllowlist`), skipping symlinks (closure computation
    rejects them). -/
private def copyFormalTree (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  copyTreeGo src dst ""

/-- Recursive worker for `snapshotTreeHash`. -/
private partial def collectTreeFiles (root : System.FilePath) (rel : String) :
    IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← dir.readDir
  let mut out : Array String := #[]
  for e in entries do
    let childRel := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
    if rel.isEmpty && (e.fileName == ".lake" || e.fileName == ".git") then
      pure ()
    else
      let md ← e.path.symlinkMetadata
      if md.type == .symlink then
        pure ()
      else if md.type == .dir then
        out := out ++ (← collectTreeFiles root childRel)
      else if md.type == .file then
        if e.fileName.endsWith ".lean" || e.fileName.endsWith ".c" ||
            e.fileName.endsWith ".json" || e.fileName == "lean-toolchain" ||
            e.fileName == "lake-manifest.json" then
          out := out.push childRel
  return out

/-- Content snapshot of the given files under `root`, used to prove a
    self-test left the real working tree untouched. -/
private def snapshotTreeHashOfRels (root : System.FilePath) (rels : Array String) : IO String := do
  let sorted := rels.qsort (· < ·)
  let mut acc : String := ""
  for rel in sorted do
    let (sz, digest) ← hashFile (root / rel)
    acc := acc ++ s!"{rel}\t{sz}\t{digest}\n"
  return hashString acc

/-- Content snapshot of the source files a task key can depend on. -/
private def snapshotTreeHash (root : System.FilePath) : IO String := do
  let rels ← collectTreeFiles root ""
  snapshotTreeHashOfRels root rels

/-- Recursive worker for `snapshotWholeTree`: every regular file and
    symlink under `root`, skipping only the top-level `.lake` and `.git`
    directories (build products and repository metadata, never inputs a
    self-test should touch). Unlike `collectTreeFiles` this does not
    filter by extension, so a write anywhere in the real tree — a
    document, agent configuration, an uncopied directory — is caught. -/
private partial def collectAllTreeFiles (root : System.FilePath) (rel : String) :
    IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← dir.readDir
  let mut out : Array String := #[]
  for e in entries do
    let childRel := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
    if rel.isEmpty && (e.fileName == ".lake" || e.fileName == ".git") then
      pure ()
    else
      let md ← e.path.symlinkMetadata
      if md.type == .symlink then
        out := out.push childRel
      else if md.type == .dir then
        out := out ++ (← collectAllTreeFiles root childRel)
      else if md.type == .file then
        out := out.push childRel
  return out

/-- Whole-tree content snapshot (all files, not only the copied subset
    `collectTreeFiles` returns), used to prove a self-test left the real
    working tree untouched anywhere. Symlinks contribute their path
    only. -/
private def snapshotWholeTree (root : System.FilePath) : IO String := do
  let rels ← collectAllTreeFiles root ""
  let sorted := rels.qsort (· < ·)
  let mut acc : String := ""
  for rel in sorted do
    let md ← (root / rel).symlinkMetadata
    if md.type == .symlink then
      acc := acc ++ s!"{rel}\tsymlink\n"
    else
      let (sz, digest) ← hashFile (root / rel)
      acc := acc ++ s!"{rel}\t{sz}\t{digest}\n"
  return hashString acc

/--
Semantic task-key partition, exercised on a copy of the formal tree so the
real working tree is never mutated (this suite runs alongside `lean-build`
under `run --jobs`, and a real-tree edit could corrupt its checks or be
left behind by a kill). Editing the process monitor must not change any
stage's digest (the `policy-selftest` stage, which tests the whole tool,
excepted); editing execution capture, a command's own handler, or a stage's
catalog settings must change exactly the affected stages' digests. Also
covers local freshness on the copy and the safety of `cas-invalidate`.
-/
private def testSemanticKeyPartition (tmpRoot : System.FilePath) : IO Unit := do
  let roots ← resolveRoots
  let copyDir := tmpRoot / "semantic-formal"
  copyFormalTree roots.formal copyDir
  -- The freshness check resolves the running binary under the root's
  -- `.lake/build/bin`; link the real binary there (snapshots skip `.lake`).
  IO.FS.createDirAll (copyDir / ".lake" / "build" / "bin")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s",
    (roots.formal / ".lake" / "build" / "bin" / "formalPlan").toString,
    (copyDir / ".lake" / "build" / "bin" / "formalPlan").toString] }
  -- The copy holds only the allowlisted subset; compare that subset.
  -- The whole-tree snapshot is taken too, over every file in the real
  -- tree, so a mutation outside the copied subset is caught as well.
  let copyRels ← collectTreeFiles copyDir ""
  let realHashBefore ← snapshotTreeHashOfRels roots.formal copyRels
  let wholeHashBefore ← snapshotWholeTree roots.formal
  assertEq "copied tree snapshot matches the real tree" (← snapshotTreeHash copyDir) realHashBefore
  -- Routing check strictness: the exact parent module of the routed-to
  -- name is required, a namespace prefix above it is not enough.
  assertEq "routing check: exact parent module accepted"
    (routesToModule "\"probe\" :: rest => FormalSuite.Proof.Suite.cliMain args"
      "\"probe\" :: rest =>" "FormalSuite.Proof.Suite") true
  assertEq "routing check: namespace prefix above target rejected"
    (routesToModule "\"probe\" :: rest => FormalSuite.Proof.Suite.cliMain args"
      "\"probe\" :: rest =>" "FormalSuite.Proof") false
  assertEq "routing check: longer module sharing the name rejected"
    (routesToModule "\"probe\" :: rest => FormalSuite.Proof.Suite.cliMain args"
      "\"probe\" :: rest =>" "FormalSuite.Proof.Suite.Extra") false
  let copyRoots : RepoRoots := { formal := copyDir, processor := roots.processor }
  let findSpec (nm : String) : IO Catalog.StageSpec := do
    match (Catalog.fastStages ++ Catalog.fullOnlyStages).find? (·.name == nm) with
    | some sp => pure sp
    | none => throw (IO.userError s!"[self-test] stage '{nm}' not in catalog")
  let leanCache ← IO.mkRef ({} : Std.HashMap String (String × Array FileFingerprint))
  let mat (nm : String) : IO PlanTask := do
    let sp ← findSpec nm
    Prepare.materializeStage copyRoots none sp {} (leanCache? := some leanCache)
  let matSpec (sp : Catalog.StageSpec) : IO PlanTask :=
    Prepare.materializeStage copyRoots none sp {} (leanCache? := some leanCache)
  let matCheckAxioms : IO PlanTask := do
    let sp ← findSpec "check-axioms"
    Prepare.materializeStage copyRoots none sp {}
      (upstreamDigests := ({} : Std.HashMap String String).insert "refinement-axioms" "0000000000000000000000000000000000000000000000000000000000000000")
  let clearCache : IO Unit := leanCache.set {}
  let baseGen ← mat "gen-cert-scan-check"
  let baseEv ← mat "check-evidence"
  let baseSuite ← mat "exchange-tests"
  let baseInterval ← mat "interval-independent"
  let basePolicy ← mat "policy-selftest"
  let baseAxioms ← matCheckAxioms
  let baseRetry ← mat "standard-bundle-retry"
  let baseCargo ← mat "proof-rust-test"
  let baseLeanBuild ← mat "lean-build"
  for (label, t) in [("gen-cert-scan-check", baseGen), ("check-evidence", baseEv),
      ("exchange-tests", baseSuite), ("policy-selftest", basePolicy),
      ("check-axioms", baseAxioms), ("standard-bundle-retry", baseRetry),
      ("proof-rust-test", baseCargo), ("lean-build", baseLeanBuild)] do
    if t.taskKey.tools.any (·.name == "lean:formalPlan-engine") then
      throw (IO.userError s!"[self-test] {label}: task key still carries lean:formalPlan-engine")
    if !(t.taskKey.tools.any (·.name == "lean:result-eval")) then
      throw (IO.userError s!"[self-test] {label}: task key is missing lean:result-eval")
  if !(baseCargo.taskKey.tools.any (·.name == "lean:cargo-test-eval")) then
    throw (IO.userError "[self-test] proof-rust-test: missing lean:cargo-test-eval")
  if baseGen.taskKey.tools.any (·.name == "lean:cargo-test-eval") then
    throw (IO.userError "[self-test] gen-cert-scan-check: unexpectedly carries lean:cargo-test-eval")
  if !(baseCargo.taskKey.tools.any (·.name == "lean:rust-check-audit")) then
    throw (IO.userError "[self-test] proof-rust-test: missing lean:rust-check-audit")
  -- Audit-root key representation: none -> null, one root -> [memberDir, rootFile]
  -- (the historical form), several roots -> [[memberDir, rootFile], ...].
  let baseFcTest ← mat "formal-check-test"
  let auditCfgOf (t : PlanTask) : String :=
    (t.taskKey.config.getObjValD "rustCheckAuditTarget").compress
  assertEq "no audit root keeps a null rustCheckAuditTarget" (auditCfgOf baseGen) "null"
  assertEq "one audit root keeps the [memberDir, rootFile] form" (auditCfgOf baseFcTest)
    (Json.arr #[toJson "crates/benitoite-cli", toJson "crates/benitoite-cli/tests/cli_process.rs"]).compress
  assertEq "two audit roots use the list-of-pairs form" (auditCfgOf baseCargo)
    (Json.arr #[
      Json.arr #[toJson "crates/benitoite-cli", toJson "crates/benitoite-cli/examples/answer_proof_queries.rs"],
      Json.arr #[toJson "crates/benitoite-cli", toJson "crates/benitoite-cli/examples/answer_standard_bundle_queries.rs"]]).compress
  assertEq "proof-rust-test audits both responder example roots"
    ((baseCargo.sourceChecks.filter (·.kind == "rust-check-audit")).map (·.toolName)).toList
    ["rust-check-audit:proof-rust-test:crates/benitoite-cli/examples/answer_proof_queries.rs",
     "rust-check-audit:proof-rust-test:crates/benitoite-cli/examples/answer_standard_bundle_queries.rs"]
  -- proof-rust-test runs the tests of both responder examples.
  let hasExample (args : List String) (nm : String) : Bool :=
    (args.zip (args.drop 1)).any fun (a, b) => a == "--example" && b == nm
  let proofRustArgs := (← findSpec "proof-rust-test").argsTemplate
  for nm in ["answer_proof_queries", "answer_standard_bundle_queries"] do
    if !hasExample proofRustArgs nm then
      throw (IO.userError s!"[self-test] proof-rust-test does not run the tests of the example {nm}")
  assertEq "an example name without --example before it is not an example selection"
    (hasExample ["test", "answer_proof_queries", "--example"] "answer_proof_queries") false
  assertEq "formal-check-test keeps the single historical audit check name"
    ((baseFcTest.sourceChecks.filter (·.kind == "rust-check-audit")).map (·.toolName)).toList
    ["rust-check-audit:formal-check-test"]
  if !(baseLeanBuild.taskKey.tools.any (·.name == "lean:lean-build-eval")) then
    throw (IO.userError "[self-test] lean-build: missing lean:lean-build-eval")
  -- Per-subcommand formalSuite roots: exchange and interval stages carry
  -- different lean:formalSuite digests (their own modules' closures).
  let suiteDigestOf (t : PlanTask) : String :=
    match t.taskKey.tools.find? (·.name == "lean:formalSuite") with
    | some tool => tool.sourceDigest
    | none => ""
  if (suiteDigestOf baseSuite).isEmpty || suiteDigestOf baseSuite == suiteDigestOf baseInterval then
    throw (IO.userError "[self-test] formalSuite stages do not carry per-subcommand digests")
  -- Catalog semantic roots vs. the `formalSuite` routing table: for every
  -- stage that runs `formalSuite` under a per-subcommand semantic root,
  -- the routing arm for the stage's subcommand (or, for `independent`, for
  -- its `--stage` value) in `FormalSuite/Main.lean` must forward to that
  -- very module. Hand-maintaining the two lists apart must not drift: a
  -- routing change that forgets the catalog root would otherwise drop
  -- the actually-run code out of the stage's key silently. Stages whose
  -- bin keeps the full closure (the unported rejection stub) have no
  -- per-subcommand root to check.
  let mainText ← IO.FS.readFile (copyDir / "FormalSuite" / "Main.lean")
  let mut suiteChecked : Nat := 0
  for spec in (Catalog.fastStages ++ Catalog.fullOnlyStages ++ Catalog.localComparisonStages) do
    for bin in spec.requiredLeanBins do
      if bin.binaryTemplate == "$SUITE" then
        match bin.semanticRootModules with
        | some [m] =>
          match spec.argsTemplate with
          | sub :: rest =>
            let needle :=
              if sub == "independent" then
                match argValueAfter rest "--stage" with
                | some st => s!"some \"{st}\" =>"
                | none => "\"independent\" :: rest =>"
              else s!"\"{sub}\" :: rest =>"
            if !routesToModule mainText needle m then
              throw (IO.userError s!"[self-test] {spec.name}: catalog semantic root {m} is not where FormalSuite/Main routes '{needle}'")
            suiteChecked := suiteChecked + 1
          | [] =>
            throw (IO.userError s!"[self-test] {spec.name}: formalSuite stage without a subcommand argument")
        | some mods =>
          throw (IO.userError s!"[self-test] {spec.name}: formalSuite bin carries {mods.length} semantic roots, expected exactly one")
        | none => pure ()
  if suiteChecked < 40 then
    throw (IO.userError s!"[self-test] formalSuite routing check covered only {suiteChecked} stages (expected at least 40)")
  let probe := "\n-- self-test probe mutation\n"
  let changed (label : String) (a b : PlanTask) : IO Unit := do
    if a.taskDigest == b.taskDigest then
      throw (IO.userError s!"[self-test] {label}: key must change but did not")
  let unchanged (label : String) (a b : PlanTask) : IO Unit := do
    assertEq label a.taskDigest b.taskDigest
  -- Monitor edit: handler and suite digests unchanged; policy-selftest changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Sys" / "ProcessMonitor.lean") probe (do
    unchanged "monitor edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen
    clearCache
    unchanged "monitor edit leaves exchange-tests key unchanged" (← mat "exchange-tests") baseSuite
    clearCache
    unchanged "monitor edit leaves check-axioms key unchanged" (← matCheckAxioms) baseAxioms
    clearCache
    unchanged "monitor edit leaves standard-bundle-retry key unchanged" (← mat "standard-bundle-retry") baseRetry
    clearCache
    unchanged "monitor edit leaves proof-rust-test key unchanged" (← mat "proof-rust-test") baseCargo
    clearCache
    changed "monitor edit changes policy-selftest key" (← mat "policy-selftest") basePolicy)
  -- Execution capture edit: exactly the stages that spawn subprocesses change.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Sys" / "ProcessExec.lean") probe (do
    changed "exec edit changes exchange-tests key" (← mat "exchange-tests") baseSuite
    clearCache
    changed "exec edit changes check-axioms key" (← matCheckAxioms) baseAxioms
    clearCache
    changed "exec edit changes standard-bundle-retry key" (← mat "standard-bundle-retry") baseRetry
    clearCache
    unchanged "exec edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen
    clearCache
    unchanged "exec edit leaves check-evidence key unchanged" (← mat "check-evidence") baseEv)
  -- Execution C helper edit: same partition as the Lean half.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Sys" / "process_exec.c") probe (do
    changed "exec C edit changes exchange-tests key" (← mat "exchange-tests") baseSuite
    clearCache
    unchanged "exec C edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen)
  -- Dispatch edit: the routing table decides which handler a subcommand reaches and how its
  -- arguments are passed, so every `$PLAN` stage carries its bytes (`lean-entry:$PLAN`); the
  -- `$SUITE` stages, routed by `FormalSuite/Main.lean`, do not.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Dispatch.lean") probe (do
    changed "dispatch edit changes check-axioms key" (← matCheckAxioms) baseAxioms
    clearCache
    changed "dispatch edit changes standard-bundle-retry key" (← mat "standard-bundle-retry") baseRetry
    clearCache
    changed "dispatch edit changes gen-cert-scan-check key" (← mat "gen-cert-scan-check") baseGen
    clearCache
    unchanged "dispatch edit leaves exchange-tests key unchanged" (← mat "exchange-tests") baseSuite
    clearCache
    changed "dispatch edit changes policy-selftest key" (← mat "policy-selftest") basePolicy)
  -- FormalSuite routing edit: every `$SUITE` stage changes, no `$PLAN` stage does.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalSuite" / "Main.lean") probe (do
    changed "suite routing edit changes exchange-tests key" (← mat "exchange-tests") baseSuite
    clearCache
    unchanged "suite routing edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen)
  -- Catalog edit: other stages' keys unchanged (settings travel in config).
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Catalog.lean") probe (do
    unchanged "catalog edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen
    clearCache
    unchanged "catalog edit leaves exchange-tests key unchanged" (← mat "exchange-tests") baseSuite)
  -- Proof fixture edits: `proof-independent` reads the three real proof
  -- fixtures at run time (as does `policy-selftest`), so an edit of any one
  -- of them changes both keys, while an unrelated document leaves the
  -- `proof-independent` key unchanged.
  clearCache
  let baseProofIndependent ← mat "proof-independent"
  for rel in Catalog.proofFixtureInputs do
    clearCache
    let _ ← withMutatedFile (copyDir / rel) probe (do
      changed s!"{rel} edit changes proof-independent key" (← mat "proof-independent") baseProofIndependent
      clearCache
      changed s!"{rel} edit changes policy-selftest key" (← mat "policy-selftest") basePolicy)
  clearCache
  let _ ← withMutatedFile (copyDir / "scripts" / "check" / "fixtures" / "formal-surface-approval.md") probe (do
    unchanged "unrelated document edit leaves proof-independent key unchanged" (← mat "proof-independent") baseProofIndependent)
  -- `policy-selftest` copies the formal tree and reads its limits, routing files, catalogs,
  -- manifests, and fixtures from the live tree, so its key carries the whole formal tree: an
  -- edit of any of them changes the key, and the planned `formal-tree` source check refuses it.
  if !(basePolicy.taskKey.tools.any (·.name == "formal-tree")) then
    throw (IO.userError "[self-test] policy-selftest: task key is missing formal-tree")
  Runner.verifySourceChecks copyRoots basePolicy.sourceChecks "[self-test pre-run]"
  for rel in ["FormalPlan/limits.json", "FormalSuite/Main.lean", "tests/batch3-exchange/manifest.json",
      "exchange/desugar_export/exchange-manifest.json", "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json",
      "scripts/check/fixtures/formal-surface-approval.md"] do
    clearCache
    -- A JSON file gains trailing white space, which keeps it valid for the planner's own reads.
    let extra := if rel.endsWith ".json" then " \n" else probe
    let _ ← withMutatedFile (copyDir / rel) extra (do
      changed s!"{rel} edit changes policy-selftest key" (← mat "policy-selftest") basePolicy
      assertThrows s!"{rel} edit refused by the formal-tree source check" "source closure mismatch for 'formal-tree'"
        (Runner.verifySourceChecks copyRoots basePolicy.sourceChecks "[self-test pre-run]"))
  -- The real bundle retry reads the standard bundle test and the fixed
  -- certificate archive at run time, and runs the retry handler, so an edit
  -- of any of them changes its key; an unrelated document does not. The
  -- bundle inputs are left out because these checks run without a bundle.
  let retryRealSpec := { (← findSpec "standard-bundle-retry-real-1") with bundleInputs := [] }
  clearCache
  let baseRetryReal ← matSpec retryRealSpec
  for rel in ["tests/StandardBundleCertificates.lean",
      "Benitoite/Exchange/standard/bundle-certificates.json",
      "FormalPlan/Generators/RetryBundle.lean"] do
    clearCache
    let _ ← withMutatedFile (copyDir / rel) probe (do
      changed s!"{rel} edit changes standard-bundle-retry-real-1 key"
        (← matSpec retryRealSpec) baseRetryReal)
  clearCache
  let _ ← withMutatedFile (copyDir / "scripts" / "check" / "fixtures" / "formal-surface-approval.md") probe (do
    unchanged "unrelated document edit leaves standard-bundle-retry-real-1 key unchanged"
      (← matSpec retryRealSpec) baseRetryReal)
  -- The shared independent batch key: an edit of its module changes the surface-all key (the
  -- module is in the stage's semantic closure and not excluded from it). The bundle inputs are
  -- left out because these checks run without a bundle.
  let surfaceAllSpec := { (← findSpec "surface-all") with bundleInputs := [] }
  clearCache
  let baseSurfaceAll ← matSpec surfaceAllSpec
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Surface" / "IndependentBatch.lean") probe (do
    changed "independent batch key edit changes surface-all key" (← matSpec surfaceAllSpec) baseSurfaceAll)
  -- Finalize edit: a $PLAN handler stage's key unchanged.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Finalize.lean") probe (do
    unchanged "finalize edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen)
  -- Import-closure computation edit: the separated Rust audit is unaffected.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Repo" / "ImportClosure.lean") probe (do
    unchanged "import-closure edit leaves proof-rust-test key unchanged" (← mat "proof-rust-test") baseCargo
    clearCache
    unchanged "import-closure edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen)
  -- Result evaluation edit: every run stage's key changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "ResultEval.lean") probe (do
    changed "ResultEval edit changes gen-cert-scan-check key" (← mat "gen-cert-scan-check") baseGen
    clearCache
    changed "ResultEval edit changes exchange-tests key" (← mat "exchange-tests") baseSuite
    clearCache
    changed "ResultEval edit changes check-evidence key" (← mat "check-evidence") baseEv)
  -- Axiom handler edit: check-axioms changes, gen-cert-scan-check does not.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Checks" / "Axioms.lean") probe (do
    changed "Axioms handler edit changes check-axioms key" (← matCheckAxioms) baseAxioms
    unchanged "Axioms handler edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen)
  -- Retry-bundle handler edit: standard-bundle-retry changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Generators" / "RetryBundle.lean") probe (do
    changed "RetryBundle handler edit changes standard-bundle-retry key" (← mat "standard-bundle-retry") baseRetry
    clearCache
    unchanged "RetryBundle handler edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check") baseGen)
  -- Cert-scan handler edit: gen-cert-scan-check changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "CertScanGen.lean") probe (do
    changed "CertScanGen edit changes gen-cert-scan-check key" (← mat "gen-cert-scan-check") baseGen)
  -- formalSuite subcommand edit: only that subcommand's stage changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalSuite" / "Tests" / "IntervalTests.lean") probe (do
    changed "IntervalTests edit changes interval-independent key" (← mat "interval-independent") baseInterval
    clearCache
    unchanged "IntervalTests edit leaves exchange-tests key unchanged" (← mat "exchange-tests") baseSuite)
  -- Cargo output verification edit: only the cargo-test stage changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "CargoTestEval.lean") probe (do
    changed "CargoTestEval edit changes proof-rust-test key" (← mat "proof-rust-test") baseCargo
    assertEq "CargoTestEval edit leaves gen-cert-scan-check key unchanged" (← mat "gen-cert-scan-check").taskDigest baseGen.taskDigest)
  -- Export-stage freshness keys: the code that runs and judges an export
  -- (capture, exit-code reading, Cargo-test verdict, result collection)
  -- is in the key; the monitor, the catalog, and plan wiring are not.
  let exportSpec ← match Catalog.exportStages.find? (·.name == "coverage-export") with
    | some sp => pure sp
    | none => throw (IO.userError "[self-test] coverage-export not in catalog export stages")
  let baseExportKey ← Prepare.exportStageKey copyRoots exportSpec
  let exportKeyNow : IO String := Prepare.exportStageKey copyRoots exportSpec
  let exportChanged (label : String) (k : String) : IO Unit := do
    if k == baseExportKey then
      throw (IO.userError s!"[self-test] {label}: export key must change but did not")
  let exportUnchanged (label : String) (k : String) : IO Unit :=
    assertEq label k baseExportKey
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "CargoTestEval.lean") probe (do
    exportChanged "CargoTestEval edit changes export key" (← exportKeyNow))
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "ExportRun.lean") probe (do
    exportChanged "ExportRun edit changes export key" (← exportKeyNow))
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Sys" / "ProcessExec.lean") probe (do
    exportChanged "ProcessExec edit changes export key" (← exportKeyNow))
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Sys" / "process_exec.c") probe (do
    exportChanged "process_exec.c edit changes export key" (← exportKeyNow))
  let _ ← withMutatedFile (copyDir / "FormalCore" / "Sys" / "ProcessMonitor.lean") probe (do
    exportUnchanged "monitor edit leaves export key unchanged" (← exportKeyNow))
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Catalog.lean") probe (do
    exportUnchanged "catalog edit leaves export key unchanged" (← exportKeyNow))
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Dispatch.lean") probe (do
    exportUnchanged "dispatch edit leaves export key unchanged" (← exportKeyNow))
  -- Lean build output verification edit: only the lean-build stage changes.
  clearCache
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "LeanBuildEval.lean") probe (do
    changed "LeanBuildEval edit changes lean-build key" (← mat "lean-build") baseLeanBuild)
  -- StageSpec field flips: each deciding field reaches the key.
  clearCache
  let exSpec ← findSpec "exchange-tests"
  changed "passProofArgs flip changes key" (← matSpec { exSpec with passProofArgs := !exSpec.passProofArgs }) baseSuite
  clearCache
  changed "argsTemplate flip changes key" (← matSpec { exSpec with argsTemplate := exSpec.argsTemplate ++ ["--probe-extra"] }) baseSuite
  clearCache
  changed "cmdTemplate flip changes key" (← matSpec { exSpec with cmdTemplate := "true" }) baseSuite
  clearCache
  changed "cwdRole flip changes key" (← matSpec { exSpec with cwdRole := "sandbox" }) baseSuite
  clearCache
  changed "verifyCargoTests flip changes key" (← matSpec { exSpec with verifyCargoTests := !exSpec.verifyCargoTests }) baseSuite
  clearCache
  changed "verifyLeanBuild flip changes key" (← matSpec { exSpec with verifyLeanBuild := !exSpec.verifyLeanBuild }) baseSuite
  clearCache
  let cargoSpec ← findSpec "proof-rust-test"
  changed "rustCheckAuditTargets removal changes key" (← matSpec { cargoSpec with rustCheckAuditTargets := [] }) baseCargo
  clearCache
  changed "removing the second audit root changes key"
    (← matSpec { cargoSpec with rustCheckAuditTargets := cargoSpec.rustCheckAuditTargets.take 1 }) baseCargo
  -- Two distinct Lean bins under one tool name must be rejected, not
  -- silently deduplicated into a single key entry.
  clearCache
  let dupBinSpec : Catalog.StageSpec :=
    { exSpec with requiredLeanBins := [Catalog.binFormalSuiteExchange,
        { Catalog.binFormalSuiteExchange with
          semanticRootModules := some ["FormalSuite.Tests.IntervalTests"] }] }
  assertThrows "duplicate Lean tool name with different bins rejected" "duplicate Lean tool name"
    (matSpec dupBinSpec)
  -- Local freshness on the copy: an unrebuilt Main edit is rejected through the receipt.
  let freshStore := tmpRoot / "freshness-store"
  IO.FS.createDirAll freshStore
  let planExe := roots.formal / ".lake" / "build" / "bin" / "formalPlan"
  let (liveDig, _) ← leanSourceClosure copyDir ["FormalPlan.Main"]
  let _ ← recordLocalBuild freshStore "selftest-machine" "lean:formalPlan" liveDig planExe
  let _ ← withMutatedFile (copyDir / "FormalPlan" / "Main.lean") probe (do
    assertThrows "stale formalPlan binary rejected after Main edit" "stale local build"
      (Runner.verifyFormalPlanSelf copyRoots (some freshStore) planExe (some "selftest-machine")))
  -- cas-invalidate: discarding a passed entry makes the next run re-execute.
  let invStore := tmpRoot / "inv-store"
  let invProc := tmpRoot / "inv-proc"
  IO.FS.createDirAll invProc
  writeTestLimits tmpRoot
  let invRoots : RepoRoots := { formal := tmpRoot, processor := invProc }
  let counter := tmpRoot / "inv-counter.txt"
  let invKey : TaskKey := ({ stage := "gen-cert-scan-check", config := Json.null } : TaskKey).normalize
  let invTask : PlanTask := {
    id := "gen-cert-scan-check-0000", stage := "gen-cert-scan-check",
    taskKey := invKey, taskDigest := invKey.digest,
    cmd := "/bin/sh", args := #["-c", s!"printf 'x\\n' >> '{counter}'"],
    cwdRole := "sandbox"
  }
  let invOpts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan", suiteExe := tmpRoot / "dummy-suite",
    machineName := some "machine-a"
  }
  let countRuns : IO Nat := do
    if (← counter.pathExists) then
      let txt ← IO.FS.readFile counter
      return ((txt.splitOn "\n").filter (fun s => !s.isEmpty)).length
    return 0
  let (_, invCold) ← Runner.runTask invRoots invStore invTask invOpts
  assertEq "cas-invalidate setup: cold run executes" invCold false
  let (_, invWarm) ← Runner.runTask invRoots invStore invTask invOpts
  assertEq "cas-invalidate setup: warm run hits CAS" invWarm true
  assertEq "cas-invalidate by stage removes one entry" (← Cas.invalidatePassed invStore ["gen-cert-scan-check"] [] false) 1
  assertEq "cas-invalidate by stage empties the lookup" (← lookupPassed invStore invTask.taskDigest invTask.taskKey).isNone true
  let (_, invAfter) ← Runner.runTask invRoots invStore invTask invOpts
  assertEq "run after cas-invalidate re-executes" invAfter false
  assertEq "re-execution actually ran the command" (← countRuns) 2
  assertEq "cas-invalidate by digest removes one entry" (← Cas.invalidatePassed invStore [] [invTask.taskDigest] false) 1
  assertThrows "cas-invalidate without selection refuses" "nothing selected"
    (Cas.invalidatePassed invStore [] [] false)
  assertThrows "cas-invalidate rejects a malformed digest" "invalid task digest"
    (Cas.invalidatePassed invStore [] ["zz"] false)
  -- Safety: an unknown stage name, or one bad digest among good ones,
  -- removes nothing at all.
  let (_, invWarm2) ← Runner.runTask invRoots invStore invTask invOpts
  assertEq "cas-invalidate safety setup: entry re-stored" invWarm2 false
  assertThrows "cas-invalidate rejects an unknown stage name" "unknown stage"
    (Cas.invalidatePassed invStore ["no-such-stage"] [] false)
  assertEq "unknown stage name removes nothing" (← lookupPassed invStore invTask.taskDigest invTask.taskKey).isSome true
  assertThrows "one bad digest refuses the whole invalidation" "invalid task digest"
    (Cas.invalidatePassed invStore [] [invTask.taskDigest, "zz"] false)
  assertEq "refused invalidation removes nothing" (← lookupPassed invStore invTask.taskDigest invTask.taskKey).isSome true
  -- Dependents: discarding an upstream stage also discards the downstream
  -- entry whose key references the upstream digest.
  let depStore := tmpRoot / "dep-store"
  let upKey : TaskKey := ({ stage := "refinement-axioms", config := Json.null } : TaskKey).normalize
  let upTask : PlanTask := {
    id := "refinement-axioms-0000", stage := "refinement-axioms",
    taskKey := upKey, taskDigest := upKey.digest,
    cmd := "/bin/sh", args := #["-c", s!"printf 'u\\n' >> '{counter}'"],
    cwdRole := "sandbox"
  }
  let downKey : TaskKey := ({ stage := "check-axioms", config := Json.mkObj [
    ("upstreamArtifact", Json.mkObj [("taskDigest", toJson upKey.digest)])] } : TaskKey).normalize
  let downTask : PlanTask := {
    id := "check-axioms-0000", stage := "check-axioms",
    taskKey := downKey, taskDigest := downKey.digest,
    cmd := "/bin/sh", args := #["-c", s!"printf 'd\\n' >> '{counter}'"],
    cwdRole := "sandbox"
  }
  let _ ← Runner.runTask invRoots depStore upTask invOpts
  let _ ← Runner.runTask invRoots depStore downTask invOpts
  let (_, depWarm) ← Runner.runTask invRoots depStore downTask invOpts
  assertEq "dependent setup: downstream hits CAS" depWarm true
  assertEq "invalidating upstream also removes the dependent" (← Cas.invalidatePassed depStore ["refinement-axioms"] [] false) 2
  assertEq "dependent entry removed with upstream" (← lookupPassed depStore downTask.taskDigest downTask.taskKey).isNone true
  let (_, depAfter) ← Runner.runTask invRoots depStore downTask invOpts
  assertEq "downstream re-executes after upstream invalidation" depAfter false
  -- Digest selection discards dependents on its own: in a clean store
  -- (no broken sibling) invalidating the upstream by digest removes
  -- the upstream and its dependent, two entries. Pinned before the
  -- broken-sibling cases below so the downstream count itself is what
  -- a regression in the digest closure breaks.
  let cleanStore := tmpRoot / "clean-dep-store"
  let _ ← Runner.runTask invRoots cleanStore upTask invOpts
  let _ ← Runner.runTask invRoots cleanStore downTask invOpts
  let (_, cleanWarm) ← Runner.runTask invRoots cleanStore downTask invOpts
  assertEq "clean digest setup: downstream hits CAS" cleanWarm true
  assertEq "cas-invalidate by digest removes upstream and dependent (clean store)"
    (← Cas.invalidatePassed cleanStore [] [upKey.digest] false) 2
  assertEq "clean digest invalidation removed the dependent entry"
    (← lookupPassed cleanStore downTask.taskDigest downTask.taskKey).isNone true
  -- A broken (unparseable) entry must not block `--digest`/`--all`
  -- invalidation: those selections never parse results, so the broken
  -- entry can always be discarded (stage selection still parses).
  let brokenStore := tmpRoot / "broken-inv-store"
  let _ ← Runner.runTask invRoots brokenStore invTask invOpts
  let brokenDigest := String.ofList (List.replicate 64 'a')
  let brokenDir := brokenStore / "tasks" / brokenDigest
  IO.FS.createDirAll brokenDir
  IO.FS.writeFile (brokenDir / "result.json") "not-json\n"
  assertEq "cas-invalidate by digest ignores a broken sibling entry"
    (← Cas.invalidatePassed brokenStore [] [invTask.taskDigest] false) 1
  assertEq "digest invalidation removed the good entry despite broken sibling"
    (← lookupPassed brokenStore invTask.taskDigest invTask.taskKey).isNone true
  assertEq "broken sibling entry untouched by digest invalidation" (← brokenDir.pathExists) true
  assertEq "cas-invalidate --all removes the broken entry without parsing it"
    (← Cas.invalidatePassed brokenStore [] [] true) 1
  assertEq "broken entry gone after --all" (← brokenDir.pathExists) false
  -- Digest selection discards dependents too, and a broken sibling
  -- blocks stage selection but not the digest closure.
  let _ ← Runner.runTask invRoots depStore upTask invOpts
  let (_, depWarm2) ← Runner.runTask invRoots depStore downTask invOpts
  assertEq "digest-invalidation setup: downstream hits CAS" depWarm2 true
  let broken2Digest := String.ofList (List.replicate 64 'b')
  let broken2Dir := depStore / "tasks" / broken2Digest
  IO.FS.createDirAll broken2Dir
  IO.FS.writeFile (broken2Dir / "result.json") "not-json\n"
  assertThrows "cas-invalidate by stage blocked by broken sibling" "unparseable entry"
    (Cas.invalidatePassed depStore ["refinement-axioms"] [] false)
  assertEq "blocked stage invalidation removes nothing"
    (← lookupPassed depStore downTask.taskDigest downTask.taskKey).isSome true
  assertEq "cas-invalidate by digest removes upstream and dependent despite broken sibling"
    (← Cas.invalidatePassed depStore [] [upKey.digest] false) 2
  assertEq "digest invalidation removed the dependent entry"
    (← lookupPassed depStore downTask.taskDigest downTask.taskKey).isNone true
  assertEq "broken sibling untouched by digest invalidation" (← broken2Dir.pathExists) true
  -- The real working tree must be byte-identical throughout, both over
  -- the copied subset and over the whole tree.
  assertEq "real tree unchanged by semantic key partition suite"
    (← snapshotTreeHashOfRels roots.formal copyRels) realHashBefore
  assertEq "whole real tree unchanged by semantic key partition suite"
    (← snapshotWholeTree roots.formal) wholeHashBefore

/-- The `benitoite-formal-*` scope unit a `/proc/<pid>/cgroup` text names:
    the innermost such segment of the unified hierarchy's `0::` line, read
    as `Runner.scopeChild` reads it (lines of other hierarchies are not
    looked at). -/
private def cgroupScopeUnit? (text : String) : Option String := Id.run do
  let mut rel : Option String := none
  for line in text.splitOn "\n" do
    if line.startsWith "0::" then
      rel := some ((line.drop 3).trimAscii.toString)
  match rel with
  | none => none
  | some r =>
    ((r.splitOn "/").filter fun seg =>
      seg.startsWith "benitoite-formal-" && seg.endsWith ".scope").getLast?

/-- Whether a `systemctl list-units --no-legend --full` listing has a row
    whose unit column is exactly `unit` (a leading status marker such as
    `●` is skipped). -/
private def unitListed (listing unit : String) : Bool :=
  (listing.splitOn "\n").any fun line =>
    let cols := (line.trimAscii.toString.splitOn " ").filter (· != "")
    let cols := match cols with
      | m :: rest => if m == "●" || m == "*" then rest else cols
      | [] => []
    cols.head? == some unit

/-- Waits, listing `rounds` more times 200 ms apart, until `unit` is no
    longer registered. `list` gives the exit code, standard output, and
    standard error of one listing; a listing that fails is an error, never
    an empty listing. -/
private def waitScopeUnitGone (list : IO (UInt32 × String × String)) (unit : String)
    (rounds : Nat := 25) : IO Unit := do
  for i in [0:rounds + 1] do
    let (code, out, err) ← list
    if code != 0 then
      throw (IO.userError s!"[self-test] linux cgroup escaped timeout: systemctl list-units exited {code}: {err.trimAscii}")
    if !(unitListed out unit) then
      return
    if i < rounds then
      IO.sleep 200
  throw (IO.userError s!"[self-test] linux cgroup escaped timeout: the run's scope unit {unit} remains registered after the run")

/--
Short-lived process measurement: commands that finish before (or between)
monitor samples are still measured from the kernel's peak record, a brief
memory spike is still caught after exit (with the first sample delayed
past the child's whole life, so the kernel record is the only witness), a
sustained excess is killed with its whole group, a simulated monitor
failure fails closed, broken `ps` samples (unparseable, rootless, empty,
erroring, throwing) fail closed through the same synthesis, a descendant
in its own process group is killed with its root on timeout and on OOM,
a child spawned from a SIGPIPE-ignoring parent still dies by SIGPIPE
(directly and through the Linux cgroup helper, after whose timeout no
escaped descendant or scope unit remains, and through which `$` in the
arguments and the empty-environment entries reaches the command
unchanged; the systemd version is read from `systemd-run --version`, with
its line shapes pinned at the edges, and a version that cannot be read
refuses the run without starting it, unmeasured, which the verdict
reports as a measurement failure on every platform), the child
environment is matched and searched by variable name (same-length
neighbours untouched, `-KEY` removing only its key, a bare command
found through the child's `PATH` after a same-length decoy, a relative
PATH component resolved in the child's directory), no parent fd leaks
into a managed child (including a deliberately non-close-on-exec parent
fd) and capture duplicates are close-on-exec, a
blocked stdin transfer stays under its deadline, the pure cgroup
verdict judges OOM/within-limit/unmeasured records from the kernel
evidence alone (Linux only for the scope runs themselves), the captured
streams stay byte-exact, and the scope check after a cgroup timeout reads
its unit from the `0::` line, compares the unit column whole, and fails
on a failing listing.
-/
private def testShortLivedProcesses (tmpRoot : System.FilePath) : IO Unit := do
  -- The scope unit is read from the `0::` line only, and the innermost
  -- `benitoite-formal-*` segment of it is taken.
  assertEq "cgroup scope unit: unified line"
    (cgroupScopeUnit? "0::/user.slice/app.slice/benitoite-formal-1-2.scope/child\n")
    (some "benitoite-formal-1-2.scope")
  assertEq "cgroup scope unit: other hierarchies' lines are not read"
    (cgroupScopeUnit? "0::/app.slice/benitoite-formal-1-2.scope/child\n1:name=systemd:/app.slice/benitoite-formal-9-9.scope\n")
    (some "benitoite-formal-1-2.scope")
  assertEq "cgroup scope unit: innermost scope"
    (cgroupScopeUnit? "0::/app.slice/benitoite-formal-5-5.scope/child/app.slice/benitoite-formal-1-2.scope/child")
    (some "benitoite-formal-1-2.scope")
  assertEq "cgroup scope unit: none without a 0:: line"
    (cgroupScopeUnit? "1:name=systemd:/app.slice/benitoite-formal-9-9.scope\n") none
  -- A listed unit is found by its whole unit column only.
  assertEq "unit listed: plain row"
    (unitListed "  benitoite-formal-1-2.scope loaded active running x\n" "benitoite-formal-1-2.scope") true
  assertEq "unit listed: row with a status marker"
    (unitListed "● benitoite-formal-1-2.scope loaded failed failed x\n" "benitoite-formal-1-2.scope") true
  assertEq "unit listed: another unit's row"
    (unitListed "  benitoite-formal-1-23.scope loaded active running x\n  xbenitoite-formal-1-2.scope loaded active running x\n"
      "benitoite-formal-1-2.scope") false
  assertEq "unit listed: empty listing" (unitListed "" "benitoite-formal-1-2.scope") false
  -- A failing listing is an error, not an empty listing; a unit that stays
  -- listed is an error; a listing without the unit passes.
  assertThrows "scope wait: failing listing" "systemctl list-units exited 1: Failed to connect to bus"
    (waitScopeUnitGone (pure (1, "", "Failed to connect to bus\n")) "benitoite-formal-1-2.scope" 0)
  assertThrows "scope wait: unit stays listed" "remains registered"
    (waitScopeUnitGone (pure (0, "  benitoite-formal-1-2.scope loaded active running x\n", ""))
      "benitoite-formal-1-2.scope" 0)
  waitScopeUnitGone (pure (0, "", "")) "benitoite-formal-1-2.scope" 0
  -- 20 parallel runs of a command that exits within a few milliseconds.
  let mkTrue : IO CmdResult := FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/usr/bin/true", args := #[],
    timeoutSec := some 30, memoryLimitBytes := some (8 * 1024 * 1024 * 1024)
  }
  let results ← runParallel 4 ((Array.range 20).map fun _ => mkTrue)
  assertEq "short-lived: all 20 runs completed" results.size 20
  for r in results do
    assertEq "short-lived: exit code 0" r.exitCode 0
    assertEq "short-lived: process group" r.processGroup true
    assertEq "short-lived: memory measured" r.memoryMeasured true
    match r.peakRssBytes with
    | some pk =>
      if pk == 0 then throw (IO.userError "[self-test] short-lived: peak RSS is zero")
    | none => throw (IO.userError "[self-test] short-lived: peak RSS missing")
  -- The spike allocator really allocates and exits 0 on its own.
  let appPath ← IO.appPath
  let spikeOk ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := appPath.toString, args := #["_spike-child", "8"],
    timeoutSec := some 30, memoryLimitBytes := some (256 * 1024 * 1024)
  }
  assertEq "spike-child allocates and exits 0" spikeOk.exitCode 0
  -- Brief spike with no sample taken (first sample delayed 15s): exceeds
  -- the limit only momentarily, then exits; the kernel peak must still
  -- prove the excess after exit.
  let spikeRes ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := appPath.toString, args := #["_spike-child", "48"],
      timeoutSec := some 30, memoryLimitBytes := some (16 * 1024 * 1024)
    } none none (some 15000)
  assertEq "spike: memory measured" spikeRes.memoryMeasured true
  assertEq "spike: post-exit OOM detected from kernel peak" spikeRes.oomKilled true
  match spikeRes.peakRssBytes with
  | some pk =>
    if pk < 32 * 1024 * 1024 then
      throw (IO.userError s!"[self-test] spike: kernel peak {pk} below the spiked allocation")
  | none => throw (IO.userError "[self-test] spike: peak RSS missing")
  -- A failed monitor fails closed even though the kernel recorded a peak.
  -- The command outlives the watcher's first check, which stops it at once.
  let simRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/sh", args := #["-c", "sleep 5"], timeoutSec := some 10,
    memoryLimitBytes := some (256 * 1024 * 1024),
    simulateMeasurementFailure := true
  }
  assertEq "simulated monitor failure: not measured" simRes.memoryMeasured false
  assertEq "simulated monitor failure: measurement error recorded" simRes.measurementError?.isSome true
  if simRes.exitCode == 0 then
    throw (IO.userError "[self-test] simulated monitor failure: exit code must be raised to 1")
  -- `ps` parsing units: tabs and repeated spaces separate fields, a
  -- non-numeric field makes the whole sample unparseable, and the
  -- summary reports the root's presence faithfully.
  assertEq "ps parse: tab and space separated rows" (parsePsRows "1\t2\t3\t4\n  5   6\t7  8 \n").size 2
  assertEq "ps parse: non-numeric field yields no row" (parsePsRows "1 2 x 4\n").size 0
  match summarizePsOutput "garbage\n1 2 x 4\n" 4242 with
  | .error _ => pure ()
  | .ok v => throw (IO.userError s!"[self-test] ps summarize: garbage output must be an error, got {v}")
  match summarizePsOutput "10 1 10 100\n20 10 10 50\n" 10 with
  | .ok (bytes, pids, rootSeen) =>
    assertEq "ps summarize: root present in sample" rootSeen true
    assertEq "ps summarize: tree RSS sums the group" bytes (150 * 1024)
    assertEq "ps summarize: tree pids" pids.size 2
  | .error e => throw (IO.userError s!"[self-test] ps summarize: valid sample rejected: {e}")
  match summarizePsOutput "10 1 10 100\n" 999 with
  | .ok (_, _, rootSeen) =>
    assertEq "ps summarize: absent root reported absent" rootSeen false
  | .error e => throw (IO.userError s!"[self-test] ps summarize: rootless sample rejected: {e}")
  match summarizePsOutput "" 999 with
  | .ok (bytes, pids, rootSeen) =>
    assertEq "ps summarize: empty output is an empty sample" (bytes, pids.size, rootSeen) (0, 0, false)
  | .error e => throw (IO.userError s!"[self-test] ps summarize: empty output rejected: {e}")
  -- A silently broken monitor through the real watcher synthesis: each
  -- injected `ps` failure mode (unparseable output, root pid missing
  -- from a valid sample, empty output, a sampler error, a throwing
  -- sampler) must fail closed as `memoryMeasured = false` with a
  -- recorded measurement error — not pass on the kernel peak alone.
  let brokenSamplers : List (String × PsSampler) := [
    ("unparseable ps output", pure (.ok "not ps output\nx y z w\n")),
    ("root pid missing from sample", pure (.ok "1 1 1 100\n2 1 1 100\n")),
    ("empty ps output", pure (.ok "")),
    ("sampler error", pure (.error "injected ps failure")),
    ("throwing sampler", throw (IO.userError "injected ps failure"))
  ]
  for (label, sampler) in brokenSamplers do
    let r ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := "/bin/sh", args := #["-c", "sleep 5"],
      timeoutSec := some 10, memoryLimitBytes := some (256 * 1024 * 1024)
    } none none none (some sampler)
    assertEq s!"broken monitor ({label}): not measured" r.memoryMeasured false
    assertEq s!"broken monitor ({label}): measurement error recorded" r.measurementError?.isSome true
    if r.exitCode == 0 then
      throw (IO.userError s!"[self-test] broken monitor ({label}): exit code must not be 0")
  -- SIGPIPE disposition reset: `_sigpipe-parent` ignores SIGPIPE, then
  -- spawns `/bin/sh -c 'kill -s PIPE $$; ...'` through the engine. The
  -- shell must die by its own SIGPIPE (exit 141); if the engine let the
  -- inherited ignore through it would survive with 0.
  let sigpipeRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := appPath.toString, args := #["_sigpipe-parent"],
    timeoutSec := some 20, memoryLimitBytes := some (256 * 1024 * 1024)
  }
  assertEq "sigpipe probe parent: exit code 0" sigpipeRes.exitCode 0
  if (sigpipeRes.stdout.splitOn "grandchild exitCode=141").length < 2 then
    throw (IO.userError s!"[self-test] sigpipe probe: grandchild must die by SIGPIPE (141), stdout was '{sigpipeRes.stdout}'")
  -- Sustained excess in a grandchild: killed, and no survivor remains in
  -- the child's own process group (counted by pgid, not by scanning the
  -- whole machine's command lines).
  let pidFile := tmpRoot / "oom-root.pid"
  let oomRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/sh",
    args := #["-c", "printf '%s' \"$$\" > \"$2\"; \"$1\" _oom-child 64 10 & wait", "--", appPath.toString, pidFile.toString],
    timeoutSec := some 15, memoryLimitBytes := some (16 * 1024 * 1024)
  }
  assertEq "running OOM: killed" oomRes.oomKilled true
  assertEq "running OOM: measured" oomRes.memoryMeasured true
  let rootPidStr := (← IO.FS.readFile pidFile).trimAscii.toString
  let ps ← IO.Process.output { cmd := "/bin/ps", args := #["-A", "-o", "pid=,pgid=,command="] }
  let survivors := (ps.stdout.splitOn "\n").filter (fun l =>
    let toks := ((l.replace "\t" " ").splitOn " ").filter (fun s => !s.isEmpty)
    match toks with
    | _pidTok :: pgidTok :: _rest => pgidTok == rootPidStr && (l.splitOn "_oom-child").length > 1
    | _ => false)
  if !survivors.isEmpty then
    throw (IO.userError s!"[self-test] running OOM: surviving _oom-child processes in group {rootPidStr}: {survivors}")
  -- Escaped process-group descendants die with their root: the root
  -- (`_escaped-parent`) starts a child in its own process group and
  -- stays alive, so the kill must sample the tree before killing the
  -- root's group (killing the root's group first reparents the escaped
  -- child to init, where no tree sample can see it). The timeout path
  -- and the memory-limit path are exercised separately, and the
  -- escaped child's pid is checked dead afterwards.
  let pidAlive : Nat → IO Bool := fun pid => do
    try
      let r ← IO.Process.output { cmd := "/bin/kill", args := #["-0", toString pid] }
      return r.exitCode == 0
    catch _ =>
      return false
  let pidGone : Nat → IO Bool := fun pid => do
    let mut rounds : Nat := 0
    let mut gone := false
    while !gone && rounds < 30 do
      if (← pidAlive pid) then
        IO.sleep 100
        rounds := rounds + 1
      else
        gone := true
    pure gone
  let escTimeoutPidFile := tmpRoot / "escaped-timeout.pid"
  let escTimeoutRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := appPath.toString, args := #["_escaped-parent", escTimeoutPidFile.toString, "sleep"],
    timeoutSec := some 2, memoryLimitBytes := some (512 * 1024 * 1024)
  }
  assertEq "escaped-group timeout: timed out" escTimeoutRes.timedOut true
  let escTimeoutPidStr := (← IO.FS.readFile escTimeoutPidFile).trimAscii.toString
  match escTimeoutPidStr.toNat? with
  | some escPid =>
    if !(← pidGone escPid) then
      throw (IO.userError s!"[self-test] escaped-group timeout: escaped child pid {escPid} survived the timeout kill")
  | none =>
    throw (IO.userError s!"[self-test] escaped-group timeout: invalid pid file content '{escTimeoutPidStr}'")
  let escOomPidFile := tmpRoot / "escaped-oom.pid"
  let escOomRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := appPath.toString, args := #["_escaped-parent", escOomPidFile.toString, "oom"],
    timeoutSec := some 30, memoryLimitBytes := some (512 * 1024 * 1024)
  }
  assertEq "escaped-group OOM: judged OOM" escOomRes.oomKilled true
  let escOomPidStr := (← IO.FS.readFile escOomPidFile).trimAscii.toString
  match escOomPidStr.toNat? with
  | some escPid =>
    if !(← pidGone escPid) then
      throw (IO.userError s!"[self-test] escaped-group OOM: escaped child pid {escPid} survived the OOM kill")
  | none =>
    throw (IO.userError s!"[self-test] escaped-group OOM: invalid pid file content '{escOomPidStr}'")
  -- Captured streams are byte-exact (nothing from the monitor leaks in),
  -- including stdin delivered through the C pipe writer.
  let ioRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/sh",
    args := #["-c", "printf 'out-fixed'; printf 'err-fixed' >&2"],
    timeoutSec := some 30, memoryLimitBytes := some (256 * 1024 * 1024)
  }
  assertEq "streams: exit code 0" ioRes.exitCode 0
  assertEq "streams: stdout exact" ioRes.stdout "out-fixed"
  assertEq "streams: stderr exact" ioRes.stderr "err-fixed"
  assertEq "streams: memory measured" ioRes.memoryMeasured true
  let catRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/cat", args := #[],
    stdinData := some "hello\n",
    timeoutSec := some 30, memoryLimitBytes := some (256 * 1024 * 1024)
  }
  assertEq "stdin: exit code 0" catRes.exitCode 0
  assertEq "stdin: bytes exact (no trailing NUL)" catRes.stdout "hello\n"
  -- Environment names are matched by name, not by length: setting or
  -- removing one variable must never rewrite another variable that
  -- merely shares its length (HOME/USER/LANG against PATH), and a
  -- command without a slash is found through the child's own PATH even
  -- when a same-length variable precedes PATH in its environment. The
  -- child environment is read back from `/usr/bin/env` output.
  let envLookup (txt key : String) : Option String :=
    (txt.splitOn "\n").findSome? fun l =>
      if l.startsWith (key ++ "=") then some (l.drop (key.length + 1)).trimAscii.toString
      else none
  let envIndexOf (txt key : String) : Nat :=
    let rec go : List String → Nat → Nat
      | [], n => n
      | l :: ls, n => if l.startsWith (key ++ "=") then n else go ls (n + 1)
    go (txt.splitOn "\n") 0
  let envProbeDir := tmpRoot / "env-probe"
  IO.FS.createDirAll envProbeDir
  let envProbeScript := envProbeDir / "probe-env-xyz"
  -- A symlink to `env` rather than a `#!/bin/sh` script: Linux's
  -- `/bin/sh` (dash) does not keep the environment's order when it
  -- execs, and the order check below needs the child's exact order.
  let _ ← IO.Process.output { cmd := "ln", args := #["-sf", "/usr/bin/env", envProbeScript.toString] }
  let parentHome ← IO.getEnv "HOME"
  let parentLang ← IO.getEnv "LANG"
  let parentPath ← IO.getEnv "PATH"
  let envLimit := some (256 * 1024 * 1024)
  -- A same-length decoy (AFKE) is placed before PATH in the child
  -- environment and PATH is replaced: the decoy must survive, the
  -- inherited same-length variables must survive, and the bare command
  -- name must be found through the child's new PATH.
  let envRes1 ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "probe-env-xyz", args := #[],
    env := #[("AFKE", some "/nonexistent-decoy-dir"), ("PATH", none),
      ("PATH", some envProbeDir.toString)],
    -- With a memory limit on Linux this run goes through the cgroup
    -- helper too: the helper starts the command directly (no shell
    -- shim), so the environment's order and values must survive that
    -- path unchanged, which the checks below pin.
    timeoutSec := some 10, memoryLimitBytes := envLimit
  }
  assertEq "env decoy run: exit code 0" envRes1.exitCode 0
  assertEq "env decoy (same length as PATH) survives a PATH replacement"
    (envLookup envRes1.stdout "AFKE") (some "/nonexistent-decoy-dir")
  assertEq "env decoy run: child PATH is the replacement"
    (envLookup envRes1.stdout "PATH") (some envProbeDir.toString)
  if !(envIndexOf envRes1.stdout "AFKE" < envIndexOf envRes1.stdout "PATH") then
    throw (IO.userError "[self-test] env decoy run: AFKE must precede PATH in the child environment")
  match parentHome with
  | some h => assertEq "env decoy run: HOME untouched" (envLookup envRes1.stdout "HOME") (some h)
  | none => pure ()
  match parentLang with
  | some l => assertEq "env decoy run: LANG untouched" (envLookup envRes1.stdout "LANG") (some l)
  | none => pure ()
  -- Removing one variable removes only that variable.
  let envRes2 ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/usr/bin/env", args := #[],
    env := #[("ZZZZ", some "gone"), ("ZZZY", some "stays"), ("ZZZZ", none)],
    timeoutSec := some 10, memoryLimitBytes := envLimit
  }
  assertEq "env removal run: exit code 0" envRes2.exitCode 0
  assertEq "env removal: ZZZZ removed" (envLookup envRes2.stdout "ZZZZ") none
  assertEq "env removal: same-length ZZZY stays" (envLookup envRes2.stdout "ZZZY") (some "stays")
  match parentPath with
  | some p => assertEq "env removal: PATH untouched" (envLookup envRes2.stdout "PATH") (some p)
  | none => pure ()
  match parentHome with
  | some h => assertEq "env removal: HOME untouched" (envLookup envRes2.stdout "HOME") (some h)
  | none => pure ()
  -- Setting same-length variables by name sets each of them.
  let envRes3 ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/usr/bin/env", args := #[],
    env := #[("HOME", some "home-probe-value"), ("USER", some "user-probe-value"),
      ("LANG", some "lang-probe-value"), ("PATH", some envProbeDir.toString)],
    timeoutSec := some 10, memoryLimitBytes := envLimit
  }
  assertEq "env set run: exit code 0" envRes3.exitCode 0
  assertEq "env set: HOME set by name" (envLookup envRes3.stdout "HOME") (some "home-probe-value")
  assertEq "env set: USER set by name" (envLookup envRes3.stdout "USER") (some "user-probe-value")
  assertEq "env set: LANG set by name" (envLookup envRes3.stdout "LANG") (some "lang-probe-value")
  assertEq "env set: PATH set by name" (envLookup envRes3.stdout "PATH") (some envProbeDir.toString)
  -- No parent fd leaks into a managed child: the child's `/dev/fd`
  -- glob may show only the standard three and the glob's own directory
  -- fd (the lowest free number, 3). (The shell built-in glob is used
  -- rather than `ls`, which itself holds two directory fds open while
  -- listing.) On Linux the pre-fix fork path passed every parent fd
  -- through; the macOS spawn flag already closed them, so this half
  -- pins the shared behaviour.
  let fdRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/sh", args := #["-c", "echo /dev/fd/*"],
    timeoutSec := some 10, memoryLimitBytes := envLimit
  }
  assertEq "fd leak check: exit code 0" fdRes.exitCode 0
  for tok in fdRes.stdout.splitOn " " do
    let t := tok.trimAscii.toString
    if t.startsWith "/dev/fd/" then
      match (t.drop "/dev/fd/".length).trimAscii.toString.toNat? with
      | some n =>
        if n > 3 then
          throw (IO.userError s!"[self-test] fd leak check: managed child sees parent fd {n} (listing '{fdRes.stdout}')")
      | none => pure ()
  -- The parent deliberately holds descriptors *without* close-on-exec
  -- (opened through the test-support opener, flag checked first so the
  -- precondition is real): a managed child must not inherit that exact
  -- fd number. On the pre-fix Linux fork path the child closed only the
  -- fds listed before the fork, so a descriptor opened by a concurrent
  -- spawn between listing and fork leaked through; closing in the child
  -- removes the window. (macOS's spawn flag masks this half there.)
  let fdProbeFile := tmpRoot / "fd-probe.txt"
  IO.FS.writeFile fdProbeFile "x\n"
  let mut probeFds : Array UInt32 := #[]
  for _ in [:8] do
    probeFds := probeFds.push (← openNoCloexec fdProbeFile.toString)
  let mut leakFd : UInt32 := 0
  for f in probeFds do
    if f > leakFd then leakFd := f
  if leakFd > 3 then
    assertEq "probe fd has no close-on-exec flag" (← fdCloexecFlag leakFd) 0
    let leakRes ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := "/bin/sh", args := #["-c", "echo /dev/fd/*"],
      timeoutSec := some 10, memoryLimitBytes := envLimit
    }
    assertEq "non-cloexec parent fd check: exit code 0" leakRes.exitCode 0
    for tok in leakRes.stdout.splitOn " " do
      let t := tok.trimAscii.toString
      if t.startsWith "/dev/fd/" then
        match (t.drop "/dev/fd/".length).trimAscii.toString.toNat? with
        | some n =>
          if n == leakFd.toNat then
            throw (IO.userError s!"[self-test] non-cloexec parent fd check: managed child inherited parent fd {n} (listing '{leakRes.stdout}')")
        | none => pure ()
  for f in probeFds do
    if f != noFd then let _ ← closeFd f
  -- A capture-fd duplicate is close-on-exec on both platforms (checked
  -- by flag, since the macOS spawn flag would mask a missing one).
  let fdHandle ← spawnPgrp "/bin/sh" #["-c", "sleep 5"] "" #[] 0 0
  let outFd ← childFd fdHandle 1
  let dup ← dupFd outFd
  assertEq "dupFd duplicate is close-on-exec" (← fdCloexecFlag dup) 1
  let _ ← closeFd dup
  let fdPid ← childPid fdHandle
  let _ ← killPgrp fdPid
  let _ ← waitExited fdPid
  let _ ← wait4Rusage fdPid
  let errFd ← childFd fdHandle 2
  if outFd != noFd then let _ ← closeFd outFd else pure ()
  if errFd != noFd then let _ ← closeFd errFd else pure ()
  let _ ← freeChild fdHandle
  -- A stdin transfer blocked on a child that never reads is still
  -- bounded by the deadline: the watcher (started before the write)
  -- times the group out instead of letting the write hang.
  let bigStdin := String.ofList (List.replicate 262144 'x')
  let stdinT0 ← IO.monoMsNow
  let stdinBlockRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "/bin/sh", args := #["-c", "sleep 10"],
    stdinData := some bigStdin,
    timeoutSec := some 1, memoryLimitBytes := envLimit
  }
  let stdinElapsed := (← IO.monoMsNow) - stdinT0
  assertEq "blocked stdin: deadline enforced" stdinBlockRes.timedOut true
  if stdinElapsed > 8000 then
    throw (IO.userError s!"[self-test] blocked stdin: run took {stdinElapsed}ms despite a 1s deadline")
  -- A relative PATH component resolves against the child's working
  -- directory, not the parent's.
  let relDir := tmpRoot / "rel-cwd"
  IO.FS.createDirAll relDir
  let relScript := relDir / "probe-rel-xyz"
  IO.FS.writeFile relScript "#!/bin/sh\necho rel-marker\n"
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", relScript.toString] }
  let relRes ← FormalCore.Sys.ProcessMonitor.runManaged {
    cmd := "probe-rel-xyz", args := #[],
    cwd := some relDir, env := #[("PATH", some ".")],
    timeoutSec := some 10, memoryLimitBytes := envLimit
  }
  assertEq "relative PATH: exit code 0" relRes.exitCode 0
  assertEq "relative PATH: child cwd searched" relRes.stdout "rel-marker\n"
  -- The cgroup verdict (pure half, exercised on every platform): the
  -- kernel record decides. `oom_kill > 0` or a peak over the limit is
  -- OOM; a missing or broken record is unmeasured and never OOM; the
  -- exit code is not consulted at all.
  let cgLimit : Nat := 16 * 1024 * 1024
  match cgroupVerdict cgLimit (some { peak := some cgLimit, oomKill := some 1 }) true false with
  | (some pk, true, true, none) =>
    assertEq "cgroup verdict: complete OOM peak kept" pk cgLimit
    let cgFacts : ResultEval.RunFacts := {
      exitCode := 137, timedOut := false, oomKilled := true,
      measurementError? := none, processGroup := true, memoryMeasured := true,
      peakRssBytes := some pk, hasMemoryLimit := true }
    assertEq "cgroup verdict: OOM failure reason"
      (ResultEval.failureReason cgFacts none {} 10) (some "memory limit exceeded (OOM)")
  | other => throw (IO.userError s!"[self-test] cgroup verdict: complete OOM record misjudged: {repr other}")
  match cgroupVerdict cgLimit (some { peak := some 100, oomKill := some 0 }) true false with
  | (some 100, false, true, none) => pure ()
  | other => throw (IO.userError s!"[self-test] cgroup verdict: within-limit record misjudged: {repr other}")
  match cgroupVerdict cgLimit (some { peak := some 0, oomKill := some 0 }) true false with
  | (some 0, false, false, some _) => pure ()
  | other => throw (IO.userError s!"[self-test] cgroup verdict: zero peak must be unmeasured, not within-limit: {repr other}")
  match cgroupVerdict cgLimit none true false with
  | (none, false, false, some _) => pure ()
  | other => throw (IO.userError s!"[self-test] cgroup verdict: missing record must be unmeasured, not OOM: {repr other}")
  match cgroupVerdict cgLimit (some { error := some "boom" }) true false with
  | (none, false, false, some "boom") => pure ()
  | other => throw (IO.userError s!"[self-test] cgroup verdict: error record misjudged: {repr other}")
  match cgroupVerdict cgLimit (some { oomKill := some 2 }) true false with
  | (none, true, false, some _) => pure ()
  | other => throw (IO.userError s!"[self-test] cgroup verdict: oom_kill without peak must stay OOM but unmeasured: {repr other}")
  match cgroupVerdict cgLimit (some { peak := some (cgLimit + 1), oomKill := some 0 }) true false with
  | (some _, true, true, none) => pure ()
  | other => throw (IO.userError s!"[self-test] cgroup verdict: peak over limit must be OOM: {repr other}")
  -- The systemd version is read from the first line of
  -- `systemd-run --version`; from 254 on `systemd-run` is told not to
  -- expand `$` in the command line, and older versions (which neither
  -- expand nor know the option) are not. A line of another shape is not
  -- a version.
  assertEq "systemd version: Fedora" (parseSystemdVersion "systemd 262 (262.2-1.fc45)") (some 262)
  assertEq "systemd version: Debian" (parseSystemdVersion "systemd 257 (257.13-1~deb13u1)") (some 257)
  assertEq "systemd version: bare" (parseSystemdVersion "systemd 253") (some 253)
  for bad in ["", "systemd", "systemd v262", "udev 262 (262.2)", "262 (262.2-1.fc45)", "systemd-run 262"] do
    assertEq s!"systemd version: '{bad}' is not read" (parseSystemdVersion bad) none
  -- The edges of the line shape, pinned as the parser reads them today:
  -- surrounding ASCII whitespace (a trailing newline included) and runs
  -- of spaces between the words are accepted; a tab between the words,
  -- a capitalised name, and a version token that is not a bare number
  -- (a release candidate such as `254~rc1`) are not read, so the run is
  -- refused rather than guessed.
  assertEq "systemd version: first release with the option" (parseSystemdVersion "systemd 254") (some 254)
  assertEq "systemd version: surrounding and repeated spaces"
    (parseSystemdVersion "  systemd   257 (257.13-1~deb13u1)\n") (some 257)
  assertEq "systemd version: surrounding tabs" (parseSystemdVersion "\tsystemd 262\t") (some 262)
  assertEq "systemd version: trailing space" (parseSystemdVersion "systemd 254 ") (some 254)
  for bad in ["systemd 254~rc1 (254~rc1-1)", "systemd\t262", "Systemd 262", "SYSTEMD 262"] do
    assertEq s!"systemd version: edge '{bad}' is not read" (parseSystemdVersion bad) none
  -- A refused cgroup run (the version could not be read) is reported by
  -- the verdict as a measurement failure, not hidden behind its unset
  -- process-group flag nor taken for an ordinary non-zero exit. The
  -- result here has the shape `runManaged` returns when it refuses; on
  -- Linux the real refusal is checked against the same shape below.
  let refusedMsg := "linux cgroup path refused: cannot read the systemd version from 'systemd-run --version': 'x'"
  let refusedShape : CmdResult := {
    exitCode := 1, stdout := "", stderr := refusedMsg, elapsedMs := 0,
    measurementError? := some refusedMsg }
  let refusedFacts : ResultEval.RunFacts := {
    exitCode := refusedShape.exitCode, timedOut := refusedShape.timedOut,
    oomKilled := refusedShape.oomKilled, measurementError? := refusedShape.measurementError?,
    processGroup := refusedShape.processGroup, memoryMeasured := refusedShape.memoryMeasured,
    peakRssBytes := refusedShape.peakRssBytes, hasMemoryLimit := true }
  let refusedGate := ResultEval.gateError refusedFacts
  assertEq "refused cgroup run: gate error is the measurement failure" refusedGate
    (some s!"process-tree RSS measurement failed: {refusedMsg}")
  assertEq "refused cgroup run: failure reason is the measurement failure"
    (ResultEval.failureReason refusedFacts refusedGate {} 20)
    (some s!"process-tree RSS measurement failed: {refusedMsg}")
  assertEq "refused cgroup run: not passed" (ResultEval.isPassedFacts refusedFacts refusedGate {}) false
  assertEq "refused cgroup run: no output verification"
    (ResultEval.shouldVerifyOutputs refusedFacts refusedGate) false
  assertEq "no-expand option from 254" (systemdRunNoExpandArgs 254) #["--expand-environment=no"]
  assertEq "no-expand option for 262" (systemdRunNoExpandArgs 262) #["--expand-environment=no"]
  assertEq "no no-expand option before 254" (systemdRunNoExpandArgs 253) #[]
  -- Linux cgroup path: with a memory limit but no timeout, the run must
  -- still go through the managed (scope) path and come back measured
  -- from `memory.peak`. On non-Linux systems this is skipped by design.
  let os ← detectOS
  if os == "Linux" then
    let cgRes ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := appPath.toString, args := #["_spike-child", "8"],
      timeoutSec := none, memoryLimitBytes := some (256 * 1024 * 1024)
    } (some appPath) (some tmpRoot)
    assertEq "linux cgroup scope: exit code 0" cgRes.exitCode 0
    assertEq "linux cgroup scope: measured without a timeout" cgRes.memoryMeasured true
    assertEq "linux cgroup scope: within limit is not OOM" cgRes.oomKilled false
    match cgRes.peakRssBytes with
    | some pk =>
      if pk == 0 then throw (IO.userError "[self-test] linux cgroup scope: peak RSS is zero")
    | none => throw (IO.userError "[self-test] linux cgroup scope: peak RSS missing")
    -- The command alone runs under MemoryMax in its child cgroup, so
    -- the kernel OOM-kills it there while the helper survives to
    -- record `memory.peak` and `memory.events`: the run must come back
    -- measured, peaked, and judged OOM (never merely "incomplete").
    let cgOom ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := appPath.toString, args := #["_oom-child", "40", "10"],
      timeoutSec := some 20, memoryLimitBytes := some (16 * 1024 * 1024)
    } (some appPath) (some tmpRoot)
    assertEq "linux cgroup OOM: exit code 137" cgOom.exitCode 137
    assertEq "linux cgroup OOM: judged OOM from the kernel record" cgOom.oomKilled true
    assertEq "linux cgroup OOM: measured" cgOom.memoryMeasured true
    match cgOom.peakRssBytes with
    | some pk =>
      if pk == 0 then throw (IO.userError "[self-test] linux cgroup OOM: peak RSS is zero")
    | none => throw (IO.userError "[self-test] linux cgroup OOM: peak RSS missing")
    let cgOomFacts : ResultEval.RunFacts := {
      exitCode := cgOom.exitCode, timedOut := cgOom.timedOut, oomKilled := cgOom.oomKilled,
      measurementError? := cgOom.measurementError?, processGroup := cgOom.processGroup,
      memoryMeasured := cgOom.memoryMeasured, peakRssBytes := cgOom.peakRssBytes,
      hasMemoryLimit := true }
    assertEq "linux cgroup OOM: failure reason is the memory limit"
      (ResultEval.failureReason cgOomFacts (ResultEval.gateError cgOomFacts) {} 20)
      (some "memory limit exceeded (OOM)")
    -- A helper that produces no record at all (here `/bin/true` stands
    -- in for a silently broken helper and exits 0 without running the
    -- command) is unmeasured, with no peak and no guessed OOM.
    let cgUn ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := appPath.toString, args := #["_spike-child", "8"],
      timeoutSec := some 20, memoryLimitBytes := some (256 * 1024 * 1024)
    } (some (System.FilePath.mk "/bin/true")) (some tmpRoot)
    assertEq "linux cgroup unmeasured: not measured" cgUn.memoryMeasured false
    assertEq "linux cgroup unmeasured: not OOM by guesswork" cgUn.oomKilled false
    assertEq "linux cgroup unmeasured: no peak" cgUn.peakRssBytes.isNone true
    assertEq "linux cgroup unmeasured: measurement error recorded"
      cgUn.measurementError?.isSome true
    if cgUn.exitCode == 0 then
      throw (IO.userError "[self-test] linux cgroup unmeasured: exit code must not be 0")
    -- On the cgroup path the command is started by the C helper with
    -- signal defaults restored, so a shell sending itself SIGPIPE dies
    -- by it (141) here as it does on the direct path. Through the old
    -- Lean-spawned shim it inherited the runtime's ignored SIGPIPE and
    -- exited 0 instead.
    let cgPipe ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := "/bin/sh", args := #["-c", "kill -s PIPE $$; echo sigpipe-survived"],
      timeoutSec := some 20, memoryLimitBytes := some (256 * 1024 * 1024)
    } (some appPath) (some tmpRoot)
    assertEq "linux cgroup SIGPIPE: exit code 141" cgPipe.exitCode 141
    assertEq "linux cgroup SIGPIPE: measured" cgPipe.memoryMeasured true
    -- `$` in the command's arguments and in the entries of an
    -- empty-environment request reaches the command unchanged through
    -- `systemd-run` and the helper (`$$`, `${HOME}`, and `$X` are not
    -- expanded on the way). The case tells the option apart only where
    -- `systemd-run --scope` expands by default (for example 262; 257 does
    -- not expand with or without the option).
    let cgDollar ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := "/bin/sh",
      args := #["-c", "printf '%s|%s|%s|%s|%s' \"$1\" \"$2\" \"$3\" \"$CE\" \"${X-unset}\"", "sh",
        "a$$b", "${HOME}", "$X"],
      env := #[("CE", some "v$$w${HOME}$X"), ("PATH", some "/usr/bin:/bin")],
      clearEnv := true,
      timeoutSec := some 20, memoryLimitBytes := some (256 * 1024 * 1024)
    } (some appPath) (some tmpRoot)
    assertEq "linux cgroup dollar: exit code 0" cgDollar.exitCode 0
    assertEq "linux cgroup dollar: arguments and entries arrive unchanged" cgDollar.stdout
      "a$$b|${HOME}|$X|v$$w${HOME}$X|unset"
    assertEq "linux cgroup dollar: measured" cgDollar.memoryMeasured true
    -- The version was read once for this process and kept.
    let sdv ← IO.Process.output { cmd := "systemd-run", args := #["--version"] }
    assertEq "linux cgroup: the systemd version is kept for the process"
      ((← systemdRunVersionCache.get).map (·.toOption))
      (some (parseSystemdVersion ((sdv.stdout.splitOn "\n").headD "")))
    -- A version that cannot be read refuses the cgroup run: with the
    -- kept version replaced by an error, the command is never started
    -- (its marker file is not made), the result is exit 1, unmeasured,
    -- with the refusal as its measurement error, and has the shape the
    -- verdict check above used. The kept version is restored afterwards
    -- whatever happens.
    let savedVersion ← systemdRunVersionCache.get
    let refusedMarker := tmpRoot / "refused-cgroup-run.marker"
    let cgRefused ← try
        systemdRunVersionCache.set (some (.error "cannot read the systemd version from 'systemd-run --version': 'x'"))
        FormalCore.Sys.ProcessMonitor.runManaged {
          cmd := "/bin/sh", args := #["-c", s!"echo started > '{refusedMarker}'"],
          timeoutSec := some 20, memoryLimitBytes := some (256 * 1024 * 1024)
        } (some appPath) (some tmpRoot)
      finally
        systemdRunVersionCache.set savedVersion
    assertEq "linux cgroup refused: kept version restored"
      ((← systemdRunVersionCache.get).map (·.toOption)) (savedVersion.map (·.toOption))
    assertEq "linux cgroup refused: command not started" (← refusedMarker.pathExists) false
    assertEq "linux cgroup refused: exit code 1" cgRefused.exitCode 1
    assertEq "linux cgroup refused: no output" cgRefused.stdout ""
    assertEq "linux cgroup refused: not measured" cgRefused.memoryMeasured false
    assertEq "linux cgroup refused: no peak" cgRefused.peakRssBytes.isNone true
    assertEq "linux cgroup refused: not OOM" cgRefused.oomKilled false
    assertEq "linux cgroup refused: not timed out" cgRefused.timedOut false
    assertEq "linux cgroup refused: measurement error is the refusal"
      cgRefused.measurementError? (some refusedMsg)
    assertEq "linux cgroup refused: same shape as the verdict check (process group)"
      cgRefused.processGroup refusedShape.processGroup
    assertEq "linux cgroup refused: same shape as the verdict check (stderr)"
      cgRefused.stderr refusedShape.stderr
    let cgRefusedFacts : ResultEval.RunFacts := {
      exitCode := cgRefused.exitCode, timedOut := cgRefused.timedOut,
      oomKilled := cgRefused.oomKilled, measurementError? := cgRefused.measurementError?,
      processGroup := cgRefused.processGroup, memoryMeasured := cgRefused.memoryMeasured,
      peakRssBytes := cgRefused.peakRssBytes, hasMemoryLimit := true }
    let cgRefusedGate := ResultEval.gateError cgRefusedFacts
    assertEq "linux cgroup refused: failure reason is the measurement failure"
      (ResultEval.failureReason cgRefusedFacts cgRefusedGate {} 20)
      (some s!"process-tree RSS measurement failed: {refusedMsg}")
    -- A timeout on the cgroup path leaves nothing behind: the escaped
    -- process-group child is dead and the run's own `benitoite-formal-*`
    -- scope unit (named by the cgroup the helper's command recorded) is
    -- no longer registered. Other units of the same prefix may exist
    -- meanwhile: the scope a stage runs in when this suite runs inside a
    -- stage, and the scopes of stages running beside it.
    let cgEscPidFile := tmpRoot / "escaped-cgroup-timeout.pid"
    let cgEscRes ← FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := appPath.toString, args := #["_escaped-parent", cgEscPidFile.toString, "sleep"],
      timeoutSec := some 2, memoryLimitBytes := some (512 * 1024 * 1024)
    } (some appPath) (some tmpRoot)
    assertEq "linux cgroup escaped timeout: timed out" cgEscRes.timedOut true
    let cgEscPidStr := (← IO.FS.readFile cgEscPidFile).trimAscii.toString
    match cgEscPidStr.toNat? with
    | some escPid =>
      if !(← pidGone escPid) then
        throw (IO.userError s!"[self-test] linux cgroup escaped timeout: escaped child pid {escPid} survived")
    | none =>
      throw (IO.userError s!"[self-test] linux cgroup escaped timeout: invalid pid file content '{cgEscPidStr}'")
    let cgEscCgroupFile := tmpRoot / "escaped-cgroup-timeout.pid.cgroup"
    let cgEscCgroup ← try IO.FS.readFile cgEscCgroupFile
      catch _ => throw (IO.userError "[self-test] linux cgroup escaped timeout: the run recorded no cgroup")
    let cgEscUnit ← match cgroupScopeUnit? cgEscCgroup with
      | some u => pure u
      | none => throw (IO.userError s!"[self-test] linux cgroup escaped timeout: the run's cgroup '{cgEscCgroup.trimAscii}' names no benitoite-formal-* scope")
    -- The listing is narrowed to the unit by name and shown in full, and
    -- the unit column of each row is compared whole.
    waitScopeUnitGone (do
        let units ← IO.Process.output
          { cmd := "systemctl", args := #["--user", "list-units", "--type=scope", "--all",
              "--no-legend", "--no-pager", "--full", "--", cgEscUnit] }
        pure (units.exitCode, units.stdout, units.stderr))
      cgEscUnit
  else
    IO.println " [self-test] linux cgroup scope check skipped (not Linux)"
  -- A spawn failure is a hard error, never a silent pass.
  assertThrows "spawn failure fails closed" "failed to spawn"
    (FormalCore.Sys.ProcessMonitor.runManaged {
      cmd := "/nonexistent/probe-cmd-xyz", args := #[],
      timeoutSec := some 5, memoryLimitBytes := some (64 * 1024 * 1024)
    })

/-- The variables the `stage-env` suite places in the environment of the
    process that runs a stage; a stage process must see none of them. -/
private def stageEnvProbes : List (String × String) :=
  [("RUSTFLAGS", "-Dwarnings"), ("BENITOITE_STAGE_ENV_PROBE", "1")]

/-- Check the `env` output of a stage process: no probe variable, no name
    outside `allowed`, `HOME` and the three temporary-directory variables
    (and `BENITOITE_FORMAL_TMP`) at the stage's own `home` and `tmp` under
    one directory below `workRoot`, and the `expected` inherited values. -/
private def checkStageEnvOutput (out : String) (workRoot : String) (allowed : List String)
    (expected : List (String × String)) : Except String Unit := do
  let rows : List (String × String) := (out.splitOn "\n").filterMap fun line =>
    match line.splitOn "=" with
    | k :: rest@(_ :: _) => some (k, String.intercalate "=" rest)
    | _ => none
  let look (k : String) : Option String := (rows.find? (·.1 == k)).map (·.2)
  for (k, _) in stageEnvProbes do
    if let some v := look k then
      throw s!"stage process sees the parent's {k}={v}"
  for (k, v) in rows do
    if !allowed.contains k then
      throw s!"stage process sees {k}={v}, which is not an allowlisted or fixed variable"
  let home ← match look "HOME" with
    | some h => pure h
    | none => throw "stage process has no HOME"
  if !(home.startsWith (workRoot ++ "/")) || !(home.endsWith "/home") then
    throw s!"stage HOME {home} is not the stage's own directory under {workRoot}"
  let stageDir := (home.take (home.length - "/home".length)).toString
  for k in ["TMPDIR", "TMP", "TEMP", "BENITOITE_FORMAL_TMP"] do
    if look k != some (stageDir ++ "/tmp") then
      throw s!"stage {k} is {look k}, expected {stageDir}/tmp"
  for (k, v) in expected do
    if look k != some v then
      throw s!"stage {k} is {look k}, expected {v}"

/-- Probe values of the user session's variables, for the `stage-env`
    suite's session children. They are never a real session: a child that
    sets them starts no `systemd-run`. -/
private def stageEnvSessionProbes : List (String × String) :=
  [("XDG_RUNTIME_DIR", "/run/user/4242-stage-env-probe"),
   ("DBUS_SESSION_BUS_ADDRESS", "unix:path=/run/user/4242-stage-env-probe/bus")]

/-- The variable that marks a session child of the `stage-env` suite, with
    the mode `set` (both session variables set to the probes) or `unset`
    (both removed). -/
private def stageEnvSessionChildVar : String := "BENITOITE_STAGE_ENV_SESSION_CHILD"

/-- The key of a materialized stage built from the files under `dir` (the
    same files in the parent and in the session children), so that a key
    computed with and without the session variables can be compared. -/
private def stageEnvSessionKeyDigest (dir : System.FilePath) : IO String := do
  let fDir := dir / "formal"
  let pDir := dir / "processor"
  if !(← (fDir / "FormalPlan" / "limits.json").pathExists) then writeTestLimits fDir
  IO.FS.createDirAll pDir
  let spec : Catalog.StageSpec := { name := "policy-selftest", category := "fast-formal", cmdTemplate := "true", argsTemplate := [] }
  let t ← Prepare.materializeStage { formal := fDir, processor := pDir } none spec {}
  return t.taskDigest

/-- Inside a session child: the stage environment composed from this
    process's environment carries the session variables exactly when this
    process has them (mode `set`), adds nothing else for them, and the key
    of a materialized stage is the parent's, whatever the session
    variables are. -/
private def stageEnvSessionChild (mode : String) : IO Unit := do
  let names := FormalPlan.StageEnv.sessionEnvNames
  let parent ← FormalPlan.StageEnv.readParentEnv
  let composed := FormalPlan.StageEnv.stageEnv "/p" "/f" "/w/tmp" "/t" "/w/home" parent
  let seen := composed.toList.filterMap fun (k, v) =>
    if names.contains k then some (k, v.getD "?") else none
  if mode != "set" && mode != "unset" then
    throw (IO.userError s!"[self-test] stage-env session child: unknown mode '{mode}'")
  let want := if mode == "set" then stageEnvSessionProbes else []
  assertEq s!"stage environment session variables ({mode})" seen want
  let without := FormalPlan.StageEnv.stageEnv "/p" "/f" "/w/tmp" "/t" "/w/home"
    (parent.filter fun (k, _) => !names.contains k)
  assertEq s!"stage environment besides the session variables ({mode})"
    (composed.toList.filter fun (k, _) => !names.contains k) without.toList
  let dir ← match ← IO.getEnv "BENITOITE_STAGE_ENV_SESSION_KEY_DIR" with
    | some d => pure (System.FilePath.mk d)
    | none => throw (IO.userError "[self-test] stage-env session child has no key directory")
  let parentDigest := (← IO.getEnv "BENITOITE_STAGE_ENV_SESSION_KEY_DIGEST").getD ""
  assertEq s!"the session variables do not change a stage key ({mode})"
    (← stageEnvSessionKeyDigest dir) parentDigest

/-- A stage process starts from an empty environment: only the fixed
    variables, its own temporary directory and empty home, and the
    allowlisted parent variables reach it. The suite re-runs itself in a
    child whose environment carries `RUSTFLAGS`, a further `BENITOITE_*`
    variable, and a home without toolchain variables, so the checks see a
    parent environment that holds what a stage must not see. Two more
    children, one with the user session's variables set to probe values and
    one with them removed, check that a stage gets them exactly when its
    parent has them and that a stage key does not depend on them. -/
private def testStageEnv (tmpRoot : System.FilePath) : IO Unit := do
  if let some mode ← IO.getEnv stageEnvSessionChildVar then
    stageEnvSessionChild mode
    return
  -- The environment as composed (pure): probes dropped, toolchain homes
  -- resolved from the parent's HOME, fixed values in place.
  let composed := FormalPlan.StageEnv.stageEnv "/p" "/f" "/w/tmp" "/t" "/w/home"
    [("PATH", "/bin"), ("HOME", "/h"), ("RUSTFLAGS", "-Dwarnings"),
     ("BENITOITE_STAGE_ENV_PROBE", "1"), ("RUSTUP_HOME", "/r"), ("SDKROOT", "")]
  assertEq "stage environment as composed" (composed.map fun (k, v) => (k, v.getD "?")).toList
    [("BENITOITE_REPO", "/p"), ("BENITOITE_FORMAL_REPO", "/f"), ("BENITOITE_FORMAL_TMP", "/w/tmp"),
     ("CARGO_TARGET_DIR", "/t"), ("CARGO_INCREMENTAL", "0"), ("CARGO_NET_OFFLINE", "true"),
     ("TMPDIR", "/w/tmp"), ("TMP", "/w/tmp"), ("TEMP", "/w/tmp"), ("HOME", "/w/home"),
     ("LANG", "C.UTF-8"), ("TZ", "UTC"),
     ("PATH", "/bin"), ("CARGO_HOME", "/h/.cargo"), ("RUSTUP_HOME", "/r"), ("ELAN_HOME", "/h/.elan")]
  -- The user session's variables pass when the parent has them, after
  -- the other inherited variables; a parent without them (above) or with
  -- an empty value composes no entry for them.
  let withSession := FormalPlan.StageEnv.stageEnv "/p" "/f" "/w/tmp" "/t" "/w/home"
    [("PATH", "/bin"), ("HOME", "/h"), ("XDG_RUNTIME_DIR", "/run/user/7"),
     ("DBUS_SESSION_BUS_ADDRESS", "unix:path=/run/user/7/bus"), ("RUSTUP_HOME", "/r")]
  assertEq "stage environment with the user session's variables"
    ((withSession.map fun (k, v) => (k, v.getD "?")).toList.drop 12)
    [("PATH", "/bin"), ("CARGO_HOME", "/h/.cargo"), ("RUSTUP_HOME", "/r"), ("ELAN_HOME", "/h/.elan"),
     ("XDG_RUNTIME_DIR", "/run/user/7"), ("DBUS_SESSION_BUS_ADDRESS", "unix:path=/run/user/7/bus")]
  let emptySession := FormalPlan.StageEnv.stageEnv "/p" "/f" "/w/tmp" "/t" "/w/home"
    [("PATH", "/bin"), ("HOME", "/h"), ("XDG_RUNTIME_DIR", ""), ("DBUS_SESSION_BUS_ADDRESS", ""),
     ("RUSTUP_HOME", "/r")]
  assertEq "an empty session variable composes no entry"
    (emptySession.map (·.1)).toList (composed.map (·.1)).toList
  -- The cgroup helper's empty-environment arguments round-trip.
  match splitClearEnvHelperArgs ((clearEnvHelperArgs #[("A", some "1"), ("B", none), ("C", some "x=y")]).toList ++ ["cmd", "arg"]) with
  | .ok (some kvs, rest) =>
    assertEq "clear-env helper arguments round-trip" (kvs.toList, rest) (["A=1", "-B", "C=x=y"], ["cmd", "arg"])
  | _ => throw (IO.userError "[self-test] clear-env helper arguments did not round-trip")
  -- A variable set and then removed: the helper carries both entries in
  -- order, the same entries the spawn helper gets on the other paths, and
  -- a child started from the empty environment does not see it.
  let setThenUnset : Array (String × Option String) := #[("A", some "1"), ("B", some "1"), ("B", none)]
  match splitClearEnvHelperArgs (clearEnvHelperArgs setThenUnset).toList with
  | .ok (some kvs, []) =>
    assertEq "clear-env helper arguments keep a removal after a setting" kvs.toList ["A=1", "B=1", "-B"]
  | _ => throw (IO.userError "[self-test] clear-env helper arguments with a removal did not round-trip")
  let unsetRun ← runTimed { cmd := "/usr/bin/env", env := setThenUnset, clearEnv := true, timeoutSec := some 30 }
  let unsetRows := (unsetRun.stdout.splitOn "\n").filter (!·.isEmpty)
  assertEq "a child started from the empty environment sees the set variable" (unsetRows.contains "A=1") true
  if unsetRows.any (·.startsWith "B=") then
    throw (IO.userError s!"[self-test] a variable removed after being set reached the child:\n{unsetRun.stdout}")
  match splitClearEnvHelperArgs ["cmd", "arg"] with
  | .ok (none, rest) => assertEq "helper arguments without --clear-env are the command" rest ["cmd", "arg"]
  | _ => throw (IO.userError "[self-test] helper arguments without --clear-env were not taken as the command")
  match splitClearEnvHelperArgs ["--clear-env", "2", "A=1"] with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[self-test] a short --clear-env list was accepted")
  let probesSet ← stageEnvProbes.allM fun (k, v) => do pure ((← IO.getEnv k) == some v)
  if !probesSet then
    -- Two session children, one with both session variables set to probe
    -- values and one with both removed, compose the stage environment from
    -- their own environment and recompute this key.
    let keyDir := tmpRoot / "stage-env-session-key"
    let keyDigest ← stageEnvSessionKeyDigest keyDir
    let sessionModes : List (String × List (String × Option String)) := [
      ("set", stageEnvSessionProbes.map fun (k, v) => (k, some v)),
      ("unset", FormalPlan.StageEnv.sessionEnvNames.map fun k => (k, none))]
    for (mode, sessionEnv) in sessionModes do
      let sres ← runTimed {
        cmd := (← IO.appPath).toString, args := #["self-test", "--only", "stage-env"],
        env := (sessionEnv ++ [(stageEnvSessionChildVar, some mode),
          ("BENITOITE_STAGE_ENV_SESSION_KEY_DIR", some keyDir.toString),
          ("BENITOITE_STAGE_ENV_SESSION_KEY_DIGEST", some keyDigest),
          ("BENITOITE_FORMAL_TMP", some tmpRoot.toString)]).toArray,
        timeoutSec := some 120 }
      if sres.exitCode != 0 then
        throw (IO.userError s!"[self-test] stage-env session child ({mode}) failed (exit {sres.exitCode}):\n{sres.stdout}\n{sres.stderr}")
    let parentHome := tmpRoot / "stage-env-parent-home"
    IO.FS.createDirAll parentHome
    -- The child's PATH starts with stand-ins for the toolchain commands
    -- (as rustup and elan proxies would be), so a stage that looks one up
    -- by name is seen to find the checked toolchain's instead.
    let parentBin := tmpRoot / "stage-env-parent-bin"
    IO.FS.createDirAll parentBin
    for name in ["cargo", "rustc", "cargo-clippy", "clippy-driver", "lean", "lake"] do
      IO.FS.writeFile (parentBin / name) s!"#!/bin/sh\necho parent-{name}\n"
      let _ ← IO.Process.output { cmd := "chmod", args := #["755", (parentBin / name).toString] }
    let res ← runTimed {
      cmd := (← IO.appPath).toString, args := #["self-test", "--only", "stage-env"],
      env := (stageEnvProbes.map fun (k, v) => (k, some v)).toArray ++ #[
        ("PATH", some s!"{parentBin}:{(← IO.getEnv "PATH").getD "/bin:/usr/bin"}"),
        ("HOME", some parentHome.toString), ("CARGO_HOME", none), ("RUSTUP_HOME", none),
        ("ELAN_HOME", none), ("BENITOITE_FORMAL_TMP", some tmpRoot.toString)],
      timeoutSec := some 300 }
    if res.exitCode != 0 then
      throw (IO.userError s!"[self-test] stage-env child run failed (exit {res.exitCode}):\n{res.stdout}\n{res.stderr}")
    return
  -- Inside the child: the probes are in this process's environment.
  let parentHome := (← IO.getEnv "HOME").getD ""
  let parentPath := (← IO.getEnv "PATH").getD ""
  if parentHome.isEmpty || parentPath.isEmpty then
    throw (IO.userError "[self-test] stage-env child has no HOME or PATH")
  let fDir := tmpRoot / "stage-env-formal"
  let pDir := tmpRoot / "stage-env-proc"
  writeTestLimits fDir
  IO.FS.createDirAll pDir
  let roots : RepoRoots := { formal := fDir, processor := pDir }
  let store := tmpRoot / "stage-env-store"
  let key : TaskKey := ({ stage := "stage-env-probe", inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
  let task : PlanTask := {
    id := "stage-env-probe-0000", stage := "stage-env-probe", taskKey := key, taskDigest := key.digest,
    cmd := "/usr/bin/env", args := #[], cwdRole := "sandbox"
  }
  let opts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan", suiteExe := tmpRoot / "dummy-suite",
    machineName := some "machine-a", cargoTargetDir := some (tmpRoot / "stage-env-cargo")
  }
  let (res, _) ← Runner.runTask roots store task opts
  assertEq "stage-env probe task passes" res.status "passed"
  let out ← IO.FS.readFile (taskArtifactsDir store task.taskDigest / "stdout.log")
  let absStore ← toAbsPath store
  let workRoot := (absStore / "work").toString
  let allowed := ((FormalPlan.StageEnv.stageEnv "" "" "" "" "" []).map (·.1)).toList ++
    FormalPlan.StageEnv.inheritedEnvNames
  let expected : List (String × String) := [
    ("PATH", parentPath), ("CARGO_HOME", s!"{parentHome}/.cargo"),
    ("RUSTUP_HOME", s!"{parentHome}/.rustup"), ("ELAN_HOME", s!"{parentHome}/.elan"),
    ("LANG", "C.UTF-8"), ("TZ", "UTC"), ("CARGO_INCREMENTAL", "0"), ("CARGO_NET_OFFLINE", "true")]
  -- The session variables this process has reach the stage with the same
  -- values; those it lacks do not appear.
  let mut sessionExpected : List (String × String) := []
  for k in FormalPlan.StageEnv.sessionEnvNames do
    match ← IO.getEnv k with
    | some v =>
      if !v.isEmpty then sessionExpected := sessionExpected ++ [(k, v)]
    | none => pure ()
  for k in FormalPlan.StageEnv.sessionEnvNames do
    if !(sessionExpected.any (·.1 == k)) && (out.splitOn "\n").any (·.startsWith s!"{k}=") then
      throw (IO.userError s!"[self-test] stage process sees {k}, which its parent does not have\n{out}")
  match checkStageEnvOutput out workRoot allowed (expected ++ sessionExpected) with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"[self-test] stage environment: {e}\n{out}")
  -- A bundle export process starts from the same empty environment, with
  -- its own temporary directory and empty home under the given root
  -- (removed afterwards), the fixed Cargo test profile, and the stage's
  -- own export variables.
  let exportBundle := tmpRoot / "stage-env-export-bundle"
  let exportOut := tmpRoot / "stage-env-export-out"
  let exportEnvRoot := tmpRoot / "stage-env-export-env"
  IO.FS.createDirAll (exportBundle / "logs")
  IO.FS.createDirAll exportOut
  ExportRun.runExportStage roots pDir exportOut exportBundle "env-probe" "/usr/bin/env" "formal" []
    [("BENITOITE_STAGE_ENV_EXPORT", "$BUNDLE/x")] false (tmpRoot / "dummy-plan")
    (tmpRoot / "stage-env-cargo") 60 exportEnvRoot
  let exportOutText ← IO.FS.readFile (exportBundle / "logs" / "env-probe.stdout.log")
  for k in FormalPlan.StageEnv.sessionEnvNames do
    if !(sessionExpected.any (·.1 == k)) && (exportOutText.splitOn "\n").any (·.startsWith s!"{k}=") then
      throw (IO.userError s!"[self-test] export process sees {k}, which its parent does not have\n{exportOutText}")
  match checkStageEnvOutput exportOutText exportEnvRoot.toString
      (allowed ++ ["CARGO_PROFILE_TEST_OPT_LEVEL", "BENITOITE_STAGE_ENV_EXPORT"])
      (expected ++ sessionExpected ++ [("CARGO_PROFILE_TEST_OPT_LEVEL", "1"),
        ("BENITOITE_STAGE_ENV_EXPORT", s!"{exportOut}/x")]) with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"[self-test] export environment: {e}\n{exportOutText}")
  let leftover ← exportEnvRoot.readDir
  assertEq "export stage removes its temporary directory and home" leftover.size 0
  -- The private directories exist while the process runs: HOME is an
  -- empty, writable directory, and so is the temporary directory (checked
  -- by the process itself, for a stage and for an export).
  let dirProbe := "for d in \"$HOME\" \"$BENITOITE_FORMAL_TMP\"; do test -d \"$d\" || { echo \"not a directory: $d\"; exit 3; }; " ++
    "entries=$(ls -A \"$d\") || { echo \"cannot list: $d\"; exit 6; }; " ++
    "test -z \"$entries\" || { echo \"not empty: $d\"; exit 4; }; " ++
    "echo ok > \"$d/write-probe\" && rm \"$d/write-probe\" || { echo \"not writable: $d\"; exit 5; }; done; echo dirs-ok"
  let dkey : TaskKey := ({ stage := "stage-env-dirs", inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
  let dtask : PlanTask := {
    id := "stage-env-dirs-0000", stage := "stage-env-dirs", taskKey := dkey, taskDigest := dkey.digest,
    cmd := "/bin/sh", args := #["-c", dirProbe], cwdRole := "sandbox" }
  let (dres, _) ← Runner.runTask roots store dtask { opts with fresh := true }
  assertEq "stage private-directory probe passes (exit 3: not a directory, 4: not empty, 5: not writable, 6: cannot list)"
    (dres.status, dres.exitCode) ("passed", 0)
  assertEq "stage private directories exist, are empty, and are writable"
    (← IO.FS.readFile (taskArtifactsDir store dtask.taskDigest / "stdout.log")).trimAscii.toString "dirs-ok"
  ExportRun.runExportStage roots pDir exportOut exportBundle "dirs-probe" "/bin/sh" "formal" ["-c", dirProbe]
    [] false (tmpRoot / "dummy-plan") (tmpRoot / "stage-env-cargo") 60 exportEnvRoot
  assertEq "export private directories exist, are empty, and are writable"
    (← IO.FS.readFile (exportBundle / "logs" / "dirs-probe.stdout.log")).trimAscii.toString "dirs-ok"
  -- A stage's `cargo` and `$LAKE`, and an export's `cargo`, are the checked
  -- toolchains' own executables (probes here); without a checked toolchain
  -- they are refused instead of being looked up on `PATH`.
  let binR := tmpRoot / "stage-env-rust-bin"
  let binL := tmpRoot / "stage-env-lean-bin"
  for (d, name) in [(binR, "cargo"), (binL, "lake")] do
    IO.FS.createDirAll d
    IO.FS.writeFile (d / name) s!"#!/bin/sh\necho probe-{name} \"$0\" \"$*\"\n"
    let _ ← IO.Process.output { cmd := "chmod", args := #["755", (d / name).toString] }
  let tools : StageEnv.Tools := { rustBin := some binR.toString, leanBin := some binL.toString }
  for (stage, cmd, name, bin) in [("stage-env-cargo", "cargo", "cargo", binR), ("stage-env-lake", "$LAKE", "lake", binL)] do
    let k : TaskKey := ({ stage := stage, inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
    let t : PlanTask := {
      id := s!"{stage}-0000", stage := stage, taskKey := k, taskDigest := k.digest,
      cmd := cmd, args := #["probe-arg"], cwdRole := "sandbox" }
    let (r, _) ← Runner.runTask roots store t { opts with fresh := true, tools := tools }
    assertEq s!"{stage} task passes" r.status "passed"
    let o ← IO.FS.readFile (taskArtifactsDir store t.taskDigest / "stdout.log")
    assertEq s!"{stage} starts the checked {name}" o.trimAscii.toString s!"probe-{name} {bin / name} probe-arg"
    assertThrows s!"{stage} without a checked toolchain is refused" "needs the checked"
      (Runner.runTask roots store { t with id := s!"{stage}-0001" } { opts with fresh := true })
  ExportRun.runExportStage roots pDir exportOut exportBundle "cargo-probe" "cargo" "formal" ["probe-arg"]
    [] false (tmpRoot / "dummy-plan") (tmpRoot / "stage-env-cargo") 60 exportEnvRoot tools
  assertEq "export cargo is the checked toolchain's"
    (← IO.FS.readFile (exportBundle / "logs" / "cargo-probe.stdout.log")).trimAscii.toString
    s!"probe-cargo {binR / "cargo"} probe-arg"
  assertThrows "export cargo without a checked toolchain is refused" "needs the checked Rust toolchain"
    (ExportRun.runExportStage roots pDir exportOut exportBundle "cargo-probe" "cargo" "formal" ["probe-arg"]
      [] false (tmpRoot / "dummy-plan") (tmpRoot / "stage-env-cargo") 60 exportEnvRoot)
  -- Inside a stage, the commands the checked cargo and lake start by name
  -- (rustc, cargo-clippy, lean) are the checked toolchains' too, not the
  -- stand-ins that lead this process's PATH.
  if !(parentPath.splitOn ":" |>.any (·.endsWith "stage-env-parent-bin")) then
    throw (IO.userError s!"[self-test] stage-env child PATH lacks the parent stand-ins: {parentPath}")
  let innerR := tmpRoot / "stage-env-inner-rust-bin"
  let innerL := tmpRoot / "stage-env-inner-lean-bin"
  let innerScripts : List (System.FilePath × String × String) := [
    (innerR, "cargo", "#!/bin/sh\nrustc --version; cargo-clippy --version\n"),
    (innerR, "rustc", "#!/bin/sh\necho checked-rustc\n"),
    (innerR, "cargo-clippy", "#!/bin/sh\necho checked-cargo-clippy\n"),
    (innerL, "lake", "#!/bin/sh\nlean --version\n"),
    (innerL, "lean", "#!/bin/sh\necho checked-lean\n")]
  for (d, name, body) in innerScripts do
    IO.FS.createDirAll d
    IO.FS.writeFile (d / name) body
    let _ ← IO.Process.output { cmd := "chmod", args := #["755", (d / name).toString] }
  let innerTools : StageEnv.Tools := { rustBin := some innerR.toString, leanBin := some innerL.toString }
  for (stage, cmd, want) in [("stage-env-inner-cargo", "cargo", "checked-rustc\nchecked-cargo-clippy"),
      ("stage-env-inner-lake", "$LAKE", "checked-lean")] do
    let k : TaskKey := ({ stage := stage, inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
    let t : PlanTask := {
      id := s!"{stage}-0000", stage := stage, taskKey := k, taskDigest := k.digest,
      cmd := cmd, args := #[], cwdRole := "sandbox" }
    let (r, _) ← Runner.runTask roots store t { opts with fresh := true, tools := innerTools }
    assertEq s!"{stage} task passes" r.status "passed"
    assertEq s!"{stage}: commands started by name are the checked toolchains'"
      (← IO.FS.readFile (taskArtifactsDir store t.taskDigest / "stdout.log")).trimAscii.toString want
  -- Negative: the same variables applied to a copy of this process's
  -- environment (no empty start) let the parent's RUSTFLAGS through.
  let leaky ← runTimed {
    cmd := "/usr/bin/env",
    env := FormalPlan.StageEnv.stageEnv "/p" "/f" s!"{workRoot}/x/tmp" "/t" s!"{workRoot}/x/home"
      [("PATH", parentPath), ("HOME", parentHome)],
    timeoutSec := some 30 }
  match checkStageEnvOutput leaky.stdout workRoot allowed [] with
  | .ok () => throw (IO.userError "[self-test] stage-env check accepted an environment copied from the parent")
  | .error e =>
    if !(e.startsWith "stage process sees the parent's RUSTFLAGS") then
      throw (IO.userError s!"[self-test] stage-env negative failed for another reason: {e}")
  -- The memory-limited path a stage takes starts the command from the
  -- composed environment too: on Linux through `systemd-run` and the
  -- cgroup helper (`_scope-child --clear-env`), elsewhere through the
  -- sampling monitor.
  let limited ← runManaged {
    cmd := "/usr/bin/env",
    env := FormalPlan.StageEnv.stageEnv "/p" "/f" s!"{workRoot}/y/tmp" "/t" s!"{workRoot}/y/home"
      [("PATH", parentPath), ("HOME", parentHome)],
    clearEnv := true, timeoutSec := some 60, memoryLimitBytes := some (512 * 1024 * 1024)
  } (some (← IO.appPath)) (some (tmpRoot / "stage-env-peak"))
  if limited.exitCode != 0 then
    throw (IO.userError s!"[self-test] memory-limited stage-env probe failed (exit {limited.exitCode}): {limited.measurementError?}\n{limited.stderr}")
  match checkStageEnvOutput limited.stdout workRoot allowed [("CARGO_HOME", s!"{parentHome}/.cargo")] with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"[self-test] memory-limited stage environment: {e}\n{limited.stdout}")
  -- The command is searched in the PATH of the composed environment.
  let probeDir := tmpRoot / "stage-env-path"
  IO.FS.createDirAll probeDir
  IO.FS.writeFile (probeDir / "stage-env-probe-cmd") "#!/bin/sh\necho probe-found\n"
  let _ ← IO.Process.output { cmd := "chmod", args := #["755", (probeDir / "stage-env-probe-cmd").toString] }
  let found ← runTimed {
    cmd := "stage-env-probe-cmd", env := #[("PATH", some s!"{probeDir}:/bin:/usr/bin")],
    clearEnv := true, timeoutSec := some 30 }
  assertEq "command found through the composed PATH" found.stdout.trimAscii.toString "probe-found"
  assertThrows "command absent from the composed PATH fails to spawn" "failed to spawn"
    (runTimed { cmd := "stage-env-probe-cmd", env := #[("PATH", some "/bin:/usr/bin")],
                clearEnv := true, timeoutSec := some 30 })
  assertThrows "runSimple refuses an empty-environment request" "cannot start a command from an empty environment"
    (runSimple { cmd := "/usr/bin/true", clearEnv := true })

/-- The checks before a run: a complete set of toolchain homes passes; a
    missing toolchain, component, dependency cache, or home is refused
    before any command starts and leaves the homes and `HOME` untouched;
    Cargo configuration in `CARGO_HOME` or above the Cargo trees is
    refused; and a non-empty `BENITOITE_LAKE_ARGS` is refused by the runner
    and by the bundle retry (checked in a child whose environment sets it). -/
private def testToolPrecheck (tmpRoot : System.FilePath) : IO Unit := do
  if (← IO.getEnv "FORMALPLAN_SELFTEST_LAKE_ARGS_CHILD") == some "1" then
    -- Inside the child, marked by its own variable: the parent's Lake
    -- arguments are set.
    if (← IO.getEnv "BENITOITE_LAKE_ARGS") != some "-R" then
      throw (IO.userError "[self-test] tool-precheck child does not have BENITOITE_LAKE_ARGS=-R")
    assertThrows "runner refuses BENITOITE_LAKE_ARGS" "BENITOITE_LAKE_ARGS is set"
      Runner.resolveLakeInvocation
    -- The self-check refuses it with or without a store receipt, before
    -- any `lake` starts.
    let roots0 : RepoRoots := { formal := tmpRoot / "no-formal", processor := tmpRoot / "no-proc" }
    assertThrows "self-check with a store refuses BENITOITE_LAKE_ARGS" "BENITOITE_LAKE_ARGS is set"
      (Runner.verifyFormalPlanSelf roots0 (some (tmpRoot / "no-store")) (tmpRoot / "no-plan"))
    assertThrows "self-check without a store refuses BENITOITE_LAKE_ARGS" "BENITOITE_LAKE_ARGS is set"
      (Runner.verifyFormalPlanSelf roots0 none (tmpRoot / "no-plan"))
    assertThrows "Lean check before lake refuses BENITOITE_LAKE_ARGS" "BENITOITE_LAKE_ARGS is set"
      (ToolPrecheck.checkedLake roots0.processor roots0.formal)
    match ← Generators.runLeanStep "lake" #[] (tmpRoot / "never-produced") "lean step" with
    | some e =>
      if (e.splitOn "BENITOITE_LAKE_ARGS is set").length < 2 then
        throw (IO.userError s!"[self-test] bundle retry refused for another reason: {e}")
    | none => throw (IO.userError "[self-test] bundle retry accepted BENITOITE_LAKE_ARGS")
    return
  assertEq "unset Lake arguments are accepted" (LakeArgs.lakeArgsError none) none
  assertEq "empty Lake arguments are accepted" (LakeArgs.lakeArgsError (some "")) none
  assertEq "Lake arguments are refused" (LakeArgs.lakeArgsError (some "-R")).isSome true
  let res ← runTimed {
    cmd := (← IO.appPath).toString, args := #["self-test", "--only", "tool-precheck"],
    env := #[("FORMALPLAN_SELFTEST_LAKE_ARGS_CHILD", some "1"), ("BENITOITE_LAKE_ARGS", some "-R"),
      ("BENITOITE_FORMAL_TMP", some tmpRoot.toString)],
    timeoutSec := some 300 }
  if res.exitCode != 0 then
    throw (IO.userError s!"[self-test] tool-precheck child run failed (exit {res.exitCode}):\n{res.stdout}\n{res.stderr}")
  -- `run` chooses the toolchains to check from the selected tasks, not
  -- from the toolchain files: a `$LAKE` task in a formal tree without
  -- `lean-toolchain`, and a task in a processor tree without
  -- `Cargo.toml`, are refused before the first stage starts.
  let rlBase := tmpRoot / "tool-precheck-run"
  let rlFormal := rlBase / "formal"
  let rlProc := rlBase / "proc"
  writeTestLimits rlFormal
  IO.FS.createDirAll rlProc
  let rlRoots : RepoRoots := { formal := rlFormal, processor := rlProc }
  let rlMarker := rlBase / "stage-ran"
  let rlTask (stage cmd cwdRole : String) (args : Array String) : PlanTask :=
    let key : TaskKey := ({ stage := stage, inputs := #[], tools := #[], config := Json.null } : TaskKey).normalize
    { id := s!"{stage}-0000", stage := stage, taskKey := key, taskDigest := key.digest,
      cmd := cmd, args := args, cwdRole := cwdRole }
  let rlOpts : Runner.RunOptions := {
    planExe := tmpRoot / "dummy-plan", suiteExe := tmpRoot / "dummy-suite",
    machineName := some "machine-a", skipSelfAttest := true, fresh := true }
  let rlPlan (t : PlanTask) (store : String) : ExecutionPlan :=
    { profile := "fast", storeDir := (rlBase / store).toString, tasks := #[t] }
  assertThrows "a $LAKE task without lean-toolchain is refused before the first stage"
    s!"the formal tree names no Lean toolchain ({rlFormal / "lean-toolchain"} is missing)"
    (Runner.runLocal rlRoots (rlPlan (rlTask "lake-probe" "$LAKE" "sandbox" #["--version"]) "s-lean") rlOpts)
  assertThrows "a processor task without Cargo.toml is refused before the first stage"
    s!"the processor tree {rlProc} has no Cargo.toml"
    (Runner.runLocal rlRoots (rlPlan (rlTask "proc-probe" "/bin/sh" "processor"
      #["-c", s!"echo ran > '{rlMarker}'"]) "s-cargo") rlOpts)
  assertEq "the refused processor task did not start" (← rlMarker.pathExists) false
  -- A synthetic processor tree, formal tree, and toolchain homes.
  let host ← ToolPrecheck.rustHostTriple
  let base := tmpRoot / "tool-precheck"
  let proc := base / "outer" / "trees" / "proc"
  let formal := base / "formal"
  IO.FS.createDirAll (proc / ".cargo")
  IO.FS.createDirAll formal
  IO.FS.writeFile (proc / "rust-toolchain.toml")
    "[toolchain]\nchannel = \"1.0.0\"\ncomponents = [\"clippy\", \"rustfmt\"]\n"
  -- The check refuses a Cargo run in a tree without `Cargo.toml`, so the
  -- synthetic processor tree has one (the check then runs the stand-in
  -- `cargo metadata`, which exits 0).
  IO.FS.writeFile (proc / "Cargo.toml") "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"
  IO.FS.writeFile (proc / "Cargo.lock")
    "[[package]]\nname = \"dep\"\nversion = \"1.0.0\"\nsource = \"registry+https://example.invalid/index\"\n"
  -- Configuration inside the tree is part of the workspace closure, not refused.
  IO.FS.writeFile (proc / ".cargo" / "config.toml") "[build]\nwarnings = \"deny\"\n"
  IO.FS.writeFile (formal / "lean-toolchain") "leanprover/lean4:v0.0.0\n"
  IO.FS.writeFile (formal / "lake-manifest.json") "{\"packagesDir\": \".lake/packages\", \"packages\": []}\n"
  let fakeHome := base / "home"
  IO.FS.createDirAll fakeHome
  -- The toolchains' executables are executable stand-ins, like the real
  -- ones (the check refuses a file that cannot be started).
  let writeExe (p : System.FilePath) (body : String := "#!/bin/sh\nexit 0\n") : IO Unit := do
    IO.FS.writeFile p body
    let _ ← IO.Process.output { cmd := "chmod", args := #["755", p.toString] }
  let mkHomes (name : String) (complete : Bool) : IO (List (String × String)) := do
    let c := base / name / "cargo"
    let r := base / name / "rustup"
    let e := base / name / "elan"
    for d in [c, r, e] do IO.FS.createDirAll d
    if complete then
      IO.FS.createDirAll (c / "registry" / "index")
      IO.FS.createDirAll (c / "registry" / "cache")
      let rb := r / "toolchains" / s!"1.0.0-{host}" / "bin"
      IO.FS.createDirAll rb
      for b in ["cargo", "rustc", "cargo-clippy", "clippy-driver", "rustfmt", "cargo-fmt"] do
        writeExe (rb / b)
      let eb := e / "toolchains" / "leanprover--lean4---v0.0.0" / "bin"
      IO.FS.createDirAll eb
      for b in ["lean", "lake"] do writeExe (eb / b)
    pure [("HOME", fakeHome.toString), ("CARGO_HOME", c.toString),
      ("RUSTUP_HOME", r.toString), ("ELAN_HOME", e.toString)]
  let request (parent : List (String × String)) (scratch : String) : ToolPrecheck.Request := {
    processorRoot := proc, formalRoot := formal, cargoTreeRoots := [proc],
    scratch := base / scratch, parent := parent }
  let treeHash (d : System.FilePath) : IO (Array (String × Nat × String)) := hashTree d
  -- Complete homes pass and nothing is written to HOME.
  let full ← mkHomes "full" true
  let _ ← ToolPrecheck.run (request full "s1")
  assertEq "complete homes leave HOME empty" (← fakeHome.readDir).size 0
  -- A missing component binary is refused.
  IO.FS.removeFile (base / "full" / "rustup" / "toolchains" / s!"1.0.0-{host}" / "bin" / "clippy-driver")
  assertThrows "missing component is refused" "lacks clippy-driver"
    (ToolPrecheck.run (request full "s2"))
  -- Empty homes: refused before any command, nothing written to the homes or HOME.
  let empty ← mkHomes "empty" false
  for needle in [s!"Rust toolchain 1.0.0-{host} named by the processor's toolchain file is not installed",
      "registry/index is missing", "Lean toolchain leanprover/lean4:v0.0.0 named by lean-toolchain is not installed"] do
    assertThrows s!"empty homes refused: {needle}" needle (ToolPrecheck.run (request empty "s3"))
  for sub in ["cargo", "rustup", "elan"] do
    assertEq s!"empty {sub} home stays empty" (← treeHash (base / "empty" / sub)).size 0
  assertEq "empty homes leave HOME empty" (← fakeHome.readDir).size 0
  -- Unset homes resolve under the fake HOME, which has none of them.
  for k in ["CARGO_HOME", "RUSTUP_HOME", "ELAN_HOME"] do
    assertThrows s!"unset {k} under an empty HOME is refused" s!"{k} {fakeHome}"
      (ToolPrecheck.run (request [("HOME", fakeHome.toString)] "s4"))
  assertEq "unset homes leave HOME empty" (← fakeHome.readDir).size 0
  -- Cargo configuration in CARGO_HOME (both names) and above the tree.
  let cfg ← mkHomes "cfg" true
  for name in ["config.toml", "config"] do
    IO.FS.writeFile (base / "cfg" / "cargo" / name) "[build]\nrustflags = [\"-Dwarnings\"]\n"
    assertThrows s!"CARGO_HOME {name} is refused" s!"Cargo configuration {base / "cfg" / "cargo" / name} in CARGO_HOME"
      (ToolPrecheck.run (request cfg "s5"))
    IO.FS.removeFile (base / "cfg" / "cargo" / name)
  let _ ← ToolPrecheck.run (request cfg "s6")
  IO.FS.createDirAll (base / "outer" / ".cargo")
  IO.FS.writeFile (base / "outer" / ".cargo" / "config.toml") "[build]\nrustflags = [\"-Dwarnings\"]\n"
  assertThrows "Cargo configuration above the tree is refused" "/outer/.cargo/config.toml above"
    (ToolPrecheck.run (request cfg "s7"))
  IO.FS.removeFile (base / "outer" / ".cargo" / "config.toml")
  -- A Lake package that is not in the packages directory is refused.
  IO.FS.writeFile (formal / "lake-manifest.json")
    "{\"packagesDir\": \".lake/packages\", \"packages\": [{\"name\": \"dep\"}]}\n"
  assertThrows "missing Lake package is refused" "Lake package 'dep'"
    (ToolPrecheck.run (request cfg "s8"))
  -- An external package is refused even when its directory is there: the
  -- check does not verify what the directory holds.
  IO.FS.createDirAll (formal / ".lake" / "packages" / "dep")
  assertThrows "installed external Lake package is refused" "does not verify external Lake packages"
    (ToolPrecheck.run (request cfg "s8"))
  IO.FS.removeDirAll (formal / ".lake")
  IO.FS.writeFile (formal / "lake-manifest.json") "{\"packagesDir\": \".lake/packages\", \"packages\": []}\n"
  -- The check returns the bin directories of the checked toolchains, which
  -- the stages start.
  let one ← mkHomes "one" true
  let oneRust := base / "one" / "rustup" / "toolchains" / s!"1.0.0-{host}" / "bin"
  let oneLean := base / "one" / "elan" / "toolchains" / "leanprover--lean4---v0.0.0" / "bin"
  let checked ← ToolPrecheck.run (request one "s9")
  assertEq "checked toolchains are returned" checked
    { rustBin := some oneRust.toString, leanBin := some oneLean.toString : StageEnv.Tools }
  assertEq "stage cargo is the checked toolchain's" (StageEnv.stageCommand checked "cargo").toOption
    (some (oneRust / "cargo").toString)
  assertEq "stage lake is the checked toolchain's" (StageEnv.lakeCommand checked).toOption
    (some (oneLean / "lake").toString)
  assertEq "a cargo command without a checked toolchain is refused"
    (StageEnv.stageCommand {} "cargo").toOption none
  assertEq "other commands are unchanged" (StageEnv.stageCommand checked "/usr/bin/env").toOption
    (some "/usr/bin/env")
  assertEq "checked toolchains lead PATH" (StageEnv.stagePath checked (some "/bin"))
    (some s!"{oneRust}:{oneLean}:/bin")
  -- Each refusal on its own: from the complete homes, remove one thing,
  -- check the refusal names it, restore it, and check the homes pass.
  let oneCases : List (System.FilePath × String) := [
    (oneRust / "cargo", "lacks cargo"),
    (oneRust / "rustc", "lacks rustc"),
    (oneRust / "rustfmt", "lacks rustfmt"),
    (oneRust / "cargo-fmt", "lacks cargo-fmt"),
    (oneRust / "cargo-clippy", "lacks cargo-clippy"),
    (oneLean / "lean", s!"missing {oneLean / "lean"}"),
    (oneLean / "lake", s!"missing {oneLean / "lake"}")]
  for (file, needle) in oneCases do
    IO.FS.removeFile file
    assertThrows s!"only {file.fileName.getD ""} missing is refused" needle
      (ToolPrecheck.run (request one "s10"))
    writeExe file
    let _ ← ToolPrecheck.run (request one "s10")
  for sub in ["index", "cache"] do
    let d := base / "one" / "cargo" / "registry" / sub
    IO.FS.removeDirAll d
    assertThrows s!"only registry/{sub} missing is refused" s!"registry/{sub} is missing"
      (ToolPrecheck.run (request one "s11"))
    IO.FS.createDirAll d
    let _ ← ToolPrecheck.run (request one "s11")
  -- A relative toolchain home is refused (a relative path would be read
  -- against each process's own working directory).
  for k in ["CARGO_HOME", "RUSTUP_HOME", "ELAN_HOME"] do
    let rel := one.map fun (k', v) => if k' == k then (k', "rel/home") else (k', v)
    assertThrows s!"relative {k} is refused" s!"{k} rel/home is not an absolute path"
      (ToolPrecheck.run (request rel "s12"))
  assertThrows "relative HOME for unset homes is refused" "CARGO_HOME rel/.cargo is not an absolute path"
    (ToolPrecheck.run (request [("HOME", "rel")] "s12"))
  -- BENITOITE_LAKE_CMD must name the checked toolchain's own lake.
  let _ ← ToolPrecheck.run { request one "s13" with lakeCmd? := some (oneLean / "lake").toString }
  let otherLake := base / "other-lake"
  IO.FS.writeFile otherLake ""
  -- Another name (a symbolic link) for the checked lake is the same file.
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (oneLean / "lake").toString, (base / "lake-alias").toString] }
  let _ ← ToolPrecheck.run { request one "s13" with lakeCmd? := some (base / "lake-alias").toString }
  for c in [otherLake.toString, "lake"] do
    assertThrows s!"BENITOITE_LAKE_CMD {c} is refused" s!"BENITOITE_LAKE_CMD {c} is not the checked Lean toolchain's lake"
      (ToolPrecheck.run { request one "s13" with lakeCmd? := some c })
  -- A directory holding copies of the tree (the store's isolated-proc) is
  -- checked itself and above, by its real path: configuration in it is
  -- refused, and so is configuration above the real path of a holder that
  -- does not exist yet below a symbolic link.
  let holder := base / "holder" / "isolated-proc"
  IO.FS.createDirAll (holder / ".cargo")
  for name in ["config.toml", "config"] do
    IO.FS.writeFile (holder / ".cargo" / name) "[build]\nrustflags = [\"-Dwarnings\"]\n"
    assertThrows s!"Cargo configuration {name} in the copies' holder is refused"
      s!"/isolated-proc/.cargo/{name} in or above"
      (ToolPrecheck.run { request one "s14" with cargoTreeParents := [holder] })
    IO.FS.removeFile (holder / ".cargo" / name)
  let _ ← ToolPrecheck.run { request one "s14" with cargoTreeParents := [holder] }
  IO.FS.createDirAll (base / "real-parent" / "sub")
  IO.FS.createDirAll (base / "real-parent" / ".cargo")
  IO.FS.writeFile (base / "real-parent" / ".cargo" / "config.toml") "[build]\nrustflags = [\"-Dwarnings\"]\n"
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (base / "real-parent" / "sub").toString, (base / "linked").toString] }
  assertThrows "Cargo configuration above the real path of a new holder is refused"
    "/real-parent/.cargo/config.toml in or above"
    (ToolPrecheck.run { request one "s15" with cargoTreeParents := [base / "linked" / "not-yet" / "isolated-proc"] })
  assertThrows "Cargo configuration above the real path of a new tree root is refused"
    "/real-parent/.cargo/config.toml above"
    (ToolPrecheck.run { request one "s15" with cargoTreeRoots := [base / "linked" / "not-yet-tree"] })
  IO.FS.removeFile (base / "real-parent" / ".cargo" / "config.toml")
  -- `cargo metadata`: a processor tree with a `Cargo.toml` makes the check
  -- start the checked toolchain's own `cargo` (a probe that records its
  -- arguments and environment) like a stage, and refuse when it fails.
  let mproc := base / "outer" / "trees" / "meta-proc"
  IO.FS.createDirAll mproc
  IO.FS.writeFile (mproc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.0.0\"\n"
  IO.FS.writeFile (mproc / "Cargo.toml") "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"
  IO.FS.writeFile (mproc / "Cargo.lock") "version = 3\n"
  let probeLog := base / "meta-probe.log"
  let probeExit := base / "meta-probe.exit"
  IO.FS.writeFile (oneRust / "cargo")
    s!"#!/bin/sh\n\{ echo \"ARGS=$*\"; echo \"CWD=$(pwd)\"; /usr/bin/env; } > '{probeLog}'\nexit $(cat '{probeExit}')\n"
  let _ ← IO.Process.output { cmd := "chmod", args := #["755", (oneRust / "cargo").toString] }
  let metaReq : ToolPrecheck.Request := {
    processorRoot := mproc, formalRoot := formal, cargoTreeRoots := [mproc],
    checkLean := false, scratch := base / "s16",
    parent := one ++ [("PATH", "/bin:/usr/bin"), ("RUSTFLAGS", "-Dwarnings")] }
  IO.FS.writeFile probeExit "0\n"
  let _ ← ToolPrecheck.run metaReq
  assertEq "cargo metadata ran the checked cargo" (← probeLog.pathExists) true
  let probe ← IO.FS.readFile probeLog
  let probeRows := (probe.splitOn "\n").filter (!·.isEmpty)
  for row in ["ARGS=metadata --offline --locked --format-version 1", s!"CWD={← IO.FS.realPath mproc}",
      "CARGO_NET_OFFLINE=true", s!"PATH={oneRust}:/bin:/usr/bin",
      s!"HOME={base / "s16" / "home"}", s!"TMPDIR={base / "s16" / "tmp"}"] do
    if !probeRows.contains row then
      throw (IO.userError s!"[self-test] cargo metadata probe lacks '{row}':\n{probe}")
  if probeRows.any (·.startsWith "RUSTFLAGS=") then
    throw (IO.userError s!"[self-test] cargo metadata probe sees the parent's RUSTFLAGS:\n{probe}")
  assertEq "cargo metadata scratch is removed" (← (base / "s16").pathExists) false
  IO.FS.removeFile probeLog
  IO.FS.writeFile probeExit "101\n"
  assertThrows "failing cargo metadata is refused" "do not resolve offline ('cargo metadata --offline --locked' exited 101)"
    (ToolPrecheck.run metaReq)
  assertEq "failing cargo metadata ran the checked cargo" (← probeLog.pathExists) true
  assertEq "failing cargo metadata scratch is removed" (← (base / "s16").pathExists) false
  -- Without a toolchain file the run cannot choose a checked toolchain.
  IO.FS.removeFile (mproc / "rust-toolchain.toml")
  assertThrows "processor without a toolchain file is refused" "names no Rust toolchain"
    (ToolPrecheck.run metaReq)
  -- The tree without `Cargo.toml` is refused when Rust is checked.
  IO.FS.writeFile (mproc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.0.0\"\n"
  IO.FS.writeFile probeExit "0\n"
  let _ ← ToolPrecheck.run metaReq
  -- A scratch directory below a regular file can be neither made nor
  -- removed: the check fails with its own error first and the removal's
  -- failure added, so neither is lost.
  let blocker := base / "scratch-blocker"
  IO.FS.writeFile blocker "a regular file\n"
  let blockedMsg ← try let _ ← ToolPrecheck.run { metaReq with scratch := blocker / "s16b" }; pure ""
    catch e => pure (toString e)
  if blockedMsg.isEmpty || blockedMsg.startsWith "cleanup failed" ||
      (blockedMsg.splitOn s!"(cleanup also failed: removing {blocker / "s16b"}").length < 2 then
    throw (IO.userError s!"[self-test] a scratch directory that cannot be removed was not reported after the check's own error: {blockedMsg}")
  IO.FS.removeFile blocker
  IO.FS.removeFile (mproc / "Cargo.toml")
  assertThrows "processor without Cargo.toml is refused" s!"the processor tree {mproc} has no Cargo.toml"
    (ToolPrecheck.run metaReq)
  -- The stand-in `cargo` again for the checks below.
  writeExe (oneRust / "cargo")
  -- A toolchain file the check cannot read exactly is refused: both file
  -- names at once, and a component entry that is not a double-quoted string.
  IO.FS.writeFile (proc / "rust-toolchain") "1.0.0\n"
  assertThrows "both toolchain files are refused" "both"
    (ToolPrecheck.run (request one "s17"))
  IO.FS.removeFile (proc / "rust-toolchain")
  let tcText ← IO.FS.readFile (proc / "rust-toolchain.toml")
  IO.FS.writeFile (proc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.0.0\"\ncomponents = ['clippy', 'rustfmt']\n"
  assertThrows "single-quoted components are refused" "unsupported components entry"
    (ToolPrecheck.run (request one "s17"))
  IO.FS.writeFile (proc / "rust-toolchain.toml") tcText
  let _ ← ToolPrecheck.run (request one "s17")
  -- A Lake manifest that is missing or has no package array is refused.
  let manifestText ← IO.FS.readFile (formal / "lake-manifest.json")
  IO.FS.writeFile (formal / "lake-manifest.json") "{\"packagesDir\": \".lake/packages\"}\n"
  assertThrows "manifest without packages is refused" "has no 'packages' array"
    (ToolPrecheck.run (request one "s18"))
  IO.FS.removeFile (formal / "lake-manifest.json")
  assertThrows "missing manifest is refused" "lake-manifest.json is missing"
    (ToolPrecheck.run (request one "s18"))
  IO.FS.writeFile (formal / "lake-manifest.json") manifestText
  let _ ← ToolPrecheck.run (request one "s18")
  -- A checked executable must be a regular, executable file whose real
  -- directory is the checked bin: a command that looks the name up on
  -- PATH would pass over one that is not and start a later entry.
  let chmod (mode : String) (p : System.FilePath) : IO Unit := do
    let _ ← IO.Process.output { cmd := "chmod", args := #[mode, p.toString] }
  for (file, name) in [(oneRust / "rustc", "rustc"), (oneRust / "cargo-clippy", "cargo-clippy"),
      (oneLean / "lean", "lean")] do
    chmod "644" file
    assertThrows s!"non-executable {name} is refused" s!"has {name}, but {file} is not executable"
      (ToolPrecheck.run (request one "s19"))
    chmod "755" file
    let _ ← ToolPrecheck.run (request one "s19")
  let outside := base / "outside-bin"
  IO.FS.createDirAll outside
  writeExe (outside / "lake")
  IO.FS.removeFile (oneLean / "lake")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (outside / "lake").toString, (oneLean / "lake").toString] }
  assertThrows "lake linking out of the checked bin is refused" s!"has lake, but {oneLean / "lake"} resolves to"
    (ToolPrecheck.run (request one "s19"))
  IO.FS.removeFile (oneLean / "lake")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (oneLean / "lean").toString, (oneLean / "lake").toString] }
  let _ ← ToolPrecheck.run (request one "s19")
  IO.FS.removeFile (oneLean / "lake")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (oneLean / "no-such").toString, (oneLean / "lake").toString] }
  assertThrows "a broken link for lake is refused" "is a broken symbolic link"
    (ToolPrecheck.run (request one "s19"))
  IO.FS.removeFile (oneLean / "lake")
  IO.FS.createDirAll (oneLean / "lake")
  assertThrows "a directory for lake is refused" s!"has lake, but {oneLean / "lake"} is not a regular file"
    (ToolPrecheck.run (request one "s19"))
  IO.FS.removeDirAll (oneLean / "lake")
  writeExe (oneLean / "lake")
  let _ ← ToolPrecheck.run (request one "s19")
  -- An entry whose attributes cannot be read is not reported as missing:
  -- a path through a regular file (`ENOTDIR`), and a loop of links. Both
  -- fail the same way whatever the privileges of the self-test (a mode
  -- that takes permissions away would not stop a privileged one).
  let notDir := base / "not-a-dir"
  IO.FS.writeFile notDir "a regular file\n"
  match ← ToolPrecheck.toolExecutableProblem notDir "lean" with
  | some e =>
    if !(e.startsWith s!"{notDir / "lean"} cannot be checked (reading its attributes") then
      throw (IO.userError s!"[self-test] an entry below a regular file was reported as: {e}")
  | none => throw (IO.userError "[self-test] an entry below a regular file was taken as usable")
  let notInstalled (msg : String) : Bool := (msg.splitOn "is not installed").length > 1
  -- The toolchain directory above each bin replaced by a regular file.
  for (tcDir, label, needle) in [
      (base / "one" / "elan" / "toolchains" / "leanprover--lean4---v0.0.0", "Lean",
        s!"Lean toolchain leanprover/lean4:v0.0.0: {oneLean} cannot be checked (reading its attributes"),
      (base / "one" / "rustup" / "toolchains" / s!"1.0.0-{host}", "Rust",
        s!"Rust toolchain 1.0.0-{host}: {oneRust} cannot be checked (reading its attributes")] do
    let aside := tcDir.withFileName s!"{tcDir.fileName.getD "tc"}-aside"
    IO.FS.rename tcDir aside
    try
      IO.FS.writeFile tcDir "a regular file\n"
      let msg ← try let _ ← ToolPrecheck.run (request one "s19"); pure "" catch e => pure (toString e)
      if (msg.splitOn needle).length < 2 || notInstalled msg then
        throw (IO.userError s!"[self-test] a {label} bin below a regular file was not refused as unreadable: {msg}")
    finally
      IO.FS.removeFile tcDir
      IO.FS.rename aside tcDir
  -- A bin that is a regular file is not a directory, and not missing.
  IO.FS.rename oneLean (oneLean.withFileName "bin-aside")
  try
    IO.FS.writeFile oneLean "a regular file\n"
    let msg ← try let _ ← ToolPrecheck.run (request one "s19"); pure "" catch e => pure (toString e)
    if (msg.splitOn s!"{oneLean} is not a directory").length < 2 || notInstalled msg then
      throw (IO.userError s!"[self-test] a Lean bin that is a regular file was not refused as such: {msg}")
  finally
    IO.FS.removeFile oneLean
    IO.FS.rename (oneLean.withFileName "bin-aside") oneLean
  -- A bin that is a broken symbolic link is not missing either.
  IO.FS.rename oneLean (oneLean.withFileName "bin-aside")
  try
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", (base / "no-such-bin").toString, oneLean.toString] }
    let msg ← try let _ ← ToolPrecheck.run (request one "s19"); pure "" catch e => pure (toString e)
    if (msg.splitOn s!"Lean toolchain leanprover/lean4:v0.0.0: {oneLean} is a broken symbolic link").length < 2 || notInstalled msg then
      throw (IO.userError s!"[self-test] a Lean bin that is a broken link was not refused as such: {msg}")
  finally
    IO.FS.removeFile oneLean
    IO.FS.rename (oneLean.withFileName "bin-aside") oneLean
  let _ ← ToolPrecheck.run (request one "s19")
  -- A BENITOITE_LAKE_CMD whose attributes cannot be read (a path through
  -- a regular file, a loop of links) cannot be checked; only a path with
  -- nothing there is not the checked lake.
  assertThrows "BENITOITE_LAKE_CMD below a regular file cannot be checked"
    s!"BENITOITE_LAKE_CMD {notDir / "lake"} cannot be checked (reading its attributes"
    (ToolPrecheck.run { request one "s19" with lakeCmd? := some (notDir / "lake").toString })
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (base / "lake-cmd-loop-b").toString, (base / "lake-cmd-loop-a").toString] }
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (base / "lake-cmd-loop-a").toString, (base / "lake-cmd-loop-b").toString] }
  assertThrows "a BENITOITE_LAKE_CMD in a loop of links cannot be checked"
    s!"BENITOITE_LAKE_CMD {base / "lake-cmd-loop-a"} cannot be checked (reading what it names"
    (ToolPrecheck.run { request one "s19" with lakeCmd? := some (base / "lake-cmd-loop-a").toString })
  assertThrows "a missing absolute BENITOITE_LAKE_CMD is not the checked lake"
    s!"BENITOITE_LAKE_CMD {base / "no-such-lake"} is not the checked Lean toolchain's lake"
    (ToolPrecheck.run { request one "s19" with lakeCmd? := some (base / "no-such-lake").toString })
  IO.FS.removeFile (oneLean / "lake")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (oneLean / "lake-loop").toString, (oneLean / "lake").toString] }
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (oneLean / "lake").toString, (oneLean / "lake-loop").toString] }
  assertThrows "a loop of links for lake is not a broken link" s!"has lake, but {oneLean / "lake"} cannot be checked (reading what it names"
    (ToolPrecheck.run (request one "s19"))
  IO.FS.removeFile (oneLean / "lake")
  IO.FS.removeFile (oneLean / "lake-loop")
  writeExe (oneLean / "lake")
  let _ ← ToolPrecheck.run (request one "s19")
  -- Removal and cleanup failures are errors, never ignored: a missing
  -- entry is the only absence, a removal that cannot be confirmed is a
  -- problem, and a failed cleanup fails the call while keeping the body's
  -- own error first.
  let gone := base / "cleanup-gone"
  assertEq "a missing entry does not exist" (← entryExists gone) false
  IO.FS.createDirAll (gone / "sub")
  IO.FS.writeFile (gone / "sub" / "f") "x\n"
  assertEq "a directory exists" (← entryExists gone) true
  assertEq "a removed tree has no problem" (← removeTreeProblem gone) none
  assertEq "a removed tree is gone" (← entryExists gone) false
  assertEq "removing a missing entry has no problem" (← removeTreeProblem gone) none
  assertThrows "an entry below a regular file is not taken for missing" s!"cannot read the attributes of {notDir / "x"}"
    (entryExists (notDir / "x"))
  match ← removeTreeProblem (notDir / "x") with
  | some e =>
    if !(e.startsWith s!"removing {notDir / "x"}: whether it is gone cannot be read") then
      throw (IO.userError s!"[self-test] an unconfirmed removal was reported as: {e}")
  | none => throw (IO.userError "[self-test] a removal below a regular file was taken as done")
  assertEq "a body and cleanup that succeed give the body's value"
    (← withCleanup (pure 7) (pure none)) 7
  assertThrows "a failed cleanup fails a successful body" "cleanup failed: left over"
    (withCleanup (pure 7) (pure (some "left over")))
  let bodyErr ← try let _ ← withCleanup (throw (IO.userError "body failed") : IO Nat) (pure none); pure ""
    catch e => pure (toString e)
  assertEq "a failed body with a clean cleanup keeps the body's error" bodyErr "body failed"
  let bothErr ← try let _ ← withCleanup (throw (IO.userError "body failed") : IO Nat) (pure (some "left over")); pure ""
    catch e => pure (toString e)
  assertEq "a failed body and cleanup give both, the body's first" bothErr "body failed\n(cleanup also failed: left over)"
  let thrownErr ← try let _ ← withCleanup (pure 7) (throw (IO.userError "cleanup threw")); pure ""
    catch e => pure (toString e)
  assertEq "a cleanup that throws fails the call" thrownErr "cleanup failed: cleanup threw"
  -- The directories of a stage or task are created inside their removal:
  -- one that cannot be created (here a regular file is in its place)
  -- leaves nothing behind, and the body does not run.
  let fresh := base / "fresh-dirs"
  assertEq "fresh directories exist for the body"
    (← withFreshDirs fresh #[fresh / "sandbox", fresh / "out"] do
      pure ((← (fresh / "sandbox").isDir) && (← (fresh / "out").isDir))) true
  assertEq "fresh directories are removed after the body" (← entryExists fresh) false
  IO.FS.createDirAll fresh
  IO.FS.writeFile (fresh / "out") "a regular file\n"
  let ranBody ← IO.mkRef false
  let freshErr ← try withFreshDirs fresh #[fresh / "sandbox", fresh / "out"] (ranBody.set true); pure ""
    catch e => pure (toString e)
  if freshErr.isEmpty || (freshErr.splitOn "cleanup").length > 1 then
    throw (IO.userError s!"[self-test] a directory that cannot be created was reported as: {freshErr}")
  assertEq "the body does not run when its directories cannot be created" (← ranBody.get) false
  assertEq "a directory that cannot be created leaves nothing behind" (← entryExists fresh) false
  -- The process tree kill excludes this process's own group, read with
  -- `getpgrp` rather than from a sample that might not show this process.
  let ownPgrp ← getPgrp
  let psPg ← IO.Process.output { cmd := "/bin/ps", args := #["-o", "pgid=", "-p", toString (← IO.Process.getPID)] }
  assertEq "getpgrp is this process's group" (psPg.stdout.trimAscii.toString.toNat?) (some ownPgrp.toNat)
  -- The id 0 is refused without signalling. Of the guarded calls only
  -- this one is safe to try unguarded (SIGCONT to this process's own
  -- group): `kill(0, SIGKILL)` would end the self-test and `kill(-1, …)`
  -- reach every process of the user.
  assertEq "resuming the id 0 is refused" (← resumePid 0) 0
  -- The executables a selected stage starts are checked whatever the
  -- toolchain file's components say.
  assertEq "cargo clippy needs cargo-clippy and clippy-driver"
    (ToolPrecheck.cargoSubcommandBins #["clippy", "--offline"]) ["cargo-clippy", "clippy-driver"]
  assertEq "cargo test needs no further executable" (ToolPrecheck.cargoSubcommandBins #["test"]) []
  IO.FS.writeFile (proc / "rust-toolchain.toml") "[toolchain]\nchannel = \"1.0.0\"\ncomponents = [\"rustfmt\"]\n"
  IO.FS.removeFile (oneRust / "cargo-clippy")
  let _ ← ToolPrecheck.run (request one "s20")
  assertThrows "cargo-clippy needed by a stage is refused when missing" "lacks cargo-clippy"
    (ToolPrecheck.run { request one "s20" with requiredRustBins := ["cargo-clippy", "clippy-driver"] })
  writeExe (oneRust / "cargo-clippy")
  let _ ← ToolPrecheck.run { request one "s20" with requiredRustBins := ["cargo-clippy", "clippy-driver"] }
  IO.FS.writeFile (proc / "rust-toolchain.toml") tcText
  -- Toolchain names that are not one directory name are refused, and so
  -- are toolchain directories that cannot be one PATH entry or resolve
  -- outside the home.
  for ch in ["..", ".", "", "a/b", "1.0:0"] do
    IO.FS.writeFile (proc / "rust-toolchain.toml") s!"[toolchain]\nchannel = \"{ch}\"\n"
    assertThrows s!"Rust channel '{ch}' is refused" "is not a toolchain directory name"
      (ToolPrecheck.run (request one "s21"))
  IO.FS.removeFile (proc / "rust-toolchain.toml")
  IO.FS.writeFile (proc / "rust-toolchain") "..\n"
  assertThrows "legacy Rust toolchain file naming '..' is refused" "is not a toolchain directory name"
    (ToolPrecheck.run (request one "s21"))
  IO.FS.removeFile (proc / "rust-toolchain")
  IO.FS.writeFile (proc / "rust-toolchain.toml") tcText
  let leanTc ← IO.FS.readFile (formal / "lean-toolchain")
  for tc in ["..", ".", ""] do
    IO.FS.writeFile (formal / "lean-toolchain") s!"{tc}\n"
    assertThrows s!"Lean toolchain '{tc}' is refused" "does not give a toolchain directory name"
      (ToolPrecheck.run (request one "s21"))
  IO.FS.writeFile (formal / "lean-toolchain") leanTc
  let _ ← ToolPrecheck.run (request one "s21")
  let colon ← mkHomes "colon:homes" true
  for needle in [s!"Rust toolchain 1.0.0-{host}: toolchain directory", s!"Lean toolchain leanprover/lean4:v0.0.0: toolchain directory"] do
    assertThrows s!"toolchain home with ':' is refused: {needle}" s!"{needle} {base / "colon:homes"}"
      (ToolPrecheck.run (request colon "s22"))
  let moved ← mkHomes "moved" true
  let movedTc := base / "moved" / "rustup" / "toolchains" / s!"1.0.0-{host}"
  IO.FS.rename movedTc (base / "moved-elsewhere")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (base / "moved-elsewhere").toString, movedTc.toString] }
  assertThrows "toolchain directory linking out of the home is refused" "resolves to"
    (ToolPrecheck.run (request moved "s22"))
  -- The versions recorded in the audit provenance come from the checked
  -- executables only, by their absolute paths; a toolchain the run did not
  -- check is not started, and one whose version cannot be read refuses.
  let verLog := base / "versions.log"
  writeExe (oneRust / "rustc") s!"#!/bin/sh\necho \"rustc $0 $*\" >> '{verLog}'\necho 'rustc 1.0.0 (probe)'\n"
  writeExe (oneLean / "lean") s!"#!/bin/sh\necho \"lean $0 $*\" >> '{verLog}'\necho 'Lean (version 0.0.0, probe)'\n"
  let vreq := { request one "s23" with parent := one ++ [("PATH", "/bin:/usr/bin")] }
  let vtools : StageEnv.Tools := { rustBin := some oneRust.toString, leanBin := some oneLean.toString }
  let vs ← ToolPrecheck.toolVersions vreq vtools
  assertEq "versions of the checked toolchains" vs { lean := "Lean (version 0.0.0, probe)", rustc := "rustc 1.0.0 (probe)" }
  assertEq "versions started the checked executables only"
    ((← IO.FS.readFile verLog).splitOn "\n" |>.filter (!·.isEmpty))
    [s!"lean {oneLean / "lean"} --version", s!"rustc {oneRust / "rustc"} --version"]
  assertEq "version scratch is removed" (← (base / "s23").pathExists) false
  IO.FS.removeFile verLog
  let vsLean ← ToolPrecheck.toolVersions vreq { leanBin := some oneLean.toString }
  assertEq "an unchecked toolchain's version is left empty" vsLean { lean := "Lean (version 0.0.0, probe)", rustc := "" }
  assertEq "an unchecked toolchain is not started"
    ((← IO.FS.readFile verLog).splitOn "\n" |>.filter (!·.isEmpty)) [s!"lean {oneLean / "lean"} --version"]
  assertEq "no toolchain checked, nothing started" (← ToolPrecheck.toolVersions vreq {}) {}
  writeExe (oneRust / "rustc") "#!/bin/sh\nexit 3\n"
  assertThrows "a checked rustc without a version refuses the run" "--version' exited 3"
    (ToolPrecheck.toolVersions vreq vtools)
  writeExe (oneRust / "rustc") "#!/bin/sh\nexit 0\n"
  assertThrows "a checked rustc printing no version refuses the run" "printed no version"
    (ToolPrecheck.toolVersions vreq vtools)
  writeExe (oneRust / "rustc")
  writeExe (oneLean / "lean")

/-- The self-test suites by stable slug, for `self-test --only <slug>`. -/
private def selfTestSuites : List (String × (System.FilePath → IO Unit)) := [
  ("sha256", fun _ => testSha256),
  ("strict-json", fun _ => testStrictJson),
  ("stream-json", testStreamingJson),
  ("import-closures", testImportAndWorkspaceClosures),
  ("cas-final", testCasReceiptsTamperAndFinal),
  ("cas-fresh", testFreshStoreCheck),
  ("isolation-cli", testIsolationAndCliPlanInvalidation),
  ("rust-check-audit", testRustCheckAudit),
  ("limits", testLimitsAndNonReusablePolicy),
  ("process-group", testProcessGroupTimeoutAndOom),
  ("axiom-audit", fun _ => testAxiomAudit),
  ("retry-actions", fun _ => do
    let _ ← Generators.runRetryBundleSelfTest
    pure ()),
  ("surface-sharding", testSurfaceAllShardingAndHeader),
  ("gen-catalog", testGenCatalog),
  ("semantic-evidence", testSemanticEvidenceCheck),
  ("upstream-memory", testUpstreamDirStagingAndMemoryGuard),
  ("full-plan-rounds", testFullPlanRounds),
  ("semantic-key-partition", testSemanticKeyPartition),
  ("short-lived-processes", testShortLivedProcesses),
  ("stage-env", testStageEnv),
  ("tool-precheck", testToolPrecheck)
]

def runAll (only : Option String := none) : IO UInt32 := do
  let nonce ← IO.monoNanosNow
  let rawBase : System.FilePath := match ← IO.getEnv "BENITOITE_FORMAL_TMP" with
    | some s => if !s.isEmpty then System.FilePath.mk s else System.FilePath.mk ".lake" / "tmp"
    | none => System.FilePath.mk ".lake" / "tmp"
  -- Normalize default relative `.lake/tmp` to an absolute path so child `cwd` switches never break paths!
  let tmpBase ← toAbsPath rawBase
  let tmpRoot := tmpBase / s!"formalplan-selftest-{nonce}"
  IO.FS.createDirAll tmpRoot
  try
    match only with
    | some name =>
      match selfTestSuites.find? (·.1 == name) with
      | none =>
        throw (IO.userError s!"self-test: unknown suite '{name}' (known suites: {selfTestSuites.map (·.1)})")
      | some (_, act) => act tmpRoot
    | none =>
      for (_, act) in selfTestSuites do
        act tmpRoot
    match only with
    | some name => IO.println s!"formalPlan self-test: suite '{name}' passed"
    | none => IO.println s!"formalPlan self-test: ALL {selfTestSuites.length} suites passed ({String.intercalate ", " (selfTestSuites.map (·.1))})"
    return 0
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmpRoot.toString] }

/-- `self-test` command entry point: every suite, or one suite by slug via
    `--only <slug>` (used to exercise a single suite against a modified
    tree without the earlier suites masking its result). -/
def cliMain (args : List String) : IO UInt32 := do
  match args with
  | [] => runAll none
  | ["--only", name] => runAll (some name)
  | _ => throw (IO.userError "self-test accepts no arguments or --only <suite>")

end FormalPlan.SelfTest
