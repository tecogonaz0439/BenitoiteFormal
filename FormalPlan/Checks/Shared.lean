/-
Shared-copy check (`check-inputs shared`), split out of
`FormalPlan/Checks.lean` so the `check-shared` stage key depends only on
this module's closure.
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.CliArgs

namespace FormalPlan.Checks
open Lean
open FormalCore.CliArgs
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots

/--
Verify byte-for-byte identity of shared formal inputs copied into `Benitoite`
(`crates/benitoite-cli/formal-shared/manifest.json`).
Fails loudly (exit 1 / error) if manifest is missing, malformed, or empty.
-/
def checkShared (roots : RepoRoots) : IO UInt32 := do
  let source := roots.processor / "crates" / "benitoite-cli" / "formal-shared" / "manifest.json"
  if !(← source.pathExists) then
    throw (IO.userError s!"missing shared inputs manifest: {source}")
  let j ← readFileStrict source
  let entries ← IO.ofExcept (reqArr j "files" "shared manifest")
  if entries.isEmpty then
    throw (IO.userError "no shared input copies in manifest")
  let mut failures : Nat := 0
  for entry in entries do
    let fRel ← IO.ofExcept (reqStr entry "formal" "shared entry")
    let pRel ← IO.ofExcept (reqStr entry "processor" "shared entry")
    let orig ← resolveSafeFile roots.formal fRel
    let copy ← resolveSafeFile roots.processor pRel
    let (sz1, sha1) ← hashFile orig
    let (sz2, sha2) ← hashFile copy
    if sz1 != sz2 || sha1 != sha2 then
      (← IO.getStderr).putStrLn s!"formal:{fRel} and processor:{pRel}: copies differ"
      failures := failures + 1
  IO.println s!"shared inputs: {entries.size} pairs checked, {failures} mismatched"
  return if failures == 0 then 0 else 1









private def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

/-- `check-inputs shared` command entry point. -/
def cliMainCheckShared (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    throw (IO.userError s!"check-inputs shared: unexpected argument '{args.headD ""}'")
  let roots ← resolveRoots
  checkShared roots

end FormalPlan.Checks
