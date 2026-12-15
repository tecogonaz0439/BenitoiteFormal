/-
Offline generator & certificate archive tools in pure Lean 4:
- `gen-budget`: budget boundary sources
- `gen-catalog`: the standard catalog
- `pack-certs`: standard bundle certificate archives
- `retry-bundle` + `checkActions`: bundle recheck trace extraction

Split by command into submodules (`Budget`, `RetryBundle`, `PackCerts`,
`CatalogGen`) so a stage's task key depends only on the command it runs.
All submodules keep the `FormalPlan.Generators` namespace.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots

namespace FormalPlan.Generators
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots

-- ============================================================================
-- 1. gen-budget
-- ============================================================================

private def budgetPadding (count : Nat) : String := Id.run do
  let mut arms : Array String := #[]
  let mut arm : Nat := 0
  let mut start : Nat := 0
  while start < count do
    let chunk := min 32 (count - start)
    let mut body := s!" case {arm} ->\n"
    for i in [:chunk] do
      body := body ++ s!" bind padding{i} <- Scope.checkPathInAt(bases: bases, pattern: \"\{root}/a\", path: input)\n"
    body := body ++ " ()\n"
    arms := arms.push body
    arm := arm + 1
    start := start + 32
  return " match 0 with\n" ++ String.join arms.toList ++ " case _ -> ()\n end match\n"

def runGenBudget (roots : RepoRoots) (outputDir : System.FilePath) (probe? : Option Nat := none) : IO UInt32 := do
  IO.FS.createDirAll outputDir
  let templatePath := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "at-entry" / "based-projection.bnt"
  let rawBase ← IO.FS.readFile templatePath
  let base := (rawBase.replace "bind checked <-" "bind checked: Result[Scope.PathIn[\"{root}/a\"], Scope.ScopeError] <-")
    |>.replace "input: String)" "input: String, pattern: String)"
  let (startStr, tailStr) ← match base.splitOn " bind checked" with
    | s :: t :: rest => pure (s, String.intercalate " bind checked" (t :: rest))
    | _ => throw (IO.userError s!"unexpected template layout in {templatePath}")
  let mut cases : Array Json := #[]
  let addCase (name source : String) (accepted : Bool) (ops : Nat) : IO Json := do
    IO.FS.writeFile (outputDir / s!"{name}.bnt") source
    let mut fields : List (String × Json) := [
      ("name", toJson name),
      ("accepted", toJson accepted),
      ("lean", toJson "AtScopeLower.lowerArms / AtScopeLower.Run.step / AtScopeLower.Run.enter"),
      ("sourceOperationCeiling", toJson ops)
    ]
    if !accepted then
      let cpSrc := (source.replace "Scope.PathIn[\"{root}/a\"]" "Scope.PathIn")
        |>.replace "bind checked: Result[Scope.PathIn, Scope.ScopeError] <- Scope.checkPathInAt(bases: bases, pattern: \"{root}/a\","
                   "bind checked: Result[Scope.PathIn, Scope.ScopeError] <- Scope.checkPathInAt(bases: bases, pattern: pattern,"
      let cpName := s!"{name}-counterpart.bnt"
      IO.FS.writeFile (outputDir / cpName) cpSrc
      fields := fields ++ [
        ("counterpart", toJson cpName),
        ("code", toJson "E0519"),
        ("mutation", Json.mkObj [
          ("atPattern", toJson "{root}/a"),
          ("replaceTop", Json.mkObj [
            ("based", Json.mkObj [
              ("base", toJson "root"),
              ("pattern", Json.mkObj [("exact", toJson #["a"])])
            ])
          ])
        ])
      ]
    return Json.mkObj fields
  match probe? with
  | some n =>
    cases := cases.push (← addCase "budget-probe" (startStr ++ budgetPadding n ++ " bind checked" ++ tailStr) true (n * 4 + 6))
  | none =>
    cases := cases.push (← addCase "budget-at-limit" (startStr ++ budgetPadding 4094 ++ " bind checked" ++ tailStr) true 16382)
    cases := cases.push (← addCase "budget-past-limit" (startStr ++ budgetPadding 4095 ++ " bind checked" ++ tailStr) false 16384)
    let chunk := "lambda() -> String\n" ++ budgetPadding 4096 ++ " return \"padding\"\n end lambda"
    let trimmedTail := (if tailStr.endsWith "end function\n" then (tailStr.dropEnd "end function\n".length).toString else tailStr).trimAsciiEnd.toString
    let inner := "lambda() -> String\n bind checked" ++ trimmedTail ++ "\n end lambda"
    let mut whole := startStr
    for _ in [:4] do
      whole := whole ++ " bind _ <- invoke(action: " ++ chunk ++ ")\n"
    whole := whole ++ " bind exhausted <- Scope.checkPathInAt(bases: bases, pattern: \"{root}/a\", path: input)\n"
    whole := whole ++ " return invoke(action: " ++ inner ++ ")\nend function\n"
    whole := whole ++ "function invoke(action: function() -> String) -> String\n return action()\nend function\n"
    cases := cases.push (← addCase "budget-whole-inner" whole false 65536)
  writePretty (outputDir / "cases.json") (Json.arr cases)
  let entries ← outputDir.readDir
  let bntFiles := (entries.filter (·.fileName.endsWith ".bnt")).qsort (fun a b => a.fileName < b.fileName)
  let mut artifacts : Array Json := #[]
  for f in bntFiles do
    let (sz, sha) ← hashFile f.path
    artifacts := artifacts.push (Json.mkObj [("file", toJson f.fileName), ("bytes", toJson sz), ("sha256", toJson sha)])
  let artJson := Json.arr artifacts
  writePretty (outputDir / "source-artifacts.json") artJson
  IO.println artJson.compress
  return 0



private def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def cliHasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def cliGetMultiOpt (args : List String) (flag : String) : List String :=
  let rec go : List String → List String
    | k :: v :: rest => if k == flag then v :: go rest else go (v :: rest)
    | _ => []
  go args

private def cliReqAbsOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => toAbsPath (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

private def cliOptAbsOpt (args : List String) (flag : String) : IO (Option System.FilePath) := do
  match cliGetOpt args flag with
  | some p => pure (some (← toAbsPath (System.FilePath.mk p)))
  | none => pure none

private def cliOptNatStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n =>
      if n == 0 then throw (IO.userError s!"{flag} must be >= 1, got '{s}'")
      return n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

private def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

/-- `gen-budget` command entry point. -/
def cliMainGenBudget (args : List String) : IO UInt32 := do
  match args with
  | out :: rest =>
    let roots ← resolveRoots
    let absOut ← toAbsPath (System.FilePath.mk out)
    let probe ← cliOptNatMaybeStrict rest "--probe"
    runGenBudget roots absOut probe
  | [] => throw (IO.userError "gen-budget requires <outputDir>")

end FormalPlan.Generators
