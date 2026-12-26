import Benitoite.Exchange.StandardBodyBundles.Check
import Benitoite.Exchange.ProofAnswerData

/-! 標準 8 束の再検査と、その固定証明書の再現に使う。
`production` は、固定証明書の追加前に残った本番上限での診断を調べるためのモードである。
-/
open Lean Benitoite.Exchange Benitoite.Exchange.CheckInput
open Benitoite.Exchange.StandardBodyBundles
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

private def targets : String → List (String × Nat)
  | "1" => [("fn:988", 9), ("fn:995", 2), ("fn:996", 1), ("fn:997", 1)]
  | "3" => [("fn:175", 1), ("fn:176", 3), ("fn:177", 1), ("fn:178", 5), ("fn:1199", 1),
      ("fn:1202", 2), ("fn:1203", 1), ("fn:217", 1), ("fn:218", 1)]
  | "4" => [("fn:1164", 1), ("fn:1177", 1), ("fn:1180", 1), ("fn:1181", 1), ("fn:1188", 1)]
  | "6" => [("fn:202", 1), ("fn:1143", 6), ("fn:203", 1)]
  | "7" => [("fn:155", 1)]
  | "8" => [("fn:1189", 1)]
  | _ => []

private def readJson (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def observe (b : Bundle) (m : Material) : Except String (ProofQueries.Report × BuiltinInput) := do
  let ix ← m.index
  let sel ← closure ix (b.rows.map (·.key))
  let input ← selectInput m ix sel.bodies
  let (i, table, ops) ← readMaterial m input
  let functions ← coreEntries m ix coreLinks sel.core
  let prepared ← prepareCanonical i table {group := i.group, name := i.name, functions, impls := []} ops
  let defs := (targets b.name).map Prod.fst
  unless !defs.isEmpty && defs.all prepared.input.defs.contains do
    throw "expected all certificate targets in the prepared bundle"
  let scan ← (CertificateScan.collect {prepared.input with defs, impls := []}
    prepared.materials.program 10).mapError (·.reason)
  let report ← ProofQueries.report scan 10
  unless !report.incomplete && report.errors.isEmpty && !report.rows.isEmpty do
    throw s!"bundle certificate collection incomplete: {report.errors}"
  return (report, table)

private def queries (b : Bundle) (m : Material) (file : String) : IO Unit := do
  let (report, table) ← IO.ofExcept (observe b m)
  let j := Json.mkObj [("deferred", toJson ((targets b.name).map Prod.fst)),
    ("queryRows", toJson (report.rows.map (·.query))),
    ("errors", toJson report.errors), ("incomplete", toJson report.incomplete),
    ("supplementalData", toJson table.supplementalData), ("dataDecls", toJson table.dataDecls)]
  IO.FS.writeFile file j.compress
  IO.println s!"bundle {b.name}: {report.rows.size} queries"

private def replay (b : Bundle) (m : Material) (source output : String) : IO Unit := do
  let (report, _) ← IO.ofExcept (observe b m)
  let rows ← IO.ofExcept ((← readJson source).getObjValAs? (Array Json) "rows")
  unless rows.size == report.rows.size do throw (IO.userError "response count differs from query count")
  let mut fixed : List (String × LogicCertificateEntry) := []
  for (q, row) in report.rows.zip rows do
    for field in ["path", "index", "candidate", "priority"] do
      unless (← IO.ofExcept (q.query.getObjVal? field)) == (← IO.ofExcept (row.getObjVal? field)) do
        throw (IO.userError s!"bundle response {field} differs at {repr q.key}")
    let status ← IO.ofExcept (row.getObjValAs? String "status")
    if status != "proved" then
      let reason ← IO.ofExcept (row.getObjValAs? String "reason")
      unless !reason.isEmpty && (← IO.ofExcept (row.getObjVal? "certificate")) == .null &&
          (← IO.ofExcept (row.getObjValAs? (Array Json) "actions")).isEmpty do
        throw (IO.userError s!"invalid unsuccessful bundle response at {repr q.key}")
    let certificate ← match status, row.getObjVal? "boundedCheck" with
      | "proved", .error _ => pure (some row)
      | "stopped", .ok checked => pure (some checked)
      | "stopped", .error _ | "unproved", .error _ | "unsupported", .error _ => pure none
      | _, _ => throw (IO.userError s!"invalid bundle response status: {status}")
    if let some proved := certificate then
      let actions ← IO.ofExcept (proved.getObjValAs? (List StepAccounting.Action) "actions")
      let value ← IO.ofExcept (proved.getObjValAs? Certificate "certificate")
      unless !actions.isEmpty && actions.length == (← IO.ofExcept
          (proved.getObjValAs? Nat "usedOperations")) do
        throw (IO.userError "bundle trace count differs")
      let checked ← IO.ofExcept ((ProofAnswerData.replay q actions value).mapError
        (fun error => s!"{repr q.key}: {error}"))
      if (← IO.ofExcept (q.query.getObjValAs? Nat "priority")) == 0 then
        let 0 :: pos :: path := checked.path | throw (IO.userError "invalid function certificate position")
        let some (key, _) := (targets b.name)[pos]? | throw (IO.userError "unknown certificate target")
        fixed := fixed ++ [(key, {checked with path})]
  let result ← (targets b.name).mapM fun (key, count) => do
    let entries := (fixed.filter (·.1 == key)).map Prod.snd
    unless entries.length == count do
      throw (IO.userError s!"{key}: expected {count} certificate keys, got {entries.length}")
    IO.ofExcept (LogicCertificateEntry.validate entries)
    return (key, toJson entries)
  IO.FS.writeFile output (Json.mkObj result).compress
  IO.println s!"bundle {b.name}: {fixed.length} fixed certificates rechecked"

private def total (c : Counts) : Nat := c.functions + c.accessors + c.methods + c.implementations

/-- 空リストを除く腕をガードで無効にすると、次の腕には空リストも到達する。 -/
private def guardEmptyCase (d : Definition) : Except String Definition := do
  let .inScope original core := d.scope | throw "expected source body"
  let .last (.returnE result (.matchE ret source (.mk alts none arm :: rest))) := original.body
    | throw "expected unguarded empty-list match"
  let arms := Benitoite.Exchange.Arm.mk alts (some (.literal (.boolean false))) arm :: rest
  let body := Benitoite.Exchange.Block.last (.returnE result (.matchE ret source arms))
  return {d with scope := .inScope {original with body} core}

/-- 採取された `Refinement.check` の両方の型引数を保ち、成立しないレコードを渡す。
型引数は、篩の無い入力の型と、それを基の型とする篩を持つ結果の型である。 -/
private def invalidRangeArgument : Benitoite.Exchange.Expr → Except String Benitoite.Exchange.Expr
  | .elseIf cond yes no => .elseIf cond yes <$> invalidRangeArgument no
  | .ite cond yes (.bind shadow ty (.call callee labels positions [argument]) rest) => do
    let .primName "Refinement.check" [input, .refined base _] _ _ := callee
      | throw "expected a refined result type argument in the exported Refinement.check"
    if let .refined .. := input then
      throw "expected an unrefined input type argument in the exported Refinement.check"
    unless toJson input == toJson base do
      throw "expected the refined result type over the input type"
    let .record name tys [0, 1, 2] [_, _, value] := argument
      | throw "expected all three fields of CheckedInteger"
    let bad := Benitoite.Exchange.Expr.record name tys [0, 1, 2]
      [.literal (.integer 1), .literal (.integer 0), value]
    return .ite cond yes (.bind shadow ty (.call callee labels positions [bad]) rest)
  | _ => throw "expected the exported CheckedInteger call"

private def wrongRangeCheck (d : Definition) : Except String Definition := do
  let .inScope original core := d.scope | throw "expected source body"
  let .last (.returnE result expr) := original.body | throw "expected returned Range expression"
  let body := Benitoite.Exchange.Block.last (.returnE result (← invalidRangeArgument expr))
  return {d with scope := .inScope {original with body} core}

private def checkMutatedBody (b : Bundle) (m : Material) (key : String)
    (mutate : Definition → Except String Definition) : Except String Unit := do
  let ix ← m.index
  let sel ← closure ix (b.rows.map (·.key))
  let raw ← selectInput m ix sel.bodies
  let (i, table, ops) ← readMaterial m raw
  let functions ← coreEntries m ix coreLinks sel.core
  let [target] := i.definitions.filter (·.name.endsWith s!" ({key})")
    | throw s!"expected one body for {key}"
  let bad ← mutate target
  let names ← i.definitions.mapM fun d => do return (d.name, (← splitName d.name).2)
  let definitions := i.definitions.map fun d => if d.name == target.name then bad else d
  let i ← StandardProofs.attach {i with definitions} names true
  let deps : StdlibInput := {group := i.group, name := i.name, functions, impls := []}
  let p ← prepareCanonical i table deps ops
  let some (_, pos) := p.input.defs.zipIdx.find? (·.1 == key)
    | throw s!"missing modified definition after preparation: {key}"
  let some defn := p.materials.program.defs key | throw s!"missing modified body: {key}"
  let q := {p.input with D := p.input.D.withView (p.materials.program.functionViews key)}
  let .error error := CheckDeclarations.checkDef q [0, pos] defn
    | throw s!"modified standard body was accepted: {key}"
  unless error.path.take 3 == [0, pos, 1] && error.reason == "type or certificate check failed" do
    throw s!"unexpected rejection for {key}: {error.path} {error.reason}"

private def checkCertificateContrasts (b : Bundle) (m : Material) : Except String Unit := do
  let ix ← m.index
  let sel ← closure ix (b.rows.map (·.key))
  let raw ← selectInput m ix sel.bodies
  let (i, table, ops) ← readMaterial m raw
  let functions ← coreEntries m ix coreLinks sel.core
  let names ← i.definitions.mapM fun d => do return (d.name, (← splitName d.name).2)
  let i ← StandardProofs.attach i names true
  let p ← prepareCanonical i table {group := i.group, name := i.name, functions, impls := []} ops
  let name := "fn:1199"
  let some (_, position) := p.input.defs.zipIdx.find? (·.1 == name)
    | throw "missing NonEmptyList.fromList in the prepared bundle"
  let some defn := p.materials.program.defs name | throw "missing NonEmptyList.fromList body"
  let [correct] := i.logicCertificates.filter (fun e => e.path.take 2 == [0, position])
    | throw "expected the fixed proof for NonEmptyList.fromList"
  let [other] ← StandardProofs.entries [("fn:175", position)] true
    | throw "expected the fixed proof for List.map"
  let rest := i.logicCertificates.filter (fun e => e.path != correct.path || e.index != correct.index)
  let q := {p.input with D := p.input.D.withView (p.materials.program.functionViews name)}
  let path := [0, position]
  let .ok () := CheckDeclarations.checkDef q path defn | throw "correct fixed proof was rejected"
  for (label, mutated) in [
      ("other body", {correct with certificate := other.certificate, actions := other.actions}),
      ("shifted position", {correct with path := [0, position + 1] ++ correct.path.drop 2})] do
    let q := {q with logicCertificates := certificateTable (mutated :: rest)}
    let .error error := CheckDeclarations.checkDef q path defn
      | throw s!"fixed proof contrast accepted: {label}"
    unless error.path.take 3 == path ++ [1] && error.reason == "type or certificate check failed" do
      throw s!"unexpected fixed proof rejection for {label}: {error.path} {error.reason}"

def main (args : List String) : IO Unit := do
  let mode :: n :: input :: builtins :: operators :: rest := args
    | throw (IO.userError "expected mode, bundle, input, builtins and operators")
  let some b := bundles.find? (·.name == n) | throw (IO.userError "unknown bundle")
  let m ← load input builtins operators
  match mode, rest with
  | "queries", [file] => queries b m file
  | "replay", [source, output] => replay b m source output
  | "check", [] =>
    let summary ← IO.ofExcept (check b m)
    unless summary.agrees b do throw (IO.userError s!"bundle {n} counts differ")
    if n == "3" then
      IO.ofExcept (checkCertificateContrasts b m)
      IO.println "fixed certificates: another body's proof and a shifted position rejected"
    IO.println s!"bundle {n}: realized={total summary.realized} accepted={total summary.accepted} deferred={summary.rejected.length} agrees=true"
  | "production", [] =>
    let earlier := ["fn:1203", "fn:1180", "fn:1181", "fn:202", "fn:1143", "fn:1189"]
    let keys := ((targets n).map Prod.fst).filter (!earlier.contains ·)
    unless !keys.isEmpty do throw (IO.userError s!"bundle {n} has no close-b target")
    for (name, error) in (← IO.ofExcept (productionResults b m keys)) do
      IO.println s!"{name}: {repr error}"
  | "list-contrast", [] =>
    unless n == "3" do throw (IO.userError "list contrast requires bundle 3")
    IO.ofExcept (checkMutatedBody b m "fn:1199" guardEmptyCase)
    IO.println "NonEmptyList.fromList: guarded empty-list arm rejected"
  | "refinement-contrast", [] =>
    unless n == "4" do throw (IO.userError "Refinement.check contrast requires bundle 4")
    IO.ofExcept (checkMutatedBody b m "fn:1164" wrongRangeCheck)
    IO.println "Range.checkInteger: invalid record argument to Refinement.check rejected"
  | _, _ => throw (IO.userError "invalid mode or arguments")
