import SurfaceCheck.Batch

open Lean Benitoite.Exchange Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement.Surface

private def check (prepared : Prepared) (corrupted : Bool) : IO Unit := do
  let name := "Benitoite.Test.Property.integer"
  let q := prepared.input
  let some (_, position) := q.defs.zipIdx.find? (·.1 == name)
    | throw (IO.userError "expected the standard Property.integer body")
  let path := [0, position, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]
  unless q.fixedProofFunctions.contains name && (q.logicCertificates path 0).isSome do
    throw (IO.userError "expected the fixed proof at the Property.integer query")
  let input := {q with logicCertificates := fun p i =>
    if corrupted && p == path && i == 0 then some ⟨.use 100000, []⟩
    else q.logicCertificates p i}
  let (verdict, scan) := CertificateScan.observe input prepared.accept prepared.materials.program 10
  let scan ← IO.ofExcept (scan.mapError (·.reason))
  let report ← IO.ofExcept (ProofQueries.report scan 10)
  let observations ← report.observations.filterM fun row => do
    let query ← IO.ofExcept (row.getObjVal? "query")
    let p ← IO.ofExcept (query.getObjValAs? (List Nat) "path")
    let i ← IO.ofExcept (query.getObjValAs? Nat "index")
    let priority ← IO.ofExcept (query.getObjValAs? Nat "priority")
    pure (p == path && i == 0 && priority == 0)
  let #[observation] := observations
    | throw (IO.userError "expected one original Property.integer observation")
  let status ← IO.ofExcept (observation.getObjValAs? String "status")
  let expected := if corrupted then "rejectedCertificate" else "undetermined"
  let unused ← report.observations.filterM fun row => do
    let status ← IO.ofExcept (row.getObjValAs? String "status")
    pure (status == "unused")
  let summary :=
    s!"corrupted={corrupted}, status={status}, incomplete={report.incomplete}, integrityError={report.integrityError}, strict={verdict.isOk}, queries={report.rows.size}, unusedBranchFacts={unused.size}"
  unless status == expected && report.incomplete == corrupted && report.integrityError == corrupted &&
      verdict.isOk != corrupted && (corrupted || (report.rows.isEmpty && unused.size == 38)) do
    throw (IO.userError s!"fixed Property.integer proof: {summary}")
  for row in unused do
    let reason ← IO.ofExcept (row.getObjValAs? String "reason")
    let obligation ← IO.ofExcept (row.getObjValAs? String "obligation")
    unless reason == "branch fact not assumed in checked replay" && obligation == "branchFact" do
      throw (IO.userError "expected an unused branch fact from a checked replay")
  IO.println s!"fixed Property.integer proof: {summary}"

def main (args : List String) : IO Unit := do
  let [corpus, builtins, stdlib] := args | throw (IO.userError "expected the three generated-record-property documents")
  let catalog ← V19.loadStandardDocument
  let (_, rows) ← IO.ofExcept <| catalog.readInputs (← SurfaceCheck.Batch.readJson corpus)
    (← SurfaceCheck.Batch.readJson builtins) (← SurfaceCheck.Batch.readJson stdlib)
  let [(input, b, s)] := rows | throw (IO.userError "expected one generated-record-property input")
  unless input.group == "golden" && input.name == "generated-record-property" do
    throw (IO.userError "expected golden/generated-record-property")
  let (input, b, s) ← IO.ofExcept (catalog.materialize b s (← IO.ofExcept (normalizeV19 catalog.catalog input s)))
  let prepared ← IO.ofExcept (prepareWithProofSteps input b s catalog.operators 100000)
  check prepared false
  check prepared true
