import Benitoite.Exchange.StandardCatalog
import Benitoite.Release.Refinement.Surface.CertificateScan
import Benitoite.Release.Refinement.Surface.PredicateGeneratedNames

open Lean Benitoite.Exchange Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

local macro "splitAccessors%" : term =>
  return mkIdent (Name.num (`_private ++ `Benitoite.Exchange.CheckInput) 0 ++
    `Benitoite.Exchange.CheckInput.splitStandardAccessors)

private def expectError {α : Type} (result : Except String α) (expected : String) : IO Unit :=
  match result with
  | .error actual =>
    if actual == expected then IO.println actual
    else throw (IO.userError s!"expected {expected}, got {actual}")
  | .ok _ => throw (IO.userError s!"expected rejection: {expected}")

private def expectAddition (input : String) (names expected : List String) : IO Unit := do
  let actual := names.filter (fun name => name == "%Integer.add" || name == "%Integer.add.refined")
  unless actual == expected do
    throw (IO.userError s!"{input}: expected Integer addition {expected}, got {actual}")
  IO.println s!"{input}: Integer addition {actual}"

def main : IO Unit := do
  let read := fun name => do
    let text ← IO.FS.readFile s!"tests/named-exchange/{name}.json"
    IO.ofExcept (Json.parse text)
  let doc ← V19.loadStandardDocument
  let (_, rows) ← IO.ofExcept (doc.readInputs (← read "corpus") (← read "builtins") (← read "stdlib"))
  let some (input, builtin, refs) := rows.find? (fun (input, _, _) =>
    input.group == "golden" && input.name == "independent-named")
    | throw (IO.userError "missing golden/independent-named")
  let owner := "Benitoite.Range.CheckedInteger"
  let key := owner ++ ".minimum"
  -- 交換の標準参照は欄番号を持たない。標準の表を引いた直後の照合に、同じ型の別の欄を渡す。
  expectError (splitAccessors% [] [(key, (owner, 1))])
    s!"standard accessor binding disagrees with its body: {key}"
  -- 固定入力の choose (fn:1) は利用者の通常定義である。
  expectError (normalizeV19 doc.catalog input { refs with standardRefs := [.mk .accessor ("fn:1", key)] })
    "input declaration overlaps standard key: fn:1"
  let normalize := fun bodyKey => do
    let refs := { refs with functions := [⟨"fn:901", bodyKey⟩] }
    let input ← normalizeV19 doc.catalog input refs
    doc.materialize builtin refs input
  let certified := "Benitoite.Scope.checkEndpoint"
  let (rangeInput, rangeBuiltins, rangeStdlib) ← IO.ofExcept (normalize certified)
  let prepareRange := fun i => prepareCanonical i rangeBuiltins rangeStdlib doc.operators
  let range ← IO.ofExcept (prepareRange rangeInput)
  let key := certified
  let some (_, position) := range.input.defs.zipIdx.find? (·.1 == key)
    | throw (IO.userError s!"standard function missing from prepared closure: {key}")
  let entries ← IO.ofExcept (StandardProofs.entries [(key, position)])
  let first :: _ := entries | throw (IO.userError "expected a fixed proof key in the Range closure")
  expectError (prepareRange {rangeInput with logicCertificates := [first]})
    "duplicate logic certificate key"
  let catalog ← IO.ofExcept (Json.parse V19.standardCatalogText)
  let records ← IO.ofExcept (catalog.getObjValAs? (List RecordEntry) "records")
  let record :: _ := records | throw (IO.userError "expected Range records in the standard catalog")
  expectError (prepareRange {rangeInput with records := rangeInput.records ++ [record]})
    "duplicate record declaration when importing standard bodies"
  let inherited := CertificateScan.withInheritedLimit range.input 40960
  let (compared, _) := CertificateScan.comparisonInput inherited range.materials.program 10
  unless range.input.functionSteps key == 40960 && compared.functionSteps key == 40960 &&
      compared.functionSteps "fn:1" == 409600 && compared.proofSteps == 409600 do
    throw (IO.userError "standard or user comparison limit differs")
  IO.println "closure proof limits: standard=40960 user=409600"
  let (propertyInput, propertyBuiltins, propertyStdlib) ← IO.ofExcept (normalize "Benitoite.Test.Property.listOfLength")
  let property ← IO.ofExcept (prepareCanonical propertyInput propertyBuiltins propertyStdlib doc.operators)
  let helper := "stdlib:Benitoite.Test.Property.listOfLengthFrom"
  let standard := {property.input with defs := [helper], impls := []}
  let users := {property.input with
    defs := property.input.defs.filter (!property.input.fixedProofFunctions.contains ·), impls := []}
  let addition : Surface.Block :=
    .last (.binary .add (.base .integer) (.literal (.integer ⟨1, by decide⟩)) (.literal (.integer ⟨2, by decide⟩)))
  let sourceNames op := PredicateGeneratedNames.compNames (desugarBlock op .tail addition)
  expectAddition "exchange operator table, 1 + 2" (sourceNames (makeOpPrim [] doc.operators)) ["%Integer.add"]
  expectAddition "canonical user body, 1 + 2" (sourceNames property.input.opPrim) ["%Integer.add.refined"]
  expectAddition "standard listOfLengthFrom, k + 1"
    (PredicateGeneratedNames.sourceNames standard property.materials.program) ["%Integer.add.refined"]
  expectAddition "unchanged independent-named definitions"
    (PredicateGeneratedNames.sourceNames users property.materials.program) []
  let bundled := "Benitoite.Option.map"
  let (input, b, s) ← IO.ofExcept (normalize bundled)
  expectError (prepare input b s doc.operators) s!"unknown standard function body key: {bundled}"
