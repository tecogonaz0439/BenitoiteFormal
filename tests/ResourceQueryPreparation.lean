import Benitoite.Exchange.CheckInput

open Lean Benitoite.Exchange Benitoite.Exchange.CheckInput

private def input : Input :=
  { group := "catalog", name := "resource-query", excluded := [], dataTypes := [], definitions := [],
    constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
    scopeAcceptance := .null, issuerEffects := [], handlerObservations := [] }

private def builtins : BuiltinInput :=
  { group := input.group, name := input.name, prims := [], effects := [], resources := [],
    dataDecls := [], summaries := [], statePure := [], supplementalData := [],
    supplementalPrims := [], effKinds := [], valKinds := [], admitsR := [], valContents := [] }

private def stdlib : StdlibInput :=
  { group := input.group, name := input.name, functions := [], impls := [] }

local macro "prepareWithCatalog%" catalog:term:max : term => do
  let prepare := mkIdent (Name.num (`_private ++ `Benitoite.Exchange.CheckInput) 0 ++
    `Benitoite.Exchange.CheckInput.prepareCheckedParts)
  `($prepare true input builtins stdlib [] (catalogText := $catalog))

/-- 各対照では、実カタログの照会の一行だけを変更する。 -/
private def changeQuery (catalog : Json) (name : String)
    (change : Json → Except String (List Json)) : Except String String := do
  let rows ← catalog.getObjValAs? (List Json) "primitives"
  let named ← rows.mapM fun row => do return (← row.getObjValAs? String "name", row)
  let [(_, row)] := named.filter (·.1 == name) | throw s!"expected one resource query: {name}"
  let changed ← change row
  let rows := named.flatMap fun (key, original) => if key == name then changed else [original]
  return (catalog.setObjVal! "primitives" (toJson rows)).compress

private def withResult (result : Ty) (row : Json) : Except String (List Json) :=
  .ok [row.setObjVal! "ret" (toJson result)]

private def withSecondArgument (row : Json) : Except String (List Json) := do
  let [name] ← row.getObjValAs? (List String) "names" | throw "expected one argument name"
  let [param] ← row.getObjValAs? (List Json) "params" | throw "expected one argument type"
  return [(row.setObjVal! "names" (toJson [name, "second"])).setObjVal! "params" (toJson [param, param])]

private def expectError (label expected : String) (result : Except String α) : IO Unit :=
  match result with
  | .error actual => do
    unless actual == expected do throw (IO.userError s!"{label}: expected {expected}, got {actual}")
    IO.println s!"{label}: {actual}"
  | .ok _ => throw (IO.userError s!"{label}: expected rejection: {expected}")

private def expectRejection (label : String) (catalog : Json) (name expected : String)
    (change : Json → Except String (List Json)) : IO Unit := do
  let changed ← IO.ofExcept (changeQuery catalog name change)
  expectError label expected (prepareWithCatalog% changed)

def main : IO Unit := do
  let prepared ← IO.ofExcept (prepareCanonical input builtins stdlib [])
  IO.println "catalog resource queries: accepted"
  let catalog ← IO.ofExcept (Json.parse V19.standardCatalogText)
  for name in ["Network.Http.requestOf", "Http.listenerPort"] do
    expectRejection "Unit result" catalog name s!"incorrect resource query result: {name}"
      (withResult (.base "Unit"))
  expectRejection "different data result" catalog "Network.Http.requestOf"
    "incorrect resource query result: Network.Http.requestOf" (withResult (.data "Benitoite.Log.Record" []))
  expectRejection "second argument" catalog "Http.listenerPort"
    "incorrect resource query argument: Http.listenerPort" withSecondArgument
  expectRejection "missing row" catalog "Http.listenerPort"
    "range rule without standard signature: Http.listenerPort" (fun _ => .ok [])
  let lookupWithoutPort name := if name == "Http.listenerPort" then none else prepared.input.B.sig name
  expectError "missing query signature" "missing catalog signature: Http.listenerPort"
    (CompletionAgreement.checkResourceQueryShapes lookupWithoutPort)
