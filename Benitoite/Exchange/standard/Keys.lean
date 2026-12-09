import Benitoite.Exchange.CheckInput

open Lean Benitoite.Exchange Benitoite.Release.Refinement

def main (args : List String) : IO Unit := do
  let [capturePath] := args | throw (IO.userError "usage: StandardKeys <catalog-capture.json>")
  let capture ← IO.ofExcept (Json.parse (← IO.FS.readFile capturePath))
  let table ← IO.ofExcept (capture.getObjVal? "table")
  let prims ← IO.ofExcept (table.getObjValAs? (List BuiltinEntry) "prims")
  let effects ← IO.ofExcept (table.getObjValAs? (List EffectEntry) "effects")
  let dataRows := StandardStatic.dataRows.map fun (row : String × StandardStatic.DataRow) =>
    let (key, d) := row
    Json.mkObj [
    ("key", toJson key), ("source", toJson d.declaration),
    ("constructors", toJson (d.constructors.map Prod.fst)),
    ("accessors", toJson (d.constructors.flatMap (fun (c : String × StandardStatic.ConstructorRow) => c.2.accessors)))]
  IO.println (Json.mkObj [
    ("data", toJson dataRows), ("coreNames", toJson (StandardModel.Body.all.map (·.key))),
    ("primitives", toJson (prims.map fun p => (p.name, CanonicalNames.primitiveName p.name))),
    ("effects", toJson (effects.map fun e => (e.name, CanonicalNames.effectName e.name))),
    ("outside", toJson StandardModel.outsideNames)]).compress
