import Benitoite.Exchange.Syntax
import Benitoite.Exchange.StandardDigest

/-! 標準の本体で使う固定証明書。照会の位置は関数の本体を起点とする。
表の `catalogSha256` は標準の目録の digest と照合する。 -/
namespace Benitoite.Exchange.StandardProofs
open Lean Benitoite.Release.Refinement

/-- 標準の本体を検査する上限。利用者の関数の上限は入力から得る。 -/
def limit : Nat := 40960

private structure Entry where
  path : List Nat
  index : Nat
  certificate : Certificate
  actions : List (Nat × Nat)
  deriving FromJson

private structure Body where
  name : String
  capture : String
  entries : List Entry
  deriving FromJson

private structure Archive where
  catalogSha256 : String
  actions : Array StepAccounting.Action
  bodies : List Body
  deriving FromJson

private def archive : Except String Archive := do
  let parsed ← Json.parse (include_str "standard/bundle-certificates.json")
  let archive ← fromJson? parsed
  unless archive.catalogSha256 == V19.standardCatalogDigest do
    throw "fixed standard certificate catalog digest differs"
  unless (archive.bodies.map (·.name)).Nodup && (archive.bodies.map (·.capture)).Nodup do
    throw "duplicate fixed standard certificate body"
  return archive

private def expand (archive : Archive) (position : List Nat) (entry : Entry) :
    Except String LogicCertificateEntry := do
  let ops := entry.actions.foldl (fun n (_, count) => n + count) 0
  unless ops ≤ limit do throw "fixed standard certificate trace exceeds the bundle limit"
  let actions ← entry.actions.flatMapM fun (code, count) => do
    let some action := archive.actions[code]? | throw "invalid fixed standard certificate operation"
    unless 0 < count do throw "empty fixed standard certificate operation run"
    return List.replicate count action
  return ⟨position ++ entry.path, entry.index, entry.certificate, actions⟩

/-- 指定した標準本体に固定証明書がある場合は、準備後の定義の位置へ写す。 -/
def entries (bodies : List (String × Nat)) (capture : Bool := false) :
    Except String (List LogicCertificateEntry) := do
  if bodies.isEmpty then return []
  let archive ← archive
  let entries ← bodies.flatMapM fun (name, pos) => do
    match archive.bodies.find? (fun row => (if capture then row.capture else row.name) == name) with
    | none => pure []
    | some row => row.entries.mapM (expand archive [0, pos])
  LogicCertificateEntry.validate entries
  return entries

/-- 準備に入る定義の順から、指定された標準本体の証明書だけを写す。
位置の衝突と、ソースで指定した上限の置換は拒否する。 -/
def attach (input : Input) (names : List (String × String)) (capture : Bool := false)
    (steps : Nat := limit) : Except String Input := do
  let ordinary := (input.definitions.filter fun d => match d.scope with
    | .inScope source _ => source.implementation.isNone
    | _ => false).map (·.name)
  let positions := ordinary.zipIdx
  let selected := positions.filterMap fun (name, pos) => (names.lookup name).map (·, pos)
  let fixed ← entries selected capture
  let definitions ← input.definitions.mapM fun d => do
    match d.scope with
    | .inScope source core =>
      if source.implementation.isNone && (names.lookup d.name).isSome then
        unless source.header.proofSteps.isNone do
          throw s!"standard body has a source proof step limit: {d.name}"
        let header := {source.header with proofSteps := some steps}
        return {d with scope := .inScope {source with header} core}
      else return d
    | _ => return d
  let logicCertificates := input.logicCertificates ++ fixed
  LogicCertificateEntry.validate logicCertificates
  return {input with definitions, logicCertificates}

end Benitoite.Exchange.StandardProofs
