import Benitoite.Exchange.CanonicalNames
import Benitoite.Exchange.StandardSource
import Benitoite.Exchange.StandardBodyBundles.CatalogKeys
import Benitoite.Exchange.StandardBodyBundles.Inventory

/-! 束で受理した本体を、交換と同じ標準カタログの正規鍵で選ぶ。
核の本体を持つ依存にはその核の署名を使い、追加する表層の本体はプログラムとともに検査する。 -/
namespace Benitoite.Exchange.StandardBodies
open Lean StandardBodyBundles

private structure CatalogBody where
  key : String
  scope : Json
  deriving FromJson

structure ImplementationKey where
  key : String
  cls : String
  methods : List (String × String)
  supers : List (String × String)
  deriving FromJson

private structure Index where
  bodies : List (String × (CatalogBody × Bool))
  implementations : List ImplementationKey
  signatures : List ImplEntry
  classes : List ClassEntry
  records : List RecordEntry

private def rowKind (key : String) (scope : Json) : Except String Kind := do
  if (scope.getObjVal? "accessor").isOk then return .accessor
  let surface ← (← scope.getObjVal? "inScope").getObjVal? "surface"
  let impl ← surface.getObjValAs? (Option String) "implementation"
  let method ← surface.getObjValAs? (Option String) "method"
  match impl, method with
  | none, none => return .function
  | some _, some _ => return .method
  | some owner, none =>
    unless key == owner do throw s!"standard implementation key mismatch: {key}"
    return .implementation
  | none, some _ => throw s!"standard method has no owner: {key}"

private def index : Except String Index := do
  let j ← Json.parse V19.standardCatalogText
  let rows ← j.getObjValAs? (List CatalogBody) "definitions"
  let keys := rows.map (·.key)
  unless keys.eraseDups == keys && captureKeys.eraseDups == captureKeys &&
      rows.length == captureKeys.length do
    throw "standard catalog and bundle capture keys disagree"
  let assignments := bundles.flatMap fun b =>
    b.rows.map fun r => (r.key, (r.kind, !b.deferred.contains r.key))
  unless (assignments.map Prod.fst).eraseDups == assignments.map Prod.fst do
    throw "duplicate standard bundle capture key"
  let mut bodies := []
  for (localKey, body) in captureKeys.zip rows do
    if (body.scope.getObjVal? "outOfScope").isOk then
      unless (assignments.lookup localKey).isNone do
        throw s!"out-of-scope standard definition in a bundle: {body.key}"
    else
      let some (kind, accepted) := assignments.lookup localKey
        | throw s!"standard definition is absent from the bundles: {body.key}"
      unless (← rowKind body.key body.scope) == kind do
        throw s!"standard bundle kind disagrees with the catalog: {body.key}"
      bodies := (body.key, (body, accepted)) :: bodies
  unless bodies.length == assignments.length do throw "missing standard bundle capture key"
  return ⟨bodies.reverse, ← j.getObjValAs? _ "implementations", ← j.getObjValAs? _ "implSignatures",
    ← j.getObjValAs? _ "classes", ← j.getObjValAs? _ "records"⟩

private def body (rows : Index) (key : String) (requireAccepted : Bool) : Except String CatalogBody := do
  let some (row, accepted) := rows.bodies.lookup key
    | throw s!"unknown standard body key: {key}"
  if requireAccepted && !accepted then throw s!"standard body awaits a certificate: {key}"
  return row

private def surface (row : CatalogBody) : Except String SurfaceDef :=
  (row.scope.getObjVal? "inScope").bind (·.getObjValAs? SurfaceDef "surface")

private def function (rows : Index) (key : String) (requireAccepted : Bool) : Except String SurfaceDef := do
  unless (rows.bodies.lookup key).isSome do throw s!"unknown standard function body key: {key}"
  let result ← surface (← body rows key requireAccepted)
  unless result.implementation.isNone && result.method.isNone do
    throw s!"standard function key denotes an implementation member: {key}"
  return result

/-- 標準関数の新しい束縛を、束で受理した表層の本体から引く。 -/
def functionBody (key : String) : Except String SurfaceDef :=
  index >>= fun rows => function rows key true

private def implementation (rows : Index) (key : String) : Except String ImplementationKey := do
  let [entry] := rows.implementations.filter (·.key == key)
    | throw s!"unknown standard implementation body key: {key}"
  let owner ← surface (← body rows key true)
  unless owner.implementation == some key && owner.method.isNone &&
      owner.supers.map Prod.fst == entry.supers.map Prod.fst do
    throw s!"standard implementation owner or super order mismatch: {key}"
  for (name, member) in entry.methods do
    let m ← surface (← body rows member true)
    unless m.implementation == some key && m.method == some name do
      throw s!"standard method owner mismatch: {member}"
  return entry

/-- 所有者と全メンバーが束で受理された実装の鍵。 -/
def implementationKeys (key : String) : Except String ImplementationKey :=
  index >>= fun rows => implementation rows key

private inductive Reference where
  | function (key : String)
  | implementation (key : String)
  deriving BEq

/-- 表層と核にある関数と辞書の参照を集める。型・表層の辞書・核の辞書は同じ `dict` 欄名を使い、
`name` を持つ核の構成子と、`impl` を持つ表層の構成子が実装を指す。 -/
private partial def references : Json → Except String (List Reference)
  | .arr xs => return (← xs.toList.flatMapM references)
  | .obj fields => fields.toArray.toList.flatMapM fun (tag, value) => do
    let nested ← references value
    if ["funName", "funDicts", "fnRef"].contains tag then
      return .function (← value.getObjValAs? String "name") :: nested
    if tag == "impl" || (tag == "dict" && (value.getObjVal? "name").isOk) then
      return .implementation (← value.getObjValAs? String "name") :: nested
    return nested
  | _ => pure []

structure Selection where
  definitions : List Definition := []
  core : List (String × SurfaceDef) := []
  accessors : List (String × (String × Nat)) := []
  impls : List ImplEntry := []
  classes : List ClassEntry := []
  records : List RecordEntry := []

private partial def explicitIntegerAdd : Json → Except String Json
  | .arr values => return .arr (← values.mapM explicitIntegerAdd)
  | .obj fields => do
    let value := Json.obj fields
    if let .ok binary := value.getObjVal? "binary" then
      let op ← binary.getObjValAs? String "op"
      let operand ← binary.getObjVal? "operand"
      if op == "add" && operand == toJson (Ty.base "Integer") then
        let lhs ← explicitIntegerAdd (← binary.getObjVal? "lhs")
        let rhs ← explicitIntegerAdd (← binary.getObjVal? "rhs")
        return toJson (Expr.call (.primName "%Integer.add.refined" [] [] []) [some "left", some "right"]
          [0, 1] [← fromJson? lhs, ← fromJson? rhs])
    return Json.mkObj (← fields.toArray.toList.mapM fun (name, child) => do
      return (name, ← explicitIntegerAdd child))
  | value => pure value

/-- カタログから選んだ本体の整数加算を、同じ応答を持つ精密な組込みへの呼出しとして読む。
演算子の表は呼出し元のプログラムと共用する。 -/
def prepareScope (scope : Json) : Except String Json := do
  if let .ok inScope := scope.getObjVal? "inScope" then
    let surface ← inScope.getObjVal? "surface"
    let body ← explicitIntegerAdd (← surface.getObjVal? "body")
    return scope.setObjVal! "inScope" (inScope.setObjVal! "surface" (surface.setObjVal! "body" body))
  return scope

private def definition (row : CatalogBody) : Except String Definition := do
  let scope ← fromJson? (CanonicalNames.json {} (← prepareScope row.scope))
  return { name := row.key, scope }

private def collect (rows : Index) (existingImpls : List String) (pending : List Reference) :
    Except String Selection := do
  let mut pending := pending
  let mut seen : List Reference := []
  let mut result : Selection := {}
  -- 次の波は、各定義または実装を初めて訪れたときにだけ生じる。
  for _ in List.range (rows.bodies.length + 1) do
    let current := pending.eraseDups.filter fun r => !seen.contains r
    if current.isEmpty then return result
    seen := seen ++ current
    pending := []
    for ref in current do
      match ref with
      | .function key =>
        let row ← body rows key false
        if (row.scope.getObjVal? "accessor").isOk then
          let d ← definition (← body rows key true)
          let .accessor name ctor field _ _ := d.scope
            | throw s!"invalid standard accessor: {key}"
          unless key == name do throw s!"standard accessor key mismatch: {key}"
          result := { result with accessors := result.accessors ++ [(key, (ctor, field))] }
        else if (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup key).isSome then
          result := { result with core := result.core ++ [(key, ← function rows key false)] }
        else
          let row ← body rows key true
          let d ← definition row
          match d.scope with
          | .inScope s _ =>
            unless s.implementation.isNone && s.method.isNone do
              throw s!"standard function key denotes an implementation member: {key}"
            result := { result with definitions := result.definitions ++ [d] }
            pending := pending ++ (← references row.scope)
          | .accessor .. => throw s!"invalid standard accessor scope: {key}"
          | .outOfScope _ => throw s!"out-of-scope standard function body: {key}"
      | .implementation key =>
        if !existingImpls.contains key then
          let impl ← implementation rows key
          let [signature] := rows.signatures.filter (·.name == key)
            | throw s!"missing standard implementation signature: {key}"
          let [cls] := rows.classes.filter (·.name == impl.cls)
            | throw s!"missing standard class: {impl.cls}"
          unless signature.cls == cls.name && cls.methods.map (·.name) == impl.methods.map Prod.fst &&
              cls.supers == impl.supers.map Prod.fst do
            throw s!"standard implementation signature or class members disagree: {key}"
          let members ← (key :: impl.methods.map Prod.snd).mapM (fun member => body rows member true)
          let definitions ← members.mapM definition
          let signature ← fromJson? (CanonicalNames.json {} (toJson signature))
          let cls ← fromJson? (CanonicalNames.json {} (toJson cls))
          result := { result with
            definitions := result.definitions ++ definitions
            impls := result.impls ++ [signature]
            classes := result.classes ++ [cls] }
          pending := pending ++ (← members.flatMapM fun member => references member.scope)
  throw "standard body dependency closure did not reach a fixed point"

/-- 選んだ束の本体と実装、およびそこから参照する全ての宣言を引く。 -/
def select (functions impls existingImpls : List String) : Except String Selection := do
  if functions.isEmpty && impls.isEmpty then return {}
  let rows ← index
  let selection ← collect rows existingImpls (functions.map .function ++ impls.map .implementation)
  return {selection with records := rows.records}

end Benitoite.Exchange.StandardBodies
