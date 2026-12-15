import Benitoite.Exchange.Range
import Benitoite.Release.Refinement.ProofContract
import Benitoite.Release.Refinement.Types
import Benitoite.Release.Refinement.Syntax

/-! # 篩の有限構文と論理の証明書の交換

項・述語・証明書の構造を JSON に写す。前提とゴールは推論で再計算し、交換した値の証明書を独立に検査する。
-/
namespace Benitoite.Exchange
open Lean Benitoite.Release.Refinement

instance : ToJson Benitoite.Scope.Domain.PathPattern := ⟨encodePathPattern⟩
instance : FromJson Benitoite.Scope.Domain.PathPattern := ⟨decodePathPattern⟩
instance : ToJson Benitoite.Scope.Domain.IPAddr := ⟨encodeIPAddr⟩
instance : FromJson Benitoite.Scope.Domain.IPAddr := ⟨decodeIPAddr⟩
instance : ToJson Benitoite.Scope.Domain.Port := ⟨encodePort⟩
instance : FromJson Benitoite.Scope.Domain.Port := ⟨decodePort⟩

deriving instance ToJson, FromJson for Benitoite.Scope.Domain.HostTarget, Benitoite.Scope.Domain.Endpoint, Benitoite.Scope.Domain.Target
deriving instance ToJson, FromJson for PathBase, PathEnv, «Sort», FieldRef, Measure, Comparison, FloatClass, FloatWidth, TyKind

/-- 絶対範囲は範囲の構文、基準からの範囲は based、secrets はその専用タグで書く。 -/
def encodeRangeExpr : RangeExpr → Json
  | .absolute r => encodeRange r
  | .based b p => Json.mkObj [("based", Json.mkObj [("base", toJson b), ("pattern", encodePathPattern p)])]
  | .secrets => Json.str "secrets"

def decodeRangeExpr (j : Json) : Except String RangeExpr := do
  if j == Json.str "secrets" then return .secrets
  if let .ok b := j.getObjVal? "based" then
    return .based (← b.getObjValAs? PathBase "base") (← decodePathPattern (← b.getObjVal? "pattern"))
  return .absolute (← decodeRangeStrict j)

def decodeRangeExprStrict (j : Json) : Except String RangeExpr := do
  let r ← decodeRangeExpr j
  if encodeRangeExpr r != j then throw "unexpected symbolic range fields"
  return r

instance : ToJson RangeExpr := ⟨encodeRangeExpr⟩
instance : FromJson RangeExpr := ⟨decodeRangeExprStrict⟩

def encodeRefinedIx : RangeIx → Json
  | .fixed r => Json.mkObj [("fixed", encodeRangeExpr r)]
  | .rvar i => Json.mkObj [("rvar", toJson i)]

def decodeRefinedIx (j : Json) : Except String RangeIx := do
  if let .ok r := j.getObjVal? "fixed" then return .fixed (← decodeRangeExprStrict r)
  if let .ok i := j.getObjVal? "rvar" then return .rvar (← fromJson? i)
  throw "unknown symbolic range position"

def decodeRefinedIxStrict (j : Json) : Except String RangeIx := do
  let r ← decodeRefinedIx j
  if encodeRefinedIx r != j then throw "unexpected symbolic range position fields"
  return r

instance : ToJson RangeIx := ⟨encodeRefinedIx⟩
instance : FromJson RangeIx := ⟨decodeRefinedIxStrict⟩
instance : BEq RangeIx := ⟨fun a b => decide (a = b)⟩
deriving instance Repr for RangeIx

def encodeRefinedNameBody (value : String) (ix : RangeIx) : Json :=
  Json.mkObj [("value", toJson value), ("ix", encodeRefinedIx ix)]

def decodeRefinedNameBody (j : Json) : Except String (String × RangeIx) := do
  return (← j.getObjValAs? String "value", ← decodeRefinedIxStrict (← j.getObjVal? "ix"))

def encodeRefinedOpaqueBody (name : String) (ix : RangeIx) : Json :=
  Json.mkObj [("name", toJson name), ("ix", encodeRefinedIx ix)]

def decodeRefinedOpaqueBody (j : Json) : Except String (String × RangeIx) := do
  return (← j.getObjValAs? String "name", ← decodeRefinedIxStrict (← j.getObjVal? "ix"))

instance : ToJson Char := ⟨fun c => toJson c.toNat⟩
instance : FromJson Char := ⟨fun j => do
  let n : Nat ← fromJson? j
  if n ≤ 0x10ffff && !(0xd800 ≤ n && n ≤ 0xdfff) then return Char.ofNat n
  else throw "invalid Unicode scalar in logic term"⟩
instance : ToJson UInt32 := ⟨fun n => toJson n.toNat⟩
instance : FromJson UInt32 := ⟨fun j => do
  let n : Nat ← fromJson? j
  if n < UInt32.size then return UInt32.ofNat n
  else throw "logic float32 bits outside 32-bit range"⟩

instance : ToJson LogicBuiltin := ⟨fun b => nomatch b⟩
instance : FromJson LogicBuiltin := ⟨fun _ => .error "no logic builtin"⟩
deriving instance ToJson, FromJson for SortSlot

/- 消した型は相互の帰納型なので、ToJson・FromJson を導けない。導いた形と同じく、引数を持つ構成子は
`{"名前": {"欄": …}}`、引数の無い構成子は名前の文字列にし、data の型引数の列は配列にする。 -/
mutual
  def erasedTyToJson : ErasedTy → Json
    | .sort s => Json.mkObj [("sort", Json.mkObj [("s", toJson s)])]
    | .data d args => Json.mkObj [("data", Json.mkObj
        [("d", toJson d), ("args", Json.arr (erasedTyListToJson args).toArray)])]
    | .list a => Json.mkObj [("list", Json.mkObj [("a", erasedTyToJson a)])]
    | .map k v => Json.mkObj [("map", Json.mkObj [("k", erasedTyToJson k), ("v", erasedTyToJson v)])]
    | .set a => Json.mkObj [("set", Json.mkObj [("a", erasedTyToJson a)])]
    | .tvar i => Json.mkObj [("tvar", Json.mkObj [("index", toJson i)])]
    | .other => Json.str "other"
  def erasedTyListToJson : ErasedTyList → List Json
    | .nil => []
    | .cons a as => erasedTyToJson a :: erasedTyListToJson as
end

partial def erasedTyFromJson (j : Json) : Except String ErasedTy := do
  if let .ok name := j.getStr? then
    if name == "other" then return .other
    throw s!"unknown erased type {name}"
  if let .ok b := j.getObjVal? "sort" then return .sort (← b.getObjValAs? «Sort» "s")
  if let .ok b := j.getObjVal? "data" then
    let arr ← (← b.getObjVal? "args").getArr?
    let args ← arr.toList.mapM erasedTyFromJson
    return .data (← b.getObjValAs? String "d") (.ofList args)
  if let .ok b := j.getObjVal? "list" then return .list (← erasedTyFromJson (← b.getObjVal? "a"))
  if let .ok b := j.getObjVal? "map" then
    return .map (← erasedTyFromJson (← b.getObjVal? "k")) (← erasedTyFromJson (← b.getObjVal? "v"))
  if let .ok b := j.getObjVal? "set" then return .set (← erasedTyFromJson (← b.getObjVal? "a"))
  if let .ok b := j.getObjVal? "tvar" then return .tvar (← b.getObjValAs? Nat "index")
  throw "unknown erased type"

instance : ToJson ErasedTy := ⟨erasedTyToJson⟩
instance : FromJson ErasedTy := ⟨erasedTyFromJson⟩
instance : ToJson ErasedTyList := ⟨fun as => Json.arr (erasedTyListToJson as).toArray⟩
instance : FromJson ErasedTyList := ⟨fun j => do
  return .ofList ((← (← j.getArr?).toList.mapM erasedTyFromJson))⟩
deriving instance ToJson, FromJson for SymbolSig, SymbolRef
deriving instance ToJson, FromJson for Benitoite.Release.Refinement.Term, Pred

/- 交換の形式の版を上げるまで、data の sort の観測の等号は前の形 `{"dataEq": {"left", "right"}}` で書き、
そう読む。ほかの述語は導いた形のまま。 -/
private def predToJsonLegacy : Pred → Json
  | .obsEq .data a b => Json.mkObj [("dataEq", Json.mkObj [("left", toJson a), ("right", toJson b)])]
  | .and p q => Json.mkObj [("and", Json.mkObj [("left", predToJsonLegacy p), ("right", predToJsonLegacy q)])]
  | .or p q => Json.mkObj [("or", Json.mkObj [("left", predToJsonLegacy p), ("right", predToJsonLegacy q)])]
  | .not p => Json.mkObj [("not", Json.mkObj [("argument", predToJsonLegacy p)])]
  | p => toJson p

private partial def predFromJsonLegacy (j : Json) : Except String Pred := do
  if let .ok b := j.getObjVal? "dataEq" then
    return .obsEq .data (← b.getObjValAs? Benitoite.Release.Refinement.Term "left")
      (← b.getObjValAs? Benitoite.Release.Refinement.Term "right")
  if let .ok b := j.getObjVal? "and" then
    return .and (← predFromJsonLegacy (← b.getObjVal? "left")) (← predFromJsonLegacy (← b.getObjVal? "right"))
  if let .ok b := j.getObjVal? "or" then
    return .or (← predFromJsonLegacy (← b.getObjVal? "left")) (← predFromJsonLegacy (← b.getObjVal? "right"))
  if let .ok b := j.getObjVal? "not" then
    return .not (← predFromJsonLegacy (← b.getObjVal? "argument"))
  if let .ok _ := j.getObjVal? "obsEq" then
    throw "obsEq is not in this exchange version"
  fromJson? j

instance (priority := high) : ToJson Pred := ⟨predToJsonLegacy⟩
instance (priority := high) : FromJson Pred := ⟨predFromJsonLegacy⟩
instance : BEq Benitoite.Release.Refinement.Term := ⟨termEq⟩
instance : BEq Pred := ⟨predEq⟩
instance : Repr Benitoite.Release.Refinement.Term := ⟨fun t _ => Std.Format.text (toJson t).compress⟩
instance : Repr Pred := ⟨fun p _ => Std.Format.text (toJson p).compress⟩

deriving instance ToJson, FromJson for Linear, LinearStep, BuiltinLemma, PreparedLeaf, Refutation,
  EqualityMode, EqProof, StepAccounting.Phase, StepAccounting.Operation,
  StepAccounting.Cleanup, StepAccounting.Action, ExternalId, ComponentId, ExternalFunctionId,
  ExternalMode, ExternalPosition, ExternalPathStep, ExternalUse

/- 交換の証明書の構成子は、実入口が宣言の照合から作る射影の検査情報を持たない。 -/
private inductive WireCertificate where
  | use (index : Nat)
  | leaf (value : PreparedLeaf)
  | substitute (predicate : Pred) (left right : Benitoite.Release.Refinement.Term) (eq : EqProof)
      (proof : WireCertificate) (mode : EqualityMode)
  | consume (next : WireCertificate)
  | cases (left right : WireCertificate)
  | discard (next : WireCertificate)
  | refute (proof : Refutation)
  deriving ToJson, FromJson

private def WireCertificate.toCertificate : WireCertificate → Certificate
  | .use i => .use i
  | .leaf item => .leaf item
  | .substitute p t u eq proof mode => .substitute p t u eq proof.toCertificate mode
  | .consume proof => .consume proof.toCertificate
  | .cases left right => .cases left.toCertificate right.toCertificate
  | .discard proof => .discard proof.toCertificate
  | .refute proof => .refute proof

private def certificateToWire : Certificate → Except String WireCertificate
  | .use i => pure (.use i)
  | .leaf item => pure (.leaf item)
  | .substitute p t u eq proof mode => do return .substitute p t u eq (← certificateToWire proof) mode
  | .consume proof => .consume <$> certificateToWire proof
  | .cases left right => do return .cases (← certificateToWire left) (← certificateToWire right)
  | .discard proof => .discard <$> certificateToWire proof
  | .refute proof => pure (.refute proof)
  | .andGoal .. => throw "internal conjunction certificate cannot be exchanged"
  | .withProjection _ _ _ proof => certificateToWire proof

instance : ToJson Certificate := ⟨fun c => match certificateToWire c with
  | .ok wire => toJson wire
  | .error reason => Json.mkObj [("error", toJson reason)]⟩
instance : FromJson Certificate := ⟨fun json => WireCertificate.toCertificate <$> fromJson? json⟩

/-- 論理の証明書を引く鍵。問い合わせの前提とゴールは交換しない。 -/
structure LogicCertificateEntry where
  path : List Nat
  index : Nat
  certificate : Certificate
  actions : List StepAccounting.Action
  deriving ToJson, FromJson

/-- 同じ鍵を二度書いた入力を拒否し、一意な証明書の表を作る。 -/
def LogicCertificateEntry.validate (entries : List LogicCertificateEntry) : Except String Unit := do
  let keys := entries.map (fun e => (e.path, e.index))
  if keys.eraseDups.length != keys.length then throw "duplicate logic certificate key"

end Benitoite.Exchange
