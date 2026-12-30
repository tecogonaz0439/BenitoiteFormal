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

instance : ToJson LogicBuiltin := ⟨fun
  | .intDiv => Json.str "intDiv"
  | .intMod => Json.str "intMod"
  | .listAt => Json.str "listAt"
  | .listSlice => Json.str "listSlice"
  | .regexMatch => Json.str "regexMatch"
  | .regexPattern => Json.str "regexPattern"
  | .dataSize => Json.str "dataSize"
  -- 観測を持たない欄の射影は交換に出さない。書き出しは名前を持つ対象にし、読み手は文字列でない
  -- 組込みの名前として断る（`FromJson`）。
  | .fieldProj d c k => Json.mkObj [("fieldProj", Json.mkObj
      [("owner", toJson d), ("constructor", toJson c), ("position", toJson k)])]⟩
instance : FromJson LogicBuiltin := ⟨fun j => do
  match ← j.getStr? with
  | "intDiv" => pure .intDiv
  | "intMod" => pure .intMod
  | "listAt" => pure .listAt
  | "listSlice" => pure .listSlice
  | "regexMatch" => pure .regexMatch
  | "regexPattern" => pure .regexPattern
  | "dataSize" => pure .dataSize
  | name => throw s!"unknown logic builtin {name}"⟩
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

/- 消した型の読者は、入れ子の深さだけを燃料にして構造の再帰にする（入れ子の JSON の
圧縮した長さは深さより短くならないので、その長さを初めの燃料にする）。 -/
def erasedTyFromJsonAux : Nat → Json → Except String ErasedTy
  | 0, _ => throw "unknown erased type"
  | fuel + 1, j => do
      if let .ok name := j.getStr? then
        if name == "other" then return .other
        throw s!"unknown erased type {name}"
      if let .ok b := j.getObjVal? "sort" then return .sort (← b.getObjValAs? «Sort» "s")
      if let .ok b := j.getObjVal? "data" then
        let arr ← (← b.getObjVal? "args").getArr?
        let args ← arr.toList.mapM (erasedTyFromJsonAux fuel)
        return .data (← b.getObjValAs? String "d") (.ofList args)
      if let .ok b := j.getObjVal? "list" then
        return .list (← erasedTyFromJsonAux fuel (← b.getObjVal? "a"))
      if let .ok b := j.getObjVal? "map" then
        return .map (← erasedTyFromJsonAux fuel (← b.getObjVal? "k"))
          (← erasedTyFromJsonAux fuel (← b.getObjVal? "v"))
      if let .ok b := j.getObjVal? "set" then
        return .set (← erasedTyFromJsonAux fuel (← b.getObjVal? "a"))
      if let .ok b := j.getObjVal? "tvar" then return .tvar (← b.getObjValAs? Nat "index")
      throw "unknown erased type"

def erasedTyFromJson (j : Json) : Except String ErasedTy :=
  erasedTyFromJsonAux j.compress.length j

instance : ToJson ErasedTy := ⟨erasedTyToJson⟩
instance : FromJson ErasedTy := ⟨erasedTyFromJson⟩
instance : ToJson ErasedTyList := ⟨fun as => Json.arr (erasedTyListToJson as).toArray⟩
instance : FromJson ErasedTyList := ⟨fun j => do
  return .ofList ((← (← j.getArr?).toList.mapM erasedTyFromJson))⟩
/-- 交換の署名の、型引数の列を除く三つの欄。 -/
structure SymbolSigFields where
  arguments : List SortSlot
  result : SortSlot
  resultData : Option (Benitoite.Release.DataName × ErasedTyList)
  deriving ToJson, FromJson

/-- 署名の JSON。型引数の列（`typeArgs`）が空なら欄を出さず、三つの欄だけの形にする。空でないときだけ欄を足す。 -/
def symbolSigToJson (sig : SymbolSig) : Json :=
  let fields := toJson ({ arguments := sig.arguments, result := sig.result, resultData := sig.resultData } : SymbolSigFields)
  if sig.typeArgs.isEmpty then fields else fields.setObjVal! "typeArgs" (toJson sig.typeArgs)

/-- 署名を JSON から読む。欄 `typeArgs` が無ければ型引数の列は空である。 -/
def symbolSigFromJson (j : Json) : Except String SymbolSig := do
  let fields : SymbolSigFields ← fromJson? j
  let typeArgs : List SortSlot ← match j.getObjVal? "typeArgs" with
    | .ok v => fromJson? v
    | .error _ => pure []
  return { arguments := fields.arguments, result := fields.result, resultData := fields.resultData, typeArgs := typeArgs }

instance : ToJson SymbolSig := ⟨symbolSigToJson⟩
instance : FromJson SymbolSig := ⟨symbolSigFromJson⟩
deriving instance ToJson, FromJson for SymbolRef
deriving instance ToJson, FromJson for Benitoite.Release.Refinement.Term, Pred

instance : BEq Benitoite.Release.Refinement.Term := ⟨termEq⟩
instance : BEq Pred := ⟨predEq⟩
instance : Repr Benitoite.Release.Refinement.Term := ⟨fun t _ => Std.Format.text (toJson t).compress⟩
instance : Repr Pred := ⟨fun p _ => Std.Format.text (toJson p).compress⟩

private def regexNodes : Regex → Array Json
  | .empty => #[toJson (0 : Nat)]
  | .epsilon => #[toJson (1 : Nat)]
  | .charClass ranges =>
      match ranges with
      | [(lo, hi)] => #[toJson (2 : Nat), toJson lo, toJson hi]
      | _ =>
          let pairs := ranges.foldl (fun acc (lo, hi) =>
            acc.push (toJson lo) |>.push (toJson hi)) #[]
          (#[toJson (3 : Nat), toJson ranges.length] ++ pairs)
  | .concat parts =>
      let children := parts.foldl (fun acc part => acc ++ regexNodes part) #[]
      (children ++ #[toJson (4 : Nat), toJson parts.length])
  | .alt parts =>
      let children := parts.foldl (fun acc part => acc ++ regexNodes part) #[]
      (children ++ #[toJson (5 : Nat), toJson parts.length])
  | .repeat body lo hi =>
      let children := regexNodes body
      (children ++ #[toJson (9 : Nat), toJson lo,
        toJson (match hi with | some n => n + 1 | none => 0)])

private def regexToJson (r : Regex) : Json := Json.arr (regexNodes r)

private def popRegexes (stack : List Regex) (count : Nat) (acc : List Regex) :
    Except String (List Regex × List Regex) :=
  match count, stack with
  -- 子は書いた順にスタックへ積まれる。先頭から取った子を acc の先頭へ足すので、
  -- 取り終えた acc は既に書いた順である。
  | 0, _ => pure (acc, stack)
  | n + 1, r :: rs => popRegexes rs n (r :: acc)
  | _, [] => throw "regex constructor has too few children"

private def takeRegexRanges (fuel : Nat) (count : Nat) (tokens : List Json)
    (acc : List (Nat × Nat)) : Except String (List (Nat × Nat) × List Json) :=
  match fuel, count, tokens with
  | _, 0, rest => pure (acc.reverse, rest)
  | fuel + 1, n + 1, loJ :: hiJ :: rest => do
      let lo : Nat ← fromJson? loJ
      let hi : Nat ← fromJson? hiJ
      takeRegexRanges fuel n rest ((lo, hi) :: acc)
  | _, _, _ => throw "character class is truncated"

private def decodeRegexNodes (fuel : Nat) (tokens : List Json) (stack : List Regex) :
    Except String (List Regex) :=
  match fuel, tokens with
  | 0, _ :: _ => throw "regex node array is too long"
  | _, [] => pure stack
  | fuel + 1, tagJ :: rest => do
      let tag : Nat ← fromJson? tagJ
      match tag with
      | 0 => decodeRegexNodes fuel rest (.empty :: stack)
      | 1 => decodeRegexNodes fuel rest (.epsilon :: stack)
      | 2 => do
          match rest with
          | loJ :: hiJ :: rest' =>
              let lo : Nat ← fromJson? loJ
              let hi : Nat ← fromJson? hiJ
              decodeRegexNodes fuel rest' (.charClass [(lo, hi)] :: stack)
          | _ => throw "character range is truncated"
      | 3 => do
          match rest with
          | countJ :: rest' =>
              let count : Nat ← fromJson? countJ
              let (ranges, rest'') ← takeRegexRanges fuel count rest' []
              decodeRegexNodes fuel rest'' (.charClass ranges :: stack)
          | _ => throw "character class count is missing"
      | 4 => do
          match rest with
          | countJ :: rest' =>
              let count : Nat ← fromJson? countJ
              let (children, stack') ← popRegexes stack count []
              decodeRegexNodes fuel rest' (.concat children :: stack')
          | _ => throw "concat count is missing"
      | 5 => do
          match rest with
          | countJ :: rest' =>
              let count : Nat ← fromJson? countJ
              let (children, stack') ← popRegexes stack count []
              decodeRegexNodes fuel rest' (.alt children :: stack')
          | _ => throw "alt count is missing"
      | 9 => do
          match rest with
          | loJ :: hiJ :: rest' =>
              let lo : Nat ← fromJson? loJ
              let hiCode : Nat ← fromJson? hiJ
              match stack with
              | body :: stack' =>
                  let hi := if hiCode == 0 then none else some (hiCode - 1)
                  decodeRegexNodes fuel rest' (.repeat body lo hi :: stack')
              | [] => throw "repeat body is missing"
          | _ => throw "repeat fields are truncated"
      | _ => throw s!"unknown regex node tag {tag}"

private def regexFromJson (j : Json) : Except String Regex := do
  let tokens := (← j.getArr?).toList
  let stack ← decodeRegexNodes (tokens.length + 1) tokens []
  match stack with
  | [tree] => pure tree
  | _ => throw "regex node array has an unexpected number of trees"

instance : ToJson Regex := ⟨regexToJson⟩
instance : FromJson Regex := ⟨regexFromJson⟩

private def regexStateToJson (st : RegexState) : Json :=
  Json.mkObj [("pos", Json.arr (st.pos.map regexToJson).toArray),
              ("neg", Json.arr (st.neg.map regexToJson).toArray)]

private def regexStateFromJson (j : Json) : Except String RegexState := do
  let pos ← (← (← j.getObjVal? "pos").getArr?).toList.mapM regexFromJson
  let neg ← (← (← j.getObjVal? "neg").getArr?).toList.mapM regexFromJson
  return ⟨pos, neg⟩

instance : ToJson RegexState := ⟨regexStateToJson⟩
instance : FromJson RegexState := ⟨regexStateFromJson⟩

/- 交換の補題の構成子は、利用者の関数の定義を読む葉の行（`BuiltinLemma.reflect`）と値の大きさの葉の行
（`BuiltinLemma.dataSize`）を持たない。読み込みはその札を知らない構成子として断り、書き出しはその構成子を誤りの欄に書く。 -/
private inductive WireBuiltinLemma where
  | closed | lengthNonnegative | measureNonnegative | booleanApart
  | compareComplement | charactersSubset | constructorApart | sameObservation
  | scalarOrder | characterCodeRange | characterCompare | floatCompareClass
  | fieldAtom (sort : «Sort») (constructors : List Benitoite.Release.ConName)
  | measured
  | valueBindingRefl (sort : «Sort») (constructors : List Benitoite.Release.ConName)
  | valueSlotTransfer (sort : «Sort») (constructors : List Benitoite.Release.ConName) (index : Nat) (source : Pred)
  | listValueLength
  | dataEqRefl | dataEqChain | dataEqClosed
  | dataEqFieldCongr (ref : FieldRef) (constructors : List Benitoite.Release.ConName)
  | dataEqConstructedField (ref : FieldRef) (constructors : List Benitoite.Release.ConName)
  | divMod
  | listSliceLength
  | listAtSlice (sort : «Sort») (constructors : List Benitoite.Release.ConName)
      (resultData : Option (Benitoite.Release.DataName × ErasedTyList))
  | listSliceWhole
  | regexUnsat (pos neg : List String) (witness : List RegexState)
  | regexLength (pattern : String)
  | regexChars (pattern : String) (lo hi : Char)
  | charactersBytes (lo hi : Char)
  | regexPatternOfMatch
  deriving ToJson, FromJson

private def WireBuiltinLemma.toLemma : WireBuiltinLemma → BuiltinLemma
  | .closed => .closed
  | .lengthNonnegative => .lengthNonnegative
  | .measureNonnegative => .measureNonnegative
  | .booleanApart => .booleanApart
  | .compareComplement => .compareComplement
  | .charactersSubset => .charactersSubset
  | .constructorApart => .constructorApart
  | .sameObservation => .sameObservation
  | .scalarOrder => .scalarOrder
  | .characterCodeRange => .characterCodeRange
  | .characterCompare => .characterCompare
  | .floatCompareClass => .floatCompareClass
  | .fieldAtom s cs => .fieldAtom s cs
  | .measured => .measured
  | .valueBindingRefl s cs => .valueBindingRefl s cs
  | .valueSlotTransfer s cs i p => .valueSlotTransfer s cs i p
  | .listValueLength => .listValueLength
  | .dataEqRefl => .dataEqRefl
  | .dataEqChain => .dataEqChain
  | .dataEqClosed => .dataEqClosed
  | .dataEqFieldCongr r cs => .dataEqFieldCongr r cs
  | .dataEqConstructedField r cs => .dataEqConstructedField r cs
  | .divMod => .divMod
  | .listSliceLength => .listSliceLength
  | .listAtSlice s cs d => .listAtSlice s cs d
  | .listSliceWhole => .listSliceWhole
  | .regexUnsat pos neg w => .regexUnsat pos neg w
  | .regexLength pattern => .regexLength pattern
  | .regexChars pattern lo hi => .regexChars pattern lo hi
  | .charactersBytes lo hi => .charactersBytes lo hi
  | .regexPatternOfMatch => .regexPatternOfMatch

private def lemmaToWire : BuiltinLemma → Except String WireBuiltinLemma
  | .closed => pure .closed
  | .lengthNonnegative => pure .lengthNonnegative
  | .measureNonnegative => pure .measureNonnegative
  | .booleanApart => pure .booleanApart
  | .compareComplement => pure .compareComplement
  | .charactersSubset => pure .charactersSubset
  | .constructorApart => pure .constructorApart
  | .sameObservation => pure .sameObservation
  | .scalarOrder => pure .scalarOrder
  | .characterCodeRange => pure .characterCodeRange
  | .characterCompare => pure .characterCompare
  | .floatCompareClass => pure .floatCompareClass
  | .fieldAtom s cs => pure (.fieldAtom s cs)
  | .measured => pure .measured
  | .valueBindingRefl s cs => pure (.valueBindingRefl s cs)
  | .valueSlotTransfer s cs i p => pure (.valueSlotTransfer s cs i p)
  | .listValueLength => pure .listValueLength
  | .dataEqRefl => pure .dataEqRefl
  | .dataEqChain => pure .dataEqChain
  | .dataEqClosed => pure .dataEqClosed
  | .dataEqFieldCongr r cs => pure (.dataEqFieldCongr r cs)
  | .dataEqConstructedField r cs => pure (.dataEqConstructedField r cs)
  | .divMod => pure .divMod
  | .listSliceLength => pure .listSliceLength
  | .listAtSlice s cs d => pure (.listAtSlice s cs d)
  | .listSliceWhole => pure .listSliceWhole
  | .regexUnsat pos neg w => pure (.regexUnsat pos neg w)
  | .regexLength pattern => pure (.regexLength pattern)
  | .regexChars pattern lo hi => pure (.regexChars pattern lo hi)
  | .charactersBytes lo hi => pure (.charactersBytes lo hi)
  | .regexPatternOfMatch => pure .regexPatternOfMatch
  | .reflect _ => throw "leaf rows that read user function definitions cannot be exchanged"
  | .dataSize _ => throw "leaf rows on the size of data values cannot be exchanged"

instance : ToJson BuiltinLemma := ⟨fun l => match lemmaToWire l with
  | .ok wire => toJson wire
  | .error reason => Json.mkObj [("error", toJson reason)]⟩
instance : FromJson BuiltinLemma := ⟨fun json => WireBuiltinLemma.toLemma <$> fromJson? json⟩

deriving instance ToJson, FromJson for Linear, LinearStep, PreparedLeaf, Refutation,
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
