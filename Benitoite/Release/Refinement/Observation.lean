import Benitoite.Release.Refinement.Context
import Benitoite.Release.Refinement.Regex
import Benitoite.Release.Refinement.PathResolution

/-! # 有限の観測と鍵の正準な表現 -/
namespace Benitoite.Release.Refinement

inductive Observation where
  | integer (value : Int)
  | character (value : Char)
  | float64 (bits : UInt64)
  | float32 (bits : UInt32)
  | decimal (coefficient : Int) (scale : Nat)
  | boolean (value : Bool)
  | unitValue
  | string (value : String)
  | listValue (elements : List (Option Observation))
  | bytesValue (bytes : List Nat)
  | mapValue (keys values : List (Option Observation))
  | setValue (elements : List (Option Observation))
  | dataValue (constructor : ConName) (fields : List (Option Observation))
  | targetValue (bases : Option PathEnv) (target : Scope.Domain.Target)

abbrev ObservationEnvModel := Nat → Option Observation

def Observation.sort : Observation → «Sort»
  | .integer _ => .integer | .character _ => .character
  | .float64 _ => .float64 | .float32 _ => .float32 | .decimal _ _ => .decimal
  | .boolean _ => .boolean | .unitValue => .unit | .string _ => .string
  | .listValue _ => .list | .bytesValue _ => .bytes | .mapValue _ _ => .map
  | .setValue _ => .set | .dataValue _ _ => .data | .targetValue _ t => .target t.kind

mutual
  /-- 観測の構造的な等号。`DecidableEq` の導出ができない対象を含むため、明示の比較で定める。 -/
  def Observation.structEq : Observation → Observation → Bool
    | .integer a, .integer b => decide (a = b)
    | .character a, .character b => decide (a = b)
    | .float64 a, .float64 b => decide (a = b)
    | .float32 a, .float32 b => decide (a = b)
    | .decimal a s, .decimal b t => decide (a = b ∧ s = t)
    | .boolean a, .boolean b => decide (a = b)
    | .unitValue, .unitValue => true
    | .string a, .string b => decide (a = b)
    | .listValue xs, .listValue ys | .setValue xs, .setValue ys =>
        Observation.structSlotsEq xs ys
    | .bytesValue xs, .bytesValue ys => decide (xs = ys)
    | .mapValue ks vs, .mapValue ls ws =>
        Observation.structSlotsEq ks ls && Observation.structSlotsEq vs ws
    | .dataValue c xs, .dataValue d ys => decide (c = d) && Observation.structSlotsEq xs ys
    | .targetValue a t, .targetValue b u => decide (a = b ∧ t = u)
    | _, _ => false
  termination_by o p => sizeOf o + sizeOf p
  def Observation.structSlotEq : Option Observation → Option Observation → Bool
    | none, none => true
    | some a, some b => a.structEq b
    | _, _ => false
  termination_by a b => sizeOf a + sizeOf b
  def Observation.structSlotsEq : List (Option Observation) → List (Option Observation) → Bool
    | [], [] => true
    | a :: as, b :: bs => Observation.structSlotEq a b && Observation.structSlotsEq as bs
    | _, _ => false
  termination_by as bs => sizeOf as + sizeOf bs
end

mutual
  theorem Observation.structSlotsEq_spec (as bs : List (Option Observation)) :
      Observation.structSlotsEq as bs = true ↔ as = bs := by
    cases as <;> cases bs <;>
      simp [Observation.structSlotsEq, Observation.structSlotEq_spec,
        Observation.structSlotsEq_spec, Bool.and_eq_true]
  theorem Observation.structSlotEq_spec (a b : Option Observation) :
      Observation.structSlotEq a b = true ↔ a = b := by
    cases a <;> cases b <;> simp [Observation.structSlotEq, Observation.structEq_spec]
  theorem Observation.structEq_spec (a b : Observation) :
      a.structEq b = true ↔ a = b := by
    cases a <;> cases b <;>
      simp [Observation.structEq, Observation.structSlotsEq_spec, Bool.and_eq_true]
end

theorem Observation.structEq_refl (o : Observation) : o.structEq o = true :=
  (Observation.structEq_spec o o).mpr rfl

private def intCode (n : Int) : List Nat := if n < 0 then [1, n.natAbs] else [0, n.natAbs]
private def textCode (s : String) : List Nat := s.toList.map Char.toNat
private def pack (xs : List (List Nat)) : List Nat := xs.flatMap fun x => x.length :: x

/-- 数として等しいDecimalを一つの仮数・scaleへ揃える。 -/
def decimalNormal (c : Int) : Nat → Int × Nat
  | 0 => (c, 0)
  | s+1 => if c % 10 = 0 then decimalNormal (c / 10) s else (c, s+1)

/-- 同じ鍵への挿入では元の鍵と後の値を保つ。 -/
def insertKey {α : Type} (key : List Nat) (value : α) : List (List Nat × α) → List (List Nat × α)
  | [] => [(key,value)]
  | (k,v)::rest => if key = k then (k,value)::rest else (k,v)::insertKey key value rest

def sortCodes (xs : List (List Nat)) : List (List Nat) := xs.mergeSort (fun a b => compare a b != .gt)

mutual
  def Observation.keyCode? : Observation → Option (List Nat)
    | .integer n => some (0 :: intCode n)
    | .character c => some [1,c.toNat]
    | .decimal c s => let (c,s) := decimalNormal c s; some (2 :: (intCode c ++ [s]))
    | .boolean b => some [3,if b then 1 else 0]
    | .unitValue => some [4]
    | .string s => some (5 :: textCode s)
    | .listValue xs => (keySlotCodes xs).map fun cs => 6 :: pack cs
    | .bytesValue xs => if xs.all (· ≤ 255) then some (7 :: xs) else none
    | .mapValue ks vs => (keyMapCodes ks vs []).map fun cs =>
        8 :: pack (sortCodes (cs.map fun (k,v) => pack [k,v]))
    | .setValue xs => (keySetCodes xs []).map fun cs => 9 :: pack (sortCodes cs)
    | .dataValue c xs => (keySlotCodes xs).map fun cs => 10 :: pack (textCode c :: cs)
    | .float64 _ | .float32 _ | .targetValue _ _ => none
  termination_by o => sizeOf o
  def keySlotCodes : List (Option Observation) → Option (List (List Nat))
    | [] => some []
    | none :: _ => none
    | some x :: xs => do return (← x.keyCode?) :: (← keySlotCodes xs)
  termination_by xs => sizeOf xs
  def keyMapCodes : List (Option Observation) → List (Option Observation) →
      List (List Nat × List Nat) → Option (List (List Nat × List Nat))
    | [], [], acc => some acc
    | some k :: ks, some v :: vs, acc => do
        let key ← k.keyCode?
        let value ← v.keyCode?
        keyMapCodes ks vs (insertKey key value acc)
    | _, _, _ => none
  termination_by ks vs _ => sizeOf ks + sizeOf vs
  def keySetCodes : List (Option Observation) → List (List Nat) → Option (List (List Nat))
    | [], acc => some acc
    | none :: _, _ => none
    | some x :: xs, acc => do
        let k ← x.keyCode?
        keySetCodes xs (if k ∈ acc then acc else acc ++ [k])
  termination_by xs _ => sizeOf xs
end

/-- Mapの大きさは値の観測を要求せず、鍵の重複だけを縮約する。 -/
def mapKeys (ks : List (Option Observation)) (vs : List (Option Observation)) :
    Option (List (List Nat × Option Observation)) :=
  let rec go : List (Option Observation) → List (Option Observation) →
      List (List Nat × Option Observation) → Option (List (List Nat × Option Observation))
    | [], [], acc => some acc
    | some k :: ks, v :: vs, acc => do go ks vs (insertKey (← k.keyCode?) v acc)
    | _, _, _ => none
  go ks vs []

def Observation.measure (m : Measure) (o : Observation) : Option Observation :=
  (match m,o with
  | .stringBytes, .string s => some s.utf8ByteSize
  | .stringCharacters, .string s => some s.toList.length
  | .listLength, .listValue xs => some xs.length
  | .bytesLength, .bytesValue xs => if xs.all (· ≤ 255) then some xs.length else none
  | .mapSize, .mapValue ks vs => (mapKeys ks vs).map List.length
  | .setSize, .setValue xs => (keySetCodes xs []).map List.length
  | .characterCode, .character c => some c.toNat
  | _,_ => none).map fun n => .integer n

def Observation.default : «Sort» → Observation
  | .integer => .integer 0 | .character => .character '\x00'
  | .float64 => .float64 0 | .float32 => .float32 0 | .decimal => .decimal 0 0
  | .boolean => .boolean false | .unit => .unitValue | .string => .string ""
  | .list => .listValue [] | .bytes => .bytesValue [] | .map => .mapValue [] []
  | .set => .setValue [] | .data => .dataValue "" []
  | .target .path => .targetValue none (.path [])
  | .target .host => .targetValue none (.host (.name []))
  | .target .endpoint => .targetValue none (.endpoint ⟨.name [], ⟨0, by decide⟩⟩)

/-- 記号の意味。記号の適用の関数と、型変数の番号から sort への割当の組である。適用の関数は、記号、割当の下で解決した
型引数の sort の列、引数の観測の列を受ける。この列が異なる適用には、値の引数の観測が同じでも異なる値を与えられる
（署名の `typeArgs` の列が構文として違っても、割当の下で解決した列が同じなら同じ列を受ける）。組込みの論理関数の意味は
`LogicBuiltin.eval` で固定し、ここには入れない。 -/
structure SymbolModel where
  apply : SymbolRef → List (Option «Sort») → List (Option Observation) → Option Observation
  tvarSort : Nat → Option «Sort»

/-- 適用が値を持たず、型変数の割当も無い記号の意味。 -/
def SymbolModel.empty : SymbolModel := ⟨fun _ _ _ => none, fun _ => none⟩

/-- 署名の sort の位置を、割当の下で sort に読む。`unobserved` と割当の無い `tvar` は `none`。 -/
def SortSlot.resolve (ι : SymbolModel) : SortSlot → Option «Sort»
  | .fixed s => some s
  | .tvar i => ι.tvarSort i
  | .unobserved => none

/-- 署名の型引数の列を、割当の下で sort に読む。位置ごとに `SortSlot.resolve` で読み、読めない位置も `none` として残す
（列の長さと順は `typeArgs` と同じ）。 -/
def SymbolSig.resolvedTypeArgs (sig : SymbolSig) (ι : SymbolModel) : List (Option «Sort») :=
  sig.typeArgs.map (SortSlot.resolve ι)

theorem SortSlot.resolve_fixed (ι : SymbolModel) (s : «Sort») : (SortSlot.fixed s).resolve ι = some s := rfl
theorem SortSlot.resolve_tvar (ι : SymbolModel) (i : Nat) : (SortSlot.tvar i).resolve ι = ι.tvarSort i := rfl
theorem SortSlot.resolve_unobserved (ι : SymbolModel) : SortSlot.unobserved.resolve ι = none := rfl

theorem SymbolSig.resolvedTypeArgs_of_nil {sig : SymbolSig} (ι : SymbolModel) (h : sig.typeArgs = []) :
    sig.resolvedTypeArgs ι = [] := by
  simp [SymbolSig.resolvedTypeArgs, h]

theorem SymbolSig.length_resolvedTypeArgs (sig : SymbolSig) (ι : SymbolModel) :
    (sig.resolvedTypeArgs ι).length = sig.typeArgs.length := by
  simp [SymbolSig.resolvedTypeArgs]

theorem SymbolSig.resolvedTypeArgs_getElem? (sig : SymbolSig) (ι : SymbolModel) (i : Nat) :
    (sig.resolvedTypeArgs ι)[i]? = sig.typeArgs[i]?.map (SortSlot.resolve ι) := by
  simp [SymbolSig.resolvedTypeArgs]

/-- 値を sort へそろえる。観測が無いか sort が違えば既定値にする（`Observation.projectField` と同じ扱い）。
sort が `none` なら値をそのまま返す。 -/
def Observation.alignTo : Option «Sort» → Option Observation → Option Observation
  | none, o => o
  | some s, some o => some (if o.sort = s then o else Observation.default s)
  | some s, none => some (Observation.default s)

/-- 観測が整形式でない範囲の対象なら、適用の値を返さない。 -/
def Observation.filterTarget : Option Observation → Option Observation
  | some o@(.targetValue _ t) => if t.WF then some o else none
  | o => o

/-- 記号の引数の見方で値をそろえる sort。整数・`Character`・`Boolean`・`String`・`Unit`・data・list・map・set
はその sort へそろえ、`Decimal`・浮動小数・`Bytes`・範囲の対象・型変数・観測の無い型は観測をそのまま渡す。 -/
def SortSlot.viewSort : SortSlot → Option «Sort»
  | .fixed .decimal | .fixed .float64 | .fixed .float32 | .fixed .bytes | .fixed (.target _) => none
  | .fixed s => some s
  | .tvar _ | .unobserved => none

mutual
  /-- data の値の大きさ（data と list の値の構造の再帰の measure）。構成子の名前が空でない値は 1 と値を持つ欄の大きさの和、
  名前の空な値（data の既定値 `dataValue "" []` を含む）は 0、リストの値は節の数（長さ）と値を持つ要素の大きさの和で、ほかの
  観測（写像と集合を含む）は 0 である。どの sort の既定値も 0 になる（`Observation.dataSize_default`）。組込みの論理関数
  `LogicBuiltin.dataSize` の全域のモデルの値（`SymbolModel.applyRef`）でもある。 -/
  def Observation.dataSize : Observation → Nat
    | .dataValue c xs => if c == "" then 0 else 1 + Observation.dataSizeSlots xs
    | .listValue xs => xs.length + Observation.dataSizeSlots xs
    | _ => 0
  /-- 欄の列の大きさの和（値の無い欄は 0）。 -/
  def Observation.dataSizeSlots : List (Option Observation) → Nat
    | [] => 0
    | none :: xs => Observation.dataSizeSlots xs
    | some o :: xs => o.dataSize + Observation.dataSizeSlots xs
end

/-- 組込みの論理関数の意味。除数 0 と定義域の外では `none` を返し、呼び手の `alignTo` が
結果の sort の既定値にする。値の大きさ `dataSize` は部分の観測では値を持たない（`none`）。`Observation.dataSize` は
情報の順序 `Observation.InfoLE` に単調でない（値の無い欄が値を得ると大きさが増える）ので、部分の観測に入れると
`Term.observe_sound` が成り立たない。全域のモデルの値は `LogicBuiltin.evalDataSize` で読む。観測を持たない欄の射影
`fieldProj` も部分の観測では値を持たない（結果の位置が `unobserved` なので、部分の観測 `observeApp` はもともと値を
読まない）。全域のモデルの値は `LogicBuiltin.evalFieldProj` で読む。 -/
def LogicBuiltin.eval (b : LogicBuiltin) (args : List (Option Observation)) : Option Observation :=
  match b, args with
  | .dataSize, _ => none
  | .fieldProj .., _ => none
  | .intDiv, [some (.integer a), some (.integer k)] =>
      if k = 0 then none else some (.integer (a.tdiv k))
  | .intMod, [some (.integer a), some (.integer k)] =>
      if k = 0 then none else some (.integer (a.tmod k))
  | .listAt, [some (.listValue xs), some (.integer i)] =>
      if 0 ≤ i ∧ i < (xs.length : Int) then
        Observation.filterTarget (xs[i.toNat]?).join
      else none
  | .listSlice, [some (.listValue xs), some (.integer a), some (.integer b)] =>
      if 0 ≤ a ∧ a ≤ b ∧ b ≤ (xs.length : Int) then
        some (.listValue ((xs.drop a.toNat).take (b - a).toNat))
      else none
  | .regexMatch, [some (.string text), some (.string pattern)] =>
      some (.boolean (Regex.matchesPattern pattern text))
  | .regexPattern, [some (.string pattern)] =>
      some (.boolean (Regex.isValidPattern pattern))
  | _, _ => none

/-- 全域のモデルでの値の大きさ `dataSize` の値。引数が data かリストの値なら `Observation.dataSize` を整数で返し、
ほかの引数では値を持たない（呼び手の `alignTo` が整数の既定値 0 にする。`LogicDef.measureAt` の `dataSize` の行も、
data かリストの値でない引数では値を持たない）。 -/
def LogicBuiltin.evalDataSize : List (Option Observation) → Option Observation
  | [some (.dataValue c xs)] => some (.integer ((Observation.dataValue c xs).dataSize : Int))
  | [some (.listValue xs)] => some (.integer ((Observation.listValue xs).dataSize : Int))
  | _ => none

/-- 全域のモデルでの観測を持たない欄の射影 `fieldProj` の値。引数が構成子 `c` の値なら位置 `k` の欄の観測をそのまま
返し（観測の無い欄は `none`）、ほかの引数では値を持たない。欄の観測を濾さないので、写しの値は欄の型の意味が許す
観測と同じである（定数の `none` に替えない）。 -/
def LogicBuiltin.evalFieldProj (c : ConName) (k : Nat) : List (Option Observation) → Option Observation
  | [some (.dataValue c' xs)] => if c' = c then (xs[k]?).join else none
  | _ => none

/-- 全域のモデルでの `listAt` の値。範囲の内ではリストの要素の観測をそのまま返し、部分の観測 `LogicBuiltin.eval` と
違って整形式でない範囲の対象を濾さない（`fieldProj` と同じく、写しの値は要素の型の意味が許す観測と同じである）。
署名に依らない。 -/
def LogicBuiltin.evalListAt : List (Option Observation) → Option Observation
  | [some (.listValue xs), some (.integer i)] =>
      if 0 ≤ i ∧ i < (xs.length : Int) then (xs[i.toNat]?).join else none
  | _ => none

/-- 記号の適用。組込みの論理関数は `LogicBuiltin.eval` で読み、署名の型引数を読まない。値の大きさ `dataSize` は
`LogicBuiltin.evalDataSize` で、観測を持たない欄の射影 `fieldProj` は `LogicBuiltin.evalFieldProj` で、リストの要素
`listAt` は `LogicBuiltin.evalListAt` で読む。ほかは記号の意味の `apply` に、
署名の型引数を割当の下で読んだ列（`SymbolSig.resolvedTypeArgs`）と引数の観測の列を渡す。`Term.interpret` と
`interpretPath` の記号の適用は、どちらもこの関数を通す。 -/
def SymbolModel.applyRef (ι : SymbolModel) :
    SymbolRef → SymbolSig → List (Option Observation) → Option Observation
  | .builtin .dataSize, _, vs => LogicBuiltin.evalDataSize vs
  | .builtin (.fieldProj _ c k), _, vs => LogicBuiltin.evalFieldProj c k vs
  | .builtin .listAt, _, vs => LogicBuiltin.evalListAt vs
  | .builtin b, _, vs => b.eval vs
  | f, sig, vs => ι.apply f (sig.resolvedTypeArgs ι) vs

/-- `listAt` の部分の観測が値を持てば、全域のモデルも同じ値を持つ（濾して残る値は濾さなくても同じ）。 -/
theorem LogicBuiltin.evalListAt_of_eval {vs : List (Option Observation)} {o : Observation}
    (h : LogicBuiltin.eval .listAt vs = some o) : LogicBuiltin.evalListAt vs = some o := by
  have hf : ∀ {x : Option Observation}, Observation.filterTarget x = some o → x = some o := by
    intro x hx
    unfold Observation.filterTarget at hx
    split at hx
    · split at hx
      · exact hx
      · cases hx
    · exact hx
  unfold LogicBuiltin.eval at h
  split at h
  all_goals first
    | (simp at h; done)
    | (simp_all; done)
    | (simp only [LogicBuiltin.evalListAt]
       split at h
       · next hc => simp only [hc, and_self, ↓reduceIte]; exact hf h
       · cases h)

/-- 部分の観測の値を持つ組込みの適用は、全域のモデルでも同じ値を持つ（`dataSize` と `fieldProj` は部分の観測の値を
持たない。`listAt` は、濾して残る値なら濾さない読みでも同じ値である）。 -/
theorem SymbolModel.applyRef_builtin_of_eval {ι : SymbolModel} {b : LogicBuiltin} {sig : SymbolSig}
    {vs : List (Option Observation)} {o : Observation} (h : b.eval vs = some o) :
    ι.applyRef (.builtin b) sig vs = some o := by
  cases b
  case dataSize => exact absurd h (by simp [LogicBuiltin.eval])
  case fieldProj => exact absurd h (by simp [LogicBuiltin.eval])
  case listAt => exact LogicBuiltin.evalListAt_of_eval h
  all_goals exact h

/-- `dataSize`・`fieldProj`・`listAt` のほかの組込みの適用は、部分の観測の関数 `LogicBuiltin.eval` で読む。 -/
theorem SymbolModel.applyRef_builtin_of_ne {ι : SymbolModel} {b : LogicBuiltin} (hb : b ≠ .dataSize)
    (hp : ∀ d c k, b ≠ .fieldProj d c k) (hl : b ≠ .listAt) (sig : SymbolSig)
    (vs : List (Option Observation)) : ι.applyRef (.builtin b) sig vs = b.eval vs := by
  cases b
  case dataSize => exact absurd rfl hb
  case fieldProj d c k => exact absurd rfl (hp d c k)
  case listAt => exact absurd rfl hl
  all_goals rfl

theorem LogicBuiltin.eval_dataSize (vs : List (Option Observation)) : LogicBuiltin.eval .dataSize vs = none := rfl

/-- 全域のモデルでの組込みの論理関数の値（`SymbolModel.applyRef` の組込みの枝を、組込みを一つの変数で述べる形）。 -/
def LogicBuiltin.evalModel (b : LogicBuiltin) (vs : List (Option Observation)) : Option Observation :=
  match b with
  | .dataSize => LogicBuiltin.evalDataSize vs
  | .fieldProj _ c k => LogicBuiltin.evalFieldProj c k vs
  | .listAt => LogicBuiltin.evalListAt vs
  | b => b.eval vs

/-- 組込みの適用は、記号の意味と署名に依らず `LogicBuiltin.evalModel` で読む。 -/
theorem SymbolModel.applyRef_builtin (ι : SymbolModel) (b : LogicBuiltin) (sig : SymbolSig)
    (vs : List (Option Observation)) : ι.applyRef (.builtin b) sig vs = b.evalModel vs := by
  cases b <;> rfl

mutual
  def Term.observe (η : ObservationEnvModel) : Term → Option Observation
    | .var i => η i
    | .integer n => some (.integer n) | .character c => some (.character c)
    | .float64 b => some (.float64 b) | .float32 b => some (.float32 b)
    | .decimal c s => some (.decimal c s) | .boolean b => some (.boolean b)
    | .unitValue => some .unitValue | .string s => some (.string s)
    | .listValue xs => some (.listValue (observeSlots η xs))
    | .bytesValue xs => some (.bytesValue xs)
    | .mapValue ks vs => some (.mapValue (observeSlots η ks) (observeSlots η vs))
    | .setValue xs => some (.setValue (observeSlots η xs))
    | .dataValue c xs => some (.dataValue c (observeSlots η xs))
    | .targetValue bs t => some (.targetValue bs t)
    | .field r t => do
        let .dataValue c xs ← t.observe η | none
        if c != r.constructor then none else do
          let some x ← xs[r.position]? | none
          if x.sort = r.result then some x else none
    | .measure m t => (t.observe η).bind (Observation.measure m)
    | .add a b => do
        let .integer x ← a.observe η | none
        let .integer y ← b.observe η | none
        return .integer (x+y)
    | .neg a => do
        let .integer x ← a.observe η | none
        return .integer (-x)
    | .scale c a => do
        let .integer x ← a.observe η | none
        return .integer (c*x)
    | .app f sig args =>
        match f, sig.result with
        | .builtin b, .fixed s => do
            let vals ← observeAppArgs η sig.arguments args
            let o ← b.eval vals
            pure (if o.sort = s then o else Observation.default s)
        | _, _ => none
  def observeSlots (η : ObservationEnvModel) : List (Option Term) → List (Option Observation)
    | [] => []
    | none :: xs => none :: observeSlots η xs
    | some t :: xs => t.observe η :: observeSlots η xs
  /-- 組込みの記号の引数を、署名の位置の見方で読む。値の無い引数は `none` のまま渡す。
  部分の観測が得られない引数があれば、適用全体を観測不能にする。 -/
  def observeAppArgs (η : ObservationEnvModel) (ss : List SortSlot) :
      List (Option Term) → Option (List (Option Observation))
    | [] => some []
    | none :: xs => (observeAppArgs η ss.tail xs).map (none :: ·)
    | some t :: xs =>
        match t.observe η with
        | none => none
        | some o =>
            if (match ss.head?.bind SortSlot.viewSort with
                | some s => decide (o.sort = s)
                | none => true) then
              (observeAppArgs η ss.tail xs).map (some o :: ·)
            else none
end

/-- 組込みの記号の部分の観測。結果の sort が固定のときだけ値を返す。 -/
def observeApp (η : ObservationEnvModel) :
    SymbolRef → SymbolSig → List (Option Term) → Option Observation
  | f, sig, args =>
      match f, sig.result with
      | .builtin b, .fixed s => do
          let vals ← observeAppArgs η sig.arguments args
          let o ← b.eval vals
          pure (if o.sort = s then o else Observation.default s)
      | _, _ => none

theorem Term.observe_app (η : ObservationEnvModel) (f : SymbolRef) (sig : SymbolSig)
    (args : List (Option Term)) :
    (Term.app f sig args).observe η = observeApp η f sig args := by
  rfl

mutual
  theorem Term.observe_congr {t : Term} {η ξ : ObservationEnvModel}
      (h : t.VarsIn (fun i => η i = ξ i)) : t.observe η = t.observe ξ := by
    cases t <;> simp only [Term.VarsIn] at h <;> simp only [Term.observe]
    all_goals first
      | rfl
      | exact h
      | rw [Term.observe_congr h]
      | rw [Term.observe_congr h.1, Term.observe_congr h.2]
      | rw [observeSlots_congr h]
      | rw [observeSlots_congr h.1, observeSlots_congr h.2]
      | exact observeApp_congr h
  private theorem observeSlots_congr {xs : List (Option Term)} {η ξ : ObservationEnvModel}
      (h : varsInSlots (fun i => η i = ξ i) xs) : observeSlots η xs = observeSlots ξ xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none => exact congrArg (none :: ·) (observeSlots_congr h.2)
      | some t => simp only [observeSlots]; rw [Term.observe_congr h.1, observeSlots_congr h.2]
  private theorem observeAppArgs_congr {ss : List SortSlot} {xs : List (Option Term)}
      {η ξ : ObservationEnvModel} (h : varsInSlots (fun i => η i = ξ i) xs) :
      observeAppArgs η ss xs = observeAppArgs ξ ss xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [observeAppArgs,
          observeAppArgs_congr (η := η) (ξ := ξ) (ss := ss.tail) (xs := xs) h.2]
      | some t =>
        simp only [observeAppArgs, Term.observe_congr (t := t) h.1,
          observeAppArgs_congr (η := η) (ξ := ξ) (ss := ss.tail) (xs := xs) h.2]
  private theorem observeApp_congr {f : SymbolRef} {sig : SymbolSig} {args : List (Option Term)}
      {η ξ : ObservationEnvModel} (h : varsInSlots (fun i => η i = ξ i) args) :
      observeApp η f sig args = observeApp ξ f sig args := by
    cases f with
    | builtin b =>
      cases sig with
      | mk arguments result resultData typeArgs =>
        cases result with
        | fixed s =>
          simp only [observeApp, observeAppArgs_congr (ss := arguments) h]
        | tvar i | unobserved => rfl
    | defined name | param index => rfl
end

theorem Term.observe_closed {t : Term} (h : t.Closed) (η : ObservationEnvModel) :
    t.observe η = t.observe (fun _ => none) :=
  Term.observe_congr (Term.varsIn_mono h (fun _ hi => by omega))


/-- モデルの整数射影。欠落も不適格も0に定める。評価の成功条件には使わない。 -/
def Observation.integerD : Option Observation → Int
  | some (.integer n) => n
  | _ => 0

/-- 観測を欄へ射影する（一般の腕の取り出し）。 -/
def Observation.projectField (r : FieldRef) : Observation → Observation
  | .dataValue c xs =>
      if c = r.constructor then
        match xs[r.position]? with
        | some (some x) => if x.sort = r.result then x else Observation.default r.result
        | _ => Observation.default r.result
      else Observation.default r.result
  | _ => Observation.default r.result

/-- 射影の列を順に適用する。列は内側から外側の順である。 -/
def projectPath : List FieldRef → Option Observation → Option Observation
  | [], o => o
  | r :: rs, o => projectPath rs (some (match o with
      | some v => v.projectField r
      | none => Observation.default r.result))

/-- 射影の列の最外の欄の結果 sort。空の列では使わない。 -/
def fieldPathLastResult : List FieldRef → «Sort»
  | [] => .data
  | [r] => r.result
  | _ :: rs => fieldPathLastResult rs

/-- 射影の列を項へ順に適用する。列は内側から外側の順である。 -/
def fieldPathWrap : List FieldRef → Term → Term
  | [], t => t
  | r :: rs, t => fieldPathWrap rs (.field r t)

mutual
  /-- 全域のモデル。演算の各位置でsortごとの既定値を使う。 -/
  def Term.interpret (ι : SymbolModel) (η : ObservationEnvModel) : Term → Option Observation
    | .var i => η i
    | .integer n => some (.integer n) | .character c => some (.character c)
    | .float64 b => some (.float64 b) | .float32 b => some (.float32 b)
    | .decimal c s => some (.decimal c s) | .boolean b => some (.boolean b)
    | .unitValue => some .unitValue | .string s => some (.string s)
    | .listValue xs => some (.listValue (interpretSlots ι η xs))
    | .bytesValue xs => some (.bytesValue xs)
    | .mapValue ks vs => some (.mapValue (interpretSlots ι η ks) (interpretSlots ι η vs))
    | .setValue xs => some (.setValue (interpretSlots ι η xs))
    | .dataValue c xs => some (.dataValue c (interpretSlots ι η xs))
    | .targetValue bs t => some (.targetValue bs t)
    | .field r t => interpretPath ι η [r] t
    | .measure m t => some (((t.interpret ι η).bind (Observation.measure m)).getD (.integer 0))
    | .add a b => some (.integer (Observation.integerD (a.interpret ι η) + Observation.integerD (b.interpret ι η)))
    | .neg a => some (.integer (-Observation.integerD (a.interpret ι η)))
    | .scale c a => some (.integer (c*Observation.integerD (a.interpret ι η)))
    | .app f sig args =>
        Observation.alignTo (sig.result.resolve ι) (ι.applyRef f sig (symArgs ι η sig.arguments args))
  /-- 記号の引数のスロットを、署名の各位置の見方で読む。値の無いスロットは `none` のまま渡す。 -/
  def symArgs (ι : SymbolModel) (η : ObservationEnvModel) :
      List SortSlot → List (Option Term) → List (Option Observation)
    | _, [] => []
    | ss, none :: xs =>
        (match ss.head?.bind SortSlot.viewSort with
         | some .string => some (.string "")
         | _ => none) :: symArgs ι η ss.tail xs
    | ss, some t :: xs =>
        Observation.alignTo (ss.head?.bind SortSlot.viewSort) (t.interpret ι η) :: symArgs ι η ss.tail xs
  /-- 構成子の値・リスト・写像・集合の項の欄を、全域のモデルで読む。 -/
  def interpretSlots (ι : SymbolModel) (η : ObservationEnvModel) : List (Option Term) → List (Option Observation)
    | [] => []
    | none :: xs => none :: interpretSlots ι η xs
    | some t :: xs => t.interpret ι η :: interpretSlots ι η xs
  /-- 構文に項がない欄と、項の解釈が none になる欄を区別する。 -/
  def interpretFieldSlot (ι : SymbolModel) (η : ObservationEnvModel) :
      List (Option Term) → Nat → Option (Option Observation)
    | some t :: _, 0 => some (t.interpret ι η)
    | none :: _, 0 | [], _ => none
    | _ :: xs, i+1 => interpretFieldSlot ι η xs i
  /-- 射影の列を適用した項の解釈。列は内側から外側の順である。
  受け手が射影の鎖で構成子の値に至るとき、その欄の項を解釈で読む。
  読む欄の項の解釈の sort がその射影の結果の sort と違うときは既定値を返す。 -/
  def interpretPath (ι : SymbolModel) (η : ObservationEnvModel) : List FieldRef → Term → Option Observation
    | rs, .field r t => interpretPath ι η (r :: rs) t
    | [], .dataValue c xs => some (.dataValue c (interpretSlots ι η xs))
    | r :: rs, .dataValue c xs =>
        if c = r.constructor then
          match interpretPathSlot ι η (r :: rs) xs r.position with
          | some result => result
          | none => some (Observation.default (fieldPathLastResult (r :: rs)))
        else some (Observation.default (fieldPathLastResult (r :: rs)))
    | rs, .add a b => projectPath rs (some (.integer
        (Observation.integerD (a.interpret ι η) + Observation.integerD (b.interpret ι η))))
    | rs, .measure m t => projectPath rs
        (some (((t.interpret ι η).bind (Observation.measure m)).getD (.integer 0)))
    | rs, .neg a => projectPath rs (some (.integer (-Observation.integerD (a.interpret ι η))))
    | rs, .scale c a => projectPath rs (some (.integer (c * Observation.integerD (a.interpret ι η))))
    | rs, .var i => projectPath rs (η i)
    | rs, .integer n => projectPath rs (some (.integer n))
    | rs, .character c => projectPath rs (some (.character c))
    | rs, .float64 b => projectPath rs (some (.float64 b))
    | rs, .float32 b => projectPath rs (some (.float32 b))
    | rs, .decimal c s => projectPath rs (some (.decimal c s))
    | rs, .boolean b => projectPath rs (some (.boolean b))
    | rs, .unitValue => projectPath rs (some .unitValue)
    | rs, .string s => projectPath rs (some (.string s))
    | rs, .listValue xs => projectPath rs (some (.listValue (interpretSlots ι η xs)))
    | rs, .bytesValue xs => projectPath rs (some (.bytesValue xs))
    | rs, .mapValue ks vs => projectPath rs (some (.mapValue (interpretSlots ι η ks) (interpretSlots ι η vs)))
    | rs, .setValue xs => projectPath rs (some (.setValue (interpretSlots ι η xs)))
    | rs, .targetValue bs t => projectPath rs (some (.targetValue bs t))
    | rs, .app f sig args => projectPath rs
        (Observation.alignTo (sig.result.resolve ι) (ι.applyRef f sig (symArgs ι η sig.arguments args)))
  def interpretPathSlot (ι : SymbolModel) (η : ObservationEnvModel) :
      List FieldRef → List (Option Term) → Nat → Option (Option Observation)
    | [], some a :: _, 0 => some (a.interpret ι η)
    | r :: rs, some a :: _, 0 => some (match a.interpret ι η with
        | some x => if x.sort = r.result then interpretPath ι η rs a
            else some (Observation.default (fieldPathLastResult (r :: rs)))
        | none => some (Observation.default (fieldPathLastResult (r :: rs))))
    | _, none :: _, 0 => none
    | _, [], _ => none
    | rs, _ :: xs, i + 1 => interpretPathSlot ι η rs xs i
end

private theorem interpretFieldSlot_lookup {η : ObservationEnvModel}
    {xs : List (Option Term)} {i : Nat} {a : Term}
    (h : xs[i]? = some (some a)) :
    interpretFieldSlot ι η xs i = some (a.interpret ι η) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp_all [interpretFieldSlot]
    | succ i => simpa only [interpretFieldSlot] using ih (by simpa using h)

private theorem interpretPathSlot_nil {η : ObservationEnvModel}
    (xs : List (Option Term)) (i : Nat) :
    interpretPathSlot ι η [] xs i = interpretFieldSlot ι η xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [interpretPathSlot, interpretFieldSlot, ih]

theorem interpretPath_nil {η : ObservationEnvModel} (t : Term) :
    interpretPath ι η [] t = t.interpret ι η := by
  cases t <;> rfl

theorem interpretPathSlot_lookup_nil {η : ObservationEnvModel}
    {xs : List (Option Term)} {i : Nat} {a : Term}
    (h : xs[i]? = some (some a)) :
    interpretPathSlot ι η [] xs i = some (a.interpret ι η) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | none => simp at h
      | some b =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst b
        simp [interpretPathSlot]
    | succ i => simpa only [interpretPathSlot] using ih (by simpa using h)

theorem interpretPathSlot_lookup_cons_of_sort_eq {η : ObservationEnvModel}
    {r : FieldRef} {rs : List FieldRef} {xs : List (Option Term)} {i : Nat} {a : Term}
    {x : Observation} (h : xs[i]? = some (some a)) (ha : a.interpret ι η = some x)
    (hx : x.sort = r.result) :
    interpretPathSlot ι η (r :: rs) xs i = some (interpretPath ι η rs a) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      cases y with
      | none => simp at h
      | some b =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst b
        simp [interpretPathSlot, ha, hx]
    | succ i => simpa only [interpretPathSlot] using ih (by simpa using h)

theorem interpretPathSlot_lookup_cons_of_sort_ne {η : ObservationEnvModel}
    {r : FieldRef} {rs : List FieldRef} {xs : List (Option Term)} {i : Nat} {a : Term}
    {x : Observation} (h : xs[i]? = some (some a)) (ha : a.interpret ι η = some x)
    (hx : x.sort ≠ r.result) :
    interpretPathSlot ι η (r :: rs) xs i =
      some (some (Observation.default (fieldPathLastResult (r :: rs)))) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      cases y with
      | none => simp at h
      | some b =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst b
        simp [interpretPathSlot, ha, hx]
    | succ i => simpa only [interpretPathSlot] using ih (by simpa using h)

theorem interpretPathSlot_lookup_cons_none {η : ObservationEnvModel}
    {r : FieldRef} {rs : List FieldRef} {xs : List (Option Term)} {i : Nat} {a : Term}
    (h : xs[i]? = some (some a)) (ha : a.interpret ι η = none) :
    interpretPathSlot ι η (r :: rs) xs i = some (some (Observation.default (fieldPathLastResult (r :: rs)))) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      cases y with
      | none => simp at h
      | some b =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst b
        simp [interpretPathSlot, ha]
    | succ i => simpa only [interpretPathSlot] using ih (by simpa using h)

theorem Term.interpret_constructed_field_eq {η : ObservationEnvModel}
    {r : FieldRef} {c : ConName} {xs : List (Option Term)} {a : Term}
    (hc : c = r.constructor) (hi : xs[r.position]? = some (some a)) :
    (Term.field r (.dataValue c xs)).interpret ι η =
      match a.interpret ι η with
      | some x => if x.sort = r.result then some x
          else some (Observation.default r.result)
      | none => some (Observation.default r.result) := by
  have hslot := interpretPathSlot_lookup_nil (ι := ι) (η := η) hi
  cases ha : a.interpret ι η with
  | none =>
    have hslot' : interpretPathSlot ι η [r] xs r.position =
        some (some (Observation.default (fieldPathLastResult [r]))) :=
      interpretPathSlot_lookup_cons_none hi ha
    simp [Term.interpret, interpretPath, hc, hslot', ha, fieldPathLastResult]
  | some x =>
    by_cases hx : x.sort = r.result
    · have hslot' : interpretPathSlot ι η [r] xs r.position = some (interpretPath ι η [] a) :=
        interpretPathSlot_lookup_cons_of_sort_eq hi ha hx
      simp [Term.interpret, interpretPath, hc, hslot', ha, hx, interpretPath_nil]
    · have hslot' : interpretPathSlot ι η [r] xs r.position =
          some (some (Observation.default (fieldPathLastResult [r]))) :=
        interpretPathSlot_lookup_cons_of_sort_ne hi ha hx
      simp [Term.interpret, interpretPath, hc, hslot', ha, hx, fieldPathLastResult]

theorem Term.interpret_constructed_field {η : ObservationEnvModel}
    {r : FieldRef} {c : ConName} {xs : List (Option Term)} {a : Term} {x : Observation}
    (hc : c = r.constructor) (hi : xs[r.position]? = some (some a))
    (ha : a.interpret ι η = some x) (hx : x.sort = r.result) :
    (Term.field r (.dataValue c xs)).interpret ι η = a.interpret ι η := by
  rw [Term.interpret_constructed_field_eq hc hi, ha]
  simp [hx]

/-- 観測を sort へそろえる。 -/
def Observation.atSort (s : «Sort») (o : Observation) : Observation :=
  if o.sort = s then o else Observation.default s

/-- 欄を sort を確かめずに取る。 -/
def Observation.projectFieldRaw (r : FieldRef) : Observation → Observation
  | .dataValue c xs =>
      if c = r.constructor then
        match xs[r.position]? with
        | some (some x) => x
        | _ => Observation.default r.result
      else Observation.default r.result
  | _ => Observation.default r.result

/-- 射影の列を順に適用する（結果の sort を確かめる版）。 -/
def projPathObs : List FieldRef → Observation → Observation
  | [], o => o
  | r :: rs, o => projPathObs rs (o.projectField r)

theorem projectPath_some_projPathObs (rs : List FieldRef) (o : Observation) :
    projectPath rs (some o) = some (projPathObs rs o) := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih => simp only [projectPath, projPathObs]; exact ih _

/-- 射影の列を順に適用する（確かめない版）。 -/
def projPathRaw : List FieldRef → Observation → Observation
  | [], o => o
  | r :: rs, o => projPathRaw rs (o.projectFieldRaw r)

/-- data の観測へそろえる。 -/
def normalizeData (o : Option Observation) : Observation :=
  match o with
  | some v => v.atSort .data
  | none => Observation.default .data

mutual
  /-- 深い見方。射影の列で構成子の値に至るとき、その欄の項を再帰に見る。
  戻り値が `none` のときは構文上その構成子の値に至らない。 -/
  def dataSeeView (ι : SymbolModel) (η : ObservationEnvModel) : List FieldRef → Term → Option Observation
    | rs, .field r t => dataSeeView ι η (r :: rs) t
    | [], .dataValue c xs => some (.dataValue c (dataViewSlots ι η xs))
    | r :: rs, .dataValue c xs =>
        if c = r.constructor then
          match dataViewSlot ι η rs xs r.position with
          | some o => if o.sort = r.result then some o else none
          | none => none
        else none
    | _ :: _, _ => none
    | [], _ => none
  def dataViewSlots (ι : SymbolModel) (η : ObservationEnvModel) : List (Option Term) → List (Option Observation)
    | [] => []
    | none :: xs => none :: dataViewSlots ι η xs
    | some t :: xs => (match dataSeeView ι η [] t with
        | some o => some o
        | none => t.interpret ι η) :: dataViewSlots ι η xs
  def dataViewSlot (ι : SymbolModel) (η : ObservationEnvModel) (rs : List FieldRef) :
      List (Option Term) → Nat → Option Observation
    | some a :: _, 0 => dataSeeView ι η rs a
    | none :: _, 0 | [], _ => none
    | _ :: xs, i + 1 => dataViewSlot ι η rs xs i
end

/-- 深い見方。構文で構成子の値に至る項は欄を再帰に読み、他は解釈である。 -/
def dataViewG (ι : SymbolModel) (η : ObservationEnvModel) (t : Term) : Option Observation :=
  match dataSeeView ι η [] t with
  | some o => some o
  | none => t.interpret ι η

/-- data の見方。 -/
def dataSeeG (ι : SymbolModel) (η : ObservationEnvModel) (t : Term) : Observation :=
  normalizeData (dataViewG ι η t)

mutual
  /-- `dataSeeG` から射影の列をたどる値。構成子の値の欄は項の側からたどる。 -/
  def dataPathProj (ι : SymbolModel) (η : ObservationEnvModel) : List FieldRef → Term → Observation
    | rs, .field r t => dataPathProj ι η (r :: rs) t
    | [], t => (dataViewG ι η t).getD (Observation.default .data)
    | r :: rs, .dataValue c xs =>
        if c = r.constructor then
          match dataPathProjSlot ι η rs xs r.position with
          | some o => o
          | none => Observation.default (fieldPathLastResult (r :: rs))
        else Observation.default (fieldPathLastResult (r :: rs))
    | rs, t => projPathObs rs (dataSeeG ι η t)
  def dataPathProjSlot (ι : SymbolModel) (η : ObservationEnvModel) (rs : List FieldRef) :
      List (Option Term) → Nat → Option Observation
    | some a :: _, 0 => some (dataPathProj ι η rs a)
    | none :: _, 0 | [], _ => none
    | _ :: xs, i + 1 => dataPathProjSlot ι η rs xs i
end

/-- 射影の列で項を欄の項へたどる関係。 -/
inductive ChainResolves : List FieldRef → Term → Term → Prop where
  | nil {t} : ChainResolves [] t t
  | field {r rs t u} : ChainResolves (r :: rs) t u → ChainResolves rs (.field r t) u
  | data {r rs c xs a u} : c = r.constructor → xs[r.position]? = some (some a) →
      ChainResolves rs a u → ChainResolves (r :: rs) (.dataValue c xs) u

mutual
  /-- 射影の列でたどる欄の項。 -/
  def chainSlotTerm? : List FieldRef → Term → Option Term
    | rs, .field r t => chainSlotTerm? (r :: rs) t
    | [], t => some t
    | r :: rs, .dataValue c xs =>
        if c = r.constructor then chainSlotInList rs xs r.position else none
    | _ :: _, _ => none
  def chainSlotInList (rs : List FieldRef) : List (Option Term) → Nat → Option Term
    | some a :: _, 0 => chainSlotTerm? rs a
    | none :: _, 0 | [], _ => none
    | _ :: xs, i + 1 => chainSlotInList rs xs i
end

mutual
  theorem Term.interpret_congr {t : Term} {η ξ : ObservationEnvModel}
      (h : t.VarsIn (fun i => η i = ξ i)) : t.interpret ι η = t.interpret ι ξ := by
    cases t
    case field r t =>
      exact interpretPath_congr (rs := [r]) h
    all_goals
      simp only [Term.VarsIn] at h
      simp only [Term.interpret] <;> first
      | rfl
      | exact h
      | rw [Term.interpret_congr h]
      | rw [Term.interpret_congr h.1, Term.interpret_congr h.2]
      | rw [interpretSlots_congr h]
      | rw [interpretSlots_congr h.1, interpretSlots_congr h.2]
      | rw [symArgs_congr h]
  termination_by structural t

  private theorem symArgs_congr {ss : List SortSlot} {xs : List (Option Term)} {η ξ : ObservationEnvModel}
      (h : varsInSlots (fun i => η i = ξ i) xs) : symArgs ι η ss xs = symArgs ι ξ ss xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none => simp only [symArgs]; rw [symArgs_congr h.2]
      | some t =>
        simp only [symArgs]
        rw [Term.interpret_congr (t := t) h.1, symArgs_congr h.2]
  termination_by structural xs

  private theorem interpretSlots_congr {xs : List (Option Term)} {η ξ : ObservationEnvModel}
      (h : varsInSlots (fun i => η i = ξ i) xs) : interpretSlots ι η xs = interpretSlots ι ξ xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none => exact congrArg (none :: ·) (interpretSlots_congr h.2)
      | some t =>
        simp only [interpretSlots]
        rw [Term.interpret_congr (t := t) h.1, interpretSlots_congr h.2]
  termination_by structural xs

  theorem interpretPath_congr {t : Term} {rs : List FieldRef} {η ξ : ObservationEnvModel}
      (h : t.VarsIn (fun i => η i = ξ i)) :
      interpretPath ι η rs t = interpretPath ι ξ rs t := by
    cases t with
    | field r t => exact interpretPath_congr (rs := r :: rs) h
    | dataValue c xs =>
      cases rs with
      | nil =>
        exact congrArg (fun ys => some (Observation.dataValue c ys)) (interpretSlots_congr h)
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [interpretPath, hc, ↓reduceIte]
          rw [interpretPathSlot_congr h r.position]
        · simp [interpretPath, hc]
    | add a b =>
      simp only [Term.VarsIn] at h
      simp only [interpretPath, Term.interpret_congr h.1, Term.interpret_congr h.2]
    | measure m t =>
      simp only [interpretPath]
      rw [Term.interpret_congr (t := t) h]
    | neg a =>
      simp only [interpretPath]
      rw [Term.interpret_congr (t := a) h]
    | scale c a =>
      simp only [interpretPath]
      rw [Term.interpret_congr (t := a) h]
    | var i => exact congrArg (projectPath rs) h
    | listValue xs =>
      simp only [interpretPath]
      rw [interpretSlots_congr h]
    | setValue xs =>
      simp only [interpretPath]
      rw [interpretSlots_congr h]
    | mapValue ks vs =>
      simp only [Term.VarsIn] at h
      simp only [interpretPath]
      rw [interpretSlots_congr h.1, interpretSlots_congr h.2]
    | app f sig xs =>
      simp only [Term.VarsIn] at h
      simp only [interpretPath]
      rw [symArgs_congr h]
    | _ => rfl
  termination_by structural t

  private theorem interpretFieldSlot_congr {xs : List (Option Term)} {η ξ : ObservationEnvModel}
      (h : varsInSlots (fun i => η i = ξ i) xs) (i : Nat) :
      interpretFieldSlot ι η xs i = interpretFieldSlot ι ξ xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero =>
        cases x with
        | none => rfl
        | some t => exact congrArg some (Term.interpret_congr (t := t) h.1)
      | succ i =>
        cases x <;> simpa only [interpretFieldSlot] using interpretFieldSlot_congr (xs := xs) h.2 i
  termination_by structural xs

  private theorem interpretPathSlot_congr {xs : List (Option Term)} {rs : List FieldRef}
      {η ξ : ObservationEnvModel}
      (h : varsInSlots (fun i => η i = ξ i) xs) (i : Nat) :
      interpretPathSlot ι η rs xs i = interpretPathSlot ι ξ rs xs i := by
    cases xs with
    | nil => simp only [interpretPathSlot]
    | cons x xs =>
      cases i with
      | zero =>
        cases x with
        | none => simp only [interpretPathSlot]
        | some a =>
          cases rs with
          | nil => exact congrArg some (Term.interpret_congr (t := a) h.1)
          | cons r rs =>
            have heq : a.interpret ι η = a.interpret ι ξ := Term.interpret_congr h.1
            have hpath : interpretPath ι η rs a = interpretPath ι ξ rs a :=
              interpretPath_congr h.1
            simp only [interpretPathSlot]
            rw [heq, hpath]
      | succ i =>
        cases x <;> simpa only [interpretPathSlot] using interpretPathSlot_congr (rs := rs) h.2 i
  termination_by structural xs
end

/-! 記号の適用を含まない項の全域のモデルの値は、記号の意味に依らない。 -/
mutual
  theorem Term.interpret_model_irrel {t : Term} {η : ObservationEnvModel} {ι' : SymbolModel}
      (h : t.noApp = true) : t.interpret ι η = t.interpret ι' η := by
    cases t
    case field r t =>
      exact interpretPath_model_irrel (rs := [r]) (by simpa only [Term.noApp] using h)
    case app => simp [Term.noApp] at h
    all_goals
      simp only [Term.noApp, Bool.and_eq_true] at h
      simp only [Term.interpret] <;> first
      | rfl
      | rw [Term.interpret_model_irrel h]
      | rw [Term.interpret_model_irrel h.1, Term.interpret_model_irrel h.2]
      | rw [interpretSlots_model_irrel h]
      | rw [interpretSlots_model_irrel h.1, interpretSlots_model_irrel h.2]
  termination_by structural t

  private theorem interpretSlots_model_irrel {xs : List (Option Term)} {η : ObservationEnvModel}
      {ι' : SymbolModel} (h : noAppSlots xs = true) : interpretSlots ι η xs = interpretSlots ι' η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [noAppSlots, Bool.and_eq_true] at h
      cases x with
      | none => exact congrArg (none :: ·) (interpretSlots_model_irrel h.2)
      | some t =>
        simp only [interpretSlots]
        rw [Term.interpret_model_irrel (t := t) h.1, interpretSlots_model_irrel h.2]
  termination_by structural xs

  theorem interpretPath_model_irrel {t : Term} {rs : List FieldRef} {η : ObservationEnvModel}
      {ι' : SymbolModel} (h : t.noApp = true) :
      interpretPath ι η rs t = interpretPath ι' η rs t := by
    cases t with
    | field r t => exact interpretPath_model_irrel (rs := r :: rs) (by simpa only [Term.noApp] using h)
    | dataValue c xs =>
      simp only [Term.noApp] at h
      cases rs with
      | nil =>
        exact congrArg (fun ys => some (Observation.dataValue c ys)) (interpretSlots_model_irrel h)
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [interpretPath, hc, ↓reduceIte]
          rw [interpretPathSlot_model_irrel h r.position]
        · simp [interpretPath, hc]
    | add a b =>
      simp only [Term.noApp, Bool.and_eq_true] at h
      simp only [interpretPath]
      rw [Term.interpret_model_irrel (ι' := ι') h.1, Term.interpret_model_irrel (ι' := ι') h.2]
    | measure m t =>
      simp only [Term.noApp] at h
      simp only [interpretPath]
      rw [Term.interpret_model_irrel (t := t) h]
    | neg a =>
      simp only [Term.noApp] at h
      simp only [interpretPath]
      rw [Term.interpret_model_irrel (t := a) h]
    | scale c a =>
      simp only [Term.noApp] at h
      simp only [interpretPath]
      rw [Term.interpret_model_irrel (t := a) h]
    | listValue xs =>
      simp only [Term.noApp] at h
      simp only [interpretPath]
      rw [interpretSlots_model_irrel h]
    | setValue xs =>
      simp only [Term.noApp] at h
      simp only [interpretPath]
      rw [interpretSlots_model_irrel h]
    | mapValue ks vs =>
      simp only [Term.noApp, Bool.and_eq_true] at h
      simp only [interpretPath]
      rw [interpretSlots_model_irrel h.1, interpretSlots_model_irrel h.2]
    | app => simp [Term.noApp] at h
    | _ => rfl
  termination_by structural t

  private theorem interpretPathSlot_model_irrel {xs : List (Option Term)} {rs : List FieldRef}
      {η : ObservationEnvModel} {ι' : SymbolModel}
      (h : noAppSlots xs = true) (i : Nat) :
      interpretPathSlot ι η rs xs i = interpretPathSlot ι' η rs xs i := by
    cases xs with
    | nil => simp only [interpretPathSlot]
    | cons x xs =>
      simp only [noAppSlots, Bool.and_eq_true] at h
      cases i with
      | zero =>
        cases x with
        | none => simp only [interpretPathSlot]
        | some a =>
          cases rs with
          | nil => exact congrArg some (Term.interpret_model_irrel (t := a) h.1)
          | cons r rs =>
            have heq : a.interpret ι η = a.interpret ι' η := Term.interpret_model_irrel h.1
            have hpath : interpretPath ι η rs a = interpretPath ι' η rs a :=
              interpretPath_model_irrel h.1
            simp only [interpretPathSlot]
            rw [heq, hpath]
      | succ i =>
        cases x <;> simpa only [interpretPathSlot] using interpretPathSlot_model_irrel (rs := rs) h.2 i
  termination_by structural xs
end

mutual
  theorem dataSeeView_congr {η ξ : ObservationEnvModel} {rs : List FieldRef} {t : Term}
      (h : t.VarsIn (fun i => η i = ξ i)) :
      dataSeeView ι η rs t = dataSeeView ι ξ rs t := by
    cases t with
    | field r t => exact dataSeeView_congr (rs := r :: rs) h
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [dataSeeView]
        rw [dataViewSlots_congr h]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [dataSeeView, hc, ↓reduceIte]
          rw [dataViewSlot_congr h r.position]
        · simp [dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  private theorem dataViewSlots_congr {η ξ : ObservationEnvModel} {xs : List (Option Term)}
      (h : varsInSlots (fun i => η i = ξ i) xs) :
      dataViewSlots ι η xs = dataViewSlots ι ξ xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [dataViewSlots]
        rw [dataViewSlots_congr h.2]
      | some t =>
        simp only [dataViewSlots]
        rw [dataSeeView_congr h.1, Term.interpret_congr h.1, dataViewSlots_congr h.2]
  termination_by structural xs

  private theorem dataViewSlot_congr {η ξ : ObservationEnvModel} {rs : List FieldRef}
      {xs : List (Option Term)}
      (h : varsInSlots (fun i => η i = ξ i) xs) (i : Nat) :
      dataViewSlot ι η rs xs i = dataViewSlot ι ξ rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero =>
        cases x with
        | none => rfl
        | some a => exact dataSeeView_congr h.1
      | succ i =>
        cases x <;> simpa only [dataViewSlot] using dataViewSlot_congr h.2 i
  termination_by structural xs
end

mutual
  theorem dataSeeView_model_irrel {η : ObservationEnvModel} {ι' : SymbolModel} {rs : List FieldRef}
      {t : Term} (h : t.noApp = true) :
      dataSeeView ι η rs t = dataSeeView ι' η rs t := by
    cases t with
    | field r t => exact dataSeeView_model_irrel (rs := r :: rs) (by simpa only [Term.noApp] using h)
    | dataValue c xs =>
      simp only [Term.noApp] at h
      cases rs with
      | nil =>
        simp only [dataSeeView]
        rw [dataViewSlots_model_irrel h]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [dataSeeView, hc, ↓reduceIte]
          rw [dataViewSlot_model_irrel h r.position]
        · simp [dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  private theorem dataViewSlots_model_irrel {η : ObservationEnvModel} {ι' : SymbolModel}
      {xs : List (Option Term)} (h : noAppSlots xs = true) :
      dataViewSlots ι η xs = dataViewSlots ι' η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [noAppSlots, Bool.and_eq_true] at h
      cases x with
      | none =>
        simp only [dataViewSlots]
        rw [dataViewSlots_model_irrel h.2]
      | some t =>
        simp only [dataViewSlots]
        rw [dataSeeView_model_irrel h.1, Term.interpret_model_irrel h.1, dataViewSlots_model_irrel h.2]
  termination_by structural xs

  private theorem dataViewSlot_model_irrel {η : ObservationEnvModel} {ι' : SymbolModel}
      {rs : List FieldRef} {xs : List (Option Term)}
      (h : noAppSlots xs = true) (i : Nat) :
      dataViewSlot ι η rs xs i = dataViewSlot ι' η rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [noAppSlots, Bool.and_eq_true] at h
      cases i with
      | zero =>
        cases x with
        | none => rfl
        | some a => exact dataSeeView_model_irrel h.1
      | succ i =>
        cases x <;> simpa only [dataViewSlot] using dataViewSlot_model_irrel h.2 i
  termination_by structural xs
end

theorem dataSeeG_model_irrel {η : ObservationEnvModel} {ι' : SymbolModel} {t : Term}
    (h : t.noApp = true) : dataSeeG ι η t = dataSeeG ι' η t := by
  simp only [dataSeeG, dataViewG, dataSeeView_model_irrel (ι' := ι') h, Term.interpret_model_irrel (ι' := ι') h]

theorem dataViewG_congr {η ξ : ObservationEnvModel} {t : Term}
    (h : t.VarsIn (fun i => η i = ξ i)) : dataViewG ι η t = dataViewG ι ξ t := by
  cases hs : dataSeeView ι η [] t with
  | none =>
    have hs' : dataSeeView ι ξ [] t = none := by rw [← dataSeeView_congr h]; exact hs
    simp [dataViewG, hs, hs', Term.interpret_congr h]
  | some o =>
    have hs' : dataSeeView ι ξ [] t = some o := by rw [← dataSeeView_congr h]; exact hs
    simp [dataViewG, hs, hs']

theorem dataViewG_eq_none_imp {η : ObservationEnvModel} {t : Term}
    (h : dataViewG ι η t = none) : t.interpret ι η = none := by
  cases hv : dataSeeView ι η [] t with
  | some deep => simp [dataViewG, hv] at h
  | none => simpa [dataViewG, hv] using h

theorem dataSeeG_congr {η ξ : ObservationEnvModel} {t : Term}
    (h : t.VarsIn (fun i => η i = ξ i)) : dataSeeG ι η t = dataSeeG ι ξ t := by
  simp only [dataSeeG, dataViewG_congr h]

theorem Term.interpret_closed {t : Term} (h : t.Closed) (η : ObservationEnvModel) :
    t.interpret ι η = t.interpret ι (fun _ => none) :=
  Term.interpret_congr (Term.varsIn_mono h (fun _ hi => by omega))

theorem interpretSlots_lookup (η : ObservationEnvModel) (xs : List (Option Term)) (i : Nat) :
    (interpretSlots ι η xs)[i]? = xs[i]?.map (fun x => x.bind (Term.interpret ι η)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [interpretSlots, ih]

theorem observeSlots_lookup (η : ObservationEnvModel) (xs : List (Option Term)) (i : Nat) :
    (observeSlots η xs)[i]? = xs[i]?.map (fun x => x.bind (Term.observe η)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [observeSlots, ih]

/-- 部分的な観測の欄の取り出し。 -/
def projectObserveOption (r : FieldRef) : Option Observation → Option Observation
  | some (.dataValue c xs) =>
      if c != r.constructor then none else
        match xs[r.position]? with
        | some (some x) => if x.sort = r.result then some x else none
        | _ => none
  | _ => none

/-- 部分的な観測へ射影の列を順に適用する。 -/
def projectObservePath : List FieldRef → Option Observation → Option Observation
  | [], o => o
  | r :: rs, o => projectObservePath rs (projectObserveOption r o)

theorem projectObservePath_none (rs : List FieldRef) :
    projectObservePath rs none = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [projectObservePath, projectObserveOption, ih]

theorem field_observe_eq {r : FieldRef} {t : Term} {η : ObservationEnvModel} :
    (Term.field r t).observe η = projectObserveOption r (t.observe η) := by
  cases ht : t.observe η with
  | none => simp [Term.observe, ht, projectObserveOption]
  | some v =>
    cases v with
    | dataValue c xs =>
      cases hpos : xs[r.position]? with
      | none => simp [Term.observe, ht, projectObserveOption, hpos]
      | some slot => cases slot <;> simp [Term.observe, ht, projectObserveOption, hpos]
    | _ => simp [Term.observe, ht, projectObserveOption]

theorem fieldPathWrap_observe_eq {rs : List FieldRef} {t : Term} {η : ObservationEnvModel} :
    (fieldPathWrap rs t).observe η = projectObservePath rs (t.observe η) := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    show (fieldPathWrap rs (.field r t)).observe η =
      projectObservePath rs (projectObserveOption r (t.observe η))
    rw [ih, field_observe_eq]

theorem projectObserveOption_projectField {r : FieldRef} {v x : Observation}
    (h : projectObserveOption r (some v) = some x) : v.projectField r = x := by
  cases v with
  | dataValue c xs =>
    by_cases hc : c = r.constructor
    · cases hx : xs[r.position]? with
      | none => simp [projectObserveOption, hc, hx] at h
      | some y =>
        cases y with
        | none => simp [projectObserveOption, hc, hx] at h
        | some y =>
          by_cases hs : y.sort = r.result
          · simp [projectObserveOption, Observation.projectField, hc, hx, hs] at h ⊢
            exact h
          · simp [projectObserveOption, hc, hx, hs] at h
    · simp [projectObserveOption, hc] at h
  | _ => simp [projectObserveOption] at h

theorem projectPath_eq_of_projectObservePath_some {rs : List FieldRef}
    {v o : Observation}
    (h : projectObservePath rs (some v) = some o) :
    projectPath rs (some v) = some o := by
  induction rs generalizing v o with
  | nil => exact h
  | cons r rs ih =>
    simp only [projectObservePath] at h
    cases hstep : projectObserveOption r (some v) with
    | none =>
      rw [hstep, projectObservePath_none] at h
      cases h
    | some x =>
      rw [hstep] at h
      have hx := projectObserveOption_projectField hstep
      simp only [projectPath]
      rw [hx]
      exact ih h

theorem Observation.projectField_default (s : «Sort») (r : FieldRef) :
    (Observation.default s).projectField r = Observation.default r.result := by
  cases s with
  | target k => cases k <;> simp [Observation.projectField, Observation.default]
  | _ => simp [Observation.projectField, Observation.default]

theorem projectPath_default {rs : List FieldRef} (h : rs ≠ [])
    (s : «Sort») :
    projectPath rs (some (Observation.default s)) =
      some (Observation.default (fieldPathLastResult rs)) := by
  induction rs generalizing s with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    cases rs with
    | nil => simp [projectPath, Observation.projectField_default, fieldPathLastResult]
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      simpa [projectPath, Observation.projectField_default, fieldPathLastResult] using
        ih (s := r.result) hne

theorem projectPath_none_default {rs : List FieldRef} (h : rs ≠ []) :
    projectPath rs none = some (Observation.default (fieldPathLastResult rs)) := by
  induction rs with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    cases rs with
    | nil => simp [projectPath, fieldPathLastResult]
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      simpa [projectPath, fieldPathLastResult] using projectPath_default hne r.result

theorem interpretPath_other {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r t', t ≠ .field r t') (hd : ∀ c xs, t ≠ .dataValue c xs)
    (rs : List FieldRef) :
    interpretPath ι η rs t = projectPath rs (t.interpret ι η) := by
  cases t <;> first
    | exact False.elim (hf _ _ rfl)
    | exact False.elim (hd _ _ rfl)
    | rfl

theorem projectPath_cons_isSome (r : FieldRef) (rs : List FieldRef) (o : Option Observation) :
    (projectPath (r :: rs) o).isSome := by
  simp only [projectPath, projectPath_some_projPathObs, Option.isSome_some]

private theorem interpretPathSlot_some_isSome {η : ObservationEnvModel} {r : FieldRef}
    {rs : List FieldRef} :
    ∀ {xs : List (Option Term)} {i : Nat} {res : Option Observation},
    (∀ a, some a ∈ xs → ∀ r' rs', (interpretPath ι η (r' :: rs') a).isSome) →
    interpretPathSlot ι η (r :: rs) xs i = some res → res.isSome
  | [], _, _, _, h => by simp [interpretPathSlot] at h
  | none :: _, 0, _, _, h => by simp [interpretPathSlot] at h
  | some a :: _, 0, _, hm, h => by
      simp only [interpretPathSlot, Option.some.injEq] at h
      subst h
      rcases ha : a.interpret ι η with _ | y
      · simp
      · by_cases hy : y.sort = r.result
        · simp only [hy, ↓reduceIte]
          cases rs with
          | nil => simp [interpretPath_nil, ha]
          | cons r2 rs2 => exact hm a (by simp) r2 rs2
        · simp [hy]
  | _ :: _, _ + 1, _, hm, h => by
      simp only [interpretPathSlot] at h
      exact interpretPathSlot_some_isSome (fun a ha => hm a (List.mem_cons_of_mem _ ha)) h

/-- 空でない射影の列を当てた項の解釈は、常に値を持つ（欄の値が無いときも既定値にそろえるため）。 -/
theorem interpretPath_cons_isSome {η : ObservationEnvModel} (t : Term) (r : FieldRef)
    (rs : List FieldRef) : (interpretPath ι η (r :: rs) t).isSome := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t r rs with
  | ind n ih =>
    cases t with
    | field r' t' =>
      simp only [interpretPath]
      exact ih (sizeOf t') (by simp at hn; omega) t' r' (r :: rs) rfl
    | dataValue c xs =>
      simp only [interpretPath]
      split
      · have hm : ∀ a, some a ∈ xs → ∀ r' rs', (interpretPath ι η (r' :: rs') a).isSome := by
          intro a ha r' rs'
          have hlt := List.sizeOf_lt_of_mem ha
          exact ih (sizeOf a) (by simp at hlt hn; omega) a r' rs' rfl
        cases h : interpretPathSlot ι η (r :: rs) xs r.position with
        | none => simp
        | some res => simpa using interpretPathSlot_some_isSome hm h
      · simp
    | _ => first
      | (simp only [interpretPath]; exact projectPath_cons_isSome _ _ _)
      | simp [interpretPath, projectPath_some_projPathObs]

/-- 解釈が値を持たない項は、値の無い変数か、記号の適用である。 -/
theorem Term.interpret_eq_none {η : ObservationEnvModel} {t : Term} (h : t.interpret ι η = none) :
    (∃ i, t = .var i ∧ η i = none) ∨ ∃ f sig xs, t = .app f sig xs := by
  cases t with
  | var i => exact .inl ⟨i, rfl, h⟩
  | app f sig xs => exact .inr ⟨f, sig, xs, rfl⟩
  | field r t' =>
    have := interpretPath_cons_isSome (ι := ι) (η := η) t' r []
    simp only [Term.interpret] at h
    simp [h] at this
  | _ => simp [Term.interpret] at h

/-- 解釈が値を持たない項に空でない射影の列を当てると、最外の欄の sort の既定値になる。 -/
theorem interpretPath_cons_of_interpret_none {η : ObservationEnvModel} {t : Term}
    (h : t.interpret ι η = none) (rs : List FieldRef) (hrs : rs ≠ []) :
    interpretPath ι η rs t = some (Observation.default (fieldPathLastResult rs)) := by
  rcases Term.interpret_eq_none h with ⟨i, rfl, hi⟩ | ⟨f, sig, xs, rfl⟩
  · simp only [interpretPath, hi]
    exact projectPath_none_default hrs
  · simp only [Term.interpret] at h
    simp only [interpretPath, h]
    exact projectPath_none_default hrs

/-- 欄の項の解釈が値を持たないとき、空でない続きの射影の列では基準と同じ値を読む。 -/
theorem interpretPathSlot_lookup_cons_none_of_ne {η : ObservationEnvModel}
    {r : FieldRef} {rs : List FieldRef} {xs : List (Option Term)} {i : Nat} {a : Term}
    (h : xs[i]? = some (some a)) (ha : a.interpret ι η = none) (hrs : rs ≠ []) :
    interpretPathSlot ι η (r :: rs) xs i = some (interpretPath ι η rs a) := by
  rw [interpretPathSlot_lookup_cons_none h ha, interpretPath_cons_of_interpret_none ha rs hrs]
  cases rs with
  | nil => exact absurd rfl hrs
  | cons r2 rs2 => simp [fieldPathLastResult]

theorem Observation.default_sort (s : «Sort») : (Observation.default s).sort = s := by
  cases s with
  | target k => cases k <;> rfl
  | _ => rfl

theorem Observation.atSort_sort (s : «Sort») (o : Observation) : (o.atSort s).sort = s := by
  unfold Observation.atSort
  split
  · assumption
  · exact Observation.default_sort s

theorem normalizeData_sort (o : Option Observation) : (normalizeData o).sort = .data := by
  cases o with
  | none => exact Observation.default_sort .data
  | some v => exact Observation.atSort_sort .data v

theorem normalizeData_eq_self {o : Option Observation} {v : Observation}
    (h : normalizeData o = v) (hv : v.sort = .data) : normalizeData (some v) = v := by
  simp [normalizeData, Observation.atSort, hv]

theorem normalizeData_idem (o : Option Observation) :
    normalizeData (some (normalizeData o)) = normalizeData o :=
  normalizeData_eq_self rfl (normalizeData_sort o)

theorem normalizeData_default (s : «Sort») :
    normalizeData (some (Observation.default s)) = Observation.default .data := by
  cases s with
  | target k => cases k <;> simp [normalizeData, Observation.atSort, Observation.default_sort]
  | _ => simp [normalizeData, Observation.atSort, Observation.default_sort]

theorem dataSeeG_sort {η : ObservationEnvModel} (t : Term) : (dataSeeG ι η t).sort = .data :=
  normalizeData_sort _

theorem Observation.projectField_sort (o : Observation) (r : FieldRef) :
    (o.projectField r).sort = r.result := by
  cases o with
  | dataValue c xs =>
    by_cases hc : c = r.constructor
    · cases hx : xs[r.position]? with
      | none => simp [Observation.projectField, hc, hx, Observation.default_sort]
      | some y =>
        cases y with
        | none => simp [Observation.projectField, hc, hx, Observation.default_sort]
        | some y =>
          by_cases hs : y.sort = r.result <;>
            simp [Observation.projectField, hc, hx, hs, Observation.default_sort]
    · simp [Observation.projectField, hc, Observation.default_sort]
  | _ => simp [Observation.projectField, Observation.default_sort]

theorem Observation.projectField_of_sort_ne {o : Observation} (h : o.sort ≠ .data) (r : FieldRef) :
    o.projectField r = Observation.default r.result := by
  cases o with
  | dataValue c xs => simp [Observation.sort] at h
  | _ => rfl

theorem Observation.projectFieldRaw_default (s : «Sort») (r : FieldRef) :
    (Observation.default s).projectFieldRaw r = Observation.default r.result := by
  cases s with
  | target k => cases k <;> simp [Observation.projectFieldRaw, Observation.default]
  | _ => simp [Observation.projectFieldRaw, Observation.default]

theorem Observation.projectFieldRaw_of_sort_ne {o : Observation} (h : o.sort ≠ .data)
    (r : FieldRef) :
    o.projectFieldRaw r = Observation.default r.result := by
  cases o with
  | dataValue c xs => simp [Observation.sort] at h
  | _ => rfl

theorem projPathObs_sort {rs : List FieldRef} (h : rs ≠ []) (o : Observation) :
    (projPathObs rs o).sort = fieldPathLastResult rs := by
  induction rs generalizing o with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    cases rs with
    | nil => simp [projPathObs, Observation.projectField_sort, fieldPathLastResult]
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      simpa [projPathObs, fieldPathLastResult] using ih hne (o.projectField r)

theorem projPathObs_default {rs : List FieldRef} (h : rs ≠ []) (s : «Sort») :
    projPathObs rs (Observation.default s) = Observation.default (fieldPathLastResult rs) := by
  induction rs generalizing s with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    cases rs with
    | nil => simp [projPathObs, Observation.projectField_default, fieldPathLastResult]
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      simpa [projPathObs, Observation.projectField_default, fieldPathLastResult] using
        ih (s := r.result) hne

theorem projPathObs_of_sort_ne {rs : List FieldRef} (h : rs ≠ []) {o : Observation}
    (ho : o.sort ≠ .data) :
    projPathObs rs o = Observation.default (fieldPathLastResult rs) := by
  cases rs with
  | nil => exact absurd rfl h
  | cons r rs =>
    have h1 : projPathObs (r :: rs) o = projPathObs rs (Observation.default r.result) := by
      simp [projPathObs, Observation.projectField_of_sort_ne ho]
    rw [h1]
    cases rs with
    | nil => rfl
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      rw [projPathObs_default hne]
      rfl

theorem projPathObs_normalize {rs : List FieldRef} (h : rs ≠ []) (y : Observation) :
    projPathObs rs (normalizeData (some y)) = projPathObs rs y := by
  by_cases hy : y.sort = .data
  · simp [normalizeData, Observation.atSort, hy]
  · have hnorm : normalizeData (some y) = Observation.default .data := by
      simp [normalizeData, Observation.atSort, hy]
    rw [hnorm, projPathObs_default h, projPathObs_of_sort_ne h hy]

theorem projPathRaw_default {rs : List FieldRef} (h : rs ≠ []) (s : «Sort») :
    projPathRaw rs (Observation.default s) = Observation.default (fieldPathLastResult rs) := by
  induction rs generalizing s with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    cases rs with
    | nil => simp [projPathRaw, Observation.projectFieldRaw_default, fieldPathLastResult]
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      simpa [projPathRaw, Observation.projectFieldRaw_default, fieldPathLastResult] using
        ih (s := r.result) hne

theorem projPathRaw_of_sort_ne {rs : List FieldRef} (h : rs ≠ []) {o : Observation}
    (ho : o.sort ≠ .data) :
    projPathRaw rs o = Observation.default (fieldPathLastResult rs) := by
  cases rs with
  | nil => exact absurd rfl h
  | cons r rs =>
    have h1 : projPathRaw (r :: rs) o = projPathRaw rs (Observation.default r.result) := by
      simp [projPathRaw, Observation.projectFieldRaw_of_sort_ne ho]
    rw [h1]
    cases rs with
    | nil => rfl
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      rw [projPathRaw_default hne]
      rfl

theorem fieldPathLastResult_append_singleton (rs : List FieldRef) (r : FieldRef) :
    fieldPathLastResult (rs ++ [r]) = r.result := by
  induction rs with
  | nil => rfl
  | cons r0 rs ih =>
    cases rs with
    | nil => rfl
    | cons r2 rs => exact ih

theorem projectPath_append_singleton (rs : List FieldRef) (r : FieldRef)
    (o : Option Observation) :
    projectPath (rs ++ [r]) o = projectPath [r] (projectPath rs o) := by
  induction rs generalizing o with
  | nil => rfl
  | cons r0 rs ih =>
    simp only [List.cons_append, projectPath]
    exact ih _

theorem dataViewSlot_lookup {η : ObservationEnvModel} {rs : List FieldRef}
    (xs : List (Option Term)) (i : Nat) :
    dataViewSlot ι η rs xs i =
      match xs[i]? with
      | some (some a) => dataSeeView ι η rs a
      | _ => none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [dataViewSlot, ih]

theorem dataViewSlots_lookup {η : ObservationEnvModel}
    (xs : List (Option Term)) (i : Nat) :
    (dataViewSlots ι η xs)[i]? = xs[i]?.map (fun o => o.bind (dataViewG ι η)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [dataViewSlots, dataViewG, ih]

theorem interpretPathSlot_eq_none {η : ObservationEnvModel} {rs : List FieldRef}
    {xs : List (Option Term)} {i : Nat} (h : ∀ a, xs[i]? ≠ some (some a)) :
    interpretPathSlot ι η rs xs i = none := by
  induction xs generalizing i with
  | nil => simp only [interpretPathSlot]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | none => simp only [interpretPathSlot]
      | some a => exact (h a rfl).elim
    | succ i =>
      cases x <;> simpa only [interpretPathSlot] using
        ih (fun a ha => h a (by simpa using ha))

theorem dataSeeView_cons_dataValue_some {η : ObservationEnvModel}
    {r : FieldRef} {rs : List FieldRef} {c : ConName} {xs : List (Option Term)}
    {o : Observation}
    (hv : dataSeeView ι η (r :: rs) (.dataValue c xs) = some o) :
    c = r.constructor ∧ ∃ a o', xs[r.position]? = some (some a) ∧
      dataSeeView ι η rs a = some o' ∧ o'.sort = r.result ∧ o' = o := by
  by_cases hc : c = r.constructor
  · cases hslot : xs[r.position]? with
    | none => simp [dataSeeView, hc, dataViewSlot_lookup, hslot] at hv
    | some slot =>
      cases slot with
      | none => simp [dataSeeView, hc, dataViewSlot_lookup, hslot] at hv
      | some a =>
        cases hview : dataSeeView ι η rs a with
        | none => simp [dataSeeView, hc, dataViewSlot_lookup, hslot, hview] at hv
        | some o' =>
          by_cases hs : o'.sort = r.result
          · simp [dataSeeView, hc, dataViewSlot_lookup, hslot, hview, hs] at hv
            exact ⟨hc, a, o', rfl, hview, hs, hv⟩
          · simp [dataSeeView, hc, dataViewSlot_lookup, hslot, hview, hs] at hv
  · simp [dataSeeView, hc] at hv

theorem dataSeeView_some_sort_and_result {η : ObservationEnvModel}
    {rs : List FieldRef} {t : Term} {o : Observation}
    (hv : dataSeeView ι η rs t = some o) :
    o.sort = .data ∧ ∀ r ∈ rs, r.result = .data := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t o with
  | ind n ih =>
    cases t with
    | field r' t' =>
      simp only [dataSeeView] at hv
      obtain ⟨h1, h2⟩ := ih (sizeOf t') (by simp at hn; omega) hv rfl
      exact ⟨h1, fun r hr => h2 r (List.mem_cons_of_mem r' hr)⟩
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [dataSeeView, Option.some.injEq] at hv
        subst hv
        exact ⟨rfl, fun r hr => by simp at hr⟩
      | cons r rs =>
        obtain ⟨hc, a, o', hslot, hview, hs, rfl⟩ := dataSeeView_cons_dataValue_some (ι := ι) hv
        have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
        obtain ⟨h1, h2⟩ := ih (sizeOf a) (by simp at hlt hn; omega) hview rfl
        refine ⟨h1, fun r0 hr0 => ?_⟩
        cases hr0 with
        | head => exact hs.symm.trans h1
        | tail _ hm => exact h2 _ hm
    | _ => cases rs <;> simp [dataSeeView] at hv

theorem projectPath_some_sort {rs : List FieldRef} (hne : rs ≠ [])
    {o : Option Observation} {x : Observation} (hx : projectPath rs o = some x) :
    x.sort = fieldPathLastResult rs := by
  induction rs generalizing o x with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
    cases rs with
    | nil =>
      cases o with
      | none =>
        simp only [projectPath, Option.some.injEq] at hx
        rw [← hx]
        exact Observation.default_sort _
      | some v =>
        simp only [projectPath, Option.some.injEq] at hx
        rw [← hx]
        exact Observation.projectField_sort v r
    | cons r2 rs =>
      have hne' : (r2 :: rs) ≠ [] := by simp
      cases o with
      | none =>
        have hx' : projectPath (r2 :: rs) (some (Observation.default r.result)) = some x := hx
        exact ih hne' hx'
      | some v =>
        have hx' : projectPath (r2 :: rs) (some (v.projectField r)) = some x := hx
        exact ih hne' hx'

theorem interpretPath_some_sort {η : ObservationEnvModel} {rs : List FieldRef}
    (hne : rs ≠ []) {t : Term} {x : Observation}
    (hx : interpretPath ι η rs t = some x) :
    x.sort = fieldPathLastResult rs := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t x with
  | ind n ih =>
    cases t with
    | field r' t' =>
      cases rs with
      | nil => exact absurd rfl hne
      | cons r rs =>
        simp only [interpretPath] at hx
        exact ih (sizeOf t') (by simp at hn; omega) (rs := r' :: r :: rs) (by simp) hx rfl
    | dataValue c xs =>
      cases rs with
      | nil => exact absurd rfl hne
      | cons r rs =>
        by_cases hc : c = r.constructor
        · cases hslot : xs[r.position]? with
          | none =>
            have hnone : interpretPathSlot ι η (r :: rs) xs r.position = none :=
              interpretPathSlot_eq_none (by intro a ha; simp [hslot] at ha)
            simp [interpretPath, hc, hnone] at hx
            rw [← hx]
            exact Observation.default_sort _
          | some slot =>
            cases slot with
            | none =>
              have hnone : interpretPathSlot ι η (r :: rs) xs r.position = none :=
                interpretPathSlot_eq_none (by intro a ha; simp [hslot] at ha)
              simp [interpretPath, hc, hnone] at hx
              rw [← hx]
              exact Observation.default_sort _
            | some a =>
              cases ha : a.interpret ι η with
              | none =>
                have hslot' : interpretPathSlot ι η (r :: rs) xs r.position =
                    some (some (Observation.default (fieldPathLastResult (r :: rs)))) :=
                  interpretPathSlot_lookup_cons_none hslot ha
                simp only [interpretPath, hc, ↓reduceIte, hslot', Option.some.injEq] at hx
                rw [← hx]
                exact Observation.default_sort _
              | some y =>
                by_cases hy : y.sort = r.result
                · have hslot' : interpretPathSlot ι η (r :: rs) xs r.position =
                      some (interpretPath ι η rs a) :=
                    interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                  simp only [interpretPath, hc, ↓reduceIte, hslot'] at hx
                  cases rs with
                  | nil =>
                    simp [interpretPath_nil, ha] at hx
                    rw [← hx]
                    exact hy
                  | cons r2 rs2 =>
                    have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
                    exact ih (sizeOf a) (by simp at hlt hn; omega) (rs := r2 :: rs2) (by simp) hx rfl
                · have hslot' : interpretPathSlot ι η (r :: rs) xs r.position =
                      some (some (Observation.default (fieldPathLastResult (r :: rs)))) :=
                    interpretPathSlot_lookup_cons_of_sort_ne hslot ha hy
                  simp only [interpretPath, hc, ↓reduceIte, hslot'] at hx
                  simp at hx
                  rw [← hx]
                  exact Observation.default_sort _
        · simp [interpretPath, hc] at hx
          rw [← hx]
          exact Observation.default_sort _
    | _ =>
      rw [interpretPath_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq)] at hx
      exact projectPath_some_sort hne hx

theorem interpret_sort_data_of_dataSeeView_some {η : ObservationEnvModel}
    {rs : List FieldRef} {t : Term} {o x : Observation}
    (hv : dataSeeView ι η rs t = some o) (hx : t.interpret ι η = some x) :
    x.sort = .data := by
  cases t with
  | field r' t' =>
    have h1 : x.sort = r'.result := by
      have hx' : interpretPath ι η [r'] t' = some x := hx
      have h := interpretPath_some_sort (ι := ι) (rs := [r']) (by simp) hx'
      simpa [fieldPathLastResult] using h
    simp only [dataSeeView] at hv
    have h2 : r'.result = .data :=
      (dataSeeView_some_sort_and_result (ι := ι) hv).2 r' (by simp)
    exact h1.trans h2
  | dataValue c xs =>
    simp [Term.interpret] at hx
    subst hx
    rfl
  | _ => cases rs <;> simp [dataSeeView] at hv

theorem interpretPath_some_of_dataSeeView_some {η : ObservationEnvModel}
    {rs : List FieldRef} {t : Term} {o : Observation}
    (hv : dataSeeView ι η rs t = some o) :
    ∃ x, interpretPath ι η rs t = some x ∧ x.sort = .data := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t o with
  | ind n ih =>
    cases t with
    | field r' t' =>
      simp only [dataSeeView] at hv
      have hres : ∃ x, interpretPath ι η (r' :: rs) t' = some x ∧ x.sort = .data :=
        ih (sizeOf t') (by simp at hn; omega) hv rfl
      exact hres
    | dataValue c xs =>
      cases rs with
      | nil =>
        refine ⟨.dataValue c (interpretSlots ι η xs), ?_, rfl⟩
        simp [interpretPath_nil, Term.interpret]
      | cons r rs =>
        obtain ⟨hc, a, o', hslot, hview, hs, -⟩ := dataSeeView_cons_dataValue_some (ι := ι) hv
        have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
        obtain ⟨x, hx, hxsort⟩ := ih (sizeOf a) (by simp at hlt hn; omega) hview rfl
        refine ⟨x, ?_, hxsort⟩
        have haint_sort : ∀ y, a.interpret ι η = some y → y.sort = r.result := by
          intro y hy
          have hys : y.sort = .data := interpret_sort_data_of_dataSeeView_some hview hy
          have hos : o'.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hview).1
          exact (hys.trans hos.symm).trans hs
        cases ha : a.interpret ι η with
        | none =>
          rcases Term.interpret_eq_none ha with ⟨i, rfl, -⟩ | ⟨f, sig, ys, rfl⟩ <;>
            cases rs <;> simp [dataSeeView] at hview
        | some y =>
          have hy := haint_sort y ha
          have hslot' : interpretPathSlot ι η (r :: rs) xs r.position =
              some (interpretPath ι η rs a) :=
            interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
          simp [interpretPath, hc, hslot', hx]
    | _ => cases rs <;> simp [dataSeeView] at hv

theorem dataSeeView_prefix_some {η : ObservationEnvModel}
    {rs₀ rs : List FieldRef} {t : Term} {o : Observation}
    (hv : dataSeeView ι η (rs₀ ++ rs) t = some o) :
    ∃ o', dataSeeView ι η rs₀ t = some o' := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs₀ rs t o with
  | ind n ih =>
    cases t with
    | field r' t' =>
      simp only [dataSeeView, List.cons_append] at hv
      obtain ⟨o', ho'⟩ := ih (sizeOf t') (by simp at hn; omega) (rs₀ := r' :: rs₀) hv rfl
      exact ⟨o', ho'⟩
    | dataValue c xs =>
      cases rs₀ with
      | nil => exact ⟨.dataValue c (dataViewSlots ι η xs), by simp [dataSeeView]⟩
      | cons r0 rs₀ =>
        obtain ⟨hc, a, o', hslot, hview, hs, -⟩ := dataSeeView_cons_dataValue_some (ι := ι) hv
        have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
        obtain ⟨o'', ho''⟩ := ih (sizeOf a) (by simp at hlt hn; omega) (rs₀ := rs₀) hview rfl
        have hos : o''.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) ho'').1
        have hos' : o'.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hview).1
        have hr0 : r0.result = .data := hs.symm.trans hos'
        refine ⟨o'', ?_⟩
        simp [dataSeeView, hc, dataViewSlot_lookup, hslot, ho'', hos, hr0]
    | _ =>
      cases rs₀ with
      | nil => cases rs <;> simp [dataSeeView] at hv
      | cons r0 rs₀ => simp [List.cons_append, dataSeeView] at hv

private theorem dataPathProjSlot_lookup {η : ObservationEnvModel} {rs : List FieldRef}
    (xs : List (Option Term)) (i : Nat) :
    dataPathProjSlot ι η rs xs i =
      match xs[i]? with
      | some (some a) => some (dataPathProj ι η rs a)
      | _ => none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [dataPathProjSlot, ih]

private theorem chainSlotInList_lookup {rs : List FieldRef}
    (xs : List (Option Term)) (i : Nat) :
    chainSlotInList rs xs i =
      match xs[i]? with
      | some (some a) => chainSlotTerm? rs a
      | _ => none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [chainSlotInList, ih]

theorem ChainResolves.append {rs₁ rs₂ : List FieldRef} {t w u : Term}
    (h₁ : ChainResolves rs₁ t w) (h₂ : ChainResolves rs₂ w u) :
    ChainResolves (rs₁ ++ rs₂) t u := by
  induction h₁ generalizing rs₂ u with
  | nil => exact h₂
  | field h ih => exact ChainResolves.field (ih h₂)
  | data hc hi h ih => exact ChainResolves.data hc hi (ih h₂)

theorem ChainResolves.sizeOf_le {rs : List FieldRef} {t u : Term}
    (h : ChainResolves rs t u) : sizeOf u ≤ sizeOf t := by
  induction h with
  | nil => exact Nat.le_refl _
  | field h ih =>
    simp at ⊢
    omega
  | data hc hi h ih =>
    have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
    simp at hlt ⊢
    omega

theorem resolves_eq_of_view_some {η : ObservationEnvModel} {rs : List FieldRef}
    {t u : Term} {o : Observation} (h : ChainResolves rs t u)
    (hv : dataSeeView ι η rs t = some o) :
    dataSeeView ι η rs t = dataSeeView ι η [] u ∧ interpretPath ι η rs t = u.interpret ι η := by
  induction h generalizing o with
  | nil => exact ⟨rfl, interpretPath_nil _⟩
  | field h ih =>
    simp only [dataSeeView] at hv
    simp only [dataSeeView, interpretPath]
    exact ih hv
  | data hc hi h ih =>
    rename_i r rs c xs a u
    obtain ⟨_hc', a', o', hslot', hview, hs, ho'⟩ := dataSeeView_cons_dataValue_some (ι := ι) hv
    rw [hi] at hslot'
    simp at hslot'
    subst hslot'
    obtain ⟨ihv, ihi⟩ := ih hview
    have haint_sort : ∀ y, a.interpret ι η = some y → y.sort = r.result := by
      intro y hy
      have hys : y.sort = .data := interpret_sort_data_of_dataSeeView_some hview hy
      have hos : o'.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hview).1
      exact (hys.trans hos.symm).trans hs
    refine ⟨?_, ?_⟩
    · rw [hv, ← ho', ← hview]
      exact ihv
    · cases ha : a.interpret ι η with
      | none =>
        rcases Term.interpret_eq_none ha with ⟨i, rfl, -⟩ | ⟨f, sig, ys, rfl⟩ <;>
          cases rs <;> simp [dataSeeView] at hview
      | some y =>
        have hy := haint_sort y ha
        have hslot'' : interpretPathSlot ι η (r :: rs) xs r.position =
            some (interpretPath ι η rs a) :=
          interpretPathSlot_lookup_cons_of_sort_eq hi ha hy
        simp [interpretPath, hc, hslot'', ihi]

theorem dataPathProj_append_resolves {η : ObservationEnvModel} {rs : List FieldRef}
    {t w : Term} (h : ChainResolves rs t w) (tail : List FieldRef) :
    dataPathProj ι η (rs ++ tail) t = dataPathProj ι η tail w := by
  induction h generalizing tail with
  | nil => rfl
  | field h ih =>
    simp only [List.cons_append, dataPathProj]
    exact ih tail
  | data hc hi h ih =>
    simp only [List.cons_append, dataPathProj, hc, ↓reduceIte, dataPathProjSlot_lookup]
    rw [hi]
    exact ih tail

theorem resolves_of_dataSeeView_some {η : ObservationEnvModel} {rs : List FieldRef}
    {t : Term} {o : Observation} (h : dataSeeView ι η rs t = some o) :
    ∃ u, ChainResolves rs t u ∧ dataSeeView ι η [] u = some o := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t o with
  | ind n ih =>
    cases t with
    | field r t =>
      simp only [dataSeeView] at h
      obtain ⟨u, hu, huo⟩ := ih (sizeOf t) (by simp at hn; omega) h rfl
      exact ⟨u, ChainResolves.field hu, huo⟩
    | dataValue c xs =>
      cases rs with
      | nil => exact ⟨(.dataValue c xs), ChainResolves.nil, h⟩
      | cons r rs =>
        obtain ⟨hc, a, o', hslot, hview, _hs, ho'⟩ := dataSeeView_cons_dataValue_some (ι := ι) h
        have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
        obtain ⟨u, hu, huo⟩ := ih (sizeOf a) (by simp at hlt hn; omega) hview rfl
        exact ⟨u, ChainResolves.data hc hslot hu, by rw [← ho']; exact huo⟩
    | _ => cases rs <;> simp [dataSeeView] at h

theorem dataSeeView_some_sort {η : ObservationEnvModel} {rs : List FieldRef}
    {t : Term} {o : Observation} (h : dataSeeView ι η rs t = some o) : o.sort = .data :=
  (dataSeeView_some_sort_and_result (ι := ι) h).1

theorem interpretPath_push {η : ObservationEnvModel} (rs : List FieldRef) (r : FieldRef) (t : Term) :
    interpretPath ι η rs (.field r t) = interpretPath ι η (r :: rs) t := rfl

theorem interpret_wrap {η : ObservationEnvModel} (rs : List FieldRef) (t : Term) :
    (fieldPathWrap rs t).interpret ι η = interpretPath ι η rs t := by
  induction rs generalizing t with
  | nil => exact (interpretPath_nil t).symm
  | cons r rs ih =>
    show (fieldPathWrap rs (.field r t)).interpret ι η = interpretPath ι η (r :: rs) t
    rw [ih, interpretPath_push]

theorem fieldPathWrap_append (rs₁ rs₂ : List FieldRef) (t : Term) :
    fieldPathWrap (rs₁ ++ rs₂) t = fieldPathWrap rs₂ (fieldPathWrap rs₁ t) := by
  induction rs₁ generalizing t with
  | nil => rfl
  | cons r rs₁ ih =>
    show fieldPathWrap (rs₁ ++ rs₂) (.field r t) = fieldPathWrap rs₂ (fieldPathWrap rs₁ (.field r t))
    exact ih _

theorem dataSeeView_wrap {η : ObservationEnvModel} (rs : List FieldRef) (t : Term) :
    dataSeeView ι η [] (fieldPathWrap rs t) = dataSeeView ι η rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    show dataSeeView ι η [] (fieldPathWrap rs (.field r t)) = dataSeeView ι η (r :: rs) t
    rw [ih]
    rfl

theorem dataViewG_of_sort_ne {η : ObservationEnvModel} {t : Term} {o : Observation}
    (h : dataViewG ι η t = some o) (hs : o.sort ≠ .data) : t.interpret ι η = some o := by
  cases hreach : dataSeeView ι η [] t with
  | some deep =>
    simp [dataViewG, hreach] at h
    subst h
    exact absurd (dataSeeView_some_sort hreach) hs
  | none => simpa [dataViewG, hreach] using h

theorem dataViewG_of_sort_eq {η : ObservationEnvModel} {t : Term} {o : Observation}
    (h : dataViewG ι η t = some o) (hs : o.sort = .data) :
    ∃ x, t.interpret ι η = some x ∧ x.sort = .data := by
  cases hreach : dataSeeView ι η [] t with
  | none => exact ⟨o, by simpa [dataViewG, hreach] using h, hs⟩
  | some deep =>
    obtain ⟨x, hx, hxsort⟩ := interpretPath_some_of_dataSeeView_some (ι := ι) hreach
    rw [interpretPath_nil] at hx
    exact ⟨x, hx, hxsort⟩

theorem Observation.atSort_eq_of_sort {s : «Sort»} {o : Observation} (h : o.sort = s) :
    o.atSort s = o := by simp [Observation.atSort, h]

theorem chainSlotTerm?_some_of_dataSeeView_some {η : ObservationEnvModel}
    {rs : List FieldRef} {t : Term} {o : Observation}
    (h : dataSeeView ι η rs t = some o) : ∃ w, chainSlotTerm? rs t = some w := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t o with
  | ind n ih =>
    cases t with
    | field r t =>
      simp only [dataSeeView] at h
      obtain ⟨w, hw⟩ := ih (sizeOf t) (by simp at hn; omega) h rfl
      exact ⟨w, hw⟩
    | dataValue c xs =>
      cases rs with
      | nil => exact ⟨(.dataValue c xs), rfl⟩
      | cons r rs =>
        obtain ⟨hc, a, _o', hslot, hview, _hs, _ho'⟩ := dataSeeView_cons_dataValue_some (ι := ι) h
        have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
        obtain ⟨w, hw⟩ := ih (sizeOf a) (by simp at hlt hn; omega) hview rfl
        exact ⟨w, by simp [chainSlotTerm?, hc, chainSlotInList_lookup, hslot, hw]⟩
    | _ => cases rs <;> simp [dataSeeView] at h

theorem chainSlotTerm?_some_imp_resolves {rs : List FieldRef} {t w : Term}
    (h : chainSlotTerm? rs t = some w) : ChainResolves rs t w := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t w with
  | ind n ih =>
    cases t with
    | field r t =>
      simp only [chainSlotTerm?] at h
      exact ChainResolves.field (ih (sizeOf t) (by simp at hn; omega) h rfl)
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp [chainSlotTerm?] at h
        subst h
        exact ChainResolves.nil
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp [chainSlotTerm?, hc, chainSlotInList_lookup] at h
          cases hslot : xs[r.position]? with
          | none => simp [hslot] at h
          | some slot =>
            cases slot with
            | none => simp [hslot] at h
            | some a =>
              simp only [hslot] at h
              have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
              exact ChainResolves.data hc hslot (ih (sizeOf a) (by simp at hlt hn; omega) h rfl)
        · simp [chainSlotTerm?, hc] at h
    | _ =>
      cases rs with
      | nil =>
        simp only [chainSlotTerm?] at h
        cases h
        exact ChainResolves.nil
      | cons r rs => simp [chainSlotTerm?] at h

theorem dataSeeG_dataValue {η : ObservationEnvModel} {c : ConName} {xs : List (Option Term)} :
    dataSeeG ι η (.dataValue c xs) = .dataValue c (dataViewSlots ι η xs) := by
  simp [dataSeeG, dataViewG, dataSeeView, normalizeData, Observation.atSort,
    Observation.sort]

theorem dataSeeG_constructed_field {η : ObservationEnvModel} {r : FieldRef} {c : ConName}
    {xs : List (Option Term)} {a : Term}
    (hc : c = r.constructor) (hi : xs[r.position]? = some (some a))
    (hr : r.result = .data) :
    dataSeeG ι η (.field r (.dataValue c xs)) = dataSeeG ι η a := by
  subst hc
  cases hv : dataSeeView ι η [] a with
  | some o =>
    have hos : o.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hv).1
    have hview : dataSeeView ι η [] (.field r (.dataValue r.constructor xs)) = some o := by
      simp [dataSeeView, dataViewSlot_lookup, hi, hv, hos, hr]
    simp [dataSeeG, dataViewG, hview, hv, normalizeData, Observation.atSort, hos]
  | none =>
    have hview : dataSeeView ι η [] (.field r (.dataValue r.constructor xs)) = none := by
      simp [dataSeeView, dataViewSlot_lookup, hi, hv]
    cases ha : a.interpret ι η with
    | none =>
      have hslot' : interpretPathSlot ι η [r] xs r.position =
          some (some (Observation.default r.result)) := by
        simpa [fieldPathLastResult] using interpretPathSlot_lookup_cons_none (rs := []) hi ha
      simp [dataSeeG, dataViewG, hview, hv, Term.interpret, interpretPath, hslot', ha, hr,
        normalizeData, Observation.atSort, Observation.default_sort]
    | some x =>
      by_cases hx : x.sort = r.result
      · have hslot' : interpretPathSlot ι η [r] xs r.position =
            some (interpretPath ι η [] a) :=
          interpretPathSlot_lookup_cons_of_sort_eq hi ha hx
        simp [dataSeeG, dataViewG, hview, hv, Term.interpret, interpretPath, hslot', ha,
          hx, interpretPath_nil, normalizeData, Observation.atSort]
      · have hslot' : interpretPathSlot ι η [r] xs r.position =
            some (some (Observation.default (fieldPathLastResult [r]))) :=
          interpretPathSlot_lookup_cons_of_sort_ne hi ha hx
        have hxdata : x.sort ≠ .data := by rw [hr] at hx; exact hx
        simp [dataSeeG, dataViewG, hview, hv, Term.interpret, interpretPath, hslot', ha,
          hxdata, fieldPathLastResult, hr, normalizeData, Observation.atSort,
          Observation.default_sort]

theorem resolves_dataValue_slot (r : FieldRef) (tail : List FieldRef) {t u : Term}
    (h : ChainResolves (r :: tail) t u) :
    ∃ c xs a, ChainResolves [] t (Term.dataValue c xs) ∧ c = r.constructor ∧
      xs[r.position]? = some (some a) ∧ ChainResolves tail a u := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing r tail t u with
  | ind n ih =>
    cases t with
    | field r' t =>
      cases h with
      | field hsub =>
        obtain ⟨c1, xs1, a1, hdv1, hc1, hslot1, ha1⟩ :=
          ih (sizeOf t) (by simp at hn; omega) r' (r :: tail) hsub rfl
        have hle1 : sizeOf (Term.dataValue c1 xs1) ≤ sizeOf t := hdv1.sizeOf_le
        have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot1)
        obtain ⟨c, xs, a, hdv, hc, hslot, ha⟩ :=
          ih (sizeOf a1) (by simp at hn hle1 hlt2; omega) r tail ha1 rfl
        refine ⟨c, xs, a, ?_, hc, hslot, ha⟩
        have step1 : ChainResolves [r'] t a1 :=
          hdv1.append (ChainResolves.data hc1 hslot1 ChainResolves.nil)
        have step2 : ChainResolves [r'] t (Term.dataValue c xs) := step1.append hdv
        exact ChainResolves.field step2
    | dataValue c xs =>
      cases h with
      | data hc hslot ha => exact ⟨c, xs, _, ChainResolves.nil, hc, hslot, ha⟩
    | _ => cases h

private theorem interpretFieldSlot_eq_none {η : ObservationEnvModel}
    {xs : List (Option Term)} {i : Nat} (h : ∀ a, xs[i]? ≠ some (some a)) :
    interpretFieldSlot ι η xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | none => rfl
      | some a => exact (h a rfl).elim
    | succ i =>
      cases x <;> simpa only [interpretFieldSlot] using
        ih (fun a ha => h a (by simpa using ha))

private theorem interpretPath_chainSlot_none_aux {η : ObservationEnvModel} (t : Term) :
    (∀ r, (∀ w, ¬ChainResolves [r] t w) →
      interpretPath ι η [r] t = projectPath [r] (t.interpret ι η)) ∧
    (∀ rs₁, rs₁ ≠ [] → ∀ r, (∀ w, ¬ChainResolves (rs₁ ++ [r]) t w) →
      interpretPath ι η (rs₁ ++ [r]) t = projectPath [r] (interpretPath ι η rs₁ t)) := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | field r' t =>
      have ih' := ih (sizeOf t) (by simp at hn; omega) t rfl
      constructor
      · intro r hnot
        show interpretPath ι η [r', r] t = projectPath [r] (interpretPath ι η [r'] t)
        exact ih'.2 [r'] (by simp) r (fun w hw => hnot w (ChainResolves.field hw))
      · intro rs₁ hrs₁ r hnot
        show interpretPath ι η ((r' :: rs₁) ++ [r]) t =
          projectPath [r] (interpretPath ι η (r' :: rs₁) t)
        exact ih'.2 (r' :: rs₁) (by simp) r (fun w hw => hnot w (ChainResolves.field hw))
    | dataValue c xs =>
      constructor
      · intro r hnot
        by_cases hc : c = r.constructor
        · cases hslot : xs[r.position]? with
          | none =>
            have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by simp [hslot]
            simp [interpretPath, hc, interpretPathSlot_eq_none hnone,
              projectPath, Term.interpret, Observation.projectField, interpretSlots_lookup, hslot,
              fieldPathLastResult]
          | some slot =>
            cases slot with
            | none =>
              have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by simp [hslot]
              simp [interpretPath, hc, interpretPathSlot_eq_none hnone,
                projectPath, Term.interpret, Observation.projectField, interpretSlots_lookup, hslot,
                fieldPathLastResult]
            | some a =>
              exact (hnot a (ChainResolves.data hc hslot ChainResolves.nil)).elim
        · simp [interpretPath, hc, projectPath, Term.interpret, Observation.projectField,
            fieldPathLastResult]
      · intro rs₁ hrs₁ r hnot
        cases rs₁ with
        | nil => exact absurd rfl hrs₁
        | cons r0 rs₁ =>
          by_cases hc : c = r0.constructor
          · cases hslot : xs[r0.position]? with
            | none =>
              have hnone : ∀ a, xs[r0.position]? ≠ some (some a) := by simp [hslot]
              simp [List.cons_append, interpretPath, hc, interpretPathSlot_eq_none hnone,
                projectPath, Observation.projectField_default, fieldPathLastResult_append_singleton,
                fieldPathLastResult]
            | some slot =>
              cases slot with
              | none =>
                have hnone : ∀ a, xs[r0.position]? ≠ some (some a) := by simp [hslot]
                simp [List.cons_append, interpretPath, hc, interpretPathSlot_eq_none hnone,
                  projectPath, Observation.projectField_default, fieldPathLastResult_append_singleton,
                  fieldPathLastResult]
              | some a =>
                have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
                have iha := ih (sizeOf a) (by simp at hlt hn; omega) a rfl
                have hnota : ∀ w, ¬ChainResolves (rs₁ ++ [r]) a w :=
                  fun w hw => hnot w (ChainResolves.data hc hslot hw)
                cases ha : a.interpret ι η with
                | none =>
                  have hslot' := interpretPathSlot_lookup_cons_none (ι := ι) (r := r0) (rs := rs₁ ++ [r])
                    hslot ha
                  have hslot'' := interpretPathSlot_lookup_cons_none (ι := ι) (r := r0) (rs := rs₁) hslot ha
                  simp only [List.cons_append, interpretPath, hc, ↓reduceIte, hslot', hslot'']
                  rw [← List.cons_append, fieldPathLastResult_append_singleton]
                  simp [projectPath, Observation.projectField_default]
                | some y =>
                  by_cases hy : y.sort = r0.result
                  · have hslot' : interpretPathSlot ι η (r0 :: (rs₁ ++ [r])) xs r0.position =
                        some (interpretPath ι η (rs₁ ++ [r]) a) :=
                      interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                    have hslot'' : interpretPathSlot ι η (r0 :: rs₁) xs r0.position =
                        some (interpretPath ι η rs₁ a) :=
                      interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                    simp only [List.cons_append, interpretPath, hc, ↓reduceIte, hslot', hslot'']
                    cases rs₁ with
                    | nil =>
                      have hh := iha.1 r hnota
                      simpa [interpretPath_nil] using hh
                    | cons r2 rs₂ =>
                      exact iha.2 (r2 :: rs₂) (by simp) r hnota
                  · have hslot' : interpretPathSlot ι η (r0 :: (rs₁ ++ [r])) xs r0.position =
                        some (some (Observation.default
                          (fieldPathLastResult (r0 :: (rs₁ ++ [r]))))) :=
                      interpretPathSlot_lookup_cons_of_sort_ne hslot ha hy
                    have hslot'' : interpretPathSlot ι η (r0 :: rs₁) xs r0.position =
                        some (some (Observation.default
                          (fieldPathLastResult (r0 :: rs₁)))) :=
                      interpretPathSlot_lookup_cons_of_sort_ne hslot ha hy
                    have hL : interpretPath ι η ((r0 :: rs₁) ++ [r]) (.dataValue c xs) =
                        some (Observation.default r.result) := by
                      simp only [List.cons_append, interpretPath, hc, ↓reduceIte, hslot']
                      rw [show fieldPathLastResult (r0 :: (rs₁ ++ [r])) = r.result from
                        fieldPathLastResult_append_singleton (r0 :: rs₁) r]
                    have hR : interpretPath ι η (r0 :: rs₁) (.dataValue c xs) =
                        some (Observation.default (fieldPathLastResult (r0 :: rs₁))) := by
                      simp [interpretPath, hc, hslot'']
                    rw [hL, hR]
                    simp [projectPath, Observation.projectField_default]
          · simp [List.cons_append, interpretPath, hc, projectPath, Observation.projectField_default,
              fieldPathLastResult_append_singleton, fieldPathLastResult]
    | _ =>
      constructor
      · intro r _
        exact interpretPath_other (by intro r' t' heq; cases heq)
          (by intro c xs heq; cases heq) [r]
      · intro rs₁ _ r _
        rw [interpretPath_other (by intro r' t' heq; cases heq) (by intro c xs heq; cases heq),
          interpretPath_other (by intro r' t' heq; cases heq) (by intro c xs heq; cases heq),
          projectPath_append_singleton]

theorem interpretPath_of_chainSlot_none_single {η : ObservationEnvModel} {r : FieldRef}
    {t : Term} (h : ∀ w, ¬ChainResolves [r] t w) :
    interpretPath ι η [r] t = projectPath [r] (t.interpret ι η) :=
  (interpretPath_chainSlot_none_aux (ι := ι) t).1 r h

theorem interpretPath_append_of_chainSlot_none_single {η : ObservationEnvModel}
    {rs₁ : List FieldRef} (h1 : rs₁ ≠ []) {r : FieldRef} {t : Term}
    (h : ∀ w, ¬ChainResolves (rs₁ ++ [r]) t w) :
    interpretPath ι η (rs₁ ++ [r]) t = projectPath [r] (interpretPath ι η rs₁ t) :=
  (interpretPath_chainSlot_none_aux (ι := ι) t).2 rs₁ h1 r h

theorem normalizeData_projectPath_single {r : FieldRef} (hr : r.result = .data)
    (o : Option Observation) :
    normalizeData (projectPath [r] o) = (normalizeData o).projectField r := by
  cases o with
  | none =>
    simp [projectPath, normalizeData, Observation.atSort, normalizeData_default,
      Observation.projectField_default, Observation.default_sort, hr]
  | some v =>
    by_cases hv : v.sort = .data
    · simp [projectPath, normalizeData, Observation.atSort, hv, Observation.projectField_sort, hr]
    · have hproj : v.projectField r = Observation.default r.result :=
        Observation.projectField_of_sort_ne hv r
      simp [projectPath, normalizeData, Observation.atSort, hv, hproj, hr,
        normalizeData_default, Observation.projectField_default]

theorem projectObserveOption_default_data (r : FieldRef) :
    projectObserveOption r (some (Observation.default .data)) = none := by
  by_cases hc : ("" : ConName) = r.constructor <;>
    simp [projectObserveOption, Observation.default, hc]

theorem projectObserveOption_of_sort_ne {r : FieldRef} {o : Observation}
    (h : o.sort ≠ .data) : projectObserveOption r (some o) = none := by
  cases o with
  | dataValue c xs => simp [Observation.sort] at h
  | _ => rfl

theorem normalizeData_some_eq_default_iff {v : Observation} :
    normalizeData (some v) = Observation.default .data ↔
      v.sort ≠ .data ∨ v = Observation.default .data := by
  constructor
  · intro h
    by_cases hv : v.sort = .data
    · right
      have e : normalizeData (some v) = v := by simp [normalizeData, Observation.atSort, hv]
      rw [e] at h
      exact h
    · left; exact hv
  · intro h
    cases h with
    | inl h => simp [normalizeData, Observation.atSort, h]
    | inr h => rw [h]; exact normalizeData_default .data

theorem Observation.atSort_default_data :
    (Observation.default .data).atSort .data = Observation.default .data := by
  simp [Observation.atSort, Observation.default_sort]

theorem Observation.atSort_default (s : «Sort») :
    (Observation.default s).atSort .data = Observation.default .data := by
  by_cases h : s = .data <;> simp [Observation.atSort, Observation.default_sort, h]

theorem projectObserveOption_none (r : FieldRef) :
    projectObserveOption r none = none := rfl

/-- 射影の先頭の一段。 -/
def projectStep (r : FieldRef) : Option Observation → Observation
  | some v => v.projectField r
  | none => Observation.default r.result

theorem projectPath_cons (r : FieldRef) (rs : List FieldRef) (o : Option Observation) :
    projectPath (r :: rs) o = projectPath rs (some (projectStep r o)) := rfl

theorem projectObservePath_cons (r : FieldRef) (rs : List FieldRef) (o : Option Observation) :
    projectObservePath (r :: rs) o = projectObservePath rs (projectObserveOption r o) := rfl

theorem projectStep_normalize {r : FieldRef} {o₁ o₂ : Option Observation}
    (h12 : normalizeData o₁ = normalizeData o₂) :
    normalizeData (some (projectStep r o₁)) = normalizeData (projectObserveOption r o₂) := by
        cases o₁ with
        | none =>
          cases o₂ with
          | none => simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, normalizeData_default]
          | some y =>
            have hy : normalizeData (some y) = Observation.default .data := by
              rw [← h12]; rfl
            have hy' := normalizeData_some_eq_default_iff.mp hy
            cases hy' with
            | inl hy => simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption_of_sort_ne hy, normalizeData, normalizeData_default]
            | inr hy =>
              subst y
              simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption_default_data, normalizeData, normalizeData_default]
        | some x =>
          cases o₂ with
          | none =>
            have hx : normalizeData (some x) = Observation.default .data := by
              rw [h12]; rfl
            have hx' := normalizeData_some_eq_default_iff.mp hx
            cases hx' with
            | inl hx =>
              simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, normalizeData_default, Observation.projectField_of_sort_ne hx]
            | inr hx =>
              subst x
              simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.projectField_default, normalizeData_default]
          | some y =>
            by_cases hxy : x.sort = .data ∧ y.sort = .data
            · have hxy' : x = y := by
                have e1 : normalizeData (some x) = x := by
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hxy.1]
                have e2 : normalizeData (some y) = y := by
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hxy.2]
                rw [e1, e2] at h12
                exact h12
              subst hxy'
              cases x with
              | dataValue c xs =>
                by_cases hc : c = r.constructor
                · cases hslot : xs[r.position]? with
                  | none =>
                    simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption, Observation.projectField, hc, hslot,
                      normalizeData, normalizeData_default]
                  | some slot =>
                    cases slot with
                    | none =>
                      simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption, Observation.projectField, hc, hslot,
                        normalizeData, normalizeData_default]
                    | some z =>
                      by_cases hz : z.sort = r.result <;>
                        simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption, Observation.projectField, hc, hslot, hz,
                          normalizeData, Observation.atSort, Observation.projectField_sort] <;>
                        intro hlt <;> rw [Observation.default_sort] at hlt <;> rw [hlt]
                · simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption, Observation.projectField, hc, normalizeData,
                    normalizeData_default]
              | _ => simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, Observation.sort] at hxy
            · have hxdef : normalizeData (some x) = Observation.default .data := by
                by_cases hx : x.sort = .data
                · have e1 : normalizeData (some x) = x := by
                    simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hx]
                  rw [e1] at h12
                  have hy : y.sort ≠ .data := by
                    intro hy
                    exact hxy ⟨hx, hy⟩
                  have e2 : normalizeData (some y) = Observation.default .data := by
                    simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hy]
                  rw [e2] at h12
                  rw [h12]
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hx]
                · simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hx]
              have hydef : normalizeData (some y) = Observation.default .data := by
                rw [← h12]; exact hxdef
              have hx' := normalizeData_some_eq_default_iff.mp hxdef
              have hy' := normalizeData_some_eq_default_iff.mp hydef
              cases hx' with
              | inl hx =>
                cases hy' with
                | inl hy =>
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption_of_sort_ne hy, normalizeData,
                    Observation.projectField_of_sort_ne hx, normalizeData_default]
                | inr hy =>
                  subst y
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption_default_data, normalizeData,
                    Observation.projectField_of_sort_ne hx, normalizeData_default]
              | inr hx =>
                subst x
                cases hy' with
                | inl hy =>
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption_of_sort_ne hy, normalizeData,
                    Observation.projectField_default, normalizeData_default]
                | inr hy =>
                  subst y
                  simp [projectStep, Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectObserveOption_default_data, normalizeData,
                    Observation.projectField_default, normalizeData_default]

theorem normalize_projectPath_projectObservePath {rs : List FieldRef}
    (hdata : fieldPathLastResult rs = .data) (o₁ o₂ : Option Observation)
    (h12 : normalizeData o₁ = normalizeData o₂) :
    normalizeData (projectPath rs o₁) = normalizeData (projectObservePath rs o₂) := by
  induction rs generalizing o₁ o₂ with
  | nil => exact h12
  | cons r rs ih =>
    cases rs with
    | nil =>
      have hr : r.result = .data := hdata
      cases o₁ with
      | none =>
        cases o₂ with
        | none =>
          simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption, normalizeData, hr,
            normalizeData_default]
        | some y =>
          have hy : normalizeData (some y) = Observation.default .data := by
            rw [← h12]; rfl
          have hy' := normalizeData_some_eq_default_iff.mp hy
          cases hy' with
          | inl hy =>
            simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption_of_sort_ne hy,
              normalizeData, hr, normalizeData_default]
          | inr hy =>
            subst y
            simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption_default_data,
              normalizeData, hr, normalizeData_default]
      | some x =>
        cases o₂ with
        | none =>
          have hx : normalizeData (some x) = Observation.default .data := by
            rw [h12]; rfl
          have hx' := normalizeData_some_eq_default_iff.mp hx
          cases hx' with
          | inl hx =>
            simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption, normalizeData,
              Observation.atSort, hx, hr, Observation.projectField_of_sort_ne hx,
              normalizeData_default]
          | inr hx =>
            subst x
            simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption, normalizeData, hr,
              Observation.projectField_default, normalizeData_default]
        | some y =>
          by_cases hxy : x.sort = .data ∧ y.sort = .data
          · have hxy' : x = y := by
              have e1 : normalizeData (some x) = x := by
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hxy.1]
              have e2 : normalizeData (some y) = y := by
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hxy.2]
              rw [e1, e2] at h12
              exact h12
            subst hxy'
            cases x with
            | dataValue c xs =>
              by_cases hc : c = r.constructor
              · cases hslot : xs[r.position]? with
                | none =>
                  simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption,
                    Observation.projectField, hc, hslot, normalizeData, hr, normalizeData_default]
                | some slot =>
                  cases slot with
                  | none =>
                    simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption,
                      Observation.projectField, hc, hslot, normalizeData, hr, normalizeData_default]
                  | some z =>
                    by_cases hz : z.sort = r.result
                    · simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption,
                        Observation.projectField, hc, hslot, hz, normalizeData,
                        Observation.atSort, hr, Observation.projectField_sort]
                    · have hz' : z.sort ≠ .data := by rwa [hr] at hz
                      simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption,
                        Observation.projectField, hc, hslot, hz', normalizeData,
                        Observation.atSort, hr, Observation.projectField_sort]
              · simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption,
                  Observation.projectField, hc, normalizeData, hr, normalizeData_default]
            | _ => simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, Observation.sort] at hxy
          · have hxdef : normalizeData (some x) = Observation.default .data := by
              by_cases hx : x.sort = .data
              · have e1 : normalizeData (some x) = x := by
                  simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hx]
                rw [e1] at h12
                have hy : y.sort ≠ .data := by
                  intro hy
                  exact hxy ⟨hx, hy⟩
                have e2 : normalizeData (some y) = Observation.default .data := by
                  simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hy]
                rw [e2] at h12
                rw [h12]
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hx]
              · simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, normalizeData, Observation.atSort, hx]
            have hydef : normalizeData (some y) = Observation.default .data := by
              rw [← h12]; exact hxdef
            have hx' := normalizeData_some_eq_default_iff.mp hxdef
            have hy' := normalizeData_some_eq_default_iff.mp hydef
            cases hx' with
            | inl hx =>
              cases hy' with
              | inl hy =>
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption_of_sort_ne hy,
                  normalizeData, hr, Observation.projectField_of_sort_ne hx, normalizeData_default]
              | inr hy =>
                subst y
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption_default_data,
                  normalizeData, hr, Observation.projectField_of_sort_ne hx, normalizeData_default]
            | inr hx =>
              subst x
              cases hy' with
              | inl hy =>
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption_of_sort_ne hy,
                  normalizeData, hr, Observation.projectField_default, normalizeData_default]
              | inr hy =>
                subst y
                simp [Observation.atSort_default_data, Observation.atSort_default, projectObserveOption_none, projectPath, projectObservePath, projectObserveOption_default_data,
                  normalizeData, hr, Observation.projectField_default, normalizeData_default]
    | cons r2 rs =>
      have hdata' : fieldPathLastResult (r2 :: rs) = .data := hdata
      have hstep := projectStep_normalize (r := r) h12
      rw [projectPath_cons, projectObservePath_cons]
      exact ih hdata' _ _ hstep

theorem resolves_split {rs₁ rs₂ : List FieldRef} {t u : Term}
    (h : ChainResolves (rs₁ ++ rs₂) t u) :
    ∃ w, ChainResolves rs₁ t w ∧ ChainResolves rs₂ w u := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs₁ rs₂ t u with
  | ind n ih =>
    cases rs₁ with
    | nil => exact ⟨t, ChainResolves.nil, h⟩
    | cons r rs₁ =>
      cases t with
      | field r' t =>
        cases h with
        | field hsub =>
          obtain ⟨w, hw1, hw2⟩ := ih (sizeOf t) (by simp at hn; omega) (rs₁ := r' :: r :: rs₁) (rs₂ := rs₂) hsub rfl
          exact ⟨w, ChainResolves.field hw1, hw2⟩
      | dataValue c xs =>
        cases h with
        | data hc hslot ha =>
          obtain ⟨w, hw1, hw2⟩ := ih (sizeOf _) (by
            have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
            simp at hlt hn
            omega) (rs₁ := rs₁) (rs₂ := rs₂) ha rfl
          exact ⟨w, ChainResolves.data hc hslot hw1, hw2⟩
      | _ => cases h

theorem projectPath_sort {rs : List FieldRef} (h : rs ≠ []) (o : Option Observation) :
    ∃ x, projectPath rs o = some x ∧ x.sort = fieldPathLastResult rs := by
  induction rs generalizing o with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    cases rs with
    | nil =>
      cases o with
      | none => exact ⟨_, rfl, by simp [projectPath, fieldPathLastResult, Observation.default_sort]⟩
      | some v =>
        exact ⟨v.projectField r, rfl, by
          simp [projectPath, fieldPathLastResult, Observation.projectField_sort]⟩
    | cons r2 rs =>
      have hne : (r2 :: rs) ≠ [] := by simp
      obtain ⟨x, hx, hxs⟩ := ih hne (some (match o with
        | some v => v.projectField r
        | none => Observation.default r.result))
      exact ⟨x, hx, hxs⟩

theorem Observation.measure_some_sort {m : Measure} {o x : Observation}
    (h : Observation.measure m o = some x) : x.sort = .integer := by
  simp only [Observation.measure, Option.map_eq_some_iff] at h
  obtain ⟨n, -, hn⟩ := h
  rw [← hn]
  rfl

theorem normalizeData_bind_measure (m : Measure) (o : Option Observation) :
    normalizeData (o.bind (Observation.measure m)) = Observation.default .data ∧
    normalizeData (some ((o.bind (Observation.measure m)).getD (.integer 0))) =
      Observation.default .data := by
  cases o with
  | none => simp [normalizeData, Observation.atSort, Observation.sort]
  | some v =>
    cases hb : Observation.measure m v with
    | none => simp [hb, normalizeData, Observation.atSort, Observation.sort]
    | some x =>
      have hx : x.sort = .integer := Observation.measure_some_sort hb
      simp [hb, normalizeData, Observation.atSort, hx]

theorem normalize_interpret_observe_other {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r t', t ≠ .field r t') (hd : ∀ c xs, t ≠ .dataValue c xs)
    (happ : ∀ f sig xs, t ≠ .app f sig xs) :
    normalizeData (t.interpret ι η) = normalizeData (t.observe η) := by
  cases t with
  | field r t => exact absurd rfl (hf r t)
  | dataValue c xs => exact absurd rfl (hd c xs)
  | app f sig xs => exact absurd rfl (happ f sig xs)
  | add a b =>
    cases ha : a.observe η with
    | none =>
      simp [Term.interpret, Term.observe, ha, normalizeData, Observation.atSort,
        Observation.sort, Observation.integerD]
    | some x =>
      cases x with
      | integer n =>
        cases hb : b.observe η with
        | none =>
          simp [Term.interpret, Term.observe, ha, hb, normalizeData, Observation.atSort,
            Observation.sort, Observation.integerD]
        | some y =>
          cases y <;>
            simp [Term.interpret, Term.observe, ha, hb, normalizeData, Observation.atSort,
              Observation.sort, Observation.integerD]
      | _ =>
        cases hb : b.observe η <;>
          simp [Term.interpret, Term.observe, ha, hb, normalizeData, Observation.atSort,
            Observation.sort, Observation.integerD]
  | measure m t =>
    show normalizeData (some (((t.interpret ι η).bind (Observation.measure m)).getD
        (.integer 0))) = normalizeData ((t.observe η).bind (Observation.measure m))
    rw [(normalizeData_bind_measure m (t.interpret ι η)).2,
      (normalizeData_bind_measure m (t.observe η)).1]
  | neg a =>
    cases ha : a.observe η with
    | none =>
      simp [Term.interpret, Term.observe, ha, normalizeData, Observation.atSort,
        Observation.sort, Observation.integerD]
    | some x =>
      cases x <;>
        simp [Term.interpret, Term.observe, ha, normalizeData, Observation.atSort,
          Observation.sort, Observation.integerD]
  | scale c a =>
    cases ha : a.observe η with
    | none =>
      simp [Term.interpret, Term.observe, ha, normalizeData, Observation.atSort,
        Observation.sort, Observation.integerD]
    | some x =>
      cases x <;>
        simp [Term.interpret, Term.observe, ha, normalizeData, Observation.atSort,
          Observation.sort, Observation.integerD]
  | _ => rfl

theorem resolves_nil_dataValue {η : ObservationEnvModel} {t u : Term} {o : Observation}
    (h : ChainResolves [] t u) (ho : dataSeeView ι η [] u = some o) :
    ∃ c xs, ChainResolves [] t (Term.dataValue c xs) ∧
      dataSeeView ι η [] (Term.dataValue c xs) = some o := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t u o with
  | ind n ih =>
    cases t with
    | dataValue c xs =>
      cases h with
      | nil => exact ⟨c, xs, ChainResolves.nil, ho⟩
    | field r t =>
      cases h with
      | nil =>
        simp only [dataSeeView] at ho
        obtain ⟨u2, hu2, huo2⟩ := resolves_of_dataSeeView_some (ι := ι) ho
        obtain ⟨c1, xs1, a, hdv1, hc1, hslot1, ha1⟩ :=
          resolves_dataValue_slot r [] hu2
        have hle1 : sizeOf (Term.dataValue c1 xs1) ≤ sizeOf t := hdv1.sizeOf_le
        have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot1)
        obtain ⟨c, xs, hdv, hv⟩ :=
          ih (sizeOf a) (by simp at hn hle1 hlt2; omega) ha1 huo2 rfl
        refine ⟨c, xs, ?_, hv⟩
        have step1 : ChainResolves [r] t a :=
          hdv1.append (ChainResolves.data hc1 hslot1 ChainResolves.nil)
        have step2 : ChainResolves [r] t (Term.dataValue c xs) := step1.append hdv
        exact ChainResolves.field step2
      | field hsub =>
        obtain ⟨c1, xs1, a, hdv1, hc1, hslot1, ha1⟩ :=
          resolves_dataValue_slot r [] hsub
        have hle1 : sizeOf (Term.dataValue c1 xs1) ≤ sizeOf t := hdv1.sizeOf_le
        have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot1)
        obtain ⟨c, xs, hdv, hv⟩ :=
          ih (sizeOf a) (by simp at hn hle1 hlt2; omega) ha1 ho rfl
        refine ⟨c, xs, ?_, hv⟩
        have step1 : ChainResolves [r] t a :=
          hdv1.append (ChainResolves.data hc1 hslot1 ChainResolves.nil)
        have step2 : ChainResolves [r] t (Term.dataValue c xs) := step1.append hdv
        exact ChainResolves.field step2
    | _ =>
      cases h with
      | nil => simp [dataSeeView] at ho

theorem ChainResolves_nil_dv_unique {t : Term} {c₁ c₂ : ConName}
    {xs₁ xs₂ : List (Option Term)}
    (h1 : ChainResolves [] t (.dataValue c₁ xs₁))
    (h2 : ChainResolves [] t (.dataValue c₂ xs₂)) : c₁ = c₂ ∧ xs₁ = xs₂ := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t c₁ c₂ xs₁ xs₂ with
  | ind n ih =>
    cases h1 with
    | nil =>
      cases h2 with
      | nil => exact ⟨rfl, rfl⟩
    | field hsub1 =>
      cases h2 with
      | field hsub2 =>
        rename_i r' t'
        obtain ⟨c3, xs3, a1, hdv1, hc1, hslot1, ha1⟩ :=
          resolves_dataValue_slot r' [] hsub1
        obtain ⟨c4, xs4, a2, hdv2, hc2, hslot2, ha2⟩ :=
          resolves_dataValue_slot r' [] hsub2
        obtain ⟨rfl, rfl⟩ := ih (sizeOf t') (by simp at hn; omega) hdv1 hdv2 rfl
        have hle1 : sizeOf (Term.dataValue c3 xs3) ≤ sizeOf t' := hdv1.sizeOf_le
        have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot1)
        have haa : a1 = a2 := by
          rw [hslot1] at hslot2
          cases hslot2
          rfl
        subst haa
        obtain ⟨rfl, rfl⟩ := ih (sizeOf a1) (by simp at hlt hle1 hn; omega) ha1 ha2 rfl
        exact ⟨rfl, rfl⟩

theorem dataSeeG_wrap_other {η : ObservationEnvModel} {t : Term}
    (hf : ∀ r t', t ≠ .field r t') (hd : ∀ c xs, t ≠ .dataValue c xs)
    (rs : List FieldRef) :
    dataSeeG ι η (fieldPathWrap rs t) =
      normalizeData (some (projPathObs rs (dataSeeG ι η t))) := by
  cases rs with
  | nil =>
    simp only [fieldPathWrap, projPathObs]
    simp [normalizeData, Observation.atSort, dataSeeG_sort]
  | cons r rs' =>
    have hview_rs : dataSeeView ι η (r :: rs') t = none := by
      cases t with
      | field r' t' => exact absurd rfl (hf r' t')
      | dataValue c xs => exact absurd rfl (hd c xs)
      | _ => rfl
    have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') t) = none := by
      rw [dataSeeView_wrap]
      exact hview_rs
    have hview_t : dataSeeView ι η [] t = none := by
      cases t with
      | field r' t' => exact absurd rfl (hf r' t')
      | dataValue c xs => exact absurd rfl (hd c xs)
      | _ => rfl
    have hG : dataSeeG ι η (fieldPathWrap (r :: rs') t) =
        normalizeData (projectPath (r :: rs') (t.interpret ι η)) := by
      have h1 : dataSeeG ι η (fieldPathWrap (r :: rs') t) =
          normalizeData ((fieldPathWrap (r :: rs') t).interpret ι η) := by
        simp [dataSeeG, dataViewG, hview]
      rw [h1, interpret_wrap, interpretPath_other hf hd]
    cases ht : t.interpret ι η with
    | none =>
      have hGt : dataSeeG ι η t = Observation.default .data := by
        simp [dataSeeG, dataViewG, hview_t, ht, normalizeData]
      rw [hG, ht, projectPath_none_default (by simp), normalizeData_default, hGt,
        projPathObs_default (by simp), normalizeData_default]
    | some x =>
      have hGt : dataSeeG ι η t = normalizeData (some x) := by
        simp [dataSeeG, dataViewG, hview_t, ht]
      rw [hG, ht, projectPath_some_projPathObs, hGt,
        projPathObs_normalize (by simp : (r :: rs') ≠ [])]

theorem dataSeeG_fieldPathWrap_general {η : ObservationEnvModel}
    {rs : List FieldRef} {t : Term} :
    dataSeeG ι η (fieldPathWrap rs t) =
      normalizeData (some (projPathObs rs (dataSeeG ι η t))) := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t with
  | ind n ih =>
    cases t with
    | field r' t' =>
      have h1 : dataSeeG ι η (fieldPathWrap (r' :: rs) t') =
          normalizeData (some (projPathObs (r' :: rs) (dataSeeG ι η t'))) :=
        ih (sizeOf t') (by simp at hn; omega) rfl
      have h2 : dataSeeG ι η (.field r' t') =
          normalizeData (some ((dataSeeG ι η t').projectField r')) :=
        ih (sizeOf t') (by simp at hn; omega) (rs := [r']) rfl
      rw [show dataSeeG ι η (fieldPathWrap rs (.field r' t')) =
          normalizeData (some (projPathObs (r' :: rs) (dataSeeG ι η t'))) from h1, h2]
      cases rs with
      | nil =>
        simp only [projPathObs]
        exact (normalizeData_idem _).symm
      | cons r rs =>
        rw [projPathObs_normalize (by simp : (r :: rs) ≠ [])]
        simp only [projPathObs]
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [fieldPathWrap, projPathObs]
        simp [normalizeData, Observation.atSort, dataSeeG_sort]
      | cons r rs' =>
        rw [dataSeeG_dataValue]
        by_cases hc : c = r.constructor
        · subst hc
          cases hslot : xs[r.position]? with
          | none =>
            have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by simp [hslot]
            have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                none := by
              rw [dataSeeView_wrap]
              simp [dataSeeView, dataViewSlot_lookup, hslot]
            have hL : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                Observation.default .data := by
              have h1 : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                  normalizeData (interpretPath ι η (r :: rs') (.dataValue r.constructor xs)) := by
                simp [dataSeeG, dataViewG, hview, interpret_wrap]
              rw [h1]
              simp [interpretPath, interpretPathSlot_eq_none hnone, normalizeData_default]
            have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                Observation.default (fieldPathLastResult (r :: rs')) := by
              cases rs' with
              | nil =>
                simp [projPathObs, Observation.projectField, dataViewSlots_lookup, hslot,
                  fieldPathLastResult]
              | cons r2 rs2 =>
                have step1 : projPathObs (r :: r2 :: rs2)
                      (.dataValue r.constructor (dataViewSlots ι η xs)) =
                    projPathObs (r2 :: rs2) (Observation.default r.result) := by
                  have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                      Observation.default r.result := by
                    simp [Observation.projectField, dataViewSlots_lookup, Option.map_none, Option.map_some, hslot]
                  show projPathObs (r2 :: rs2) ((Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r) = _
                  rw [hproj1]
                rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                rfl
            rw [hL, hproj, normalizeData_default]
          | some slot =>
            cases slot with
            | none =>
              have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by simp [hslot]
              have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                  none := by
                rw [dataSeeView_wrap]
                simp [dataSeeView, dataViewSlot_lookup, hslot]
              have hL : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                  Observation.default .data := by
                have h1 : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                    normalizeData (interpretPath ι η (r :: rs') (.dataValue r.constructor xs)) := by
                  simp [dataSeeG, dataViewG, hview, interpret_wrap]
                rw [h1]
                simp [interpretPath, interpretPathSlot_eq_none hnone, normalizeData_default]
              have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                  Observation.default (fieldPathLastResult (r :: rs')) := by
                cases rs' with
                | nil =>
                  simp [projPathObs, Observation.projectField, dataViewSlots_lookup, hslot,
                    fieldPathLastResult]
                | cons r2 rs2 =>
                  have step1 : projPathObs (r :: r2 :: rs2)
                        (.dataValue r.constructor (dataViewSlots ι η xs)) =
                      projPathObs (r2 :: rs2) (Observation.default r.result) := by
                    have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                        Observation.default r.result := by
                      simp [Observation.projectField, dataViewSlots_lookup, Option.map_none, Option.map_some, hslot]
                    show projPathObs (r2 :: rs2) ((Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r) = _
                    rw [hproj1]
                  rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                  rfl
              rw [hL, hproj, normalizeData_default]
            | some a =>
              have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
              have hIHa : dataSeeG ι η (fieldPathWrap rs' a) =
                  normalizeData (some (projPathObs rs' (dataSeeG ι η a))) :=
                ih (sizeOf a) (by simp at hlt hn; omega) rfl
              have hentry : (dataViewSlots ι η xs)[r.position]? = some (dataViewG ι η a) := by
                simp [dataViewSlots_lookup, hslot]
              cases hview' : dataSeeView ι η rs' a with
              | some o =>
                have hos : o.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hview').1
                by_cases hs : o.sort = r.result
                · have hrdata : r.result = .data := hs.symm.trans hos
                  have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                      some o := by
                    rw [dataSeeView_wrap]
                    simp [dataSeeView, dataViewSlot_lookup, hslot, hview', hs]
                  have hL : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) = o := by
                    simp [dataSeeG, dataViewG, hview, normalizeData, Observation.atSort, hos]
                  obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                  have hoas : oa.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hoa).1
                  have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hoa]
                  have hG_a : dataSeeG ι η a = oa := by
                    simp [dataSeeG, hGa, normalizeData, Observation.atSort, hoas]
                  have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                      oa := by
                    simp [Observation.projectField, hentry, hGa, hoas, hrdata]
                  have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                      projPathObs rs' oa := by
                    simp only [projPathObs, hproj1]
                  have hv2 : dataSeeView ι η [] (fieldPathWrap rs' a) = some o := by
                    rw [dataSeeView_wrap]; exact hview'
                  have hL2 : dataSeeG ι η (fieldPathWrap rs' a) = o := by
                    simp [dataSeeG, dataViewG, hv2, normalizeData, Observation.atSort, hos]
                  rw [hL2] at hIHa
                  rw [hL, hproj, ← hG_a]
                  exact hIHa
                · have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                      none := by
                    rw [dataSeeView_wrap]
                    simp [dataSeeView, dataViewSlot_lookup, hslot, hview', hs]
                  have hL : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                      Observation.default .data := by
                    have h1 : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                        normalizeData (interpretPath ι η (r :: rs') (.dataValue r.constructor xs)) := by
                      simp [dataSeeG, dataViewG, hview, interpret_wrap]
                    rw [h1]
                    cases ha : a.interpret ι η with
                    | none =>
                      obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                      obtain ⟨x0, hx0, -⟩ := interpretPath_some_of_dataSeeView_some (ι := ι) hoa
                      rw [interpretPath_nil, ha] at hx0
                      cases hx0
                    | some y =>
                      have hydata : y.sort = .data :=
                        interpret_sort_data_of_dataSeeView_some hview' ha
                      have hyne : y.sort ≠ r.result :=
                        fun h => hs (hos.trans (hydata.symm.trans h))
                      have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
                          some (some (Observation.default
                            (fieldPathLastResult (r :: rs')))) :=
                        interpretPathSlot_lookup_cons_of_sort_ne hslot ha hyne
                      simp [interpretPath, hslot', normalizeData_default]
                  have hrne : r.result ≠ .data := fun h => hs (hos.trans h.symm)
                  have hrne' : (.data : «Sort») ≠ r.result := fun h => hrne h.symm
                  obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview'
                  have hoas : oa.sort = .data := (dataSeeView_some_sort_and_result (ι := ι) hoa).1
                  have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hoa]
                  have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                      Observation.default r.result := by
                    simp [Observation.projectField, hentry, hGa, hoas, hrne']
                  have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                      Observation.default (fieldPathLastResult (r :: rs')) := by
                    cases rs' with
                    | nil => simp [projPathObs, hproj1, fieldPathLastResult]
                    | cons r2 rs2 =>
                      have step1 : projPathObs (r :: r2 :: rs2)
                            (.dataValue r.constructor (dataViewSlots ι η xs)) =
                          projPathObs (r2 :: rs2) (Observation.default r.result) := by
                        simp only [projPathObs, hproj1]
                      rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                      rfl
                  rw [hL, hproj, normalizeData_default]
              | none =>
                have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                    none := by
                  rw [dataSeeView_wrap]
                  simp [dataSeeView, dataViewSlot_lookup, hslot, hview']
                have hL : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                    normalizeData (interpretPath ι η (r :: rs') (.dataValue r.constructor xs)) := by
                  simp [dataSeeG, dataViewG, hview, interpret_wrap]
                have hIHa2 : dataSeeG ι η (fieldPathWrap rs' a) =
                    normalizeData (interpretPath ι η rs' a) := by
                  have hv2 : dataSeeView ι η [] (fieldPathWrap rs' a) = none := by
                    rw [dataSeeView_wrap]; exact hview'
                  simp [dataSeeG, dataViewG, hv2, interpret_wrap]
                cases ha : a.interpret ι η with
                | none =>
                  have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
                      some (some (Observation.default (fieldPathLastResult (r :: rs')))) :=
                    interpretPathSlot_lookup_cons_none hslot ha
                  have hvna : dataSeeView ι η [] a = none := by
                    cases hvna' : dataSeeView ι η [] a with
                    | none => rfl
                    | some oa =>
                      obtain ⟨x0, hx0, -⟩ := interpretPath_some_of_dataSeeView_some (ι := ι) hvna'
                      rw [interpretPath_nil, ha] at hx0
                      cases hx0
                  have hGa : dataViewG ι η a = none := by simp [dataViewG, hvna, ha]
                  have hG_a : dataSeeG ι η a = Observation.default .data := by
                    simp [dataSeeG, hGa, normalizeData]
                  have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                      Observation.default r.result := by
                    simp [Observation.projectField, hentry, hGa]
                  have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                      Observation.default (fieldPathLastResult (r :: rs')) := by
                    cases rs' with
                    | nil => simp [projPathObs, hproj1, fieldPathLastResult]
                    | cons r2 rs2 =>
                      have step1 : projPathObs (r :: r2 :: rs2)
                            (.dataValue r.constructor (dataViewSlots ι η xs)) =
                          projPathObs (r2 :: rs2) (Observation.default r.result) := by
                        simp only [projPathObs, hproj1]
                      rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                      rfl
                  have hLdef : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                      Observation.default .data := by
                    rw [hL]
                    simp only [interpretPath, ↓reduceIte, hslot']
                    exact normalizeData_default _
                  rw [hLdef, hproj, normalizeData_default]
                | some y =>
                  by_cases hy : y.sort = r.result
                  · have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
                        some (interpretPath ι η rs' a) :=
                      interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
                    cases hvna : dataSeeView ι η [] a with
                    | some oa =>
                      have hoas : oa.sort = .data :=
                        (dataSeeView_some_sort_and_result (ι := ι) hvna).1
                      have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hvna]
                      have hG_a : dataSeeG ι η a = oa := by
                        simp [dataSeeG, hGa, normalizeData, Observation.atSort, hoas]
                      have hydata : y.sort = .data :=
                        interpret_sort_data_of_dataSeeView_some hvna ha
                      have hrdata : r.result = .data := hy.symm.trans hydata
                      have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                          oa := by
                        simp [Observation.projectField, hentry, hGa, hoas, hrdata]
                      have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                          projPathObs rs' oa := by
                        simp only [projPathObs, hproj1]
                      rw [hL]
                      simp only [interpretPath, ↓reduceIte, hslot']
                      rw [← hIHa2, hIHa, hG_a, hproj]
                    | none =>
                      have hGa : dataViewG ι η a = some y := by simp [dataViewG, hvna, ha]
                      have hG_a : dataSeeG ι η a = normalizeData (some y) := by
                        simp [dataSeeG, hGa]
                      have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                          y := by
                        simp [Observation.projectField, hentry, hGa, hy]
                      have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                          projPathObs rs' y := by
                        simp only [projPathObs, hproj1]
                      rw [hL]
                      simp only [interpretPath, ↓reduceIte, hslot']
                      rw [← hIHa2, hIHa, hG_a, hproj]
                      cases rs' with
                      | nil =>
                        simp only [projPathObs]
                        exact normalizeData_idem _
                      | cons r2 rs2 =>
                        rw [projPathObs_normalize (by simp : (r2 :: rs2) ≠ [])]
                  · have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
                        some (some (Observation.default
                          (fieldPathLastResult (r :: rs')))) :=
                      interpretPathSlot_lookup_cons_of_sort_ne hslot ha hy
                    have hLdef : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue r.constructor xs)) =
                        Observation.default .data := by
                      rw [hL]
                      simp [interpretPath, hslot', normalizeData_default]
                    cases hvna : dataSeeView ι η [] a with
                    | some oa =>
                      have hoas : oa.sort = .data :=
                        (dataSeeView_some_sort_and_result (ι := ι) hvna).1
                      have hGa : dataViewG ι η a = some oa := by simp [dataViewG, hvna]
                      have hydata : y.sort = .data :=
                        interpret_sort_data_of_dataSeeView_some hvna ha
                      have hrne' : (.data : «Sort») ≠ r.result :=
                        fun h => hy (hydata.trans h)
                      have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                          Observation.default r.result := by
                        simp [Observation.projectField, hentry, hGa, hoas, hrne']
                      have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                          Observation.default (fieldPathLastResult (r :: rs')) := by
                        cases rs' with
                        | nil => simp [projPathObs, hproj1, fieldPathLastResult]
                        | cons r2 rs2 =>
                          have step1 : projPathObs (r :: r2 :: rs2)
                                (.dataValue r.constructor (dataViewSlots ι η xs)) =
                              projPathObs (r2 :: rs2) (Observation.default r.result) := by
                            simp only [projPathObs, hproj1]
                          rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                          rfl
                      rw [hLdef, hproj, normalizeData_default]
                    | none =>
                      have hGa : dataViewG ι η a = some y := by simp [dataViewG, hvna, ha]
                      have hproj1 : (Observation.dataValue r.constructor (dataViewSlots ι η xs)).projectField r =
                          Observation.default r.result := by
                        simp [Observation.projectField, hentry, hGa, hy]
                      have hproj : projPathObs (r :: rs') (.dataValue r.constructor (dataViewSlots ι η xs)) =
                          Observation.default (fieldPathLastResult (r :: rs')) := by
                        cases rs' with
                        | nil => simp [projPathObs, hproj1, fieldPathLastResult]
                        | cons r2 rs2 =>
                          have step1 : projPathObs (r :: r2 :: rs2)
                                (.dataValue r.constructor (dataViewSlots ι η xs)) =
                              projPathObs (r2 :: rs2) (Observation.default r.result) := by
                            simp only [projPathObs, hproj1]
                          rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
                          rfl
                      rw [hLdef, hproj, normalizeData_default]
        · have hview : dataSeeView ι η [] (fieldPathWrap (r :: rs') (.dataValue c xs)) =
              none := by
            rw [dataSeeView_wrap]
            simp [dataSeeView, hc]
          have hL : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue c xs)) =
              Observation.default .data := by
            have h1 : dataSeeG ι η (fieldPathWrap (r :: rs') (.dataValue c xs)) =
                normalizeData (interpretPath ι η (r :: rs') (.dataValue c xs)) := by
              simp [dataSeeG, dataViewG, hview, interpret_wrap]
            rw [h1]
            simp [interpretPath, hc, normalizeData_default]
          have hproj : projPathObs (r :: rs') (.dataValue c (dataViewSlots ι η xs)) =
              Observation.default (fieldPathLastResult (r :: rs')) := by
            cases rs' with
            | nil => simp [projPathObs, Observation.projectField, hc, fieldPathLastResult]
            | cons r2 rs2 =>
              have step1 : projPathObs (r :: r2 :: rs2)
                    (.dataValue c (dataViewSlots ι η xs)) =
                  projPathObs (r2 :: rs2) (Observation.default r.result) := by
                simp only [projPathObs, Observation.projectField, hc, ↓reduceIte]
              rw [step1, projPathObs_default (by simp : (r2 :: rs2) ≠ [])]
              rfl
          rw [hL, hproj, normalizeData_default]
    | _ =>
      exact dataSeeG_wrap_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) rs

theorem dataSeeG_field_data {η : ObservationEnvModel} {t : Term} {r : FieldRef}
    (hr : r.result = .data) :
    dataSeeG ι η (.field r t) = (dataSeeG ι η t).projectField r := by
  have h := dataSeeG_fieldPathWrap_general (ι := ι) (rs := [r]) (t := t) (η := η)
  simpa [fieldPathWrap, projPathObs, normalizeData, Observation.atSort,
    Observation.projectField_sort, hr] using h


theorem projPathObs_eq_of_projectObservePath_some {rs : List FieldRef}
    {o result : Observation}
    (h : projectObservePath rs (some o) = some result) :
    projPathObs rs o = result := by
  induction rs generalizing o result with
  | nil =>
    simp only [projectObservePath, Option.some.injEq] at h
    exact h
  | cons r rs ih =>
    simp only [projectObservePath] at h
    cases hstep : projectObserveOption r (some o) with
    | none =>
      rw [hstep, projectObservePath_none] at h
      cases h
    | some x =>
      rw [hstep] at h
      have hx : o.projectField r = x := projectObserveOption_projectField hstep
      simp only [projPathObs]
      rw [hx]
      exact ih h

theorem dataSeeG_fieldPathWrap {η : ObservationEnvModel} {route : List FieldRef}
    {t : Term} (h : ∀ r ∈ route, r.result = .data) :
    dataSeeG ι η (fieldPathWrap route t) = projPathObs route (dataSeeG ι η t) := by
  induction route generalizing t with
  | nil => rfl
  | cons r rs ih =>
    show dataSeeG ι η (fieldPathWrap rs (.field r t)) = _
    rw [ih (fun r' hr' => h r' (List.mem_cons_of_mem r hr')),
      dataSeeG_field_data (h r (by simp))]
    rfl

end Benitoite.Release.Refinement
