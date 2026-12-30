import Benitoite.Release.Refinement.MathReading
import Benitoite.Release.Refinement.LogicSound
import Benitoite.Release.Refinement.ConjunctionMeaning
import Benitoite.Release.Refinement.ObservationInterpretation
import Benitoite.Release.Refinement.ScopePublicValues
import Benitoite.Release.Refinement.TypeBounds

/-!
# 結果の篩の範囲が成り立つことの形

結果の篩の範囲 `ResultScope` が記号の意味と環境で成り立つことの形である。範囲の関数の行の結果の篩が
全ての閉じた型引数の具体化と引数で成り立つこと（引数が代入した引数の型の数学の意味と引数の篩を満たすなら、適用の値が
代入した結果の型の数学の意味を満たす）と、本体の検査の範囲（`recursion`）では measure の値が今の環境の値より
小さい引数で同じ成分の関数の結果の篩が成り立つこと（縮小する再帰の帰納の仮定）を含める。どれも型付けの規則・
定義の表の健全性・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 結果の篩の範囲が成り立つこと -/

/-- 引数の観測の列の環境（最後の引数が番号 0。列の外と観測の無い引数は `none`）。 -/
def ObservationEnvModel.ofArgs (os : List (Option Observation)) : ObservationEnvModel :=
  fun i => (os.reverse[i]?).join

/-- 型変数の割当を、型引数の sort の列に替えた記号の意味（多相の関数の一つの具体化）。 -/
def SymbolModel.withTypeArgs (ι : SymbolModel) (τs : List (Option «Sort»)) : SymbolModel :=
  { ι with tvarSort := fun i => (τs[i]?).join }

/-- 欄の値の大きさは、欄の列の大きさの和を超えない。 -/
theorem Observation.dataSize_le_slots : (xs : List (Option Observation)) → ∀ (j : Nat) (o : Observation),
    xs[j]? = some (some o) →
    o.dataSize ≤ Observation.dataSizeSlots xs
  | [], j, o, h => by simp at h
  | x :: xs, 0, o, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [Observation.dataSizeSlots]
    omega
  | x :: xs, j + 1, o, h => by
    simp only [List.getElem?_cons_succ] at h
    have := Observation.dataSize_le_slots xs j o h
    cases x <;> simp only [Observation.dataSizeSlots] <;> omega

private theorem dataSize_ite_pos {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]
private theorem dataSize_ite_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- 名前の空でない構成子の値の大きさは、1 と欄の列の大きさの和である。 -/
theorem Observation.dataSize_dataValue {c : ConName} (hc : c ≠ "") (xs : List (Option Observation)) :
    (Observation.dataValue c xs).dataSize = 1 + Observation.dataSizeSlots xs := by
  have hb : ¬ (c == "") = true := by simpa using hc
  simp only [Observation.dataSize]
  rw [dataSize_ite_neg hb]

/-- 名前の空でない構成子の値の欄の大きさは、構成子の値の大きさより小さい。 -/
theorem Observation.dataSize_field_lt {c : ConName} {xs : List (Option Observation)} {j : Nat} {o : Observation}
    (hc : c ≠ "") (h : xs[j]? = some (some o)) : o.dataSize < (Observation.dataValue c xs).dataSize := by
  have := Observation.dataSize_le_slots xs j o h
  rw [Observation.dataSize_dataValue hc]
  omega

/-- リストの値の要素の大きさは、リストの値の大きさより小さい。 -/
theorem Observation.dataSize_elem_lt {xs : List (Option Observation)} {j : Nat} {o : Observation}
    (h : xs[j]? = some (some o)) : o.dataSize < (Observation.listValue xs).dataSize := by
  have := Observation.dataSize_le_slots xs j o h
  have hj : j < xs.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [Observation.dataSize]
  omega

/-- 名前の空でない構成子の値のリストの欄の要素の大きさは、構成子の値の大きさより小さい。 -/
theorem Observation.dataSize_field_elem_lt {c : ConName} {xs ys : List (Option Observation)} {j k : Nat}
    {o : Observation} (hc : c ≠ "") (hf : xs[j]? = some (some (.listValue ys))) (he : ys[k]? = some (some o)) :
    o.dataSize < (Observation.dataValue c xs).dataSize :=
  Nat.lt_trans (Observation.dataSize_elem_lt he) (Observation.dataSize_field_lt hc hf)

/-- どの sort の既定値の大きさも 0 である（data の既定値 `dataValue "" []` とリストの既定値 `listValue []` を含む）。 -/
theorem Observation.dataSize_default (s : «Sort») : (Observation.default s).dataSize = 0 := by
  cases s with
  | target t => cases t <;> rfl
  | _ => rfl

/-- 欄の射影（設計の葉 `dataSizeField`）: 名前の空でない構成子の値を欄へ射影した値の大きさは、元の値より小さい。欄が
欠けるか、構成子が違うか、欄の sort が合わずに既定値に落ちる場合も、既定値の大きさが 0 なので成り立つ。 -/
theorem Observation.dataSize_projectField_lt {c : ConName} {xs : List (Option Observation)} (hc : c ≠ "")
    (r : FieldRef) : ((Observation.dataValue c xs).projectField r).dataSize < (Observation.dataValue c xs).dataSize := by
  have hpos : 0 < (Observation.dataValue c xs).dataSize := by
    rw [Observation.dataSize_dataValue hc]; omega
  have hd : (Observation.default r.result).dataSize < (Observation.dataValue c xs).dataSize := by
    rw [Observation.dataSize_default]; exact hpos
  simp only [Observation.projectField]
  by_cases h1 : c = r.constructor
  · rw [dataSize_ite_pos h1]
    cases hx : xs[r.position]? with
    | none => exact hd
    | some ox =>
      cases ox with
      | none => exact hd
      | some x =>
        by_cases h2 : x.sort = r.result
        · show (if x.sort = r.result then x else Observation.default r.result).dataSize < _
          rw [dataSize_ite_pos h2]; exact Observation.dataSize_field_lt hc hx
        · show (if x.sort = r.result then x else Observation.default r.result).dataSize < _
          rw [dataSize_ite_neg h2]; exact hd
  · rw [dataSize_ite_neg h1]; exact hd

/-- 欄の列の大きさの和は、先頭を除いた列の和より小さくならない。 -/
theorem Observation.dataSizeSlots_tail_le (xs : List (Option Observation)) :
    Observation.dataSizeSlots xs.tail ≤ Observation.dataSizeSlots xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs => cases x <;> simp only [List.tail_cons, Observation.dataSizeSlots] <;> omega

/-- リストの末尾（設計の葉 `dataSizeListSlice` の `listSlice(l, 1, List.length(l))`）: 空でないリストの値の先頭を
除いた値の大きさは、元の値より小さい。 -/
theorem Observation.dataSize_tail_lt {xs : List (Option Observation)} (h : xs ≠ []) :
    (Observation.listValue xs.tail).dataSize < (Observation.listValue xs).dataSize := by
  have := Observation.dataSizeSlots_tail_le xs
  have hl : xs.tail.length + 1 = xs.length := by
    cases xs with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  simp only [Observation.dataSize]
  omega

/-- 組込みの `listSlice` の観測の形（`LogicBuiltin.eval .listSlice`）で、空でないリストの `listSlice(l, 1, List.length(l))`
の値の大きさは、元のリストの値より小さい。 -/
theorem Observation.dataSize_listSlice_one_lt {xs : List (Option Observation)} (h : xs ≠ []) :
    ∃ ys, LogicBuiltin.eval .listSlice [some (.listValue xs), some (.integer 1), some (.integer xs.length)] =
      some (.listValue ys) ∧ (Observation.listValue ys).dataSize < (Observation.listValue xs).dataSize := by
  have hpos : 1 ≤ xs.length := by
    cases xs with
    | nil => exact absurd rfl h
    | cons _ _ => simp
  refine ⟨(xs.drop 1).take (((xs.length : Int) - 1).toNat), ?_, ?_⟩
  · have hc : (0 : Int) ≤ 1 ∧ (1 : Int) ≤ (xs.length : Int) ∧ (xs.length : Int) ≤ (xs.length : Int) := by omega
    simp only [LogicBuiltin.eval]
    rw [dataSize_ite_pos hc]
    rfl
  · have htake : (xs.drop 1).take (((xs.length : Int) - 1).toNat) = xs.tail := by
      rw [List.drop_one]
      apply List.take_of_length_le
      simp only [List.length_tail]
      omega
    rw [htake]
    exact Observation.dataSize_tail_lt h

/-- 行の measure の値。`metric` は引数の環境での項の値、`listLength` は宣言の位置の引数のリストの長さ、`dataSize` は
宣言の位置の引数の data か list の値の大きさ（`Observation.dataSize`）である。位置の引数が求める形の観測でなければ値を
持たない。 -/
def LogicDef.measureAt (d : LogicDef) (ι : SymbolModel) (os : List (Option Observation)) : Option Int :=
  match d.measure with
  | .metric e =>
    match e.interpret ι (ObservationEnvModel.ofArgs os) with
    | some (.integer n) => some n
    | _ => none
  | .listLength i =>
    match (os[i]?).join with
    | some (.listValue xs) => some xs.length
    | _ => none
  | .dataSize i =>
    match (os[i]?).join with
    | some (.dataValue c xs) => some ((Observation.dataValue c xs).dataSize : Int)
    | some (.listValue xs) => some ((Observation.listValue xs).dataSize : Int)
    | _ => none

/-- `dataSize` の行の measure の値は、位置の引数の data の値の大きさである。 -/
theorem LogicDef.measureAt_dataSize {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i) (ι : SymbolModel)
    {os : List (Option Observation)} {c : ConName} {xs : List (Option Observation)}
    (ho : (os[i]?).join = some (.dataValue c xs)) :
    d.measureAt ι os = some ((Observation.dataValue c xs).dataSize : Int) := by
  unfold LogicDef.measureAt
  rw [hm]
  dsimp only
  simp only [ho]

/-- `dataSize` の行の measure の値は、位置の引数がリストの値なら、そのリストの値の大きさ（節の数と要素の大きさの和）で
ある。 -/
theorem LogicDef.measureAt_dataSize_list {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i) (ι : SymbolModel)
    {os : List (Option Observation)} {xs : List (Option Observation)}
    (ho : (os[i]?).join = some (.listValue xs)) :
    d.measureAt ι os = some ((Observation.listValue xs).dataSize : Int) := by
  unfold LogicDef.measureAt
  rw [hm]
  dsimp only
  simp only [ho]

/-- 例: 欄に構成子の値を持つ値 `Node(Leaf, Leaf)` の大きさは 3 で、欄 `Leaf` の大きさ 1 より大きい。 -/
example : (Observation.dataValue "Node" [some (.dataValue "Leaf" []), some (.dataValue "Leaf" [])]).dataSize = 3 := by
  decide

namespace RoseSizeExample

/-- 多分木 `Node(value: Integer, children: List[Tree])` の値 `Node(2, [])`。 -/
def leaf : Observation := .dataValue "Node" [some (.integer 2), some (.listValue [])]
/-- 欄 `[Node(2, [])]`。 -/
def children : Observation := .listValue [some leaf]
/-- 値 `Node(1, [Node(2, [])])`。 -/
def root : Observation := .dataValue "Node" [some (.integer 1), some children]

/-- 子 `Node(2, [])` と欄 `[Node(2, [])]` は、親 `Node(1, [Node(2, [])])` より小さい（大きさは 1・2・3）。 -/
example : leaf.dataSize = 1 ∧ children.dataSize = 2 ∧ root.dataSize = 3 ∧
    leaf.dataSize < root.dataSize ∧ children.dataSize < root.dataSize := by
  decide

/-- 欄にリストだけを持つ `Rose(children: List[Rose])` の値 `Rose([Rose([])])` の子 `Rose([])` は、親より小さい
（大きさは 1 と 3）。リストの中を数えない形では、どちらも大きさ 1 だった。 -/
example : (Observation.dataValue "Rose" [some (.listValue [])]).dataSize <
    (Observation.dataValue "Rose" [some (.listValue [some (.dataValue "Rose" [some (.listValue [])])])]).dataSize := by
  decide

/-- 相互再帰の `size(t)`・`sizeAll(ts)`（どちらも measure は `dataSize`）の三つの呼出しの義務の値の例。`t` を
`Node(1, [Node(2, [])])`、`ts` を `[Node(1, [Node(2, [])])]` とすると、`dataSize(cs) < dataSize(t)`（2 と 3）、
`dataSize(first) < dataSize(ts)`（3 と 4）、`dataSize(rest) < dataSize(ts)`（0 と 4）が成り立つ。 -/
example : children.dataSize < root.dataSize ∧
    root.dataSize < (Observation.listValue [some root]).dataSize ∧
    (Observation.listValue []).dataSize < (Observation.listValue [some root]).dataSize := by
  decide

/-- 同じ義務で、リストの関数の measure を長さにすると、`size(first)` の義務 `dataSize(first) < List.length(ts)` が
偽になる（3 と 1）。 -/
example : ¬ root.dataSize < ([some root] : List (Option Observation)).length := by
  decide

/-- 名前の空な既定値の大きさは 0 で、欄を持つ構成子の値は 1 以上である。 -/
example : (Observation.dataValue "" []).dataSize = 0 ∧ (Observation.default .data).dataSize = 0 ∧
    0 < leaf.dataSize := by
  decide

/-- 多分木の引数の位置の観測がリストの値なら、`dataSize` の measure の値はリストの値の大きさである。 -/
example : (Observation.listValue [some root]).dataSize = 4 := by
  decide

end RoseSizeExample

/-- 型の代入は sort を変えない（sort を持つ型の代入の像は同じ sort を持つ）。 -/
theorem Ty.sort?_subst_of {a : Ty} {s : «Sort»} (h : a.sort? = some s) (ts : List Ty) :
    (a.subst ts []).sort? = some s :=
  Ty.hasSort_bind (a := a) h _

/-- 型の意味を持つ観測は、型の sort へそろえても変わらない。 -/
theorem MathMeaning.alignTo_sort {cons ι η a o} (h : MathMeaning cons ι η a o) :
    Observation.alignTo a.sort? o = o := by
  cases hs : a.sort? with
  | none => rfl
  | some s =>
    obtain ⟨ob, rfl, hob⟩ := h.observed hs
    simp [Observation.alignTo, hob]

/-- 引数の列の数学の意味。`i` 番目の引数の型は、前の引数の観測（`os.take i`、最後のものが番号 0）を外の環境に置いて
読む（宣言の引数の型の篩は、自己が番号 0、前の引数が 1 から）。 -/
def MathArgs (cons : ConName → Option ConDecl) (ι : SymbolModel) (as : List Ty) (os : List (Option Observation)) :
    Prop :=
  as.length = os.length ∧
    ∀ i a o, as[i]? = some a → os[i]? = some o →
      MathMeaning cons ι (ObservationEnvModel.ofArgs (os.take i)) a o

/-- 型引数の列の sort の列（記号の意味の型変数の割当と、適用の型引数の列に渡す）。 -/
def Ty.typeArgSorts (ts : List Ty) : List (Option «Sort») := ts.map Ty.sort?

/-- 記号の意味 `ι` で、関数 `f` の行の結果の篩が、閉じた型引数の列 `ts` と引数の観測の列 `os` の適用で成り立つ:
引数が代入した引数の型の数学の意味（前の引数を環境に置く）と引数の篩を満たすなら、適用の値は、引数の環境（最後の
引数が番号 1、自己が番号 0）で代入した結果の型の数学の意味を満たす。結果の型が観測を持つなら、適用は観測を持ち、
その sort は結果の型の sort である。型変数の割当は `ts` の sort の列である。型引数は継続の型でない（呼出しの型引数の
適格さ `SignatureInstance.ordinary` が与え、型の代入の補題 `Ty.LeQ.subst`・`Ty.subst_wf` が求める）。 -/
def LogicDefs.ResultHoldsAt (cons : ConName → Option ConDecl) (L : LogicDefs) (ι : SymbolModel) (f : FunName)
    (ts : List Ty) (os : List (Option Observation)) : Prop :=
  ∀ d, L.lookup f = some d → ts.length = d.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
    MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os →
    (∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) →
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) (d.ret.subst ts [])
      (ι.apply (.defined f) (Ty.typeArgSorts ts) os)

/-- 結果の篩の行の成り立ちの結論は、結果の型の sort へそろえた適用の値が適用の値そのものであることを含む（論理の項の
適用の解釈 `Term.interpret` は `Observation.alignTo` を通すので、値を既定値へ潰さない）。 -/
theorem LogicDefs.ResultHoldsAt.alignTo {cons L ι f ts os d} (h : LogicDefs.ResultHoldsAt cons L ι f ts os)
    (hd : L.lookup f = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    Observation.alignTo (d.ret.subst ts []).sort? (ι.apply (.defined f) (Ty.typeArgSorts ts) os) =
      ι.apply (.defined f) (Ty.typeArgSorts ts) os :=
  (h d hd hl hw ho ha hr).alignTo_sort

/-- 結果の型が sort を持つなら、適用は観測を持ち、その sort は結果の型の sort である。 -/
theorem LogicDefs.ResultHoldsAt.observed {cons L ι f ts os d s} (h : LogicDefs.ResultHoldsAt cons L ι f ts os)
    (hd : L.lookup f = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true)
    (hs : d.ret.sort? = some s) :
    ∃ r, ι.apply (.defined f) (Ty.typeArgSorts ts) os = some r ∧ r.sort = s :=
  (h d hd hl hw ho ha hr).observed (Ty.sort?_subst_of hs ts)

/-- 記号の意味 `ι` と環境 `η` での範囲 `A` の成り立ち。`A.allowed` の関数は全ての閉じた具体化と引数で結果の篩を
満たし、`A.recursion = some (fs, m)` なら、`fs` の関数は、measure の値が 0 以上で `m` の `η` での値より小さい全ての
具体化と引数で結果の篩を満たす。 -/
def ScopeHoldsAt (cons : ConName → Option ConDecl) (L : LogicDefs) (ι : SymbolModel) (η : ObservationEnvModel)
    (A : ResultScope) : Prop :=
  (∀ f ∈ A.allowed, ∀ ts os, L.ResultHoldsAt cons ι f ts os) ∧
  ∀ fs m, A.recursion = some (fs, m) → ∀ g ∈ fs, ∀ d, L.lookup g = some d → ∀ ts os k n,
    d.measureAt (ι.withTypeArgs (Ty.typeArgSorts ts)) os = some k → m.interpret ι η = some (.integer n) →
    0 ≤ k → k < n → L.ResultHoldsAt cons ι g ts os

/-- 標準のモデル `std` での範囲の成り立ち（`std` は成分ごとの評価器が与える。ここでは引数に置く）。 -/
def ScopeHoldsStd (cons : ConName → Option ConDecl) (std : SymbolModel) (L : LogicDefs) (η : ObservationEnvModel)
    (A : ResultScope) : Prop :=
  ScopeHoldsAt cons L std η A

/-- 空の範囲は、どの記号の意味と環境でも成り立つ。 -/
theorem ScopeHoldsAt.empty (cons : ConName → Option ConDecl) (L : LogicDefs) (ι : SymbolModel)
    (η : ObservationEnvModel) : ScopeHoldsAt cons L ι η .empty :=
  ⟨fun f hf => by simp [ResultScope.empty] at hf, fun fs m h => by simp [ResultScope.empty] at h⟩

/-- 空の表の行は無いので、空の表の範囲はどの範囲でも成り立つ。 -/
theorem LogicDefs.resultHoldsAt_nil (cons : ConName → Option ConDecl) (ι : SymbolModel) (f : FunName)
    (ts : List Ty) (os : List (Option Observation)) : LogicDefs.ResultHoldsAt cons [] ι f ts os := by
  intro d hd
  simp at hd

theorem ScopeHoldsAt.nil (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (A : ResultScope) : ScopeHoldsAt cons [] ι η A :=
  ⟨fun f _ ts os => LogicDefs.resultHoldsAt_nil cons ι f ts os,
    fun _ _ _ g _ _ _ ts os _ _ _ _ _ _ => LogicDefs.resultHoldsAt_nil cons ι g ts os⟩

/-- 本体の外の範囲（measure の項を持たない）の成り立ちは、使える関数の結果の篩だけである。 -/
theorem ScopeHoldsAt.iff_of_noRecursion {cons L ι η A} (h : A.recursion = none) :
    ScopeHoldsAt cons L ι η A ↔ ∀ f ∈ A.allowed, ∀ ts os, L.ResultHoldsAt cons ι f ts os := by
  constructor
  · exact fun hs => hs.1
  · intro ha
    exact ⟨ha, fun fs m hm => by rw [h] at hm; cases hm⟩

/-- 一つずらした measure の項を、自己を置いた環境で読む値は、もとの項をもとの環境で読む値である。 -/
theorem Term.interpret_shift_withSelf (ι : SymbolModel) (η : ObservationEnvModel) (o : Option Observation)
    (m : Term) :
    (termBind (fun i => some (.var (shiftIndex 1 0 i))) m).interpret ι (η.withSelf o) = m.interpret ι η := by
  have hf : (fun i => (η.withSelf o) (shiftIndex 1 0 i)) = η := by
    funext i
    simp [shiftIndex, ObservationEnvModel.withSelf]
  simp only [termBind]
  rw [Term.interpret_rename_model m (shiftIndex 1 0) (η.withSelf o), hf]

/-- 自己の変数を束縛した下では、範囲を一つずらしても成り立つ。 -/
theorem ScopeHoldsAt.shift {cons L ι η A} (o : Option Observation) (h : ScopeHoldsAt cons L ι η A) :
    ScopeHoldsAt cons L ι (η.withSelf o) (A.shiftV 1 0) := by
  refine ⟨by simpa only [ResultScope.shiftV_allowed] using h.1, ?_⟩
  intro fs m' hm g hg d hd ts os k n hk hn h0 hlt
  cases hA : A.recursion with
  | none => simp [ResultScope.shiftV, hA] at hm
  | some p =>
    obtain ⟨fs₀, m⟩ := p
    simp only [ResultScope.shiftV, hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact h.2 _ m hA g hg d hd ts os k n hk (by rw [← Term.interpret_shift_withSelf ι η o m]; exact hn) h0 hlt

/-- 自己の変数を型 `a` で束縛した範囲（`Ty.LeQR` の篩の規則と仮引数の規則が渡す範囲）でも成り立つ。範囲の成り立ちは
使える関数と measure の項だけを読み、`A.extend a` のそれは `A.shiftV 1 0` のものである。 -/
theorem ScopeHoldsAt.extend {cons L ι η A} (a : Ty) (o : Option Observation) (h : ScopeHoldsAt cons L ι η A) :
    ScopeHoldsAt cons L ι (η.withSelf o) (A.extend a) := by
  have hs := h.shift o
  exact ⟨by simpa only [ResultScope.extend_allowed, ResultScope.shiftV_allowed] using hs.1,
    fun fs m hm => hs.2 fs m (by simpa only [ResultScope.extend_recursion] using hm)⟩

/-- 範囲の導出の健全性の形。導出の中の全ての検査の範囲で葉の行の実例が成り立つ（`ScopeLeaves`）ことだけを前提に
置く（`Entails.sound` と同じ形）。範囲の成り立ち（`ScopeHoldsAt`）と主張の成り立ちからこの前提を与えるのは
`ScopeLeavesFrom` の仮定である。 -/
theorem Entails.sound_scopeAt {L A S Φ p} (h : Entails L A S Φ p) :
    ∀ ι : SymbolModel, ∀ η : ObservationEnvModel, ScopeLeaves L A S ι η →
      (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun ι η hK hm => h.sound ι η hK hm

/-- 標準のモデル `std` での形は、上の形に標準のモデルを代入したものである。 -/
theorem Entails.sound_std {L A S Φ p} (h : Entails L A S Φ p) (std : SymbolModel) (η : ObservationEnvModel)
    (hK : ScopeLeaves L A S std η) (hm : ∀ q ∈ Φ, q.interpret std η = true) : p.interpret std η = true :=
  h.sound_scopeAt std η hK hm

end Benitoite.Release.Refinement
