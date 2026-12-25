import Benitoite.Release.Refinement.MathReading
import Benitoite.Release.Refinement.LogicSound
import Benitoite.Release.Refinement.ConjunctionMeaning
import Benitoite.Release.Refinement.ObservationInterpretation
import Benitoite.Release.Refinement.ScopePublicValues
import Benitoite.Release.Refinement.TypeBounds

/-!
# 数学の読みの部分型の健全性と、結果の篩の範囲が成り立つことの形

閉じた文脈と空の範囲で、数学の読みの部分型 `Ty.LeQR .math` の導出が `MathMeaning` を保つことを示す。今の
`Ty.LeQ` の篩の規則は担い手の事実（整数の型の幅）を仮定するので、数学の読みへは持ち込まない。その結果、
`Integer ≤ {self : Integer | self ≤ 2^63 − 1}` は実行時の読みでは導けるが、数学の読みでは導けない。
開いた文脈と範囲でも、外の環境が文脈の sort の表・文脈の事実・前提の述語・範囲を満たせば、同じ導出が `MathMeaning`
を保つ（`Ty.LeQR.math_sound_open`）。`Decimal` の数学の意味は表現の幅を含まない（`MathMeaning.decimal_wide`）。

後半は、結果の篩の範囲 `ResultScope` が記号の意味と環境で成り立つことの形である。範囲の関数の行の結果の篩が
全ての閉じた型引数の具体化と引数で成り立つこと（引数が代入した引数の型の数学の意味と引数の篩を満たすなら、適用の値が
代入した結果の型の数学の意味を満たす）と、本体の検査の範囲（`recursion`）では measure の値が今の環境の値より
小さい引数で同じ成分の関数の結果の篩が成り立つこと（縮小する再帰の帰納の仮定）を含める。どれも型付けの規則・
定義の表の健全性・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 閉じた文脈の仮定 -/

/-- 型を足した文脈（前の型をずらす形）の sort の表は、型を先頭に置いただけの文脈の表と同じである。 -/
theorem Ctx.sortTable_extend_eq_cons (Γ : Ctx) (a : Ty) : (Γ.extend a).sortTable = Ctx.sortTable (some a :: Γ) := by
  rw [Ctx.sortTable_extend, Ctx.sortTable_cons_some]

@[simp] theorem Ctx.factsWith_nil (r : Reading) : Ctx.factsWith r [] = [] := by
  simp [Ctx.factsWith]

/-- 数学の読みの型の仮定は、型の篩の述語である。 -/
theorem Ty.assumeWith_math_mem {a : Ty} {p : Pred} (hp : p ∈ a.assumeWith .math) :
    p ∈ a.refinementPredicates := by
  unfold Ty.assumeWith at hp
  generalize a.core = c at hp
  cases c <;> simp_all [Reading.carrier]

/-- 意味を持つ観測は、閉じた文脈の数学の読みの仮定を満たす。 -/
theorem MathMeaning.closedAssumptions {cons ι η a o} (h : MathMeaning cons ι η a o) :
    ∀ q ∈ assumptionsWith .math [] [] a, q.interpret ι (η.withSelf o) = true := by
  intro q hq
  simp only [assumptionsWith, Ctx.factsWith_nil, List.append_nil, List.map_nil] at hq
  cases h with
  | mk _ hp => exact hp q (by rw [Ty.predicates_norm]; exact Ty.assumeWith_math_mem hq)

/-- 意味を持つ観測を自己に置いた環境は、閉じた文脈の sort の表に合う。 -/
theorem MathMeaning.wellSorted_self {cons ι η a o} (h : MathMeaning cons ι η a o) :
    (η.withSelf o).WellSorted ι (Ctx.sortTable [some a]) := by
  rw [Ctx.sortTable_cons_some, Ctx.sortTable_nil]
  refine ObservationEnvModel.wellSorted_cons ?_ (ObservationEnvModel.wellSorted_nil _ _)
  intro s hs
  cases ha : a.sort? with
  | none => simp [Ty.sortSlot, ha, SortSlot.resolve] at hs
  | some s' =>
    simp only [Ty.sortSlot, ha, SortSlot.resolve, Option.some.injEq] at hs
    subst hs
    obtain ⟨ob, ho, hob⟩ := h.observed ha
    exact ⟨ob, by show o = some ob; exact ho, hob⟩

/-! ## 数学の読みの部分型の健全性 -/

/-- 分散の表 `vs` に沿った型引数の位置ごとの意味の移し: 共変の位置は同じ向き、反変の位置は逆の向きに意味が移り、
不変の位置は正規形が等しい。 -/
def ArgsTransport (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (vs : List Variance) (as bs : List Ty) : Prop :=
  as.length = vs.length ∧ bs.length = vs.length ∧
    ∀ (i : Nat) (v : Variance) (a b : Ty), vs[i]? = some v → as[i]? = some a → bs[i]? = some b →
      (v = Variance.covariant → ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o) ∧
      (v = Variance.contravariant → ∀ o, MathMeaning cons ι η b o → MathMeaning cons ι η a o) ∧
      (v = Variance.invariant → a.norm = b.norm)

/-- data の型の意味が、宣言の分散の表に沿った型引数の移しで移ること。構成子の表がプログラムの表で、宣言の分散の検査
（`Program.VarianceValid`）を通るとき、構成子の欄の型の極性（`Ty.VarianceOK`）に沿って示す見込みの性質である（ここでは
前提に置き、`Ty.LeQR` の data の規則の健全性に使う）。 -/
def DataTransport (cons : ConName → Option ConDecl) (ι : SymbolModel) (P : Program) : Prop :=
  ∀ η d as bs, ArgsTransport cons ι η (P.varianceFor d as.length) as bs →
    ∀ o, MathMeaning cons ι η (.data d as) o → MathMeaning cons ι η (.data d bs) o

/-- data の型の意味は構成子の表の行を要るので、空の構成子の表では data の型の意味が無く、移しは自明に成り立つ。 -/
theorem DataTransport.noCons (ι : SymbolModel) (P : Program) : DataTransport (fun _ => none) ι P := by
  intro η d as bs _ o h
  cases h with
  | mk hs _ =>
    simp only [Ty.norm, Ty.core] at hs
    generalize he : Ty.data d (Ty.normTys as) = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hd
    | data hc => cases hc
    | list => cases he

/-- 分散の表の先頭の位置を足す。 -/
theorem ArgsTransport.cons {cons ι η v vs a b as bs}
    (hh : (v = Variance.covariant → ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o) ∧
      (v = Variance.contravariant → ∀ o, MathMeaning cons ι η b o → MathMeaning cons ι η a o) ∧
      (v = Variance.invariant → a.norm = b.norm))
    (ht : ArgsTransport cons ι η vs as bs) : ArgsTransport cons ι η (v :: vs) (a :: as) (b :: bs) := by
  obtain ⟨h1, h2, h3⟩ := ht
  refine ⟨by simp [h1], by simp [h2], fun i v' a' b' hv ha hb => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv ha hb
    subst hv ha hb
    exact hh
  | succ i =>
    simp only [List.getElem?_cons_succ] at hv ha hb
    exact h3 i v' a' b' hv ha hb

theorem ArgsTransport.nil {cons ι η} : ArgsTransport cons ι η [] [] [] :=
  ⟨rfl, rfl, fun _ _ _ _ hv => by simp at hv⟩

mutual
  /-- 閉じた文脈と空の範囲の数学の読みの導出は、数学の意味を保つ。篩の規則の導出は `Entails.sound` で読み、
  その前提（表の整礎、範囲の結果の篩、標準のモデルとの一致）を補題の前提に置く。data の規則は、型引数の移しから
  data の型の意味を移す性質（`DataTransport`）を前提に置く。 -/
  theorem Ty.LeQR.math_sound {P L A Γ Φ a b} (hL : L.WellFounded)
      (hR : L.ResultsHold ResultScope.empty.allowed) {ι : SymbolModel} (hι : ι.Standard L)
      {cons : ConName → Option ConDecl} {η : ObservationEnvModel} (hD : DataTransport cons ι P)
      (h : Ty.LeQR .math P L A Γ Φ a b) (hA : A = .empty) (hΓ : Γ = []) (hΦ : Φ = []) :
      ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o :=
    match h with
    | .ofLeQ hr _ => nomatch hr
    | .refl => fun _ h => h
    | .convert he => fun _ h => h.of_norm_eq he
    | .forget => fun _ h => (MathMeaning.refined_iff.mp h).1
    | .trans h₁ h₂ => fun o h =>
      h₂.math_sound hL hR hι hD hA hΓ hΦ o (h₁.math_sound hL hR hι hD hA hΓ hΦ o h)
    | .fn_effect _ => fun _ _ => .of_unobserved rfl rfl
    | .list h => fun _ g => MathMeaning.list_of (h.math_sound hL hR hι hD hA hΓ hΦ) g
    | .lazy _ => fun _ _ => .of_unobserved rfl rfl
    | .map_value _ _ =>
      fun _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | .scoped _ =>
      fun _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | .scoped_forget => fun _ _ => .of_unobserved rfl rfl
    | .introduce _ he => by
      subst hA hΓ hΦ
      intro o h
      refine MathMeaning.refined_iff.mpr ⟨h, (Pred.interpret_conjuncts _ _).mp ?_⟩
      exact Entails.sound hL (by simpa only [ResultScope.shiftV_allowed] using hR) he ι hι (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact h.wellSorted_self) h.closedAssumptions
    | .refine hab _ _ he => by
      have ih := hab.math_sound (η := η) hL hR hι hD hA hΓ hΦ
      subst hA hΓ hΦ
      intro o h
      obtain ⟨ha, hp⟩ := MathMeaning.refined_iff.mp h
      refine MathMeaning.refined_iff.mpr ⟨ih o ha,
        (Pred.interpret_conjuncts _ _).mp ?_⟩
      refine Entails.sound hL (by simpa only [ResultScope.shiftV_allowed] using hR) he ι hι (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact ha.wellSorted_self) ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Pred.interpret_conjuncts _ _).mpr hp
      · exact ha.closedAssumptions x hx
    | .param _ => fun _ _ => .of_unobserved rfl rfl
    | .data ht => fun o h => hD η _ _ _ (ht.math_sound hL hR hι hD hA hΓ hΦ) o h
  /-- 型引数の版: 導出は、位置ごとの意味の移しを与える。 -/
  theorem TypeArgsLeR.math_sound {P L A Γ Φ vs as bs} (hL : L.WellFounded)
      (hR : L.ResultsHold ResultScope.empty.allowed) {ι : SymbolModel} (hι : ι.Standard L)
      {cons : ConName → Option ConDecl} {η : ObservationEnvModel} (hD : DataTransport cons ι P)
      (h : TypeArgsLeR .math P L A Γ Φ vs as bs) (hA : A = .empty) (hΓ : Γ = []) (hΦ : Φ = []) :
      ArgsTransport cons ι η vs as bs :=
    match h with
    | .nil => ArgsTransport.nil
    | .covariant_cons ha t => ArgsTransport.cons
        ⟨fun _ => ha.math_sound hL hR hι hD hA hΓ hΦ, (fun hv => nomatch hv), (fun hv => nomatch hv)⟩
        (t.math_sound hL hR hι hD hA hΓ hΦ)
    | .contravariant_cons ha t => ArgsTransport.cons
        ⟨(fun hv => nomatch hv), fun _ => ha.math_sound hL hR hι hD hA hΓ hΦ, (fun hv => nomatch hv)⟩
        (t.math_sound hL hR hι hD hA hΓ hΦ)
    | .invariant_cons he t => ArgsTransport.cons
        ⟨(fun hv => nomatch hv), (fun hv => nomatch hv), fun _ => he⟩
        (t.math_sound hL hR hι hD hA hΓ hΦ)
end

/-! ## 64 ビットの上限の篩 -/

/-- 64 ビットの上限の篩を持つ整数の型 `{self : Integer | self ≤ 2^63 − 1}`。 -/
def int64UpperTy : Ty := .refined (.base .integer) (.le (.var 0) (.integer 9223372036854775807))

/-- `2 ^ 70` は `Integer` の数学の意味を満たす。 -/
theorem MathMeaning.integer_two_pow_seventy (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (η : ObservationEnvModel) : MathMeaning cons ι η (.base .integer) (some (.integer (2 ^ 70))) :=
  MathMeaning.integer _ _ _ _

/-- `2 ^ 70` は `{self : Integer | self ≤ 2^63 − 1}` の数学の意味を満たさない。 -/
theorem MathMeaning.not_int64Upper_two_pow_seventy (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (η : ObservationEnvModel) : ¬ MathMeaning cons ι η int64UpperTy (some (.integer (2 ^ 70))) := by
  intro h
  have h2 := (MathMeaning.refined_iff.mp h).2 (.le (.var 0) (.integer 9223372036854775807))
    (by simp [Pred.conjuncts])
  simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
    Observation.sort] at h2

/-- 数学の読みでは、`Integer ≤ {self : Integer | self ≤ 2^63 − 1}` は導けない（閉じた文脈と空の範囲）。 -/
theorem Ty.LeQR.math_not_integer_int64Upper {P L} (hL : L.WellFounded)
    (hR : L.ResultsHold ResultScope.empty.allowed) {ι : SymbolModel} (hι : ι.Standard L) :
    ¬ Ty.LeQR .math P L .empty [] [] (.base .integer) int64UpperTy := fun h =>
  MathMeaning.not_int64Upper_two_pow_seventy (fun _ => none) ι (fun _ => none)
    (h.math_sound hL hR hι (DataTransport.noCons ι P) rfl rfl rfl _ (MathMeaning.integer_two_pow_seventy _ _ _))

/-- 今の部分型（実行時の読みの仮定）は、`Integer` の担い手の幅から `Integer ≤ {self ≤ 2^63 − 1}` を導く。
`ofLeQ` が読みを問わなかった形では、この導出がそのまま数学の読みの導出にもなった。 -/
theorem Ty.LeQ.integer_int64Upper (P : Program) : Ty.LeQ P [] [] (.base .integer) int64UpperTy :=
  .introduce (by decide)
    (.hyp (by simp [assumptions, Ty.assume, Ty.carrierFacts, integerBounds, Ty.refinementPredicates, Ctx.facts]))

/-- 同じ導出は、実行時の読みの導出である。 -/
theorem Ty.LeQR.runtime_integer_int64Upper (P : Program) (L : LogicDefs) (A : ResultScope) :
    Ty.LeQR .runtime P L A [] [] (.base .integer) int64UpperTy :=
  (Ty.LeQ.integer_int64Upper P).toLeQR L A

/-! ## 結果の篩の範囲が成り立つこと -/

/-- 引数の観測の列の環境（最後の引数が番号 0。列の外と観測の無い引数は `none`）。 -/
def ObservationEnvModel.ofArgs (os : List (Option Observation)) : ObservationEnvModel :=
  fun i => (os.reverse[i]?).join

/-- 型変数の割当を、型引数の sort の列に替えた記号の意味（多相の関数の一つの具体化）。 -/
def SymbolModel.withTypeArgs (ι : SymbolModel) (τs : List (Option «Sort»)) : SymbolModel :=
  { ι with tvarSort := fun i => (τs[i]?).join }

mutual
  /-- data の値の大きさ（data と list の値の構造の再帰の measure）。構成子の名前が空でない値は 1 と値を持つ欄の大きさの和、
  名前の空な値（data の既定値 `dataValue "" []` を含む）は 0、リストの値は節の数（長さ）と値を持つ要素の大きさの和で、ほかの
  観測（写像と集合を含む）は 0 である。どの sort の既定値も 0 になる（`Observation.dataSize_default`）。 -/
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

/-- 自己の変数を束縛した下では、範囲を一つずらしても成り立つ（`Ty.LeQR` の篩の規則が渡す範囲）。 -/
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

/-- 範囲の成り立ちを前提に置く健全性の形。今の論理の規則は結果の篩の葉を持たないので、今の `Entails.sound` から
得る（今の `LogicDefs.ResultsHold` は条件を置かない）。 -/
theorem Entails.sound_scopeAt {cons L A S Φ p} (hL : L.WellFounded) (h : Entails L A S Φ p) :
    ∀ ι : SymbolModel, ι.Standard L → ∀ η : ObservationEnvModel, η.WellSorted ι S →
      ScopeHoldsAt cons L ι η A → (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun ι hι η hη _ hm => h.sound hL trivial ι hι η hη hm

/-- 標準のモデルでの範囲の成り立ちを前提に置く形は、上の形に標準のモデルを代入したものである。 -/
theorem Entails.sound_std {cons L A S Φ p} (hL : L.WellFounded) (h : Entails L A S Φ p) (std : SymbolModel)
    (hstd : std.Standard L) (η : ObservationEnvModel) (hη : η.WellSorted std S) (hs : ScopeHoldsStd cons std L η A)
    (hm : ∀ q ∈ Φ, q.interpret std η = true) : p.interpret std η = true :=
  h.sound_scopeAt hL std hstd η hη hs hm

/-! ## 開いた文脈の数学の読みの部分型の健全性 -/

/-- 自己の変数を置いた環境では、一つ持ち上げた述語は、もとの述語をもとの環境で読む値になる。 -/
theorem Pred.interpret_lift_withSelf (ι : SymbolModel) (p : Pred) (η : ObservationEnvModel) (o : Option Observation) :
    p.lift.interpret ι (η.withSelf o) = p.interpret ι η :=
  p.interpret_rename_model (ι := ι) (fun i => i + 1) (η.withSelf o)

/-- 意味を持つ観測を自己に置いた環境は、文脈の sort の表に合う環境から、型を足した文脈の sort の表に合う。 -/
theorem MathMeaning.wellSorted_withSelf {cons ι η a o} {Γ : Ctx} (h : MathMeaning cons ι η a o)
    (hS : η.WellSorted ι Γ.sortTable) : (η.withSelf o).WellSorted ι (Ctx.sortTable (some a :: Γ)) := by
  rw [Ctx.sortTable_cons_some]
  refine ObservationEnvModel.wellSorted_cons ?_ hS
  intro s hs
  cases ha : a.sort? with
  | none => simp [Ty.sortSlot, ha, SortSlot.resolve] at hs
  | some s' =>
    simp only [Ty.sortSlot, ha, SortSlot.resolve, Option.some.injEq] at hs
    subst hs
    obtain ⟨ob, ho, hob⟩ := h.observed ha
    exact ⟨ob, by show o = some ob; exact ho, hob⟩

/-- 意味を持つ観測は、開いた文脈の数学の読みの仮定を満たす（文脈の事実と前提の述語が外の環境で真のとき）。 -/
theorem MathMeaning.openAssumptions {cons ι η a o} {Γ : Ctx} {Φ : List Pred} (h : MathMeaning cons ι η a o)
    (hF : ∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) :
    ∀ q ∈ assumptionsWith .math Γ Φ a, q.interpret ι (η.withSelf o) = true := by
  intro q hq
  simp only [assumptionsWith, List.mem_append, List.mem_map] at hq
  rcases hq with hq | ⟨q', hq', rfl⟩
  · cases h with
    | mk _ hp => exact hp q (by rw [Ty.predicates_norm]; exact Ty.assumeWith_math_mem hq)
  · rw [Pred.interpret_lift_withSelf]
    exact hF q' (List.mem_append.mpr hq')

mutual
  /-- 開いた文脈と範囲の数学の読みの導出は、数学の意味を保つ。外の環境 `η` は文脈の sort の表に合い、文脈の事実（数学の
  読みの仮定）と前提の述語を満たし、範囲 `A` が `η` で成り立つとする。篩の規則の導出は、自己を置いた環境と一つずらした
  範囲（`ScopeHoldsAt.shift`）で `Entails.sound_scopeAt` を当てる。依存の関数の型の仮引数の下の導出は、結論の型が観測を
  持たず篩も無いので、帰納の仮定を使わない。data の規則は `DataTransport` を前提に置く。 -/
  theorem Ty.LeQR.math_sound_open {P L A Γ Φ a b} (hL : L.WellFounded) {ι : SymbolModel} (hι : ι.Standard L)
      {cons : ConName → Option ConDecl} (hD : DataTransport cons ι P) (h : Ty.LeQR .math P L A Γ Φ a b) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) → ScopeHoldsAt cons L ι η A →
        ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o :=
    match h with
    | .ofLeQ hr _ => nomatch hr
    | .refl => fun _ _ _ _ _ h => h
    | .convert he => fun _ _ _ _ _ h => h.of_norm_eq he
    | .forget => fun _ _ _ _ _ h => (MathMeaning.refined_iff.mp h).1
    | .trans h₁ h₂ => fun η hS hF hA o h =>
      h₂.math_sound_open hL hι hD η hS hF hA o (h₁.math_sound_open hL hι hD η hS hF hA o h)
    | .fn_effect _ => fun _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .list h => fun η hS hF hA _ g => MathMeaning.list_of (h.math_sound_open hL hι hD η hS hF hA) g
    | .lazy _ => fun _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .map_value _ _ =>
      fun _ _ _ _ _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | .scoped _ =>
      fun _ _ _ _ _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | .scoped_forget => fun _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .introduce _ he => by
      intro η hS hF hA o h
      refine MathMeaning.refined_iff.mpr ⟨h, (Pred.interpret_conjuncts _ _).mp ?_⟩
      exact he.sound_scopeAt hL ι hι (η.withSelf o) (by rw [Ctx.sortTable_extend_eq_cons]; exact h.wellSorted_withSelf hS)
        (hA.shift o) (h.openAssumptions hF)
    | .refine hab _ _ he => by
      intro η hS hF hA o h
      obtain ⟨ha, hp⟩ := MathMeaning.refined_iff.mp h
      refine MathMeaning.refined_iff.mpr ⟨hab.math_sound_open hL hι hD η hS hF hA o ha,
        (Pred.interpret_conjuncts _ _).mp ?_⟩
      refine he.sound_scopeAt hL ι hι (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact ha.wellSorted_withSelf hS) (hA.shift o) ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Pred.interpret_conjuncts _ _).mpr hp
      · exact ha.openAssumptions hF x hx
    | .param _ => fun _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .data ht => fun η hS hF hA o h => hD η _ _ _ (ht.math_sound_open hL hι hD η hS hF hA) o h
  /-- 型引数の版。 -/
  theorem TypeArgsLeR.math_sound_open {P L A Γ Φ vs as bs} (hL : L.WellFounded) {ι : SymbolModel}
      (hι : ι.Standard L) {cons : ConName → Option ConDecl} (hD : DataTransport cons ι P)
      (h : TypeArgsLeR .math P L A Γ Φ vs as bs) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) → ScopeHoldsAt cons L ι η A →
        ArgsTransport cons ι η vs as bs :=
    match h with
    | .nil => fun _ _ _ _ => ArgsTransport.nil
    | .covariant_cons ha t => fun η hS hF hA => ArgsTransport.cons
        ⟨fun _ => ha.math_sound_open hL hι hD η hS hF hA, (fun hv => nomatch hv), (fun hv => nomatch hv)⟩
        (t.math_sound_open hL hι hD η hS hF hA)
    | .contravariant_cons ha t => fun η hS hF hA => ArgsTransport.cons
        ⟨(fun hv => nomatch hv), fun _ => ha.math_sound_open hL hι hD η hS hF hA, (fun hv => nomatch hv)⟩
        (t.math_sound_open hL hι hD η hS hF hA)
    | .invariant_cons he t => fun η hS hF hA => ArgsTransport.cons
        ⟨(fun hv => nomatch hv), (fun hv => nomatch hv), fun _ => he⟩
        (t.math_sound_open hL hι hD η hS hF hA)
end

/-- 閉じた文脈と空の範囲の形は、開いた形の特別の場合である。 -/
theorem Ty.LeQR.math_sound_closed {P L a b} (hL : L.WellFounded) {ι : SymbolModel} (hι : ι.Standard L)
    {cons : ConName → Option ConDecl} {η : ObservationEnvModel} (hD : DataTransport cons ι P)
    (h : Ty.LeQR .math P L .empty [] [] a b) :
    ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o :=
  h.math_sound_open hL hι hD η (by simp) (by simp) (ScopeHoldsAt.empty cons L ι η)

/-! ## `Decimal` の数学の意味 -/

/-- `Decimal` の数学の意味は表現の幅を含まない（係数が `2^96` 以上の十進も意味を満たす）。 -/
theorem MathMeaning.decimal_wide (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
    MathMeaning cons ι η (.base .decimal) (some (.decimal (2 ^ 100) 0)) :=
  .mk (.sorted (s := .decimal) rfl (by decide) (by decide) rfl) (by simp [Ty.norm, Ty.refinementPredicates])

/-- 同じ値は、実行時の読みの `Decimal` の担い手の事実（表現の幅）を満たさない。 -/
theorem decimal_wide_not_represented :
    (Pred.decimalRepresented (.var 0)).interpret SymbolModel.empty
      ((ObservationEnvModel.ofArgs []).withSelf (some (.decimal (2 ^ 100) 0))) = false := by
  decide

/-! ## 結果の篩の行の成り立ちの例

上の形と、引数の最上位の篩だけを前提に置く形（`LogicDefs.ResultHoldsTopAt`。比べるためだけに置き、範囲の成り立ちには
使わない）を、三つの場合で比べる。最上位の篩だけの形は、(i) sort の合わない引数にも結果を求め、(ii) 結果の sort を
結論に含めず、(iii) 観測の無い型に具体化した多相の結果にも観測を求める。 -/

/-- 比べのための形: 引数の最上位の篩だけを前提に置き、結論は適用の観測の存在と結果の篩である（引数と結果の型を
読まず、型引数を sort の列で受ける）。 -/
def LogicDefs.ResultHoldsTopAt (L : LogicDefs) (ι : SymbolModel) (f : FunName)
    (τs : List (Option «Sort»)) (os : List (Option Observation)) : Prop :=
  ∀ d, L.lookup f = some d → τs.length = d.tparams → os.length = d.params.length →
    (∀ p ∈ d.argumentRefinements, p.interpret (ι.withTypeArgs τs) (ObservationEnvModel.ofArgs os) = true) →
    ∃ r, ι.apply (.defined f) τs os = some r ∧
      d.resultRefinement.interpret (ι.withTypeArgs τs) ((ObservationEnvModel.ofArgs os).withSelf (some r)) = true

namespace ResultHoldsExamples

/-- 結果の篩 `0 ≤ self`。 -/
def nonNeg : Pred := .le (.integer 0) (.var 0)

/-- `abs(x: Integer) -> {v: Integer | 0 ≤ v}` の行（引数の篩は無い）。 -/
def absRow : LogicDef :=
  { sig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }, tparams := 0,
    params := [.base .integer], ret := .refined (.base .integer) nonNeg, argumentRefinements := [.truth],
    evalGuard := .truth, resultRefinement := nonNeg, clauses := [], component := 0,
    measure := .metric (.integer 0), obligations := [] }

/-- `id<A>(x: A) -> A` の行。 -/
def idRow : LogicDef :=
  { sig := { arguments := [.tvar 0], result := .tvar 0, resultData := none }, tparams := 1, params := [.tvar 0],
    ret := .tvar 0, argumentRefinements := [.truth], evalGuard := .truth, resultRefinement := .truth,
    clauses := [], component := 0, measure := .metric (.integer 0), obligations := [] }

def table : LogicDefs := [("abs", absRow), ("id", idRow)]

theorem lookup_abs : table.lookup "abs" = some absRow := rfl
theorem lookup_id : table.lookup "id" = some idRow := rfl

/-- 整数の引数でだけ絶対値を返す記号の意味。 -/
def absModel : SymbolModel :=
  { apply := fun f _ os => match f, os with
      | .defined "abs", [some (.integer n)] => some (.integer n.natAbs)
      | _, _ => none,
    tvarSort := fun _ => none }

/-- どの適用にも文字列を返す記号の意味。 -/
def stringModel : SymbolModel := { apply := fun _ _ _ => some (.string "x"), tvarSort := fun _ => none }

private theorem subst_integer (ts : List Ty) : (Ty.base .integer).subst ts [] = .base .integer := by
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _ (by simp [Ty.WF])]
  rfl

private theorem absParams (ts : List Ty) : absRow.params.map (·.subst ts []) = [.base .integer] := by
  simp [absRow, subst_integer]

private theorem truth_refinements (ι : SymbolModel) (η : ObservationEnvModel) :
    ∀ p ∈ [Pred.truth], p.interpret ι η = true := by
  simp [Pred.interpret, Pred.atomValue]

/-- 整数の観測の列は、`Integer` の引数の列の意味を満たす。 -/
private theorem absArgs (cons : ConName → Option ConDecl) (ι : SymbolModel) (n : Int) :
    MathArgs cons ι [.base .integer] [some (.integer n)] := by
  refine ⟨rfl, ?_⟩
  intro i a o ha ho
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    exact MathMeaning.integer _ _ _ _
  | succ i => simp at ha

/-- (i) 最上位の篩だけの形は、sort の違う引数 `"abc"` にも結果を求める（整数の引数でだけ値を返す意味では成り立たない）。 -/
theorem top_string_arg_fails : ¬ table.ResultHoldsTopAt absModel "abs" [] [some (.string "abc")] := by
  intro h
  obtain ⟨r, hr, _⟩ := h absRow lookup_abs rfl rfl (truth_refinements _ _)
  simp [absModel] at hr

/-- (i) 同じく、観測の無い引数にも結果を求める。 -/
theorem top_none_arg_fails : ¬ table.ResultHoldsTopAt absModel "abs" [] [none] := by
  intro h
  obtain ⟨r, hr, _⟩ := h absRow lookup_abs rfl rfl (truth_refinements _ _)
  simp [absModel] at hr

/-- (i) 直した形は、sort の違う引数と観測の無い引数には何も求めない（同じ意味で成り立つ）。 -/
theorem string_arg_holds (cons : ConName → Option ConDecl) :
    table.ResultHoldsAt cons absModel "abs" [] [some (.string "abc")] := by
  intro d hd _ _ _ ha _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  rw [absParams] at ha
  obtain ⟨ob, ho, hs⟩ := (ha.2 0 _ _ rfl rfl).observed (s := .integer) rfl
  cases ho
  simp [Observation.sort] at hs

theorem none_arg_holds (cons : ConName → Option ConDecl) : table.ResultHoldsAt cons absModel "abs" [] [none] := by
  intro d hd _ _ _ ha _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  rw [absParams] at ha
  obtain ⟨ob, ho, _⟩ := (ha.2 0 _ _ rfl rfl).observed (s := .integer) rfl
  cases ho

private theorem absRet (ts : List Ty) : absRow.ret.subst ts [] = absRow.ret.norm :=
  Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _
    (by simp [absRow, nonNeg, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, Ty.NotContCore, Ty.core])

/-- 結果の型 `{v: Integer | 0 ≤ v}` の意味は、整数の観測で篩が真であることである。 -/
private theorem absRet_meaning {cons ι η} {n : Int} (h : 0 ≤ n) (ts : List Ty) :
    MathMeaning cons ι η (absRow.ret.subst ts []) (some (.integer n)) := by
  rw [absRet, MathMeaning.norm_iff]
  refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
  simp [nonNeg, Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
    ObservationEnvModel.withSelf, Observation.sort, h]

/-- (i) 直した形は、整数でだけ値を返す意味で、全ての引数の列について成り立つ。 -/
theorem abs_holds (cons : ConName → Option ConDecl) (os : List (Option Observation)) :
    table.ResultHoldsAt cons absModel "abs" [] os := by
  intro d hd _ _ _ ha _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  rw [absParams] at ha
  obtain ⟨hl, ha⟩ := ha
  match os, hl with
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h
  | [o], _ =>
    obtain ⟨ob, rfl, hs⟩ := (ha 0 _ _ rfl rfl).observed (s := .integer) rfl
    cases ob <;> simp [Observation.sort] at hs
    case integer n => exact absRet_meaning (by omega) []

/-- (ii) 最上位の篩だけの形は、結果の sort を読まない（どの適用にも文字列を返す意味でも、整数の引数で成り立つ。
文字列は整数の比べで既定値 0 に読まれ、`0 ≤ 0` が真になる）。 -/
theorem top_string_result_holds : table.ResultHoldsTopAt stringModel "abs" [] [some (.integer 5)] := by
  intro d hd _ _ _
  rw [lookup_abs, Option.some.injEq] at hd
  subst hd
  exact ⟨.string "x", rfl, by simp [absRow, nonNeg, Pred.interpret, Pred.atomValue, integerAs, observeAs,
    Term.interpret, ObservationEnvModel.withSelf, Observation.sort, Observation.default]⟩

/-- (ii) 直した形は、結果の sort を結論に含む（同じ意味では成り立たない）。 -/
theorem string_result_fails (cons : ConName → Option ConDecl) :
    ¬ table.ResultHoldsAt cons stringModel "abs" [] [some (.integer 5)] := by
  intro h
  have hm := h absRow lookup_abs rfl (by simp) (by simp) (by rw [absParams]; exact absArgs _ _ 5) (truth_refinements _ _)
  obtain ⟨ob, ho, hs⟩ := hm.observed (s := .integer) (Ty.sort?_subst_of rfl [])
  cases ho
  simp [Observation.sort] at hs

/-- (ii) 直した形の結論から、論理の項の適用の解釈の `alignTo` が値を変えないことが出る。 -/
theorem abs_alignTo (cons : ConName → Option ConDecl) (n : Int) :
    Observation.alignTo (absRow.ret.subst [] []).sort? (absModel.apply (.defined "abs") [] [some (.integer n)]) =
      absModel.apply (.defined "abs") [] [some (.integer n)] :=
  (abs_holds cons [some (.integer n)]).alignTo lookup_abs rfl (by simp) (by simp)
    (by rw [absParams]; exact absArgs _ _ n) (truth_refinements _ _)

/-- (iii) 最上位の篩だけの形は、観測の無い型に具体化した多相の結果にも観測を求める（適用が値を持たない意味では
成り立たない）。 -/
theorem top_unobserved_result_fails : ¬ table.ResultHoldsTopAt SymbolModel.empty "id" [none] [none] := by
  intro h
  obtain ⟨r, hr, _⟩ := h idRow lookup_id rfl rfl (truth_refinements _ _)
  cases hr

/-- (iii) 直した形は、観測の無い型 `Lazy[Integer]` に具体化した結果に観測を求めない（同じ意味で成り立つ）。 -/
theorem unobserved_result_holds (cons : ConName → Option ConDecl) :
    table.ResultHoldsAt cons SymbolModel.empty "id" [.lazy (.base .integer)] [none] := by
  intro d hd _ _ _ _ _
  rw [lookup_id, Option.some.injEq] at hd
  subst hd
  show MathMeaning _ _ _ ((Ty.tvar 0).subst [.lazy (.base .integer)] []) _
  rw [Ty.subst_tvar_zero, MathMeaning.norm_iff]
  exact .of_unobserved rfl rfl

/-! 引数の列の意味は、前の引数を環境に置いて読む。`f(a: Integer{v | 0 ≤ v}, b: Integer{v | a < v})` の二つ目の型の
篩は、自己が番号 0、`a` が番号 1 である。引数の列の全体の環境（`b` が番号 0）で全ての型を読む形では、`b` の篩が
`b < b` と読まれ、`[0, 1]` が引数の型の意味を満たさなくなる。 -/

/-- 二つの引数の型 `[Integer{v | 0 ≤ v}, Integer{v | a < v}]`。 -/
def pairParams : List Ty := [.refined (.base .integer) nonNeg, .refined (.base .integer) (.lt (.var 1) (.var 0))]

/-- 前の引数を環境に置く形では、`[0, 1]` は引数の型の意味を満たす。 -/
theorem pair_args (cons : ConName → Option ConDecl) (ι : SymbolModel) :
    MathArgs cons ι pairParams [some (.integer 0), some (.integer 1)] := by
  refine ⟨rfl, ?_⟩
  intro i a o ha ho
  match i with
  | 0 =>
    simp only [pairParams, List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
    simp [nonNeg, Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort]
  | 1 =>
    simp only [pairParams, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
    simp [Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, ObservationEnvModel.ofArgs, Observation.sort]
  | _ + 2 => simp [pairParams] at ha

/-- 全ての型を引数の列の全体の環境で読む形では、`[0, 1]` は引数の型の意味を満たさない。 -/
theorem pair_single_env_fails (cons : ConName → Option ConDecl) (ι : SymbolModel) :
    ¬ MathMeanings cons ι (ObservationEnvModel.ofArgs [some (.integer 0), some (.integer 1)]) pairParams
      [some (.integer 0), some (.integer 1)] := by
  intro h
  cases h with
  | cons _ h =>
    cases h with
    | cons hb _ =>
      have h2 := (MathMeaning.refined_iff.mp hb).2 (.lt (.var 1) (.var 0)) (by simp [Pred.conjuncts])
      simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
        ObservationEnvModel.ofArgs, Observation.sort] at h2

end ResultHoldsExamples

end Benitoite.Release.Refinement
