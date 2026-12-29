import Benitoite.Release.Refinement.MathReading
import Benitoite.Release.Refinement.LogicSound
import Benitoite.Release.Refinement.ConjunctionMeaning
import Benitoite.Release.Refinement.ObservationInterpretation
import Benitoite.Release.Refinement.ScopePublicValues
import Benitoite.Release.Refinement.TypeBounds

/-!
# 閉じた文脈の数学の読みの部分型の健全性

閉じた文脈と空の範囲で、数学の読みの部分型 `Ty.LeQR .math` の導出が `MathMeaning` を保つことを示す。今の
`Ty.LeQ` の篩の規則は担い手の事実（整数の型の幅）を仮定するので、数学の読みへは持ち込まない。その結果、
`Integer ≤ {self : Integer | self ≤ 2^63 − 1}` は実行時の読みでは導けるが、数学の読みでは導けない。

結果の篩の範囲が成り立つことの形は `MathReadingScopeHolds.lean`、開いた文脈と範囲での健全性は `MathReadingSound.lean`、
結果の篩の行の成り立ちの例は `MathReadingSoundExamples.lean` にある。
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

end Benitoite.Release.Refinement
