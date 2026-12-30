import Benitoite.Release.Refinement.MathReadingSoundClosed

/-!
# 開いた文脈の数学の読みの部分型の健全性

開いた文脈と範囲でも、外の環境が文脈の sort の表・文脈の事実・前提の述語・範囲を満たせば、数学の読みの部分型の
導出が `MathMeaning` を保つ（`Ty.LeQR.math_sound_open`）。`Decimal` の数学の意味は表現の幅を含まない
（`MathMeaning.decimal_wide`）。
-/
namespace Benitoite.Release.Refinement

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
  読みの仮定）と前提の述語を満たし、範囲 `A` とその型の主張が `η` で成り立つとする。篩の規則の導出は、自己を置いた環境と
  自己の変数の型で延ばした範囲（`ScopeHoldsAt.extend`・`ClaimsHoldAt.extend`）で、仮定 `ScopeLeavesFrom` が与える
  前提により `Entails.sound_scopeAt` を当てる。依存の関数の型の仮引数の下の導出は、結論の型が観測を
  持たず篩も無いので、帰納の仮定を使わない。data の規則は `DataTransport` を前提に置く。 -/
  theorem Ty.LeQR.math_sound_open {P L A Γ Φ a b} {ι : SymbolModel} {cons : ConName → Option ConDecl}
      (hK : ScopeLeavesFrom cons L ι) (hD : DataTransport cons ι P) (h : Ty.LeQR .math P L A Γ Φ a b) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) → ScopeHoldsAt cons L ι η A →
        ClaimsHoldAt cons ι η A → ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o :=
    match h with
    | .ofLeQ hr _ => nomatch hr
    | .refl => fun _ _ _ _ _ _ h => h
    | .convert he => fun _ _ _ _ _ _ h => h.of_norm_eq he
    | .forget => fun _ _ _ _ _ _ h => (MathMeaning.refined_iff.mp h).1
    | .trans h₁ h₂ => fun η hS hF hA hC o h =>
      h₂.math_sound_open hK hD η hS hF hA hC o (h₁.math_sound_open hK hD η hS hF hA hC o h)
    | .fn_effect _ => fun _ _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .list h => fun η hS hF hA hC _ g => MathMeaning.list_of (h.math_sound_open hK hD η hS hF hA hC) g
    | .lazy _ => fun _ _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .map_value _ _ =>
      fun _ _ _ _ _ _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | .scoped _ =>
      fun _ _ _ _ _ _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | .scoped_forget => fun _ _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .introduce _ he => by
      intro η hS hF hA hC o h
      refine MathMeaning.refined_iff.mpr ⟨h, (Pred.interpret_conjuncts _ _).mp ?_⟩
      exact he.sound_scopeAt ι (η.withSelf o)
        (hK _ _ _ (by rw [Ctx.sortTable_extend_eq_cons]; exact h.wellSorted_withSelf hS) (hA.extend _ o) (hC.extend h))
        (h.openAssumptions hF)
    | .refine hab _ _ he => by
      intro η hS hF hA hC o h
      obtain ⟨ha, hp⟩ := MathMeaning.refined_iff.mp h
      refine MathMeaning.refined_iff.mpr ⟨hab.math_sound_open hK hD η hS hF hA hC o ha,
        (Pred.interpret_conjuncts _ _).mp ?_⟩
      refine he.sound_scopeAt ι (η.withSelf o)
        (hK _ _ _ (by rw [Ctx.sortTable_extend_eq_cons]; exact ha.wellSorted_withSelf hS) (hA.extend _ o) (hC.extend ha)) ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Pred.interpret_conjuncts _ _).mpr hp
      · exact ha.openAssumptions hF x hx
    | .param _ => fun _ _ _ _ _ _ _ => .of_unobserved rfl rfl
    | .data ht => fun η hS hF hA hC o h => hD η _ _ _ (ht.math_sound_open hK hD η hS hF hA hC) o h
  /-- 型引数の版。 -/
  theorem TypeArgsLeR.math_sound_open {P L A Γ Φ vs as bs} {ι : SymbolModel} {cons : ConName → Option ConDecl}
      (hK : ScopeLeavesFrom cons L ι) (hD : DataTransport cons ι P)
      (h : TypeArgsLeR .math P L A Γ Φ vs as bs) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) → ScopeHoldsAt cons L ι η A →
        ClaimsHoldAt cons ι η A → ArgsTransport cons ι η vs as bs :=
    match h with
    | .nil => fun _ _ _ _ _ => ArgsTransport.nil
    | .covariant_cons ha t => fun η hS hF hA hC => ArgsTransport.cons
        ⟨fun _ => ha.math_sound_open hK hD η hS hF hA hC, (fun hv => nomatch hv), (fun hv => nomatch hv)⟩
        (t.math_sound_open hK hD η hS hF hA hC)
    | .contravariant_cons ha t => fun η hS hF hA hC => ArgsTransport.cons
        ⟨(fun hv => nomatch hv), fun _ => ha.math_sound_open hK hD η hS hF hA hC, (fun hv => nomatch hv)⟩
        (t.math_sound_open hK hD η hS hF hA hC)
    | .invariant_cons he t => fun η hS hF hA hC => ArgsTransport.cons
        ⟨(fun hv => nomatch hv), (fun hv => nomatch hv), fun _ => he⟩
        (t.math_sound_open hK hD η hS hF hA hC)
end

/-- 閉じた文脈と空の範囲の形は、開いた形の特別の場合である。 -/
theorem Ty.LeQR.math_sound_closed {P L a b} {ι : SymbolModel} {cons : ConName → Option ConDecl}
    {η : ObservationEnvModel} (hK : ScopeLeavesFrom cons L ι) (hD : DataTransport cons ι P)
    (h : Ty.LeQR .math P L .empty [] [] a b) :
    ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o :=
  h.math_sound_open hK hD η (by simp) (by simp) (ScopeHoldsAt.empty cons L ι η) (ClaimsHoldAt.empty cons ι η)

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

end Benitoite.Release.Refinement
