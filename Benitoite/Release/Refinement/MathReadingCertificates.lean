import Benitoite.Release.Refinement.MathReadingSound
import Benitoite.Release.Refinement.MathReadingCtx
import Benitoite.Release.Refinement.Surface.CheckSubtyping

/-!
# 数学の読みで検査した部分型の証明書の意味

`@reflect` の関数の本体は、読み `Reading.math` で検査する。その検査の部分型の照会（`LeCertificate.check` に読み
`.math` を渡したもの）は、篩を足す規則の論理の照会の前提を `assumptionsWith .math`（担い手の事実を置かない仮定）で
作る。ここでは、その検査が通った証明書が、型の数学の意味（`MathMeaning`）を元の型から先の型へ移すことを示す。

外の環境 `η` は、文脈の sort の表に合い、文脈の数学の読みの事実と前提の述語を満たすとする（`Ty.LeQR.math_sound_open`
と同じ形）。論理の証明書の検査は、空の定義の表の導出（`LogicCertificate.soundAt`）を与えるので、範囲や定義の表の
前提を置かない。依存の関数の型・関数の型・`Lazy` は観測を持たず篩も無いので、意味は自明に移る。data の型は、型引数の
位置ごとの意味の移しから、`DataTransport` で移す。

`Ty.LeQR` は依存の関数の型を一つの仮引数の形でしか持たないので、証明書から `Ty.LeQR` の導出を作る代わりに、意味の
移しを直接示す。
-/
namespace Benitoite.Release.Refinement
open Surface CheckSubtyping CheckCompare

mutual
  /-- 数学の読みで検査が通った部分型の証明書は、元の型の数学の意味を先の型の数学の意味へ移す。 -/
  theorem LeCertificate.math_transfer {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred}
      {limit : Nat} {cons : ConName → Option ConDecl} {ι : SymbolModel} (hD : DataTransport cons ι P)
      {c : LeCertificate} (hs : c.Supported s) (h : c.check s P Γ Φ limit .math = true) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) →
        ∀ o, MathMeaning cons ι η c.source o → MathMeaning cons ι η c.target o := by
    intro η hS hF
    cases c with
    | refl a => exact fun _ h => h
    | convert a b => exact fun _ g => g.of_norm_eq ((normTyEq_spec hs.1 hs.2.1).mp h)
    | trans c d =>
      simp only [LeCertificate.check, Bool.and_eq_true] at h
      have eq := (rawTyEq_spec (LeCertificate.target_supported hs.2.2.1) (LeCertificate.source_supported hs.2.2.2)).mp h.1.1
      have hc := LeCertificate.math_transfer hD hs.2.2.1 h.1.2 η hS hF
      have hd := LeCertificate.math_transfer hD hs.2.2.2 h.2 η hS hF
      rw [← eq] at hd
      exact fun o g => hd o (hc o g)
    | fnEffect ns ps r e f => exact fun _ _ => .of_unobserved rfl rfl
    | list c =>
      exact fun _ g => MathMeaning.list_of (LeCertificate.math_transfer hD hs.2.2 h η hS hF) g
    | lazy c => exact fun _ _ => .of_unobserved rfl rfl
    | mapValue k c =>
      exact fun _ g => g.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | forget a p => exact fun _ g => (MathMeaning.refined_iff.mp g).1
    | introduce a p proof =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      intro o g
      refine MathMeaning.refined_iff.mpr ⟨g, (Pred.interpret_conjuncts _ _).mp ?_⟩
      exact (LogicCertificate.soundAt (S := (Γ.extend a).sortTable) h.2).sound_scopeAt (cons := cons)
        LogicDefs.wellFounded_nil ι trivial (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact g.wellSorted_withSelf hS)
        (ScopeHoldsAt.empty cons [] ι _) (g.openAssumptions hF)
    | refine c p q proof =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := LeCertificate.math_transfer hD hs.2.2 h.1.1.1 η hS hF
      intro o g
      obtain ⟨ha, hp⟩ := MathMeaning.refined_iff.mp g
      refine MathMeaning.refined_iff.mpr ⟨ih o ha, (Pred.interpret_conjuncts _ _).mp ?_⟩
      refine (LogicCertificate.soundAt (S := (Γ.extend c.source).sortTable) h.2).sound_scopeAt (cons := cons)
        LogicDefs.wellFounded_nil ι trivial (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact ha.wellSorted_withSelf hS) (ScopeHoldsAt.empty cons [] ι _) ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Pred.interpret_conjuncts _ _).mpr hp
      · exact ha.openAssumptions hF x hx
    | dependentFn c => exact fun _ _ => .of_unobserved rfl rfl
    | «scoped» o k i j =>
      exact fun _ g => g.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | scopedForget o k i => exact fun _ _ => .of_unobserved rfl rfl
    | data d cs =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      have hc := TypeArgsCertificate.math_transfer hD hs.2.2 h.2 η hS hF
      rw [h.1] at hc
      exact fun o g => hD η _ _ _ hc o g
  /-- 型引数の版: 検査が通った証明書は、分散の表に沿った位置ごとの意味の移しを与える。 -/
  theorem TypeArgsCertificate.math_transfer {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred}
      {limit : Nat} {cons : ConName → Option ConDecl} {ι : SymbolModel} (hD : DataTransport cons ι P)
      {c : TypeArgsCertificate} (hs : c.Supported s) (h : c.check s P Γ Φ limit .math = true) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) →
        ArgsTransport cons ι η c.variances c.source c.target := by
    intro η hS hF
    cases c with
    | nil => exact ArgsTransport.nil
    | covariant c cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact ArgsTransport.cons
        ⟨fun _ => LeCertificate.math_transfer hD hs.2.2.1 h.1 η hS hF, (fun hv => nomatch hv), (fun hv => nomatch hv)⟩
        (TypeArgsCertificate.math_transfer hD hs.2.2.2 h.2 η hS hF)
    | contravariant c cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact ArgsTransport.cons
        ⟨(fun hv => nomatch hv), fun _ => LeCertificate.math_transfer hD hs.2.2.1 h.1 η hS hF, (fun hv => nomatch hv)⟩
        (TypeArgsCertificate.math_transfer hD hs.2.2.2 h.2 η hS hF)
    | invariant a b cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact ArgsTransport.cons
        ⟨(fun hv => nomatch hv), (fun hv => nomatch hv), fun _ => (normTyEq_spec hs.1.1 hs.2.1.1).mp h.1⟩
        (TypeArgsCertificate.math_transfer hD hs.2.2 h.2 η hS hF)
end

/-- 数学の読みの前提（文脈の数学の読みの事実と前提の述語）で検査が通った論理の証明書の結論は、その前提を満たす
環境で真である。 -/
theorem LogicCertificate.checkAt_math_holds {Γ' Γ : Ctx} {limit : Nat} {Φ : List Pred} {goal : Pred}
    {c : LogicCertificate} (h : c.checkAt Γ' limit (Γ.factsWith .math ++ Φ) goal = true)
    {ι : SymbolModel} {η : ObservationEnvModel} (hS : η.WellSorted ι Γ.sortTable)
    (hF : ∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) : goal.interpret ι η = true :=
  (LogicCertificate.soundAt (S := Γ.sortTable) h).sound_scopeAt (cons := fun _ => none)
    LogicDefs.wellFounded_nil ι trivial η hS (ScopeHoldsAt.empty _ [] ι η) hF

/-- 文脈の型の数学の意味を満たす環境の形: 前提の述語が真なら、論理の証明書の結論は真である。 -/
theorem LogicCertificate.checkAt_math_holds_ctx {Γ' Γ : Ctx} {limit : Nat} {Φ : List Pred} {goal : Pred}
    {c : LogicCertificate} (h : c.checkAt Γ' limit (Γ.factsWith .math ++ Φ) goal = true)
    {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtx cons ι η Γ) (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) :
    goal.interpret ι η = true :=
  checkAt_math_holds h hη.wellSorted fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact ObservationEnvModel.MathCtx.facts hη q hq
    · exact hΦ q hq

/-- 型の両端を照合する形（`LeCertificate.checkAs`）の版。 -/
theorem LeCertificate.checkAs_math_transfer {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred}
    {limit : Nat} {a b : Ty} {cons : ConName → Option ConDecl} {ι : SymbolModel} (hD : DataTransport cons ι P)
    {c : LeCertificate} (ha : a.Support (· ∈ s)) (hb : b.Support (· ∈ s)) (hs : c.Supported s)
    (h : c.checkAs s P Γ Φ limit a b .math = true) :
    ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
      (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) →
      ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o := by
  simp only [LeCertificate.checkAs, Bool.and_eq_true] at h
  have h1 := (rawTyEq_spec ha (LeCertificate.source_supported hs)).mp h.1.1
  have h2 := (rawTyEq_spec hb (LeCertificate.target_supported hs)).mp h.1.2
  subst h1 h2
  exact LeCertificate.math_transfer hD hs h.2

/-- 文脈の型の数学の意味を満たす環境の形の、部分型の証明書の版。 -/
theorem LeCertificate.checkAs_math_transfer_ctx {s : List Atom} {P : Refinement.Program} {Γ : Ctx}
    {Φ : List Pred} {limit : Nat} {a b : Ty} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hD : DataTransport cons ι P) {c : LeCertificate} (ha : a.Support (· ∈ s)) (hb : b.Support (· ∈ s))
    (hs : c.Supported s) (h : c.checkAs s P Γ Φ limit a b .math = true) {η : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtx cons ι η Γ) (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) :
    ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o :=
  LeCertificate.checkAs_math_transfer hD ha hb hs h η hη.wellSorted fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact ObservationEnvModel.MathCtx.facts hη q hq
    · exact hΦ q hq

end Benitoite.Release.Refinement
