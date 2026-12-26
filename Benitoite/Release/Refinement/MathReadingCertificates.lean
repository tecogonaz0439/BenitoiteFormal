import Benitoite.Release.Refinement.MathReadingSound
import Benitoite.Release.Refinement.MathReadingCtx
import Benitoite.Release.Refinement.Surface.CheckSubtyping
import Benitoite.Release.Refinement.TypeSubstBindings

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

多相の関数の本体は型変数を含む文脈で検査するが、本体の意味は閉じた型引数 `ts` を代入した型で読む。そのため、証明書の
意味の移しを、代入した型の間の移しとしても示す（`LeCertificate.math_transfer_subst`）。文脈の型の意味も代入した型で読む
（`ObservationEnvModel.MathCtxSubst`）。型変数の位置の型は sort を持たず篩も無いので、文脈の sort の表と数学の読みの事実は、
代入した型の意味から得られる（`MathCtxSubst.wellSorted`・`MathCtxSubst.facts`）。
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

/-! ## 閉じた型引数の代入と数学の意味 -/

/-- 型引数の代入は、生の代入の正規形である。 -/
private theorem Ty.subst_eq_rawBind_norm' (X : Ty) (ts : List Ty) :
    X.subst ts [] = (X.rawBind (typeEnvAt 0 ts [])).norm := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]

/-- 型引数を代入した型の数学の意味は、生の代入の数学の意味である。 -/
theorem MathMeaning.subst_iff_rawBind {cons ι η} (X : Ty) (ts : List Ty) (o : Option Observation) :
    MathMeaning cons ι η (X.subst ts []) o ↔ MathMeaning cons ι η (X.rawBind (typeEnvAt 0 ts [])) o := by
  rw [Ty.subst_eq_rawBind_norm']
  exact MathMeaning.norm_iff _ o

/-- 観測を持つ型の sort は、生の代入で変わらない。 -/
theorem Ty.sort?_rawBind_of_isSome (θ : SubstEnv) :
    (a : Ty) → a.sort?.isSome = true → (a.rawBind θ).sort? = a.sort?
  | .refined a _, h => by
    simp only [Ty.rawBind, Ty.sort?] at h ⊢
    exact Ty.sort?_rawBind_of_isSome θ a h
  | .base _, _ | .data _ _, _ | .list _, _ | .map _ _, _ | .set _, _ | .bytes, _ | .scoped _ _ _, _ => by
    simp [Ty.rawBind, Ty.sort?]
  | .opaque .., h | .fn .., h | .tvar _, h | .reference _, h | .lazy _, h | .cont .., h | .dict .., h
  | .tapp .., h | .ctor _, h | .dependentFn _, h | .external .., h | .pathBases, h | .scopePattern _, h => by
    simp [Ty.sort?] at h

/-- 値の像が恒等の代入では、篩の述語は生の代入の後も残る。 -/
theorem Ty.refinementPredicates_rawBind_mem {θ : SubstEnv} (hv : θ.values = fun i => some (.var i)) :
    (a : Ty) → ∀ p ∈ a.refinementPredicates, p ∈ (a.rawBind θ).refinementPredicates
  | .refined a q, p, hp => by
    simp only [Ty.rawBind, Ty.refinementPredicates, hv, upValues_id, predBind_id, List.mem_append] at hp ⊢
    rcases hp with hp | hp
    · exact .inl (Ty.refinementPredicates_rawBind_mem hv a p hp)
    · exact .inr hp
  | .base _, _, hp | .data _ _, _, hp | .list _, _, hp | .map _ _, _, hp | .set _, _, hp | .bytes, _, hp
  | .scoped _ _ _, _, hp | .opaque .., _, hp | .fn .., _, hp | .tvar _, _, hp | .reference _, _, hp
  | .lazy _, _, hp | .cont .., _, hp | .dict .., _, hp | .tapp .., _, hp | .ctor _, _, hp
  | .dependentFn _, _, hp | .external .., _, hp | .pathBases, _, hp | .scopePattern _, _, hp => by
    simp [Ty.refinementPredicates] at hp

/-- 型引数を代入した型の意味を満たす観測は、元の型が sort を持てばその sort の観測である。 -/
theorem MathMeaning.subst_observed {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {a : Ty} {ts : List Ty} {o : Option Observation} {s : «Sort»} (h : MathMeaning cons ι η (a.subst ts []) o)
    (hs : a.sort? = some s) : ∃ ob, o = some ob ∧ ob.sort = s :=
  ((MathMeaning.subst_iff_rawBind a ts o).mp h).observed
    (by rw [Ty.sort?_rawBind_of_isSome _ a (by simp [hs]), hs])

/-- 型引数を代入した型の意味を満たす観測は、元の型の篩を満たす。 -/
theorem MathMeaning.subst_preds {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {a : Ty} {ts : List Ty} {o : Option Observation} (h : MathMeaning cons ι η (a.subst ts []) o) :
    ∀ p ∈ a.refinementPredicates, p.interpret ι (η.withSelf o) = true := by
  intro p hp
  cases (MathMeaning.subst_iff_rawBind a ts o).mp h with
  | mk _ hps => exact hps p (by rw [Ty.predicates_norm]; exact Ty.refinementPredicates_rawBind_mem rfl a p hp)

/-- `MathMeaning.wellSorted_withSelf` の、型引数を代入した型の版。 -/
theorem MathMeaning.wellSorted_withSelf_subst {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {ts : List Ty} {o : Option Observation} {Γ : Ctx}
    (h : MathMeaning cons ι η (a.subst ts []) o) (hS : η.WellSorted ι Γ.sortTable) :
    (η.withSelf o).WellSorted ι (Ctx.sortTable (some a :: Γ)) := by
  rw [Ctx.sortTable_cons_some]
  refine ObservationEnvModel.wellSorted_cons ?_ hS
  intro s hs
  cases ha : a.sort? with
  | none => simp [Ty.sortSlot, ha, SortSlot.resolve] at hs
  | some s' =>
    simp only [Ty.sortSlot, ha, SortSlot.resolve, Option.some.injEq] at hs
    subst hs
    obtain ⟨ob, ho, hob⟩ := h.subst_observed ha
    exact ⟨ob, by show o = some ob; exact ho, hob⟩

/-- `MathMeaning.openAssumptions` の、型引数を代入した型の版。 -/
theorem MathMeaning.openAssumptions_subst {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {a : Ty} {ts : List Ty} {o : Option Observation} {Γ : Ctx} {Φ : List Pred}
    (h : MathMeaning cons ι η (a.subst ts []) o)
    (hF : ∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) :
    ∀ q ∈ assumptionsWith .math Γ Φ a, q.interpret ι (η.withSelf o) = true := by
  intro q hq
  simp only [assumptionsWith, List.mem_append, List.mem_map] at hq
  rcases hq with hq | ⟨q', hq', rfl⟩
  · exact h.subst_preds q (Ty.assumeWith_math_mem hq)
  · rw [Pred.interpret_lift_withSelf]
    exact hF q' (List.mem_append.mpr hq')

/-- 型引数を代入した文脈の型の意味: 文脈の型のある位置ごとに、環境のその位置の値が、閉じた型引数 `ts` を代入した型の
数学の意味を満たす。多相の関数の本体は型変数を含む文脈で検査し、意味は代入した型で読む。 -/
def ObservationEnvModel.MathCtxSubst (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Γ : Ctx) : Prop :=
  (∀ t ∈ ts, t.WF 0 0 0) ∧ ∀ i a, Γ[i]? = some (some a) → MathMeaning cons ι η (a.subst ts []) (η i)

/-- 型引数を代入した文脈の型の意味を満たす環境は、文脈の sort の表に合う。 -/
theorem ObservationEnvModel.MathCtxSubst.wellSorted {cons ι ts} {η : ObservationEnvModel} {Γ : Ctx}
    (h : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) : ObservationEnvModel.WellSorted ι η Γ.sortTable := by
  intro i σ s hi hr
  cases hg : Γ[i]? with
  | none =>
    have h0 : Γ.sortTable[i]? = none := by simp [Ctx.sortTable, hg]
    rw [h0] at hi
    cases hi
  | some x =>
    cases x with
    | none =>
      have h0 : Γ.sortTable[i]? = some .unobserved := by simp [Ctx.sortTable, hg]
      rw [h0, Option.some.injEq] at hi
      subst hi
      simp [SortSlot.resolve] at hr
    | some a =>
      rw [Ctx.sortTable_getElem? hg, Option.some.injEq] at hi
      subst hi
      cases ha : a.sort? with
      | none => simp [Ty.sortSlot, ha, SortSlot.resolve] at hr
      | some s' =>
        simp only [Ty.sortSlot, ha, SortSlot.resolve, Option.some.injEq] at hr
        subst hr
        exact (h.2 i a hg).subst_observed ha

/-- 型引数を代入した文脈の型の意味を満たす環境では、文脈の数学の読みの事実が真である。 -/
theorem ObservationEnvModel.MathCtxSubst.facts {cons ι ts} {η : ObservationEnvModel} {Γ : Ctx}
    (h : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) : ∀ q ∈ Γ.factsWith .math, q.interpret ι η = true := by
  intro q hq
  simp only [Ctx.factsWith, List.mem_flatMap] at hq
  obtain ⟨⟨x, i⟩, hmem, hq⟩ := hq
  have hg : Γ[i]? = some x := List.mem_zipIdx_iff_getElem?.mp hmem
  cases x with
  | none => simp at hq
  | some a =>
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Pred.interpret_open_var]
    exact (h.2 i a hg).subst_preds p (Ty.assumeWith_math_mem hp)

/-- 型変数を代入した型を一つずらすことと、一つずらした型に代入することは同じである（型引数は閉じている）。 -/
theorem Ty.subst_shiftV_one_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) (a : Ty) :
    (a.shiftV 1 0).subst ts [] = (a.subst ts []).shiftV 1 0 :=
  substAt_shiftV_closed hts (by simp) a 0 1

/-- 型を足した文脈の、型引数を代入した意味（`MathCtx.extend` の版）。 -/
theorem ObservationEnvModel.MathCtxSubst.extend {cons ι ts}
    {η : ObservationEnvModel} {Γ : Ctx} {a : Ty} {o : Option Observation}
    (hΓ : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (ha : MathMeaning cons ι η (a.subst ts []) o) :
    ObservationEnvModel.MathCtxSubst cons ι ts (η.withSelf o) (Γ.extend a) := by
  refine ⟨hΓ.1, fun i b hb => ?_⟩
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    rw [Ty.subst_shiftV_one_closed hΓ.1]
    exact ha.shift_withSelf o
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hb
    cases hg : Γ[i]? with
    | none => simp [hg] at hb
    | some x =>
      cases x with
      | none => simp [hg] at hb
      | some a' =>
        simp only [hg, Option.map_some, Option.some.injEq] at hb
        subst hb
        rw [Ty.subst_shiftV_one_closed hΓ.1]
        exact (hΓ.2 i a' hg).shift_withSelf o

/-- 論理の証明書の結論の、型引数を代入した文脈の版。 -/
theorem LogicCertificate.checkAt_math_holds_subst {Γ' Γ : Ctx} {limit : Nat} {Φ : List Pred} {goal : Pred}
    {c : LogicCertificate} (h : c.checkAt Γ' limit (Γ.factsWith .math ++ Φ) goal = true)
    {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) :
    goal.interpret ι η = true :=
  LogicCertificate.checkAt_math_holds h hη.wellSorted fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact hη.facts q hq
    · exact hΦ q hq

/-- data の型に型引数を代入した型は、型引数ごとに代入した data の型である。 -/
theorem Ty.subst_data_map (d : DataName) (as ts : List Ty) :
    (Ty.data d as).subst ts [] = .data d (as.map (·.subst ts [])) := by
  rw [Ty.subst_eq_rawBind_norm']
  simp only [Ty.rawBind, Ty.norm, Ty.normTys_eq_map]
  rw [rawBindTys_eq_map, List.map_map]
  congr 1

mutual
  /-- 数学の読みで検査が通った部分型の証明書は、閉じた型引数 `ts` を代入した元の型の数学の意味を、代入した先の型の
  数学の意味へ移す。 -/
  theorem LeCertificate.math_transfer_subst {s : List Atom} {P : Refinement.Program} {Γ : Ctx} {Φ : List Pred}
      {limit : Nat} {cons : ConName → Option ConDecl} {ι : SymbolModel} (hD : DataTransport cons ι P)
      (ts : List Ty) {c : LeCertificate} (hs : c.Supported s) (h : c.check s P Γ Φ limit .math = true) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) →
        ∀ o, MathMeaning cons ι η (c.source.subst ts []) o → MathMeaning cons ι η (c.target.subst ts []) o := by
    intro η hS hF
    cases c with
    | refl a => exact fun _ h => h
    | convert a b =>
      have hn : (LeCertificate.convert a b).source.norm = (LeCertificate.convert a b).target.norm :=
        (normTyEq_spec hs.1 hs.2.1).mp h
      simp only [LeCertificate.source, LeCertificate.target] at hn
      have he : a.subst ts [] = b.subst ts [] := by
        rw [← Ty.subst_norm_source a, hn, Ty.subst_norm_source]
      exact fun _ g => he ▸ g
    | trans c d =>
      simp only [LeCertificate.check, Bool.and_eq_true] at h
      have eq := (rawTyEq_spec (LeCertificate.target_supported hs.2.2.1) (LeCertificate.source_supported hs.2.2.2)).mp h.1.1
      have hc := LeCertificate.math_transfer_subst hD ts hs.2.2.1 h.1.2 η hS hF
      have hd := LeCertificate.math_transfer_subst hD ts hs.2.2.2 h.2 η hS hF
      rw [← eq] at hd
      exact fun o g => hd o (hc o g)
    | fnEffect ns ps r e f =>
      exact fun o _ => (MathMeaning.subst_iff_rawBind _ ts o).mpr
        (.of_unobserved (by simp [LeCertificate.target, Ty.rawBind, Ty.sort?])
          (by simp [LeCertificate.target, Ty.rawBind, Ty.refinementPredicates]))
    | list c =>
      have ih := LeCertificate.math_transfer_subst hD ts hs.2.2 h η hS hF
      intro o g
      rw [MathMeaning.subst_iff_rawBind] at g ⊢
      simp only [LeCertificate.source, LeCertificate.target, Ty.rawBind] at g ⊢
      exact MathMeaning.list_of (fun o' g' => (MathMeaning.subst_iff_rawBind _ ts o').mp
        (ih o' ((MathMeaning.subst_iff_rawBind _ ts o').mpr g'))) g
    | lazy c =>
      exact fun o _ => (MathMeaning.subst_iff_rawBind _ ts o).mpr
        (.of_unobserved (by simp [LeCertificate.target, Ty.rawBind, Ty.sort?])
          (by simp [LeCertificate.target, Ty.rawBind, Ty.refinementPredicates]))
    | mapValue k c =>
      intro o g
      rw [MathMeaning.subst_iff_rawBind] at g ⊢
      simp only [LeCertificate.source, LeCertificate.target, Ty.rawBind] at g ⊢
      exact g.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | forget a p =>
      intro o g
      rw [MathMeaning.subst_iff_rawBind] at g ⊢
      simp only [LeCertificate.source, LeCertificate.target, Ty.rawBind] at g ⊢
      exact (MathMeaning.refined_iff.mp g).1
    | introduce a p proof =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      intro o g
      have g' := (MathMeaning.subst_iff_rawBind _ ts o).mp g
      rw [MathMeaning.subst_iff_rawBind]
      simp only [LeCertificate.source, LeCertificate.target, Ty.rawBind, typeEnvAt, upValues_id, predBind_id] at g' ⊢
      refine MathMeaning.refined_iff.mpr ⟨g', (Pred.interpret_conjuncts _ _).mp ?_⟩
      exact (LogicCertificate.soundAt (S := (Γ.extend a).sortTable) h.2).sound_scopeAt (cons := cons)
        LogicDefs.wellFounded_nil ι trivial (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact g.wellSorted_withSelf_subst hS)
        (ScopeHoldsAt.empty cons [] ι _) (g.openAssumptions_subst hF)
    | refine c p q proof =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := LeCertificate.math_transfer_subst hD ts hs.2.2 h.1.1.1 η hS hF
      intro o g
      have g' := (MathMeaning.subst_iff_rawBind _ ts o).mp g
      rw [MathMeaning.subst_iff_rawBind]
      simp only [LeCertificate.source, LeCertificate.target, Ty.rawBind, typeEnvAt, upValues_id, predBind_id] at g' ⊢
      obtain ⟨ha', hp⟩ := MathMeaning.refined_iff.mp g'
      have ha := (MathMeaning.subst_iff_rawBind _ ts o).mpr ha'
      refine MathMeaning.refined_iff.mpr ⟨(MathMeaning.subst_iff_rawBind _ ts o).mp (ih o ha),
        (Pred.interpret_conjuncts _ _).mp ?_⟩
      refine (LogicCertificate.soundAt (S := (Γ.extend c.source).sortTable) h.2).sound_scopeAt (cons := cons)
        LogicDefs.wellFounded_nil ι trivial (η.withSelf o)
        (by rw [Ctx.sortTable_extend_eq_cons]; exact ha.wellSorted_withSelf_subst hS) (ScopeHoldsAt.empty cons [] ι _) ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Pred.interpret_conjuncts _ _).mpr hp
      · exact ha.openAssumptions_subst hF x hx
    | dependentFn c =>
      exact fun o _ => (MathMeaning.subst_iff_rawBind _ ts o).mpr
        (.of_unobserved (by simp [LeCertificate.target, Ty.rawBind, Ty.sort?])
          (by simp [LeCertificate.target, Ty.rawBind, Ty.refinementPredicates]))
    | «scoped» o k i j =>
      intro o' g
      rw [MathMeaning.subst_iff_rawBind] at g ⊢
      simp only [LeCertificate.source, LeCertificate.target, Ty.rawBind] at g ⊢
      exact g.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
    | scopedForget o k i =>
      exact fun o' _ => (MathMeaning.subst_iff_rawBind _ ts o').mpr
        (.of_unobserved (by simp [LeCertificate.target, Ty.rawBind, Ty.sort?])
          (by simp [LeCertificate.target, Ty.rawBind, Ty.refinementPredicates]))
    | data d cs =>
      simp only [LeCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
      have hc := TypeArgsCertificate.math_transfer_subst hD ts hs.2.2 h.2 η hS hF
      rw [h.1, ← List.length_map (f := (·.subst ts []))] at hc
      intro o g
      simp only [LeCertificate.source, LeCertificate.target, Ty.subst_data_map] at g ⊢
      exact hD η _ _ _ hc o g
  /-- 型引数の版。 -/
  theorem TypeArgsCertificate.math_transfer_subst {s : List Atom} {P : Refinement.Program} {Γ : Ctx}
      {Φ : List Pred} {limit : Nat} {cons : ConName → Option ConDecl} {ι : SymbolModel} (hD : DataTransport cons ι P)
      (ts : List Ty) {c : TypeArgsCertificate} (hs : c.Supported s) (h : c.check s P Γ Φ limit .math = true) :
      ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
        (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) →
        ArgsTransport cons ι η c.variances (c.source.map (·.subst ts [])) (c.target.map (·.subst ts [])) := by
    intro η hS hF
    cases c with
    | nil => exact ArgsTransport.nil
    | covariant c cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact ArgsTransport.cons
        ⟨fun _ => LeCertificate.math_transfer_subst hD ts hs.2.2.1 h.1 η hS hF, (fun hv => nomatch hv),
          (fun hv => nomatch hv)⟩
        (TypeArgsCertificate.math_transfer_subst hD ts hs.2.2.2 h.2 η hS hF)
    | contravariant c cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact ArgsTransport.cons
        ⟨(fun hv => nomatch hv), fun _ => LeCertificate.math_transfer_subst hD ts hs.2.2.1 h.1 η hS hF,
          (fun hv => nomatch hv)⟩
        (TypeArgsCertificate.math_transfer_subst hD ts hs.2.2.2 h.2 η hS hF)
    | invariant a b cs =>
      simp only [TypeArgsCertificate.check, Bool.and_eq_true] at h
      exact ArgsTransport.cons
        ⟨(fun hv => nomatch hv), (fun hv => nomatch hv), fun _ => by
          show (a.subst ts []).norm = (b.subst ts []).norm
          rw [← Ty.subst_norm_source a, (normTyEq_spec hs.1.1 hs.2.1.1).mp h.1, Ty.subst_norm_source]⟩
        (TypeArgsCertificate.math_transfer_subst hD ts hs.2.2 h.2 η hS hF)
end

/-- 型の両端を照合する形の、型引数を代入した文脈の版。 -/
theorem LeCertificate.checkAs_math_transfer_subst {s : List Atom} {P : Refinement.Program} {Γ : Ctx}
    {Φ : List Pred} {limit : Nat} {a b : Ty} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hD : DataTransport cons ι P) {c : LeCertificate} (ha : a.Support (· ∈ s)) (hb : b.Support (· ∈ s))
    (hs : c.Supported s) (h : c.checkAs s P Γ Φ limit a b .math = true) {ts : List Ty} {η : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) :
    ∀ o, MathMeaning cons ι η (a.subst ts []) o → MathMeaning cons ι η (b.subst ts []) o := by
  simp only [LeCertificate.checkAs, Bool.and_eq_true] at h
  have h1 := (rawTyEq_spec ha (LeCertificate.source_supported hs)).mp h.1.1
  have h2 := (rawTyEq_spec hb (LeCertificate.target_supported hs)).mp h.1.2
  subst h1 h2
  exact LeCertificate.math_transfer_subst hD ts hs h.2 η hη.wellSorted fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact hη.facts q hq
    · exact hΦ q hq


/-- 基本型は型引数の代入で変わらない。 -/
@[simp] theorem Ty.subst_base (b : BaseTy) (ts : List Ty) : (Ty.base b).subst ts [] = .base b := by
  rw [Ty.subst_eq_rawBind_norm']
  simp [Ty.rawBind, Ty.norm]

/-- 基本型の意味は、型引数を代入した基本型の意味である。 -/
theorem MathMeaning.subst_of_base {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {b : BaseTy} {ts : List Ty} {o : Option Observation} (h : MathMeaning cons ι η (.base b) o) :
    MathMeaning cons ι η ((Ty.base b).subst ts []) o := by
  rw [Ty.subst_base]
  exact h

/-- 篩の型に型引数を代入した型の意味: 代入した元の型の意味と、篩の連言（代入で変わらない）。 -/
theorem MathMeaning.subst_refined_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {a : Ty} {p : Pred} {ts : List Ty} {o : Option Observation} :
    MathMeaning cons ι η ((Ty.refined a p).subst ts []) o ↔
      MathMeaning cons ι η (a.subst ts []) o ∧ ∀ q ∈ p.conjuncts, q.interpret ι (η.withSelf o) = true := by
  rw [MathMeaning.subst_iff_rawBind, MathMeaning.subst_iff_rawBind]
  simp only [Ty.rawBind, typeEnvAt, upValues_id, predBind_id]
  exact MathMeaning.refined_iff

/-- sort が真偽値の型に型引数を代入した型の意味を満たす観測は、真偽値の観測である。 -/
theorem MathMeaning.subst_boolean {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {a : Ty} {ts : List Ty} {v : Option Observation} (hs : a.sort? = some .boolean)
    (hm : MathMeaning cons ι η (a.subst ts []) v) : ∃ b, v = some (.boolean b) := by
  obtain ⟨ob, rfl, hob⟩ := hm.subst_observed hs
  cases ob <;> simp [Observation.sort] at hob
  exact ⟨_, rfl⟩


end Benitoite.Release.Refinement
