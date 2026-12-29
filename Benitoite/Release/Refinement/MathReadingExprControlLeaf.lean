import Benitoite.Release.Refinement.MathReadingExprControlBranch

/-! # 数学の読みの検査の成功から、写しの場合の列の意味へ（ブロックと制御の腕）: 定数の葉と引数の無い構成子

定数の葉の式（文字・負の数の文字・`()`）の値の項と検査の型の意味、引数の無い構成子の腕を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

private theorem reflectConst_fst {g : Term → Option (Term × ErasedTy)}
    (hg : ∀ t, g t = t.reflectConstSort?.map fun s => (t, ErasedTy.sort s)) {t u : Term} {a : ErasedTy}
    (h : g t = some (u, a)) :
    u = t ∧ (∀ (ι : SymbolModel) (η η' : ObservationEnvModel), t.interpret ι η = t.interpret ι η') ∧
      (a = ErasedTy.sort .boolean → ∃ b, t = .boolean b) := by
  rw [hg] at h
  obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  refine ⟨rfl, ?_, fun hb => ?_⟩
  · intro ι η η'
    cases t <;> simp [Term.reflectConstSort?] at hs <;> rfl
  · cases hb
    cases t <;> simp [Term.reflectConstSort?] at hs ⊢

/-- 定数の葉の写しの値は、葉の値（`Expr.valueOf?`）の項であり、その解釈は環境に依らない。真偽値の sort の値は真偽値の
文字の項である。 -/
theorem Expr.reflectValue?_leaf_term {E : ReflectTermEnv} {e : Expr} (he : e.reflectLeaf = true)
    {x : ReflectValue} (hx : e.reflectValue? E = some x) :
    ∃ t, x.1 = some t ∧ e.valueOf?.bind Val.toTerm? = some t ∧
      (x.2 = ErasedTy.sort .boolean → ∃ b, t = .boolean b) ∧
      ∀ (ι : SymbolModel) (η η' : ObservationEnvModel), t.interpret ι η = t.interpret ι η' := by
  cases e <;> (try (simp [Expr.reflectLeaf] at he; done)) <;> simp only [Expr.reflectValue?] at hx
  case literal l =>
    split at hx
    · rename_i k hk
      cases hx
      refine ⟨_, rfl, ?_, (fun hb => by cases hb), (fun _ _ _ => rfl)⟩
      cases l <;> simp only [Expr.reflectIntegerConstant?, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> rfl
    · obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨t', ht', hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨rfl, henv, hb⟩ := reflectConst_fst (fun _ => rfl) hc
      exact ⟨_, rfl, ht', hb, henv⟩
  case unit => cases hx; exact ⟨_, rfl, rfl, (fun hb => by cases hb), (fun _ _ _ => rfl)⟩
  all_goals first
    | (obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
       simp only [Expr.reflectIntegerConstant?, Option.some.injEq] at hk
       subst hk
       exact ⟨_, rfl, rfl, (fun hb => by cases hb), (fun _ _ _ => rfl)⟩)
    | (obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
       obtain ⟨t', ht', hc⟩ := Option.bind_eq_some_iff.mp hc
       obtain ⟨rfl, henv, hb⟩ := reflectConst_fst (fun _ => rfl) hc
       exact ⟨_, rfl, ht', hb, henv⟩)

/-- 篩の無い基本の型は、sort の合う観測で数学の意味を満たす。 -/
theorem MathMeaning.base_value {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} {b : BaseTy}
    {o : Observation} (hs : (Ty.base b).sort? = some o.sort) (hd : o.sort ≠ .data) (hl : o.sort ≠ .list) :
    MathMeaning cons ι ηΓ (.base b) (some o) :=
  .mk (.sorted (by simpa [Ty.norm, Ty.core] using hs) hd hl rfl)
    (by simp [Ty.predicates_norm, Ty.refinementPredicates])

/-- 定数の葉の値の項の解釈は、葉の型（`Expr.reflectLeafTy`）の数学の意味を満たす。 -/
theorem Expr.leaf_mathValue {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} {e : Expr} {t : Term}
    (hleaf : e.reflectLeaf = true) (ht : e.valueOf?.bind Val.toTerm? = some t) :
    MathMeaning cons ι ηΓ (Expr.reflectLeafTy e) (t.interpret ι ηΓ) := by
  cases e <;> (try (simp [Expr.reflectLeaf] at hleaf; done))
  case literal l =>
    cases l <;> simp [Expr.valueOf?, Literal.toConst, Val.toTerm?] at ht <;> subst ht <;>
      exact MathMeaning.base_value rfl (by simp [Observation.sort]) (by simp [Observation.sort])
  all_goals
    simp [Expr.valueOf?, Val.toTerm?] at ht
    subst ht
    exact MathMeaning.base_value rfl (by simp [Observation.sort]) (by simp [Observation.sort])

set_option hygiene false in
local macro "leaf_ty_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only [Bool.and_eq_true, Check.resultEq] at hc'
            first
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.1).symm
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.2.1).symm
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')))

/-- 定数の葉の型は、型引数の代入で変わらない（基本型である）。 -/
theorem Expr.reflectLeafTy_subst (e : Expr) (ts : List Ty) : (Expr.reflectLeafTy e).subst ts [] = Expr.reflectLeafTy e := by
  cases e <;> simp only [Expr.reflectLeafTy, Ty.subst_base]
  rename_i l
  cases l <;> simp [Literal.toConst, Const.type, Ty.subst_base]

theorem Literal.toConst_type_support (l : Literal) (P : Atom → Prop) : (l.toConst.type).Support P := by
  cases l <;> simp [Ty.Support, Literal.toConst, Const.type]

private theorem Check.checkExprAt_literal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Literal} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.literal l) a ε g = true) : a = Expr.reflectLeafTy (.literal l) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInt_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInt n) a ε g = true) : a = Expr.reflectLeafTy (.negInt n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negFloat_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negFloat n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negDecimal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n m : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negDecimal n m) a ε g = true) : a = Expr.reflectLeafTy (.negDecimal n m) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInteger8_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger8 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger8 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInteger16_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger16 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger16 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negInteger32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger32 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger32 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_negFloat32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negFloat32 n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat32 n) := by
  leaf_ty_tac

private theorem Check.checkExprAt_unit_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}  {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.unit) a ε g = true) : a = Expr.reflectLeafTy (.unit) := by
  leaf_ty_tac

/-- 層を外した案内で定数の葉を検査に通せば、検査の型は葉の型である。 -/
theorem Check.checkExprAt_leaf_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hleaf : e.reflectLeaf = true) (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true) : a = Expr.reflectLeafTy e := by
  cases e <;> (try (simp [Expr.reflectLeaf] at hleaf; done))
  · exact Check.checkExprAt_literal_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInt_peeled_ty hp ha hc
  · exact Check.checkExprAt_negFloat_peeled_ty hp ha hc
  · exact Check.checkExprAt_negDecimal_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInteger8_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInteger16_peeled_ty hp ha hc
  · exact Check.checkExprAt_negInteger32_peeled_ty hp ha hc
  · exact Check.checkExprAt_negFloat32_peeled_ty hp ha hc
  · exact Check.checkExprAt_unit_peeled_ty hp ha hc

private theorem guideSupport_single_leaf {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 定数の葉の式の数学の読みの検査が通れば、葉の値の項の解釈は検査の型の数学の意味を満たす。篩の導入の層は、自己を
値の項に開いた篩の証明から、包摂の層は部分型の証明書から意味を得る。 -/
theorem Check.checkExprAt_leaf_mathValue {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hleaf : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {t : Term} (ht : e.valueOf?.bind Val.toTerm? = some t) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (t.interpret ι ηΓ)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [Check.checkExprAt_leaf_peeled_ty hleaf he ha hc]
      rw [Expr.reflectLeafTy_subst]
      exact Expr.leaf_mathValue hleaf ht
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_leaf hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t' s ht' hs
            simp only [Bool.and_eq_true] at hc
            have htt : t' = t := by
              have h2 : e.valueOf?.bind Val.toTerm? = some t' := by
                first | simp [hv, ht'] | simp [← hv, ← ht']
              rw [ht] at h2
              exact (Option.some.inj h2).symm
            subst htt
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_leaf_mathValue hleaf hr hD hη hΦ ht g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_leaf_mathValue hleaf hr hD hη hΦ ht g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 定数の葉の式（文字・負の数の文字・`()`）: 検査が通り写しが作れれば、場合の列は検査の型の数学の意味を満たす。 -/
theorem Expr.MathMeaningAtIn.leaf {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (he : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  rw [Expr.reflectCases?_leaf he] at ho
  have hcalls := reflectTermOut?_leaf_callsAll (ι := ι) (η := η) (Q := Q) he ho
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨t, hx1, ht, hb, henv⟩ := Expr.reflectValue?_leaf_term he hx
  have hm := Check.checkExprAt_leaf_mathValue he hr hD hη hΦ ht g a ε ha hg hc
  have hbool : (x.2 == ErasedTy.sort .boolean) = true → ∀ u, x.1 = some u →
      ∃ b, u.interpret ι η = some (.boolean b) := by
    intro hb' u hu
    rw [hx1] at hu
    cases hu
    obtain ⟨b, rfl⟩ := hb (by simpa using hb')
    exact ⟨b, rfl⟩
  have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth) (x := x)
    (fun _ => ⟨by rw [hx1, Option.bind_some, henv ι η ηΓ]; exact hm, hbool⟩)
  exact ⟨hcalls, h.1 rfl, h.2⟩

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 層を外した案内で引数の無い構成子を検査に通せば、構成子は宣言の表にあり、検査の型はその data の型で、欄は無い。 -/
theorem Check.checkExprAt_nullCon_peeled_data {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c us) a ε g = true) :
    ∃ cd, q.D.cons c = some cd ∧ a = .data cd.data us ∧ us.length = cd.ntys ∧ cd.args = [] := by
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only at hc'
            split at hc'
            · rename_i cd hcd
              simp only [Check.allChecks, Bool.and_eq_true, Check.resultEq, decide_eq_true_eq] at hc'
              exact ⟨cd, hcd, ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp hc'.1.1).symm,
                hc'.2.1.1, hc'.2.1.2⟩
            · simp at hc'
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')

private theorem guideSupport_single_null {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 引数の無い構成子の式の数学の読みの検査が通れば、引数の無い構成子の値は、型引数を代入した検査の型の数学の意味を
満たす。構成子の表は入力の宣言の表（`cons = q.D.core.cons`）である。 -/
theorem Check.checkExprAt_nullCon_mathValue {cons : ConName → Option ConDecl} {c : ConName} {us : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hcons : cons = q.D.core.cons) (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' (.nullCon c us) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.dataValue c []))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨cd, hcd, rfl, hn, hargs⟩ := Check.checkExprAt_nullCon_peeled_data he ha hus hc
      rw [Ty.subst_data_map]
      have := MathMeaning.dataValue_interpret (cons := cons) (ι := ι) (η := ηΓ) (ts := us.map (·.subst ts [])) (xs := [])
        ι ηΓ (by rw [hcons]; exact hcd) rfl (by rw [List.length_map]; exact hn.symm) (by simp [hargs])
        (by simp [hargs, interpretSlots]; exact .nil)
      simpa [Term.interpret, interpretSlots] using this
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_null hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have hv' : v = .con c us [] := by simpa [Expr.valueOf?] using hv.symm
            subst hv'
            have ht' : t = .dataValue c [] := by simpa [Val.toTerm?, Val.toTermSlots] using ht.symm
            subst ht'
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_nullCon_mathValue hr hD hcons hus hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            simp only [Term.interpret, interpretSlots] at hgoal
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_nullCon_mathValue hr hD hcons hus hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 引数の無い構成子（`E_NullCon`）: 検査が通り写しが作れれば、場合の列は、型引数を代入した検査の型の数学の意味を満たす。
構成子の表を入力の宣言の表に取り（`hcons`）、型引数の支持（`Check.ExprSupport`。写しの型付けの言明と同じ前提）を置く。 -/
theorem Expr.MathMeaningAtIn.nullCon {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hes : Check.ExprSupport q (.nullCon c us))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.nullCon c us) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  have hm := Check.checkExprAt_nullCon_mathValue hr hD hcons hes hη hΦ g a ε ha hg hc
  simp only [Expr.reflectCases?] at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  unfold ReflectTermEnv.con? at hx
  obtain ⟨⟨d, n, fields⟩, hcf, hx⟩ := Option.bind_eq_some_iff.mp hx
  dsimp only at hx
  split at hx
  · obtain ⟨want, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    split at hx
    · cases hx
      have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth)
        (x := (some (.dataValue c []), .data d (.ofList (us.map Ty.erase))))
        (fun _ => ⟨by simpa [Term.interpret, interpretSlots] using hm, fun hb => by simp at hb⟩)
      have hcalls : ReflectCasesCallsAll ι η Q
          (reflectTermCases .truth (some (.dataValue c []), .data d (.ofList (us.map Ty.erase)))) :=
        reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll]) (fun _ u hu => by
          simp only [Option.some.injEq] at hu
          subst hu
          simp [Term.CallsAll, Term.SlotsCallsAll])
      exact ⟨hcalls, h.1 rfl, h.2⟩
    · cases hx
  · cases hx

end


/-! ## 腕の前の名前

写しの義務の条件 `Obs` を言明に置く前の腕の名前。中身は `MathMeaningAtIn` の腕と同じ定理である。 -/

theorem Expr.MathMeaningAt.ite : type_of% @Expr.MathMeaningAtIn.ite := @Expr.MathMeaningAtIn.ite
theorem Expr.MathMeaningAt.and : type_of% @Expr.MathMeaningAtIn.and := @Expr.MathMeaningAtIn.and
theorem Expr.MathMeaningAt.not : type_of% @Expr.MathMeaningAtIn.not := @Expr.MathMeaningAtIn.not
theorem Expr.MathMeaningAt.returnE : type_of% @Expr.MathMeaningAtIn.returnE := @Expr.MathMeaningAtIn.returnE
theorem Expr.MathMeaningAt.block : type_of% @Expr.MathMeaningAtIn.block := @Expr.MathMeaningAtIn.block
theorem Block.MathMeaningAt.last : type_of% @Block.MathMeaningAtIn.last := @Block.MathMeaningAtIn.last
theorem Block.MathMeaningAt.bind : type_of% @Block.MathMeaningAtIn.bind := @Block.MathMeaningAtIn.bind
theorem Block.MathMeaningAt.discard : type_of% @Block.MathMeaningAtIn.discard := @Block.MathMeaningAtIn.discard
theorem Block.MathMeaningAt.empty : type_of% @Block.MathMeaningAtIn.empty := @Block.MathMeaningAtIn.empty
theorem Block.MathMeaningAt.lastBind : type_of% @Block.MathMeaningAtIn.lastBind := @Block.MathMeaningAtIn.lastBind
theorem Block.MathMeaningAt.lastDiscard : type_of% @Block.MathMeaningAtIn.lastDiscard := @Block.MathMeaningAtIn.lastDiscard
theorem Expr.MathMeaningAt.constE : type_of% @Expr.MathMeaningAtIn.constE := @Expr.MathMeaningAtIn.constE
theorem Expr.MathMeaningAt.local : type_of% @Expr.MathMeaningAtIn.local := @Expr.MathMeaningAtIn.local
theorem Expr.MathMeaningAt.elseIf : type_of% @Expr.MathMeaningAtIn.elseIf := @Expr.MathMeaningAtIn.elseIf
theorem Expr.MathMeaningAt.ifOnly : type_of% @Expr.MathMeaningAtIn.ifOnly := @Expr.MathMeaningAtIn.ifOnly
theorem Block.MathMeaningAt.seq : type_of% @Block.MathMeaningAtIn.seq := @Block.MathMeaningAtIn.seq
theorem Expr.MathMeaningAt.or : type_of% @Expr.MathMeaningAtIn.or := @Expr.MathMeaningAtIn.or
theorem Expr.MathMeaningAt.leaf : type_of% @Expr.MathMeaningAtIn.leaf := @Expr.MathMeaningAtIn.leaf
theorem Expr.MathMeaningAt.nullCon : type_of% @Expr.MathMeaningAtIn.nullCon := @Expr.MathMeaningAtIn.nullCon

end Benitoite.Release.Refinement.Surface
