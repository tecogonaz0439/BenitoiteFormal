import Benitoite.Release.Refinement.MathReadingCheckerStepsRecords

/-! # 検査器について抽象した数学の読みの段: 篩を持つリストと構成子のパイプの事実（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、篩を持つリストと構成子のパイプの事実を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 篩を持つリストのリテラル（`E_ListRefined`）の検査の意味: 要素の列の検査と、要素の観測の列が型の列の意味を満たせば
リストの値が検査の型の意味を満たすこと。篩の述語は、束縛した要素の変数のリストを自己に開いた述語の証明書から得る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_listRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (ht : t.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_ListRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
  obtain ⟨heqa, -, hty, hvt, hpf⟩ := hc
  refine ⟨hty, fun ι' η' xs hms => ?_⟩
  have hlist : a = .refined (.list t) (hh.pred 0) :=
    ((CheckCompare.rawTyEq_spec (show (Ty.refined (.list t) (hh.pred 0)).Support (· ∈ q.formation.atoms) from
      by simpa [Ty.Support] using ht) ha).mp heqa).symm
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : (interpretSlots ι' η' xs).length = (hh.tys 0).length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hfs : ∀ f ∈ List.replicate (hh.tys 0).length (t.shiftV (hh.tys 0).length 0),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    rw [List.eq_of_mem_replicate hf]
    exact (Ty.support_shiftV_iff _ _ _ _).mpr ht
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  have hbv : (List.range (hh.tys 0).length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hr] at hpf
  have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη' hΦ'
  rw [Pred.interpret_open, ← hl, Pred.interpret_liftRef_bindArgs] at hgoal
  have hlv : (Term.listValue (Val.toTermSlots (boundVars (interpretSlots ι' η' xs).length))).interpret ι
      (ηΓ.bindArgs (interpretSlots ι' η' xs)) = (Term.listValue xs).interpret ι' η' := by
    simp only [Term.interpret]
    rw [interpretSlots_toTermSlots_boundVars, boundVars_bindArgs]
  rw [hlv] at hgoal
  unfold CheckOpen.valsTys boundVars at hvt
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range (hh.tys 0).length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  rw [hbv, List.map_replicate] at hm
  rw [hlist]
  refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  rw [Ty.subst_list]
  refine MathMeaning.listValue_interpret ι' η' fun x hx => ?_
  have hmo := MathMeanings.replicate_mem hm x hx
  rw [Ty.subst_shiftV_closed hη.1, ← hl] at hmo
  exact hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl

/-- 右辺が構成子の呼出しのパイプ（`E_PipeConCall`）の検査の意味: 左辺と引数の列の検査と、左辺と引数の観測の列が型の列の
意味を満たせば構成子の値が検査の型の意味を満たすこと（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_pipeConCall_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gl ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c us args)) a ε
      (.node .E_PipeConCall hh [gl, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.ty 0 :: hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hcl, hty, hvt⟩ := hc
    refine ⟨hcl, hty, ?_⟩
    have htys : Ty.SupportList (· ∈ q.formation.atoms) (hh.ty 0 :: hh.tys 0) :=
      Ty.SupportList.iff.mpr fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hhs.ty 0
        · exact Ty.SupportList.iff.mp (hhs.tys 0) b hb
    rw [← boundVars_succ] at hvt
    exact CheckOpen.conValsTys_math (tys := hh.ty 0 :: hh.tys 0) hr hD hcons hsound hcd hctx hhs htys
      hus ha heqa hn hwf hvt hη hΦ
  · simp at hc

/-- 右辺が構成子の値のパイプ（`E_PipeConValue`）の検査の意味: 左辺の検査と、左辺の観測が型の意味を満たせば構成子の値が
検査の型の意味を満たすこと（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_pipeConValue_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c us names ps)) a ε
      (.node .E_PipeConValue hh [gl]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ([hh.ty 0].map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hcl, hvt⟩ := hc
    refine ⟨hcl, ?_⟩
    have htys : Ty.SupportList (· ∈ q.formation.atoms) [hh.ty 0] :=
      Ty.SupportList.iff.mpr fun b hb => by
        rcases List.mem_singleton.mp hb with rfl
        exact hhs.ty 0
    have hbv : ([Val.var 0] : List Val) = boundVars [hh.ty 0].length := rfl
    rw [hbv] at hvt
    exact CheckOpen.conValsTys_math (tys := [hh.ty 0]) hr hD hcons hsound hcd hctx hhs htys
      hus ha heqa hn hwf hvt hη hΦ
  · simp at hc

end

/-- record・リスト・構成子のパイプの数学の読みの事実。 -/
structure ReflectChecker.MathRecListSpec (K : ReflectChecker) : Prop where
  record : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_Record hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  recordRefined : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_RecordRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  list : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : t.Support (· ∈ q.formation.atoms)) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_List hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η')
  listRefined : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : t.Support (· ∈ q.formation.atoms)) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_ListRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η')
  pipeConCall : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gl ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c us args)) a ε
      (.node .E_PipeConCall hh [gl, ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.ty 0 :: hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  pipeConValue : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c us names ps)) a ε
      (.node .E_PipeConValue hh [gl]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ([hh.ty 0].map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')

/-- 閉じた経路の検査器は、record・リスト・構成子のパイプの数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathRecListSpec : Check.reflectChecker.MathRecListSpec where
  record := @Check.checkExprAt_record_math
  recordRefined := @Check.checkExprAt_recordRefined_math
  list := @Check.checkExprAt_list_math
  listRefined := @Check.checkExprAt_listRefined_math
  pipeConCall := @Check.checkExprAt_pipeConCall_math
  pipeConValue := @Check.checkExprAt_pipeConValue_math

/-- 開いた経路の検査器は、record・リスト・構成子のパイプの数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathRecListSpec : CheckOpen.reflectChecker.MathRecListSpec where
  record := @CheckOpen.checkExprAt_record_math
  recordRefined := @CheckOpen.checkExprAt_recordRefined_math
  list := @CheckOpen.checkExprAt_list_math
  listRefined := @CheckOpen.checkExprAt_listRefined_math
  pipeConCall := @CheckOpen.checkExprAt_pipeConCall_math
  pipeConValue := @CheckOpen.checkExprAt_pipeConValue_math

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- record の構成（`E_Record`・`E_RecordRefined`）: 引数の式の言明と欄の位置の値の条件から、record の式の言明を得る。写しは、
書いた順の引数の写しの値を宣言の順に並べ（`reflectArgsInOrder`）、欄に並べた構成子の値の項である。篩の導入の層の値の
条件は、引数の欄の位置の値の条件から得る（`Expr.FieldValueCases.record`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.record {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) (hN : K.MathConSpec) (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.record c us positions args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hvals : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.record c us positions args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ
    (Expr.reflectReadsPeeled_record B c us positions args) (Expr.FieldValueCases.record hvals).hval ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨⟨d, n, fields⟩, -, hout⟩ := Option.bind_eq_some_iff.mp hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ :
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) args (hh.tys 0) ε ga = true ∧
          ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
            MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
            interpretSlots ι' η' xs = recordFields positions.length positions os none →
            MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hRL.record (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
      · exact hRL.recordRefined (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      obtain ⟨ordered, hord, hb⟩ := Option.bind_eq_some_iff.mp hb
      exact ReflectTermEnv.con?_callsAll (fun y hy => hx y (reflectArgsInOrder_mem hord y hy)) hb
    · intro xs w hx hb
      obtain ⟨ordered, hord, hb⟩ := Option.bind_eq_some_iff.mp hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ _ hms (interpretSlots_reflectArgsInOrder ι η hord)

end
end Benitoite.Release.Refinement.Surface
