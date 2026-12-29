import Benitoite.Release.Refinement.MathReadingCheckerStepsConCall

/-! # 検査器について抽象した数学の読みの段: 構成子の呼出し・record・リストの事実（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、構成子の呼出し・record・リストの事実を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- `Expr.reflectCases?_mathMeaning_of_peeled` の、値の条件に「値の局所の変数は文脈の型を持つ位置を指す」
（`v.LocalsIn Γ`）を前提に置ける版。篩の導入の層の子の検査から、値の局所の変数が文脈を指すことを出す
（`Check.checkExprAt_fieldValue_localsIn`）（検査器の版）。 -/
theorem Expr.reflectCases?_mathMeaning_of_peeled_localsK {K : ReflectChecker} (hK : K.MathLayerSpec)
    (hS : K.CoreSpec) (hT : K.TypesConsSpec) (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.LocalsIn Γ → v.toTerm? = some t →
      e.reflectCases? B E path g = some o → ∀ c ∈ o.cases, c.1.interpret ι η = true →
        c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : e.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      obtain ⟨hh, hg'⟩ := guideSupport_one_opK hg
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have ih := Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ hread hval hnode g'
          (h.ty 0) ε o (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_refine] at hcvr)
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        have hv' := hval v t _ o hv
          (ReflectChecker.fieldValue_localsIn hS hT hO hL e g' _ _ _ _ v hc' (Expr.fieldValueOf_of_valueOf hv)) ht ho
        refine ⟨ih.1, ih.2.1, fun c hc' hgc => ?_⟩
        rw [hv' c hc' hgc]
        refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
        rw [← hv' c hc' hgc]
        exact ih.2.2 c hc' hgc
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact (Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ hread hval hnode g'
          (h.ty 0) (h.eff 0) o (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_sub] at hcvr)).mono htr
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

end


section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 構成子の呼出し（`Some(f(x))` の形。`E_ConCall`）: 引数の式の言明から、構成子の呼出しの式の言明を得る。写しの値は
引数の写しの値の項を欄に並べた構成子の値の項であり、その解釈は、引数の観測が案内の型の列の意味を満たすことから、
検査の型の意味を満たす（`Check.checkExprAt_conCall_math`）。式が値を持つとき（全ての引数が欄の位置の値）の篩の導入の
層は、引数の欄の位置の値の条件（`hvals`）から得る値の条件で扱う（`Expr.FieldValueCases.conCall`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.conCall {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) (hN : K.MathConSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {args : Exprs} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.conCall c us args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hvals : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.conCall c us args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_localsK hK hS hT hO hL hr hD hη hΦ (Expr.reflectReadsPeeled_conCall B c us args)
    (Expr.FieldValueCases.conCall hvals).hval ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ := hN.conCall (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

end


/-! ### record・リスト・構成子のパイプの数学の読みの事実

record の構成、リストのリテラル、右辺が構成子の呼出しか構成子の値のパイプの数学の読みの事実を、検査器の組についての命題
として置く。開いた経路の検査器では、束縛した変数の列を照らす検査の開いた経路の版から得る。 -/

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- record の構成の検査の読み: 書いた順の引数の型の列 `as` を依存列に束縛した文脈で、宣言の順に並べた束縛した変数の列が
欄の型に型引数を代入した型の列を満たせば（`valsTys`）、書いた順の観測の列 `os` が型の列の意味を満たすとき、宣言の順に
並べた観測の列を欄に持つ構成子の値は data の型の意味を満たす。束縛の環境で読んだ欄の列も返す（篩の証明書を読むため）（開いた経路の検査器の版）。 -/
theorem CheckOpen.recordValsTys_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {c : ConName} {us : List Ty}
    {positions : List Nat} {hh : Check.Hints} {cd : ConDecl}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core) (hcd : q.D.cons c = some cd)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (hn : us.length = cd.ntys)
    (hwf : cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0) = true)
    (hvt : CheckOpen.valsTys q C Γ (hh.tys 0).length (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) path
      (recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit))
      (cd.args.map (CheckFormation.substTy q.formation (shiftTs (hh.tys 0).length us) [])) hh 0 = true)
    (hpos : recordBuildPositionsOkB cd.args.length positions (hh.tys 0).length = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term))
    (hms : MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os)
    (hxs : interpretSlots ι' η' xs = recordFields positions.length positions os none) :
    MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ((Term.dataValue c xs).interpret ι' η') ∧
      interpretSlots ι (ηΓ.bindArgs os)
        (Val.toTermSlots (recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit))) =
        interpretSlots ι' η' xs := by
  obtain ⟨hpl, hperm⟩ := recordBuildPositionsOkB_iff.mp hpos
  have hfsup := hsound.fields c cd hcd
  have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
    intro f hf
    have h1 := List.all_eq_true.mp hwf f hf
    exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ os
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hsh : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (hh.tys 0).length us) :=
    Check.types_support_shift hus _
  have hfs : ∀ f ∈ cd.args.map (CheckFormation.substTy q.formation (shiftTs (hh.tys 0).length us) []),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  have hperm' : positions.Perm (List.range positions.length) := by
    rw [hperm.length_eq, List.length_range]
    exact hperm
  have hlenB : (boundVars (hh.tys 0).length).length = positions.length := by
    simp [boundVars, hpl]
  have hfields : recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit) =
      (recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0).map Val.var := by
    rw [recordFields_fallback hperm' hlenB (.const .unit) (.var 0), recordFields_map_eq]
    rfl
  unfold CheckOpen.valsTys at hvt
  rw [hfields] at hvt
  have hjs : ∀ j ∈ recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0,
      j < (hh.tys 0).length := by
    intro j hj
    simp only [recordFields, List.mem_map, List.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hs := fieldAt_isSome_of_mem (hperm'.mem_iff.mpr (List.mem_range.mpr hi))
      (show ((List.range (hh.tys 0).length).reverse).length = positions.length by simp [hpl])
    cases h : fieldAt i positions (List.range (hh.tys 0).length).reverse with
    | none => simp [h] at hs
    | some v =>
      have hm := fieldAt_mem_values h
      simpa using hm
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ' _ _ _ _ hjs hfs hga hvt
  have hobs : (recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0).map
      (ηΓ.bindArgs os) = interpretSlots ι' η' xs := by
    rw [recordFields_map_eq, ← hl, boundVars_bindArgs, hxs]
    exact recordFields_fallback hperm' (by rw [hl, hpl]) _ _
  refine ⟨?_, by rw [hfields, interpretSlots_toTermSlots_vars, hobs]⟩
  rw [hobs, List.map_map] at hm
  have hm2 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
      (interpretSlots ι' η' xs) := by
    refine MathMeanings.map_imp cd.args hm (fun f hf o hmo => ?_)
    have hfS := Ty.SupportList.iff.mp hfsup f hf
    simp only [Function.comp] at hmo
    rw [CheckFormation.substTy_eq hfS hsh (by simp), subst_shiftTs_eq_shiftV (hw f hf),
      Ty.subst_shiftV_closed hη.1, ← hl] at hmo
    have hmo' := hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl
    rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
  rw [Ty.subst_data_map]
  exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm2

/-- record の構成（`E_Record`）の検査の意味: 引数の列の検査と、書いた順の観測の列 `os` が案内の型の列の意味を満たせば、
宣言の順に並べた観測の列（`recordFields`）を欄に持つ構成子の値が検査の型の意味を満たすこと（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_record_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_Record hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt, hpos⟩ := hc
    refine ⟨hty, fun ι' η' os xs hms hxs => ?_⟩
    have hdat : a = .data cd.data us :=
      ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp heqa).symm
    rw [hdat]
    exact (CheckOpen.recordValsTys_math hr hD hcons hsound hcd hctx hhs hus hn hwf hvt hpos hη hΦ
      ι' η' os xs hms hxs).1
  · simp at hc

/-- 篩を持つ record の構成（`E_RecordRefined`）の検査の意味: `E_Record` と同じ形で、篩の述語は、束縛した変数を宣言の順に
並べた構成子の値を自己に開いた述語の証明書から得る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_RecordRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd hrd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt, hpf, hpos⟩ := hc
    refine ⟨hty, fun ι' η' os xs hms hxs => ?_⟩
    have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
    have hrs : (Ty.refined (.data cd.data us) (rd.refinement c)).Support (· ∈ q.formation.atoms) := by
      simpa [Ty.Support] using hus
    have hdat : a = .refined (.data cd.data us) (rd.refinement c) :=
      ((CheckCompare.rawTyEq_spec hrs ha).mp heqa).symm
    obtain ⟨hbase, hslots⟩ := CheckOpen.recordValsTys_math hr hD hcons hsound hcd hctx hhs hus hn hwf
      hvt hpos hη hΦ ι' η' os xs hms hxs
    have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
    have hΦ' := liftMany_interpret_bindArgs hΦ os
    rw [hl] at hΦ'
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη' hΦ'
    rw [Pred.interpret_open, ← hl, Pred.interpret_liftRef_bindArgs] at hgoal
    simp only [Term.interpret] at hgoal
    rw [hl, hslots] at hgoal
    rw [hdat]
    refine MathMeaning.subst_refined_iff.mpr ⟨hbase, (Pred.interpret_conjuncts _ _).mp ?_⟩
    simpa only [Term.interpret] using hgoal
  · simp at hc

/-- リストのリテラル（`E_List`）の検査の意味: 要素の列の検査と、要素の観測の列が型の列の意味を満たせばリストの値が検査の
型の意味を満たすこと。要素の列は、案内の型の列 `as` を依存列に束縛した文脈で、束縛した変数の列が要素の型を満たす
（`valsTys`）（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_list_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (ht : t.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_List hh [ga]) = true)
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
  obtain ⟨heqa, -, hty, hvt⟩ := hc
  refine ⟨hty, fun ι' η' xs hms => ?_⟩
  have hlist : a = .list t :=
    ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using ht) ha).mp heqa).symm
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
  unfold CheckOpen.valsTys boundVars at hvt
  have hm := CheckOpenArguments.valsTys_vars_math_open (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range (hh.tys 0).length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  have hbv : (List.range (hh.tys 0).length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hbv, List.map_replicate] at hm
  rw [hlist, Ty.subst_list]
  refine MathMeaning.listValue_interpret ι' η' fun x hx => ?_
  have hmo := MathMeanings.replicate_mem hm x hx
  rw [Ty.subst_shiftV_closed hη.1, ← hl] at hmo
  exact hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl

end
end Benitoite.Release.Refinement.Surface
