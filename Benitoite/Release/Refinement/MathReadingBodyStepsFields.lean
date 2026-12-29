import Benitoite.Release.Refinement.MathReadingBodyStepsCalls

/-! # 本体の帰納法の段: 欄の参照と全体の一致の段

欄の参照の値の腕、欄の参照の段、`String.matches` の全体の一致の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-! ## 欄の参照の値の腕（値の形を限らない版） -/

/-- `Check.checkExprAt_callAccessorValue_math` の、値を局所の変数か定数に限らない版: 値の項を持つ値の形
（`Val.TermForm`。構成子の値とリストの値を含む）で、値に現れる型が有限支持を持てば、値の検査の意味
（`CheckArguments.arg_termForm_math`）から同じ結論を得る。 -/
theorem Check.checkExprAt_callAccessorValue_math_termForm {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty} {v : Val} {u : Term}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hfd : q.D.funs f = some (accessorDecl c cd k cs))
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hrw : fa.RowsIn (· < 0)) (hna : fa.NoTopApp)
    (hR : (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms)) (hlen : ts'.length = cd.ntys)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) a ε
      (.node .E_CallDirectValues hh gs) = true)
    (hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v])
    (hcq : cons = q.D.core.cons) (hfs : ∀ c cd, q.D.cons c = some cd → Ty.SupportList (· ∈ q.formation.atoms) cd.args)
    (hvT : v.TermForm) (hvS : CheckArguments.ValueSupport q.formation.atoms v) (hu : v.toTerm? = some u)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (∀ so, fa.reflectSlot.instTypes ts' = .fixed so →
      MathMeaning cons ι ηΓ (a.subst ts []) (projectPath [⟨cd.data, c, k, so⟩] (u.interpret ι ηΓ))) ∧
    (fa.reflectSlot.instTypes ts' = .unobserved →
      MathMeaning cons ι ηΓ (a.subst ts []) (LogicBuiltin.evalFieldProj c k [u.interpret ι ηΓ])) := by
  obtain ⟨-, t, ds, vs, hhd, hcv', hvt, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
  rw [hcv] at hcv'
  cases hcv'
  unfold Check.head at hhd
  obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
  have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
    simp [DictEv.toValList, recordFields, fieldAt]
  rw [hvals] at hvt
  unfold Check.valsTel at hvt
  obtain ⟨n, a0, rest, bb, g, c1, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ :=
    CheckArguments.valsTel_one_args hvt
  have hat : funRetTyAt q.formation (accessorDecl c cd k cs) [] ts' [] 0 v = some a' := by
    simp only [funRetTyAt, Tel.shiftV_zero, hT, hbind]
  have ha' := funRetTyAt_accessor_value hR hts' (by simp) hat
  have ha0 := accessor_paramTy0 hts' hlen hT
  have ha0s : a0.Support (· ∈ q.formation.atoms) := by
    rw [ha0]
    simp only [Ty.Support]
    refine Ty.SupportList.iff.mpr ?_
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact Ty.norm_support _ (hts' t0 ht0)
  -- 値の項の観測は、具体化した data の型の意味を満たす
  have hm2 : MathMeaning cons ι ηΓ (a0.subst ts []) (u.interpret ι ηΓ) := by
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 : MathMeaning cons ι ηΓ (bb.subst ts []) (u.interpret ι ηΓ) := by
      have h := CheckArguments.arg_termForm_math (cons := cons) (ts := ts) hr hD hcq hfs hctx hctx hη hη
        (fun i => by simp [shiftIndex]) hΦ g _ v bb hvT hvS hbb hg harg
      rwa [hu, Option.bind_some] at h
    exact LeCertificate.checkAs_math_transfer_subst hD hbb ha0s hc1 hcs hη hΦ _ hm1
  rw [ha0, Ty.subst_data_map] at hm2
  have he : (ts'.map Ty.norm).map (·.subst ts []) = ts'.map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst_norm_source]
  rw [he] at hm2
  have hsa : a'.Support (· ∈ q.formation.atoms) := by
    rw [ha']
    exact Ty.norm_support _ (Ty.rawBind_support _ _ _ _ (Ty.rawBind_support _ _ _ _ hR
      (SupportTransport.up (typeEnvAt_support_of_imp 0 ts' [] hts' (by simp) (fun _ h => h))))
      (SupportTransport.argumentsEnv _ v))
  have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  simp only [Check.subtype, hr] at hsub
  have hfin : ∀ x, MathMeaning cons ι ηΓ (a'.subst ts []) x → MathMeaning cons ι ηΓ (a.subst ts []) x := by
    intro x hx
    rw [hty'] at hx
    exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hx
  refine ⟨fun so hfix => ?_, fun hun => ?_⟩
  · have hso : accessorObserved cd k cs = true → so = accessorSort cd k := by
      intro hob
      have hs := accessorObserved_sort hob
      simp only [accessorBase, hk, Option.getD_some, Ty.sort?_shiftV] at hs
      rw [(Ty.reflectSlot_fixed_iff fa).mpr hs] at hfix
      simpa [SortSlot.instTypes, SortSlot.mapTVar] using hfix.symm
    have hval := MathMeaning.accessorValue (cs := cs) (as := ts') hsc hcd hk hw hrw hlen
      (accessor_field_sort0 hna hfix) hso hu hm2
    rw [← ha'] at hval
    exact hfin _ hval
  · have hval := MathMeaning.accessorValue_unobserved (cs := cs) (as := ts') hsc hcd hk hw hrw hlen
      (accessorObserved_of_unobserved hk hun) hu hm2
    rw [← ha'] at hval
    exact hfin _ hval


set_option maxHeartbeats 4000000 in
/-- 一つの値の引数の欄の参照の関数の呼出しの、値を局所の変数か定数に限らない版（`Expr.MathMeaningAtIn.callAccessor1Value` の
前提 `hvv` を、引数の式の有限支持と、引数の位置の値が値の項を持つ値の形であること（`Expr.argValueOf_termForm`）に替えた形）。 -/
theorem Expr.MathMeaningAtIn.callAccessor1ValueAll {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa))
    (hdecl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfs : ∀ c cd, q.D.cons c = some cd → Ty.SupportList (· ∈ q.formation.atoms) cd.args)
    (hes : Check.ExprSupport q e) {v : Val} (hev : e.argValueOf? = some v)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, htest, hwid, hna, c, cd, k, cs, hcd, hfd, hk, hcd', hsc, rfl, rfl, rfl⟩ :=
    ReflectInputsAgree.accessor_setup hcons hagree hsingle hacc
  obtain ⟨hw, hrw, hR⟩ := hdecl c cd k cs hfd hcd hk
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  have hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev, planValues?]
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv', rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hnone := Check.checkExprAt_callDirect_callValues_none hc
        rw [hcv] at hnone
        cases hnone
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨gs0, hgs0⟩ := Option.isSome_iff_exists.mp hv'
    rcases Check.Guide.reflectChildren_eq_some hgs0 with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        have hc0 := hc
        obtain ⟨-, t, ds, vs, hhd, hcv', hvt, -⟩ := Check.checkExprAt_callDirectValues_vals hc
        rw [hcv] at hcv'
        cases hcv'
        unfold Check.head at hhd
        obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
        have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
          simp [DictEv.toValList, recordFields, fieldAt]
        rw [hvals] at hvt
        unfold Check.valsTel at hvt
        obtain ⟨n, a0, rest, bb, g', c', a', e', path'', hT, -, harg, -, hbind, heq⟩ :=
          CheckArguments.valsTel_one_args hvt
        have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
        have hlv : v.LocalsIn Γ := CheckArguments.arg_localsIn0 g' _ v bb harg
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_some, Bool.and_self, ↓reduceIte, ReflectArgPlan.headOf] at hos
        obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        unfold reflectTermOut? at ho1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho1
        have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
          rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
        have hme : ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth x) := by
          refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
              (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
          have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
            (fun _ => ⟨hxi, fun hb t ht =>
              Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
          exact ⟨hmt.1 rfl, hmt.2⟩
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombine_meaning (Ms := [(· = u.interpret ι ηΓ)]) (.cons hme .nil)
          (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) ?_ hcs
        intro xs' w hx' hfw
        obtain ⟨b, bty, res, v', -, rfl, hlen, hres, hv', rfl⟩ :=
          ReflectTermEnv.accessor?_some hacc (ReflectTermEnv.funCall?_accessor hsig hwid hfw)
        have hfin := Check.checkExprAt_callAccessorValue_math_termForm (cs := cs) (ts := ts) hr hD ha hhs hfd hsc hcd' hk hw hrw
          hna hR hts' hlen hctx hc0 hcv hcons hfs (Expr.argValueOf_termForm hev) (Check.source_argValue_support hes hev) hu hη hΦ
        simp only [accessorRef] at hv'
        cases hx' with
        | cons hx1 _ =>
        have hmo : b.interpret ι η = u.interpret ι ηΓ := by simpa using hx1
        exact reflectFieldValue?_accessor_combine hres (fun so hfix => by rw [hmo]; exact hfin.1 so hfix)
          (fun hun => by rw [hmo]; exact hfin.2 hun) hv'
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf
  · cases hf


section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 欄の参照の段

欄の参照の表の行（`E.accessorOf f`）、単一の構成子の条件、宣言の条件、入力の宣言の対応、構成子の表の条件は `Ok` から読む。 -/

/-- 欄の参照の段の入力の事実。 -/
structure AccessorFacts (cons : ConName → Option ConDecl) (B : ReflectBodyEnv) (Renv : ReflectEnv) (f : FunName)
    (r : FieldRef) (dn : DataName) (n : Nat) (fa : Ty) (q : Check.Input) (E : ReflectTermEnv) : Prop where
  hcons : cons = q.D.core.cons
  sound : CheckFormation.Input.Sound q.formation q.D.core
  agree : ReflectInputsAgree q B E Renv
  single : E.AccessorSingleCon cons
  acc : E.accessorOf f = some (r, dn, n, fa)
  decl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
    fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)

/-- 一つの引数の欄の参照の関数の呼出し。引数が値の引数を持てば値の腕（値の形を限らない版）、持たなければ評価する腕を取る。 -/
theorem Expr.MathInv.callAccessor1 {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {e : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hse, hoe⟩ := Expr.call1_arg hs ho
  have F := hfacts q E k.ok
  have hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms) :=
    Ty.SupportList.iff.mp (Check.ExprSupport.callFunName_inputs hs).1
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callAccessor1 k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts' k.ctx
      hev k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callAccessor1ValueAll k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts'
      k.ctx (fun c cd hcd => F.sound.fields c cd hcd) hse hev k.subst k.facts k.locals k.calls k.path

/-- 右辺が欄の参照の関数の名前のパイプ。 -/
theorem Expr.MathInv.pipeAccessor {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {l : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  have hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp hs.2.1
  exact Expr.MathMeaningAtIn.pipeAccessor k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts' k.ctx
    k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が引数の無い欄の参照の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallAccessor {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat}
    {fa : Ty} (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E) {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {l : Expr} {labels : List (Option String)} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  have hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms) :=
    Ty.SupportList.iff.mp (Check.ExprSupport.callFunName_inputs hs.2).1
  exact Expr.MathMeaningAtIn.pipeCallAccessor k.reading k.transport F.hcons F.agree F.single F.acc F.decl hts' k.ctx
    k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.2 k)

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 全体の一致の段

写しの断片の判定はパターンの位置（仮引数の位置 1）の引数の判定を省く（`Exprs.reflectOkExcept`）が、パターンの位置の引数は
パターンの定数（`reflectPrimArgsOk`）なので、写しの計画は定数の文字列の項に置き、写さない。写す引数はパターンの位置に無く、
断片の判定に通る。 -/

/-- 全体の一致の二つの引数の呼出しで、写しの断片の判定が通れば、写す（`.translate`）計画の引数は写しの断片の判定に通る。 -/
theorem matches_translate_reflectOk {Rf : ReflectEnv} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {positions : List Nat} {e1 e2 : Expr}
    (hpa : reflectPrimArgsOk "String.matches" positions [e1, e2] = true)
    (hok : Exprs.reflectOkExcept Rf 1 (.cons e1 (.cons e2 .nil)) positions = true) :
    (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]) = .translate →
      e1.reflectOk Rf false = true) ∧
    (ReflectArgPlan.headOf (reflectArgPlans (.primName "String.matches" ts' es xs) positions [e1, e2]).tail =
      .translate → e2.reflectOk Rf false = true) := by
  have hpos : positions = [0, 1] ∨ positions = [1, 0] := by
    have h1 := hpa
    unfold reflectPrimArgsOk at h1
    simp only [show ("String.matches" == "String.charactersIn") = false from rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true] at h1
    split at h1
    · rename_i o ho
      exact reflectArgsInOrder_two_positions ho
    · cases h1
  rcases hpos with rfl | rfl
  · have hp2 : e2.reflectPatternConstant?.isSome = true := by
      simpa [reflectPrimArgsOk, reflectArgsInOrder, List.range, List.range.loop, List.idxOf?, List.findIdx?,
        List.findIdx?.go] using hpa
    obtain ⟨str, hs⟩ := Option.isSome_iff_exists.mp hp2
    refine ⟨fun _ => by simpa [Exprs.reflectOkExcept] using hok, fun h => ?_⟩
    simp [reflectArgPlans, ReflectArgPlan.headOf, hs] at h
  · have hp1 : e1.reflectPatternConstant?.isSome = true := by
      simpa [reflectPrimArgsOk, reflectArgsInOrder, List.range, List.range.loop, List.idxOf?, List.findIdx?,
        List.findIdx?.go] using hpa
    obtain ⟨str, hs⟩ := Option.isSome_iff_exists.mp hp1
    refine ⟨fun h => ?_, fun _ => by simpa [Exprs.reflectOkExcept] using hok⟩
    simp [reflectArgPlans, ReflectArgPlan.headOf, hs] at h

/-- 全体の一致の呼出し。どちらかの引数が値の引数を持たなければ評価する腕、両方が持てば値の腕を取る。 -/
theorem Expr.MathInv.callMatches (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B)
    (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {e1 e2 : Expr}
    (ih1 : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e1) (ih2 : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e2) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.call (.primName "String.matches" ts' es xs) labels positions (.cons e1 (.cons e2 .nil))) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hok : reflectPrimArgsOk "String.matches" positions [e1, e2] = true ∧
      Exprs.reflectOkExcept Rf 1 (.cons e1 (.cons e2 .nil)) positions = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ⟨ho.1.2, by simpa using ho.2⟩
  obtain ⟨ht1, ht2⟩ := matches_translate_reflectOk (ts' := ts') (es := es) (xs := xs) hok.1 hok.2
  have hse : Check.ExprsSupport q (.cons e1 (.cons e2 .nil)) := hs.2
  have hs1 : Check.ExprSupport q e1 := hse.1
  have hs2 : Check.ExprSupport q e2 := hse.2.1
  cases hev1 : e1.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callMatchesDirect k.reading k.transport (hpa q E k.ok) (hstr q E k.ok) k.ctx hs
      (.inl hev1) k.subst k.facts k.locals k.calls k.path
      (fun _ hp => ih1 q Δ Γ Φ R .other E path ηΓ hs1 (ht1 hp) k)
      (fun _ hp => ih2 q Δ Γ Φ R .other E path ηΓ hs2 (ht2 hp) k)
  | some v1 =>
    cases hev2 : e2.argValueOf? with
    | none =>
      exact Expr.MathMeaningAtIn.callMatchesDirect k.reading k.transport (hpa q E k.ok) (hstr q E k.ok) k.ctx hs
        (.inr hev2) k.subst k.facts k.locals k.calls k.path
        (fun _ hp => ih1 q Δ Γ Φ R .other E path ηΓ hs1 (ht1 hp) k)
        (fun _ hp => ih2 q Δ Γ Φ R .other E path ηΓ hs2 (ht2 hp) k)
    | some v2 =>
      exact Expr.MathMeaningAtIn.callMatchesValues k.reading k.transport (hpa q E k.ok) hev1 hev2 k.subst k.facts
        k.locals k.calls k.path

/-- 右辺が全体の一致の呼出しのパイプ。写しの断片の判定が、引数の位置を `[1]`（パターンの位置）に決めるので、引数は
パターンの定数で、写す計画を持たない。 -/
theorem Expr.MathInv.pipeCallMatches (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B)
    (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {l : Expr} {labels : List (Option String)} {positions : List Nat} {e2 : Expr}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.pipe l (.call (.primName "String.matches" ts' es xs) labels positions (.cons e2 .nil))) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hok : reflectPrimArgsOk "String.matches" (0 :: positions) [l, e2] = true ∧ l.reflectOk Rf false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ⟨ho.1.1.2, ho.1.2⟩
  have hpos : positions = [1] := by
    have h1 := hok.1
    unfold reflectPrimArgsOk at h1
    simp only [show ("String.matches" == "String.charactersIn") = false from rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true] at h1
    split at h1
    · rename_i o ho
      rcases reflectArgsInOrder_two_positions ho with h | h
      · simpa using h
      · simp at h
    · cases h1
  subst hpos
  have hp2 : e2.reflectPatternConstant?.isSome = true := by
    simpa [reflectPrimArgsOk, reflectArgsInOrder, List.range, List.range.loop, List.idxOf?, List.findIdx?,
      List.findIdx?.go] using hok.1
  obtain ⟨str, hstr2⟩ := Option.isSome_iff_exists.mp hp2
  have hse : Check.ExprsSupport q (.cons e2 .nil) := hs.2.2
  exact Expr.MathMeaningAtIn.pipeCallMatches k.reading k.transport (hpa q E k.ok) (hstr q E k.ok) k.ctx hse.1
    k.subst k.facts (ihl q Δ Γ Φ R .other E path ηΓ hs.1 hok.2 k)
    (fun h => by simp [reflectArgPlans, ReflectArgPlan.headOf, hstr2] at h)

end

end Benitoite.Release.Refinement.Surface
