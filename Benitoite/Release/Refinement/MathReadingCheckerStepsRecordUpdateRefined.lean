import Benitoite.Release.Refinement.MathReadingCheckerStepsRecordUpdate
import Benitoite.Release.Refinement.MathReadingBodyStepsBlock

/-! # 検査器について抽象した数学の読みの段: 篩を持つ record の更新の事実と更新の段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、篩を持つ record の更新の事実と更新の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 篩を持つ record の更新（`E_RecordUpdateRefined`）の検査の意味: `E_RecordUpdate` と同じ形で、篩の述語は、更新した値の
変数を並べた構成子の値を自己に開いた述語の証明書から得る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdateRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ cd, q.D.cons c = some cd ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd hrd hcd
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨heqa, ⟨hlen, hn⟩, -, hbase, hty, hvt, -, hwf, -, hpf, hpos⟩ := hc
      refine ⟨cd, hcd, hbase, hty, fun fs os ι' η' xs hm hms hxs => ?_⟩
      have hsrc : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by simpa [Ty.Support] using hus
      have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
      have hpl : positions.length = os.length := by
        rw [hl]; exact (recordUpdatePositionsOkB_iff.mp hpos).2.2.2
      have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
      have hfsup := hsound.fields c cd hcd
      have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
        intro f hf
        have h1 := List.all_eq_true.mp hwf f hf
        exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
      -- 元の値と書いた欄の値を積んだ環境
      have hms1 : MathMeanings cons ι ηΓ ((Ty.data cd.data us :: hh.tys 0).map (·.subst ts []))
          (some (.dataValue c fs) :: os) := .cons hm hms
      have hη1 := ObservationEnvModel.MathCtxSubst.bindParams hη hms1
      have hlen1 : (some (Observation.dataValue c fs) :: os).length = (hh.tys 0).length + 1 := by simp [hl]
      have hδ' : CheckPatterns.altsTy q.formation q.D.core
          [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data us).shiftV (some (Observation.dataValue c fs) :: os).length 0) = some δ := by
        rw [hlen1]; exact hδ
      have hδm := Check.recordUpdate_keptMeanings_shift hcons hsound hcd hus hη.1 _ hδ' hm
      have hη2 := ObservationEnvModel.MathCtxSubst.bindParams hη1 hδm
      have hkl : (recordKeptFields n positions fs).length = δ.length := hδm.length_eq.trans (by simp)
      have hΦ1 := liftMany_interpret_bindArgs hΦ (some (.dataValue c fs) :: os)
      rw [hlen1] at hΦ1
      have hΦ2 := liftMany_interpret_bindArgs hΦ1 (recordKeptFields n positions fs)
      rw [hkl] at hΦ2
      have hδs : ∀ b ∈ δ, b.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hsound
          ((Ty.support_shiftV_iff _ _ _ _).mpr hsrc) hδ)
      have hctx2 := CheckFormation.CtxSupport.bindParams
        (CheckFormation.CtxSupport.bindParams hctx (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hsrc
          · exact htys b hb)) hδs
      have hsh : Ty.SupportList (· ∈ q.formation.atoms)
          (shiftTs ((hh.tys 0).length + 1 + δ.length) us) := Check.types_support_shift hus _
      have hfs : ∀ f ∈ cd.args.map
          (CheckFormation.substTy q.formation (shiftTs ((hh.tys 0).length + 1 + δ.length) us) []),
          f.Support (· ∈ q.formation.atoms) := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
      have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
        unfold Check.Hints.args
        cases h0 : hh.arguments[0]? with
        | none => simp [CheckArguments.ElemGuidesSupport]
        | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
      unfold CheckOpen.valsTys at hvt
      rw [recordUpdateValues_boundVars, recordUpdatePattern_binders c n positions fs] at hvt hpf
      have hm2 := CheckOpenArguments.valsTys_vars_math_self_open (cons := cons) (ts := ts) hr hD hctx2 hη2 hΦ2 _ _ _ _
        hfs hga hvt
      have hslots : interpretSlots ι
          ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs (recordKeptFields n positions fs))
          (Val.toTermSlots ((recordUpdateIndices n positions (hh.tys 0).length
            (recordKeptFields n positions fs).length).map Val.var)) = interpretSlots ι' η' xs := by
        rw [interpretSlots_toTermSlots_vars, ← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs]
      rw [hr] at hpf
      have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη2 hΦ2
      rw [Pred.interpret_open, ObservationEnvModel.bindArgs_bindArgs_eq_append,
        show (hh.tys 0).length + 1 + δ.length =
          ((some (Observation.dataValue c fs) :: os) ++ recordKeptFields n positions fs).length by
            simp [hl, hkl]; omega,
        Pred.interpret_liftRef_bindArgs, ← ObservationEnvModel.bindArgs_bindArgs_eq_append] at hgoal
      simp only [Term.interpret] at hgoal
      rw [hslots] at hgoal
      rw [← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs, List.map_map] at hm2
      have hsh' : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (os.length + 1 + δ.length) us) :=
        Check.types_support_shift hus _
      have hX : ∀ i, ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs
          (recordKeptFields n positions fs)) (shiftIndex (os.length + 1 + δ.length) 0 i) = ηΓ i := by
        intro i
        rw [show os.length + 1 + δ.length =
          (some (Observation.dataValue c fs) :: os).length + (recordKeptFields n positions fs).length by
            simp [hkl]]
        exact ObservationEnvModel.bindArgs_bindArgs_shift_zero _ _ _ i
      have hm3 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
          (interpretSlots ι' η' xs) := by
        refine MathMeanings.map_imp cd.args hm2 (fun f hf o hmo => ?_)
        have hfS := Ty.SupportList.iff.mp hfsup f hf
        simp only [Function.comp] at hmo
        rw [CheckFormation.substTy_eq hfS hsh' (by simp), subst_shiftTs_eq_shiftV (hw f hf),
          Ty.subst_shiftV_closed hη.1] at hmo
        have hmo' := hmo.unshiftV hX rfl
        rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
      have hrs : (Ty.refined (.data cd.data us) (rd.refinement c)).Support (· ∈ q.formation.atoms) := by
        simpa [Ty.Support] using hus
      have hdat : a = .refined (.data cd.data us) (rd.refinement c) :=
        ((CheckCompare.rawTyEq_spec hrs ha).mp heqa).symm
      have hbasem : MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
        rw [Ty.subst_data_map]
        exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm3
      rw [hdat]
      refine MathMeaning.subst_refined_iff.mpr ⟨hbasem, (Pred.interpret_conjuncts _ _).mp ?_⟩
      simpa only [Term.interpret] using hgoal
    · simp at hc
  · simp at hc

/-- record の更新の検査（`E_RecordUpdate`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである（網羅の判定）（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdate_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd0 hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

/-- record の更新の検査（`E_RecordUpdateRefined`）が通れば、更新する構成子の data の宣言の構成子はその構成子だけである（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdateRefined_singleCon {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gb ga : Check.Guide} {cd : ConDecl} (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true) (hcd : q.D.cons c = some cd) :
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd0 hrd hcd0
    rw [hcd] at hcd0
    cases hcd0
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨-, -, -, -, -, -, -, -, hex, -, -⟩ := hc
      exact CheckPatterns.exhaustiveWithView_singleCon hsound.ctors hex
    · cases hc
  · cases hc

end

/-- record の更新の数学の読みの事実と網羅の判定。 -/
structure ReflectChecker.MathUpdateSpec (K : ReflectChecker) : Prop where
  recordUpdate : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    ∃ cd, q.D.cons c = some cd ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  recordUpdateRefined : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (_ : q.reading = .math) (_ : DataTransport cons ι q.D.core) (_ : cons = q.D.core.cons)
    (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : CheckFormation.CtxSupport q.formation.atoms Γ) (_ : hh.Support q.formation.atoms)
    (_ : Ty.SupportList (· ∈ q.formation.atoms) us) (_ : a.Support (· ∈ q.formation.atoms))
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (_ : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (_ : ∀ x ∈ Φ, x.interpret ι ηΓ = true),
    ∃ cd, q.D.cons c = some cd ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')
  recordUpdate_singleCon : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat}
    {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    {cd : ConDecl} (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true) (_ : q.D.cons c = some cd),
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c
  recordUpdateRefined_singleCon : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gb ga : Check.Guide} {cd : ConDecl} (_ : CheckFormation.Input.Sound q.formation q.D.core)
    (_ : K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdateRefined hh [gb, ga]) = true) (_ : q.D.cons c = some cd),
    ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c

/-- 閉じた経路の検査器は、record の更新の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathUpdateSpec : Check.reflectChecker.MathUpdateSpec where
  recordUpdate := @Check.checkExprAt_recordUpdate_math
  recordUpdateRefined := @Check.checkExprAt_recordUpdateRefined_math
  recordUpdate_singleCon := @Check.checkExprAt_recordUpdate_singleCon
  recordUpdateRefined_singleCon := @Check.checkExprAt_recordUpdateRefined_singleCon

/-- 開いた経路の検査器は、record の更新の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathUpdateSpec : CheckOpen.reflectChecker.MathUpdateSpec where
  recordUpdate := @CheckOpen.checkExprAt_recordUpdate_math
  recordUpdateRefined := @CheckOpen.checkExprAt_recordUpdateRefined_math
  recordUpdate_singleCon := @CheckOpen.checkExprAt_recordUpdate_singleCon
  recordUpdateRefined_singleCon := @CheckOpen.checkExprAt_recordUpdateRefined_singleCon

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- record の更新（`r with { x = e }` の形。`E_RecordUpdate`・`E_RecordUpdateRefined`）: 元の値と書いた欄の式の言明から、
record の更新の式の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`hU.recordUpdate (p := p)`・`hU.recordUpdateRefined (p := p)`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.recordUpdate {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hU : K.MathUpdateSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtInK K Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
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
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean⟩ : ∃ cd, q.D.cons c = some cd ∧
        K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
      rcases hr' with rfl | rfl
      · exact hU.recordUpdate (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
      · exact hU.recordUpdateRefined (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning hag hcd' hb (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

set_option maxHeartbeats 4000000 in
/-- record の更新の言明（構成子の一意を写しの環境に求めない形）: 元の値の data の型の構成子が一つであることは、検査の網羅の判定
（`hU.recordUpdate_singleCon (p := p)`）から得る。ほかは `Expr.MathMeaningAtInK.recordUpdate` と同じく、元の値と書いた欄の式の言明から、
record の更新の式の言明を得る。写しの値は、書いた位置を書いた欄の値の項に、書かない位置を元の値の欄の読みにした構成子の
値の項であり（`ReflectTermEnv.recordUpdate?_meaning`）、その解釈は検査の型の意味を満たす
（`hU.recordUpdate (p := p)`・`hU.recordUpdateRefined (p := p)`）（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.recordUpdateCon {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hU : K.MathUpdateSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat}
    {base : Expr} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hag : E.RecordUpdateConAgree cons)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.recordUpdate c us n positions base args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihb : Expr.MathMeaningAtInK K Obs cons ι ts η Q B base q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.recordUpdate c us n positions base args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_recordUpdate B _ _ _ _ _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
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
    obtain ⟨gb, ga, rfl⟩ : ∃ gb ga, gs = [gb, ga] := by
      match gs, hl with
      | [gb, ga], _ => exact ⟨gb, ga, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcov : Expr.reflectCoveredWith q base gb = true ∧ Exprs.reflectCoveredWith q args ga = true := by
      rcases hr' with rfl | rfl <;>
        simpa only [Expr.reflectCoveredWith, Bool.and_eq_true] using hcvr
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgb : gb.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨cd, hcd, hcb, hty, hmean, huniq⟩ : ∃ cd, q.D.cons c = some cd ∧
        K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path' 0) base (Ty.data cd.data us) ε gb = true ∧
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 1) args (hh.tys 0) ε ga = true ∧
        (∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
          MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
          MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
          interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
          MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')) ∧
        ∀ c' cd', q.D.cons c' = some cd' → cd'.data = cd.data → c' = c := by
      rcases hr' with rfl | rfl
      · obtain ⟨cd, h1, h2, h3, h4⟩ := hU.recordUpdate (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
        exact ⟨cd, h1, h2, h3, h4, hU.recordUpdate_singleCon (p := p) hsound hc h1⟩
      · obtain ⟨cd, h1, h2, h3, h4⟩ := hU.recordUpdateRefined (p := p) hr hD hcons hsound hctx hhs hus ha hc
          hη hΦ
        exact ⟨cd, h1, h2, h3, h4, hU.recordUpdateRefined_singleCon (p := p) hsound hc h1⟩
    have hcd' : cons c = some cd := by rw [hcons]; exact hcd
    have hdts : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by
      simp only [Ty.Support]
      exact hus
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hob hos
    have hmb := ihb (Check.child path' 0) gb (Ty.data cd.data us) ε ob hdts hgb hcb hob
      (hObs.of_sub fun _ hm => List.mem_append_left _ hm) hcov.1
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_sub fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hm⟩))
      hcov.2
    refine reflectCombine_meaning
      (Ms := MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ::
        (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hmb (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      · exact ReflectTermEnv.recordUpdate?_callsAll (hx b (by simp)) (fun x hx' => hx x (by simp [hx'])) hb
    · intro xs w hx hb
      rcases xs with _ | ⟨b, xs⟩
      · cases hb
      cases hx with
      | cons hb0 hxs =>
      obtain ⟨hnb, fs, hfs, slots, hw, hsl⟩ := ReflectTermEnv.recordUpdate?_meaning_at (ReflectTermEnv.RecordUpdateConAgree.at hag hcons huniq hcd') hcd' hb
        (by exact hb0)
      have hms := MathMeanings.of_forall₂ hxs
      rw [hfs] at hb0
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) hnb⟩
      rw [hw, Option.bind_some]
      exact hmean fs _ ι η slots hb0 hms hsl

end

/-- 空の腕の列: 写しの場合の列は空で、網羅の証拠の選択肢も無い（検査器の版）。 -/
theorem Arms.MathMeaningAtInK.nil {K : ReflectChecker} {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel} :
    Arms.MathMeaningAtInK K Obs cons ι ts η Q B .nil q rows Δ C Γ Φ R p E path s ηΓ := by
  intro path' g sr b ε excl o _ _ _ _ ho _ _ _ _ _
  simp only [Arms.reflectCases?] at ho
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨fun c hc => by simp at hc, fun _ ⟨pat, hp, _⟩ => ?_, fun c hc => by simp at hc⟩
  simp [Arms.reflectPlainPatterns] at hp

end Benitoite.Release.Refinement.Surface
