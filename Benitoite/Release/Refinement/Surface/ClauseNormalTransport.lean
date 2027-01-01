import Benitoite.Release.Refinement.Surface.NormalContext
import Benitoite.Release.Refinement.TypeShiftContracts
import Benitoite.Release.Refinement.CaptureRegularity

/-! # 節の具体化で生じる戻り値の契約の正規形の差 -/
namespace Benitoite.Release.Refinement.Surface.ClauseNormalTransport
noncomputable section

/-- 戻り値の契約は、正規形が等しく、対象側の注釈が形成されている。 -/
structure ReturnEq (P : Refinement.Program) (C : TypeCtx) (Γ : Ctx) (R S : Option Ty) : Prop where
  normal : R.map Ty.norm = S.map Ty.norm
  annotation : ∀ a, S = some a → Ty.Annotation P C Γ a

private theorem annotation_many {P C Γ a} (ha : Ty.Annotation P C Γ a) (ps : List Ty) :
    Ty.Annotation P C (Γ.extendMany ps) (a.shiftV ps.length 0) := by
  induction ps generalizing Γ a with
  | nil => simpa only [Ctx.extendMany,List.length_nil,Ty.shiftV_zero] using ha
  | cons x ps ih =>
    have hh := ih ((ShiftMap.outerValue Γ (some (x.shiftV 1 0))).annotation ha)
    simpa only [Ctx.extendMany,Ctx.extend,List.length_cons,Ty.shiftV_add,Nat.add_comm 1] using hh

theorem ReturnEq.shift {P C Γ Δ R S k} (h : ReturnEq P C Γ R S)
    (hm : ShiftMap k 0 Γ Δ) :
    ReturnEq P C Δ (R.map (Ty.shiftV k 0)) (S.map (Ty.shiftV k 0)) := by
  constructor
  · simpa only [Option.map_map,Function.comp_def,Ty.norm_shiftV] using congrArg (Option.map (Ty.shiftV k 0)) h.normal
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact hm.annotation (h.annotation b hb)

theorem ReturnEq.poly {P C Γ R S} (h : ReturnEq P C Γ R S)
    (extra : TypeCtx) (ps : List Ty) (tail : Option Ty) :
    ReturnEq P (extra ++ C) (tail :: (((Γ.shiftE extra.length).extendMany ps).map (Option.map (Ty.shiftV 1 0))))
      (R.map (fun r => (shiftTypes extra.length 0 r).shiftV (ps.length+1) 0))
      (S.map (fun r => (shiftTypes extra.length 0 r).shiftV (ps.length+1) 0)) := by
  constructor
  · simpa only [Option.map_map,Function.comp_def,Ty.norm_shiftV,Ty.norm_shiftTypes] using
      congrArg (Option.map (fun r => (shiftTypes extra.length 0 r).shiftV (ps.length+1) 0)) h.normal
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
    have h0 := (TypeCtxMap.shiftEAt Γ extra.length 0).annotation
      (C' := extra ++ C) (by simp [Nat.add_comm]) (h.annotation b hb)
      (by simpa only [shiftIndex_add] using TypeParamRenaming.prefix C extra)
    have h1 := annotation_many h0 ps
    have h2 := (ShiftMap.outerValue ((Γ.shiftE extra.length).extendMany ps) tail).annotation h1
    simpa only [Ty.shiftV_add,Nat.add_comm] using h2

/-- 節の型・値の束縛の下へ、外側の注釈を移す。 -/
theorem annotation_clause {P C Γ a} (ha : Ty.Annotation P C Γ a)
    (sg : OpSig) (t : Ty) (e : Eff) :
    Ty.Annotation P (sg.tparams ++ C) (sg.context Γ t e)
      ((shiftTypes sg.tparams.length 0 a).shiftV (sg.params.length+1) 0) := by
  have hr : ReturnEq P C Γ (some a) (some a) := ⟨rfl, by intro b hb; cases hb; exact ha⟩
  have hh := (hr.poly sg.tparams sg.params (some ((sg.continuation t e).shiftV 1 0))).annotation
    ((shiftTypes sg.tparams.length 0 a).shiftV (sg.params.length+1) 0) rfl
  simpa only [OpSig.context,Ctx.extend] using hh

/-- 節の下でも、外側の効果の注釈を同じ型・値の移しで読む。 -/
theorem row_annotation_clause {P C Γ e} (ha : RowAnnotations P C Γ [e])
    (sg : OpSig) (t : Ty) (f : Eff) :
    RowAnnotations P (sg.tparams ++ C) (sg.context Γ t f)
      [((shiftRowsTypes sg.tparams.length 0 e).shiftV (sg.params.length+1) 0)] := by
  intro e' he
  simp only [List.mem_singleton] at he
  subst e'
  simpa only [shiftTypes,Ty.shiftV,shiftTypesList,shiftVTys] using
    annotation_clause (ha e (by simp)) sg t f

/-- 実行時の継続セルを持たないストア。表層の脱糖は空ストアを使う。 -/
def NoCont (Ψ : StoreTy) : Prop := ∀ l b t e R, Ψ l ≠ some (.cont b t e R)

private theorem NoCont.hide {Ψ} (h : NoCont Ψ) : NoCont (hideBuilders Ψ) := by
  intro l b t e R he
  unfold hideBuilders at he
  cases hv : Ψ l with
  | none => simp [hv] at he
  | some s => cases s <;> simp_all [NoCont]

mutual
  theorem comp_return {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) (hs : NoCont Ψ) {S}
      (hr : ReturnEq P C Γ R S) : HasTypeCQ P B Ψ Q C Γ Φ S m a e L := by
    match h with
    | .C_BuilderLet ha hk hb hd => exact .C_BuilderLet ha hk (comp_return hb hs (hr.shift (ShiftMap.outerNone Γ))) hd
    | .C_BuilderOp ha hk hl hv => exact .C_BuilderOp ha hk hl hv
    | .C_Return hv => exact .C_Return hv
    | .C_Let (a := a0) hm hn hd =>
      exact .C_Let (comp_return hm hs hr)
        (comp_return hn hs (hr.shift (ShiftMap.outerValue Γ (some (a0.shiftV 1 0))))) hd
    | .C_App hf hv => exact .C_App hf hv
    | .C_DependentApp hf hv => exact .C_DependentApp hf hv
    | .C_If hv ho hm hn => exact .C_If hv ho (comp_return hm hs hr) (comp_return hn hs hr)
    | .C_Match hv ho ha hd he => exact .C_Match hv ho (arms_return ha hs hr) hd he
    | .C_Lazy hb ha => exact .C_Lazy hb ha
    | .C_Escape (r := r) hv ha =>
      cases hS : S with
      | none => have hx := hr.normal; simp [hS] at hx
      | some s =>
        have hn : r.norm = s.norm := by simpa only [Option.map_some,Option.some.injEq,hS] using hr.normal
        have ht := hr.annotation s hS
        exact .C_Escape (.V_Sub₀ hv (.convert hn) ht.wf ht.sorted ht.declared) ha
    | .C_Use hv hr0 hb he => exact .C_Use hv hr0 (comp_return hb hs hr) he
    | .C_Handle hb he hc => exact .C_Handle (comp_return hb hs hr) he (clauses_return hc hs hr)
    | .C_Handle_Fail hb he hn hc => exact .C_Handle_Fail (comp_return hb hs hr) he hn (failure_return hc hs hr)
    | .C_Resume hl hv hd => exact .C_Resume hl hv hd
    | .C_ResumeL hl hv hd => exact False.elim (hs _ _ _ _ _ hl)
    | .C_ResumeNorm hl hv hd => exact .C_ResumeNorm hl hv hd
    | .C_ResumeLNorm hl hn hv hd => exact False.elim (hs _ _ _ _ _ hl)
    | .C_Normal hb => exact .C_Normal (comp_return hb hs hr)
    | .C_Meth hd hc hm hn hsat hi hrows hargs hv ha hk => exact .C_Meth hd hc hm hn hsat hi hrows hargs hv ha hk
    | .C_MethR hd hc hm hn hsat hi hrows hargs hv ha hk => exact .C_MethR hd hc hm hn hsat hi hrows hargs hv ha hk
    | .C_External hd he hi hv => exact .C_External hd he hi hv
    | .C_IssuePathBases h0 h1 h2 h3 h4 h5 h6 h7 => exact .C_IssuePathBases h0 h1 h2 h3 h4 h5 h6 h7
    | .C_CheckAt ha => exact .C_CheckAt ha
    | .C_Sub hb hl hc hw hsort hd hvs hdc htv => exact .C_Sub (comp_return hb hs hr) hl hc hw hsort hd hvs hdc htv
    | .C_Eff hb he => exact .C_Eff (comp_return hb hs hr) he
  termination_by structural h

  theorem arms_return {P B Ψ Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L) (hs : NoCont Ψ) {S}
      (hr : ReturnEq P C Γ R S) : HasTypeArmsQ P B Ψ Q C Γ Φ S obs arms a b e L := by
    match h with
    | .nil ha => exact .nil ha
    | .plain (δ := δ) h0 h1 h2 h3 hb ht =>
      exact .plain h0 h1 h2 h3
        (comp_return hb hs (hr.shift (ShiftMap.outer Γ δ))) (arms_return ht hs hr)
    | .guarded (δ := δ) h0 h1 h2 h3 h4 hg hb ht =>
      exact .guarded h0 h1 h2 h3 h4 hg
        (comp_return hb hs (hr.shift (ShiftMap.outer Γ δ))) (arms_return ht hs hr)
  termination_by structural h

  theorem clauses_return {P B Ψ Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L) (hs : NoCont Ψ) {S}
      (hr : ReturnEq P C Γ R S) : HasTypeClausesQ P B Ψ Q C Γ Φ S eb cs t e L := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) h0 h1 h2 h3 hw hb ht =>
      exact .cons h0 h1 h2 h3 hw
        (comp_return hb hs.hide (by simpa only [OpSig.context,Ctx.extend] using hr.poly sg.tparams sg.params (some ((sg.continuation t e).shiftV 1 0))))
        (clauses_return ht hs hr)
    | .consRanges (od := od) hd hl hn hc hk hw hb ht =>
      exact .consRanges hd hl hn hc hk hw (fun us hu =>
        comp_return (hb us hu) hs.hide (by
          simpa only [OpSig.context,Ctx.extend] using hr.poly _ _ (some (((od.sigR us).continuation t e).shiftV 1 0))))
        (clauses_return ht hs hr)
  termination_by structural h

  theorem failure_return {P B Ψ Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L) (hs : NoCont Ψ) {S}
      (hr : ReturnEq P C Γ R S) : HasFailureClause P B Ψ Q C Γ Φ E S cs t e L := by
    match h with
    | .one hE ht he hb =>
      exact .one hE ht he (comp_return hb hs.hide (by
        simpa only [failureContext,Ctx.extendNone,Ctx.extend,TypeCtx.valueParam,List.length_cons,List.length_nil,List.cons_append,List.nil_append,Ctx.extendMany,Nat.zero_add,Nat.add_zero] using
          hr.poly [TypeCtx.valueParam] [shiftTypes 1 0 E] none))
  termination_by structural h
end

/-- 整形式な型の非通常値は、生の継続型の形を持つ。 -/
theorem context_shape_of_wf {nr nt nv : Nat} {Γ : Ctx}
    (hw : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.WF nr nt nv) :
    ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a := by
  classical
  intro i a hi
  by_cases hc : ∃ b t e, a = .cont b t e
  · exact Or.inr (Or.inl hc)
  · exact Or.inl (Ty.WF.ordinary_of_not_cont (hw i a hi) (by
      intro b t e he
      exact hc ⟨b,t,e,he⟩))

/-- 空ストアに実行時の継続セルは無い。 -/
theorem NoCont.empty : NoCont StoreTy.empty := by
  intro l b t e R h
  cases h

/-- 正規形の等しい戻り値の契約・結果型・効果を、元の注釈で読む。 -/
theorem comp_result {P B Ψ Q C Γ Φ R S m a b e f L}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) (hs : NoCont Ψ)
    (hr : ReturnEq P C Γ R S) (ha : a.norm = b.norm) (he : e.norm = f.norm)
    (hb : Ty.Annotation P C Γ b) :
    HasTypeCQ P B Ψ Q C Γ Φ S m b f L := by
  apply HasTypeCQ.C_Sub₀ (comp_return h hs hr) (.convert ha) ?_ hb.wf hb.sorted hb.declared
  apply Eff.covers_norm_left.mp
  apply Eff.covers_norm_right.mp
  rw [he]
  exact .refl _ _ _

end
end Benitoite.Release.Refinement.Surface.ClauseNormalTransport
