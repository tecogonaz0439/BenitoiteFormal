import Benitoite.Release.Refinement.SubstTyping
import Benitoite.Release.Refinement.TelTyping
import Benitoite.Release.Refinement.LocalResolveLemmas

/-! # 閉包の値を開くことと捕捉の条件

値を開く `openValue`、捕捉の条件から代入の条件・条件・移送・整形式を作る補題、閉包の型の注釈を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

def openValue (v : Val) : Nat → Val
  | 0 => v
  | i+1 => .var i

theorem valEnv_openValue (v : Val) : valEnv (openValue v) = Tel.argumentsEnv v := by
  change SubstEnv.mk _ _ _ _ = SubstEnv.mk _ _ _ _
  congr 1

theorem Ty.openValue_shift (a : Ty) (v : Val) :
    substTyValues (openValue v) (a.shiftV 1 0) = a.norm := by
  simp only [substTyValues, Ty.bind, Ty.shiftV_eq_renameTy, renameTy_eq_rawSubstV]
  change (Ty.rawBind (SubstEnv.mk Ty.tvar [] [] (valEnv (openValue v)).values) _).norm = _
  rw [←Ty.rawSubstV_eq_rawBind, Ty.rawSubstV_comp]
  have he : (fun i => (some (Term.var (shiftIndex 1 0 i))).bind (termBind? (valEnv (openValue v)).values)) =
      (fun i => some (Term.var i)) := by
    funext i
    simp [shiftIndex, termBind?, valEnv, openValue, Val.toTerm?]
  rw [he]
  have hid := renameTy_eq_rawSubstV id a
  simp only [id_eq,renameTy_id] at hid
  rw [←hid]

theorem Pred.openValue_lift (p : Pred) (v : Val) :
    predBind (valEnv (openValue v)).values p.lift = p := by
  simp only [Pred.lift, predBind_comp]
  have he : (fun i => (some (Term.var (i+1))).bind (termBind? (valEnv (openValue v)).values)) =
      (fun i => some (Term.var i)) := by
    funext i; rfl
  rw [he, predBind_id]

theorem HasTypeVQ.notContCore {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hw : Ctx.WF 0 C.length Γ) : a.NotContCore := by
  match h with
  | .V_Var hi ho => exact Ty.notContCore_of_wf_ordinary (hw _ _ hi) ho
  | .V_Normal hv => exact (Ty.notContCore_norm _).mpr (hv.notContCore hw)
  | .V_Sub hv hl _ _ _ _ _ => exact hl.notContCore.mp (hv.notContCore hw)
  | .V_Refine hv .. => exact hv.notContCore hw
  | .V_AtError hs => rw [hs.errorType_eq]; simp [Ty.NotContCore,Ty.core,atErrorType]
  | .V_Const (c := c) _ => cases c <;> simp [Ty.NotContCore,Ty.core,Const.type]
  | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. |
    .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. |
    .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_Map .. | .V_Set .. |
    .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. |
    .V_Super .. | .V_List .. => simp [Ty.NotContCore,Ty.core]

theorem SubstOk.openValue {P B Ψ Q C Γ Φ v a R}
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v a) (ha : Ty.Annotation P C Γ a)
    (hΓ : Ctx.WF 0 C.length Γ) :
    SubstOk P B Ψ Q C (Γ.extend a) (Φ.map Pred.lift) Γ Φ R (openValue v) := by
  intro i b hi
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
    cases hi
    refine .ordinary ((Ty.ordinary_shiftV _ _ _).mpr (hv.notContCore hΓ).ordinary) ?_
    rw [Ty.openValue_shift]
    exact hv.V_Normal
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hi
    cases x with
    | none => cases he
    | some t =>
      cases he
      by_cases ho : t.Ordinary
      · refine .ordinary ((Ty.ordinary_shiftV _ _ _).mpr ho) ?_
        rw [Ty.openValue_shift]
        exact (HasTypeVQ.V_Var (P := P) (B := B) (Ψ := Ψ) (Q := Q) (C := C) (Φ := Φ) hx ho).V_Normal
      · have hc : ∃ b r e, t = .cont b r e := by
          apply Classical.byContradiction
          intro hn
          exact ho (Ty.WF.ordinary_of_not_cont (hΓ _ _ hx)
            (fun b r e he => hn ⟨b,r,e,he⟩))
        obtain ⟨b,r,e,rfl⟩ := hc
        exact .contVar rfl rfl ⟨b,r,e,hx,(Ty.openValue_shift _ v).symm⟩

theorem SubstOk.annotation {P B Ψ Q C Γ Φ Δ Ξ R ν a}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R ν) (ha : Ty.Annotation P C Γ a) :
    Ty.Annotation P C Δ (substTyValues ν a) := by
  refine ⟨h.wf ha.wf ha.sorted, ?_, ha.declared.bind_values h.declaration⟩
  simpa only [substTyValues, valEnv_valuesOnly] using
    Ty.sorted_bind_values ha.sorted (valEnv ν).values h.images.values h.images.references

theorem SubstOk.telAnnotation {P B Ψ Q C Γ Φ Δ Ξ R ν t}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R ν)
    (ha : Ty.Annotation P C Γ (.dependentFn t)) :
    Ty.Annotation P C Δ (.dependentFn (Tel.bind (valEnv ν) t)) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Ty.WF, valEnv_valuesOnly] using
      Tel.wf_bind_values (t := t) ha.wf ha.sorted.references (valEnv ν).values h.images.imageWF
  · simpa only [Ty.Sorted, valEnv_valuesOnly] using
      Tel.sorted_bind_values (t := t) ha.sorted (valEnv ν).values h.images.values h.images.references
  · simpa only [Ty.Declared, valEnv_valuesOnly] using
      Tel.Declared.bind_values (t := t) ha.declared h.declaration

theorem HasTypeTelArgsQ.of_arguments {P B Ψ Q C Γ Φ vs t as a e}
    (hargs : Tel.arguments t vs = some (as,a,e))
    (hvs : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (ht : Ty.Annotation P C Γ (.dependentFn t)) (hΓ : Ctx.WF 0 C.length Γ)
    (hn : t.Normal) :
    HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e := by
  induction vs generalizing t as a e with
  | nil =>
    cases t with
    | param n x rest => simp [Tel.arguments] at hargs
    | done r eff =>
      simp only [Tel.arguments, Option.some.injEq, Prod.mk.injEq] at hargs
      obtain ⟨rfl,rfl,rfl⟩ := hargs
      obtain ⟨hnr,hne⟩ := Tel.done.inj hn
      rw [hnr, hne]
      exact .done ht
  | cons v vs ih =>
    cases t with
    | done r eff => simp [Tel.arguments] at hargs
    | param n x rest =>
      simp only [Tel.arguments] at hargs
      obtain ⟨⟨as',r',e'⟩,hr,he⟩ := Option.map_eq_some_iff.mp hargs
      cases he
      cases hvs with
      | cons hv hs =>
        have hx : Ty.Annotation P C Γ x := ⟨ht.wf.1, ht.sorted.1, ht.declared.1⟩
        have hv' : HasTypeVQ P B Ψ Q C Γ Φ v x := by
          have hnx : x.norm = x := (Tel.param.inj hn).2.1
          rw [hnx] at hv
          exact hv
        have hs0 : SubstOk P B Ψ Q C (Γ.extend x) (Φ.map Pred.lift) Γ Φ none (openValue v) :=
          SubstOk.openValue hv' hx hΓ
        have hb : Ty.Annotation P C (Γ.extend x) (.dependentFn rest) := ⟨by simpa [Ctx.extend,Ty.WF] using ht.wf.2,ht.sorted.2,ht.declared.2⟩
        have hb' := hs0.telAnnotation hb
        rw [valEnv_openValue] at hb'
        exact .param hx hv' (ih hr hs hb' (Tel.norm_idem _))

theorem CaptureOk.substOk {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) :
    SubstOk P B Ψ Qempty [] Γ Φ [] [] R cap.env := by
  cases h with
  | mk _ _ _ _ _ _ hi _ => exact hi

theorem CaptureOk.conditions {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) :
    ∀ p ∈ Γ.facts ++ Φ, Ctx.Derives P B Ψ Qempty [] [] [] (predBind (valEnv cap.env).values p) := by
  cases h with
  | mk _ _ _ _ _ _ _ hf hvs hdc => exact fun p hp => ⟨_, ⟨hvs, hdc⟩, hf p hp⟩

/-- 捕捉の像の構文の条件（事実は `CaptureOk.facts_scoped` で別に受ける）。 -/
theorem CaptureOk.core {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) :
    TransportCore (valEnv cap.env) Γ Φ [] [] :=
  h.substOk.images.core

/-- 捕捉の事実の像は、捕捉が正当化した主張の列の範囲で導く。 -/
theorem CaptureOk.facts_scoped {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) :
    ∃ vs, VClaims.Justified P B [] [] [] vs ∧
      ∀ p ∈ Γ.facts ++ Φ, Entails P.logic (Ctx.scope P [] vs).closedPart [] [] (predBind (valEnv cap.env).values p) := by
  cases h with
  | mk _ _ _ _ _ _ _ hf hvs hdc => exact ⟨_, ⟨hvs, hdc⟩, hf⟩

theorem Tel.bind_values_of_wf_zero {nr nt t} (hw : Tel.WF nr nt 0 t) (ν : Nat → Val) :
    Tel.bind (valEnv ν) t = Tel.norm t := by
  simp only [Tel.bind,valEnv,←Tel.rawSubstV_eq_rawBind,Tel.rawSubstV_of_wf_zero hw]

theorem Capture.closeTel_instantiate (cap : Capture) (t : Tel) (vs : List Val) :
    Tel.instantiate (cap.closeTel t) (Val.substList cap.env vs) =
      (Tel.instantiate t vs).map (fun (a,e) => (cap.closeTy a,cap.closeEff e)) :=
  Tel.instantiate_subst t vs cap.env LocalRef.bound

theorem Tel.SameInputs.refl (t : Tel) : t.SameInputs t := by
  cases t with
  | done => trivial
  | param n a t => exact ⟨rfl,rfl,Tel.SameInputs.refl t⟩

theorem Tel.SameInputs.bind {t u} (h : t.SameInputs u) (θ : SubstEnv) :
    (Tel.bind θ t).SameInputs (Tel.bind θ u) := by
  cases t with
  | done r e => cases u <;> simp_all [Tel.SameInputs,Tel.bind_done]
  | param n a rest =>
    cases u with
    | done => cases h
    | param m b tail =>
      obtain ⟨rfl,rfl,hh⟩ := h
      simp only [Tel.bind_param,Tel.SameInputs]
      exact ⟨trivial,trivial,Tel.SameInputs.bind hh θ.up⟩

theorem Tel.SameInputs.toTel (ns : List String) (ps : List Ty) (r s : Ty) (e f : Eff) :
    (Ty.toTel ns ps r e).SameInputs (Ty.toTel ns ps s f) := by
  induction ns generalizing ps r s e f with
  | nil => cases ps <;> trivial
  | cons n ns ih =>
    cases ps with
    | nil => trivial
    | cons a ps => exact ⟨rfl,rfl,ih _ _ _ _ _⟩

theorem bindParams_cons (Γ : Ctx) (a : Ty) (ps : List Ty) :
    bindParams (Γ.extend a) (ps.map (Ty.shiftV 1 0)) = bindParams Γ (a::ps) := by
  simp [bindParams,Ctx.extend,List.reverse_cons,List.map_append,List.map_map,List.map_reverse,
    Function.comp_def,Ty.shiftV_add,Nat.add_comm,Option.map_map]

theorem Eff.shiftV_add (e : Eff) (m n : Nat) :
    (e.shiftV m 0).shiftV n 0 = e.shiftV (m+n) 0 := by
  simp only [Eff.shiftV_eq_renameEff,renameEff_comp]
  congr 1
  funext i; simp [shiftIndex,Nat.add_assoc]

theorem TelBodyTy.toTel_iff {P B Ψ Q C Γ Φ ns ps r e body}
    (hn : NamesWF ns ps) :
    TelBodyTy P B Ψ Q C Γ Φ (Ty.toTel ns ps r e) body ↔
      HasTypeCQ P B Ψ Q C (bindParams Γ ps) (liftMany ps.length Φ)
        (some (r.shiftV ps.length 0)) body (r.shiftV ps.length 0) (e.shiftV ps.length 0) [] := by
  induction ns generalizing ps Γ Φ r e with
  | nil =>
    cases ps with
    | nil =>
      have ht0 : Ty.shiftV 0 0 = id := funext (fun a => a.shiftV_zero 0)
      have hp0 : Pred.shiftV 0 0 = id := funext (fun p => p.shiftV_zero 0)
      simp only [Ty.toTel,bindParams,List.reverse_nil,List.map_nil,List.nil_append,
        List.length_nil,liftMany_eq,ht0,hp0,Option.map_id,List.map_id,Ty.shiftV_zero,Eff.shiftV_zero]
      exact ⟨fun h => by cases h with | done hb => exact hb, TelBodyTy.done⟩
    | cons a ps => simp [NamesWF] at hn
  | cons n ns ih =>
    cases ps with
    | nil => simp [NamesWF] at hn
    | cons a ps =>
      have hn' : NamesWF ns (shiftVTys 1 0 ps) :=
        ⟨by simpa [NamesWF,shiftVTys_eq_map] using Nat.succ.inj hn.1,hn.2.of_cons⟩
      have hh := ih (Γ := Γ.extend a) (Φ := Φ.map Pred.lift) (r := r.shiftV 1 0) (e := e.shiftV 1 0) hn'
      simp only [shiftVTys_eq_map,List.length_map,bindParams_cons,Ty.shiftV_add,Eff.shiftV_add,
        ←liftMany_one,liftMany_add,Nat.add_comm 1] at hh
      change TelBodyTy P B Ψ Q C Γ Φ (.param n a _) body ↔ _
      constructor
      · intro h
        cases h with
        | param hb => simpa only [List.length_cons] using hh.mp (by simpa only [shiftVTys_eq_map,liftMany_one] using hb)
      · intro hb
        apply TelBodyTy.param
        simpa only [shiftVTys_eq_map,liftMany_one] using hh.mpr (by simpa only [List.length_cons] using hb)

mutual
  theorem closeVal_observation (cap : Capture) (v : Val) :
      (closeVal cap v).toTerm? = (v.subst cap.env).toTerm? := by
    cases v <;> try rfl
    all_goals simp only [closeVal,Val.subst,Val.toTerm?,closeVals_observations]
  theorem closeVals_observations (cap : Capture) (vs : List Val) :
      Val.toTermSlots (closeVals cap vs) = Val.toTermSlots (Val.substList cap.env vs) := by
    cases vs <;> simp only [closeVals,Val.substList,Val.toTermSlots,closeVal_observation,closeVals_observations]
end

theorem Tel.instantiate_observations (t : Tel) {vs ws : List Val}
    (h : Val.toTermSlots vs = Val.toTermSlots ws) : Tel.instantiate t vs = Tel.instantiate t ws := by
  induction vs generalizing t ws with
  | nil => cases ws <;> simp_all [Val.toTermSlots]
  | cons v vs ih =>
    cases ws with
    | nil => simp [Val.toTermSlots] at h
    | cons w ws =>
      simp only [Val.toTermSlots,List.cons.injEq] at h
      cases t with
      | done => simp only [Tel.instantiate]
      | param n a rest =>
        have he : Tel.argumentsEnv v=Tel.argumentsEnv w := by
          simp only [argumentsEnv_eq,h.1]
        simp only [Tel.instantiate,he]
        exact ih _ h.2

theorem Capture.closeTel_instantiate_runtime (cap : Capture) (t : Tel) (vs : List Val) :
    Tel.instantiate (cap.closeTel t) (closeVals cap vs) =
      (Tel.instantiate t vs).map (fun (a,e) => (cap.closeTy a,cap.closeEff e)) := by
  rw [Tel.instantiate_observations _ (closeVals_observations cap vs)]
  exact cap.closeTel_instantiate t vs

theorem CaptureOk.wf {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) : Ctx.CaptureWF 0 0 Γ := by
  cases h with | mk hw _ _ _ _ _ _ _ => exact hw

theorem CaptureOk.declared {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) :
    ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.CaptureDeclared P [] Γ := by
  cases h with | mk _ _ _ hd _ _ _ _ => exact fun i a hi => (hd i a hi).2

theorem Ty.WF.capture {a : Ty} {nr nt nv} (h : a.WF nr nt nv) : a.CaptureWF nr nt nv := by
  cases a <;> first | exact ⟨h.1,h.2.1⟩ | exact h

theorem Ty.Sorted.capture {a : Ty} {Γ} (h : a.Sorted Γ) : a.CaptureSorted Γ := by
  cases a <;> first | exact ⟨h.1,h.2.1⟩ | exact h

theorem Ty.Declared.capture {P C Γ} {a : Ty} (h : a.Declared P C Γ) : a.CaptureDeclared P C Γ := by
  cases a <;> first | exact ⟨h.1,h.2.1⟩ | exact h

theorem Ty.CaptureWF.ordinary {a : Ty} {nr nt nv} (h : a.CaptureWF nr nt nv) (ho : a.Ordinary) : a.WF nr nt nv := by
  cases a <;> first | exact h | cases ho _ _ _ rfl

theorem CaptureOk.wf_ordinary {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap)
    (ho : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.Ordinary) : Ctx.WF 0 0 Γ := by
  intro i a hi; exact (h.wf i a hi).ordinary (ho i a hi)

theorem CaptureOk.continuation_image_wf {P : Program} {B : Builtins} {Ψ : StoreTy} {R : Option Ty}
    {Γ : Ctx} {Φ : List Pred} {cap : Capture} {i : Nat} {b t : Ty} {e : Eff}
    (h : CaptureOk P B Ψ R Γ Φ cap) (hi : Γ[i]? = some (some (.cont b t e))) :
    (substTyValues cap.env (.cont b t e)).WF 0 0 0 := by
  have hh := h.substOk i _ hi
  cases hh with
  | ordinary ho _ => exact False.elim (ho b t e rfl)
  | contLoc _ _ hw _ _ _ => exact hw
  | contVar _ _ hx => obtain ⟨_,_,_,hx,_⟩ := hx; cases hx
  | hidden _ hc => exact False.elim (hc b t e rfl)

theorem ClosureTy.annotation {P B Ψ ps R q a e} (h : ClosureTy P B Ψ ps R q a e) :
    Ty.Annotation P [] (bindParams [] ps) (.dependentFn (.done a e)) := by
  cases h with | mk _ _ _ _ _ _ _ _ ha _ _ => exact ha

theorem DependentClosureTy.annotation {P B Ψ q t} (h : DependentClosureTy P B Ψ q t) :
    Ty.Annotation P [] [] (.dependentFn t) := by
  cases h with | mk _ _ _ ha => exact ha

/-- 実際の閉包が保持する依存列は closeTel による正規形である。 -/
theorem DependentClosureTy.normal {P B Ψ q t} (h : DependentClosureTy P B Ψ q t) :
    t.Normal := by
  cases h
  exact Tel.norm_idem _

theorem CaptureLocals.empty (Ψ : StoreTy) (ν : Nat → Val) (ρ : Nat → LocalRef) : CaptureLocals Ψ ν [] ρ := by
  intro i kind hi; cases hi

theorem CaptureLocals.substOk {Ψ ν L ρ} (h : CaptureLocals Ψ ν L ρ) : LocalSubstOk Ψ L ν ρ [] := by
  intro i kind hi; obtain ⟨l,he,ht⟩ := h i kind hi; rw [he]; exact .loc ht

theorem CaptureLocals.localExtend {Ψ ν L ρ} (h : CaptureLocals Ψ ν L ρ) (hw : Ψ.WF) :
    CaptureLocals Ψ (upSubst 1 ν) (localExtend 1 L) (upLocalSubst 1 ρ) := by
  intro i kind hi
  cases i with
  | zero => cases hi
  | succ i =>
    simp only [Refinement.localExtend,LocalCtx.extend,List.getElem?_cons_succ,List.getElem?_map] at hi
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hi
    cases x with
    | none => cases he
    | some b =>
      cases he
      obtain ⟨l,hr,ht⟩ := h i b hx
      refine ⟨l,?_,?_⟩
      · simp [upLocalSubst,hr,LocalRef.rename]
      · rw [substKind_shift,renameKind_closed (hw l _ ht)]; exact ht

theorem CaptureLocals.localExtend_many {Ψ ν L ρ} (h : CaptureLocals Ψ ν L ρ) (hw : Ψ.WF) (n : Nat) :
    CaptureLocals Ψ (upSubst n ν) (Refinement.localExtend n L) (upLocalSubst n ρ) := by
  induction n with
  | zero => simpa only [upSubst_zero,upLocalSubst_zero,Refinement.localExtend] using h
  | succ n ih => simpa only [upSubst_add,upLocalSubst_add,Refinement.localExtend] using ih.localExtend hw

theorem CaptureLocals.pushBuilder {Ψ ν L ρ kind l} (h : CaptureLocals Ψ ν L ρ)
    (hl : Ψ l = some (.builder (substKind ν kind))) :
    CaptureLocals Ψ ν (some kind :: L) (pushLocal (.loc l) ρ) := by
  intro i b hi
  cases i with
  | zero => cases hi; exact ⟨l,rfl,hl⟩
  | succ i => exact h i b hi

/-- 閉じた戻り先の型は正規形であり、生の R の比較へ戻すときに使える。 -/
theorem Capture.closeRAt_normal {cap : Capture} {n : Nat} {R : Option Ty} {r : Ty}
    (h : cap.closeRAt n R = some r) : r.Normal := by
  cases R with
  | none => cases h
  | some a =>
    have he : substTyValues (upSubst n cap.env) a = r := Option.some.inj h
    rw [←he]; exact substTyValues_normal _ _

theorem ClosureTy.return_normal {P B Ψ ps R q a e} (h : ClosureTy P B Ψ ps R q a e) :
    ∀ r, R = some r → r.Normal := by
  cases h with
  | mk hc hb hl he hss hcs hR ha hae hdr hdc =>
    intro r hr
    exact Capture.closeRAt_normal (hR.trans hr)

end
end Benitoite.Release.Refinement
