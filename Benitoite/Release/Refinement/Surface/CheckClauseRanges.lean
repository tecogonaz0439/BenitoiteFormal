import Benitoite.Release.Refinement.Surface.CheckHandler
import Benitoite.Release.Refinement.Surface.CheckOpenInput
import Benitoite.Release.Refinement.Surface.CheckRangeShift

/-! 利用者の範囲束縛節の、有限な入力検査。 -/
namespace Benitoite.Release.Refinement.Surface.CheckClauseRanges
open Check CheckFormation

/-- 範囲をまだ具体化しない節署名を、実行可能な欄だけで組み立てる。 -/
def signature (od : OpDecl) : OpSig :=
  ⟨TypeCtx.values od.tparams, od.names, od.params, od.ret, od.eff⟩

theorem signature_eq (od : OpDecl) : signature od = od.sigR [] := od.sigR_nil.symm

def input (q : Check.Input) (od : OpDecl) : Check.Input :=
  {q with formation := {q.formation with rangeKinds := od.rkinds ++ q.formation.rangeKinds}}

theorem input_sound {q od} (h : CheckOpen.OpenSound q) : CheckOpen.OpenSound (input q od) := by
  exact ⟨⟨⟨h.formation.ctors, h.formation.fields⟩, h.tables, h.sat, h.admits, h.ranges, h.operators⟩,
    h.constructorsComplete, h.constructorsChecked⟩

def contextCheck (q : Check.Input) (C : TypeCtx) (Γ : Ctx) : Bool :=
  Γ.all (fun a => match a with
    | none => true
    | some a => wfTy q.formation q.formation.rangeKinds.length C.length Γ.length a &&
      OpenRangeFormationCheck.ty q.formation.atoms q.formation.rangeKinds.length a)

def annotationCheck (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) (a : Ty) : Bool :=
  CheckOpen.annotation q C Γ path a &&
    OpenRangeFormationCheck.ty q.formation.atoms q.formation.rangeKinds.length a

def rowCheck (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) (e : Eff) : Bool :=
  CheckOpenFormation.rowAnnotations q.formation q.formation.rangeKinds q.D.core C Γ path [e] &&
    OpenRangeFormationCheck.eff q.formation.atoms q.formation.rangeKinds.length e

def returnCheck (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) (n : Nat) : Option Ty → Bool
  | none => true
  | some r => annotationCheck q C Γ path r && CheckRangeShift.typeCheck q.formation n r

def check (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (R : Option Ty) (path : List Nat)
    (od : OpDecl) (a : Ty) (e : Eff) : Bool :=
  OpenRangeFormationCheck.tel q.formation.atoms od.rkinds.length od.tel &&
  wfTel q.formation od.rkinds.length od.tparams.length 0 od.tel &&
  contextCheck q C Γ && annotationCheck q C Γ path a && rowCheck q C Γ path e &&
  returnCheck q C Γ path od.rkinds.length R &&
  CheckRangeShift.contextCheck q.formation od.rkinds.length Γ &&
  CheckRangeShift.typeCheck q.formation od.rkinds.length a &&
  CheckRangeShift.effectCheck q.formation od.rkinds.length e

structure Conditions (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (R : Option Ty)
    (od : OpDecl) (a : Ty) (e : Eff) : Prop where
  scope : od.tel.RangesScoped od.rkinds.length
  wf : od.tel.WF od.rkinds.length od.tparams.length 0
  contextWF : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.WF q.formation.rangeKinds.length C.length Γ.length
  contextScope : ∀ a ∈ Γ, ∀ t, a = some t → t.RangesScoped q.formation.rangeKinds.length
  annotation : Ty.AnnotationR q.D.core q.formation.rangeKinds C Γ a ∧ a.RangesScoped q.formation.rangeKinds.length
  row : OpenSurface.RowAnnotations q.D.core q.formation.rangeKinds C Γ [e] ∧ e.RangesScoped q.formation.rangeKinds.length
  returnAnnotation : ∀ r, R = some r → Ty.AnnotationR q.D.core q.formation.rangeKinds C Γ r ∧ r.RangesScoped q.formation.rangeKinds.length
  contextShift : CheckRangeShift.context q.formation od.rkinds.length Γ = Γ.mapRanges (fun i => .rvar (shiftIndex od.rkinds.length 0 i))
  contextSupport : CtxSupport q.formation.atoms (CheckRangeShift.context q.formation od.rkinds.length Γ)
  typeShift : CheckRangeShift.type q.formation od.rkinds.length a = a.shiftR od.rkinds.length 0
  typeSupport : (CheckRangeShift.type q.formation od.rkinds.length a).Support (· ∈ q.formation.atoms)
  effectShift : CheckRangeShift.effect q.formation od.rkinds.length e = Eff.shiftR od.rkinds.length 0 e
  effectSupport : (CheckRangeShift.effect q.formation od.rkinds.length e).Support (· ∈ q.formation.atoms)
  returnShift : ∀ r, R = some r → CheckRangeShift.type q.formation od.rkinds.length r = r.shiftR od.rkinds.length 0 ∧
    (CheckRangeShift.type q.formation od.rkinds.length r).Support (· ∈ q.formation.atoms)

theorem annotationCheck_sound {q C Γ path a} (hq : CheckOpen.OpenSound q)
    (hΓ : CtxSupport q.formation.atoms Γ) (ha : a.Support (· ∈ q.formation.atoms))
    (h : annotationCheck q C Γ path a = true) :
    Ty.AnnotationR q.D.core q.formation.rangeKinds C Γ a ∧ a.RangesScoped q.formation.rangeKinds.length := by
  exact ⟨CheckOpen.annotation_sound hq hΓ ha (Bool.and_eq_true_iff.mp h).1,
    OpenRangeFormationCheck.ty_sound ha (Bool.and_eq_true_iff.mp h).2⟩

theorem check_sound {q C Γ R path od a e} (hq : CheckOpen.OpenSound q)
    (hΓ : CtxSupport q.formation.atoms Γ) (hR : ReturnSupport q.formation.atoms R)
    (ht : od.tel.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (he : e.Support (· ∈ q.formation.atoms)) (h : check q C Γ R path od a e = true) :
    Conditions q C Γ R od a e := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hw⟩, hc⟩, hat⟩, hr⟩, hret⟩, hcs⟩, hts⟩, hes⟩ := h
  have hctx := CheckRangeShift.context_checked hΓ hcs
  have hty := CheckRangeShift.type_checked ha hts
  have hef := CheckRangeShift.effect_checked he hes
  refine ⟨OpenRangeFormationCheck.tel_sound ht hs, wfTel_sound ht hw, ?_, ?_,
    annotationCheck_sound hq hΓ ha hat, ?_, ?_, hctx.1, hctx.2, hty.1, hty.2, hef.1, hef.2, ?_⟩
  · intro i a hi
    exact wfTy_sound (hΓ i a hi) (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ (List.mem_of_getElem? hi))).1
  · intro a hm t ht
    subst a
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact OpenRangeFormationCheck.ty_sound (hΓ i t hi) (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ hm)).2
  · exact ⟨CheckOpenFormation.rowAnnotations_sound hq.formation hΓ (by
        intro f hf
        have hh : f = e := List.mem_singleton.mp hf
        subst f
        exact he)
      (Bool.and_eq_true_iff.mp hr).1, OpenRangeFormationCheck.eff_sound he (Bool.and_eq_true_iff.mp hr).2⟩
  · intro r hh
    subst R
    exact annotationCheck_sound hq hΓ hR (Bool.and_eq_true_iff.mp hret).1
  · intro r hh
    subst R
    exact CheckRangeShift.type_checked hR (Bool.and_eq_true_iff.mp hret).2

end Benitoite.Release.Refinement.Surface.CheckClauseRanges
