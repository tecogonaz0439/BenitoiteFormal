import Benitoite.Release.Refinement.CollectionInversion
import Benitoite.Release.Refinement.HeldValues
import Benitoite.Release.Refinement.CoverageRefinement

/-! # 閉じた文脈の値の構文と元規則の前提 -/

namespace Benitoite.Release.Refinement

private theorem base_core_iff {P Γ Φ a b tag} (h : Ty.LeQ P L A Γ Φ a b) :
    a.norm.core = .base tag ↔ b.norm.core = .base tag := by
  match h with
  | .refl => rfl
  | .convert he => rw [he]
  | .trans h g => exact (base_core_iff h).trans (base_core_iff g)
  | .forget | .introduce .. => simp only [Ty.refined_norm_core]
  | .refine h .. => simpa only [Ty.refined_norm_core] using base_core_iff h
  | .fn_effect .. | .list .. | .lazy .. | .map_value .. | .scoped .. |
      .scoped_forget | .data .. => simp [Ty.norm, Ty.core]
  | .dependentFn .. =>
    simp only [Ty.norm, Ty.core_foldFn]
    unfold Ty.foldFn
    split <;> split <;> simp

private theorem canonical_scalar_aux {P B Ψ Q C Γ Φ v T tag}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hΓ : Γ = []) (ht : T.norm.core = .base tag) :
    ∃ c, v = .const c ∧ ConstOK B c ∧ c.type.norm.core = .base tag := by
  match h with
  | .V_Var hi _ => subst Γ; simp at hi
  | .V_Const hc => exact ⟨_,rfl,hc,ht⟩
  | .V_Normal h => exact canonical_scalar_aux h hΓ (by simpa only [Ty.norm_idem] using ht)
  | .V_Sub h le .. => exact canonical_scalar_aux h hΓ ((base_core_iff le).mpr ht)
  | .V_Refine h .. => exact canonical_scalar_aux h hΓ (by simpa only [Ty.refined_norm_core] using ht)
  | .V_AtError hs => rw [hs.errorType_eq] at ht; cases ht
  | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. =>
    simp only [Ty.norm,Ty.core,Ty.core_foldFn] at ht
    first | cases ht | (unfold Ty.foldFn at ht; split at ht <;> cases ht)

private theorem canonical_list_aux {P B Ψ Q C Γ Φ v T a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hΓ : Γ = []) (ht : T.listCore = some a) :
    ∃ vs, v = .list vs := by
  match h with
  | .V_Var hi _ => subst Γ; simp at hi
  | .V_List .. => exact ⟨_,rfl⟩
  | .V_Normal (a := T0) h =>
    obtain ⟨b,hb,_⟩ := (show Ty.LeQ P [] .empty Γ Φ T0 T0.norm from .convert (Ty.norm_idem T0).symm).listCore_right ht
    exact canonical_list_aux h hΓ hb
  | .V_Sub h le .. =>
    obtain ⟨b,hb,_⟩ := le.listCore_right ht
    exact canonical_list_aux h hΓ hb
  | .V_Refine h .. => exact canonical_list_aux h hΓ ht
  | .V_Const (c := c) _ => cases c <;> cases ht
  | .V_AtError hs => rw [hs.errorType_eq] at ht; cases ht
  | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. =>
    cases ht

private theorem canonical_data_aux {P B Ψ Q C Γ Φ v T d ts}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hΓ : Γ = []) (ht : T.norm.core = .data d ts) :
    (∃ c us vs, v = .con c us vs) ∨ (∃ detail, v = .atError detail) := by
  match h with
  | .V_Var hi _ => subst Γ; simp at hi
  | .V_Con .. => exact Or.inl ⟨_,_,_,rfl⟩
  | .V_AtError .. => exact Or.inr ⟨_,rfl⟩
  | .V_Normal h => exact canonical_data_aux h hΓ (by simpa only [Ty.norm_idem] using ht)
  | .V_Sub h le .. =>
    obtain ⟨as,ha,_⟩ := le.dataCore_source ht
    exact canonical_data_aux h hΓ ha
  | .V_Refine h .. => exact canonical_data_aux h hΓ (by simpa only [Ty.refined_norm_core] using ht)
  | .V_Const (c := c) _ => cases c <;> cases ht
  | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Super .. | .V_List .. =>
    simp only [Ty.norm,Ty.core,Ty.core_foldFn] at ht
    first | cases ht | (unfold Ty.foldFn at ht; split at ht <;> cases ht)

/-- scalar の同じ tag の定数と ConstOK を返す。 -/
theorem HasTypeVQ.canonical_scalar {P B Ψ Q C Φ v T tag}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .base tag) :
    ∃ c, v = .const c ∧ ConstOK B c ∧ c.type.norm.core = .base tag :=
  canonical_scalar_aux h rfl ht

theorem HasTypeVQ.canonical_boolean {P B Ψ Q C Φ v T}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .base .boolean) :
    ∃ b, v = .const (.boolean b) := by
  obtain ⟨c,rfl,_,hc⟩ := h.canonical_scalar ht
  cases c <;> cases hc
  exact ⟨_,rfl⟩

/-- List の構文と元要素の導出を同時に取り出す。 -/
theorem HasTypeVQ.canonical_list {P B Ψ Q C Φ v T a}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.listCore = some a) :
    ∃ vs b, v = .list vs ∧ HasTypeEachQ P B Ψ Q C [] Φ vs b ∧ Ty.ScopedLe P B C [] Φ b a := by
  obtain ⟨vs,hv⟩ := canonical_list_aux h rfl ht
  obtain ⟨b,hb,c,hc,le⟩ := h.inv_list hv
  cases Option.some.inj (hc.symm.trans ht)
  exact ⟨vs,b,hv,hb,le⟩

/-- data の値には通常の構成子と標準の AtError がある。 -/
theorem HasTypeVQ.canonical_data {P B Ψ Q C Φ v T d ts}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .data d ts) :
    (∃ c us vs, v = .con c us vs) ∨ (∃ detail, v = .atError detail) :=
  canonical_data_aux h rfl ht

/-- 空の篩は値の所属から排除する。 -/
theorem Inhabits.not_falsity {P a v} (h : Inhabits P (.refined a .falsity) v) : False := by
  obtain ⟨_,hp⟩ := h.refined_inv _ _ rfl
  exact hp rfl

theorem HasTypeVQ.inv_atError {P B Ψ Q C Γ Φ v T detail}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .atError detail) :
    ∃ shape : ResultShape, shape.Declared P ∧ T.norm.core = shape.errorType.norm.core := by
  match h with
  | .V_AtError hs => cases hv; exact ⟨_,hs,rfl⟩
  | .V_Normal h =>
    obtain ⟨sh,hs,ht⟩ := h.inv_atError hv
    exact ⟨sh,hs,by simpa only [Ty.norm_idem] using ht⟩
  | .V_Refine h .. =>
    obtain ⟨sh,hs,ht⟩ := h.inv_atError hv
    exact ⟨sh,hs,by simpa only [Ty.refined_norm_core] using ht⟩
  | .V_Sub h le .. =>
    obtain ⟨sh,hs,ht⟩ := h.inv_atError hv
    rw [hs.errorType_eq] at ht
    obtain ⟨us,hu,rel⟩ := le.dataCore ht
    have hn : us = [] := List.eq_nil_of_length_eq_zero (by
      simpa only [Program.varianceFor_length, Ty.normTys, List.map_nil, List.length_nil] using rel.length.2)
    subst us
    exact ⟨sh,hs,by rw [hs.errorType_eq]; exact hu⟩
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. => cases hv

theorem HasTypeVQ.inv_externalRef {P B Ψ Q C Γ Φ v T f ts}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .externalRef f ts) :
    ∃ d u, P.externalFunction f = some d ∧ d.WF P ∧ ExternalCallAdmissible P B C d ts ∧
      SignatureInstance P C Γ d.parameters d.kinds ts [] ∧
      T.fnCore = some u ∧ TelClosure.Scoped P B C Γ Φ (instantiatedTel d.parameters ts []) u := by
  match h with
  | .V_ExternalRef hd hw ha hi => cases hv; exact ⟨_,_,hd,hw,ha,hi,rfl,.refl⟩
  | .V_Normal (a := T0) hh =>
    obtain ⟨d,u,hd,hw,ha,hi,hu,ht⟩ := hh.inv_externalRef hv
    have hl : Ty.LeQ P [] .empty Γ Φ T0 T0.norm := .convert (Ty.norm_idem T0).symm
    obtain ⟨w,hw',ht'⟩ := hl.fnCore hu
    exact ⟨d,w,hd,hw,ha,hi,hw',ht.trans_closure ht'⟩
  | .V_Sub hh hl _ _ _ hvs hsub =>
    obtain ⟨d,u,hd,hw,ha,hi,hu,ht⟩ := hh.inv_externalRef hv
    obtain ⟨w,hw',ht'⟩ := hl.fnCore hu
    exact ⟨d,w,hd,hw,ha,hi,hw',ht.trans ⟨_, ⟨hvs, hsub⟩, ht'⟩⟩
  | .V_Refine hh .. =>
    obtain ⟨d,u,hd,hw,ha,hi,hu,ht⟩ := hh.inv_externalRef hv
    exact ⟨d,u,hd,hw,ha,hi,hu,ht⟩
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. |
    .V_Fun .. | .V_Op .. | .V_OpR .. | .V_Prim .. | .V_ExternalHandle .. | .V_PathBases .. |
    .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. |
    .V_List .. | .V_Con .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Super .. | .V_Raise .. |
    .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. => cases hv
termination_by structural h

theorem HasTypeVQ.inv_externalHandle {P B Ψ Q C Γ Φ v T handle ts}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .externalHandle handle ts) :
    ∃ td : ExternalTypeDecl, P.externalType handle.typeId = some td ∧
      td.component = handle.component ∧ td.resource = handle.resource ∧
      ts.length = td.arity ∧ Ty.Annotation P C Γ (.external handle.typeId ts) ∧
      Ty.ScopedLe P B C Γ Φ (.external handle.typeId ts) T := by
  match h with
  | .V_ExternalHandle _ td h0 h1 h2 h3 h4 => cases hv; exact ⟨td,h0,h1,h2,h3,h4,.refl⟩
  | .V_Normal h =>
    obtain ⟨td,h0,h1,h2,h3,h4,le⟩ := h.inv_externalHandle hv
    exact ⟨td,h0,h1,h2,h3,h4,le.trans_le (.convert (Ty.norm_idem _).symm)⟩
  | .V_Sub h hl _ _ _ hvs hsub =>
    obtain ⟨td,h0,h1,h2,h3,h4,le⟩ := h.inv_externalHandle hv
    exact ⟨td,h0,h1,h2,h3,h4,le.trans ⟨_, ⟨hvs, hsub⟩, hl⟩⟩
  | .V_Refine _ _ ht .. => cases hv; cases ht
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_PathBases .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. => cases hv

theorem HasTypeVQ.inv_pathBases {P B Ψ Q C Γ Φ v T snapshot}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .pathBases snapshot) :
    snapshot.Valid ∧ Ty.ScopedLe P B C Γ Φ .pathBases T := by
  match h with
  | .V_PathBases hs => cases hv; exact ⟨hs,.refl⟩
  | .V_Normal h =>
    obtain ⟨hs,le⟩ := h.inv_pathBases hv
    exact ⟨hs,le.trans_le (.convert (Ty.norm_idem _).symm)⟩
  | .V_Sub h hl _ _ _ hvs hsub =>
    obtain ⟨hs,le⟩ := h.inv_pathBases hv
    exact ⟨hs,le.trans ⟨_, ⟨hvs, hsub⟩, hl⟩⟩
  | .V_Refine _ _ ht .. => cases hv; cases ht
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. => cases hv

theorem HasTypeVQ.inv_scopePattern {P B Ψ Q C Γ Φ v T range}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .scopePattern range) :
    ∃ kind, range.WF ∧ range.Canonical ∧ range.FitsKind kind ∧
      Ty.ScopedLe P B C Γ Φ (.scopePattern kind) T := by
  match h with
  | .V_ScopePattern hw hc hk => cases hv; exact ⟨_,hw,hc,hk,.refl⟩
  | .V_Normal h =>
    obtain ⟨kind,hw,hc,hk,le⟩ := h.inv_scopePattern hv
    exact ⟨kind,hw,hc,hk,le.trans_le (.convert (Ty.norm_idem _).symm)⟩
  | .V_Sub h hl _ _ _ hvs hsub =>
    obtain ⟨kind,hw,hc,hk,le⟩ := h.inv_scopePattern hv
    exact ⟨kind,hw,hc,hk,le.trans ⟨_, ⟨hvs, hsub⟩, hl⟩⟩
  | .V_Refine _ _ ht .. => cases hv; cases ht
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. | .V_List .. => cases hv

def typeCode : Ty → Nat
  | .base _ => 0
  | .fn .. | .dependentFn _ => 1
  | .list _ => 2
  | .reference _ => 3
  | .lazy _ => 4
  | .map .. => 5
  | .set _ => 6
  | .bytes => 7
  | .dict .. => 8
  | .data .. => 9
  | .opaque .. | .scoped .. => 10
  | .external .. => 11
  | .pathBases => 12
  | .scopePattern _ => 13
  | .tvar _ => 14
  | .tapp .. => 15
  | .ctor _ => 16
  | .cont .. => 17
  | .refined a _ => typeCode a

theorem typeCode_core (a : Ty) : typeCode a.core = typeCode a := by
  cases a with
  | refined a p => exact typeCode_core a
  | _ => rfl

private theorem typeCode_refineNorm (a : Ty) (p : Pred) :
    typeCode (a.refineNorm p) = typeCode a := by
  unfold Ty.refineNorm Ty.packRefinements
  split <;> simp only [typeCode, typeCode_core]

theorem typeCode_norm (a : Ty) : typeCode a.norm = typeCode a := by
  cases a <;> try rfl
  case refined a p => simpa only [Ty.norm,typeCode_refineNorm,typeCode] using typeCode_norm a
  case dependentFn t =>
    simp only [Ty.norm,typeCode]
    unfold Ty.foldFn
    split <;> rfl

private theorem typeCode_le {P Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) :
    typeCode a = typeCode b := by
  match h with
  | .refl => rfl
  | .convert he => rw [←typeCode_norm a,he,typeCode_norm]
  | .trans h g => exact (typeCode_le h).trans (typeCode_le g)
  | .forget | .introduce .. => rfl
  | .refine h .. => simpa only [typeCode] using typeCode_le h
  | .fn_effect .. | .list .. | .lazy .. | .map_value .. | .dependentFn .. |
      .scoped .. | .scoped_forget | .data .. => rfl

private def valueForm : Nat → Val → Prop
  | 0, v => ∃ c, v = .const c
  | 1, v =>
      (∃ f ts es, ∃ rs : List RangeExpr, v = .fnRef f ts es (rs.map RangeIx.fixed)) ∨
      (∃ b ts es rs, v = .prim b ts es (List.map RangeIx.fixed rs)) ∨
      (∃ o ts rs, v = .op o ts (List.map RangeIx.fixed rs)) ∨
      (∃ ns ps body, v = .lam ns ps body) ∨
      (∃ t body, v = .dependentLam t body) ∨
      (∃ runtime body, v = .closure runtime body) ∨
      (∃ t e, v = .raise t e) ∨ (∃ f ts, v = .externalRef f ts)
  | 2, v => ∃ vs, v = .list vs
  | 3, v | 4, v => ∃ l, v = .loc l
  | 5, v => ∃ ks vs, v = .mapV ks vs
  | 6, v => ∃ vs, v = .setV vs
  | 7, v => ∃ bs, v = .bytesV bs
  | 8, v => (∃ i ts vs xs, v = .dict i ts vs xs) ∨ (∃ w cl, v = .super w cl)
  | 9, v => (∃ c ts vs, v = .con c ts vs) ∨ (∃ detail, v = .atError detail)
  | 10, v => (∃ o payload, v = .const (.opaque o payload)) ∨
      (∃ target, v = .checked target) ∨ (∃ target req, v = .checkedRequest target req) ∨
      (∃ r snapshot target req, v = .checkedAt r snapshot target req)
  | 11, v => ∃ handle ts, v = .externalHandle handle ts
  | 12, v => ∃ snapshot, v = .pathBases snapshot
  | 13, v => ∃ range, v = .scopePattern range
  | _, _ => False

theorem valueForm_typed {P B Ψ Q C Γ Φ v T}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hΓ : Γ = []) : valueForm (typeCode T) v := by
  match h with
  | .V_Var hi _ => subst Γ; simp at hi
  | .V_Const (c := c) _ => cases c <;> first | exact ⟨_,rfl⟩ | exact Or.inl ⟨_,_,rfl⟩
  | .V_Sub h le .. => rw [←typeCode_le le]; exact valueForm_typed h hΓ
  | .V_Normal h => rw [typeCode_norm]; exact valueForm_typed h hΓ
  | .V_Refine h .. => simpa only [typeCode] using valueForm_typed h hΓ
  | .V_Fun .. => exact Or.inl ⟨_,_,_,_,rfl⟩
  | .V_Prim .. => exact Or.inr (Or.inl ⟨_,_,_,_,rfl⟩)
  | .V_Op .. => exact Or.inr (Or.inr (Or.inl ⟨_,_,[],rfl⟩))
  | .V_OpR (r := r) (rs := rs) .. => exact Or.inr (Or.inr (Or.inl ⟨_,_,r :: rs,rfl⟩))
  | .V_Lam .. => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,_,rfl⟩)))
  | .V_DependentLam .. => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))))
  | .V_Closure .. => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩)))))
  | .V_Raise .. => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))))))
  | .V_ExternalRef .. => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,rfl⟩))))))
  | .V_List .. | .V_LocRef .. | .V_LocLazy .. | .V_Set .. | .V_Bytes .. |
      .V_PathBases .. | .V_ScopePattern .. => exact ⟨_,rfl⟩
  | .V_Map .. | .V_ExternalHandle .. => exact ⟨_,_,rfl⟩
  | .V_Con .. => exact Or.inl ⟨_,_,_,rfl⟩
  | .V_Dict .. => exact Or.inl ⟨_,_,_,_,rfl⟩
  | .V_Super .. => exact Or.inr ⟨_,_,rfl⟩
  | .V_AtError hs => rw [hs.errorType_eq]; exact Or.inr ⟨_,rfl⟩
  | .V_Checked .. => exact Or.inr (Or.inl ⟨_,rfl⟩)
  | .V_CheckedRequest .. => exact Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))
  | .V_CheckedAt .. => exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,rfl⟩))

private theorem typeCode_fn {T t} (h : T.fnCore = some t) : typeCode T = 1 := by
  cases T with
  | refined a p => simpa only [typeCode] using (typeCode_fn (T := a) h)
  | fn => rfl
  | dependentFn => rfl
  | _ => cases h

theorem HasTypeVQ.canonical_function {P B Ψ Q C Φ v T t}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.fnCore = some t) :
    (∃ f ts es, ∃ rs : List RangeExpr, v = .fnRef f ts es (rs.map RangeIx.fixed)) ∨
      (∃ b ts es rs, v = .prim b ts es (List.map RangeIx.fixed rs)) ∨
      (∃ o ts rs, v = .op o ts (List.map RangeIx.fixed rs)) ∨
      (∃ ns ps body, v = .lam ns ps body) ∨
      (∃ t body, v = .dependentLam t body) ∨
      (∃ runtime body, v = .closure runtime body) ∨
      (∃ t e, v = .raise t e) ∨ (∃ f ts, v = .externalRef f ts) := by
  have hf := valueForm_typed h rfl
  rw [typeCode_fn ht] at hf
  exact hf

/-- 関数参照の範囲引数が空である値についての正準形。 -/
theorem HasTypeVQ.canonical_function_no_ranges {P B Ψ Q C Φ v T t}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.fnCore = some t)
    (hempty : ∀ f ts es rs, v = .fnRef f ts es rs → rs = [])
    (hemptyOp : ∀ o ts rs, v = .op o ts rs → rs = []) :
    (∃ f ts es, v = .fnRef f ts es) ∨
      (∃ b ts es rs, v = .prim b ts es rs) ∨
      (∃ o ts, v = .op o ts) ∨
      (∃ ns ps body, v = .lam ns ps body) ∨
      (∃ t body, v = .dependentLam t body) ∨
      (∃ runtime body, v = .closure runtime body) ∨
      (∃ t e, v = .raise t e) ∨ (∃ f ts, v = .externalRef f ts) := by
  rcases h.canonical_function ht with ⟨f,ts,es,rs,hv⟩ | other
  · have he := hempty f ts es _ hv
    rw [he] at hv
    exact Or.inl ⟨f,ts,es,hv⟩
  · rcases other with ⟨b,ts,es,rs,hv⟩ | other
    · exact Or.inr (Or.inl ⟨b,ts,es,rs.map RangeIx.fixed,hv⟩)
    · rcases other with ⟨o,ts,rs,hv⟩ | other
      · have he := hemptyOp o ts _ hv
        rw [he] at hv
        exact Or.inr (Or.inr (Or.inl ⟨o,ts,hv⟩))
      · exact Or.inr (Or.inr (Or.inr other))

theorem HasTypeVQ.canonical_map {P B Ψ Q C Φ v T a b}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .map a b) :
    ∃ ks vs, v = .mapV ks vs := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_set {P B Ψ Q C Φ v T a}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .set a) :
    ∃ vs, v = .setV vs := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_bytes {P B Ψ Q C Φ v T }
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .bytes) :
    ∃ bs, v = .bytesV bs := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_dict {P B Ψ Q C Φ v T cl a}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .dict cl a) :
    (∃ i ts vs xs, v = .dict i ts vs xs) ∨ (∃ w super, v = .super w super) := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_external {P B Ψ Q C Φ v T id ts}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .external id ts) :
    ∃ handle us, v = .externalHandle handle us := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_pathBases {P B Ψ Q C Φ v T }
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .pathBases) :
    ∃ snapshot, v = .pathBases snapshot := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_scopePattern {P B Ψ Q C Φ v T kind}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.norm.core = .scopePattern kind) :
    ∃ range, v = .scopePattern range := by
  have hf := valueForm_typed h rfl
  have he := congrArg typeCode ht
  simp only [typeCode_core,typeCode_norm,typeCode] at he
  rw [he] at hf
  exact hf

theorem HasTypeVQ.canonical_held {P B Ψ Q C Φ v T o kind ix}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.Holds o kind ix) :
    (∃ o payload, v = .const (.opaque o payload)) ∨
      (∃ target, v = .checked target) ∨ (∃ target req, v = .checkedRequest target req) ∨
      (∃ r snapshot target req, v = .checkedAt r snapshot target req) := by
  have hf := valueForm_typed h rfl
  rcases ht with ht | ht
  all_goals
    have he := congrArg typeCode ht
    simp only [typeCode_core,typeCode_norm,typeCode] at he
    rw [he] at hf
    exact hf

end Benitoite.Release.Refinement
