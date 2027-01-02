import Benitoite.Release.Refinement.CoreScopeCollect

/-! # 主張の列を範囲に持つ部分型と依存列の関係

部分型の導出 `Ty.LeQ` と依存列の関係 `TelClosure` を、照会の範囲に正当化した主張の列を持つ形で包む。値と計算の
逆転は、部分型の規則が持つ主張の列を、この形で返す。推移は二つの列を並べる（`Ctx.scope_mono_claims`）。
-/

namespace Benitoite.Release.Refinement

/-- 文脈 `Γ`・条件 `Φ` の部分型で、照会の範囲に正当化した主張の列を持つもの。 -/
def Ty.ScopedLe (P : Program) (B : Builtins) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (a b : Ty) : Prop :=
  ∃ vs, VClaims.Justified P B C Γ Φ vs ∧ Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ a b

/-- 文脈 `Γ`・条件 `Φ` の依存列の関係で、照会の範囲に正当化した主張の列を持つもの。 -/
def TelClosure.Scoped (P : Program) (B : Builtins) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (t u : Tel) : Prop :=
  ∃ vs, VClaims.Justified P B C Γ Φ vs ∧ TelClosure P P.logic (Ctx.scope P Γ vs) Γ Φ t u

/-- 文脈 `Γ`・条件 `Φ` の型引数の列の関係で、照会の範囲に正当化した主張の列を持つもの。 -/
def TypeArgsLe.Scoped (P : Program) (B : Builtins) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (vs : List Variance)
    (as bs : List Ty) : Prop :=
  ∃ ws, VClaims.Justified P B C Γ Φ ws ∧ TypeArgsLe P P.logic (Ctx.scope P Γ ws) Γ Φ vs as bs

theorem Ty.ScopedLe.intro {P B C Γ Φ a b vs} (hl : Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ a b)
    (hvs : ∀ x ∈ vs, ObsTyped P B C Γ Φ x.t x.d) (hsub : VClaims.SubOk P Γ Φ vs) : Ty.ScopedLe P B C Γ Φ a b :=
  ⟨vs, ⟨hvs, hsub⟩, hl⟩

theorem Ty.ScopedLe.ofLe {P B C Γ Φ a b} (h : Ty.LeQ P [] .empty Γ Φ a b) : Ty.ScopedLe P B C Γ Φ a b :=
  ⟨[], ⟨nofun, .nil⟩, h.ofNilLogic.mono_scope (Ctx.scope_empty_le P Γ [])⟩

theorem Ty.ScopedLe.refl {P B C Γ Φ a} : Ty.ScopedLe P B C Γ Φ a a := .ofLe .refl

theorem Ty.ScopedLe.trans {P B C Γ Φ a b c} (h₁ : Ty.ScopedLe P B C Γ Φ a b) (h₂ : Ty.ScopedLe P B C Γ Φ b c) :
    Ty.ScopedLe P B C Γ Φ a c := by
  obtain ⟨vs, hv, l₁⟩ := h₁
  obtain ⟨ws, hw, l₂⟩ := h₂
  exact ⟨vs ++ ws, hv.append hw,
    .trans (l₁.mono_scope (Ctx.scope_mono_claims fun _ hx => List.mem_append_left _ hx))
      (l₂.mono_scope (Ctx.scope_mono_claims fun _ hx => List.mem_append_right _ hx))⟩

theorem Ty.ScopedLe.le_trans {P B C Γ Φ a b c} (h₁ : Ty.LeQ P [] .empty Γ Φ a b) (h₂ : Ty.ScopedLe P B C Γ Φ b c) :
    Ty.ScopedLe P B C Γ Φ a c :=
  (Ty.ScopedLe.ofLe h₁).trans h₂

theorem Ty.ScopedLe.trans_le {P B C Γ Φ a b c} (h₁ : Ty.ScopedLe P B C Γ Φ a b) (h₂ : Ty.LeQ P [] .empty Γ Φ b c) :
    Ty.ScopedLe P B C Γ Φ a c :=
  h₁.trans (Ty.ScopedLe.ofLe h₂)

theorem Ty.ScopedLe.norm {P B C Γ Φ a b} (h : Ty.ScopedLe P B C Γ Φ a b) : Ty.ScopedLe P B C Γ Φ a.norm b.norm :=
  let ⟨vs, hv, l⟩ := h
  ⟨vs, hv, l.norm⟩

theorem TelClosure.Scoped.ofClosure {P B C Γ Φ t u} (h : TelClosure P [] .empty Γ Φ t u) :
    TelClosure.Scoped P B C Γ Φ t u :=
  ⟨[], ⟨nofun, .nil⟩, h.ofNilLogic.mono_scope (Ctx.scope_empty_le P Γ [])⟩

theorem TelClosure.Scoped.refl {P B C Γ Φ t} : TelClosure.Scoped P B C Γ Φ t t := .ofClosure .refl

theorem TelClosure.Scoped.trans {P B C Γ Φ t u w} (h₁ : TelClosure.Scoped P B C Γ Φ t u)
    (h₂ : TelClosure.Scoped P B C Γ Φ u w) : TelClosure.Scoped P B C Γ Φ t w := by
  obtain ⟨vs, hv, l₁⟩ := h₁
  obtain ⟨ws, hw, l₂⟩ := h₂
  exact ⟨vs ++ ws, hv.append hw,
    .trans (l₁.mono_scope (Ctx.scope_mono_claims fun _ hx => List.mem_append_left _ hx))
      (l₂.mono_scope (Ctx.scope_mono_claims fun _ hx => List.mem_append_right _ hx))⟩

theorem TelClosure.Scoped.trans_closure {P B C Γ Φ t u w} (h₁ : TelClosure.Scoped P B C Γ Φ t u)
    (h₂ : TelClosure P [] .empty Γ Φ u w) : TelClosure.Scoped P B C Γ Φ t w :=
  h₁.trans (.ofClosure h₂)

theorem TypeArgsLe.Scoped.ofArgs {P B C Γ Φ vs as bs} (h : TypeArgsLe P [] .empty Γ Φ vs as bs) :
    TypeArgsLe.Scoped P B C Γ Φ vs as bs :=
  ⟨[], ⟨nofun, .nil⟩, h.ofNilLogic.mono_scope (Ctx.scope_empty_le P Γ [])⟩

theorem TypeArgsLe.Scoped.trans {P B C Γ Φ vs as bs cs} (h₁ : TypeArgsLe.Scoped P B C Γ Φ vs as bs)
    (h₂ : TypeArgsLe.Scoped P B C Γ Φ vs bs cs) : TypeArgsLe.Scoped P B C Γ Φ vs as cs := by
  obtain ⟨ws, hw, l₁⟩ := h₁
  obtain ⟨xs, hx, l₂⟩ := h₂
  exact ⟨ws ++ xs, hw.append hx,
    .trans (l₁.mono_scope (Ctx.scope_mono_claims fun _ hy => List.mem_append_left _ hy))
      (l₂.mono_scope (Ctx.scope_mono_claims fun _ hy => List.mem_append_right _ hy))⟩

theorem TypeArgsLe.Scoped.length {P B C Γ Φ vs as bs} (h : TypeArgsLe.Scoped P B C Γ Φ vs as bs) :
    as.length = vs.length ∧ bs.length = vs.length :=
  let ⟨_, _, l⟩ := h
  l.length

theorem TelClosure.Scoped.names {P B C Γ Φ t u} (h : TelClosure.Scoped P B C Γ Φ t u) : t.names = u.names :=
  let ⟨_, _, l⟩ := h
  l.names

theorem HasTypeVQ.V_SubS {P B Ψ Q C Γ Φ v a b} (hv : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hle : Ty.ScopedLe P B C Γ Φ a b) (hw : Ty.WF 0 C.length Γ.length b) (hs : Ty.Sorted Γ b)
    (hd : Ty.Declared P C Γ b) : HasTypeVQ P B Ψ Q C Γ Φ v b :=
  let ⟨_, ⟨hvs, hsub⟩, hl⟩ := hle
  .V_Sub hv hl hw hs hd hvs hsub

theorem HasTypeCQ.C_SubS {P B Ψ Q C Γ Φ Δ R m a b ε ε'}
    (hm : HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ) (hle : Ty.ScopedLe P B C Γ Φ a b) (heff : Eff.Covers Γ Φ ε' ε)
    (hw : Ty.WF 0 C.length Γ.length b) (hs : Ty.Sorted Γ b) (hd : Ty.Declared P C Γ b) :
    HasTypeCQ P B Ψ Q C Γ Φ R m b ε' Δ :=
  let ⟨_, ⟨hvs, hsub⟩, hl⟩ := hle
  .C_Sub hm hl heff hw hs hd hvs hsub

/-- 部分型の導出の関数の芯は、同じ主張の列を範囲に持つ依存列の関係を返す。 -/
theorem Ty.ScopedLe.fnCore {P B C Γ Φ a b t} (h : Ty.ScopedLe P B C Γ Φ a b) (ha : a.fnCore = some t) :
    ∃ u, b.fnCore = some u ∧ TelClosure.Scoped P B C Γ Φ t u :=
  let ⟨vs, hv, l⟩ := h
  let ⟨u, hu, hl⟩ := l.fnCore ha
  ⟨u, hu, vs, hv, hl⟩

theorem Ty.ScopedLe.listCore {P B C Γ Φ a b x} (h : Ty.ScopedLe P B C Γ Φ a b) (ha : a.listCore = some x) :
    ∃ y, b.listCore = some y ∧ Ty.ScopedLe P B C Γ Φ x y :=
  let ⟨vs, hv, l⟩ := h
  let ⟨y, hy, hl⟩ := l.listCore ha
  ⟨y, hy, vs, hv, hl⟩

end Benitoite.Release.Refinement
