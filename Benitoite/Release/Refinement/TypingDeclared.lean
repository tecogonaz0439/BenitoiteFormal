import Benitoite.Release.Refinement.Narrowing

/-!
# 型付きの値の宣言照合

変数の型は文脈から供給し、値の注釈は導入規則から取り出す。
-/
namespace Benitoite.Release.Refinement

variable {P : Program}

/-- lookup が返す型を、その番号を読む文脈で照合する。 -/
def Ctx.Declared (P : Program) (C : TypeCtx) (Γ : Ctx) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ty.Declared P C Γ a

theorem HasTypeVQ.declared {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hΓ : Ctx.Declared P C Γ) :
    Ty.Declared P C Γ a := by
  match h with
  | .V_Var hi _ => exact hΓ _ _ hi
  | .V_Const (c := c) _ => cases c <;> trivial
  | .V_DependentLam ha _ | .V_Closure ha _ _ => exact ha.declared
  | .V_Lam _ _ _ _ hd => exact hd
  | .V_List _ _ _ hd => exact hd
  | .V_Fun _ _ _ _ hi | .V_Prim _ _ _ _ hi | .V_Op _ _ _ hi _ | .V_OpR _ _ _ _ hi => exact hi.result.declared
  | .V_ExternalRef _ _ _ hi => exact hi.result.declared
  | .V_ExternalHandle _ _ _ _ _ _ ha => exact ha.declared
  | .V_Map _ _ _ _ ha hb => exact ⟨ha.declared, hb.declared⟩
  | .V_Set _ _ ha => exact ha.declared
  | .V_Dict _ _ _ _ _ _ _ ha _ => exact ha.declared
  | .V_Con _ _ _ _ _ ha => exact ha.declared
  | .V_Super _ _ _ hd => exact hd
  | .V_Raise ha hot hoe hkind => exact ha.declared
  | .V_LocRef _ hd | .V_LocLazy _ hd => exact hd
  | .V_Bytes _ => trivial
  | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Checked _ _ _ _ _ |
      .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => trivial
  | .V_AtError hs => exact hs.errorType_declared
  | .V_Normal hv => exact (hv.declared hΓ).norm
  | .V_Sub _ _ _ _ hd _ _ _ => exact hd
  | .V_Refine _ _ _ _ _ _ hda hdp _ _ _ => exact ⟨hda, hdp⟩

theorem HasTypeVQ.declared_capture {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hΓ : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ty.CaptureDeclared P C Γ a) :
    Ty.Declared P C Γ a := by
  match h with
  | .V_Var (a := a) hi ho =>
    have hd := hΓ _ _ hi
    cases a <;> try exact hd
    case cont b t e => exact False.elim (ho b t e rfl)
  | .V_Const (c := c) _ => cases c <;> trivial
  | .V_DependentLam ha _ | .V_Closure ha _ _ => exact ha.declared
  | .V_Lam _ _ _ _ hd => exact hd
  | .V_List _ _ _ hd => exact hd
  | .V_Fun _ _ _ _ hi | .V_Prim _ _ _ _ hi | .V_Op _ _ _ hi _ | .V_OpR _ _ _ _ hi => exact hi.result.declared
  | .V_ExternalRef _ _ _ hi => exact hi.result.declared
  | .V_ExternalHandle _ _ _ _ _ _ ha => exact ha.declared
  | .V_Map _ _ _ _ ha hb => exact ⟨ha.declared, hb.declared⟩
  | .V_Set _ _ ha => exact ha.declared
  | .V_Dict _ _ _ _ _ _ _ ha _ => exact ha.declared
  | .V_Con _ _ _ _ _ ha => exact ha.declared
  | .V_Super _ _ _ hd => exact hd
  | .V_Raise ha hot hoe hkind => exact ha.declared
  | .V_LocRef _ hd | .V_LocLazy _ hd => exact hd
  | .V_Bytes _ => trivial
  | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Checked _ _ _ _ _ |
      .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => trivial
  | .V_AtError hs => exact hs.errorType_declared
  | .V_Normal hv => exact (hv.declared_capture hΓ).norm
  | .V_Sub _ _ _ _ hd _ _ _ => exact hd
  | .V_Refine _ _ _ _ _ _ hda hdp _ _ _ => exact ⟨hda, hdp⟩

theorem HasTypeVsQ.declared {P B store Q C Γ Φ vs as}
    (h : HasTypeVsQ P B store Q C Γ Φ vs as) (hΓ : Ctx.Declared P C Γ) :
    declaredTys P C Γ as := by
  match h with
  | .nil => trivial
  | .cons hv hs => exact ⟨hv.declared hΓ, hs.declared hΓ⟩

theorem HasTypeTelArgsQ.result_annotation {P B store Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e) : Ty.Annotation P C Γ a := by
  match h with
  | .done ha => exact ⟨ha.wf.1, ha.sorted.1, ha.declared.1⟩
  | .param _ _ ht => exact ht.result_annotation

theorem HasTypeTelArgsQ.declared {P B store Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e) : Ty.Declared P C Γ a :=
  h.result_annotation.declared

theorem HasTypeArmsQ.declared {P B store Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L) : Ty.Declared P C Γ b := by
  match h with
  | .nil ha => exact ha.declared
  | .plain _ _ _ _ _ hs | .guarded _ _ _ _ _ _ _ hs => exact hs.declared

theorem HasTypeCQ.declared {P B store Q C Γ Φ R m a e L}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L) (hΓ : Ctx.Declared P C Γ) :
    Ty.Declared P C Γ a := by
  match h with
  | .C_IssuePathBases _ _ _ _ _ _ _ _ => trivial
  | .C_CheckAt ha =>
    cases ha with
    | mk hs _ _ _ _ _ _ _ =>
      exact ⟨⟨2, hs.arity, rfl⟩, trivial, hs.errorType_declared, trivial⟩
    | text hs _ _ _ _ _ _ _ =>
      exact ⟨⟨2, hs.arity, rfl⟩, trivial, hs.errorType_declared, trivial⟩
  | .C_DependentApp _ ht | .C_External _ _ _ ht => exact ht.declared
  | .C_Return hv => exact hv.declared hΓ
  | .C_Let _ _ hd | .C_BuilderLet _ _ _ hd => exact hd
  | .C_App hv _ => exact (hv.declared hΓ).2.1
  | .C_BuilderOp (kind := kind) (op := op) ha _ _ _ =>
    cases op <;> cases kind <;> first | exact ha.declared | trivial
  | .C_If _ _ hm _ => exact hm.declared hΓ
  | .C_Handle hb _ _ | .C_Handle_Fail hb _ _ _ => exact hb.declared hΓ
  | .C_Lazy _ ha | .C_Escape _ ha | .C_Meth _ _ _ _ _ _ _ _ _ ha _ | .C_MethR _ _ _ _ _ _ _ _ _ ha _ => exact ha.declared
  | .C_Match _ _ ha hdecl _ => exact ha.declared
  | .C_Resume _ _ hd | .C_ResumeL _ _ hd => exact hd
  | .C_Use _ _ hb _ => exact hb.declared hΓ
  | .C_Normal hb => exact (hb.declared hΓ).norm
  | .C_ResumeNorm _ _ hd | .C_ResumeLNorm _ _ _ hd => exact hd
  | .C_Sub _ _ _ _ _ hd _ _ _ => exact hd
  | .C_Eff hb _ => exact hb.declared hΓ

/-- narrowing の呼出し元は、元の値の導出から b の宣言照合を供給できる。 -/
theorem Ctx.Narrows.of_value {P B store Q C Γ Φ v a b}
    (hb : HasTypeVQ P B store Q C Γ Φ v b) (hΓ : Ctx.Declared P C Γ)
    (hl : Ty.LeQ P [] .empty Γ Φ a b) (ha : a.WF 0 C.length Γ.length) (hw : b.WF 0 C.length Γ.length) (hs : b.Sorted Γ) :
    Ctx.Narrows P C (Γ.extend b) (Φ.map Pred.lift) (Γ.extend a) (Φ.map Pred.lift) :=
  .here hl ha hw hs (hb.declared hΓ)

end Benitoite.Release.Refinement
