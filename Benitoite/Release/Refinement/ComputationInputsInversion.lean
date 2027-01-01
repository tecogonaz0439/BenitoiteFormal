import Benitoite.Release.Refinement.ComputationInversion
import Benitoite.Release.Refinement.PathConditions

/-! # 計算の型付けの逆転

builder・照合・遅延・use・handle・再開・メソッドの計算の型付けの逆転の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

theorem HasTypeCQ.inv_builderLet {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {kind} {body} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.builderLet kind body)) :
∃ a ε,
      (Ty.Annotation P C Γ kind.contents) ∧
      (TypeArgsKinded P C [kind.contents] [.value]) ∧
      (HasTypeCQ P B Ψ Q C Γ.extendNone (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0))
          body (a.shiftV 1 0) (ε.shiftV 1 0)
          (LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ)) ∧
      (Ty.Declared P C Γ a) ∧
      Ty.ScopedLe P B C Γ Φ a T ∧ Eff.Covers Γ Φ outEff ε := by
  match typed with
  | .C_BuilderLet h0 h1 h2 h3 => cases hm; exact ⟨_, _, h0, h1, h2, h3, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨x0, x1, h0, h1, h2, h3, le, cov⟩ := hh.inv_builderLet hm
    exact ⟨x0, x1, h0, h1, h2, h3, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨x0, x1, h0, h1, h2, h3, le, cov⟩ := hh.inv_builderLet hm
    exact ⟨x0, x1, h0, h1, h2, h3, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨x0, x1, h0, h1, h2, h3, le, cov⟩ := hh.inv_builderLet hm
    exact ⟨x0, x1, h0, h1, h2, h3, le, cover.trans cov⟩
  | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_builderOp {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {kind} {op} {ref} {args} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.builderOp kind op ref args)) :
(Ty.Annotation P C Γ kind.contents) ∧
      (TypeArgsKinded P C [kind.contents] [.value]) ∧
      (LocalRef.HasKind Ψ Δ ref kind) ∧
      (HasTypeVsQ P B Ψ Q C Γ Φ args (op.parameters kind)) ∧
      Ty.ScopedLe P B C Γ Φ (op.resultType kind) T ∧ Eff.Covers Γ Φ outEff Eff.empty := by
  match typed with
  | .C_BuilderOp h0 h1 h2 h3 => cases hm; exact ⟨h0, h1, h2, h3, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨h0, h1, h2, h3, le, cov⟩ := hh.inv_builderOp hm
    exact ⟨h0, h1, h2, h3, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨h0, h1, h2, h3, le, cov⟩ := hh.inv_builderOp hm
    exact ⟨h0, h1, h2, h3, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨h0, h1, h2, h3, le, cov⟩ := hh.inv_builderOp hm
    exact ⟨h0, h1, h2, h3, le, cover.trans cov⟩
  | .C_BuilderLet .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_match {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {v} {arms} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.match v arms)) :
∃ obs a b ε,
      (HasTypeVQ P B Ψ Q C Γ Φ v a) ∧
      ((∀ t, obs = some t → v.toTerm? = some t ∧ ∃ s, t.HasSort Γ s)) ∧
      (HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b ε Δ) ∧
      (Exhaustive P a (unguardedPats arms)) ∧
      Ty.ScopedLe P B C Γ Φ b T ∧ Eff.Covers Γ Φ outEff ε := by
  match typed with
  | .C_Match h0 h1 h2 hdecl h3 => cases hm; exact ⟨_, _, _, _, h0, h1, h2, h3, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cov⟩ := hh.inv_match hm
    exact ⟨x0, x1, x2, x3, h0, h1, h2, h3, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cov⟩ := hh.inv_match hm
    exact ⟨x0, x1, x2, x3, h0, h1, h2, h3, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cov⟩ := hh.inv_match hm
    exact ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cover.trans cov⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_lazy {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {m} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.lazyC m)) :
∃ a,
      (HasTypeCQ P B (hideBuilders Ψ) Q C (hideConts Γ) Φ none m a Eff.empty []) ∧
      (Ty.Annotation P C Γ a) ∧
      Ty.ScopedLe P B C Γ Φ (.lazy a) T ∧ Eff.Covers Γ Φ outEff Eff.empty := by
  match typed with
  | .C_Lazy h0 h1 => cases hm; exact ⟨_, h0, h1, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨x0, h0, h1, le, cov⟩ := hh.inv_lazy hm
    exact ⟨x0, h0, h1, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨x0, h0, h1, le, cov⟩ := hh.inv_lazy hm
    exact ⟨x0, h0, h1, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨x0, h0, h1, le, cov⟩ := hh.inv_lazy hm
    exact ⟨x0, h0, h1, le, cover.trans cov⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_use {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {v} {m} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.use v m)) :
∃ o a ε,
      (HasTypeVQ P B Ψ Q C Γ Φ v (.opaque o (.fixed .top))) ∧
      (B.isResource o = true) ∧
      (HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ) ∧
      (ε.test (.name stateEff (.fixed .top)) = true) ∧
      Ty.ScopedLe P B C Γ Φ a T ∧ Eff.Covers Γ Φ outEff ε := by
  match typed with
  | .C_Use h0 h1 h2 h3 => cases hm; exact ⟨_, _, _, h0, h1, h2, h3, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨x0, x1, x2, h0, h1, h2, h3, le, cov⟩ := hh.inv_use hm
    exact ⟨x0, x1, x2, h0, h1, h2, h3, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨x0, x1, x2, h0, h1, h2, h3, le, cov⟩ := hh.inv_use hm
    exact ⟨x0, x1, x2, h0, h1, h2, h3, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨x0, x1, x2, h0, h1, h2, h3, le, cov⟩ := hh.inv_use hm
    exact ⟨x0, x1, x2, h0, h1, h2, h3, le, cover.trans cov⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_handle {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {m} {handlers} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.handle m handlers)) :
(∃ t εm ε,
      (HasTypeCQ P B Ψ Q C Γ Φ R m t εm Δ) ∧
      (Eff.Sub εm (Eff.union ε (handled P B handlers))) ∧
      (HasTypeClausesQ P B Ψ Q C Γ Φ R εm handlers t ε Δ) ∧
      Ty.ScopedLe P B C Γ Φ t T ∧ Eff.Covers Γ Φ outEff ε) ∨
    (∃ t E eb rest ec,
      (HasTypeCQ P B Ψ Q C Γ Φ R m t eb Δ) ∧
      (Eff.Sub eb (Eff.union (Eff.singleFail E) rest)) ∧
      (NoFail Q rest) ∧
      (HasFailureClause P B Ψ Q C Γ Φ E R handlers t ec Δ) ∧
      Ty.ScopedLe P B C Γ Φ t T ∧ Eff.Covers Γ Φ outEff (Eff.union rest ec)) := by
  match typed with
  | .C_Handle h0 h1 h2 => cases hm; exact Or.inl (⟨_, _, _, h0, h1, h2, .refl, Eff.Covers.refl _ _ _⟩)
  | .C_Handle_Fail h0 h1 h2 h3 => cases hm; exact Or.inr (⟨_, _, _, _, _, h0, h1, h2, h3, .refl, Eff.Covers.refl _ _ _⟩)
  | .C_Normal hh =>
    rcases hh.inv_handle hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩)
    · exact Or.inr (⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩)
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    rcases hh.inv_handle hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩)
    · exact Or.inr (⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩)
  | .C_Eff hh cover =>
    rcases hh.inv_handle hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le, cover.trans cov⟩)
    · exact Or.inr (⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, le, cover.trans cov⟩)
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_resumeVar {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {i} {v} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.resume (.var i) v)) :
(∃ b t ε,
      (Γ[i]? = some (some (.cont b t ε))) ∧
      (HasTypeVQ P B Ψ Q C Γ Φ v b) ∧
      (Ty.Declared P C Γ t) ∧
      Ty.ScopedLe P B C Γ Φ t T ∧ Eff.Covers Γ Φ outEff ε) ∨
    (∃ b t ε,
      (Γ[i]? = some (some (.cont b t ε))) ∧
      (HasTypeVQ P B Ψ Q C Γ Φ v b.norm) ∧
      (Ty.Declared P C Γ t.norm) ∧
      Ty.ScopedLe P B C Γ Φ t.norm T ∧ Eff.Covers Γ Φ outEff (Eff.norm ε)) := by
  match typed with
  | .C_Resume h0 h1 h2 => cases hm; exact Or.inl (⟨_, _, _, h0, h1, h2, .refl, Eff.Covers.refl _ _ _⟩)
  | .C_ResumeNorm h0 h1 h2 => cases hm; exact Or.inr (⟨_, _, _, h0, h1, h2, .refl, Eff.Covers.refl _ _ _⟩)
  | .C_Normal hh =>
    rcases hh.inv_resumeVar hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, h0, h1, h2, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩)
    · exact Or.inr (⟨x0, x1, x2, h0, h1, h2, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩)
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    rcases hh.inv_resumeVar hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, h0, h1, h2, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩)
    · exact Or.inr (⟨x0, x1, x2, h0, h1, h2, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩)
  | .C_Eff hh cover =>
    rcases hh.inv_resumeVar hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, h0, h1, h2, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le, cover.trans cov⟩)
    · exact Or.inr (⟨x0, x1, x2, h0, h1, h2, le, cover.trans cov⟩)
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_ResumeL .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_resumeL {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {l} {v} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.resume (.loc l) v)) :
(∃ b t ε,
      (Ψ l = some (.cont b t ε R)) ∧
      (HasTypeVQ P B Ψ Q C Γ Φ v b) ∧
      (Ty.Declared P C Γ t) ∧
      Ty.ScopedLe P B C Γ Φ t T ∧ Eff.Covers Γ Φ outEff ε) ∨
    (∃ R' b t ε,
      (Ψ l = some (.cont b t ε R')) ∧
      (R'.map Ty.norm = R.map Ty.norm) ∧
      (HasTypeVQ P B Ψ Q C Γ Φ v b.norm) ∧
      (Ty.Declared P C Γ t.norm) ∧
      Ty.ScopedLe P B C Γ Φ t.norm T ∧ Eff.Covers Γ Φ outEff (Eff.norm ε)) := by
  match typed with
  | .C_ResumeL h0 h1 h2 => cases hm; exact Or.inl (⟨_, _, _, h0, h1, h2, .refl, Eff.Covers.refl _ _ _⟩)
  | .C_ResumeLNorm h0 h1 h2 h3 => cases hm; exact Or.inr (⟨_, _, _, _, h0, h1, h2, h3, .refl, Eff.Covers.refl _ _ _⟩)
  | .C_Normal hh =>
    rcases hh.inv_resumeL hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩)
    · exact Or.inr (⟨x0, x1, x2, x3, h0, h1, h2, h3, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩)
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    rcases hh.inv_resumeL hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩)
    · exact Or.inr (⟨x0, x1, x2, x3, h0, h1, h2, h3, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩)
  | .C_Eff hh cover =>
    rcases hh.inv_resumeL hm with ⟨x0, x1, x2, h0, h1, h2, le, cov⟩ | ⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cov⟩
    · exact Or.inl (⟨x0, x1, x2, h0, h1, h2, le, cover.trans cov⟩)
    · exact Or.inr (⟨x0, x1, x2, x3, h0, h1, h2, h3, le, cover.trans cov⟩)
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

theorem HasTypeCQ.inv_meth {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {v} {m} {ss} {es} {ws} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.meth v m ss es ws)) :
∃ cl τ cd ms as a ε,
      (HasTypeVQ P B Ψ Q C Γ Φ v (.dict cl τ)) ∧
      (P.classes cl = some cd) ∧
      (cd.methods m = some ms) ∧
      (NamesWF ms.names ms.params) ∧
      (SatAll B C ss (TypeCtx.constraints ms.tparams)) ∧
      (SignatureInstance P C Γ ms.tel (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es) ∧
      (MethodRowsAdmissible C Γ.length Q ms es) ∧
      (Tel.arguments (instantiatedTel ms.tel (ss ++ [τ]) es) ws = some (as, a, ε)) ∧
      (HasTypeVsQ P B Ψ Q C Γ Φ ws as) ∧
      (Ty.Annotation P C Γ a) ∧
      Ty.ScopedLe P B C Γ Φ a T ∧ Eff.Covers Γ Φ outEff ε := by
  match typed with
  | .C_Meth h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hkr => cases hm; exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, le, cov⟩ := hh.inv_meth hm
    exact ⟨x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, le, cov⟩ := hh.inv_meth hm
    exact ⟨x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, le, cov⟩ := hh.inv_meth hm
    exact ⟨x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, le, cover.trans cov⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. | .C_MethR .. => cases hm

/-- 範囲の列を持つメソッドの呼び出しの反転。範囲の列は閉じた範囲の固定の列で、署名を `ms.instTel` で読む。 -/
theorem HasTypeCQ.inv_methR {P : Program} {B : Builtins} {Ψ : StoreTy} {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {T : Ty} {R : Option Ty} {Δ : LocalCtx} {outEff : Eff} {v} {m} {ss} {es} {ws} {ix} {ixs} {code}
    (typed : HasTypeCQ P B Ψ Q C Γ Φ R code T outEff Δ) (hm : code = (.meth v m ss es ws (ix :: ixs))) :
    ∃ r rs, ix = .fixed r ∧ ixs = rs.map RangeIx.fixed ∧
    ∃ cl τ cd ms as a ε,
      (HasTypeVQ P B Ψ Q C Γ Φ v (.dict cl τ)) ∧
      (P.classes cl = some cd) ∧
      (cd.methods m = some ms) ∧
      (NamesWF ms.names ms.params) ∧
      (SatAll B C ss (TypeCtx.constraints ms.tparams)) ∧
      (SignatureInstance P C Γ (ms.instTel (r :: rs)) (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es) ∧
      (MethodRowsAdmissible C Γ.length Q ms es) ∧
      (Tel.arguments (instantiatedTel (ms.instTel (r :: rs)) (ss ++ [τ]) es) ws = some (as, a, ε)) ∧
      (HasTypeVsQ P B Ψ Q C Γ Φ ws as) ∧
      (Ty.Annotation P C Γ a) ∧
      RangesFit (r :: rs) ms.rkinds ∧
      Ty.ScopedLe P B C Γ Φ a T ∧ Eff.Covers Γ Φ outEff ε := by
  match typed with
  | .C_MethR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hm
    exact ⟨_, _, rfl, rfl, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, .refl, Eff.Covers.refl _ _ _⟩
  | .C_Normal hh =>
    obtain ⟨r, rs, hr, hrs, x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le, cov⟩ := hh.inv_methR hm
    exact ⟨r, rs, hr, hrs, x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le.trans_le (.convert (Ty.norm_idem _).symm), cov⟩
  | .C_Sub hh step cover _ _ _ hvs hsub =>
    obtain ⟨r, rs, hr, hrs, x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le, cov⟩ := hh.inv_methR hm
    exact ⟨r, rs, hr, hrs, x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le.trans ⟨_, ⟨hvs, hsub⟩, step⟩, cover.trans cov⟩
  | .C_Eff hh cover =>
    obtain ⟨r, rs, hr, hrs, x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le, cov⟩ := hh.inv_methR hm
    exact ⟨r, rs, hr, hrs, x0, x1, x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le, cover.trans cov⟩
  | .C_Meth .. | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. | .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hm

end
end Benitoite.Release.Refinement
