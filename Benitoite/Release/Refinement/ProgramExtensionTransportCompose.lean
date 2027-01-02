import Benitoite.Release.Refinement.ProgramExtensionTransportTyping
import Benitoite.Release.Refinement.ProgramExtensionScope

/-! # 旧宣言の移送: 宣言の型付けと合成

宣言の型付けと整形式、変性の検査、旧宣言の移送と合成を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
variable {P P' : Program}

mutual
  theorem HasTypeVQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ v a} (typed : HasTypeVQ P B Ψ Q C Γ Φ v a) :
      HasTypeVQ P' B Ψ Q C Γ Φ v a := by
    match typed with
    | .V_Var h0 h1 => exact .V_Var h0 h1
    | .V_Const h0 => exact .V_Const h0
    | .V_Lam h0 h1 h2 h3 h4 => exact .V_Lam h0 h1 h2 (h3.ofExtends h hf hwf) (h4.ofExtends h)
    | .V_DependentLam h0 h1 => exact .V_DependentLam (h0.ofExtends h) (h1.ofExtends h hf hwf)
    | .V_Closure h0 h1 h2 => exact .V_Closure (h0.ofExtends h) h1 (h2.ofExtends h hf hwf)
    | .V_Fun h0 h1 hr h2 h3 => exact .V_Fun (h.defs _ _ h0) h1 hr h2 (h3.ofExtends h)
    | .V_Prim h0 h1 h2 h3 h4 => exact .V_Prim h0 h1 h2 h3 (h4.ofExtends h)
    | .V_Op h0 h1 h2 h3 hkr => exact .V_Op (h.ops _ _ h0) h1 h2 (h3.ofExtends h) hkr
    | .V_OpR h0 h1 hf h2 h3 => exact .V_OpR (h.ops _ _ h0) h1 hf h2 (h3.ofExtends h)
    | .V_ExternalRef h0 h1 h2 h3 =>
      exact .V_ExternalRef ((h.externalFunction _).trans h0) (h1.ofExtends h) (h2.ofExtends h) (h3.ofExtends h)
    | .V_ExternalHandle hd td h0 h1 h2 h3 h4 =>
      exact .V_ExternalHandle hd td ((h.externalType _).trans h0) h1 h2 h3 (h4.ofExtends h)
    | .V_PathBases h0 => exact .V_PathBases h0
    | .V_ScopePattern h0 h1 h2 => exact .V_ScopePattern h0 h1 h2
    | .V_Checked h0 h1 h2 hrwf htw => exact .V_Checked h0 h1 h2 hrwf htw
    | .V_CheckedRequest h0 h1 h2 h3 h4 h5 hrwf => exact .V_CheckedRequest h0 h1 (h2.ofExtends h hf hwf) h3 h4 h5 hrwf
    | .V_CheckedAt h0 hrwf => exact .V_CheckedAt (h0.ofExtends h hf hwf) hrwf
    | .V_AtError h0 => exact .V_AtError (h0.ofExtends h)
    | .V_Map h0 h1 h2 h3 h4 h5 =>
      exact .V_Map (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf) h2 h3 (h4.ofExtends h) (h5.ofExtends h)
    | .V_Set h0 h1 h2 => exact .V_Set (h0.ofExtends h hf hwf) h1 (h2.ofExtends h)
    | .V_Dict h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .V_Dict (h.impls _ _ h0) h1 (h2.ofExtends h) (h3.ofExtends h) h4 h5 (h6.ofExtends h hf hwf) (h7.ofExtends h) h8
    | .V_Raise h0 h1 h2 h3 => exact .V_Raise (h0.ofExtends h) h1 h2 (h3.ofExtends h)
    | .V_LocRef h0 h1 => exact .V_LocRef h0 (h1.ofExtends h)
    | .V_LocLazy h0 h1 => exact .V_LocLazy h0 (h1.ofExtends h)
    | .V_Bytes h0 => exact .V_Bytes h0
    | .V_Con h0 h1 h2 h3 h4 h5 => exact .V_Con (h.cons _ _ h0) h1 (h2.ofExtends h) h3 (h4.ofExtends h hf hwf) (h5.ofExtends h)
    | .V_Super h0 h1 h2 h3 => exact .V_Super (h0.ofExtends h hf hwf) (h.classes _ _ h1) h2 (h3.ofExtends h)
    | .V_List h0 h1 h2 h3 => exact .V_List (h0.ofExtends h hf hwf) h1 h2 (h3.ofExtends h)
    | .V_Sub h0 h1 h2 h3 h4 hvs hsub =>
      exact .V_Sub (h0.ofExtends h hf hwf) (((h1.ofExtends h).mono_logic h.logic).mono_scope (Ctx.scope_ofExtends_le h _ _)) h2 h3
        (h4.ofExtends h) (fun x hx => (hvs x hx).ofExtends h hf hwf) (hsub.ofExtends h)
    | .V_Normal h0 => exact .V_Normal (h0.ofExtends h hf hwf)
    | .V_Refine h0 h1 h2 h3 h4 h5 h6 h7 hvs hsub =>
      exact .V_Refine (h0.ofExtends h hf hwf) h1 h2 h3 h4
        ((h5.mono_logic h.logic).mono_scopeLe (Ctx.scope_ofExtends_le h _ _).closedPart) (h6.ofExtends h) (h7.ofExtends h)
        (fun x hx => (hvs x hx).ofExtends h hf hwf) (hsub.ofExtends h)
  theorem HasTypeVsQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ vs as} (typed : HasTypeVsQ P B Ψ Q C Γ Φ vs as) :
      HasTypeVsQ P' B Ψ Q C Γ Φ vs as := by
    match typed with
    | .nil => exact .nil
    | .cons h0 h1 => exact .cons (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf)
  theorem HasTypeEachQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ vs a} (typed : HasTypeEachQ P B Ψ Q C Γ Φ vs a) :
      HasTypeEachQ P' B Ψ Q C Γ Φ vs a := by
    match typed with
    | .nil => exact .nil
    | .cons h0 h1 => exact .cons (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf)
  theorem HasTypeCQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ R m a ε Δ} (typed : HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ) :
      HasTypeCQ P' B Ψ Q C Γ Φ R m a ε Δ := by
    match typed with
    | .C_BuilderLet h0 h1 h2 h3 => exact .C_BuilderLet (h0.ofExtends h) (h1.ofExtends h) (h2.ofExtends h hf hwf) (h3.ofExtends h)
    | .C_BuilderOp h0 h1 h2 h3 => exact .C_BuilderOp (h0.ofExtends h) (h1.ofExtends h) h2 (h3.ofExtends h hf hwf)
    | .C_Return h0 => exact .C_Return (h0.ofExtends h hf hwf)
    | .C_Let h0 h1 h2 => exact .C_Let (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf) (h2.ofExtends h)
    | .C_App h0 h1 => exact .C_App (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf)
    | .C_DependentApp h0 h1 => exact .C_DependentApp (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf)
    | .C_If h0 h1 h2 h3 => exact .C_If (h0.ofExtends h hf hwf) h1 (h2.ofExtends h hf hwf) (h3.ofExtends h hf hwf)
    | .C_Match h0 h1 h2 hdecl h3 => exact .C_Match (h0.ofExtends h hf hwf) h1 (h2.ofExtends h hf hwf) (hdecl.ofExtends h) ((Program.extends_exhaustive h hwf _ _ _ _ hdecl).mp h3)
    | .C_Lazy h0 h1 => exact .C_Lazy (h0.ofExtends h hf hwf) (h1.ofExtends h)
    | .C_Escape h0 h1 => exact .C_Escape (h0.ofExtends h hf hwf) (h1.ofExtends h)
    | .C_Use h0 h1 h2 h3 => exact .C_Use (h0.ofExtends h hf hwf) h1 (h2.ofExtends h hf hwf) h3
    | .C_Handle (h := cs) h0 h1 h2 =>
      exact .C_Handle (h0.ofExtends h hf hwf) (Eff.Sub.union_right (handled_ofExtends h hf cs) h1) (h2.ofExtends h hf hwf)
    | .C_Handle_Fail h0 h1 h2 h3 => exact .C_Handle_Fail (h0.ofExtends h hf hwf) h1 h2 (h3.ofExtends h hf hwf)
    | .C_Resume h0 h1 h2 => exact .C_Resume h0 (h1.ofExtends h hf hwf) (h2.ofExtends h)
    | .C_ResumeL h0 h1 h2 => exact .C_ResumeL h0 (h1.ofExtends h hf hwf) (h2.ofExtends h)
    | .C_ResumeNorm h0 h1 h2 => exact .C_ResumeNorm h0 (h1.ofExtends h hf hwf) (h2.ofExtends h)
    | .C_ResumeLNorm h0 h1 h2 h3 => exact .C_ResumeLNorm h0 h1 (h2.ofExtends h hf hwf) (h3.ofExtends h)
    | .C_Normal h0 => exact .C_Normal (h0.ofExtends h hf hwf)
    | .C_Meth h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hkr =>
      exact .C_Meth (h0.ofExtends h hf hwf) (h.classes _ _ h1) h2 h3 h4 (h5.ofExtends h) h6 h7 (h8.ofExtends h hf hwf) (h9.ofExtends h) hkr
    | .C_MethR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hfitR =>
      exact .C_MethR (h0.ofExtends h hf hwf) (h.classes _ _ h1) h2 h3 h4 (h5.ofExtends h) h6 h7 (h8.ofExtends h hf hwf) (h9.ofExtends h) hfitR
    | .C_External h0 h1 h2 h3 =>
      exact .C_External ((h.externalFunction _).trans h0) (h1.ofExtends h) (h2.ofExtends h) (h3.ofExtends h hf hwf)
    | .C_IssuePathBases b sg h0 h1 h2 h3 h4 h5 => exact .C_IssuePathBases b sg h0 h1 h2 h3 h4 h5
    | .C_CheckAt h0 => exact .C_CheckAt (h0.ofExtends h hf hwf)
    | .C_Sub h0 h1 h2 h3 h4 h5 hvs hsub =>
      exact .C_Sub (h0.ofExtends h hf hwf) (((h1.ofExtends h).mono_logic h.logic).mono_scope (Ctx.scope_ofExtends_le h _ _)) h2 h3 h4
        (h5.ofExtends h) (fun x hx => (hvs x hx).ofExtends h hf hwf) (hsub.ofExtends h)
    | .C_Eff h0 h1 => exact .C_Eff (h0.ofExtends h hf hwf) h1
  theorem HasTypeTelArgsQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ ws t a e} (typed : HasTypeTelArgsQ P B Ψ Q C Γ Φ ws t a e) :
      HasTypeTelArgsQ P' B Ψ Q C Γ Φ ws t a e := by
    match typed with
    | .done h0 => exact .done (h0.ofExtends h)
    | .param h0 h1 h2 => exact .param (h0.ofExtends h) (h1.ofExtends h hf hwf) (h2.ofExtends h hf hwf)
  theorem TelBodyTy.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ t body} (typed : TelBodyTy P B Ψ Q C Γ Φ t body) :
      TelBodyTy P' B Ψ Q C Γ Φ t body := by
    match typed with
    | .done h0 => exact .done (h0.ofExtends h hf hwf)
    | .param h0 => exact .param (h0.ofExtends h hf hwf)
  theorem CaptureOk.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ R Γ Φ cap} (typed : CaptureOk P B Ψ R Γ Φ cap) : CaptureOk P' B Ψ R Γ Φ cap := by
    match typed with
    | .mk h0 h1 h2 h3 h4 h5 h6 h7 hvs hsub =>
      exact .mk h0 h1 h2 (fun i a hi => ⟨(h3 i a hi).1, (h3 i a hi).2.ofExtends h⟩)
        (fun p hp => ⟨(h4 p hp).1, (h4 p hp).2.1, (h4 p hp).2.2.ofExtends h⟩) h5
        (fun i a hi => (h6 i a hi).ofExtends h hf hwf)
        (fun p hp => ((h7 p hp).mono_logic h.logic).mono_scopeLe (Ctx.scope_ofExtends_le h [] _).closedPart)
        (fun x hx => (hvs x hx).ofExtends h hf hwf) (hsub.ofExtends h)
  theorem DependentClosureTy.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ body t} (typed : DependentClosureTy P B Ψ body t) :
      DependentClosureTy P' B Ψ body t := by
    match typed with
    | .mk h0 h1 h2 h3 => exact .mk (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf) (h2.ofExtends h) (h3.ofExtends h)
  theorem CheckedWitness.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ o k range snapshot target request}
      (typed : CheckedWitness P B Ψ o k range snapshot target request) :
      CheckedWitness P' B Ψ o k range snapshot target request := by
    match typed with
    | .plain h0 h1 h2 h3 h4 => exact .plain h0 h1 h2 h3 h4
    | .request h0 h1 h2 h3 h4 h5 => exact .request h0 h1 (h2.ofExtends h hf hwf) h3 h4 h5
  theorem AtCallAdmissible.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ kind name shape bases pattern input index}
      (typed : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index) :
      AtCallAdmissible P' B Ψ Q C Γ Φ kind name shape bases pattern input index := by
    match typed with
    | .mk h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .mk (h0.ofExtends h) h1 (fun v hv => (h2 v hv).ofExtends h hf hwf) (h3.ofExtends h hf hwf) h4
        (h5.ofExtends h hf hwf) h6 h7
    | .text h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .text (h0.ofExtends h) h1 (fun v hv => (h2 v hv).ofExtends h hf hwf) (h3.ofExtends h hf hwf) h4
        (h5.ofExtends h hf hwf) h6 h7
  theorem HasTypeArmsQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ R obs arms a b e Δ}
      (typed : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e Δ) : HasTypeArmsQ P' B Ψ Q C Γ Φ R obs arms a b e Δ := by
    match typed with
    | .nil h0 => exact .nil (h0.ofExtends h)
    | .plain h0 h1 h2 h3 h4 h5 =>
      exact .plain (h0.ofExtends h) h1 (h2.ofExtends h) (h3.ofExtends h) (h4.ofExtends h hf hwf) (h5.ofExtends h hf hwf)
    | .guarded h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .guarded (h0.ofExtends h) h1 (h2.ofExtends h) (h3.ofExtends h) (h4.ofExtends h)
        (h5.ofExtends h hf hwf) (h6.ofExtends h hf hwf) (h7.ofExtends h hf hwf)
  theorem HasTypeClausesQ.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ R eb cs t e Δ}
      (typed : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e Δ) : HasTypeClausesQ P' B Ψ Q C Γ Φ R eb cs t e Δ := by
    match typed with
    | .nil => exact .nil
    | .cons h0 h1 h2 h3 h4 h5 h6 => exact .cons (h0.ofExtends h) h1 h2 h3 h4 (h5.ofExtends h hf hwf) (h6.ofExtends h hf hwf)
    | .consRanges hd hl hn hN hK hw hb hs =>
      exact .consRanges (h.ops _ _ hd) hl hn hN hK hw (fun us hu => (hb us hu).ofExtends h hf hwf) (hs.ofExtends h hf hwf)
  theorem HasFailureClause.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ E R cs t e Δ}
      (typed : HasFailureClause P B Ψ Q C Γ Φ E R cs t e Δ) : HasFailureClause P' B Ψ Q C Γ Φ E R cs t e Δ := by
    match typed with
    | .one h0 h1 h2 h3 => exact .one (h0.ofExtends h) (h1.ofExtends h) (h2.ofExtends h) (h3.ofExtends h hf hwf)
  theorem ImageOk.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {Ψ Q C Γ Φ R env i a} (typed : ImageOk P B Ψ Q C Γ Φ R env i a) :
      ImageOk P' B Ψ Q C Γ Φ R env i a := by
    match typed with
    | .ordinary h0 h1 => exact .ordinary h0 (h1.ofExtends h hf hwf)
    | .hidden h0 h1 => exact .hidden h0 h1
    | .contLoc h0 h1 h2 h3 h4 h5 => exact .contLoc h0 h1 h2 h3 h4 h5
    | .contVar h0 h1 h2 => exact .contVar h0 h1 h2
  theorem ObsTyped.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {C Γ Φ t a} (typed : ObsTyped P B C Γ Φ t a) : ObsTyped P' B C Γ Φ t a := by
    match typed with
    | .O_Var h0 h1 => exact .O_Var h0 h1
    | .O_Const h0 h1 => exact .O_Const h0 h1
    | .O_Bytes h0 => exact .O_Bytes h0
    | .O_Con h0 h1 h2 h3 h4 h5 => exact .O_Con (h.cons _ _ h0) h1 (h2.ofExtends h) h3 (h4.ofExtends h hf hwf) (h5.ofExtends h)
    | .O_List h0 h1 h2 h3 => exact .O_List (h0.ofExtends h hf hwf) h1 h2 (h3.ofExtends h)
    | .O_Map h0 h1 h2 h3 h4 h5 =>
      exact .O_Map (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf) h2 h3 (h4.ofExtends h) (h5.ofExtends h)
    | .O_Set h0 h1 h2 => exact .O_Set (h0.ofExtends h hf hwf) h1 (h2.ofExtends h)
    | .O_Checked h0 h1 h2 hrwf htw => exact .O_Checked h0 h1 h2 hrwf htw
    | .O_CheckedRequest h0 h1 h2 h3 h4 h5 hrwf => exact .O_CheckedRequest h0 h1 (h2.ofExtends h hf hwf) h3 h4 h5 hrwf
    | .O_CheckedAt h0 hrwf => exact .O_CheckedAt (h0.ofExtends h hf hwf) hrwf
    | .O_AtError h0 => exact .O_AtError (h0.ofExtends h)
    | .O_Sub h0 h1 h2 h3 h4 hvs hsub =>
      exact .O_Sub (h0.ofExtends h hf hwf) (((h1.ofExtends h).mono_logic h.logic).mono_scope (Ctx.scope_ofExtends_le h _ _)) h2 h3
        (h4.ofExtends h) (fun x hx => (hvs x hx).ofExtends h hf hwf) (hsub.ofExtends h)
    | .O_Normal h0 => exact .O_Normal (h0.ofExtends h hf hwf)
    | .O_Refine h0 h1 h2 h3 h4 h5 h6 hvs hsub =>
      exact .O_Refine (h0.ofExtends h hf hwf) h1 h2 h3
        ((h4.mono_logic h.logic).mono_scopeLe (Ctx.scope_ofExtends_le h _ _).closedPart) (h5.ofExtends h) (h6.ofExtends h)
        (fun x hx => (hvs x hx).ofExtends h hf hwf) (hsub.ofExtends h)
  theorem ObsSlots.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {C Γ Φ ss as} (typed : ObsSlots P B C Γ Φ ss as) : ObsSlots P' B C Γ Φ ss as := by
    match typed with
    | .nil => exact .nil
    | .consSome h0 h1 => exact .consSome (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf)
    | .consNone h0 h1 => exact .consNone h0 (h1.ofExtends h hf hwf)
  theorem ObsEach.ofExtends {B : Builtins} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
      (hwf : P.WellFormed) {C Γ Φ ss a} (typed : ObsEach P B C Γ Φ ss a) : ObsEach P' B C Γ Φ ss a := by
    match typed with
    | .nil => exact .nil
    | .consSome h0 h1 => exact .consSome (h0.ofExtends h hf hwf) (h1.ofExtends h hf hwf)
    | .consNone h0 h1 => exact .consNone h0 (h1.ofExtends h hf hwf)
end

/-! ## 宣言の型付けと整形式 -/

theorem TelBodyTyR.ofExtends {B : Builtins} (h : P.Extends P')
    (hf : Program.FreshEffects P P' B) (hwf : P.WellFormed)
    {Ψ Q ks C Γ Φ t body} (typed : TelBodyTyR P B Ψ Q ks C Γ Φ t body) :
    TelBodyTyR P' B Ψ Q ks C Γ Φ t body := by
  by_cases hk : ks = []
  · simp only [TelBodyTyR, hk, ite_true] at typed ⊢
    exact typed.ofExtends h hf hwf
  · simp only [TelBodyTyR, hk, ite_false] at typed ⊢
    intro rs hr
    exact (typed rs hr).ofExtends h hf hwf

theorem Def.WellTyped.ofExtends {B} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
    (hwf : P.WellFormed) {d : Def} (hd : Def.WellTyped P B d) : Def.WellTyped P' B d :=
  ⟨hd.1, hd.2.1.ofExtends h, hd.2.2.1.ofExtends h, TelBodyTyR.ofExtends h hf hwf hd.2.2.2⟩

theorem ImplDecl.WellTyped.ofExtends {B} (h : P.Extends P') (hf : Program.FreshEffects P P' B)
    (hwf : P.WellFormed) {id : ImplDecl} (hi : ImplDecl.WellTyped P B id) :
    ImplDecl.WellTyped P' B id := by
  obtain ⟨cd, hc, hm, hs, hk, ha, hb, hsup⟩ := hi
  refine ⟨cd, h.classes _ _ hc, hm, hs, fun rsI hI => (hk rsI hI).ofExtends h, ha.ofExtends h, fun m ms hms => ?_,
    fun s hs' => let ⟨u, hu, ht⟩ := hsup s hs'; ⟨u, hu, fun rsI hI => (ht rsI hI).ofExtends h hf hwf⟩⟩
  obtain ⟨body, hbody, hn, ht⟩ := hb m ms hms
  exact ⟨body, hbody, hn, fun rsI hI => TelBodyTyR.ofExtends h hf hwf (ht rsI hI)⟩

theorem SignatureScoped.ofExtends (h : P.Extends P') {C ne t} (hs : SignatureScoped P C ne t) :
    SignatureScoped P' C ne t :=
  ⟨hs.1, hs.2.1, hs.2.2.1.ofExtends h, hs.2.2.2.ofExtends h⟩

theorem SignatureScopedR.ofExtends (h : P.Extends P') {ks C ne t}
    (hs : SignatureScopedR P ks C ne t) : SignatureScopedR P' ks C ne t :=
  ⟨hs.1,hs.2.1,hs.2.2.1.ofExtends h,hs.2.2.2.ofExtends h⟩

theorem Def.Scoped.ofExtends (h : P.Extends P') {d : Def} (hd : d.Scoped P) : d.Scoped P' :=
  ⟨hd.1, SignatureScopedR.ofExtends h hd.2.1, hd.2.2⟩

theorem ConDecl.Scoped.ofExtends (h : P.Extends P') {cd : ConDecl} (hd : cd.Scoped P) : cd.Scoped P' :=
  fun a ha => ⟨(hd a ha).1, (hd a ha).2.1.ofExtends h, (hd a ha).2.2.ofExtends h⟩

theorem OpDecl.Scoped.ofExtends (h : P.Extends P') {od : OpDecl} (hd : od.Scoped P) : od.Scoped P' :=
  ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.ofExtends h⟩

theorem ClassDecl.Scoped.ofExtends (h : P.Extends P') {cl : ClassDecl} (hd : cl.Scoped P) : cl.Scoped P' :=
  fun m ms hm => ⟨(hd m ms hm).1, (hd m ms hm).2.ofExtends h⟩

/-- 実装の整形式は型クラスの lookup を読むので、型クラスが P にある実装について移す。 -/
theorem ImplDecl.Scoped.ofExtends (h : P.Extends P') {id : ImplDecl} (hc : (P.classes id.cls).isSome)
    (hd : id.Scoped P) : id.Scoped P' := by
  obtain ⟨cd0, hc0⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  refine ⟨h1, h2, h3.ofExtends h, h4.ofExtends h, fun a ha => (h5 a ha).ofExtends h, h6, ?_⟩
  intro cd m ms body hc' hm hb
  have : cd = cd0 := Option.some.inj (hc'.symm.trans (h.classes _ _ hc0))
  subst this
  exact h7 cd m ms body hc0 hm hb

/-- 旧宣言の格納された宣言（関数・構成子・操作・型クラス・実装）の整形式、P' の外部宣言の表の整形式、追加宣言の
義務から、P' の整形式を得る。旧宣言の実装はその型クラスを P に持つ。外部宣言の表の整形式は P' の宣言表の上で受け、
P の上の整形式を要求しない。外部宣言の型が P' で加えた data を使ってもよいためである。 -/
theorem Program.WellFormed.compose_external {B} (h : P.Extends P')
    (himpls : ∀ i id, P.impls i = some id → (P.classes id.cls).isSome)
    (hdefs : ∀ f d, P.defs f = some d → d.Scoped P)
    (hcons : ∀ c cd, P.cons c = some cd → P.DataArity cd.data cd.ntys ∧ cd.Scoped P)
    (hops : ∀ o od, P.ops o = some od → od.Scoped P)
    (hclasses : ∀ cl cd, P.classes cl = some cd → cd.Scoped P)
    (hscoped : ∀ i id, P.impls i = some id → id.Scoped P)
    (hext : P'.ExternalWF) (hadd : Program.Additions P P' B) : P'.WellFormed where
  defs f d hd := by
    cases hp : P.defs f with
    | none => exact (hadd.defs f d hp hd).2
    | some d0 =>
      have := Option.some.inj ((h.defs f d0 hp).symm.trans hd)
      subst this
      exact (hdefs f d0 hp).ofExtends h
  cons c cd hc := by
    cases hp : P.cons c with
    | none => exact hadd.cons c cd hp hc
    | some cd0 =>
      have := Option.some.inj ((h.cons c cd0 hp).symm.trans hc)
      subst this
      exact ⟨h.dataArity (hcons c cd0 hp).1, (hcons c cd0 hp).2.ofExtends h⟩
  ops o od ho := by
    cases hp : P.ops o with
    | none => exact hadd.ops o od hp ho
    | some od0 =>
      have := Option.some.inj ((h.ops o od0 hp).symm.trans ho)
      subst this
      exact (hops o od0 hp).ofExtends h
  classes cl cd hc := by
    cases hp : P.classes cl with
    | none => exact hadd.classes cl cd hp hc
    | some cd0 =>
      have := Option.some.inj ((h.classes cl cd0 hp).symm.trans hc)
      subst this
      exact (hclasses cl cd0 hp).ofExtends h
  impls i id hi := by
    cases hp : P.impls i with
    | none => exact (hadd.impls i id hp hi).2
    | some id0 =>
      have := Option.some.inj ((h.impls i id0 hp).symm.trans hi)
      subst this
      exact (hscoped i id0 hp).ofExtends h (himpls i id0 hp)
  metadata := hadd.metadata
  external := hext
  logic := hadd.logic

/-- 旧宣言の整形式と追加宣言の義務から、P' の整形式を得る。旧宣言の実装はその型クラスを P に持つ。 -/
theorem Program.WellFormed.compose {B} (h : P.Extends P') (himpls : ∀ i id, P.impls i = some id → (P.classes id.cls).isSome)
    (hwf : P.WellFormed) (hadd : Program.Additions P P' B) : P'.WellFormed :=
  Program.WellFormed.compose_external h himpls hwf.defs hwf.cons hwf.ops hwf.classes hwf.impls
    (hwf.external.ofExtends h) hadd

/-- 旧宣言の効果の検査と追加宣言の義務から、P' の効果の検査を得る。 -/
theorem Program.EffectsOk.compose {B} (h : P.Extends P') (hok : P.EffectsOk B)
    (hadd : Program.Additions P P' B) : P'.EffectsOk B := by
  obtain ⟨h1, h2, h3⟩ := hok
  refine ⟨fun l os o hl ho => ?_, fun o od ho => ?_, fun l os hl => ?_⟩
  · cases hp : P.effects l with
    | none => exact hadd.effectOps l os o hp hl ho
    | some os0 =>
      have := Option.some.inj ((h.effects l os0 hp).symm.trans hl)
      subst this
      obtain ⟨od, hod, he⟩ := h1 l os0 o hp ho
      exact ⟨od, h.ops o od hod, he⟩
  · cases hp : P.ops o with
    | none => exact hadd.opEffects o od hp ho
    | some od0 =>
      have := Option.some.inj ((h.ops o od0 hp).symm.trans ho)
      subst this
      obtain ⟨os, hos, hm⟩ := h2 o od0 hp
      exact ⟨os, h.effects _ os hos, hm⟩
  · cases hp : P.effects l with
    | none => exact hadd.builtinEffects l os hp hl
    | some os0 => exact h3 l os0 hp

/-! ## 変性の検査 -/

mutual
  /-- 両方向の位置で通る出現は、どの向きの位置でも通る。 -/
  theorem Ty.VarianceOK.of_both {Q : Program} {vs : List Variance} {a : Ty}
      (hv : a.VarianceOK Q vs .both) (q : Polarity) : a.VarianceOK Q vs q := by
    match a with
    | .tvar i =>
      obtain ⟨v, hi, ha⟩ := hv
      refine ⟨v, hi, ?_⟩
      cases v <;> simp_all [Variance.accepts]
    | .data d as => exact varianceArgsOK_of_both (vs := vs) (as := as) hv q
    | .list a | .lazy a | .refined a _ => exact Ty.VarianceOK.of_both (a := a) hv q
    | .dependentFn t => exact Tel.VarianceOK.of_both (t := t) hv q
    | .fn _ ps r e => exact ⟨varianceTysOK_of_both (as := ps) hv.1 q.flip, Ty.VarianceOK.of_both hv.2.1 q, by cases e; exact hv.2.2⟩
    | .map k a => exact ⟨hv.1, Ty.VarianceOK.of_both hv.2 q⟩
    | .reference _ | .set _ | .dict _ _ | .cont _ _ _ | .tapp _ _ | .external _ _ => exact hv
    | .base _ | .opaque _ _ | .bytes | .ctor _ | .scoped _ _ _ | .pathBases | .scopePattern _ => trivial
  theorem Tel.VarianceOK.of_both {Q : Program} {vs : List Variance} {t : Tel}
      (hv : t.VarianceOK Q vs .both) (q : Polarity) : t.VarianceOK Q vs q := by
    match t with
    | .done r e => exact ⟨Ty.VarianceOK.of_both hv.1 q, by cases e; exact hv.2⟩
    | .param _ a t => exact ⟨Ty.VarianceOK.of_both hv.1 q.flip, Tel.VarianceOK.of_both hv.2 q⟩
  theorem varianceTysOK_of_both {Q : Program} {vs : List Variance} {as : List Ty}
      (hv : varianceTysOK Q vs .both as) (q : Polarity) : varianceTysOK Q vs q as := by
    match as with
    | [] => trivial
    | a :: as => exact ⟨Ty.VarianceOK.of_both hv.1 q, varianceTysOK_of_both hv.2 q⟩
  theorem varianceArgsOK_of_both {Q : Program} {vs ws : List Variance} {as : List Ty}
      (hv : varianceArgsOK Q vs .both ws as) (q : Polarity) : varianceArgsOK Q vs q ws as := by
    match ws, as with
    | [], [] => trivial
    | w :: ws, a :: as =>
      rw [varianceArgsOK, Polarity.both_compose] at hv
      exact ⟨Ty.VarianceOK.of_both hv.1 _, varianceArgsOK_of_both hv.2 q⟩
    | [], _ :: _ | _ :: _, [] => exact hv.elim
end

/-- 不変の列で通る引数の出現は、同じ長さのどの変性の列でも通る。 -/
theorem varianceArgsOK_of_invariant {Q : Program} {vs : List Variance} {p : Polarity} :
    ∀ {ws : List Variance} {as : List Ty},
      varianceArgsOK Q vs p (List.replicate ws.length .invariant) as → varianceArgsOK Q vs p ws as
  | [], [], _ => trivial
  | w :: ws, a :: as, hv => by
    simp only [List.length_cons, List.replicate_succ, varianceArgsOK, Polarity.compose] at hv
    exact ⟨Ty.VarianceOK.of_both hv.1 _, varianceArgsOK_of_invariant hv.2⟩
  | [], _ :: _, hv | _ :: _, [], hv => by simp [varianceArgsOK] at hv

mutual
  theorem Ty.VarianceOK.ofExtends (h : P.Extends P') {vs : List Variance} {p : Polarity} {a : Ty}
      (hv : a.VarianceOK P vs p) : a.VarianceOK P' vs p := by
    match a with
    | .tvar _ => exact hv
    | .data d as =>
      have hv' := varianceArgsOK_ofExtends h (ws := P.varianceFor d as.length) (as := as) hv
      rcases h.variance d as.length with he | he
      · simp only [Ty.VarianceOK]
        rw [he]; exact hv'
      · rw [he] at hv'
        simp only [Ty.VarianceOK]
        exact varianceArgsOK_of_invariant (by simpa using hv')
    | .list a | .lazy a | .refined a _ => exact Ty.VarianceOK.ofExtends h (a := a) hv
    | .dependentFn t => exact Tel.VarianceOK.ofExtends h (t := t) hv
    | .fn _ ps r e =>
      exact ⟨varianceTysOK_ofExtends h hv.1, Ty.VarianceOK.ofExtends h hv.2.1, by cases e; exact varianceTysOK_ofExtends h hv.2.2⟩
    | .map k a => exact ⟨Ty.VarianceOK.ofExtends h hv.1, Ty.VarianceOK.ofExtends h hv.2⟩
    | .reference a | .set a | .dict _ a => exact Ty.VarianceOK.ofExtends h (a := a) hv
    | .cont a b e =>
      exact ⟨Ty.VarianceOK.ofExtends h hv.1, Ty.VarianceOK.ofExtends h hv.2.1, by cases e; exact varianceTysOK_ofExtends h hv.2.2⟩
    | .tapp i as => exact ⟨hv.1, varianceTysOK_ofExtends h hv.2⟩
    | .external _ as => exact varianceTysOK_ofExtends h (as := as) hv
    | .base _ | .opaque _ _ | .bytes | .ctor _ | .scoped _ _ _ | .pathBases | .scopePattern _ => trivial
  theorem Tel.VarianceOK.ofExtends (h : P.Extends P') {vs : List Variance} {p : Polarity} {t : Tel}
      (hv : t.VarianceOK P vs p) : t.VarianceOK P' vs p := by
    match t with
    | .done r e => exact ⟨Ty.VarianceOK.ofExtends h hv.1, by cases e; exact varianceTysOK_ofExtends h hv.2⟩
    | .param _ a t => exact ⟨Ty.VarianceOK.ofExtends h hv.1, Tel.VarianceOK.ofExtends h hv.2⟩
  theorem varianceTysOK_ofExtends (h : P.Extends P') {vs : List Variance} {p : Polarity} {as : List Ty}
      (hv : varianceTysOK P vs p as) : varianceTysOK P' vs p as := by
    match as with
    | [] => trivial
    | a :: as => exact ⟨Ty.VarianceOK.ofExtends h hv.1, varianceTysOK_ofExtends h hv.2⟩
  theorem varianceArgsOK_ofExtends (h : P.Extends P') {vs ws : List Variance} {p : Polarity} {as : List Ty}
      (hv : varianceArgsOK P vs p ws as) : varianceArgsOK P' vs p ws as := by
    match ws, as with
    | [], [] => trivial
    | w :: ws, a :: as => exact ⟨Ty.VarianceOK.ofExtends h hv.1, varianceArgsOK_ofExtends h hv.2⟩
    | [], _ :: _ | _ :: _, [] => exact hv.elim
end

theorem Program.ParamOccursInFields.ofExtends (h : P.Extends P') {d i} (ho : P.ParamOccursInFields d i) :
    P'.ParamOccursInFields d i := by
  obtain ⟨c, cd, a, hc, rest⟩ := ho
  exact ⟨c, cd, a, h.cons _ _ hc, rest⟩

theorem Program.DataInfoVariance.ofExtends (h : P.Extends P') {d info} (hv : P.DataInfoVariance d info) :
    P'.DataInfoVariance d info :=
  ⟨hv.1, fun i v hi hn => hv.2.1 i v hi (fun ho => hn (ho.ofExtends h)),
    fun a ha => (hv.2.2.1 a ha).ofExtends h, fun item hm => (hv.2.2.2 item hm).ofExtends h⟩

/-- 旧宣言の変性の検査と追加宣言の義務から、P' の変性の検査を得る。 -/
theorem Program.VarianceValid.compose {B} (h : P.Extends P') (hv : P.VarianceValid)
    (hadd : Program.Additions P P' B) : P'.VarianceValid := by
  rw [Program.varianceValid_iff] at hv ⊢
  refine ⟨fun d info hi => ?_, fun c cd hc => ?_⟩
  · cases hp : P.dataInfo d with
    | none => exact hadd.dataVariance d info hp hi
    | some info0 =>
      have := Option.some.inj ((h.dataInfo d info0 hp).symm.trans hi)
      subst this
      exact (hv.1 d info0 hp).ofExtends h
  · cases hp : P.cons c with
    | none => exact hadd.conVariance c cd hp hc
    | some cd0 =>
      have := Option.some.inj ((h.cons c cd0 hp).symm.trans hc)
      subst this
      have hd : P.HasData cd0.data := Or.inl ⟨c, cd0, hp, rfl⟩
      have hinfo := h.dataInfoOld cd0.data hd
      have hvar : P'.varianceFor cd0.data cd0.ntys = P.varianceFor cd0.data cd0.ntys := by
        simp only [Program.varianceFor, hinfo]
      obtain ⟨h1, h2⟩ := hv.2 c cd0 hp
      refine ⟨fun info hi => h1 info (hinfo ▸ hi), fun a ha => ?_⟩
      obtain ⟨ha1, ha2, ha3⟩ := h2 a ha
      exact ⟨ha1.ofExtends h, ha2.ofExtends h, hvar ▸ ha3.ofExtends h⟩

/-! ## 旧宣言の移送と合成 -/

theorem Program.extends_typing {P P' : Program} {B : Builtins} :
    Program.ExtendsTypingStatement P P' B :=
  fun h hf hwf => ⟨fun _ _ _ _ _ _ _ hv => hv.ofExtends h hf hwf,
    fun _ _ _ _ _ _ _ _ _ _ hm => hm.ofExtends h hf hwf⟩

/-- 文脈の宣言を持つ入力に対する、型付けの移送の系。 -/
theorem Program.extends_typing_declared_context {P P' : Program} {B : Builtins}
    (h : P.Extends P') (hf : Program.FreshEffects P P' B) (hwf : P.WellFormed) :
    (∀ Ψ Q C Γ Φ v a, Ctx.Declared P C Γ → HasTypeVQ P B Ψ Q C Γ Φ v a →
      HasTypeVQ P' B Ψ Q C Γ Φ v a) ∧
    (∀ Ψ Q C Γ Φ R m a ε Δ, Ctx.Declared P C Γ → HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ →
      HasTypeCQ P' B Ψ Q C Γ Φ R m a ε Δ) := by
  have ht := Program.extends_typing (P := P) (P' := P') (B := B) h hf hwf
  exact ⟨fun Ψ Q C Γ Φ v a _ hv => ht.1 Ψ Q C Γ Φ v a hv,
    fun Ψ Q C Γ Φ R m a ε Δ _ hm => ht.2 Ψ Q C Γ Φ R m a ε Δ hm⟩

theorem Program.extends_declaration {P P' : Program} {B : Builtins} :
    Program.ExtendsDeclarationStatement P P' B :=
  fun h hf hwf => ⟨fun _ _ hd => hd.ofExtends h hf hwf, fun _ _ hi => hi.ofExtends h hf hwf⟩

theorem Program.compose {P P' : Program} {B : Builtins} :
    Program.ComposeStatement P P' B := by
  intro hwt hwf hok h hadd
  have hf := hadd.freshEffects
  refine ⟨⟨hwt.variance.compose h hadd, hwt.external.ofExtends h, fun f d hd => ?_, fun i id hi => ?_⟩,
    hwf.compose h (fun i id hi => by obtain ⟨cd, hc, -⟩ := hwt.impls i id hi; simp [hc]) hadd, hok.compose h hadd⟩
  · cases hp : P.defs f with
    | none => exact (hadd.defs f d hp hd).1
    | some d0 =>
      have := Option.some.inj ((h.defs f d0 hp).symm.trans hd)
      subst this
      exact (hwt.defs f d0 hp).ofExtends h hf hwf
  · cases hp : P.impls i with
    | none => exact (hadd.impls i id hp hi).1
    | some id0 =>
      have := Option.some.inj ((h.impls i id0 hp).symm.trans hi)
      subst this
      exact (hwt.impls i id0 hp).ofExtends h hf hwf

end
end Benitoite.Release.Refinement
