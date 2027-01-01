import Benitoite.Release.Refinement.TypeSubstTypingComps

/-! # 型の代入と型付け: 外部の呼出しとハンドラ

型の代入の下で外部の呼出し・ハンドラ・節の型付けの各構成子が保たれる場合の補題を置く。
-/

namespace Benitoite.Release.Refinement.S02Internal
variable {P : Program} {B : Builtins}

theorem case_C_External :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {f : ExternalFunctionId} {d : ExternalSignature} {ts : List Ty} {vs : List Val} {a : Ty} {e : Eff},
  P.externalFunction f = some d →
    ExternalSignature.WF P d →
      ExternalCallAdmissible P B C d ts →
        HasTypeTelArgsQ P B Ψ Q C Γ Φ vs (Tel.bind (typeEnv ts) d.parameters) a e →
          ArgsGoal P B Ψ Q C Γ Φ vs (Tel.bind (typeEnv ts) d.parameters) a e →
            CGoal P B Ψ Q C Γ Φ R (Comp.externalCall f ts vs) a e Δ := by
  intro Ψ Q C Γ Φ Δ R f ext ts vs a e hl hw ha hargs ia C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hts := ha.types_nil hw
  subst ts
  have adm : ExternalCallAdmissible P B C1 ext [] := by
    refine ⟨by simp [hw.monomorphic],⟨by simp [hw.kinds],?_⟩,⟨by simp [hw.monomorphic],?_⟩,?_,ha.signatureRanges⟩
    · intro i a k h; cases h
    · intro i a k h; cases h
    · intro a h; cases h
  have ha' := ia rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq
  have comm := instantiatedTel_substAt hw.annotation.wf [] [] (by simp)
    hw.sourceTelRows C1.length us fs
  simp only [instantiatedTel,List.map_nil] at comm
  have henv : typeEnv [] = typeEnvAt 0 [] [] := rfl
  rw [henv,comm,←henv] at ha' 
  simpa only [Comp.substTyAt,List.map_nil,Val.substTyAtList_eq_map] using
    (HasTypeCQ.C_External (R := R.map (Ty.substAt C1.length us fs)) (Δ := Δ.map (Option.map (BuilderKind.substAt C1.length us fs))) hl hw adm ha')

theorem case_C_IssuePathBases :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  (b : Benitoite.Release.PrimName) (sg : PrimSig),
  B.sig b = some sg →
    sg.kind = PrimKind.pathBases →
      sg.opEff = some processEnvironmentEff →
        sg.params = [] →
          sg.ret = Ty.pathBases →
            sg.eff = Eff.single processEnvironmentEff →
              CGoal P B Ψ Q C Γ Φ R (Comp.issuePathBases b) Ty.pathBases (Eff.single processEnvironmentEff) Δ := by
  intro Ψ Q C Γ Φ Δ R b sg hl hk ho hp hr he C0 C1 us fs Q' hC hf hi hc hq
  rcases hc with rfl | ⟨nr,nt,ne,nv,hsc⟩
  · simp [Comp.substTyAt,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm,
      Eff.substAt,substRowAt,Eff.bind,Eff.rawBind,Eff.single,typeEnvAt,
      instAtoms_nil,substAtoms_nil,rowFails,rawBindTys,Eff.norm,Ty.normTys]
    exact .C_IssuePathBases b sg hl hk ho hp hr he
  · cases hsc

theorem case_C_CheckAt :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {kind : Benitoite.Scope.Domain.Kind} {name : Benitoite.Release.OpaqueName} {shape : ResultShape} {bases : Option Val}
  {pattern input : Val} {index : RangeIx},
  AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index →
    AtGoal P B Ψ Q C Γ Φ kind name shape bases pattern input index →
      CGoal P B Ψ Q C Γ Φ R (Comp.checkAt kind name shape bases pattern input index)
        (Ty.data shape.owner [Ty.scoped name kind index, shape.errorType]) Eff.empty Δ := by
  intro Ψ Q C Γ Φ Δ R kind name shape bases pattern input index ha ia C0 C1 us fs Q' hC hf hi hc hq
  subst C
  cases bases
  all_goals
    have hs : shape.Declared P := by cases ha <;> assumption
    have he : substTypeAt C1.length us fs shape.errorType = shape.errorType := by
      rw [hs.errorType_eq]
      rfl
    have hsh : {shape with errorType := substTypeAt C1.length us fs shape.errorType} = shape := by
      rw [he]
    have htype : (Ty.data shape.owner [Ty.scoped name kind index,shape.errorType]).substAt C1.length us fs =
        Ty.data shape.owner [Ty.scoped name kind index,shape.errorType] := by
      simp only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm,Ty.normTys,rawBindTys,
        typeEnvAt,RangeIx.inst_nil]
      change Ty.data shape.owner [Ty.scoped name kind index,substTypeAt C1.length us fs shape.errorType] = _
      rw [he]
    have hout := ia rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq
    simpa only [Comp.substTyAt,hsh,htype,Eff.substAt_empty,Option.map_none,Option.map_some] using
      HasTypeCQ.C_CheckAt (R := R.map (Ty.substAt C1.length us fs))
        (Δ := Δ.map (Option.map (BuilderKind.substAt C1.length us fs))) hout

theorem case_C_Sub :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m : Comp} {a b : Ty} {ε ε' : Eff} {vs : List VClaim},
  HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ →
    Ty.LeQ P [] (Ctx.scope P Γ vs) Γ Φ a b →
      Eff.Covers Γ Φ ε' ε →
        Ty.WF 0 (List.length C) (List.length Γ) b →
          Ty.Sorted Γ b → Ty.Declared P C Γ b →
            (∀ x ∈ vs, HasTypeVQ P B Ψ Q C Γ Φ x.v x.d) → VClaims.SubOk P Γ Φ vs →
              (∀ x ∈ vs, x.v.toTerm? = some x.t) → CGoal P B Ψ Q C Γ Φ R m a ε Δ →
                (∀ x ∈ vs, VGoal P B Ψ Q C Γ Φ x.v x.d) → CGoal P B Ψ Q C Γ Φ R m b ε' Δ := by
  intro Ψ Q C Γ Φ Δ R m a b e e' vs _ hl he hw hs hd _ hsub htv ih ihs C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha := (Ty.Annotation.mk hw hs hd).substAt hf hi
  obtain ⟨hj, hsub', htv'⟩ := claims_substAt hf hi hq (claims_code hc) ihs hsub htv
  exact .C_Sub (ih rfl hf hi hc hq) (hl.substAt_scope _ _ _ hi.typeKinds.ordinary)
    (he.substAt _ _ _) ha.wf ha.sorted ha.declared hj hsub' htv'

theorem case_C_Eff :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m : Comp} {a : Ty} {ε ε' : Eff},
  HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ →
    Eff.Covers Γ Φ ε' ε → CGoal P B Ψ Q C Γ Φ R m a ε Δ → CGoal P B Ψ Q C Γ Φ R m a ε' Δ := by
  intro Ψ Q C Γ Φ Δ R m a e e' hv he ih C0 C1 us fs Q' hC hf hi hc hq
  exact .C_Eff (ih hC hf hi hc hq) (he.substAt _ _ _)

theorem case_Args_done :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {a : Ty} {e : EffR},
  Ty.Annotation P C Γ (Ty.dependentFn (Tel.done a e)) → ArgsGoal P B Ψ Q C Γ Φ [] (Tel.done a e) a e := by
  intro Ψ Q C Γ Φ a e ha C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha' := Tel.annotation_substAt hf hi ha
  simpa only [Tel.substAt,Tel.bind,Tel.rawBind,Tel.norm,Ty.substAt,substTypeAt,Ty.bind,
    Eff.substAt,substRowAt,Eff.bind,List.map_nil] using HasTypeTelArgsQ.done ha' 

theorem case_Args_param :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {name : String} {a : Ty}
  {rest : Tel} {v : Val} {vs : List Val} {r : Ty} {e : Eff},
  Ty.Annotation P C Γ a →
    HasTypeVQ P B Ψ Q C Γ Φ v a →
      HasTypeTelArgsQ P B Ψ Q C Γ Φ vs (Tel.bind (Tel.argumentsEnv v) rest) r e →
        VGoal P B Ψ Q C Γ Φ v a →
          ArgsGoal P B Ψ Q C Γ Φ vs (Tel.bind (Tel.argumentsEnv v) rest) r e →
            ArgsGoal P B Ψ Q C Γ Φ (v :: vs) (Tel.param name a rest) r e := by
  intro Ψ Q C Γ Φ name a rest v vs r e ha hv hs ihv ihs C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha' := ha.substAt hf hi
  have hv' := ihv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq
  have hs' := ihs rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq
  have out := HasTypeTelArgsQ.param (name := name) (rest := Tel.bind (typeEnvAt C1.length us fs).up rest) ha' hv'
    (by simpa only [Tel.open_typeSubst] using hs')
  simpa only [List.map_cons,Tel.substAt,Tel.bind,Tel.rawBind,Tel.norm,Ty.substAt,substTypeAt,Ty.bind] using out

theorem case_Body_done :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {a : Ty} {e : Eff}
  {body : Comp},
  HasTypeCQ P B Ψ Q C Γ Φ (some a) body a e →
    CGoal P B Ψ Q C Γ Φ (some a) body a e [] → BodyGoal P B Ψ Q C Γ Φ (Tel.done a e) body := by
  intro Ψ Q C Γ Φ a e body hb ih C0 C1 us fs Q' hC hf hi hc hq
  exact .done (ih hC hf hi hc hq)

theorem case_Body_param :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {name : String} {a : Ty}
  {rest : Tel} {body : Comp},
  TelBodyTy P B Ψ Q C (Γ.extend a) (List.map Pred.lift Φ) rest body →
    BodyGoal P B Ψ Q C (Γ.extend a) (List.map Pred.lift Φ) rest body →
      BodyGoal P B Ψ Q C Γ Φ (Tel.param name a rest) body := by
  intro Ψ Q C Γ Φ name a rest body hb ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hb' := ih rfl hf hi hc hq
  simp only [] at hb'
  rw [Ctx.bindTypes_extend hi] at hb'
  simpa only [Ty.substAt, substTypeAt, Ty.bind, Tel.substAt, Tel.bind, Tel.rawBind, Tel.norm, typeEnvAt_up,
    map_typeImages_shiftV_closed hi.typeWF, map_rowImages_shiftV_closed hi.rowWF] using
    TelBodyTy.param (name := name) hb' 

theorem case_Capture_mk :
∀ {Ψ : StoreTy} {R : Option Ty} {Γ : Ctx} {Φ : List Pred} {cap : Capture} {vs : List VClaim},
  Ctx.CaptureWF 0 0 Γ →
    cap.values.length = List.length Γ →
      (∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → ∃ v, cap.values[i]? = some (some v)) →
        (∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ty.CaptureSorted Γ a ∧ Ty.CaptureDeclared P [] Γ a) →
          (∀ (p : Pred), p ∈ Φ → Pred.WF (List.length Γ) p ∧ Pred.Sorted Γ none p ∧ Pred.Declared P [] Γ none p) →
            (∀ (ov : Option Val), ov ∈ cap.values → ∀ (v : Val), ov = some v → v.Ground) →
              (∀ (i : Nat) (a : Ty),
                  Γ[i]? = some (some a) → ImageOk P B Ψ Benitoite.Release.Qempty [] [] [] R cap.env i a) →
                (∀ (p : Pred), p ∈ Γ.facts ++ Φ → Entails [] (Ctx.scope P [] vs).closedPart [] []
                    (predBind (valEnv cap.env).values p)) →
                  (∀ x ∈ vs, HasTypeVQ P B Ψ Benitoite.Release.Qempty [] [] [] x.v x.d) → VClaims.SubOk P [] [] vs →
                    (∀ x ∈ vs, x.v.toTerm? = some x.t) →
                      (∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → True) → CaptureOk P B Ψ R Γ Φ cap := by
  intros
  apply CaptureOk.mk <;> assumption

theorem case_Closure_mk :
∀ {Ψ : StoreTy} {cap : Capture} {code : Comp} {Γ : Ctx} {Φ : List Pred} {t : Tel},
  CaptureOk P B (hideBuilders Ψ) none Γ Φ cap →
    TelBodyTy P B (hideBuilders Ψ) Benitoite.Release.Qempty [] (hideConts Γ) Φ t code →
      Ty.Annotation P [] (hideConts Γ) (Ty.dependentFn t) →
        Ty.Annotation P [] [] (Ty.dependentFn (cap.closeTel t)) →
          CaptureOk P B (hideBuilders Ψ) none Γ Φ cap →
            BodyGoal P B (hideBuilders Ψ) Benitoite.Release.Qempty [] (hideConts Γ) Φ t code →
              DependentClosureTy P B Ψ (Closure.mk cap code) (cap.closeTel t) := by
  intros
  apply DependentClosureTy.mk <;> assumption

theorem case_Witness_plain :
∀ {Ψ : StoreTy} {o : Benitoite.Release.OpaqueName} {k : Benitoite.Scope.Domain.Kind} {range : RangeExpr}
  {snapshot : Option PathEnv} {target : Benitoite.Scope.Domain.Target},
  B.valKind o = some k →
    B.valContent o = none →
      target.kind = k → SnapshotMem snapshot k range target → target.WF →
        CheckedWitness P B Ψ o k range snapshot target none := by
  intros
  apply CheckedWitness.plain <;> assumption

theorem case_Witness_request :
∀ {Ψ : StoreTy} {o : Benitoite.Release.OpaqueName} {range : RangeExpr} {snapshot : Option PathEnv}
  {target : Benitoite.Scope.Domain.Target} {req : Val} {T : Ty},
  B.valKind o = some Benitoite.Scope.Domain.Kind.endpoint →
    B.valContent o = some T →
      HasTypeVQ P B Ψ Benitoite.Release.Qempty [] [] [] req T.norm →
        groundVal req = true →
          req.reqTarget = some target →
            SnapshotMem snapshot Benitoite.Scope.Domain.Kind.endpoint range target →
              VGoal P B Ψ Benitoite.Release.Qempty [] [] [] req T.norm →
                CheckedWitness P B Ψ o Benitoite.Scope.Domain.Kind.endpoint range snapshot target (some req) := by
  intros
  apply CheckedWitness.request <;> assumption

theorem case_At_mk :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {kind : Benitoite.Scope.Domain.Kind} {name : Benitoite.Release.OpaqueName} {shape : ResultShape} {bases : Option Val}
  {pattern input : Val} {index : RangeIx} {inputTy : Ty},
  ResultShape.Declared P shape →
    B.valKind name = some kind →
      (∀ (v : Val), bases = some v → HasTypeVQ P B Ψ Q C Γ Φ v Ty.pathBases) →
        HasTypeVQ P B Ψ Q C Γ Φ pattern (Ty.scopePattern kind) →
          inputTy = Ty.base Benitoite.Release.BaseTy.string ∧ B.valContent name = none ∨
              B.valContent name = some inputTy ∧ Ty.WF 0 0 0 inputTy ∧ Ty.RowsIn (fun x => x < 0) inputTy →
            HasTypeVQ P B Ψ Q C Γ Φ input inputTy.norm →
              RangeIx.WF 0 index →
                (∀ (r : RangeExpr), index = RangeIx.fixed r → r.WF ∧ r.Canonical ∧ r.FitsKind kind) →
                  (∀ (v : Val), bases = some v → VGoal P B Ψ Q C Γ Φ v Ty.pathBases) →
                    VGoal P B Ψ Q C Γ Φ pattern (Ty.scopePattern kind) →
                      VGoal P B Ψ Q C Γ Φ input inputTy.norm →
                        AtGoal P B Ψ Q C Γ Φ kind name shape bases pattern input index := by
  intro Ψ Q C Γ Φ kind name shape bases pattern input index inputTy hs hk hb hp ht hv hw hr ib ip iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hv' := iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq
  have hfixed : inputTy.substAt C1.length us fs = inputTy.norm := by
    rcases ht with ⟨rfl,_⟩ | ⟨_,hw,hrows⟩
    · rfl
    · exact Ty.substAt_local_rowfree us fs inputTy hw hrows (by omega)
  rw [Ty.substAt_norm_source,hfixed] at hv'
  refine .mk hs hk ?_ (ip rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.1)) hq) ht hv' hw hr
  intro v hv
  obtain ⟨w,hew,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ib w hew rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => by
    simpa only [hew,Nat.add_zero] using h.1)) hq

theorem case_At_text :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {kind : Benitoite.Scope.Domain.Kind} {name : Benitoite.Release.OpaqueName} {shape : ResultShape} {bases : Option Val}
  {pattern input : Val} {index : RangeIx} {inputTy : Ty},
  ResultShape.Declared P shape →
    B.valKind name = some kind →
      (∀ (v : Val), bases = some v → HasTypeVQ P B Ψ Q C Γ Φ v Ty.pathBases) →
        HasTypeVQ P B Ψ Q C Γ Φ pattern (Ty.base Benitoite.Release.BaseTy.string) →
          inputTy = Ty.base Benitoite.Release.BaseTy.string ∧ B.valContent name = none ∨
              B.valContent name = some inputTy ∧ Ty.WF 0 0 0 inputTy ∧ Ty.RowsIn (fun x => x < 0) inputTy →
            HasTypeVQ P B Ψ Q C Γ Φ input inputTy.norm →
              RangeIx.WF 0 index →
                (∀ (r : RangeExpr), index = RangeIx.fixed r → r.WF ∧ r.Canonical ∧ r.FitsKind kind) →
                  (∀ (v : Val), bases = some v → VGoal P B Ψ Q C Γ Φ v Ty.pathBases) →
                    VGoal P B Ψ Q C Γ Φ pattern (Ty.base Benitoite.Release.BaseTy.string) →
                      VGoal P B Ψ Q C Γ Φ input inputTy.norm →
                        AtGoal P B Ψ Q C Γ Φ kind name shape bases pattern input index := by
  intro Ψ Q C Γ Φ kind name shape bases pattern input index inputTy hs hk hb hp ht hv hw hr ib ip iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hv' := iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq
  have hfixed : inputTy.substAt C1.length us fs = inputTy.norm := by
    rcases ht with ⟨rfl,_⟩ | ⟨_,hw,hrows⟩
    · rfl
    · exact Ty.substAt_local_rowfree us fs inputTy hw hrows (by omega)
  rw [Ty.substAt_norm_source,hfixed] at hv'
  refine .text hs hk ?_ (ip rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.1)) hq) ht hv' hw hr
  intro v hv
  obtain ⟨w,hew,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ib w hew rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => by
    simpa only [hew,Nat.add_zero] using h.1)) hq

theorem case_Arms_nil :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {obs : Option Benitoite.Release.Refinement.Term} {a b : Ty} {ε : Eff},
  Ty.Annotation P C Γ b → ArmsGoal P B Ψ Q C Γ Φ R obs [] a b ε Δ := by
  intro Ψ Q C Γ Φ Δ R obs a b e hb C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .nil (hb.substAt hf hi)

theorem case_Arms_plain :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {obs : Option Benitoite.Release.Refinement.Term} {alts : List Benitoite.Release.Alt} {body : Comp} {arms : List Arm}
  {a b : Ty} {ε : Eff} {δ : List Ty} {links : List FieldLink},
  AltsTy P alts a δ →
    LinksValid alts δ.length links →
    FactsWF P C (bindParams Γ δ) (fieldFacts δ.length obs links) →
    FactsWF P C Γ (pathFacts obs (matchedTests alts ++ excludedTests alts)) →
      HasTypeCQ P B Ψ Q C (bindParams Γ δ) (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
          (Option.map (Ty.shiftV δ.length 0) R) body (Ty.shiftV δ.length 0 b) (Eff.shiftV δ.length 0 ε)
          (localExtend δ.length Δ) →
        HasTypeArmsQ P B Ψ Q C Γ (pathFacts obs (excludedTests alts) ++ Φ) R obs arms a b ε Δ →
          CGoal P B Ψ Q C (bindParams Γ δ) (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
              (Option.map (Ty.shiftV δ.length 0) R) body (Ty.shiftV δ.length 0 b) (Eff.shiftV δ.length 0 ε)
              (localExtend δ.length Δ) →
            ArmsGoal P B Ψ Q C Γ (pathFacts obs (excludedTests alts) ++ Φ) R obs arms a b ε Δ →
              ArmsGoal P B Ψ Q C Γ Φ R obs (Arm.mk alts none body :: arms) a b ε Δ := by
  intro Ψ Q C Γ Φ Δ R obs alts body arms a b e δ links hp hvf hfw hw hb hs ib is' C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hb' := ib rfl hf hi (hc.binders 0 δ.length (fun _ _ _ _ h => by
    simpa only [←hp.2.1,Nat.add_zero] using h.2.1)) hq
  have out := HasTypeArmsQ.plain (hp.substAt hf.1 C1.length us fs)
    (by simpa only [List.length_map] using hvf)
    (by simpa only [Ctx.bindTypes_params hi.typeWF hi.rowWF,List.length_map] using hfw.typeSubst hf hi)
    (hw.typeSubst hf hi)
    (by simpa only [Ctx.bindTypes_params hi.typeWF hi.rowWF,List.length_map,
      return_typeSubst_shiftV hi,substAt_shiftV_closed hi.typeWF hi.rowWF,
      eff_substAt_shiftV_closed hi.typeWF hi.rowWF,LocalCtx.typeSubst_localExtend hi] using hb')
    (is' rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq)
  simpa only [Arm.substTyAtList,map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF,←hp.2.1] using out

theorem case_Arms_guarded :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {obs : Option Benitoite.Release.Refinement.Term} {alts : List Benitoite.Release.Alt} {guard body : Comp}
  {arms : List Arm} {a b : Ty} {ε : Eff} {δ : List Ty} {p : Pred} {links : List FieldLink},
  AltsTy P alts a δ →
    LinksValid alts δ.length links →
    FactsWF P C (bindParams Γ δ) (fieldFacts δ.length obs links) →
    FactsWF P C Γ (pathFacts obs (matchedTests alts ++ excludedTests alts)) →
      Ty.Annotation P C (hideConts (bindParams Γ δ)) ((Ty.base Benitoite.Release.BaseTy.boolean).refined p) →
        HasTypeCQ P B Ψ Q C (hideConts (bindParams Γ δ)) (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
            none guard ((Ty.base Benitoite.Release.BaseTy.boolean).refined p) Eff.empty (localExtend δ.length Δ) →
          HasTypeCQ P B Ψ Q C (bindParams Γ δ)
              (p.open (Term.boolean true) :: (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ)))
              (Option.map (Ty.shiftV δ.length 0) R) body (Ty.shiftV δ.length 0 b) (Eff.shiftV δ.length 0 ε)
              (localExtend δ.length Δ) →
            HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b ε Δ →
              CGoal P B Ψ Q C (hideConts (bindParams Γ δ)) (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
                  none guard ((Ty.base Benitoite.Release.BaseTy.boolean).refined p) Eff.empty (localExtend δ.length Δ) →
                CGoal P B Ψ Q C (bindParams Γ δ)
                    (p.open (Term.boolean true) :: (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ)))
                    (Option.map (Ty.shiftV δ.length 0) R) body (Ty.shiftV δ.length 0 b) (Eff.shiftV δ.length 0 ε)
                    (localExtend δ.length Δ) →
                  ArmsGoal P B Ψ Q C Γ Φ R obs arms a b ε Δ →
                    ArmsGoal P B Ψ Q C Γ Φ R obs (Arm.mk alts (some guard) body :: arms) a b ε Δ := by
  intro Ψ Q C Γ Φ Δ R obs alts guard body arms a b e δ p links hp hvf hfw hw hgp hg hb hs ig ib is' C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hg' := ig rfl hf hi (hc.binders 0 δ.length (fun _ _ _ _ h => by
    simpa only [←hp.2.1,Nat.add_zero] using h.1)) hq
  have ha := hgp.typeSubst_boolean hf hi
  have hfixed : (Ty.refined (.base .boolean) p).substAt C1.length us fs =
      (Ty.refined (.base .boolean) p).norm := by
    simp only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm,typeEnvAt,
      upValues_id,predBind_id]
  simp only [Eff.substAt_empty] at hg'
  have hg'' := HasTypeCQ.C_Sub₀ hg' (Ty.LeQ.convert (by rw [hfixed,Ty.norm_idem]))
    (Eff.Covers.refl _ _ _) ha.wf ha.sorted ha.declared
  have hb' := ib rfl hf hi (hc.binders 0 δ.length (fun _ _ _ _ h => by
    simpa only [←hp.2.1,Nat.add_zero] using h.2.1)) hq
  have out := HasTypeArmsQ.guarded (hp.substAt hf.1 C1.length us fs)
    (by simpa only [List.length_map] using hvf)
    (by simpa only [Ctx.bindTypes_params hi.typeWF hi.rowWF,List.length_map] using hfw.typeSubst hf hi)
    (hw.typeSubst hf hi)
    (by simpa only [Ctx.bindTypes_hideConts _ _ (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary),
      Ctx.bindTypes_params hi.typeWF hi.rowWF] using ha)
    (by simpa only [Ctx.bindTypes_hideConts _ _ (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary),
      Ctx.bindTypes_params hi.typeWF hi.rowWF,List.length_map,
      LocalCtx.typeSubst_localExtend hi,Option.map_none,Eff.substAt_empty] using hg'')
    (by simpa only [Ctx.bindTypes_params hi.typeWF hi.rowWF,List.length_map,
      return_typeSubst_shiftV hi,substAt_shiftV_closed hi.typeWF hi.rowWF,
      eff_substAt_shiftV_closed hi.typeWF hi.rowWF,LocalCtx.typeSubst_localExtend hi] using hb')
    (is' rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq)
  simpa only [Arm.substTyAtList,map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF,←hp.2.1] using out

theorem case_Clauses_nil :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {eb : Eff} {t : Ty} {ε : Eff}, ClausesGoal P B Ψ Q C Γ Φ R eb [] t ε Δ := by
  intro Ψ Q C Γ Φ Δ R eb t e C0 C1 us fs Q' hC hf hi hc hq
  exact .nil

theorem case_Clauses_cons :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {eb : Eff} {o : Benitoite.Release.OpRef} {n k : Nat} {body : Comp} {cs : List Clause} {t : Ty} {ε : Eff} {sg : OpSig},
  ClauseSig P B eb o sg →
    NamesWF sg.names sg.params →
      n = sg.params.length →
        k = List.length sg.tparams →
          sg.WF →
            HasTypeCQ P B (hideBuilders Ψ) Q (sg.tparams ++ C) (sg.context Γ t ε) (liftMany (sg.params.length + 1) Φ)
                (Option.map (fun r => Ty.shiftV (sg.params.length + 1) 0 (shiftTypes (List.length sg.tparams) 0 r)) R)
                body (Ty.shiftV (sg.params.length + 1) 0 (shiftTypes (List.length sg.tparams) 0 t))
                (Eff.shiftV (sg.params.length + 1) 0 (shiftRowsTypes (List.length sg.tparams) 0 ε)) →
              HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t ε Δ →
                CGoal P B (hideBuilders Ψ) Q (sg.tparams ++ C) (sg.context Γ t ε) (liftMany (sg.params.length + 1) Φ)
                    (Option.map (fun r => Ty.shiftV (sg.params.length + 1) 0 (shiftTypes (List.length sg.tparams) 0 r))
                      R)
                    body (Ty.shiftV (sg.params.length + 1) 0 (shiftTypes (List.length sg.tparams) 0 t))
                    (Eff.shiftV (sg.params.length + 1) 0 (shiftRowsTypes (List.length sg.tparams) 0 ε)) [] →
                  ClausesGoal P B Ψ Q C Γ Φ R eb cs t ε Δ →
                    ClausesGoal P B Ψ Q C Γ Φ R eb (Clause.mk o n k body :: cs) t ε Δ := by
  intro Ψ Q C Γ Φ Δ R eb o n k body cs t e sg hs hn hn' hk hw hb hcs ib ics C0 C1 us fs Q' hC hf hi hc hq
  subst C
  subst n
  subst k
  have hb' := ib (C1 := sg.tparams ++ C1) (C0 := C0)
    (by simp only [List.append_assoc]) ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩
    (hi.under hf.2.2.1 sg.tparams)
    (hc.binders sg.tparams.length (sg.params.length+1) (fun _ _ _ _ h => h.1)) hq
  simp only [List.length_append] at hb'
  rw [Nat.add_comm sg.tparams.length C1.length] at hb'
  simp only [List.map_nil] at hb'
  have hb'' := sg.typeSubst_body (c := C1.length) (L := []) hi hw (hs.localRows hf.1 hf.2.2.1 hn)
    hf.2.2.1.substitutions hf.2.2.2.hide t e hb'
  have hh := HasTypeClausesQ.cons (hs.substAt C1.length us fs) hn rfl rfl hw
    (by simpa only [return_typeSubst_shiftV hi,
      substAt_shiftV_closed hi.typeWF hi.rowWF,eff_substAt_shiftV_closed hi.typeWF hi.rowWF,
      Ty.substAt_shift_types hi,Eff.substAt_shift_types hi,Option.map_map,Function.comp_def,
      List.map_nil] using hb'')
    (ics rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)
  simpa only [Clause.substTyAtList,List.map_map,Function.comp_def,
    map_typeImages_shiftV_closed hi.typeWF,map_rowImages_shiftV_closed hi.rowWF] using hh

end Benitoite.Release.Refinement.S02Internal
