import Benitoite.Release.Refinement.TypeSubstTypingClaims
import Benitoite.Release.Refinement.Narrowing
import Benitoite.Release.Refinement.TypeSubstLocalSignature
import Benitoite.Release.Refinement.TypeSubstAux

/-! # 型の代入と型付け: 値の構成子

型の代入の下で値の型付けの各構成子が保たれる場合の補題を置く。
-/

namespace Benitoite.Release.Refinement.S02Internal
variable {P : Program} {B : Builtins}

theorem case_V_Var :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {i : Nat} {a : Ty},
  Γ[i]? = some (some a) → Ordinary a → VGoal P B Ψ Q C Γ Φ (Val.var i) a := by
  intro Ψ Q C Γ Φ i a hv ho C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .V_Var (by simp only [Ctx.bindTypes, List.getElem?_map, hv, Option.map_some]; rfl)
    (Ty.ordinary_bind ho _ (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary))

theorem case_V_Const :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {c : Const},
  ConstOK B c → VGoal P B Ψ Q C Γ Φ (Val.const c) c.type := by
  intro Ψ Q C Γ Φ c hv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  cases c <;> exact .V_Const hv

theorem case_V_Lam :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {ns : List String}
  {ps : List Ty} {body : Comp} {r : Ty} {ε : EffR},
  NamesWF ns ps →
    Ty.WF 0 (List.length C) (List.length Γ) (Ty.fn ns ps r ε) →
      Ty.Sorted Γ (Ty.fn ns ps r ε) →
        HasTypeCQ P B (hideBuilders Ψ) Q C (bindParams (hideConts Γ) ps) (liftMany ps.length Φ)
            (some (Ty.shiftV ps.length 0 r)) body (Ty.shiftV ps.length 0 r) (Eff.shiftV ps.length 0 ε) →
          Ty.Declared P C Γ (Ty.fn ns ps r ε) →
            CGoal P B (hideBuilders Ψ) Q C (bindParams (hideConts Γ) ps) (liftMany ps.length Φ)
                (some (Ty.shiftV ps.length 0 r)) body (Ty.shiftV ps.length 0 r) (Eff.shiftV ps.length 0 ε) [] →
              VGoal P B Ψ Q C Γ Φ (Val.lam ns ps body) (Ty.fn ns ps r ε) := by
  intro Ψ Q C Γ Φ ns ps body r e hn hw hs hb hd ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  apply HasTypeVQ.type_subst_lam hf hi hn ⟨hw,hs,hd⟩
  have hb' := ih rfl ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩ hi
    (hc.binders 0 ps.length (fun _ _ _ _ h => h.2.2)) hq
  simpa only [Ctx.bindTypes_params hi.typeWF hi.rowWF, Ctx.bindTypes_hideConts Γ _
    (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary), List.length_map,
    substAt_shiftV_closed hi.typeWF hi.rowWF, eff_substAt_shiftV_closed hi.typeWF hi.rowWF,
    Option.map_some, List.map_nil, map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF] using hb' 

theorem case_V_DependentLam :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {t : Tel} {body : Comp},
  Ty.Annotation P C Γ (Ty.dependentFn t) →
    TelBodyTy P B (hideBuilders Ψ) Q C (hideConts Γ) Φ t body →
      BodyGoal P B (hideBuilders Ψ) Q C (hideConts Γ) Φ t body →
        VGoal P B Ψ Q C Γ Φ (Val.dependentLam t body) (Ty.dependentFn t) := by
  intro Ψ Q C Γ Φ t body ha hb ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha' := Tel.annotation_substAt hf hi ha
  have hb' := ih rfl ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩ hi
    (hc.binders 0 (telBinders t) (fun _ _ _ _ h => h.2)) hq
  simp only [] at hb'
  rw [Ctx.bindTypes_hideConts Γ _ (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary)] at hb'
  have out := HasTypeVQ.V_Normal (HasTypeVQ.V_DependentLam ha' hb')
  simpa only [Val.substTyAt, map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind,
    Ty.norm, Tel.substAt, Tel.bind, Tel.norm_idem] using out

theorem case_V_Closure :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {runtime t : Tel}
  {body : Closure},
  Ty.Annotation P C Γ (Ty.dependentFn t) →
    runtime.RuntimeShape t →
      DependentClosureTy P B Ψ body t →
        DependentClosureTy P B Ψ body t → VGoal P B Ψ Q C Γ Φ (Val.closure runtime body) (Ty.dependentFn t) := by
  intro Ψ Q C Γ Φ runtime t body ha hr hb ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact HasTypeVQ.type_subst_closure hf hi hc ha hr ih

theorem case_V_Fun :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {f : Benitoite.Release.FunName} {d : Def} {ts : List Ty} {es : List Eff} {rs : List RangeExpr},
  P.defs f = some d →
    NamesWF d.names d.params →
      Def.RangeAdmissible d rs →
      Admissible B C (List.length Γ) (TypeCtx.constraints d.tparams) d.neffs (Qsig d.params d.ret d.eff) Q ts es d.eff →
        SignatureInstance P C Γ (d.instTel rs) (TypeCtx.kinds d.tparams) ts es →
          VGoal P B Ψ Q C Γ Φ (Val.fnRef f ts es (List.map RangeIx.fixed rs)) (Ty.dependentFn (instantiatedTel (d.instTel rs) ts es)) := by
  intro Ψ Q C Γ Φ f d ts es rs hd hn hr ha hs C0 C1 us fs Q' hC hf hi _ hq
  subst C
  exact gate_fun_case_ranges hf hi hq hd hn hr ha hs

theorem case_V_Prim :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {b : Benitoite.Release.PrimName} {s : PrimSig} {ts : List Ty} {es : List Eff} {rs : List RangeExpr},
  B.sig b = some s →
    B.RangeAdmissible b s rs →
      NamesWF s.names s.params →
        PrimitiveAdmissible C (List.length Γ) s Q ts es →
          SignatureInstance P C Γ (Tel.instR rs s.tel) (TypeCtx.kinds s.tparams) ts es →
            VGoal P B Ψ Q C Γ Φ (Val.prim b ts es (List.map RangeIx.fixed rs)) (Ty.dependentFn (instantiatedTel (Tel.instR rs s.tel) ts es)) := by
  intro Ψ Q C Γ Φ b s ts es rs hl hr hn ha hsi C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have rows := Tel.rowsIn_instR ha.sourceTelRows rs
  have hs' := hsi.substAt hf hi rows
  have out := HasTypeVQ.V_Normal (HasTypeVQ.V_Prim (Ψ := Ψ) (Q := Q') (Φ := Φ)
    hl hr hn (ha.substAt hf hi hl hsi.types hsi.rows hq) hs')
  have hlen := hsi.kinds.1
  have comm := instantiatedTel_substAt hsi.source ts es (by omega) rows C1.length us fs
  rw [←comm] at out
  dsimp only [Val.substTyAt, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm,
    Tel.substAt,Tel.bind] at out ⊢
  rw [show Ty.substAt C1.length us fs = substTypeAt C1.length us fs from rfl,
    show Eff.substAt C1.length us fs = substRowAt C1.length us fs from rfl] at out
  simpa only [Tel.norm_idem] using out

theorem case_V_Op :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {o : Benitoite.Release.OpName}
  {od : OpDecl} {ts : List Ty},
  P.ops o = some od →
    NamesWF od.names od.params →
      SatAll B C ts od.tparams →
        SignatureInstance P C Γ od.tel (List.replicate od.tparams.length TyKind.value) ts [] →
          od.rkinds = [] → VGoal P B Ψ Q C Γ Φ (Val.op o ts) (Ty.dependentFn (instantiatedTel od.tel ts [])) := by
  intro Ψ Q C Γ Φ o od ts hd hn ha hs hkr C0 C1 us fs Q' hC hf hi _ _
  subst C
  exact gate_op_case hf hi hd hn ha hs hkr

/-- 範囲を具体化した署名の形成と代入の交換から、同じ範囲列を保つ。 -/
theorem case_V_OpR {Ψ Q C Γ Φ o od ts r rs}
    (hd : P.ops o = some od) (hn : NamesWF od.names od.params)
    (hfit : RangesFit (r :: rs) od.rkinds) (hs : SatAll B C ts od.tparams)
    (hsi : SignatureInstance P C Γ (od.instTel (r :: rs))
      (List.replicate od.tparams.length .value) ts []) :
    VGoal P B Ψ Q C Γ Φ (Val.op o ts (.fixed r :: rs.map RangeIx.fixed))
      (Ty.dependentFn (instantiatedTel (od.instTel (r :: rs)) ts [])) := by
  intro C0 C1 us fs Q' hC hf hi _ _
  subst C
  exact gate_op_case_ranges hf hi hd hn hfit hs hsi

theorem case_V_ExternalRef :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {f : ExternalFunctionId}
  {d : ExternalSignature} {ts : List Ty},
  P.externalFunction f = some d →
    ExternalSignature.WF P d →
      ExternalCallAdmissible P B C d ts →
        SignatureInstance P C Γ d.parameters d.kinds ts [] →
          VGoal P B Ψ Q C Γ Φ (Val.externalRef f ts) (Ty.dependentFn (instantiatedTel d.parameters ts [])) := by
  intro Ψ Q C Γ Φ f d ts hl hw ha hsi C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ht := ha.types_nil hw
  subst ts
  have adm : ExternalCallAdmissible P B C1 d [] := by
    refine ⟨by simp [hw.monomorphic],⟨by simp [hw.kinds],?_⟩,⟨by simp [hw.monomorphic],?_⟩,?_,ha.signatureRanges⟩
    · intro i a k h; cases h
    · intro i a k h; cases h
    · intro a h; cases h
  have hsi' := hsi.substAt hf hi hw.sourceTelRows
  simp only [List.map_nil] at hsi'
  have comm := instantiatedTel_substAt hsi.source [] [] (by have := hsi.kinds.1; simp_all)
    hw.sourceTelRows C1.length us fs
  simp only [List.map_nil] at comm
  have out := HasTypeVQ.V_Normal (HasTypeVQ.V_ExternalRef (Ψ := Ψ) (Q := Q') (Φ := Φ)
    hl hw adm hsi')
  rw [←comm] at out
  dsimp only [Val.substTyAt, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm,
    Tel.substAt,Tel.bind] at out ⊢
  simpa only [List.map_nil,Tel.norm_idem] using out

theorem case_V_ExternalHandle :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {ts : List Ty}
  (h : ExternalHandle) (td : ExternalTypeDecl),
  P.externalType h.typeId = some td →
    td.component = h.component →
      td.resource = h.resource →
        ts.length = td.arity →
          Ty.Annotation P C Γ (Ty.external h.typeId ts) →
            VGoal P B Ψ Q C Γ Φ (Val.externalHandle h ts) (Ty.external h.typeId ts) := by
  intro Ψ Q C Γ Φ ts h td hl hc hr hn ha C0 C1 us fs Q' hC hf hi hcode hq
  subst C
  have ha' := ha.substAt hf hi
  dsimp only [Val.substTyAt, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm] at ha' ⊢
  simp only [rawBindTys_eq_map, Ty.normTys_eq_map, List.map_map] at ha' ⊢
  exact .V_ExternalHandle h td hl hc hr (by simpa only [List.length_map] using hn) ha' 

theorem case_V_PathBases :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {snapshot : PathEnv},
  snapshot.Valid → VGoal P B Ψ Q C Γ Φ (Val.pathBases snapshot) Ty.pathBases := by
  intro Ψ Q C Γ Φ snapshot hv C0 C1 us fs Q' hC hf hi hc hq
  exact .V_PathBases hv

theorem case_V_ScopePattern :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {range : RangeExpr}
  {kind : Benitoite.Scope.Domain.Kind},
  range.WF → range.Canonical → range.FitsKind kind → VGoal P B Ψ Q C Γ Φ (Val.scopePattern range) (Ty.scopePattern kind) := by
  intro Ψ Q C Γ Φ range kind hw hn hk C0 C1 us fs Q' hC hf hi hc hq
  exact .V_ScopePattern hw hn hk

theorem case_V_Checked :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {o : Benitoite.Release.OpaqueName} {k : Benitoite.Scope.Domain.Kind} {range : Benitoite.Scope.Domain.Range}
  {target : Benitoite.Scope.Domain.Target},
  B.valKind o = some k →
    B.valContent o = none →
      Benitoite.Scope.Domain.Range.MemK k range target → range.WF ∧ range.Canonical → target.WF →
        VGoal P B Ψ Q C Γ Φ (Val.checked target) (Ty.scoped o k (RangeIx.fixed (RangeExpr.absolute range))) := by
  intro Ψ Q C Γ Φ o k range target hk hn hm hrwf htw C0 C1 us fs Q' hC hf hi hc hq
  exact .V_Checked hk hn hm hrwf htw

theorem case_V_CheckedRequest :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {o : Benitoite.Release.OpaqueName} {range : Benitoite.Scope.Domain.Range} {target : Benitoite.Scope.Domain.Target}
  {req : Val} {T : Ty},
  B.valKind o = some Benitoite.Scope.Domain.Kind.endpoint →
    B.valContent o = some T →
      HasTypeVQ P B Ψ Benitoite.Release.Qempty [] [] [] req T.norm →
        groundVal req = true →
          req.reqTarget = some target →
            Benitoite.Scope.Domain.Range.MemK Benitoite.Scope.Domain.Kind.endpoint range target →
              range.WF ∧ range.Canonical →
              VGoal P B Ψ Benitoite.Release.Qempty [] [] [] req T.norm →
                VGoal P B Ψ Q C Γ Φ (Val.checkedRequest target req)
                  (Ty.scoped o Benitoite.Scope.Domain.Kind.endpoint (RangeIx.fixed (RangeExpr.absolute range))) := by
  intro Ψ Q C Γ Φ o range target req T hk hn hv hg ht hm hrwf ih C0 C1 us fs Q' hC hf hi hc hq
  exact .V_CheckedRequest hk hn hv hg ht hm hrwf

theorem case_V_CheckedAt :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {o : Benitoite.Release.OpaqueName} {k : Benitoite.Scope.Domain.Kind} {range : RangeExpr} {snapshot : Option PathEnv}
  {target : Benitoite.Scope.Domain.Target} {request : Option Val},
  CheckedWitness P B Ψ o k range snapshot target request → range.WF ∧ range.Canonical →
    CheckedWitness P B Ψ o k range snapshot target request →
      VGoal P B Ψ Q C Γ Φ (Val.checkedAt range snapshot target request) (Ty.scoped o k (RangeIx.fixed range)) := by
  intro Ψ Q C Γ Φ o k range snapshot target request hw hrwf ih C0 C1 us fs Q' hC hf hi hc hq
  exact .V_CheckedAt ih hrwf

theorem case_V_AtError :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {shape : ResultShape}
  {detail : AtError}, ResultShape.Declared P shape → VGoal P B Ψ Q C Γ Φ (Val.atError detail) shape.errorType := by
  intro Ψ Q C Γ Φ shape detail hs C0 C1 us fs Q' hC hf hi hc hq
  simpa only [Val.substTyAt, hs.errorType_eq, atErrorType, Ty.substAt, substTypeAt, Ty.bind,
    Ty.rawBind, Ty.norm, rawBindTys, Ty.normTys] using
    HasTypeVQ.V_AtError (Ψ := Ψ) (Q := Q') (C := C1)
      (Γ := Γ.bindTypes (typeEnvAt C1.length us fs)) (Φ := Φ) (detail := detail) hs

theorem case_V_Map :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {ks vs : List Val} {a b : Ty},
  HasTypeEachQ P B Ψ Q C Γ Φ ks a →
    HasTypeEachQ P B Ψ Q C Γ Φ vs b →
      ks.length = vs.length →
        B.sat C.constraints a.norm Benitoite.Release.TParam.keyC →
          Ty.Annotation P C Γ a →
            Ty.Annotation P C Γ b →
              EachGoal P B Ψ Q C Γ Φ ks a → EachGoal P B Ψ Q C Γ Φ vs b → VGoal P B Ψ Q C Γ Φ (Val.mapV ks vs) (a.map b) := by
  intro Ψ Q C Γ Φ ks vs a b hks hvs hn hk ha hb ihk ihv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha' := ha.substAt hf hi
  have hb' := hb.substAt hf hi
  have hk' := hf.2.2.1.sat_subst C0 C1 a.norm _ us fs hk hi.typeWF hi.constraints hi.typeCount
  simp only [Ty.substAt_norm_source] at hk'
  have out := HasTypeVQ.V_Map
    (ihk rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq)
    (ihv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)
    (by simpa only [List.length_map] using hn)
    (by simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using hk') ha' hb'
  simpa only [Val.substTyAt, Val.substTyAtList_eq_map,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] using out

theorem case_V_Set :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {vs : List Val} {a : Ty},
  HasTypeEachQ P B Ψ Q C Γ Φ vs a →
    B.sat C.constraints a.norm Benitoite.Release.TParam.keyC →
      Ty.Annotation P C Γ a → EachGoal P B Ψ Q C Γ Φ vs a → VGoal P B Ψ Q C Γ Φ (Val.setV vs) a.set := by
  intro Ψ Q C Γ Φ vs a hv hk ha ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha' := ha.substAt hf hi
  have hk' := hf.2.2.1.sat_subst C0 C1 a.norm _ us fs hk hi.typeWF hi.constraints hi.typeCount
  simp only [Ty.substAt_norm_source] at hk'
  have out := HasTypeVQ.V_Set (ih rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h)) hq)
    (by simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using hk') ha'
  simpa only [Val.substTyAt, Val.substTyAtList_eq_map,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] using out

theorem case_V_Dict :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {i : Benitoite.Release.ImplName} {id : ImplDecl} {ts : List Ty} {vs : List Val} {rs : List RangeExpr},
  P.impls i = some id →
    SatAll B C ts id.tparams →
      TypeAnnotations P C Γ ts →
        TypeArgsKinded P C ts (List.replicate id.tparams.length TyKind.value) →
          (∀ (a : Ty), a ∈ id.dictTys → Ty.WF 0 id.tparams.length 0 a) →
            Ty.WF 0 id.tparams.length 0 (id.targetAt rs) →
              HasTypeVsQ P B Ψ Q C Γ Φ vs (List.map (Ty.subst ts []) id.dictTys) →
                Ty.Annotation P C Γ (Ty.dict id.cls (Ty.subst ts [] (id.targetAt rs))) →
                  RangesFit rs id.rparams →
                  VsGoal P B Ψ Q C Γ Φ vs (List.map (Ty.subst ts []) id.dictTys) →
                    VGoal P B Ψ Q C Γ Φ (Val.dict i ts vs (rs.map RangeIx.fixed))
                      (Ty.dict id.cls (Ty.subst ts [] (id.targetAt rs))) := by
  intro Ψ Q C Γ Φ i id ts vs rs hl hs ht hk hw htarget hv ha hfit ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hh := ih rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.1)) hq
  have hr : ∀ a ∈ id.dictTys, a.RowsIn (· < 0) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    trivial
  have comm : (id.dictTys.map (Ty.subst ts [])).map (Ty.substAt C1.length us fs) =
      id.dictTys.map (Ty.subst (ts.map (Ty.substAt C1.length us fs)) []) := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => by
      simpa only [List.map_nil,Function.comp_def] using Ty.subst_substAt (hw a ha) ts [] (by have := hs.1; omega)
        (hr a ha) C1.length us fs)
  rw [comm] at hh
  have ha' := ha.substAt hf hi
  have htarg := Ty.subst_substAt htarget ts [] (by have := hs.1; omega)
    ((hf.1.impls i id hl).target_at_source hfit).2.1 C1.length us fs
  simp only [List.map_nil] at htarg
  have out := HasTypeVQ.V_Dict hl (hs.substAt hf.2.2.1 hi) (ht.substAt hf hi)
    (hk.substAt hi.typeKinds hi.rowKinds) hw htarget hh
    (by simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm,←htarg] using ha') hfit
  dsimp only [Val.substTyAt,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] at out ⊢
  simp only [Val.substTyAtList_eq_map] at out ⊢
  try dsimp only [Ty.substAt,substTypeAt,Ty.bind] at out ⊢
  rw [show Ty.substAt C1.length us fs = substTypeAt C1.length us fs from rfl] at out
  rw [show Ty.substAt C1.length us fs = substTypeAt C1.length us fs from rfl] at htarg
  rw [←htarg] at out
  simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] using out

theorem case_V_Raise :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {t e : Ty},
  Ty.Annotation P C Γ (Ty.fn ["error"] [e] t (Eff.singleFail e)) →
    Ordinary t →
      Ordinary e →
        Ty.HasKind P C.kinds t TyKind.value →
          VGoal P B Ψ Q C Γ Φ (Val.raise t e) (Ty.fn ["error"] [e] t (Eff.singleFail e)) := by
  intro Ψ Q C Γ Φ t e ha ho he hk C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact HasTypeVQ.type_subst_raise hf hi ha ho he hk

theorem case_V_LocRef :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {l : Nat} {a : Ty},
  Ψ l = some (LocTy.ref a) → Ty.Declared P C Γ a → VGoal P B Ψ Q C Γ Φ (Val.loc l) a.reference := by
  intro Ψ Q C Γ Φ l a hl hd C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact HasTypeVQ.type_subst_locRef hf hi hc hl hd

theorem case_V_LocLazy :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {l : Nat} {a : Ty},
  Ψ l = some (LocTy.lazy a) → Ty.Declared P C Γ a → VGoal P B Ψ Q C Γ Φ (Val.loc l) a.lazy := by
  intro Ψ Q C Γ Φ l a hl hd C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact HasTypeVQ.type_subst_locLazy hf hi hc hl hd

theorem case_V_Bytes :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {bs : List Nat},
  (∀ (b : Nat), b ∈ bs → b ≤ 255) → VGoal P B Ψ Q C Γ Φ (Val.bytesV bs) Ty.bytes := by
  intro Ψ Q C Γ Φ bs hb C0 C1 us fs Q' hC hf hi hc hq
  exact .V_Bytes hb

theorem case_V_Con :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
  {c : Benitoite.Release.ConName} {cd : ConDecl} {ts : List Ty} {vs : List Val},
  P.cons c = some cd →
    ts.length = cd.ntys →
      TypeArgsKinded P C ts (List.replicate cd.ntys TyKind.value) →
        (∀ (t : Ty), t ∈ cd.args → Ty.WF 0 cd.ntys 0 t) →
          HasTypeVsQ P B Ψ Q C Γ Φ vs (List.map (Ty.subst ts []) cd.args) →
            Ty.Annotation P C Γ (Ty.data cd.data ts) →
              VsGoal P B Ψ Q C Γ Φ vs (List.map (Ty.subst ts []) cd.args) →
                VGoal P B Ψ Q C Γ Φ (Val.con c ts vs) (Ty.data cd.data ts) := by
  intro Ψ Q C Γ Φ c cd ts vs hl hn hk hw hv ha ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hh := ih rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq
  have comm : (cd.args.map (Ty.subst ts [])).map (Ty.substAt C1.length us fs) =
      cd.args.map (Ty.subst (ts.map (Ty.substAt C1.length us fs)) []) := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => by
      simpa only [List.map_nil,Function.comp_def] using Ty.subst_substAt (hw a ha) ts [] (by omega)
        ((hf.1.cons c cd hl).2 a ha).1.2.1 C1.length us fs)
  rw [comm] at hh
  have ha' := ha.substAt hf hi
  dsimp only [Val.substTyAt,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] at ha' ⊢
  simp only [rawBindTys_eq_map,Ty.normTys_eq_map,List.map_map,Val.substTyAtList_eq_map]
    at ha' ⊢
  exact .V_Con hl (by simpa using hn) (hk.substAt hi.typeKinds hi.rowKinds) hw hh ha' 

theorem case_V_Super :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val}
  {cl : Benitoite.Release.ClassName} {a : Ty} {cd : ClassDecl} {super : Benitoite.Release.ClassName},
  HasTypeVQ P B Ψ Q C Γ Φ v (Ty.dict cl a) →
    P.classes cl = some cd →
      super ∈ cd.supers →
        Ty.Declared P C Γ a →
          VGoal P B Ψ Q C Γ Φ v (Ty.dict cl a) → VGoal P B Ψ Q C Γ Φ (v.super super) (Ty.dict super a) := by
  intro Ψ Q C Γ Φ v cl a cd super hv hl hs hd ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .V_Super (ih rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h)) hq)
    hl hs (hd.typeSubst hf hi)

theorem case_V_List :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {vs : List Val} {a : Ty},
  HasTypeEachQ P B Ψ Q C Γ Φ vs a →
    Ty.WF 0 (List.length C) (List.length Γ) a →
      Ty.Sorted Γ a → Ty.Declared P C Γ a → EachGoal P B Ψ Q C Γ Φ vs a → VGoal P B Ψ Q C Γ Φ (Val.list vs) a.list := by
  intro Ψ Q C Γ Φ vs a hv hw hs hd ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha := (Ty.Annotation.mk hw hs hd).substAt hf hi
  exact .V_List (by simpa only [Val.substTyAtList_eq_map, Ty.substAt, substTypeAt, Ty.bind] using
      (ih rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h)) hq)) ha.wf ha.sorted ha.declared

theorem case_V_Sub :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val} {a b : Ty}
  {vs : List VClaim},
  HasTypeVQ P B Ψ Q C Γ Φ v a →
    Ty.LeQ P [] (Ctx.scope P Γ vs) Γ Φ a b →
      Ty.WF 0 (List.length C) (List.length Γ) b →
        Ty.Sorted Γ b → Ty.Declared P C Γ b →
          (∀ x ∈ vs, HasTypeVQ P B Ψ Q C Γ Φ x.v x.d) → VClaims.SubOk P Γ Φ vs →
            (∀ x ∈ vs, x.v.toTerm? = some x.t) → VGoal P B Ψ Q C Γ Φ v a →
              (∀ x ∈ vs, VGoal P B Ψ Q C Γ Φ x.v x.d) → VGoal P B Ψ Q C Γ Φ v b := by
  intro Ψ Q C Γ Φ v a b vs _ hl hw hs hd _ hsub htv ih ihs C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have ha := (Ty.Annotation.mk hw hs hd).substAt hf hi
  obtain ⟨hj, hsub', htv'⟩ := claims_substAt hf hi hq (claims_code hc) ihs hsub htv
  exact .V_Sub (ih rfl hf hi hc hq) (hl.substAt_scope _ _ _ hi.typeKinds.ordinary)
    ha.wf ha.sorted ha.declared hj hsub' htv'

theorem case_V_Normal :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val} {a : Ty},
  HasTypeVQ P B Ψ Q C Γ Φ v a → VGoal P B Ψ Q C Γ Φ v a → VGoal P B Ψ Q C Γ Φ v a.norm := by
  intro Ψ Q C Γ Φ v a hv ih C0 C1 us fs Q' hC hf hi hc hq
  simpa only [Ty.substAt_norm_source] using ih hC hf hi hc hq

theorem case_V_Refine :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val} {a : Ty}
  {t : Benitoite.Release.Refinement.Term} {p : Pred} {sort : «Sort»} {vs : List VClaim},
  HasTypeVQ P B Ψ Q C Γ Φ v a →
    a.HasSort sort →
      v.toTerm? = some t →
        Pred.Sorted Γ (some a) p →
          Pred.WF (List.length Γ + 1) p →
            Entails [] (Ctx.scope P Γ vs).closedPart Γ.sortTable (Γ.facts ++ Φ) (p.open t) →
              Ty.Declared P C Γ a →
                Pred.Declared P C Γ (some a) p →
                  (∀ x ∈ vs, HasTypeVQ P B Ψ Q C Γ Φ x.v x.d) → VClaims.SubOk P Γ Φ vs →
                    (∀ x ∈ vs, x.v.toTerm? = some x.t) → VGoal P B Ψ Q C Γ Φ v a →
                      (∀ x ∈ vs, VGoal P B Ψ Q C Γ Φ x.v x.d) → VGoal P B Ψ Q C Γ Φ v (a.refined p) := by
  intro Ψ Q C Γ Φ v a t p sort vs _ has ht hs hw he hda hdp _ hsub htv ih ihs C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hm := Transport.types Γ Φ (typeEnvAt C1.length us fs) rfl
    (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary)
  have ent : Entails [] (Ctx.scope P (Γ.bindTypes (typeEnvAt C1.length us fs)) (substClaims C1.length us fs Γ vs)).closedPart
      (Γ.bindTypes (typeEnvAt C1.length us fs)).sortTable ((Γ.bindTypes (typeEnvAt C1.length us fs)).facts ++ Φ)
      (p.open t) := by
    have h := hm.entails_closed he
    have hv : (typeEnvAt C1.length us fs).values = fun i => some (.var i) := rfl
    simp only [hv, predBind_id] at h
    exact h.mono_scopeLe (Ctx.scope_substAt_le vs)
  obtain ⟨hj, hsub', htv'⟩ := claims_substAt hf hi hq (claims_code hc) ihs hsub htv
  have out := HasTypeVQ.V_Normal (HasTypeVQ.V_Refine (ih rfl hf hi hc hq)
    (Ty.hasSort_bind has _) (by simpa only [Val.toTerm_substTyAt] using ht)
    (hs.typeSubst hi) (by simpa only [Ctx.bindTypes,List.length_map] using hw) ent
    (hda.typeSubst hf hi) (hdp.typeSubst hf hi) hj hsub' htv')
  simpa only [Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm, typeEnvAt,
    upValues_id, predBind_id, Ty.norm_idem] using out

end Benitoite.Release.Refinement.S02Internal
