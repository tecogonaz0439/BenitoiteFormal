import Benitoite.Release.Refinement.TypeSubstTypingValues

/-! # 型の代入と型付け: 値の列と計算

型の代入の下で値の列と計算の型付けの各構成子が保たれる場合の補題を置く。
-/

namespace Benitoite.Release.Refinement.S02Internal
variable {P : Program} {B : Builtins}

theorem case_Vs_nil :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}, VsGoal P B Ψ Q C Γ Φ [] [] := by
  intro Ψ Q C Γ Φ C0 C1 us fs Q' hC hf hi hc hq
  exact .nil

theorem case_Vs_cons :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val} {vs : List Val}
  {a : Ty} {as : List Ty},
  HasTypeVQ P B Ψ Q C Γ Φ v a →
    HasTypeVsQ P B Ψ Q C Γ Φ vs as →
      VGoal P B Ψ Q C Γ Φ v a → VsGoal P B Ψ Q C Γ Φ vs as → VsGoal P B Ψ Q C Γ Φ (v :: vs) (a :: as) := by
  intro Ψ Q C Γ Φ v vs a as hv hvs ih ihs C0 C1 us fs Q' hC hf hi hc hq
  apply HasTypeVsQ.cons
  · exact ih hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq
  · exact ihs hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq

theorem case_Each_nil :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {a : Ty},
  EachGoal P B Ψ Q C Γ Φ [] a := by
  intro Ψ Q C Γ Φ a C0 C1 us fs Q' hC hf hi hc hq
  exact .nil

theorem case_Each_cons :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val} {vs : List Val}
  {a : Ty},
  HasTypeVQ P B Ψ Q C Γ Φ v a →
    HasTypeEachQ P B Ψ Q C Γ Φ vs a →
      VGoal P B Ψ Q C Γ Φ v a → EachGoal P B Ψ Q C Γ Φ vs a → EachGoal P B Ψ Q C Γ Φ (v :: vs) a := by
  intro Ψ Q C Γ Φ v vs a hv hvs ih ihs C0 C1 us fs Q' hC hf hi hc hq
  apply HasTypeEachQ.cons
  · exact ih hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq
  · exact ihs hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq

theorem case_C_BuilderLet :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {kind : BuilderKind} {body : Comp} {a : Ty} {ε : Eff},
  Ty.Annotation P C Γ kind.contents →
    TypeArgsKinded P C [kind.contents] [TyKind.value] →
      HasTypeCQ P B Ψ Q C Γ.extendNone (List.map Pred.lift Φ) (Option.map (Ty.shiftV 1 0) R) body (Ty.shiftV 1 0 a)
          (Eff.shiftV 1 0 ε) (LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ) →
        Ty.Declared P C Γ a →
          CGoal P B Ψ Q C Γ.extendNone (List.map Pred.lift Φ) (Option.map (Ty.shiftV 1 0) R) body (Ty.shiftV 1 0 a)
              (Eff.shiftV 1 0 ε) (LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ) →
            CGoal P B Ψ Q C Γ Φ R (Comp.builderLet kind body) a ε Δ := by
  intro Ψ Q C Γ Φ Δ R kind body a e ha hk hb hd ib C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hb' := ib rfl hf hi (hc.binders 0 1 (fun _ _ _ _ h => h.2)) hq
  have out := HasTypeCQ.C_BuilderLet (kind := kind.substAt C1.length us fs) (R := R.map (Ty.substAt C1.length us fs)) (Δ := Δ.map (Option.map (BuilderKind.substAt C1.length us fs)))
    (by simpa only [BuilderKind.contents_substAt] using ha.substAt hf hi)
    (by simpa only [BuilderKind.contents_substAt,List.map_cons,List.map_nil]
      using hk.substAt hi.typeKinds hi.rowKinds)
    (by simpa only [Ctx.bindTypes_extendNone hi,return_typeSubst_shiftV hi,
      substAt_shiftV_closed hi.typeWF hi.rowWF,eff_substAt_shiftV_closed hi.typeWF hi.rowWF,
      LocalCtx.typeSubst_extend hi,Option.map_some,BuilderKind.substAt_rename_shift hi] using hb')
    (hd.typeSubst hf hi)
  have hcode : (Comp.builderLet kind body).substTyAt C1.length us fs =
      .builderLet (kind.substAt C1.length us fs) (body.substTyAt C1.length us fs) := by
    cases kind <;> simp only [Comp.substTyAt,map_typeImages_shiftV_closed hi.typeWF,
      map_rowImages_shiftV_closed hi.rowWF]
    all_goals rfl
  simpa only [hcode] using out

theorem case_C_BuilderOp :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {kind : BuilderKind} {op : BuilderOp} {ref : Benitoite.Release.LocalRef} {args : List Val},
  Ty.Annotation P C Γ kind.contents →
    TypeArgsKinded P C [kind.contents] [TyKind.value] →
      LocalRef.HasKind Ψ Δ ref kind →
        HasTypeVsQ P B Ψ Q C Γ Φ args (op.parameters kind) →
          VsGoal P B Ψ Q C Γ Φ args (op.parameters kind) →
            CGoal P B Ψ Q C Γ Φ R (Comp.builderOp kind op ref args) (op.resultType kind) Eff.empty Δ := by
  intro Ψ Q C Γ Φ Δ R kind op ref args ha hk hr hv iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have href : fs = [] ∨ ∃ i, ref = .bound i := by
    rcases hc with he | ⟨nr,nt,ne,nv,h⟩
    · exact Or.inl he
    · cases ref with
      | bound i => exact Or.inr ⟨i,rfl⟩
      | loc l => exact False.elim h.2.1
  have out := HasTypeCQ.C_BuilderOp (op := op) (R := R.map (Ty.substAt C1.length us fs))
    (by simpa only [BuilderKind.contents_substAt] using ha.substAt hf hi)
    (by simpa only [BuilderKind.contents_substAt,List.map_cons,List.map_nil]
      using hk.substAt hi.typeKinds hi.rowKinds)
    (hr.typeSubst hf.2.2.2 href)
    (by simpa only [BuilderOp.parameters_substAt] using (iv rfl hf hi
      (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq))
  have hcode : (Comp.builderOp kind op ref args).substTyAt C1.length us fs =
      .builderOp (kind.substAt C1.length us fs) op ref (Val.substTyAtList C1.length us fs args) := by
    cases kind <;> rfl
  simpa only [hcode,←BuilderOp.resultType_substAt,Eff.substAt_empty,Val.substTyAtList_eq_map] using out

theorem case_C_Return :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {v : Val} {a : Ty},
  HasTypeVQ P B Ψ Q C Γ Φ v a → VGoal P B Ψ Q C Γ Φ v a → CGoal P B Ψ Q C Γ Φ R (Comp.ret v) a Eff.empty Δ := by
  intro Ψ Q C Γ Φ Δ R v a hv ih C0 C1 us fs Q' hC hf hi hc hq
  simp only [Comp.substTyAt, Eff.substAt_empty]
  exact .C_Return (ih hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h)) hq)

theorem case_C_Let :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m n : Comp} {a b : Ty} {ε : Eff},
  HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ →
    HasTypeCQ P B Ψ Q C (Γ.extend a) (List.map Pred.lift Φ) (Option.map (Ty.shiftV 1 0) R) n (Ty.shiftV 1 0 b)
        (Eff.shiftV 1 0 ε) (localExtend 1 Δ) →
      Ty.Declared P C Γ b →
        CGoal P B Ψ Q C Γ Φ R m a ε Δ →
          CGoal P B Ψ Q C (Γ.extend a) (List.map Pred.lift Φ) (Option.map (Ty.shiftV 1 0) R) n (Ty.shiftV 1 0 b)
              (Eff.shiftV 1 0 ε) (localExtend 1 Δ) →
            CGoal P B Ψ Q C Γ Φ R (m.letIn n) b ε Δ := by
  intro Ψ Q C Γ Φ Δ R m n a b e hm hn hd im in' C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hm' := im rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq
  have hn' := in' rfl hf hi (hc.binders 0 1 (fun _ _ _ _ h => h.2)) hq
  have out := HasTypeCQ.C_Let hm'
    (by simpa only [Ctx.bindTypes_extend hi,return_typeSubst_shiftV hi,
      substAt_shiftV_closed hi.typeWF hi.rowWF,eff_substAt_shiftV_closed hi.typeWF hi.rowWF,
      BuilderKind.substAt_eq,LocalCtx.typeSubst_localExtend hi] using hn') (hd.typeSubst hf hi)
  simpa only [Comp.substTyAt,map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF] using out

theorem case_C_App :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {f : Val} {args : List Val} {ns : List String} {as : List Ty} {b : Ty} {ε : EffR},
  HasTypeVQ P B Ψ Q C Γ Φ f (Ty.fn ns as b ε) →
    HasTypeVsQ P B Ψ Q C Γ Φ args as →
      VGoal P B Ψ Q C Γ Φ f (Ty.fn ns as b ε) →
        VsGoal P B Ψ Q C Γ Φ args as → CGoal P B Ψ Q C Γ Φ R (Comp.app f args) b ε Δ := by
  intro Ψ Q C Γ Φ Δ R f args ns as b e hf0 ha ihf iha C0 C1 us fs Q' hC hf hi hc hq
  have hv := ihf hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq
  have hs := iha hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq
  rw [Ty.substAt_fn] at hv
  simp only [Comp.substTyAt, Val.substTyAtList_eq_map]
  exact .C_App hv hs

theorem case_C_DependentApp :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {f : Val} {args : List Val} {t : Tel} {a : Ty} {e : Eff},
  HasTypeVQ P B Ψ Q C Γ Φ f (Ty.dependentFn t) →
    HasTypeTelArgsQ P B Ψ Q C Γ Φ args t a e →
      VGoal P B Ψ Q C Γ Φ f (Ty.dependentFn t) →
        ArgsGoal P B Ψ Q C Γ Φ args t a e → CGoal P B Ψ Q C Γ Φ R (Comp.app f args) a e Δ := by
  intro Ψ Q C Γ Φ Δ R f args t a e hv ha iv ia C0 C1 us fs Q' hC hf hi hc hq
  subst C
  apply HasTypeCQ.C_DependentAppNorm (t := Tel.substAt C1.length us fs t)
  · simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm,Tel.substAt,Tel.bind,Tel.norm_idem]
      using iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq
  · simpa only [Val.substTyAtList_eq_map] using ia rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq

theorem case_C_If :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {v : Val} {t : Benitoite.Release.Refinement.Term} {m n : Comp} {a : Ty} {ε : Eff},
  HasTypeVQ P B Ψ Q C Γ Φ v (Ty.base Benitoite.Release.BaseTy.boolean) →
    v.toTerm? = some t →
      HasTypeCQ P B Ψ Q C Γ (boolCond t true :: Φ) R m a ε Δ →
        HasTypeCQ P B Ψ Q C Γ (boolCond t false :: Φ) R n a ε Δ →
          VGoal P B Ψ Q C Γ Φ v (Ty.base Benitoite.Release.BaseTy.boolean) →
            CGoal P B Ψ Q C Γ (boolCond t true :: Φ) R m a ε Δ →
              CGoal P B Ψ Q C Γ (boolCond t false :: Φ) R n a ε Δ → CGoal P B Ψ Q C Γ Φ R (Comp.ite v m n) a ε Δ := by
  intro Ψ Q C Γ Φ Δ R v t m n a e hv ht hm hn ihv ihm ihn C0 C1 us fs Q' hC hf hi hc hq
  exact .C_If (ihv hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq)
    (by simpa only [Val.toTerm_substTyAt] using ht)
    (ihm hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.1)) hq)
    (ihn hC hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2)) hq)

theorem case_C_Match :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {v : Val} {obs : Option Benitoite.Release.Refinement.Term} {arms : List Arm} {a b : Ty} {ε : Eff},
  HasTypeVQ P B Ψ Q C Γ Φ v a →
    (∀ (t : Benitoite.Release.Refinement.Term), obs = some t → v.toTerm? = some t ∧ ∃ s, Term.HasSort Γ t s) →
      HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b ε Δ →
        Ty.Declared P C Γ a →
        Exhaustive P a (unguardedPats arms) →
          VGoal P B Ψ Q C Γ Φ v a →
            ArmsGoal P B Ψ Q C Γ Φ R obs arms a b ε Δ → CGoal P B Ψ Q C Γ Φ R (Comp.match v arms) b ε Δ := by
  intro Ψ Q C Γ Φ Δ R v obs arms a b e hv ho ha hdecl he iv ia C0 C1 us fs Q' hC hf hi hc hq
  subst C
  refine .C_Match (iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq) ?_
    (ia rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq) (hdecl.typeSubst hf hi) ?_
  · intro t ht
    obtain ⟨hv,s,hs⟩ := ho t ht
    exact ⟨by simpa only [Val.toTerm_typeSubst] using hv,s,
      by simpa only [termBind_id] using (Term.hasSort_termBind hs _ (Ctx.typeSubst_sortMap Γ hi).values
        (Ctx.typeSubst_sortMap Γ hi).references)⟩
  · rw [unguardedPats_substTy]
    exact he.substAt hf.1 C1.length us fs

theorem case_C_Lazy :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m : Comp} {a : Ty},
  HasTypeCQ P B (hideBuilders Ψ) Q C (hideConts Γ) Φ none m a Eff.empty →
    Ty.Annotation P C Γ a →
      CGoal P B (hideBuilders Ψ) Q C (hideConts Γ) Φ none m a Eff.empty [] →
        CGoal P B Ψ Q C Γ Φ R m.lazyC a.lazy Eff.empty Δ := by
  intro Ψ Q C Γ Φ Δ R m a hb ha ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hb' := ih rfl ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩ hi
    (hc.binders 0 0 (fun _ _ _ _ h => h)) hq
  simp only [Ctx.bindTypes_hideConts Γ _ (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary),
    Eff.substAt_empty,Option.map_none,List.map_nil] at hb'
  simp only [Comp.substTyAt, Eff.substAt_empty,Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm]
  apply HasTypeCQ.C_Lazy
  · simpa only [Ty.substAt,substTypeAt,Ty.bind] using hb'
  · simpa only [Ty.substAt,substTypeAt,Ty.bind] using ha.substAt hf hi

theorem case_C_Escape :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {r : Ty}
  {v : Val} {a : Ty} {ε : Eff},
  HasTypeVQ P B Ψ Q C Γ Φ v r →
    Ty.Annotation P C Γ a → VGoal P B Ψ Q C Γ Φ v r → CGoal P B Ψ Q C Γ Φ (some r) (Comp.escape v) a ε Δ := by
  intro Ψ Q C Γ Φ Δ r v a e hv ha ih C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .C_Escape
    (ih rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h)) hq) (ha.substAt hf hi)

theorem case_C_Use :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {v : Val} {o : Benitoite.Release.OpaqueName} {m : Comp} {a : Ty} {ε : Eff},
  HasTypeVQ P B Ψ Q C Γ Φ v (Ty.opaque o (RangeIx.fixed RangeExpr.top)) →
    B.isResource o = true →
      HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ →
        ε.test (Atom.name Benitoite.Release.stateEff (RangeIx.fixed RangeExpr.top)) = true →
          VGoal P B Ψ Q C Γ Φ v (Ty.opaque o (RangeIx.fixed RangeExpr.top)) →
            CGoal P B Ψ Q C Γ Φ R m a ε Δ → CGoal P B Ψ Q C Γ Φ R (Comp.use v m) a ε Δ := by
  intro Ψ Q C Γ Φ Δ R v o m a e hv hr hm he iv im C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .C_Use (iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq) hr
    (im rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)
    (by
      change (Eff.rawBind (typeEnvAt C1.length us fs) e).norm.mem _
      rw [Eff.mem_norm,Eff.mem_rawBind]
      exact Or.inl ⟨_,he,rfl,by simp⟩)

theorem case_C_Handle :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m : Comp} {h : List Clause} {t : Ty} {εm ε : Eff},
  HasTypeCQ P B Ψ Q C Γ Φ R m t εm Δ →
    εm.Sub (ε.union (handled P B h)) →
      HasTypeClausesQ P B Ψ Q C Γ Φ R εm h t ε Δ →
        CGoal P B Ψ Q C Γ Φ R m t εm Δ →
          ClausesGoal P B Ψ Q C Γ Φ R εm h t ε Δ → CGoal P B Ψ Q C Γ Φ R (m.handle h) t ε Δ := by
  intro Ψ Q C Γ Φ Δ R m cs t em e hm hs hcs im ics C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .C_Handle (im rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq)
    (by simpa only [Eff.substAt_union,handled_substAt,handled_typeSubst]
      using (show Eff.Sub (Eff.substAt C1.length us fs em) (Eff.substAt C1.length us fs (e.union (handled P B cs))) from hs.bind (typeEnvAt C1.length us fs)))
    (ics rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)

theorem case_C_Handle_Fail :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m : Comp} {h : List Clause} {t E : Ty} {eb rest ec : Eff},
  HasTypeCQ P B Ψ Q C Γ Φ R m t eb Δ →
    eb.Sub ((Eff.singleFail E).union rest) →
      NoFail Q rest →
        HasFailureClause P B Ψ Q C Γ Φ E R h t ec Δ →
          CGoal P B Ψ Q C Γ Φ R m t eb Δ →
            FailureGoal P B Ψ Q C Γ Φ E R h t ec Δ → CGoal P B Ψ Q C Γ Φ R (m.handle h) t (rest.union ec) Δ := by
  intro Ψ Q C Γ Φ Δ R m cs t E eb rest ec hm hs hn hcs im ics C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have out := HasTypeCQ.C_Handle_Fail (im rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq)
    (by simpa only [Eff.substAt_union,Eff.substAt_singleFail]
      using (show Eff.Sub (Eff.substAt C1.length us fs eb) (Eff.substAt C1.length us fs ((Eff.singleFail E).union rest)) from hs.bind (typeEnvAt C1.length us fs)))
    (hn.substAt C1.length us fs hq)
    (ics rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)
  simpa only [Comp.substTyAt,Eff.substAt,substRowAt,Eff.bind_union] using out

theorem case_C_Resume :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {i : Nat} {v : Val} {b t : Ty} {ε : Eff},
  Γ[i]? = some (some (b.cont t ε)) →
    HasTypeVQ P B Ψ Q C Γ Φ v b →
      Ty.Declared P C Γ t → VGoal P B Ψ Q C Γ Φ v b → CGoal P B Ψ Q C Γ Φ R (Comp.resume (Val.var i) v) t ε Δ := by
  intro Ψ Q C Γ Φ Δ R i v b t e hl hv hd iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact .C_Resume
    (by simp only [Ctx.bindTypes,List.getElem?_map,hl,Option.map_some,
      Ty.bind,Ty.rawBind,Ty.norm]; rfl)
    (iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq) (hd.typeSubst hf hi)

theorem case_C_ResumeL :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {l : Nat} {v : Val} {b t : Ty} {ε : Eff},
  Ψ l = some (LocTy.cont b t ε R) →
    HasTypeVQ P B Ψ Q C Γ Φ v b →
      Ty.Declared P C Γ t → VGoal P B Ψ Q C Γ Φ v b → CGoal P B Ψ Q C Γ Φ R (Comp.resume (Val.loc l) v) t ε Δ := by
  intro Ψ Q C Γ Φ Δ R l v b t e hl hv hd iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  exact HasTypeCQ.type_subst_resumeL hf hi hc hl hd
    (iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)

theorem case_C_ResumeNorm :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {i : Nat} {v : Val} {b t : Ty} {ε : Eff},
  Γ[i]? = some (some (b.cont t ε)) →
    HasTypeVQ P B Ψ Q C Γ Φ v b.norm →
      Ty.Declared P C Γ t.norm →
        VGoal P B Ψ Q C Γ Φ v b.norm → CGoal P B Ψ Q C Γ Φ R (Comp.resume (Val.var i) v) t.norm ε.norm Δ := by
  intro Ψ Q C Γ Φ Δ R i v b t e hl hv hd iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hv' := iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq
  have hd' := hd.typeSubst hf hi
  simp only [Ty.substAt_norm_source] at hv' hd'
  have out := HasTypeCQ.C_Resume (i := i) (ε := Eff.substAt C1.length us fs e) (Δ := Δ.map (Option.map (BuilderKind.substAt C1.length us fs))) (R := R.map (Ty.substAt C1.length us fs))
    (by simp only [Ctx.bindTypes,List.getElem?_map,hl,Option.map_some,
      Ty.bind,Ty.rawBind,Ty.norm]; rfl) hv' hd'
  simpa only [Comp.substTyAt,Val.substTyAt,Ty.substAt_norm_source,Eff.substAt,substRowAt,
    Eff.bind,Eff.norm_rawBind,Eff.norm_idem,BuilderKind.substAt_eq] using out

theorem case_C_ResumeLNorm :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx}
  {R R' : Option Ty} {l : Nat} {v : Val} {b t : Ty} {ε : Eff},
  Ψ l = some (LocTy.cont b t ε R') →
    Option.map Ty.norm R' = Option.map Ty.norm R →
      HasTypeVQ P B Ψ Q C Γ Φ v b.norm →
        Ty.Declared P C Γ t.norm →
          VGoal P B Ψ Q C Γ Φ v b.norm → CGoal P B Ψ Q C Γ Φ R (Comp.resume (Val.loc l) v) t.norm ε.norm Δ := by
  intro Ψ Q C Γ Φ Δ R R' l v b t e hl hr hv hd iv C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hfs : fs = [] := hc.resolve_right (by rintro ⟨nr,nt,ne,nv,h⟩; exact h.1)
  subst fs
  have hw := hf.2.2.2 l _ hl
  have hb : b.substAt C1.length us [] = b.norm :=
    Ty.substAt_nil_of_wf us b (hw.1.closed_context (C := C1) (Γ := []))
  have ht : t.substAt C1.length us [] = t.norm :=
    Ty.substAt_nil_of_wf us t (hw.2.1.closed_context (C := C1) (Γ := []))
  have he : Eff.substAt C1.length us [] e = Eff.norm e :=
    by
      change (Eff.rawBind (typeEnvAt C1.length us []) e).norm = Eff.norm e
      rw [Eff.rawBind_agrees hw.2.2.1 (θ := typeEnvAt C1.length us []) (τ := renEnv id)
        ⟨by intro i hi; omega,rfl,rfl,rfl⟩,Eff.rawBind_id]
  have hv' := iv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq
  have hd' := hd.typeSubst hf hi
  have hr' := congrArg (Option.map (Ty.substAt C1.length us [])) hr
  have hleft : (R'.map Ty.norm).map (Ty.substAt C1.length us []) = R'.map Ty.norm := by
    cases hx : R' with
    | none => rfl
    | some a =>
      simp only [Option.map_some,Ty.substAt_norm_source]
      rw [Ty.substAt_nil_of_wf us a ((hw.2.2.2.2 a hx).closed_context (C := C1) (Γ := []))]
  rw [hleft] at hr'
  have hcomm : (R.map Ty.norm).map (Ty.substAt C1.length us []) =
      (R.map (Ty.substAt C1.length us [])).map Ty.norm := by
    cases R <;> simp only [Option.map_none,Option.map_some,
      Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem,Ty.norm_rawBind]
  rw [hcomm] at hr'
  simp only [Ty.substAt_norm_source,hb,ht] at hv' hd'
  simpa only [Comp.substTyAt,Val.substTyAt,Ty.substAt_norm_source,ht,
    Eff.substAt,substRowAt,Eff.bind,Eff.norm_rawBind,Eff.norm_idem,show (Eff.rawBind (typeEnvAt C1.length us []) e).norm = Eff.norm e from he] using
    (HasTypeCQ.C_ResumeLNorm (Δ := Δ.map (Option.map (BuilderKind.substAt C1.length us []))) hl hr' hv' hd')

theorem case_C_Normal :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {m : Comp} {a : Ty} {ε : Eff},
  HasTypeCQ P B Ψ Q C Γ Φ R m a ε Δ → CGoal P B Ψ Q C Γ Φ R m a ε Δ → CGoal P B Ψ Q C Γ Φ R m a.norm ε Δ := by
  intro Ψ Q C Γ Φ Δ R m a e hv ih C0 C1 us fs Q' hC hf hi hc hq
  simpa only [Ty.substAt_norm_source] using ih hC hf hi hc hq

/-- 辞書の選択を保ち、範囲具体化後のメソッドの署名へ型・行を代入する。 -/
theorem case_C_MethR {Ψ Q C Γ Φ Δ R v cl τ cd m ms ss es ws as a ε r rs}
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v (.dict cl τ))
    (hcl : P.classes cl = some cd) (hm : cd.methods m = some ms)
    (hn : NamesWF ms.names ms.params) (hs : SatAll B C ss (TypeCtx.constraints ms.tparams))
    (hsi : SignatureInstance P C Γ (ms.instTel (r :: rs))
      (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es)
    (hr : MethodRowsAdmissible C Γ.length Q ms es)
    (ha : Tel.arguments (instantiatedTel (ms.instTel (r :: rs)) (ss ++ [τ]) es) ws = some (as, a, ε))
    (hws : HasTypeVsQ P B Ψ Q C Γ Φ ws as) (hann : Ty.Annotation P C Γ a)
    (hfit : RangesFit (r :: rs) ms.rkinds)
    (ihv : VGoal P B Ψ Q C Γ Φ v (.dict cl τ))
    (ihws : VsGoal P B Ψ Q C Γ Φ ws as) :
    CGoal P B Ψ Q C Γ Φ R (Comp.meth v m ss es ws (.fixed r :: rs.map RangeIx.fixed)) a ε Δ := by
  intro C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have out := HasTypeCQ.type_subst_meth_ranges (rs := r :: rs) (L := Δ) (R := R)
    hf hi hq hcl hm hn hs hsi hr ha hann hfit
    (ihv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq)
    (ihws rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2.2.1)) hq)
  apply Eq.mp ?_ out
  congr 1
  apply List.map_congr_left
  intro b _
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

theorem case_C_Meth :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {R : Option Ty}
  {v : Val} {cl : Benitoite.Release.ClassName} {τ : Ty} {cd : ClassDecl} {m : Benitoite.Release.MethName} {ms : MethSig}
  {ss : List Ty} {es : List Eff} {ws : List Val} {as : List Ty} {a : Ty} {ε : Eff},
  HasTypeVQ P B Ψ Q C Γ Φ v (Ty.dict cl τ) →
    P.classes cl = some cd →
      cd.methods m = some ms →
        NamesWF ms.names ms.params →
          SatAll B C ss (TypeCtx.constraints ms.tparams) →
            SignatureInstance P C Γ ms.tel (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es →
              MethodRowsAdmissible C (List.length Γ) Q ms es →
                (instantiatedTel ms.tel (ss ++ [τ]) es).arguments ws = some (as, a, ε) →
                  HasTypeVsQ P B Ψ Q C Γ Φ ws as →
                    Ty.Annotation P C Γ a → ms.rkinds = [] →
                      VGoal P B Ψ Q C Γ Φ v (Ty.dict cl τ) →
                        VsGoal P B Ψ Q C Γ Φ ws as → CGoal P B Ψ Q C Γ Φ R (Comp.meth v m ss es ws) a ε Δ := by
  intro Ψ Q C Γ Φ Δ R v cl τ cd m ms ss es ws as a e hv hcl hm hn hs hsi hr ha hws hann hkr ihv ihws C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have out := HasTypeCQ.type_subst_meth (L := Δ) (R := R) hf hi hq hcl hm hn hs hsi hr ha hann hkr
    (ihv rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.1)) hq)
    (ihws rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2.2.2.1)) hq)
  apply Eq.mp ?_ out
  congr 1
  apply List.map_congr_left
  intro b _
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

end Benitoite.Release.Refinement.S02Internal
