import Benitoite.Release.Refinement.CoreScopeNarrow

/-! # 狭めと型付け

文脈の狭め `Ctx.Narrows` の下で型付けの判断が保たれることを、判断の相互の帰納法で示す。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

mutual
  private theorem context_value {P B store Q C Γ Φ v a}
      (h : HasTypeVQ P B store Q C Γ Φ v a) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      HasTypeVQ P B store Q C Δ Ξ v a := by
    match h with
    | .V_Var hi ho => exact hm.lookup _ _ hi ho
    | .V_Const hc => exact .V_Const hc
    | .V_Lam (ps := ps) hn hw hs hb hd =>
      refine .V_Lam hn (by simpa only [hm.length] using hw) (hm.sorted hs) ?_ (hd.context hm.declaration)
      exact context_comp hb hA hstore.hide ((hm.hide hA hstore).params hA hstore.hide ps)
        ((hm.hide hA hstore).conditions_params (fun p hp => (hf p hp).hideConts) ps)
    | .V_DependentLam ha hb =>
      exact .V_DependentLam (hm.annotation ha) (context_telBody hb hA hstore.hide
        (hm.hide hA hstore) (fun p hp => (hf p hp).hideConts))
    | .V_Closure ha hw hb => exact .V_Closure (hm.annotation ha) hw hb
    | .V_List he hw hs hd =>
      exact .V_List (context_each he hA hstore hm hf) (by simpa only [hm.length] using hw) (hm.sorted hs) (hd.context hm.declaration)
    | .V_Fun hd hn hr ha hi => exact .V_Fun hd hn hr (by simpa only [hm.length] using ha) (hm.signature hi)
    | .V_Prim hb hr hn ha hi => exact .V_Prim hb hr hn (by simpa only [hm.length] using ha) (hm.signature hi)
    | .V_Op ho hn ha hi hkr => exact .V_Op ho hn ha (hm.signature hi) hkr
    | .V_OpR ho hn hf ha hi => exact .V_OpR ho hn hf ha (hm.signature hi)
    | .V_ExternalRef hd hw ha hi => exact .V_ExternalRef hd hw ha (hm.signature hi)
    | .V_ExternalHandle h td hd hc hr hn ha => exact .V_ExternalHandle h td hd hc hr hn (hm.annotation ha)
    | .V_PathBases hs => exact .V_PathBases hs
    | .V_ScopePattern hw hc hk => exact .V_ScopePattern hw hc hk
    | .V_Checked hk hc hm hrwf htw => exact .V_Checked hk hc hm hrwf htw
    | .V_CheckedRequest hk hc hv hg ht hm hrwf => exact .V_CheckedRequest hk hc hv hg ht hm hrwf
    | .V_CheckedAt hw hrwf => exact .V_CheckedAt hw hrwf
    | .V_AtError hs => exact .V_AtError hs
    | .V_Map hk hv hn hs ha hb =>
      exact .V_Map (context_each hk hA hstore hm hf)
        (context_each hv hA hstore hm hf) hn hs (hm.annotation ha) (hm.annotation hb)
    | .V_Set hv hs ha => exact .V_Set (context_each hv hA hstore hm hf) hs (hm.annotation ha)
    | .V_Dict hi hs ht hk hw htarget hv ha hfit =>
      exact .V_Dict hi hs (fun a hm' => hm.annotation (ht a hm'))
        hk hw htarget (context_values hv hA hstore hm hf) (hm.annotation ha) hfit
    | .V_Raise ha hot hoe hkind => exact .V_Raise ⟨by simpa only [hm.length] using ha.wf,
        hm.sorted ha.sorted, ha.declared.context hm.declaration⟩ hot hoe hkind
    | .V_LocRef hl hd => exact .V_LocRef hl (hd.context hm.declaration)
    | .V_LocLazy hl hd => exact .V_LocLazy hl (hd.context hm.declaration)
    | .V_Bytes hb => exact .V_Bytes hb
    | .V_Con hc hn hk hw hv ha =>
      exact .V_Con hc hn hk hw (context_values hv hA hstore hm hf)
        ⟨by simpa only [hm.length] using ha.wf, hm.sorted ha.sorted, ha.declared.context hm.declaration⟩
    | .V_Super hv hc hmemb hd => exact .V_Super (context_value hv hA hstore hm hf) hc hmemb (hd.context hm.declaration)
    | .V_Normal hv => exact .V_Normal (context_value hv hA hstore hm hf)
    | .V_Sub (vs := vs) hv hl hw hs hd hvs hdc htv =>
      have hl' := hl.rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) (hm.transport hf)
        (B := Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)) (Ctx.scope_narrow_le vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
      simp only [renameTy_id] at hl'
      obtain ⟨j1, j2, j3⟩ := hm.vclaims_justified (fun x hx => context_value (hvs x hx) hA hstore hm hf)
        (hdc.narrow (hm.transport hf)) htv
      exact .V_Sub (context_value hv hA hstore hm hf) hl' (by simpa only [hm.length] using hw) (hm.sorted hs)
        (hd.context hm.declaration) j1 j2 j3
    | .V_Refine (vs := vs) hv hi ht hs hw he hda hdp hvs hdc htv =>
      obtain ⟨j1, j2, j3⟩ := hm.vclaims_justified (fun x hx => context_value (hvs x hx) hA hstore hm hf)
        (hdc.narrow (hm.transport hf)) htv
      refine .V_Refine (context_value hv hA hstore hm hf) hi ht ?_ (by simpa only [hm.length] using hw) ?_
        (hda.context hm.declaration) ?_ j1 j2 j3
      · simpa only [upValues_id, predBind_id] using Pred.sorted_bind hs (fun i => some (.var i)) (fun _ h => h) id hm.values hm.references
      · have he' := ((hm.transport hf).entails_closed he).mono_scopeLe (Ctx.scope_narrow_le (P := P) (Δ := Δ) vs)
        simpa only [SubstEnv.valuesOnly, predBind_id] using he'
      · simpa only [Option.map_some, Ty.rawSubstV_id, upValues_id, predBind_id] using hdp.bind hm.declaration
  private theorem context_values {P B store Q C Γ Φ vs as}
      (h : HasTypeVsQ P B store Q C Γ Φ vs as) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      HasTypeVsQ P B store Q C Δ Ξ vs as := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (context_value hv hA hstore hm hf) (context_values hs hA hstore hm hf)
  private theorem context_each {P B store Q C Γ Φ vs a}
      (h : HasTypeEachQ P B store Q C Γ Φ vs a) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      HasTypeEachQ P B store Q C Δ Ξ vs a := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (context_value hv hA hstore hm hf) (context_each hs hA hstore hm hf)
  private theorem context_comp {P B store Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B store Q C Γ Φ R m a e L) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      HasTypeCQ P B store Q C Δ Ξ R m a e L := by
    match h with
    | .C_BuilderLet ha hk hb hd =>
      exact .C_BuilderLet (hm.annotation ha) hk
        (context_comp hb hA hstore (hm.none hA hstore) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact (hf q hq).under_none)) (hd.context hm.declaration)
    | .C_BuilderOp ha hk hr hv => exact .C_BuilderOp (hm.annotation ha) hk hr (context_values hv hA hstore hm hf)
    | .C_Return hv => exact .C_Return (context_value hv hA hstore hm hf)
    | .C_DependentApp hv ht =>
      exact .C_DependentApp (context_value hv hA hstore hm hf) (context_telArgs ht hA hstore hm hf)
    | .C_App hv hs => exact .C_App (context_value hv hA hstore hm hf) (context_values hs hA hstore hm hf)
    | .C_If hv ht hm' hn =>
      refine .C_If (context_value hv hA hstore hm hf) ht ?_ ?_
      · exact context_comp hm' hA hstore
          ⟨hm.length,hm.continuations,fun i a hi ho => (hm.lookup i a hi ho).weaken_conditions hA hstore
            (by intro p hp; exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))⟩
          (Entails.conditions_cons hf (.hyp (List.mem_append_right _ List.mem_cons_self)))
      · exact context_comp hn hA hstore
          ⟨hm.length,hm.continuations,fun i a hi ho => (hm.lookup i a hi ho).weaken_conditions hA hstore
            (by intro p hp; exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))⟩
          (Entails.conditions_cons hf (.hyp (List.mem_append_right _ List.mem_cons_self)))
    | .C_Match hv ho ha hdecl hx =>
      refine .C_Match (context_value hv hA hstore hm hf) ?_ (context_arms ha hA hstore hm hf) (hdecl.context hm.declaration) hx
      intro t ht
      obtain ⟨hv,s,hs⟩ := ho t ht
      exact ⟨hv,s,by simpa only [termBind_id] using Term.hasSort_termBind hs _ hm.values hm.references⟩
    | .C_Lazy hb ha =>
      exact .C_Lazy (context_comp hb hA hstore.hide (hm.hide hA hstore) (fun p hp => (hf p hp).hideConts))
        ⟨by simpa only [hm.length] using ha.wf, hm.sorted ha.sorted, ha.declared.context hm.declaration⟩
    | .C_Escape hv ha =>
      exact .C_Escape (context_value hv hA hstore hm hf)
        ⟨by simpa only [hm.length] using ha.wf, hm.sorted ha.sorted, ha.declared.context hm.declaration⟩
    | .C_Use hv hr hb he => exact .C_Use (context_value hv hA hstore hm hf) hr (context_comp hb hA hstore hm hf) he
    | .C_Handle hb hc hh => exact .C_Handle (context_comp hb hA hstore hm hf) hc (context_clauses hh hA hstore hm hf)
    | .C_Handle_Fail hb hc hn hh => exact .C_Handle_Fail (context_comp hb hA hstore hm hf) hc hn (context_failure hh hA hstore hm hf)
    | .C_Resume hi hv hd =>
      exact hm.resume hi (context_value hv hA hstore hm hf) (hd.context hm.declaration)
    | .C_ResumeNorm hi hv hd =>
      exact hm.resumeNorm hi (context_value hv hA hstore hm hf) (hd.context hm.declaration)
    | .C_ResumeLNorm hl hr hv hd =>
      exact .C_ResumeLNorm hl hr (context_value hv hA hstore hm hf) (hd.context hm.declaration)
    | .C_ResumeL hl hv hd =>
      exact .C_ResumeL hl (context_value hv hA hstore hm hf) (hd.context hm.declaration)
    | .C_Meth hv hc hmeth hn hs hi hr hargs hvs ha hkr =>
      exact .C_Meth (context_value hv hA hstore hm hf) hc hmeth hn hs (hm.signature hi)
        (by simpa only [hm.length] using hr) hargs (context_values hvs hA hstore hm hf) (hm.annotation ha) hkr
    | .C_MethR hv hc hmeth hn hs hi hr hargs hvs ha hfitR =>
      exact .C_MethR (context_value hv hA hstore hm hf) hc hmeth hn hs (hm.signature hi)
        (by simpa only [hm.length] using hr) hargs (context_values hvs hA hstore hm hf) (hm.annotation ha) hfitR
    | .C_External hd hw ha hargs => exact .C_External hd hw ha (context_telArgs hargs hA hstore hm hf)
    | .C_IssuePathBases b sg hb hk ho hp hr he => exact .C_IssuePathBases b sg hb hk ho hp hr he
    | .C_CheckAt hc => exact .C_CheckAt (context_at_call hc hA hstore hm hf)
    | .C_Normal hb => exact .C_Normal (context_comp hb hA hstore hm hf)
    | .C_Sub (vs := vs) ht hl hc hw hs hd hvs hdc htv =>
      have hl' := hl.rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) (hm.transport hf)
        (B := Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)) (Ctx.scope_narrow_le vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
      simp only [renameTy_id] at hl'
      obtain ⟨j1, j2, j3⟩ := hm.vclaims_justified (fun x hx => context_value (hvs x hx) hA hstore hm hf)
        (hdc.narrow (hm.transport hf)) htv
      exact .C_Sub (context_comp ht hA hstore hm hf) hl' hc (by simpa only [hm.length] using hw) (hm.sorted hs)
        (hd.context hm.declaration) j1 j2 j3
    | .C_Eff ht hc => exact .C_Eff (context_comp ht hA hstore hm hf) hc
    | .C_Let (a := x) ht hb hd =>
      refine .C_Let (context_comp ht hA hstore hm hf) ?_ (hd.context hm.declaration)
      have hb' := context_comp hb hA hstore (hm.params hA hstore [x]) (hm.conditions_params hf [x])
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, liftMany_one,
        bindParams, Ctx.extend, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
        List.nil_append, List.cons_append] using hb'
  private theorem context_arms {P B store Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L)
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      HasTypeArmsQ P B store Q C Δ Ξ R obs arms a b e L := by
    match h with
    | .nil ha => exact .nil (hm.annotation ha)
    | .plain (δ := δ) (alts := alts) (links := links) hp hvf hfw hw hb hs =>
      have hw' : FactsWF P C Δ (pathFacts obs (matchedTests alts ++ excludedTests alts)) := by
        intro p hp
        simpa only [predBind_id] using (hw p hp).map hm.values hm.references hm.declaration
      have hmf := Entails.extend_conditions hf (added := pathFacts obs (matchedTests alts)) (added' := pathFacts obs (matchedTests alts)) (by simp)
      have hef := Entails.extend_conditions hf (added := pathFacts obs (excludedTests alts)) (added' := pathFacts obs (excludedTests alts)) (by simp)
      have hmm := hm.add_conditions (pathFacts obs (matchedTests alts)) hA hstore
      have hme := hm.add_conditions (pathFacts obs (excludedTests alts)) hA hstore
      have hparams := hmm.params hA hstore δ
      have hfw' : FactsWF P C (bindParams Δ δ) (fieldFacts δ.length obs links) := by
        intro p hp
        simpa only [predBind_id] using (hfw p hp).map hparams.values hparams.references hparams.declaration
      have hparamsF := hparams.add_conditions (fieldFacts δ.length obs links) hA hstore
      have hconds := Entails.extend_conditions (hmm.conditions_params hmf δ) (added := fieldFacts δ.length obs links) (added' := fieldFacts δ.length obs links) (by simp)
      exact .plain hp hvf hfw' hw' (context_comp hb hA hstore hparamsF hconds) (context_arms hs hA hstore hme hef)
    | .guarded (δ := δ) (alts := alts) (p := p) (links := links) hp hvf hfw hw hgp hg hb hs =>
      have hw' : FactsWF P C Δ (pathFacts obs (matchedTests alts ++ excludedTests alts)) := by
        intro p hp
        simpa only [predBind_id] using (hw p hp).map hm.values hm.references hm.declaration
      have hmf := Entails.extend_conditions hf (added := pathFacts obs (matchedTests alts)) (added' := pathFacts obs (matchedTests alts)) (by simp)
      have hmm := hm.add_conditions (pathFacts obs (matchedTests alts)) hA hstore
      have hparams := hmm.params hA hstore δ
      have hfw' : FactsWF P C (bindParams Δ δ) (fieldFacts δ.length obs links) := by
        intro p hp
        simpa only [predBind_id] using (hfw p hp).map hparams.values hparams.references hparams.declaration
      have hparamsF := hparams.add_conditions (fieldFacts δ.length obs links) hA hstore
      have hguard := hparamsF.hideConts hA hstore
      have hconds := Entails.extend_conditions (hmm.conditions_params hmf δ) (added := fieldFacts δ.length obs links) (added' := fieldFacts δ.length obs links) (by simp)
      refine .guarded hp hvf hfw' hw' (hguard.annotation hgp)
        (context_comp hg hA hstore hguard (fun p hp => (hconds p hp).hideConts)) ?_
        (context_arms hs hA hstore hm hf)
      exact context_comp hb hA hstore
        (hparamsF.add_conditions [p.open (.boolean true)] hA hstore)
        (Entails.conditions_cons hconds (.hyp (List.mem_append_right _ List.mem_cons_self)))
  private theorem context_clauses {P B store Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L)
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ) (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) :
      HasTypeClausesQ P B store Q C Δ Ξ R eb cs t e L := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) hc hn hN hK hw hb hs =>
      exact .cons hc hn hN hK hw (context_comp hb hA hstore.hide (hm.clause hA hstore sg t e)
        (hm.conditions_clause hA hstore hf sg t e)) (context_clauses hs hA hstore hm hf)
    | .consRanges (od := od) hd hl hn hN hK hw hb hs =>
      exact .consRanges hd hl hn hN hK hw (fun us hu =>
        context_comp (hb us hu) hA hstore.hide (hm.clause hA hstore (od.sigR us) t e)
          (hm.conditions_clause hA hstore hf (od.sigR us) t e)) (context_clauses hs hA hstore hm hf)
  private theorem context_failure {P B store Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B store Q C Γ Φ E R cs t e L)
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ) (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) :
      HasFailureClause P B store Q C Δ Ξ E R cs t e L := by
    match h with
    | .one ha ht he hb =>
      exact .one (hm.annotation ha) (hm.annotation ht) (fun f hf => hm.annotation (he f hf))
        (context_comp hb hA hstore.hide (hm.failure hA hstore E) (hm.conditions_failure hA hstore hf E))
  private theorem context_telArgs {P B store Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e)
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      HasTypeTelArgsQ P B store Q C Δ Ξ vs t a e := by
    match h with
    | .done ha => exact .done (hm.annotation ha)
    | .param ha hv ht =>
      exact .param (hm.annotation ha) (context_value hv hA hstore hm hf)
        (context_telArgs ht hA hstore hm hf)

  private theorem context_telBody {P B store Q C Γ Φ t body}
      (h : TelBodyTy P B store Q C Γ Φ t body)
      (hA : Builtins.ValueAssumptions P B) (hw : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      TelBodyTy P B store Q C Δ Ξ t body := by
    match h with
    | .done hb => exact .done (context_comp hb hA hw hm hf)
    | .param (a := a) hb =>
      exact .param (context_telBody hb hA hw (by simpa only [bindParams_single,List.length_cons,List.length_nil,Nat.zero_add,liftMany_one] using hm.params hA hw [a])
        (by simpa only [bindParams_single,List.length_cons,List.length_nil,Nat.zero_add,liftMany_one] using hm.conditions_params hf [a]))

  private theorem context_at_call {P B store Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B store Q C Γ Φ kind name shape bases pattern input index)
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
      (hm : ContextMap P B store Q C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      AtCallAdmissible P B store Q C Δ Ξ kind name shape bases pattern input index := by
    match h with
    | .mk hs hk hb hp ht hv hw hi =>
      exact .mk hs hk (fun v he => context_value (hb v he) hA hstore hm hf)
        (context_value hp hA hstore hm hf) ht (context_value hv hA hstore hm hf) hw hi
    | .text hs hk hb hp ht hv hw hi =>
      exact .text hs hk (fun v he => context_value (hb v he) hA hstore hm hf)
        (context_value hp hA hstore hm hf) ht (context_value hv hA hstore hm hf) hw hi

end

/-- 外側で検査した部分型による一位置の置換と、後続の束縛の列。 -/
inductive Ctx.Narrows (P : Program) (C : TypeCtx) : Ctx → List Pred → Ctx → List Pred → Prop where
  | here {Γ Φ a b} : Ty.LeQ P [] .empty Γ Φ a b → a.WF 0 C.length Γ.length → b.WF 0 C.length Γ.length → b.Sorted Γ → Ty.Declared P C Γ b →
      Narrows P C (Γ.extend b) (Φ.map Pred.lift) (Γ.extend a) (Φ.map Pred.lift)
  | under {Γ Φ Δ Ξ} : Narrows P C Γ Φ Δ Ξ → (a : Ty) →
      Narrows P C (Γ.extend a) (Φ.map Pred.lift) (Δ.extend a) (Ξ.map Pred.lift)
  | underNone {Γ Φ Δ Ξ} : Narrows P C Γ Φ Δ Ξ →
      Narrows P C Γ.extendNone (Φ.map Pred.lift) Δ.extendNone (Ξ.map Pred.lift)

theorem Ctx.Narrows.conditions {P C Γ Φ Δ Ξ} (h : Ctx.Narrows P C Γ Φ Δ Ξ) : Φ = Ξ := by
  induction h with
  | here _ _ _ _ _ => rfl
  | under _ _ ih | underNone _ ih => exact congrArg (List.map Pred.lift) ih

private theorem Ctx.Narrows.contextMap {P B store Q C Γ Φ Δ Ξ}
    (h : Ctx.Narrows P C Γ Φ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) : ContextMap P B store Q C Γ Δ Ξ := by
  induction h with
  | @here Γ Φ a b hl haw hw hs hd =>
    constructor
    · simp [Ctx.extend]
    · intro i t hi ho
      cases i with
      | zero =>
        simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi
        have hb : ¬ b.Ordinary := fun hh => ho ((Ty.ordinary_shiftV _ _ _).mpr hh)
        cases b <;> simp at hb
        case cont bin bout eff =>
          have heq := contView_le hl
          have hav : contView a ≠ none := by
            intro hn
            have haOrd : a.NotContCore := (contView_none a).mp hn
            have hbOrd := hl.notContCore.mp haOrd
            exact hbOrd bin bout eff rfl
          obtain ⟨bin',bout',eff',hac⟩ : ∃ bin' bout' eff', a = .cont bin' bout' eff' := by
            cases hc : contView a with
            | none => exact False.elim (hav hc)
            | some triple =>
              obtain ⟨bin',bout',eff'⟩ := triple
              exact ⟨bin',bout',eff',contView_wf haw hc⟩
          rw [hac] at heq
          have heq' : (Ty.cont bin' bout' eff').norm = (Ty.cont bin bout eff).norm := by
            exact congrArg (fun x : Ty × Ty × Eff => Ty.cont x.1 x.2.1 x.2.2) (Option.some.inj heq)
          refine ⟨a.shiftV 1 0, rfl, ?_, Or.inr ⟨bin'.shiftV 1 0,bout'.shiftV 1 0,Eff.shiftV 1 0 eff', by rw [hac]; rfl, ?_⟩⟩
          · simpa only [Ty.norm_shiftV, hac] using congrArg (Ty.shiftV 1 0) heq'
          · exact (ShiftMap.outer Γ [a]).annotation ⟨hw,hs,hd⟩
        case refined core pred =>
          obtain ⟨bin,bout,eff,he⟩ := hb
          exact False.elim (hw.2.2 bin bout eff he)
      | succ i => exact ⟨_,hi,rfl,Or.inl rfl⟩
    · intro i t hi ho
      cases i with
      | zero =>
        simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi
        have hoa : a.Ordinary :=
          (hl.notContCore.mpr (Ty.notContCore_of_wf_ordinary hw ((Ty.ordinary_shiftV _ _ _).mp ho))).ordinary
        have hv : HasTypeVQ P B store Q C (Γ.extend a) (Φ.map Pred.lift) (.var 0) (a.shiftV 1 0) :=
          .V_Var rfl ((Ty.ordinary_shiftV _ _ _).mpr hoa)
        have hm := ShiftMap.outer Γ [a]
        have hl' := hl.rawBind (renEnv (shiftIndex 1 0)) (hm.transport (Ξ := Φ.map Pred.lift) (fun p hp => by
          change Entails [] .empty _ _ p.lift
          exact .hyp (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))) (ScopeLe.refl _)
        change Ty.LeQ P [] .empty (Γ.extend a) (Φ.map Pred.lift) (renameTy (shiftIndex 1 0) a) (renameTy (shiftIndex 1 0) b) at hl'
        rw [renameTy_shiftIndex] at hl'
        exact .V_Sub₀ hv hl' (hm.wf hw) (hm.sorted hs) (hm.declared hd)
      | succ i =>
        exact .V_Var (by simpa only [Ctx.extend, List.getElem?_cons_succ] using hi) ho
  | under h a ih =>
    have hm := ih.params hA hstore [a]
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, liftMany_one,
      bindParams, Ctx.extend, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append] using hm
  | underNone h ih => exact ih.none hA hstore

theorem HasTypeVQ.narrow {P B store Q C Γ Φ v a Δ Ξ}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    HasTypeVQ P B store Q C Δ Ξ v a :=
  context_value h hA hstore (hn.contextMap hA hstore) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasTypeVsQ.narrow {P B store Q C Γ Φ vs as Δ Ξ}
    (h : HasTypeVsQ P B store Q C Γ Φ vs as) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    HasTypeVsQ P B store Q C Δ Ξ vs as :=
  context_values h hA hstore (hn.contextMap hA hstore) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasTypeEachQ.narrow {P B store Q C Γ Φ vs a Δ Ξ}
    (h : HasTypeEachQ P B store Q C Γ Φ vs a) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    HasTypeEachQ P B store Q C Δ Ξ vs a :=
  context_each h hA hstore (hn.contextMap hA hstore) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasTypeCQ.narrow {P B store Q C Γ Φ R m a e L Δ Ξ}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    HasTypeCQ P B store Q C Δ Ξ R m a e L :=
  context_comp h hA hstore (hn.contextMap hA hstore) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem TelBodyTy.narrow {P B store Q C Γ Φ t body Δ Ξ}
    (h : TelBodyTy P B store Q C Γ Φ t body)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    TelBodyTy P B store Q C Δ Ξ t body :=
  context_telBody h hA hw (hn.contextMap hA hw) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasTypeTelArgsQ.narrow {P B store Q C Γ Φ vs t a e Δ Ξ}
    (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    HasTypeTelArgsQ P B store Q C Δ Ξ vs t a e :=
  context_telArgs h hA hstore (hn.contextMap hA hstore)
    (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasTypeArmsQ.narrow {P B store Q C Γ Φ R obs arms a b e L Δ Ξ}
    (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF)
    (hn : Ctx.Narrows P C Γ Φ Δ Ξ) : HasTypeArmsQ P B store Q C Δ Ξ R obs arms a b e L :=
  context_arms h hA hstore (hn.contextMap hA hstore)
    (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasTypeClausesQ.narrow {P B store Q C Γ Φ R eb cs t e L Δ Ξ}
    (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L) (hA : Builtins.ValueAssumptions P B)
    (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) : HasTypeClausesQ P B store Q C Δ Ξ R eb cs t e L :=
  context_clauses h hA hstore (hn.contextMap hA hstore) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem HasFailureClause.narrow {P B store Q C Γ Φ E R cs t e L Δ Ξ}
    (h : HasFailureClause P B store Q C Γ Φ E R cs t e L) (hA : Builtins.ValueAssumptions P B)
    (hstore : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) : HasFailureClause P B store Q C Δ Ξ E R cs t e L :=
  context_failure h hA hstore (hn.contextMap hA hstore) (fun _ hp => .hyp (List.mem_append_right _ (hn.conditions ▸ hp)))

theorem ImageOk.narrow {P B store Q C Γ Φ Δ Ξ R0 ν i a}
    (h : ImageOk P B store Q C Γ Φ R0 ν i a)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (hn : Ctx.Narrows P C Γ Φ Δ Ξ) :
    ImageOk P B store Q C Δ Ξ R0 ν i a := by
  match h with
  | .ordinary ho hv => exact .ordinary ho (hv.narrow hA hw hn)
  | .contLoc he ht ha hv hl hr => exact .contLoc he ht ha hv hl hr
  | .hidden ho hc => exact .hidden ho hc
  | .contVar he hv hi =>
    obtain ⟨b,t,e,hi,heq⟩ := hi
    obtain ⟨a',hi',hn,hann⟩ := (hn.contextMap (Q := Q) hA hw).continuations _ _ hi
      (by simp [Ty.Ordinary,Ty.core])
    rcases hann with hsame | ⟨b',t',e',hshape,ha⟩
    · rw [hsame] at hi'
      exact .contVar he hv ⟨b,t,e,hi',heq⟩
    · rw [hshape] at hi' hn
      exact .contVar he hv ⟨b',t',e',hi',hn.trans heq⟩

end Benitoite.Release.Refinement
