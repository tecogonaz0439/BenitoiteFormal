import Benitoite.Release.Refinement.ContextNormTransportMaps
import Benitoite.Release.Refinement.ObsTypingContext

/-! # 正規化した束縛型からの型付けの移送

文脈の対応の下で型付けの判断を元の文脈へ移すことを、判断の相互の帰納法で示す。
-/

namespace Benitoite.Release.Refinement.ContextNormTransport
noncomputable section

theorem ContextMap.toObsMap {P B store Q C Γ Δ Ξ} (h : ContextMap P B store Q C Γ Δ Ξ) : ObsMap P B C Γ Δ Ξ :=
  ⟨h.length, fun i a hi ho => (h.lookup i a hi ho).toObsTyped rfl, h.termImages, h.references, h.declaration,
    fun _ ha => h.sorted ha, fun _ hf => h.transport hf⟩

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
    | .V_Sub (vs := vs) hv hl hw hs hd hvs hdc =>
      have hl' := hl.rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) (hm.transport hf)
        (B := Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)) (Ctx.scope_narrow_le vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
      simp only [renameTy_id] at hl'
      obtain ⟨j1, j2⟩ := VClaims.justified_vclaimsFrom (fun i a hi ho => (hm.lookup i a hi ho).toObsTyped rfl)
        (fun x hx => (hvs x hx).context hm.toObsMap hf)
        (hdc.narrow (hm.transport hf))
      exact .V_Sub (context_value hv hA hstore hm hf) hl' (by simpa only [hm.length] using hw) (hm.sorted hs)
        (hd.context hm.declaration) j1 j2
    | .V_Refine (vs := vs) hv hi ht hs hw he hda hdp hvs hdc =>
      obtain ⟨j1, j2⟩ := VClaims.justified_vclaimsFrom (fun i a hi ho => (hm.lookup i a hi ho).toObsTyped rfl)
        (fun x hx => (hvs x hx).context hm.toObsMap hf)
        (hdc.narrow (hm.transport hf))
      refine .V_Refine (context_value hv hA hstore hm hf) hi ht ?_ (by simpa only [hm.length] using hw) ?_
        (hda.context hm.declaration) ?_ j1 j2
      · simpa only [upValues_id, predBind_id] using Pred.sorted_bind hs (fun i => some (.var i)) (fun _ h => h) id hm.termImages hm.references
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
      exact ⟨hv,s,by simpa only [termBind_id] using Term.hasSort_termBind hs _ hm.termImages hm.references⟩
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
    | .C_Sub (vs := vs) ht hl hc hw hs hd hvs hdc =>
      have hl' := hl.rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) (hm.transport hf)
        (B := Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)) (Ctx.scope_narrow_le vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
      simp only [renameTy_id] at hl'
      obtain ⟨j1, j2⟩ := VClaims.justified_vclaimsFrom (fun i a hi ho => (hm.lookup i a hi ho).toObsTyped rfl)
        (fun x hx => (hvs x hx).context hm.toObsMap hf)
        (hdc.narrow (hm.transport hf))
      exact .C_Sub (context_comp ht hA hstore hm hf) hl' hc (by simpa only [hm.length] using hw) (hm.sorted hs)
        (hd.context hm.declaration) j1 j2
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
        simpa only [predBind_id] using (hw p hp).map hm.termImages hm.references hm.declaration
      have hmf := Entails.extend_conditions hf (added := pathFacts obs (matchedTests alts)) (added' := pathFacts obs (matchedTests alts)) (by simp)
      have hef := Entails.extend_conditions hf (added := pathFacts obs (excludedTests alts)) (added' := pathFacts obs (excludedTests alts)) (by simp)
      have hmm := hm.add_conditions (pathFacts obs (matchedTests alts)) hA hstore
      have hme := hm.add_conditions (pathFacts obs (excludedTests alts)) hA hstore
      have hparams := hmm.params hA hstore δ
      have hfw' : FactsWF P C (bindParams Δ δ) (fieldFacts δ.length obs links) := by
        intro p hp
        simpa only [predBind_id] using (hfw p hp).map hparams.termImages hparams.references hparams.declaration
      have hparamsF := hparams.add_conditions (fieldFacts δ.length obs links) hA hstore
      have hconds := Entails.extend_conditions (hmm.conditions_params hmf δ) (added := fieldFacts δ.length obs links) (added' := fieldFacts δ.length obs links) (by simp)
      exact .plain hp hvf hfw' hw' (context_comp hb hA hstore hparamsF hconds) (context_arms hs hA hstore hme hef)
    | .guarded (δ := δ) (alts := alts) (p := p) (links := links) hp hvf hfw hw hgp hg hb hs =>
      have hw' : FactsWF P C Δ (pathFacts obs (matchedTests alts ++ excludedTests alts)) := by
        intro p hp
        simpa only [predBind_id] using (hw p hp).map hm.termImages hm.references hm.declaration
      have hmf := Entails.extend_conditions hf (added := pathFacts obs (matchedTests alts)) (added' := pathFacts obs (matchedTests alts)) (by simp)
      have hmm := hm.add_conditions (pathFacts obs (matchedTests alts)) hA hstore
      have hparams := hmm.params hA hstore δ
      have hfw' : FactsWF P C (bindParams Δ δ) (fieldFacts δ.length obs links) := by
        intro p hp
        simpa only [predBind_id] using (hfw p hp).map hparams.termImages hparams.references hparams.declaration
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
        (context_comp hb hA hstore.hide (hm.underFailure hA hstore E) (hm.conditions_failure hA hstore hf E))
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

/-- 同じコードを各型付け判断の文脈へ移す公開の入口。 -/
theorem ContextMap.value {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    HasTypeVQ P B store Q C Δ Ξ v a :=
  context_value h hA hstore hm hf

theorem ContextMap.values {P B store Q C Γ Φ vs as}
    (h : HasTypeVsQ P B store Q C Γ Φ vs as) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    HasTypeVsQ P B store Q C Δ Ξ vs as :=
  context_values h hA hstore hm hf

theorem ContextMap.each {P B store Q C Γ Φ vs a}
    (h : HasTypeEachQ P B store Q C Γ Φ vs a) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    HasTypeEachQ P B store Q C Δ Ξ vs a :=
  context_each h hA hstore hm hf

theorem ContextMap.comp {P B store Q C Γ Φ R m a e L}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    HasTypeCQ P B store Q C Δ Ξ R m a e L :=
  context_comp h hA hstore hm hf

theorem ContextMap.arms {P B store Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    HasTypeArmsQ P B store Q C Δ Ξ R obs arms a b e L :=
  context_arms h hA hstore hm hf

theorem ContextMap.clauses {P B store Q C Γ Φ R eb cs t e L}
    (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ) (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) :
    HasTypeClausesQ P B store Q C Δ Ξ R eb cs t e L :=
  context_clauses h hA hstore hm hf

theorem ContextMap.failure {P B store Q C Γ Φ E R cs t e L}
    (h : HasFailureClause P B store Q C Γ Φ E R cs t e L)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ) (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) :
    HasFailureClause P B store Q C Δ Ξ E R cs t e L :=
  context_failure h hA hstore hm hf

theorem ContextMap.telArgs {P B store Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    HasTypeTelArgsQ P B store Q C Δ Ξ vs t a e :=
  context_telArgs h hA hstore hm hf

theorem ContextMap.telBody {P B store Q C Γ Φ t body}
    (h : TelBodyTy P B store Q C Γ Φ t body)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    TelBodyTy P B store Q C Δ Ξ t body :=
  context_telBody h hA hw hm hf

theorem ContextMap.atCall {P B store Q C Γ Φ kind name shape bases pattern input index}
    (h : AtCallAdmissible P B store Q C Γ Φ kind name shape bases pattern input index)
    (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) {Δ Ξ}
    (hm : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    AtCallAdmissible P B store Q C Δ Ξ kind name shape bases pattern input index :=
  context_at_call h hA hstore hm hf

private def Shape (a : Ty) : Prop :=
  a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a

private theorem Shape.of_wf {nr nt nv a} (hw : a.WF nr nt nv) : Shape a := by
  cases a with
  | cont b t e => exact Or.inr (Or.inl ⟨b, t, e, rfl⟩)
  | refined a p => exact Or.inl hw.2.2
  | _ => exact Or.inl (by intro b t e he; cases he)

private theorem Shape.shiftV {a : Ty} (h : Shape a) (k c : Nat) : Shape (a.shiftV k c) := by
  rcases h with ho | ⟨b,t,e,rfl⟩ | hn
  · exact Or.inl ((Ty.ordinary_shiftV _ _ _).mpr ho)
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr (by rw [Ty.norm_shiftV, hn]))

private def ContextShape (Γ : Ctx) : Prop := ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Shape a

private theorem ContextShape.extend {Γ a} (h : ContextShape Γ) (ha : Shape a) :
    ContextShape (Γ.extend a) := by
  intro i b hb
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst b
    exact ha.shiftV 1 0
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hb
    obtain ⟨oa, ho, he⟩ := Option.map_eq_some_iff.mp hb
    cases oa with
    | none => cases he
    | some a => cases he; exact (h i a ho).shiftV 1 0

private theorem ContextShape.many {Γ nt n ps} (h : ContextShape Γ)
    (hw : BinderTypes.LocalWF nt n ps) : ContextShape (Γ.extendMany ps) := by
  induction ps generalizing Γ n with
  | nil => exact h
  | cons a as ih => exact ih (h.extend (Shape.of_wf hw.1)) hw.2

/-- 正規化した束縛型から同じ正規形の元の文脈へ、計算と結果を変えずに移す。 -/
theorem comp {P B store Q C Γ Δ Φ R m a e L}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hn : Γ.NormEq Δ)
    (hΓ : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.norm = a)
    (hΔ : ∀ (i : Nat) (a : Ty), Δ[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a) :
    HasTypeCQ P B store Q C Δ Φ R m a e L := by
  have hm : ContextMap P B store Q C Γ Δ Φ := by
    constructor
    · exact hn.length.symm
    · intro i a hi ho
      obtain ⟨b, hb, he⟩ := hn.lookup hi
      have he' : b.norm = a := he.symm.trans (hΓ i a hi)
      refine ⟨b, hb, he.symm, ?_⟩
      rcases hΔ i b hb with hbOrd | hbCont | hbNorm
      · exact False.elim (ho ((Ty.ordinary_norm a).mp (he ▸ (Ty.ordinary_norm b).mpr hbOrd)))
      · obtain ⟨bin, bout, eff, rfl⟩ := hbCont
        exact Or.inr ⟨bin, bout, eff, rfl, hΓ i a hi⟩
      · exact Or.inl (hbNorm.symm.trans he')
    · intro i a hi ho
      obtain ⟨b, hb, he⟩ := hn.lookup hi
      have he' : b.norm = a := he.symm.trans (hΓ i a hi)
      rw [← he']
      exact .V_Normal (.V_Var hb ((Ty.ordinary_norm b).mp (he'.symm ▸ ho)))
  exact context_comp h hA hw hm (fun p hp => .hyp (List.mem_append_right _ hp))

/-- 操作の引数型の整形式だけから、元の節の文脈へ戻すための形を得る。 -/
theorem clause_shape {sg : OpSig} (hw : sg.WF) {Γ : Ctx}
    (hn : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.norm = a) (t : Ty) (e : Eff) :
    ∀ (i : Nat) (a : Ty), (sg.context Γ t e)[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a := by
  have hbase : ContextShape (Γ.shiftE sg.tparams.length) := by
    intro i a hi
    simp only [Ctx.shiftE, Ctx.shiftEAt, List.getElem?_map] at hi
    obtain ⟨oa, ho, he⟩ := Option.map_eq_some_iff.mp hi
    cases oa with
    | none => cases he
    | some a =>
      cases he
      exact Or.inr (Or.inr (by rw [Ty.norm_shiftTypes, hn i a ho]))
  exact (hbase.many hw.1).extend (Or.inr (Or.inl ⟨_, _, _, rfl⟩))

end
end Benitoite.Release.Refinement.ContextNormTransport
