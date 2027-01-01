import Benitoite.Release.Refinement.WeakenDerivesConditions

/-! # 型付けの判断の条件を、範囲を持つ導出で弱める

判断の条件 `Φ` の各要素を、条件の列 `Ξ` から `Ctx.Derives` で導けるとき、同じ文脈・項・型・エフェクトの判断が
`Ξ` で成り立つことを、判断の相互の帰納法で示す。値の番号はずらさない。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

mutual
  theorem HasTypeVQ.weaken_conditions_derives {P B store Q C Γ Φ v a}
      (h : HasTypeVQ P B store Q C Γ Φ v a) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeVQ P B store Q C Γ Ξ v a := by
    match h with
    | .V_Var hi ho => exact .V_Var hi ho
    | .V_Const hc => exact .V_Const hc
    | .V_Lam (ps := ps) hn hw hs hb hd =>
      exact .V_Lam hn hw hs (HasTypeCQ.weaken_conditions_derives hb hA hstore.hide
        (Ctx.Derives.all_params hA.toValueAssumptions hstore
          (Ctx.Derives.all_hide (Q' := Q) hA.toValueAssumptions hstore hf) ps)) hd
    | .V_DependentLam ha hb =>
      exact .V_DependentLam ha (TelBodyTy.weaken_conditions_derives hb hA hstore.hide
        (Ctx.Derives.all_hide hA.toValueAssumptions hstore hf))
    | .V_Closure ha hw hb => exact .V_Closure ha hw hb
    | .V_List he hw hs hd =>
      exact .V_List (HasTypeEachQ.weaken_conditions_derives he hA hstore hf) hw hs hd
    | .V_Fun hd hn hr ha hi => exact .V_Fun hd hn hr ha hi
    | .V_Prim hb hr hn ha hi => exact .V_Prim hb hr hn ha hi
    | .V_Op ho hn ha hi hkr => exact .V_Op ho hn ha hi hkr
    | .V_OpR ho hn hf' ha hi => exact .V_OpR ho hn hf' ha hi
    | .V_ExternalRef hd hw ha hi => exact .V_ExternalRef hd hw ha hi
    | .V_ExternalHandle h' td hd hc hr hn ha => exact .V_ExternalHandle h' td hd hc hr hn ha
    | .V_PathBases hs => exact .V_PathBases hs
    | .V_ScopePattern hw hc hk => exact .V_ScopePattern hw hc hk
    | .V_Checked hk hc hm hrwf htw => exact .V_Checked hk hc hm hrwf htw
    | .V_CheckedRequest hk hc hv hg ht hm hrwf => exact .V_CheckedRequest hk hc hv hg ht hm hrwf
    | .V_CheckedAt hw hrwf => exact .V_CheckedAt hw hrwf
    | .V_AtError hs => exact .V_AtError hs
    | .V_Map hk hv hn hs ha hb =>
      exact .V_Map (HasTypeEachQ.weaken_conditions_derives hk hA hstore hf)
        (HasTypeEachQ.weaken_conditions_derives hv hA hstore hf) hn hs ha hb
    | .V_Set hv hs ha => exact .V_Set (HasTypeEachQ.weaken_conditions_derives hv hA hstore hf) hs ha
    | .V_Dict hi hs ht hk hw htarget hv ha hfit =>
      exact .V_Dict hi hs ht hk hw htarget (HasTypeVsQ.weaken_conditions_derives hv hA hstore hf) ha hfit
    | .V_Raise ha hot hoe hkind => exact .V_Raise ha hot hoe hkind
    | .V_LocRef hl hd => exact .V_LocRef hl hd
    | .V_LocLazy hl hd => exact .V_LocLazy hl hd
    | .V_Bytes hb => exact .V_Bytes hb
    | .V_Con hc hn hk hw hv ha =>
      exact .V_Con hc hn hk hw (HasTypeVsQ.weaken_conditions_derives hv hA hstore hf) ha
    | .V_Super hv hc hmemb hd =>
      exact .V_Super (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hc hmemb hd
    | .V_Normal hv => exact (HasTypeVQ.weaken_conditions_derives hv hA hstore hf).V_Normal
    | .V_Sub hv hl hw hs hd hvs hdc =>
      obtain ⟨_, ⟨j, s⟩, _, hle⟩ := VClaims.weaken_derives hA.toValueAssumptions hf hvs hdc
      exact .V_Sub (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) (hle _ _ hl) hw hs hd j s
    | .V_Refine hv hi ht hs hw he hda hdp hvs hdc =>
      obtain ⟨_, ⟨j, s⟩, hent, _⟩ := VClaims.weaken_derives hA.toValueAssumptions hf hvs hdc
      exact .V_Refine (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hi ht hs hw (hent _ he) hda hdp j s
  termination_by structural h
  theorem HasTypeVsQ.weaken_conditions_derives {P B store Q C Γ Φ vs as}
      (h : HasTypeVsQ P B store Q C Γ Φ vs as) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeVsQ P B store Q C Γ Ξ vs as := by
    match h with
    | .nil => exact .nil
    | .cons hv ht =>
      exact .cons (HasTypeVQ.weaken_conditions_derives hv hA hstore hf)
        (HasTypeVsQ.weaken_conditions_derives ht hA hstore hf)
  termination_by structural h
  theorem HasTypeEachQ.weaken_conditions_derives {P B store Q C Γ Φ vs a}
      (h : HasTypeEachQ P B store Q C Γ Φ vs a) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeEachQ P B store Q C Γ Ξ vs a := by
    match h with
    | .nil => exact .nil
    | .cons hv ht =>
      exact .cons (HasTypeVQ.weaken_conditions_derives hv hA hstore hf)
        (HasTypeEachQ.weaken_conditions_derives ht hA hstore hf)
  termination_by structural h
  theorem HasTypeCQ.weaken_conditions_derives {P B store Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B store Q C Γ Φ R m a e L) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeCQ P B store Q C Γ Ξ R m a e L := by
    match h with
    | .C_BuilderLet ha hk hb hd =>
      exact .C_BuilderLet ha hk (HasTypeCQ.weaken_conditions_derives hb hA hstore
        (Ctx.Derives.all_lift hA.toValueAssumptions hf none)) hd
    | .C_BuilderOp ha hk hr hv =>
      exact .C_BuilderOp ha hk hr (HasTypeVsQ.weaken_conditions_derives hv hA hstore hf)
    | .C_Return hv => exact .C_Return (HasTypeVQ.weaken_conditions_derives hv hA hstore hf)
    | .C_App hv hs =>
      exact .C_App (HasTypeVQ.weaken_conditions_derives hv hA hstore hf)
        (HasTypeVsQ.weaken_conditions_derives hs hA hstore hf)
    | .C_DependentApp hv ht =>
      exact .C_DependentApp (HasTypeVQ.weaken_conditions_derives hv hA hstore hf)
        (HasTypeTelArgsQ.weaken_conditions_derives ht hA hstore hf)
    | .C_Normal hb => exact (HasTypeCQ.weaken_conditions_derives hb hA hstore hf).C_Normal
    | .C_If (t := t) hv ht hm hn =>
      exact .C_If (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) ht
        (HasTypeCQ.weaken_conditions_derives hm hA hstore
          (Ctx.Derives.all_added hA.toValueAssumptions hstore hf [boolCond t true]))
        (HasTypeCQ.weaken_conditions_derives hn hA hstore
          (Ctx.Derives.all_added hA.toValueAssumptions hstore hf [boolCond t false]))
    | .C_Match hv ho ha hdecl hx =>
      exact .C_Match (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) ho
        (HasTypeArmsQ.weaken_conditions_derives ha hA hstore hf) hdecl hx
    | .C_Lazy hb ha =>
      exact .C_Lazy (HasTypeCQ.weaken_conditions_derives hb hA hstore.hide
        (Ctx.Derives.all_hide hA.toValueAssumptions hstore hf)) ha
    | .C_Escape hv ha => exact .C_Escape (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) ha
    | .C_Use hv hr hb he =>
      exact .C_Use (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hr
        (HasTypeCQ.weaken_conditions_derives hb hA hstore hf) he
    | .C_Handle hb hc hh =>
      exact .C_Handle (HasTypeCQ.weaken_conditions_derives hb hA hstore hf) hc
        (HasTypeClausesQ.weaken_conditions_derives hh hA hstore hf)
    | .C_Handle_Fail hb hc hn hh =>
      exact .C_Handle_Fail (HasTypeCQ.weaken_conditions_derives hb hA hstore hf) hc hn
        (HasFailureClause.weaken_conditions_derives hh hA hstore hf)
    | .C_Resume hi hv hd => exact .C_Resume hi (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hd
    | .C_ResumeNorm hi hv hd =>
      exact .C_ResumeNorm hi (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hd
    | .C_ResumeLNorm hl hr hv hd =>
      exact .C_ResumeLNorm hl hr (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hd
    | .C_ResumeL hl hv hd => exact .C_ResumeL hl (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hd
    | .C_Meth hv hc hmeth hn hs hi hr hargs hvs ha hkr =>
      exact .C_Meth (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hc hmeth hn hs hi hr hargs
        (HasTypeVsQ.weaken_conditions_derives hvs hA hstore hf) ha hkr
    | .C_MethR hv hc hmeth hn hs hi hr hargs hvs ha hfitR =>
      exact .C_MethR (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hc hmeth hn hs hi hr hargs
        (HasTypeVsQ.weaken_conditions_derives hvs hA hstore hf) ha hfitR
    | .C_External hd hw ha hargs =>
      exact .C_External hd hw ha (HasTypeTelArgsQ.weaken_conditions_derives hargs hA hstore hf)
    | .C_IssuePathBases b sg hb hk ho hp hr he => exact .C_IssuePathBases b sg hb hk ho hp hr he
    | .C_CheckAt hc => exact .C_CheckAt (AtCallAdmissible.weaken_conditions_derives hc hA hstore hf)
    | .C_Sub ht hl hc hw hs hd hvs hdc =>
      obtain ⟨_, ⟨j, s⟩, _, hle⟩ := VClaims.weaken_derives hA.toValueAssumptions hf hvs hdc
      exact .C_Sub (HasTypeCQ.weaken_conditions_derives ht hA hstore hf) (hle _ _ hl) hc hw hs hd j s
    | .C_Eff ht hc => exact .C_Eff (HasTypeCQ.weaken_conditions_derives ht hA hstore hf) hc
    | .C_Let (a := x) ht hb hd =>
      exact .C_Let (HasTypeCQ.weaken_conditions_derives ht hA hstore hf)
        (HasTypeCQ.weaken_conditions_derives hb hA hstore
          (Ctx.Derives.all_lift hA.toValueAssumptions hf (some x))) hd
  termination_by structural h
  theorem HasTypeArmsQ.weaken_conditions_derives {P B store Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeArmsQ P B store Q C Γ Ξ R obs arms a b e L := by
    have hV := hA.toValueAssumptions
    match h with
    | .nil ha => exact .nil ha
    | .plain (δ := δ) (alts := alts) (links := links) hp hvf hfw hw hb hs =>
      have hconds := Ctx.Derives.all_added hV hstore
        (Ctx.Derives.all_params (Q' := Q) hV hstore
          (Ctx.Derives.all_added hV hstore hf (pathFacts obs (matchedTests alts))) δ)
        (fieldFacts δ.length obs links)
      exact .plain hp hvf hfw hw (HasTypeCQ.weaken_conditions_derives hb hA hstore hconds)
        (HasTypeArmsQ.weaken_conditions_derives hs hA hstore
          (Ctx.Derives.all_added hV hstore hf (pathFacts obs (excludedTests alts))))
    | .guarded (δ := δ) (alts := alts) (p := p) (links := links) hp hvf hfw hw hgp hg hb hs =>
      have hconds := Ctx.Derives.all_added hV hstore
        (Ctx.Derives.all_params (Q' := Q) hV hstore
          (Ctx.Derives.all_added hV hstore hf (pathFacts obs (matchedTests alts))) δ)
        (fieldFacts δ.length obs links)
      exact .guarded hp hvf hfw hw hgp
        (HasTypeCQ.weaken_conditions_derives hg hA hstore (Ctx.Derives.all_hide hV hstore hconds))
        (HasTypeCQ.weaken_conditions_derives hb hA hstore
          (Ctx.Derives.all_added hV hstore hconds [p.open (.boolean true)]))
        (HasTypeArmsQ.weaken_conditions_derives hs hA hstore hf)
  termination_by structural h
  theorem HasTypeClausesQ.weaken_conditions_derives {P B store Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeClausesQ P B store Q C Γ Ξ R eb cs t e L := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) hc hnames hN hK hw hb hs =>
      exact .cons hc hnames hN hK hw
        (HasTypeCQ.weaken_conditions_derives hb hA hstore.hide (Ctx.Derives.all_clause hA hf sg t e))
        (HasTypeClausesQ.weaken_conditions_derives hs hA hstore hf)
    | .consRanges (od := od) hd hl hn hN hK hw hb hs =>
      exact .consRanges hd hl hn hN hK hw
        (fun us hu => HasTypeCQ.weaken_conditions_derives (hb us hu) hA hstore.hide
          (Ctx.Derives.all_clause hA hf (od.sigR us) t e))
        (HasTypeClausesQ.weaken_conditions_derives hs hA hstore hf)
  termination_by structural h
  theorem HasFailureClause.weaken_conditions_derives {P B store Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B store Q C Γ Φ E R cs t e L) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasFailureClause P B store Q C Γ Ξ E R cs t e L := by
    match h with
    | .one ha ht he hb =>
      exact .one ha ht he
        (HasTypeCQ.weaken_conditions_derives hb hA hstore.hide (Ctx.Derives.all_failure hA hf E))
  termination_by structural h
  theorem HasTypeTelArgsQ.weaken_conditions_derives {P B store Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      HasTypeTelArgsQ P B store Q C Γ Ξ vs t a e := by
    match h with
    | .done ha => exact .done ha
    | .param ha hv ht =>
      exact .param ha (HasTypeVQ.weaken_conditions_derives hv hA hstore hf)
        (HasTypeTelArgsQ.weaken_conditions_derives ht hA hstore hf)
  termination_by structural h
  theorem TelBodyTy.weaken_conditions_derives {P B store Q C Γ Φ t body}
      (h : TelBodyTy P B store Q C Γ Φ t body) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      TelBodyTy P B store Q C Γ Ξ t body := by
    match h with
    | .done hb => exact .done (HasTypeCQ.weaken_conditions_derives hb hA hstore hf)
    | .param (a := a) hb =>
      exact .param (TelBodyTy.weaken_conditions_derives hb hA hstore
        (Ctx.Derives.all_lift hA.toValueAssumptions hf (some a)))
  termination_by structural h
  theorem AtCallAdmissible.weaken_conditions_derives {P B store Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B store Q C Γ Φ kind name shape bases pattern input index) {Ξ : List Pred}
      (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) :
      AtCallAdmissible P B store Q C Γ Ξ kind name shape bases pattern input index := by
    match h with
    | .mk hs hk hb hp ht hv hw hi =>
      exact .mk hs hk (fun b he => HasTypeVQ.weaken_conditions_derives (hb b he) hA hstore hf)
        (HasTypeVQ.weaken_conditions_derives hp hA hstore hf) ht
        (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hw hi
    | .text hs hk hb hp ht hv hw hi =>
      exact .text hs hk (fun b he => HasTypeVQ.weaken_conditions_derives (hb b he) hA hstore hf)
        (HasTypeVQ.weaken_conditions_derives hp hA hstore hf) ht
        (HasTypeVQ.weaken_conditions_derives hv hA hstore hf) hw hi
  termination_by structural h
end

end Benitoite.Release.Refinement
