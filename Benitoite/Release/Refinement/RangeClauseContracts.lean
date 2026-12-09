import Benitoite.Release.Refinement.RangeTyping
import Benitoite.Release.Refinement.Step

/-! # 範囲を束縛する利用者の節の署名と本体 -/
namespace Benitoite.Release.Refinement
noncomputable section

theorem OpDecl.sigR_namesWF (od : OpDecl) (us : List RangeExpr)
    (hn : NamesWF od.names od.params) : NamesWF (od.sigR us).names (od.sigR us).params := by
  simpa only [NamesWF,OpDecl.sigR_names,OpDecl.sigR_params_length] using hn

private theorem signatureTel_mapRanges (ns : List String) (ps : List Ty) (r : Ty) (e : Eff)
    (ρ : Nat → RangeIx) :
    Tel.mapRanges ρ (signatureTel ns ps r e) =
      signatureTel ns (ps.map (Ty.mapRanges ρ)) (r.mapRanges ρ) (Eff.mapRanges ρ e) := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih =>
    cases ps with
    | nil => rfl
    | cons a ps =>
      simpa only [signatureTel,Tel.mapRanges,Tel.rawMapRanges,Tel.norm,List.map_cons,Ty.mapRanges]
        using congrArg (Tel.param n (a.mapRanges ρ)) (ih ps)

/-- 依存列と節の署名は、同じ範囲具体化を引数と結果へ適用する。 -/
theorem OpDecl.sigR_instTel (od : OpDecl) (us : List RangeExpr) :
    od.instTel us = signatureTel (od.sigR us).names (od.sigR us).params (od.sigR us).ret
      (rangeEff us (.mk (fun a => match a with
        | .name n (.fixed .top) => decide (n = od.eff) | _ => false) [])) := by
  cases us with
  | nil =>
    simp only [OpDecl.instTel_nil,OpDecl.tel,OpDecl.sigR_nil,rangeEff]
    rfl
  | cons u us =>
    exact signatureTel_mapRanges od.names od.params od.ret _ (rangeAt 0 (u::us))

/-- 利用者の操作原子は固定Topであり、範囲具体化で変わらない。 -/
theorem OpDecl.rangeEff_top (od : OpDecl) (rs : List RangeExpr) :
    rangeEff rs (.mk (fun a => match a with
      | .name n (.fixed .top) => decide (n = od.eff) | _ => false) []) =
      (.mk (fun a => match a with
        | .name n (.fixed .top) => decide (n = od.eff) | _ => false) [] : Eff) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    let atoms : Atom → Bool := fun a => match a with
      | .name n (.fixed .top) => decide (n = od.eff) | _ => false
    have fixed (a : Atom) (h : atoms a = true) : mapAtomRanges (rangeAt 0 (r::rs)) a = a := by
      cases a with
      | rho i => cases h
      | name n ix => cases ix with
        | fixed u => rfl
        | rvar i => cases h
    have ha : mapRangeAtoms (rangeAt 0 (r::rs)) atoms = atoms := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp only [mapRangeAtoms_spec]
      constructor
      · rintro ⟨b,hb,rfl⟩
        simpa only [fixed b hb] using hb
      · intro h
        exact ⟨a,h,fixed a h⟩
    change Eff.norm (.mk (mapRangeAtoms (rangeAt 0 (r::rs)) atoms) []) = .mk atoms []
    rw [ha]
    rfl

/-- 利用者のTop原子を保つ形で、具体化した依存列を節の署名へ展開する。 -/
theorem OpDecl.sigR_instTel_top (od : OpDecl) (rs : List RangeExpr) :
    od.instTel rs = signatureTel (od.sigR rs).names (od.sigR rs).params (od.sigR rs).ret
      (.mk (fun a => match a with
        | .name n (.fixed .top) => decide (n = od.eff) | _ => false) []) := by
  rw [od.sigR_instTel rs,od.rangeEff_top rs]

private theorem signatureTel_wf {ns ps r e nt nv} (hn : NamesWF ns ps)
    (hw : (signatureTel ns ps r e).WF 0 nt nv) :
    BinderTypes.LocalWF nt nv ps ∧ r.WF 0 nt (nv+ps.length) := by
  induction ns generalizing ps nv with
  | nil => cases ps <;> simp_all [NamesWF,signatureTel,Tel.WF,BinderTypes.LocalWF]
  | cons n ns ih =>
    cases ps with
    | nil => simp [NamesWF] at hn
    | cons a ps =>
      have hh := ih (ps := ps) (nv := nv+1) ⟨by simpa [NamesWF] using hn.1,hn.2.of_cons⟩ hw.2
      exact ⟨⟨hw.1,hh.1⟩,by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh.2⟩

theorem OpDecl.sigR_wf (od : OpDecl) (us : List RangeExpr)
    (hn : NamesWF od.names od.params) (hw : (od.instTel us).WF 0 od.tparams.length 0) :
    (od.sigR us).WF := by
  rw [od.sigR_instTel us] at hw
  have hh := signatureTel_wf (od.sigR_namesWF us hn) hw
  simpa only [OpSig.WF,OpDecl.sigR_tparams,TypeCtx.values,List.length_map,Nat.zero_add] using hh

/-- 非空の範囲を束縛する節を、呼出しが選んだ適格な一列で具体化する。 -/
theorem HasTypeClausesQ.consRanges_inst {P B Ψ Q C Γ Φ Δ R eb o od nr n k body cs t ε us}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb (.mk (.user o) n k body (nr+1)::cs) t ε Δ)
    (hd : P.ops o = some od) (hu : RangesFit us od.rkinds) :
    od.rkinds.length = nr+1 ∧ NamesWF od.names od.params ∧
    n = od.params.length ∧ k = od.tparams.length ∧ (od.sigR us).WF ∧
    HasTypeCQ P B (hideBuilders Ψ) Q ((od.sigR us).tparams++C) ((od.sigR us).context Γ t ε)
      (liftMany ((od.sigR us).params.length+1) Φ)
      (R.map (fun r => (shiftTypes (od.sigR us).tparams.length 0 r).shiftV ((od.sigR us).params.length+1) 0))
      (body.instR us) ((shiftTypes (od.sigR us).tparams.length 0 t).shiftV ((od.sigR us).params.length+1) 0)
      ((shiftRowsTypes (od.sigR us).tparams.length 0 ε).shiftV ((od.sigR us).params.length+1) 0) [] := by
  cases h with
  | consRanges hd' hl hn hN hK hw hb hs =>
    have he := Option.some.inj (hd'.symm.trans hd)
    cases he
    exact ⟨hl,hn,hN,hK,hw us hu,hb us hu⟩

/-- 選択された利用者の節を、呼出しと同じ範囲列で具体化する。 -/
theorem HasTypeClausesQ.user_clause_selected_ranges
    {P B Ψ Q C Γ Φ Δ R eb cs t ε o od c rs}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t ε Δ)
    (hd : P.ops o = some od) (hr : RangesFit rs od.rkinds)
    (hc : findClause cs (.user o) = some c) :
    ∃ body, c = .mk (.user o) od.params.length od.tparams.length body od.rkinds.length ∧
      NamesWF od.names od.params ∧ (od.sigR rs).WF ∧
      HasTypeCQ P B (hideBuilders Ψ) Q ((od.sigR rs).tparams++C) ((od.sigR rs).context Γ t ε)
        (liftMany ((od.sigR rs).params.length+1) Φ)
        (R.map (fun r => (shiftTypes (od.sigR rs).tparams.length 0 r).shiftV ((od.sigR rs).params.length+1) 0))
        (body.instR rs) ((shiftTypes (od.sigR rs).tparams.length 0 t).shiftV ((od.sigR rs).params.length+1) 0)
        ((shiftRowsTypes (od.sigR rs).tparams.length 0 ε).shiftV ((od.sigR rs).params.length+1) 0) [] := by
  match h with
  | .nil => cases hc
  | .cons (o := op) (sg := sg) (body := body) hs hn hN hK hw hb ht =>
    simp only [findClause,List.find?_cons] at hc
    split at hc
    · rename_i he
      have hop := beq_iff_eq.mp he
      simp only [Clause.op] at hop
      subst op
      have hk := hs.user_no_ranges rfl hd
      have hrs : rs = [] := by
        have he := hr.1
        rw [hk] at he
        exact List.length_eq_zero_iff.mp he
      subst rs
      have hsg : sg = od.sigR [] := by
        obtain ⟨S,_,hl,_⟩ := hs
        simpa only [opSigAt,hd,Option.map_some,Option.some.injEq,OpDecl.sigR_nil] using hl.symm
      subst sg
      cases Option.some.inj hc
      refine ⟨body,?_,?_,?_,?_⟩
      · simp only [OpDecl.sigR_params_length,OpDecl.sigR_tparams,TypeCtx.values,List.length_map] at hN hK
        subst hN hK
        simp only [hk,List.length_nil]
      · simpa only [OpDecl.sigR_names,OpDecl.sigR_nil] using hn
      · exact hw
      · simpa only [Comp.instR_nil] using hb
    · exact user_clause_selected_ranges ht hd hr hc
  | .consRanges (o := name) hd' hl hn hN hK hw hb ht =>
    simp only [findClause,List.find?_cons] at hc
    split at hc
    · rename_i he
      have hop := beq_iff_eq.mp he
      simp only [Clause.op,OpRef.user.injEq] at hop
      subst name
      cases Option.some.inj (hd'.symm.trans hd)
      cases Option.some.inj hc
      subst hN hK
      exact ⟨_,by rw [hl],hn,hw rs hr,hb rs hr⟩
    · exact user_clause_selected_ranges ht hd hr hc
termination_by structural cs

end
end Benitoite.Release.Refinement
