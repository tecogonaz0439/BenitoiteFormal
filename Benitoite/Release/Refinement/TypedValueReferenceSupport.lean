import Benitoite.Release.Refinement.ValueReferenceSupport
import Benitoite.Release.Refinement.RangeCode

/-! # 型付けが与える値代入の支持 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem upSupport_mono {p p' : Nat → Prop} (n : Nat) (h : ∀ i, p i → p' i) :
    ∀ i, upSupport n p i → upSupport n p' i := by
  intro i hi
  exact hi.imp id (h _)

private theorem upSupport_add {p : Nat → Prop} (n m : Nat) :
    ∀ i, upSupport n (upSupport m p) i → upSupport (n+m) p i := by
  intro i hi
  rcases hi with hi | hi
  · exact Or.inl (by omega)
  · rcases hi with hi | hi
    · exact Or.inl (by omega)
    · exact Or.inr (by simpa only [Nat.sub_sub] using hi)

private theorem defined_map {Γ : Ctx} {p : Nat → Prop} (f : Ty → Ty)
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, Ctx.Defined (Γ.map (Option.map f)) i → p i := by
  rintro i ⟨a,ha⟩
  simp only [List.getElem?_map] at ha
  obtain ⟨oa,ho,he⟩ := Option.map_eq_some_iff.mp ha
  cases oa with
  | none => cases he
  | some b => exact h i ⟨b,ho⟩

private theorem defined_hide {Γ : Ctx} {p : Nat → Prop}
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, (hideConts Γ).Defined i → p i := by
  rintro i ⟨a,ha⟩
  exact h i ⟨a,(hideConts_lookup.mp ha).1⟩

private theorem defined_extend {Γ : Ctx} {p : Nat → Prop} (a : Ty)
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, (Γ.extend a).Defined i → upSupport 1 p i := by
  intro i hi
  cases i with
  | zero => exact Or.inl (by decide)
  | succ i =>
    obtain ⟨b,hb⟩ := hi
    have hm : Ctx.Defined (Γ.map (Option.map (Ty.shiftV 1 0))) i :=
      ⟨b,by simpa only [Ctx.extend,List.getElem?_cons_succ] using hb⟩
    exact Or.inr (by simpa only [Nat.add_one_sub_one] using defined_map _ h i hm)

private theorem defined_none {Γ : Ctx} {p : Nat → Prop}
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, Γ.extendNone.Defined i → upSupport 1 p i := by
  intro i hi
  cases i with
  | zero => exact Or.inl (by decide)
  | succ i =>
    obtain ⟨b,hb⟩ := hi
    have hm : Ctx.Defined (Γ.map (Option.map (Ty.shiftV 1 0))) i :=
      ⟨b,by simpa only [Ctx.extendNone,List.getElem?_cons_succ] using hb⟩
    exact Or.inr (by simpa only [Nat.add_one_sub_one] using defined_map _ h i hm)

private theorem defined_many {Γ : Ctx} {p : Nat → Prop} (ps : List Ty)
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, (Γ.extendMany ps).Defined i → upSupport ps.length p i := by
  induction ps generalizing Γ p with
  | nil => intro i hi; exact Or.inr (h i hi)
  | cons a ps ih =>
    intro i hi
    have hh := ih (defined_extend a h) i hi
    simpa only [List.length_cons,Nat.add_comm 1] using upSupport_add ps.length 1 i hh

private theorem defined_params {Γ : Ctx} {p : Nat → Prop} (ps : List Ty)
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, (bindParams Γ ps).Defined i → upSupport ps.length p i := by
  intro i hi
  by_cases hb : i < ps.length
  · exact Or.inl hb
  · obtain ⟨a,ha⟩ := hi
    rw [bindParams,List.getElem?_append_right (by simpa using Nat.le_of_not_gt hb)] at ha
    simp only [List.length_map,List.length_reverse] at ha
    have hm : Ctx.Defined (Γ.map (Option.map (Ty.shiftV ps.length 0))) (i-ps.length) := ⟨a,ha⟩
    exact Or.inr (defined_map _ h _ hm)

private theorem defined_clause {Γ : Ctx} {p : Nat → Prop} (sg : OpSig) (t : Ty) (e : Eff)
    (h : ∀ i, Γ.Defined i → p i) :
    ∀ i, (sg.context Γ t e).Defined i → upSupport (sg.params.length+1) p i := by
  intro i hi
  have hh := defined_extend (sg.continuation t e) (defined_many sg.params (defined_map (shiftTypes sg.tparams.length 0) h)) i hi
  simpa only [Nat.add_comm 1] using upSupport_add 1 sg.params.length i hh

private theorem defined_failure {Γ : Ctx} {p : Nat → Prop} (E : Ty)
    (h : ∀ i, Γ.Defined i → p i) : ∀ i, (failureContext Γ E).Defined i → upSupport 2 p i := by
  intro i hi
  exact upSupport_add 1 1 i (defined_none (defined_extend _ (defined_map (shiftTypes 1 0) h)) i hi)

private theorem local_defined_extend {L : LocalCtx} {q : Nat → Prop} (b : Option BuilderKind)
    (h : ∀ i, L.Defined i → q i) : ∀ i, (LocalCtx.extend b L).Defined i → upSupport 1 q i := by
  intro i hi
  cases i with
  | zero => exact Or.inl (by decide)
  | succ i =>
    obtain ⟨a,ha⟩ := hi
    simp only [LocalCtx.extend,List.getElem?_cons_succ,List.getElem?_map] at ha
    obtain ⟨oa,ho,he⟩ := Option.map_eq_some_iff.mp ha
    cases oa with
    | none => cases he
    | some b => exact Or.inr (by simpa only [Nat.add_one_sub_one] using h i ⟨b,ho⟩)

private theorem local_defined_many {L : LocalCtx} {q : Nat → Prop} (n : Nat)
    (h : ∀ i, L.Defined i → q i) : ∀ i, (localExtend n L).Defined i → upSupport n q i := by
  induction n generalizing L q with
  | zero => intro i hi; exact Or.inr (h i hi)
  | succ n ih =>
    intro i hi
    have hh := local_defined_extend none (ih h) i hi
    simpa only [Nat.add_comm 1] using upSupport_add 1 n i hh

private theorem local_defined_empty (q : Nat → Prop) : ∀ i, LocalCtx.Defined [] i → q i := by
  rintro i ⟨a,ha⟩
  cases ha

private theorem local_ref_support {Ψ L r kind q} (h : LocalRef.HasKind Ψ L r kind)
    (hq : ∀ i, L.Defined i → q i) : localRefValueSupport q r := by
  induction h with
  | bound hi => exact hq _ ⟨_,hi⟩
  | loc _ => trivial
  | normal _ ih => exact ih

private theorem type_support {Γ : Ctx} {a : Ty} {p : Nat → Prop} (h : a.References Γ)
    (hp : ∀ i, Γ.Defined i → p i) : a.ValueSupport p := ⟨Γ,h,hp⟩
private theorem row_support {Γ : Ctx} {e : Eff} {p : Nat → Prop} (h : e.References Γ)
    (hp : ∀ i, Γ.Defined i → p i) : e.ValueSupport p := ⟨Γ,h,hp⟩
private theorem tel_support {Γ : Ctx} {t : Tel} {p : Nat → Prop} (h : t.References Γ)
    (hp : ∀ i, Γ.Defined i → p i) : t.ValueSupport p := ⟨Γ,h,hp⟩
private theorem kind_support {Γ : Ctx} {k : BuilderKind} {p : Nat → Prop} (h : k.contents.References Γ)
    (hp : ∀ i, Γ.Defined i → p i) : k.ValueSupport p := by
  cases k <;> first | exact type_support h hp | trivial

private theorem types_support {Γ : Ctx} {as : List Ty} {p : Nat → Prop} (h : referencesTys Γ as)
    (hp : ∀ i, Γ.Defined i → p i) : ∀ a ∈ as, a.ValueSupport p := by
  cases as with
  | nil => intro a ha; cases ha
  | cons a as =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact type_support h.1 hp
    · exact types_support h.2 hp b hb

private theorem checkAt_support {p q : Nat → Prop} {kind name shape bases pattern input index}
    (h : shape.errorType.ValueSupport p ∧ (∀ v, bases = some v → v.SubstSupport p q) ∧
      pattern.SubstSupport p q ∧ input.SubstSupport p q) :
    (Comp.checkAt kind name shape bases pattern input index).SubstSupport p q := by
  cases bases with
  | none => exact ⟨h.1,trivial,h.2.2⟩
  | some b => exact ⟨h.1,h.2.1 b rfl,h.2.2⟩

mutual
  theorem HasTypeVQ.substSupport {P B Ψ Q C Γ Φ v a}
      (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) : v.SubstSupport p q := by
    match h with
    | .V_Var hi _ => exact hp _ ⟨_,hi⟩
    | .V_Const .. | .V_Closure .. | .V_PathBases .. | .V_ScopePattern .. | .V_Checked ..
    | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. => trivial
    | .V_Lam _ _ hsorted hb _ =>
      exact ⟨types_support (Ty.Sorted.references hsorted).1 hp,
        HasTypeCQ.substSupport hb _ _ (defined_params _ (defined_hide hp)) (local_defined_empty _)⟩
    | .V_DependentLam ha hb =>
      exact ⟨tel_support ha.sorted.references hp,
        TelBodyTy.substSupport hb _ (upSupport_mono _ (defined_hide hp))⟩
    | .V_Fun _ _ _ _ hi | .V_Prim _ _ _ _ hi =>
      exact ⟨fun a ha => type_support (hi.types a ha).sorted.references hp,
        fun e he => row_support (hi.rows e he).sorted.references.2.2 hp⟩
    | .V_Op _ _ _ hi _ | .V_OpR _ _ _ _ hi | .V_ExternalRef _ _ _ hi =>
      exact fun a ha => type_support (hi.types a ha).sorted.references hp
    | .V_ExternalHandle _ _ _ _ _ _ ha => exact types_support ha.sorted.references hp
    | .V_Map hk hv .. => exact ⟨HasTypeEachQ.substSupport hk p q hp,HasTypeEachQ.substSupport hv p q hp⟩
    | .V_Set hv .. | .V_List hv .. => exact HasTypeEachQ.substSupport hv p q hp
    | .V_Dict _ _ hts _ _ _ hv _ _ =>
      exact ⟨fun a ha => type_support (hts a ha).sorted.references hp,HasTypeVsQ.substSupport hv p q hp⟩
    | .V_Raise ha .. => exact ⟨type_support ha.sorted.references.2.1 hp,type_support ha.sorted.references.1.1 hp⟩
    | .V_Con _ _ _ _ hv ha => exact ⟨types_support ha.sorted.references hp,HasTypeVsQ.substSupport hv p q hp⟩
    | .V_Super hv .. | .V_Sub hv .. | .V_Normal hv | .V_Refine hv .. => exact HasTypeVQ.substSupport hv p q hp
  termination_by structural h

  theorem HasTypeVsQ.substSupport {P B Ψ Q C Γ Φ vs as}
      (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) : Val.SubstSupportList p q vs := by
    match h with
    | .nil => trivial
    | .cons hv hs => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeVsQ.substSupport hs p q hp⟩
  termination_by structural h

  theorem HasTypeEachQ.substSupport {P B Ψ Q C Γ Φ vs a}
      (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) : Val.SubstSupportList p q vs := by
    match h with
    | .nil => trivial
    | .cons hv hs => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeEachQ.substSupport hs p q hp⟩
  termination_by structural h

  theorem HasTypeCQ.substSupport {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) (hq : ∀ i, L.Defined i → q i) : m.SubstSupport p q := by
    match h with
    | .C_BuilderLet ha _ hb _ => exact ⟨kind_support ha.sorted.references hp,
        HasTypeCQ.substSupport hb _ _ (defined_none hp) (local_defined_extend _ hq)⟩
    | .C_BuilderOp ha _ hr hargs =>
      refine ⟨kind_support ha.sorted.references hp,?_,HasTypeVsQ.substSupport hargs p q hp⟩
      exact local_ref_support hr hq
    | .C_Return hv | .C_Escape hv _ => exact HasTypeVQ.substSupport hv p q hp
    | .C_Let hm hn _ => exact ⟨HasTypeCQ.substSupport hm p q hp hq,
        HasTypeCQ.substSupport hn _ _ (defined_extend _ hp) (local_defined_many 1 hq)⟩
    | .C_App hv hvs => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeVsQ.substSupport hvs p q hp⟩
    | .C_DependentApp hv hvs => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeTelArgsQ.substSupport hvs p q hp⟩
    | .C_If hv _ hm hn => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeCQ.substSupport hm p q hp hq,HasTypeCQ.substSupport hn p q hp hq⟩
    | .C_Match hv _ har _ _ => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeArmsQ.substSupport har p q hp hq⟩
    | .C_Lazy hb _ => exact HasTypeCQ.substSupport hb p _ (defined_hide hp) (local_defined_empty _)
    | .C_Use hv _ hm _ => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeCQ.substSupport hm p q hp hq⟩
    | .C_Handle hm _ hc => exact ⟨HasTypeCQ.substSupport hm p q hp hq,HasTypeClausesQ.substSupport hc p q hp⟩
    | .C_Handle_Fail hm _ _ hc => exact ⟨HasTypeCQ.substSupport hm p q hp hq,HasFailureClause.substSupport hc p q hp⟩
    | .C_Resume hi hv _ | .C_ResumeNorm hi hv _ => exact ⟨hp _ ⟨_,hi⟩,HasTypeVQ.substSupport hv p q hp⟩
    | .C_ResumeL _ hv _ | .C_ResumeLNorm _ _ hv _ => exact ⟨trivial,HasTypeVQ.substSupport hv p q hp⟩
    | .C_Normal hm | .C_Eff hm _ | .C_Sub hm .. => exact HasTypeCQ.substSupport hm p q hp hq
    | .C_Meth (ss := ss) hv _ _ _ _ hi _ _ hvs _ _ |
        .C_MethR (ss := ss) hv _ _ _ _ hi _ _ hvs _ _ =>
      exact ⟨HasTypeVQ.substSupport hv p q hp,
        fun a ha => type_support (hi.types a (List.mem_append_left _ ha)).sorted.references hp,
        fun e he => row_support (hi.rows e he).sorted.references.2.2 hp,
        HasTypeVsQ.substSupport hvs p q hp⟩
    | .C_External _ hw had hargs =>
      refine ⟨?_,HasTypeTelArgsQ.substSupport hargs p q hp⟩
      rw [had.types_nil hw]
      intro a ha; cases ha
    | .C_IssuePathBases .. => trivial
    | .C_CheckAt ha => exact checkAt_support (AtCallAdmissible.substSupport ha p q hp)
  termination_by structural h

  theorem HasTypeTelArgsQ.substSupport {P B Ψ Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) : Val.SubstSupportList p q vs := by
    match h with
    | .done _ => trivial
    | .param _ hv hs => exact ⟨HasTypeVQ.substSupport hv p q hp,HasTypeTelArgsQ.substSupport hs p q hp⟩
  termination_by structural h

  theorem TelBodyTy.substSupport {P B Ψ Q C Γ Φ t body}
      (h : TelBodyTy P B Ψ Q C Γ Φ t body) (p : Nat → Prop)
      (hp : ∀ i, upSupport (telBinders t) Γ.Defined i → p i) : body.SubstSupport p (fun _ => False) := by
    match h with
    | .done hb => exact HasTypeCQ.substSupport hb p _ (fun i hi => hp i (Or.inr hi)) (local_defined_empty _)
    | .param (rest := rest) hb =>
      apply TelBodyTy.substSupport hb p
      intro i hi
      apply hp
      have hh := upSupport_mono (telBinders rest) (defined_extend _ (fun i hi => hi)) i hi
      simpa only [telBinders,Nat.add_comm 1] using upSupport_add (telBinders rest) 1 i hh
  termination_by structural h

  theorem AtCallAdmissible.substSupport {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
      (p q : Nat → Prop) (hp : ∀ i, Γ.Defined i → p i) :
      shape.errorType.ValueSupport p ∧
      (∀ v, bases = some v → v.SubstSupport p q) ∧
      pattern.SubstSupport p q ∧ input.SubstSupport p q := by
    match h with
    | .mk hd _ hb hpat _ hv .. =>
      refine ⟨?_,?_,HasTypeVQ.substSupport hpat p q hp,HasTypeVQ.substSupport hv p q hp⟩
      · rw [hd.errorType_eq]
        exact type_support (Γ := []) trivial (by intro i ⟨a,ha⟩; cases ha)
      · exact fun v hv => HasTypeVQ.substSupport (hb v hv) p q hp
    | .text hd _ hb hpat _ hv .. =>
      refine ⟨?_,?_,HasTypeVQ.substSupport hpat p q hp,HasTypeVQ.substSupport hv p q hp⟩
      · rw [hd.errorType_eq]
        exact type_support (Γ := []) trivial (by intro i ⟨a,ha⟩; cases ha)
      · exact fun v hv => HasTypeVQ.substSupport (hb v hv) p q hp
  termination_by structural h

  theorem HasTypeArmsQ.substSupport {P B Ψ Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) (hq : ∀ i, L.Defined i → q i) : Arm.SubstSupportList p q arms := by
    match h with
    | .nil _ => trivial
    | .plain hpat _ _ _ hb hs =>
      simp only [Arm.SubstSupportList]
      rw [←hpat.2.1]
      exact ⟨trivial,HasTypeCQ.substSupport hb _ _ (defined_params _ hp) (local_defined_many _ hq),HasTypeArmsQ.substSupport hs p q hp hq⟩
    | .guarded hpat _ _ _ _ hg hb hs =>
      simp only [Arm.SubstSupportList]
      rw [←hpat.2.1]
      exact ⟨HasTypeCQ.substSupport hg _ _ (defined_hide (defined_params _ hp)) (local_defined_many _ hq),
        HasTypeCQ.substSupport hb _ _ (defined_params _ hp) (local_defined_many _ hq),HasTypeArmsQ.substSupport hs p q hp hq⟩
  termination_by structural h

  theorem HasTypeClausesQ.substSupport {P B Ψ Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) : Clause.SubstSupportList p q cs := by
    match h with
    | .nil => trivial
    | .cons (sg := sg) _ _ hn _ _ hb hs =>
      subst hn
      exact ⟨HasTypeCQ.substSupport hb _ _ (defined_clause sg t e hp) (local_defined_empty _),HasTypeClausesQ.substSupport hs p q hp⟩
    | .consRanges (od := od) (body := body) _ _ _ hn _ _ hb hs =>
      subst hn
      refine ⟨?_,HasTypeClausesQ.substSupport hs p q hp⟩
      let rs := od.rkinds.map (fun _ => RangeExpr.top)
      have ht := HasTypeCQ.substSupport (hb rs (RangesFit.top od.rkinds)) (upSupport (od.params.length+1) p) (fun _ => False)
        (by simpa only [OpDecl.sigR_params_length] using defined_clause (od.sigR rs) t e hp) (local_defined_empty _)
      cases hrs : rs with
      | nil => simpa only [hrs,Comp.instR_nil] using ht
      | cons u us => exact Comp.SubstSupport.of_mapRangesN body (rangeAt 0 (u::us)) (by simpa only [hrs,Comp.instR,Comp.substR] using ht)
  termination_by structural h

  theorem HasFailureClause.substSupport {P B Ψ Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L) (p q : Nat → Prop)
      (hp : ∀ i, Γ.Defined i → p i) : Clause.SubstSupportList p q cs := by
    match h with
    | .one hE _ _ hb => exact ⟨type_support hE.sorted.references hp,
        HasTypeCQ.substSupport hb _ _ (defined_failure E hp) (local_defined_empty _),trivial⟩
  termination_by structural h
end

end
end Benitoite.Release.Refinement
