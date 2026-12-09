import Benitoite.Release.Refinement.AnnotationNormalize

/-! # 節の束縛を保つ注釈正規化と範囲具体化の交換 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem type_after (a : Ty) (ρ : Nat → RangeIx) :
    (a.mapRanges ρ).mapRanges RangeIx.rvar = a.mapRanges ρ := by
  rw [Ty.mapRanges_rvar]
  exact Ty.norm_idem _

private theorem type_before (a : Ty) (ρ : Nat → RangeIx) :
    (a.mapRanges RangeIx.rvar).mapRanges ρ = a.mapRanges ρ := by
  rw [Ty.mapRanges_rvar]
  exact Ty.norm_rawMapRanges a ρ

private theorem row_after (e : Eff) (ρ : Nat → RangeIx) :
    (e.mapRanges ρ).mapRanges RangeIx.rvar = e.mapRanges ρ := by
  rw [Eff.mapRanges_rvar]
  exact Eff.norm_idem _

private theorem row_before (e : Eff) (ρ : Nat → RangeIx) :
    (e.mapRanges RangeIx.rvar).mapRanges ρ = e.mapRanges ρ := by
  rw [Eff.mapRanges_rvar]
  exact Eff.norm_rawMapRanges e ρ

private theorem tel_after (t : Tel) (ρ : Nat → RangeIx) :
    (t.mapRanges ρ).mapRanges RangeIx.rvar = t.mapRanges ρ := by
  rw [Tel.mapRanges_rvar]
  exact Tel.norm_idem _

private theorem tel_before (t : Tel) (ρ : Nat → RangeIx) :
    (t.mapRanges RangeIx.rvar).mapRanges ρ = t.mapRanges ρ := by
  rw [Tel.mapRanges_rvar]
  exact Tel.norm_rawMapRanges t ρ

private theorem kind_after (k : BuilderKind) (ρ : Nat → RangeIx) :
    (k.mapRangesN ρ).mapRangesN RangeIx.rvar = k.mapRangesN ρ := by
  cases k <;> simp only [BuilderKind.mapRangesN,type_after]

mutual
  private theorem value_after (v : Val) (ρ : Nat → RangeIx) :
      (v.mapRangesN ρ).mapRangesN RangeIx.rvar = v.mapRangesN ρ := by
    cases v <;> simp only [Val.mapRangesN,List.map_map,Function.comp_def,
      type_after,row_after,tel_after,value_after,values_after,comp_after,
      mapIx_id_fun,id_eq]
  termination_by structural v

  private theorem values_after (vs : List Val) (ρ : Nat → RangeIx) :
      Val.mapRangesListN RangeIx.rvar (Val.mapRangesListN ρ vs) = Val.mapRangesListN ρ vs := by
    cases vs <;> simp only [Val.mapRangesListN,value_after,values_after]
  termination_by structural vs

  private theorem comp_after (m : Comp) (ρ : Nat → RangeIx) :
      (m.mapRangesN ρ).mapRangesN RangeIx.rvar = m.mapRangesN ρ := by
    cases m with
    | checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.mapRangesN,type_after,value_after,mapIx_id]
    | _ => simp only [Comp.mapRangesN,kind_after,value_after,values_after,comp_after,
        arms_after,clauses_after,List.map_map,Function.comp_def,type_after,row_after,
        mapIx_id_fun,id_eq]
  termination_by structural m

  private theorem arms_after (arms : List Arm) (ρ : Nat → RangeIx) :
      Arm.mapRangesListN RangeIx.rvar (Arm.mapRangesListN ρ arms) = Arm.mapRangesListN ρ arms := by
    cases arms with
    | nil => rfl
    | cons a arms =>
      cases a with
      | mk alts guard body => cases guard <;> simp only [Arm.mapRangesListN,comp_after,arms_after]
  termination_by structural arms

  private theorem clauses_after (cs : List Clause) (ρ : Nat → RangeIx) :
      Clause.mapRangesListN RangeIx.rvar (Clause.mapRangesListN ρ cs) = Clause.mapRangesListN ρ cs := by
    cases cs with
    | nil => rfl
    | cons c cs => cases c <;> simp only [Clause.mapRangesListN,liftRanges_rvar,
        comp_after,clauses_after,type_after]
  termination_by structural cs
end

private theorem kind_before (k : BuilderKind) (ρ : Nat → RangeIx) :
    (k.mapRangesN RangeIx.rvar).mapRangesN ρ = k.mapRangesN ρ := by
  cases k <;> simp only [BuilderKind.mapRangesN,type_before]

mutual
  private theorem value_before (v : Val) (ρ : Nat → RangeIx) :
      (v.mapRangesN RangeIx.rvar).mapRangesN ρ = v.mapRangesN ρ := by
    cases v <;> simp only [Val.mapRangesN,List.map_map,Function.comp_def,
      type_before,row_before,tel_before,value_before,values_before,comp_before,
      mapIx_id_fun,id_eq]
  termination_by structural v

  private theorem values_before (vs : List Val) (ρ : Nat → RangeIx) :
      Val.mapRangesListN ρ (Val.mapRangesListN RangeIx.rvar vs) = Val.mapRangesListN ρ vs := by
    cases vs <;> simp only [Val.mapRangesListN,value_before,values_before]
  termination_by structural vs

  private theorem comp_before (m : Comp) (ρ : Nat → RangeIx) :
      (m.mapRangesN RangeIx.rvar).mapRangesN ρ = m.mapRangesN ρ := by
    cases m with
    | checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.mapRangesN,type_before,value_before,mapIx_id]
    | _ => simp only [Comp.mapRangesN,kind_before,value_before,values_before,comp_before,
        arms_before,clauses_before,List.map_map,Function.comp_def,type_before,row_before,
        mapIx_id_fun,id_eq]
  termination_by structural m

  private theorem arms_before (arms : List Arm) (ρ : Nat → RangeIx) :
      Arm.mapRangesListN ρ (Arm.mapRangesListN RangeIx.rvar arms) = Arm.mapRangesListN ρ arms := by
    cases arms with
    | nil => rfl
    | cons a arms =>
      cases a with
      | mk alts guard body => cases guard <;> simp only [Arm.mapRangesListN,comp_before,arms_before]
  termination_by structural arms

  private theorem clauses_before (cs : List Clause) (ρ : Nat → RangeIx) :
      Clause.mapRangesListN ρ (Clause.mapRangesListN RangeIx.rvar cs) = Clause.mapRangesListN ρ cs := by
    cases cs with
    | nil => rfl
    | cons c cs => cases c <;> simp only [Clause.mapRangesListN,liftRanges_rvar,
        comp_before,clauses_before,type_before]
  termination_by structural cs
end

/-- 範囲の具体化と注釈正規化は、空列の場合も交換する。 -/
theorem Val.normAnnotations_instR (v : Val) (rs : List RangeExpr) :
    (v.instR rs).normAnnotations = v.normAnnotations.instR rs := by
  cases rs <;> simp only [Val.instR,Val.substR,Val.normAnnotations,value_after,value_before]

theorem Comp.normAnnotations_instR (m : Comp) (rs : List RangeExpr) :
    (m.instR rs).normAnnotations = m.normAnnotations.instR rs := by
  cases rs <;> simp only [Comp.instR,Comp.substR,Comp.normAnnotations,comp_after,comp_before]

theorem Comp.mapRangesN_rvar_instR (m : Comp) (rs : List RangeExpr) :
    (m.mapRangesN RangeIx.rvar).instR rs = (m.instR rs).mapRangesN RangeIx.rvar :=
  (m.normAnnotations_instR rs).symm

/-- 節の束縛を飛ばす範囲写像にも、同じ交換を適用できる。 -/
theorem Clause.normAnnotations_mapRangesN (cs : List Clause) (ρ : Nat → RangeIx) :
    Clause.mapRangesListN RangeIx.rvar (Clause.mapRangesListN ρ cs) =
      Clause.mapRangesListN ρ (Clause.mapRangesListN RangeIx.rvar cs) := by
  rw [clauses_after,clauses_before]

end
end Benitoite.Release.Refinement
