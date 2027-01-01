import Benitoite.Release.Refinement.TypingJudgments

/-! # 値の型付けから観測の像の型付けへ

値の型付けは、観測の像が有るときは像の型付け `ObsTyped` を与え、像が欠けるときは型が観測できないこと `Ty.NonObs` を
与える。
-/

namespace Benitoite.Release.Refinement

private theorem toTermSlots_length (vs : List Val) : (Val.toTermSlots vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Val.toTermSlots, List.length_cons, ih]

/-- 観測の像の欠ける値の型は、観測できない。 -/
theorem HasTypeVQ.nonObs_of_toTerm_none {P B Ψ Q C Γ Φ v a} (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hn : v.toTerm? = none) : a.NonObs :=
  match h, hn with
  | .V_Var .., hn | .V_Con .., hn | .V_List .., hn | .V_Map .., hn | .V_Set .., hn | .V_Bytes .., hn
  | .V_Checked .., hn | .V_CheckedRequest .., hn | .V_CheckedAt .., hn | .V_AtError .., hn => by
    simp [Val.toTerm?] at hn
  | .V_Const (c := c) _, hn => by
    cases c <;> first | trivial | simp [Val.toTerm?] at hn
  | .V_Sub hv hl .., hn => hl.nonObs (hv.nonObs_of_toTerm_none hn)
  | .V_Normal hv, hn => (Ty.nonObs_norm _).mpr (hv.nonObs_of_toTerm_none hn)
  | .V_Refine _ _ ht .., hn => by rw [hn] at ht; cases ht
  | .V_Lam .., _ | .V_DependentLam .., _ | .V_Closure .., _ | .V_Fun .., _ | .V_Prim .., _ | .V_Op .., _
  | .V_OpR .., _ | .V_ExternalRef .., _ | .V_ExternalHandle .., _ | .V_PathBases .., _ | .V_ScopePattern .., _
  | .V_Dict .., _ | .V_Raise .., _ | .V_LocRef .., _ | .V_LocLazy .., _ | .V_Super .., _ => trivial

mutual
  /-- 観測の像の有る値の型付けは、像の型付けを与える。 -/
  theorem HasTypeVQ.toObsTyped {P B Ψ Q C Γ Φ v a t} (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
      (ht : v.toTerm? = some t) : ObsTyped P B C Γ Φ t a :=
    match h, ht with
    | .V_Var hi ho, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_Var hi ho
    | .V_Const hc, ht => .O_Const hc ht
    | .V_Bytes hb, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_Bytes hb
    | .V_Con hc hl hk hw hvs ha, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_Con hc hl hk hw hvs.toObsSlots ha
    | .V_List he hw hs hd, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_List he.toObsEach hw hs hd
    | .V_Map hk hv hl hkey ha hb, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht
      exact .O_Map hk.toObsEach hv.toObsEach (by simp only [toTermSlots_length, hl]) hkey ha hb
    | .V_Set he hkey ha, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_Set he.toObsEach hkey ha
    | .V_Checked h1 h2 h3 h4 h5, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_Checked h1 h2 h3 h4 h5
    | .V_CheckedRequest h1 h2 h3 h4 h5 h6 h7, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_CheckedRequest h1 h2 h3 h4 h5 h6 h7
    | .V_CheckedAt w hr, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_CheckedAt w hr
    | .V_AtError hs, ht => by
      simp only [Val.toTerm?, Option.some.injEq] at ht; subst ht; exact .O_AtError hs
    | .V_Sub hv hl hw hs hd hvs hsub, ht => .O_Sub (hv.toObsTyped ht) hl hw hs hd hvs hsub
    | .V_Normal hv, ht => .O_Normal (hv.toObsTyped ht)
    | .V_Refine hv hsort ht' hp hw he hda hdp hvs hsub, ht => by
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      exact .O_Refine (hv.toObsTyped ht) hsort hp hw he hda hdp hvs hsub
    | .V_Lam .., ht | .V_DependentLam .., ht | .V_Closure .., ht | .V_Fun .., ht | .V_Prim .., ht
    | .V_Op .., ht | .V_OpR .., ht | .V_ExternalRef .., ht | .V_ExternalHandle .., ht | .V_PathBases .., ht
    | .V_ScopePattern .., ht | .V_Dict .., ht | .V_Raise .., ht | .V_LocRef .., ht | .V_LocLazy .., ht
    | .V_Super .., ht => by simp [Val.toTerm?] at ht

  theorem HasTypeVsQ.toObsSlots {P B Ψ Q C Γ Φ vs as} (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) :
      ObsSlots P B C Γ Φ (Val.toTermSlots vs) as :=
    match h with
    | .nil => .nil
    | .cons (v := v) hv hvs => by
      cases hv' : v.toTerm? with
      | none => simp only [Val.toTermSlots, hv']; exact .consNone (hv.nonObs_of_toTerm_none hv') hvs.toObsSlots
      | some t => simp only [Val.toTermSlots, hv']; exact .consSome (hv.toObsTyped hv') hvs.toObsSlots

  theorem HasTypeEachQ.toObsEach {P B Ψ Q C Γ Φ vs a} (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a) :
      ObsEach P B C Γ Φ (Val.toTermSlots vs) a :=
    match h with
    | .nil => .nil
    | .cons (v := v) hv hvs => by
      cases hv' : v.toTerm? with
      | none => simp only [Val.toTermSlots, hv']; exact .consNone (hv.nonObs_of_toTerm_none hv') hvs.toObsEach
      | some t => simp only [Val.toTermSlots, hv']; exact .consSome (hv.toObsTyped hv') hvs.toObsEach
end

end Benitoite.Release.Refinement
