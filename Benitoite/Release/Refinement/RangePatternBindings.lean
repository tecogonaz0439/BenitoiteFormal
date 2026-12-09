import Benitoite.Release.Refinement.PatternBindingsGround
import Benitoite.Release.Refinement.RangeScopeGround
import Benitoite.Release.Refinement.RangeScopeBasic

/-! # パターン照合の束縛値の範囲閉性

照合で取り出す部分値とリストの残余が範囲閉性を保つことを示す。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 範囲変数を含まない値の照合から得た各束縛値も範囲変数を含まない。 -/
  theorem pattern_bindings_rangesScoped {p v ws} (h : v.RangesScoped 0)
      (hm : matchVal p v = some ws) : ∀ w ∈ ws, w.RangesScoped 0 := by
    cases p with
    | wild => cases Option.some.inj hm; intro w hw; cases hw
    | var => cases Option.some.inj hm; intro w hw; cases List.mem_singleton.mp hw; exact h
    | const c | range c d =>
      cases v <;> simp only [matchVal] at hm
      all_goals first | cases hm | (split at hm <;> first | (cases Option.some.inj hm; intro w hw; cases hw) | cases hm)
    | con c ps =>
      cases v <;> simp only [matchVal] at hm
      all_goals try cases hm
      case con d ts vs =>
        split at hm
        · exact patterns_bindings_rangesScoped (Val.rangesScopedList_iff.mp h.2) hm
        · cases hm
      case atError detail =>
        split at hm
        · apply patterns_bindings_rangesScoped (vs := detail.values) _ hm
          intro w hw
          simp only [Detail.values, List.mem_singleton] at hw
          subst hw
          exact groundVal_rangesScoped detail.publicTree.toVal_ground
        · cases hm
    | list before rest after =>
      cases v <;> simp only [matchVal] at hm
      all_goals try cases hm
      rename_i elems
      have hall := Val.rangesScopedList_iff.mp h
      by_cases hlen : (if rest.isSome then before.length + after.length ≤ elems.length else before.length + after.length = elems.length)
      · rw [ite_eq_left hlen] at hm
        cases hl : matchList before (elems.take before.length) with
        | none => simp [hl] at hm
        | some left =>
          cases hr : matchList after (elems.drop (elems.length-after.length)) with
          | none => simp [hl,hr] at hm
          | some right =>
            have hleft := patterns_bindings_rangesScoped (fun v hv => hall v (List.mem_of_mem_take hv)) hl
            have hright := patterns_bindings_rangesScoped (fun v hv => hall v (List.mem_of_mem_drop hv)) hr
            have hmiddle : (Val.list ((elems.drop before.length).take
                (elems.length-(before.length+after.length)))).RangesScoped 0 :=
              Val.rangesScopedList_iff.mpr (fun v hv => hall v (List.mem_of_mem_drop (List.mem_of_mem_take hv)))
            simp only [hl,hr] at hm
            cases Option.some.inj hm
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · rcases List.mem_append.mp hw with hw | hw
              · exact hleft w hw
              · cases rest with
                | none => cases hw
                | some rest => cases rest with
                  | skip => cases hw
                  | bind => cases List.mem_singleton.mp hw; exact hmiddle
            · exact hright w hw
      · rw [ite_eq_right hlen] at hm; cases hm
  termination_by sizeOf p
  /-- パターン列の照合は、入力列の各値の範囲閉性を保つ。 -/
  theorem patterns_bindings_rangesScoped {ps vs ws} (h : ∀ v ∈ vs, v.RangesScoped 0)
      (hm : matchList ps vs = some ws) : ∀ w ∈ ws, w.RangesScoped 0 := by
    cases ps with
    | nil => cases vs <;> cases hm; intro w hw; cases hw
    | cons p ps =>
      cases vs with
      | nil => cases hm
      | cons v vs =>
        simp only [matchList] at hm
        cases hl : matchVal p v with
        | none => simp [hl] at hm
        | some left =>
          cases hr : matchList ps vs with
          | none => simp [hl,hr] at hm
          | some right =>
            simp only [hl,hr] at hm
            cases Option.some.inj hm
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact pattern_bindings_rangesScoped (h v List.mem_cons_self) hl w hw
            · exact patterns_bindings_rangesScoped (fun x hx => h x (List.mem_cons_of_mem _ hx)) hr w hw
  termination_by sizeOf ps
end

/-- 最初に照合する選択肢から選んだ束縛値も、入力値の範囲閉性を保つ。 -/
theorem alternatives_bindings_rangesScoped {alts v ws} (h : v.RangesScoped 0)
    (hm : firstAlt v alts = some ws) : ∀ w ∈ ws, w.RangesScoped 0 := by
  induction alts with
  | nil => cases hm
  | cons alt alts ih =>
    simp only [firstAlt] at hm
    cases hp : matchVal alt.pat v with
    | none => exact ih (by simpa only [hp] using hm)
    | some bindings =>
      have hs : selectSlots bindings alt.slots = some ws := by simpa only [hp] using hm
      intro w hw
      exact pattern_bindings_rangesScoped h hp w (selectSlots_mem hs w hw)

end Benitoite.Release.Refinement
