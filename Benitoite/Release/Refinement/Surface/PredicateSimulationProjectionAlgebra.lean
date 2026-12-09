import Benitoite.Release.Refinement.Surface.PredicateSimulationProjectionInputs
import Benitoite.Release.Refinement.Surface.PredicateSimulationSimpleValues

/-! # getterの呼出し列と、型・範囲・値の具体化 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

/-- getterの宣言と欄の参照を保ち、呼出し元の型引数だけへ写像する。 -/
def mapStepTypes (f : Ty → Ty) (step : PredicateAccessorTargets.Step) : PredicateAccessorTargets.Step :=
  {step with types := step.types.map f}

/-- getterの型引数の具体化は、同じ欄の参照を保つ。 -/
theorem step_references (f : Ty → Ty) (steps : List PredicateAccessorTargets.Step) :
    (steps.map (mapStepTypes f)).map PredicateAccessorTargets.Step.reference =
      steps.map PredicateAccessorTargets.Step.reference := by
  simp only [List.map_map]
  rfl

private theorem getter_rename (step : PredicateAccessorTargets.Step) (rename : Nat → Nat) :
    (getterCall step).rename (upRen 1 rename) = getterCall (mapStepTypes (renameTy rename) step) := by
  simp only [getterCall, Comp.rename, Val.rename, Val.renameList, List.map_nil,
    mapStepTypes, shiftTs, List.map_map, Function.comp_def, upRen, Nat.zero_lt_succ, ite_true]
  congr 2
  apply List.map_congr_left
  intro type member
  simp only [Ty.shiftV_eq_renameTy, renameTy_comp]
  congr 1

private theorem getter_type (step : PredicateAccessorTargets.Step) (index : Nat) (types : List Ty) (effects : List Eff) :
    (getterCall step).substTyAt index (types.map (Ty.shiftV 1 0)) (effects.map (Eff.shiftV 1 0)) =
      getterCall (mapStepTypes (substTypeAt index types effects) step) := by
  simp only [getterCall, Comp.substTyAt, Val.substTyAt, Val.substTyAtList, List.map_nil, mapStepTypes,
    shiftTs, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro type member
  simpa only [Ty.shiftV_eq_renameTy] using type_subst_shift type index types effects 1 0

private theorem getter_ranges (step : PredicateAccessorTargets.Step) (ranges : Nat → RangeIx) :
    (getterCall step).mapRangesN ranges = getterCall (mapStepTypes (Ty.mapRanges ranges) step) := by
  simp only [getterCall, Comp.mapRangesN, Val.mapRangesN, Val.mapRangesListN, List.map_nil, mapStepTypes,
    shiftTs, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro type member
  exact OpenRangeRename.ty_mapRanges_shift type ranges 1 0

private theorem getter_shiftE (step : PredicateAccessorTargets.Step) (count cutoff : Nat) :
    (getterCall step).shiftEAt count cutoff = getterCall (mapStepTypes (shiftTypes count cutoff) step) := by
  simp only [getterCall, Comp.shiftEAt, Val.shiftEAt, Val.shiftEListAt, List.map_nil, mapStepTypes,
    shiftTs, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro type member
  simpa only [Ty.shiftV_eq_renameTy] using shiftTypes_renameTy type count cutoff (shiftIndex 1 0)

private theorem getter_subst (step : PredicateAccessorTargets.Step) (images : Nat → Val) (locals : Nat → LocalRef) :
    (getterCall step).subst (upSubst 1 images) (upLocalSubst 1 locals) =
      getterCall (mapStepTypes (substTyValues images) step) := by
  simp only [getterCall, Comp.subst, Val.subst, Val.substList, List.map_nil, mapStepTypes,
    shiftTs, List.map_map, Function.comp_def, upSubst, Nat.zero_lt_succ, ite_true]
  congr 2
  apply List.map_congr_left
  intro type member
  exact Ty.bind_shiftV_values type 1 images

/-- 改名は、同じ元の宣言へ照合されたgetterの列を保つ。 -/
theorem GetterCode.rename {source body root steps} (getters : GetterCode source body root steps) (rename : Nat → Nat) :
    GetterCode source (body.rename rename) (root.rename rename) (steps.map (mapStepTypes (renameTy rename))) := by
  induction getters with
  | value value => exact .value _
  | @accessor step body root steps field missing accessor found selected sort count child ih =>
    simp only [Comp.rename, getter_rename]
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      GetterCode.accessor (step := mapStepTypes (renameTy rename) step) missing accessor found selected sort
        (by simpa only [mapStepTypes, List.length_map] using count) ih
  | @direct step root field missing accessor found selected sort count =>
    simpa only [Comp.rename, Val.rename, Val.renameList, List.map_nil, List.map_cons, mapStepTypes] using
      (GetterCode.direct (step := mapStepTypes (renameTy rename) step)
        (root := _) missing accessor found selected sort (by simpa only [mapStepTypes, List.length_map] using count))

/-- 型具体化は、同じ元の宣言へ照合されたgetterの列を保つ。 -/
theorem GetterCode.substTy {source body root steps} (getters : GetterCode source body root steps)
    (index : Nat) (types : List Ty) (effects : List Eff) :
    GetterCode source (body.substTyAt index types effects) (root.substTyAt index types effects)
      (steps.map (mapStepTypes (substTypeAt index types effects))) := by
  induction getters with
  | value value => exact .value _
  | @accessor step body root steps field missing accessor found selected sort count child ih =>
    simp only [Comp.substTyAt, getter_type]
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      GetterCode.accessor (step := mapStepTypes (substTypeAt index types effects) step) missing accessor found selected sort
        (by simpa only [mapStepTypes, List.length_map] using count) ih
  | @direct step root field missing accessor found selected sort count =>
    simpa only [Comp.substTyAt, Val.substTyAt, Val.substTyAtList, List.map_nil, List.map_cons, mapStepTypes] using
      (GetterCode.direct (step := mapStepTypes (substTypeAt index types effects) step)
        (root := _) missing accessor found selected sort (by simpa only [mapStepTypes, List.length_map] using count))

/-- 範囲具体化は、同じ元の宣言へ照合されたgetterの列を保つ。 -/
theorem GetterCode.mapRanges {source body root steps} (getters : GetterCode source body root steps) (ranges : Nat → RangeIx) :
    GetterCode source (body.mapRangesN ranges) (root.mapRangesN ranges)
      (steps.map (mapStepTypes (Ty.mapRanges ranges))) := by
  induction getters with
  | value value => exact .value _
  | @accessor step body root steps field missing accessor found selected sort count child ih =>
    simp only [Comp.mapRangesN, getter_ranges]
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      GetterCode.accessor (step := mapStepTypes (Ty.mapRanges ranges) step) missing accessor found selected sort
        (by simpa only [mapStepTypes, List.length_map] using count) ih
  | @direct step root field missing accessor found selected sort count =>
    simpa only [Comp.mapRangesN, Val.mapRangesN, Val.mapRangesListN, List.map_nil, List.map_cons, mapStepTypes] using
      (GetterCode.direct (step := mapStepTypes (Ty.mapRanges ranges) step)
        (root := _) missing accessor found selected sort (by simpa only [mapStepTypes, List.length_map] using count))

/-- 型変数の追加は、同じ元の宣言へ照合されたgetterの列を保つ。 -/
theorem GetterCode.shiftE {source body root steps} (getters : GetterCode source body root steps) (count cutoff : Nat) :
    GetterCode source (body.shiftEAt count cutoff) (root.shiftEAt count cutoff)
      (steps.map (mapStepTypes (shiftTypes count cutoff))) := by
  induction getters with
  | value value => exact .value _
  | @accessor step body root steps field missing accessor found selected sort arity child ih =>
    simp only [Comp.shiftEAt, getter_shiftE]
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      GetterCode.accessor (step := mapStepTypes (shiftTypes count cutoff) step) missing accessor found selected sort
        (by simpa only [mapStepTypes, List.length_map] using arity) ih
  | @direct step root field missing accessor found selected sort arity =>
    simpa only [Comp.shiftEAt, Val.shiftEAt, Val.shiftEListAt, List.map_nil, List.map_cons, mapStepTypes] using
      (GetterCode.direct (step := mapStepTypes (shiftTypes count cutoff) step)
        (root := _) missing accessor found selected sort (by simpa only [mapStepTypes, List.length_map] using arity))

/-- 値置換は、同じ元の宣言へ照合されたgetterの列を保つ。 -/
theorem GetterCode.subst {source body root steps} (getters : GetterCode source body root steps)
    (images : Nat → Val) (locals : Nat → LocalRef) :
    GetterCode source (body.subst images locals) (root.subst images locals)
      (steps.map (mapStepTypes (substTyValues images))) := by
  induction getters with
  | value value => exact .value _
  | @accessor step body root steps field missing accessor found selected sort count child ih =>
    simp only [Comp.subst, getter_subst]
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      GetterCode.accessor (step := mapStepTypes (substTyValues images) step) missing accessor found selected sort
        (by simpa only [mapStepTypes, List.length_map] using count) ih

  | @direct step root field missing accessor found selected sort count =>
    simpa only [Comp.subst, Val.subst, Val.substList, List.map_nil, List.map_cons, mapStepTypes] using
      (GetterCode.direct (step := mapStepTypes (substTyValues images) step)
        (root := _) missing accessor found selected sort (by simpa only [mapStepTypes, List.length_map] using count))

/-- 固定の定数と、同じ受け手の同じ欄を読む引数のソース順の列。var0は欄の葉を示す記号である。 -/
inductive ProjectionArguments (source : Program) (root : Val) (steps : List PredicateAccessorTargets.Step) :
    List Comp → List Val → Prop
  | nil : ProjectionArguments source root steps [] []
  | constant {rest values} (value : Const) : ProjectionArguments source root steps rest values →
      ProjectionArguments source root steps (.ret (.const value) :: rest) (.const value :: values)
  | target {body rest values} : GetterCode source body root steps → ProjectionArguments source root steps rest values →
      ProjectionArguments source root steps (body :: rest) (.var 0 :: values)

/-- 投影引数の改名は、同じ固定条件と欄の対象を残す。 -/
theorem ProjectionArguments.rename {source root steps computations values}
    (arguments : ProjectionArguments source root steps computations values) (rename : Nat → Nat) :
    ProjectionArguments source (root.rename rename) (steps.map (mapStepTypes (renameTy rename)))
      (computations.map (Comp.rename rename)) values := by
  induction arguments with
  | nil => exact .nil
  | constant value tail ih => exact .constant value ih
  | target head tail ih => exact .target (head.rename rename) ih

/-- 投影引数の型具体化は、同じ固定条件と欄の対象を残す。 -/
theorem ProjectionArguments.substTy {source root steps computations values}
    (arguments : ProjectionArguments source root steps computations values) (index : Nat) (types : List Ty) (effects : List Eff) :
    ProjectionArguments source (root.substTyAt index types effects)
      (steps.map (mapStepTypes (substTypeAt index types effects)))
      (computations.map (Comp.substTyAt index types effects)) values := by
  induction arguments with
  | nil => exact .nil
  | constant value tail ih => exact .constant value ih
  | target head tail ih => exact .target (head.substTy index types effects) ih

/-- 投影引数の範囲具体化は、同じ固定条件と欄の対象を残す。 -/
theorem ProjectionArguments.mapRanges {source root steps computations values}
    (arguments : ProjectionArguments source root steps computations values) (ranges : Nat → RangeIx) :
    ProjectionArguments source (root.mapRangesN ranges) (steps.map (mapStepTypes (Ty.mapRanges ranges)))
      (computations.map (Comp.mapRangesN ranges)) values := by
  induction arguments with
  | nil => exact .nil
  | constant value tail ih => exact .constant value ih
  | target head tail ih => exact .target (head.mapRanges ranges) ih

/-- 投影引数への型変数の追加は、同じ固定条件と欄の対象を残す。 -/
theorem ProjectionArguments.shiftE {source root steps computations values}
    (arguments : ProjectionArguments source root steps computations values) (count cutoff : Nat) :
    ProjectionArguments source (root.shiftEAt count cutoff) (steps.map (mapStepTypes (shiftTypes count cutoff)))
      (computations.map (Comp.shiftEAt count cutoff)) values := by
  induction arguments with
  | nil => exact .nil
  | constant value tail ih => exact .constant value ih
  | target head tail ih => exact .target (head.shiftE count cutoff) ih

/-- 投影引数の値置換は、同じ固定条件と欄の対象を残す。 -/
theorem ProjectionArguments.subst {source root steps computations values}
    (arguments : ProjectionArguments source root steps computations values) (images : Nat → Val) (locals : Nat → LocalRef) :
    ProjectionArguments source (root.subst images locals) (steps.map (mapStepTypes (substTyValues images)))
      (computations.map (fun computation => computation.subst images locals)) values := by
  induction arguments with
  | nil => exact .nil
  | constant value tail ih => exact .constant value ih
  | target head tail ih => exact .target (head.subst images locals) ih

/-- 計画の全値列と、評価する位置に対応する値列の対応。
計算の返値との一致は、ScalarPlans と ProjectionArguments の具体的な実行経路で別に示す。 -/
inductive PlanValues : List ArgPlan → List Val → List Val → Prop
  | nil : PlanValues [] [] []
  | direct {plans values evaluated} (v : Val) : PlanValues plans values evaluated →
      PlanValues (.direct v :: plans) (v :: values) evaluated
  | evaluate {plans values evaluated} (m : Comp) (v : Val) : PlanValues plans values evaluated →
      PlanValues (.evaluate m :: plans) (v :: values) (v :: evaluated)

theorem PlanValues.count {plans values evaluated} (h : PlanValues plans values evaluated) :
    (argEvals plans).length = evaluated.length := by induction h <;> simp_all [argEvals]

/-- 直接値と、一度だけ評価する return の列が表す元の値列。 -/
inductive ScalarPlans : List ArgPlan → List Val → Prop
  | nil : ScalarPlans [] []
  | direct {plans values} (v : Val) : ScalarPlans plans values → ScalarPlans (.direct v :: plans) (v :: values)
  | evaluate {plans values} (v : Val) : ScalarPlans plans values → ScalarPlans (.evaluate (.ret v) :: plans) (v :: values)

theorem ScalarPlans.map {plans values} (h : ScalarPlans plans values) (value : Val → Val) (comp : Comp → Comp)
    (returns : ∀ v, comp (.ret v) = .ret (value v)) :
    ScalarPlans (mapCallPlan value comp plans) (values.map value) := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => exact .direct _ ih
  | evaluate v tail ih => simpa only [mapCallPlan,List.map_cons,returns] using ScalarPlans.evaluate (value v) ih

theorem ScalarPlans.rename {plans values} (h : ScalarPlans plans values) (ξ : Nat → Nat) :
    ScalarPlans (mapCallPlan (Val.rename ξ) (Comp.rename ξ) plans) (Val.renameList ξ values) := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => exact .direct _ ih
  | evaluate v tail ih => exact .evaluate _ ih

theorem ScalarPlans.substTy {plans values} (h : ScalarPlans plans values) (c : Nat) (ts : List Ty) (es : List Eff) :
    ScalarPlans (mapCallPlan (Val.substTyAt c ts es) (Comp.substTyAt c ts es) plans) (Val.substTyAtList c ts es values) := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => exact .direct _ ih
  | evaluate v tail ih => exact .evaluate _ ih

theorem ScalarPlans.mapRanges {plans values} (h : ScalarPlans plans values) (ρ : Nat → RangeIx) :
    ScalarPlans (mapCallPlan (Val.mapRangesN ρ) (Comp.mapRangesN ρ) plans) (Val.mapRangesListN ρ values) := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => exact .direct _ ih
  | evaluate v tail ih => exact .evaluate _ ih

theorem ScalarPlans.shiftE {plans values} (h : ScalarPlans plans values) (k c : Nat) :
    ScalarPlans (mapCallPlan (Val.shiftEAt k c) (Comp.shiftEAt k c) plans) (Val.shiftEListAt k c values) := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => exact .direct _ ih
  | evaluate v tail ih => exact .evaluate _ ih

theorem ScalarPlans.subst {plans values} (h : ScalarPlans plans values) (ν : Nat → Val) (ρ : Nat → LocalRef) :
    ScalarPlans (mapCallPlan (fun v => v.subst ν ρ) (fun m => m.subst ν ρ) plans) (Val.substList ν values ρ) := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => exact .direct _ ih
  | evaluate v tail ih => exact .evaluate _ ih

theorem ScalarPlans.evaluations {plans values} (h : ScalarPlans plans values) :
    ∃ evaluated, PlanValues plans values evaluated ∧ argEvals plans = evaluated.map Comp.ret := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | direct v tail ih =>
    obtain ⟨es,hp,he⟩ := ih
    exact ⟨es,.direct v hp,he⟩
  | evaluate v tail ih =>
    obtain ⟨es,hp,he⟩ := ih
    exact ⟨v::es,.evaluate _ v hp,by simp only [argEvals,he,List.map_cons]⟩

theorem PlanValues.simple_evaluated {plans values evaluated} (h : PlanValues plans values evaluated)
    (simple : SimpleValues values) : SimpleValues evaluated := by
  induction h with
  | nil => intro v hv; cases hv
  | direct v tail ih => exact ih (fun w hw => simple w (List.mem_cons_of_mem _ hw))
  | evaluate m v tail ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact simple _ List.mem_cons_self
    · exact ih (fun w hw => simple w (List.mem_cons_of_mem _ hw)) w hw

/-- 固定した条件は直接値にもなり、欄の取り出しだけは評価の計画へ残る。 -/
inductive ProjectionPlans (source : Program) (root : Val) (steps : List PredicateAccessorTargets.Step) :
    List ArgPlan → List Val → Prop
  | nil : ProjectionPlans source root steps [] []
  | direct {plans values} (value : Const) : ProjectionPlans source root steps plans values →
      ProjectionPlans source root steps (.direct (.const value) :: plans) (.const value :: values)
  | constant {plans values} (value : Const) : ProjectionPlans source root steps plans values →
      ProjectionPlans source root steps (.evaluate (.ret (.const value)) :: plans) (.const value :: values)
  | target {body plans values} : GetterCode source body root steps → ProjectionPlans source root steps plans values →
      ProjectionPlans source root steps (.evaluate body :: plans) (.var 0 :: values)

theorem ProjectionPlans.map {source root steps plans values root' steps'}
    (h : ProjectionPlans source root steps plans values) (value : Val → Val) (comp : Comp → Comp)
    (constants : ∀ c, value (.const c) = .const c) (returns : ∀ c, comp (.ret (.const c)) = .ret (.const c))
    (getters : ∀ m, GetterCode source m root steps → GetterCode source (comp m) root' steps') :
    ProjectionPlans source root' steps' (mapCallPlan value comp plans) values := by
  induction h with
  | nil => exact .nil
  | direct v tail ih => simpa only [mapCallPlan,List.map_cons,constants] using ProjectionPlans.direct v ih
  | constant v tail ih => simpa only [mapCallPlan,List.map_cons,returns] using ProjectionPlans.constant v ih
  | target getter tail ih => exact .target (getters _ getter) ih

theorem ProjectionPlans.rename {source root steps plans values}
    (h : ProjectionPlans source root steps plans values) (ξ : Nat → Nat) :
    ProjectionPlans source (root.rename ξ) (steps.map (mapStepTypes (renameTy ξ)))
      (mapCallPlan (Val.rename ξ) (Comp.rename ξ) plans) values :=
  h.map _ _ (fun _ => rfl) (fun _ => rfl) (fun _ g => g.rename ξ)

theorem ProjectionPlans.substTy {source root steps plans values}
    (h : ProjectionPlans source root steps plans values) (c : Nat) (ts : List Ty) (es : List Eff) :
    ProjectionPlans source (root.substTyAt c ts es) (steps.map (mapStepTypes (substTypeAt c ts es)))
      (mapCallPlan (Val.substTyAt c ts es) (Comp.substTyAt c ts es) plans) values :=
  h.map _ _ (fun _ => rfl) (fun _ => rfl) (fun _ g => g.substTy c ts es)

theorem ProjectionPlans.mapRanges {source root steps plans values}
    (h : ProjectionPlans source root steps plans values) (ρ : Nat → RangeIx) :
    ProjectionPlans source (root.mapRangesN ρ) (steps.map (mapStepTypes (Ty.mapRanges ρ)))
      (mapCallPlan (Val.mapRangesN ρ) (Comp.mapRangesN ρ) plans) values :=
  h.map _ _ (fun _ => rfl) (fun _ => rfl) (fun _ g => g.mapRanges ρ)

theorem ProjectionPlans.shiftE {source root steps plans values}
    (h : ProjectionPlans source root steps plans values) (k c : Nat) :
    ProjectionPlans source (root.shiftEAt k c) (steps.map (mapStepTypes (shiftTypes k c)))
      (mapCallPlan (Val.shiftEAt k c) (Comp.shiftEAt k c) plans) values :=
  h.map _ _ (fun _ => rfl) (fun _ => rfl) (fun _ g => g.shiftE k c)

theorem ProjectionPlans.subst {source root steps plans values}
    (h : ProjectionPlans source root steps plans values) (ν : Nat → Val) (ρ : Nat → LocalRef) :
    ProjectionPlans source (root.subst ν ρ) (steps.map (mapStepTypes (substTyValues ν)))
      (mapCallPlan (fun v => v.subst ν ρ) (fun m => m.subst ν ρ) plans) values :=
  h.map _ _ (fun _ => rfl) (fun _ => rfl) (fun _ g => g.subst ν ρ)

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
