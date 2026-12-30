import Benitoite.Interval.BudgetCallReturned

/-! # 同じ予算付きの走査が保存する返却値の所属 -/
namespace Benitoite.Interval.BudgetAnalysis
open Benitoite.Surface Benitoite.Release

/-- 同じ本体の早期 return だけを返却域に入れる。 -/
def ReturnedCovered (approx : BaseValueApprox) (outcome : EvalOutcome) : Prop :=
  ∀ value, outcome = .returned value → approx.Contains value

private theorem then_left {a b : BaseApprox} {v : ConcreteValue}
    (mem : a.returned.Contains v) : (baseThen a b).returned.Contains v := by
  unfold baseThen
  split
  · exact BaseValueApprox.join_contains (Or.inl mem)
  · exact mem

private theorem then_right {a b : BaseApprox} {v : ConcreteValue} (live : a.live = true)
    (mem : b.returned.Contains v) : (baseThen a b).returned.Contains v := by
  simp only [baseThen, live, ↓reduceIte]
  exact BaseValueApprox.join_contains (Or.inr mem)

private theorem join_left {a b : BaseApprox} {v : ConcreteValue}
    (mem : a.returned.Contains v) : (baseJoin a b).returned.Contains v :=
  BaseValueApprox.join_contains (Or.inl mem)

private theorem join_right {a b : BaseApprox} {v : ConcreteValue}
    (mem : b.returned.Contains v) : (baseJoin a b).returned.Contains v :=
  BaseValueApprox.join_contains (Or.inr mem)

private theorem merge_tested {a b c : BaseApprox} {v : ConcreteValue}
    (mem : a.returned.Contains v) : (baseMerge a b c).returned.Contains v :=
  BaseValueApprox.join_contains (Or.inl mem)

private theorem merge_yes {a b c : BaseApprox} {v : ConcreteValue}
    (mem : b.returned.Contains v) : (baseMerge a b c).returned.Contains v :=
  BaseValueApprox.join_contains (Or.inr (join_left mem))

private theorem merge_no {a b c : BaseApprox} {v : ConcreteValue}
    (mem : c.returned.Contains v) : (baseMerge a b c).returned.Contains v :=
  BaseValueApprox.join_contains (Or.inr (join_right mem))

private theorem returned_returnFrom {a : BaseApprox} {outcome : EvalOutcome}
    (normal : NormalCovered a outcome) (returned : ReturnedCovered a.returned outcome) :
    ReturnedCovered a.returnFrom.returned (returnOutcome outcome) := by
  intro value equal
  cases outcome with
  | normal v =>
    cases equal
    have mem := normal _ rfl
    simp only [BaseApprox.returnFrom, contains_live mem, ↓reduceIte]
    exact BaseValueApprox.join_contains (Or.inr (BaseValueApprox.normal_contains mem))
  | returned v =>
    cases equal
    have mem := returned _ rfl
    simp only [BaseApprox.returnFrom]
    split
    · exact BaseValueApprox.join_contains (Or.inl mem)
    · exact mem
  | failed _ => cases equal

private theorem success_unreturned {key : OperationKey} (work : Analysis BaseApprox)
    {outcome : EvalOutcome} (impossible : ∀ value, outcome ≠ .returned value) :
    SuccessAt key work (fun a => ReturnedCovered a.returned outcome) :=
  fun _ _ _ _ _ value eq => False.elim (impossible value eq)

private theorem operation_not_returned {result : OperationResult} {value : ConcreteValue} :
    result.outcome ≠ .returned value := by
  cases result <;> intro eq <;> cases eq

private theorem standard_not_returned (rule : StandardRule) (result : OperationResult)
    (value : ConcreteValue) : rule.finish result ≠ .returned value := by
  cases rule <;> cases result with
  | normal v => intro eq; cases eq
  | rejected reason => cases reason <;> intro eq <;> cases eq

private theorem binary_left_returned (fuel : Nat)
    {abstract key op type leftSource rightSource outcome leftKey}
    (child : SuccessAt leftKey (expr fuel abstract leftSource)
      (fun a => ReturnedCovered a.returned outcome)) :
    SuccessAt leftKey (do
      let lhs ← expr fuel abstract leftSource
      if !lhs.live then do skipExpr fuel rightSource; pure lhs.abrupt else do
        let rhs ← expr fuel abstract rightSource
        if !rhs.live then pure (baseThen lhs rhs.abrupt) else
          pure (baseThen lhs (baseThen rhs (← own key op type lhs rhs))))
      (fun a => ReturnedCovered a.returned outcome) := by
  refine successAt_bind child ?_
  intro left covered
  split
  · refine successAt_before _ (fun _ => ?_)
    exact indexed_success_pure _ (fun r h => covered r h)
  · refine successAt_before _ (fun right => ?_)
    split
    · exact indexed_success_pure _ (fun r h => then_left (covered r h))
    · refine successAt_before _ (fun own => ?_)
      exact indexed_success_pure _ (fun r h => then_left (covered r h))

private theorem binary_right_returned (fuel : Nat)
    {abstract concrete key op type leftSource rightSource a lt outcome leftKey rightKey}
    (models : Models abstract concrete) (ranges : abstract.ranges.Models concrete)
    (el : EvalPartial concrete ⟨leftSource, type, leftKey⟩ (.normal a) lt)
    (rightStart : rightKey = advanceKey leftKey (surfaceSize leftSource))
    (child : SuccessAt rightKey (expr fuel abstract rightSource)
      (fun a => ReturnedCovered a.returned outcome)) :
    SuccessAt leftKey (do
      let lhs ← expr fuel abstract leftSource
      if !lhs.live then do skipExpr fuel rightSource; pure lhs.abrupt else do
        let rhs ← expr fuel abstract rightSource
        if !rhs.live then pure (baseThen lhs rhs.abrupt) else
          pure (baseThen lhs (baseThen rhs (← own key op type lhs rhs))))
      (fun a => ReturnedCovered a.returned outcome) := by
  refine successAt_bind (expr_value_normal fuel models ranges el).rekey ?_
  intro left modeled
  simp only [contains_live modeled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine successAt_bind (child.rekey rightStart.symm) ?_
  intro right covered
  split
  · exact indexed_success_pure _ (fun r h => then_right (contains_live modeled) (covered r h))
  · refine successAt_before _ (fun own => ?_)
    exact indexed_success_pure _ (fun r h =>
      then_right (contains_live modeled) (then_left (covered r h)))

private theorem walk_normal {work : Analysis α} {sources : List Expr}
    (h : Walk work sources) : NormalWalk work sources.length :=
  ⟨fun _ _ _ _ ok => (h.success ok).1⟩

private theorem select_returned {run skip target positions env key sources types outcome trace}
    (he : ∀ source, Walk (run source) (surfacePreorder source))
    (hs : ∀ sources, Walk (skip sources) (preorderExprs sources))
    (normal : ∀ input value trace, EvalPartial env input (.normal value) trace →
      SuccessAt input.key (run input.source) (fun a => a.Contains value))
    (returned : ∀ input outcome trace, EvalPartial env input outcome trace →
      SuccessAt input.key (run input.source) (fun a => ReturnedCovered a.returned outcome))
    (eval : EvalTypedArguments env key (exprsChildren sources) types (.abrupt outcome) trace) :
    SuccessAt key (selectArguments run skip target positions sources)
      (fun a => ReturnedCovered a.returned outcome) := by
  haveI (source : Expr) : NormalWalk (run source) (surfaceSize source) := walk_normal (he source)
  haveI (sources : Exprs) : NormalWalk (skip sources) (preorderExprs sources).length := walk_normal (hs sources)
  haveI (sources : Exprs) (positions : List Nat) :
      NormalWalk (selectArguments run skip target positions sources) (preorderExprs sources).length :=
    walk_normal (walk_selectArguments run skip target positions sources he hs)
  rw [selectArguments.eq_def]
  apply successAt_scope
  refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
  simp only [advanceKey_zero]
  cases sources with
  | nil => cases eval
  | cons source rest =>
    cases eval with
    | headAbrupt _ _ _ _ _ _ _ _ head abrupt =>
      refine successAt_bind (returned _ _ _ head) ?_
      intro first covered
      split
      · refine successAt_before _ (fun _ => ?_)
        exact indexed_success_pure _ (fun r h => covered r h)
      · refine successAt_before _ (fun last => ?_)
        exact indexed_success_pure _ (fun r h => then_left (covered r h))
    | tailAbrupt _ _ _ _ _ _ _ _ _ _ head tail =>
      refine successAt_bind (normal _ _ _ head) ?_
      intro first modeled
      simp only [contains_live modeled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (select_returned he hs normal returned tail).rekey ?_
      intro last covered
      exact indexed_success_pure _ (fun r h =>
        then_right (contains_live modeled) (then_left (covered r h)))
termination_by sources

mutual
theorem expr_returned (fuel : Nat) {abstract concrete input outcome trace}
    (models : Models abstract concrete) (ranges : abstract.ranges.Models concrete)
    (eval : EvalPartial concrete input outcome trace) :
    SuccessAt input.key (expr fuel abstract input.source)
      (fun a => ReturnedCovered a.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [expr]
    apply successAt_scope
    apply successAt_identify
    refine successAt_before (scan (BudgetScan.tick .expression)) (fun _ => ?_)
    simp only [advanceKey_zero]
    match eval with
    | .standardCall _ _ _ _ _ _ binding _ _ result _ _ _ _ _ =>
      exact success_unreturned _ (standard_not_returned binding.rule result)
    | .fixedCallFailed .. => exact success_unreturned _ (by intro _ h; cases h)
    | .standardCallAbrupt env root callee labels positions sources binding outcome trace recognized children abrupt =>
      have atCall : rangeCallAt abstract root (.call callee labels positions sources) = some binding :=
        (range_call_at_agrees (input := ⟨.call callee labels positions sources, binding.rule.resultType, root⟩) models).trans recognized
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeCall_agrees _ _ _)) ?_
      intro found same
      rw [same, atCall]
      refine successAt_before (skipExpr fuel callee) (fun _ => ?_)
      split
      · refine successAt_bind (select_returned ((analysis_walk fuel).1 abstract)
          ((skip_walk fuel).2.2.1)
          (fun input value trace child => expr_value_normal fuel models ranges child)
          (fun input outcome trace child => expr_returned fuel models ranges child) children).rekey ?_
        intro selected covered
        refine successAt_before _ (fun own => ?_)
        exact indexed_success_pure _ (fun r h => then_left (covered r h))
      · refine successAt_bind (typed_arguments_returned fuel models ranges children).rekey ?_
        intro values covered
        refine successAt_before _ (fun own => ?_)
        exact indexed_success_pure _ (fun r h => then_left (covered r h))
    | .fixedCallAbrupt env root callee labels positions sources binding type outcome trace recognized fixed children abrupt =>
      have atCall : rangeCallAt abstract root (.call callee labels positions sources) = some binding :=
        (range_call_at_agrees (input := ⟨.call callee labels positions sources, type, root⟩) models).trans recognized
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeCall_agrees _ _ _)) ?_
      intro found same
      rw [same, atCall]
      dsimp only
      have sameFixed : fixedBinding binding = binding.rule.isFixed := by
        cases binding with
        | mk declaration rule argumentTypes => cases rule <;> rfl
      rw [sameFixed, fixed]
      refine successAt_before (skipExpr fuel callee) (fun _ => ?_)
      refine successAt_bind (select_returned ((analysis_walk fuel).1 abstract)
        ((skip_walk fuel).2.2.1)
        (fun input value trace child => expr_value_normal fuel models ranges child)
        (fun input outcome trace child => expr_returned fuel models ranges child) children).rekey ?_
      intro selected covered
      refine successAt_before _ (fun own => ?_)
      exact indexed_success_pure _ (fun r h => then_left (covered r h))
    | .unknownCallReturned env root callee labels positions sources type child _ value _ unknown direct eval =>
      simp [UnknownAt, Unsupported, Unmodeled, classify] at unknown
      have atCall : rangeCallAt abstract root (.call callee labels positions sources) = none :=
        (range_call_at_agrees (input := ⟨.call callee labels positions sources, type, root⟩) models).trans unknown
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeCall_agrees _ _ _)) ?_
      intro found same
      rw [same, atCall]
      have ih := expr_returned fuel (models_forget models) (ranges_forget abstract env) eval
      have covered := callChildren_contains (value := value) direct (ih.mono (fun _ h => h value rfl))
      exact (covered.mono (fun _ h v eq => by cases eq; exact h)).rekey
    | .unknownNormal .. | .unknownFailed .. | .integer .. | .negInt .. | .integer8 ..
    | .integer16 .. | .integer32 .. | .unsignedInteger16 .. | .unsignedInteger32 ..
    | .unsignedInteger64 .. | .negInteger8 .. | .negInteger16 .. | .negInteger32 ..
    | .boolean .. | .unit .. | .local .. | .not .. | .andShort .. | .orShort ..
    | .ifOnlyFalse .. | .matchOtherNormal .. | .matchOtherFailed .. =>
      exact success_unreturned _ (by intro _ h; cases h)
    | .add .. | .sub .. | .mul .. | .divMod .. | .compare .. | .widthBinary .. | .neg .. | .widthNeg .. =>
      exact success_unreturned _ (fun _ => operation_not_returned)
    | .paren _ _ _ _ _ _ child => exact (expr_returned fuel models ranges child).rekey
    | .constE _ _ _ _ _ _ child =>
      exact (expr_returned fuel (models_clearLocals models) (ranges_clearLocals _ _) child).rekey
    | .returnE _ _ _ _ _ result _ child =>
      refine successAt_bind ((expr_normal fuel models ranges child).and
        (expr_returned fuel models ranges child)).rekey ?_
      intro tested covered
      exact indexed_success_pure _ (returned_returnFrom covered.1 covered.2)
    | .addLeftAbrupt _ _ _ _ _ _ child _
    | .subLeftAbrupt _ _ _ _ _ _ child _
    | .mulLeftAbrupt _ _ _ _ _ _ child _ =>
      exact (binary_left_returned fuel (expr_returned fuel models ranges child)).rekey
    | .divModLeftAbrupt _ _ op _ _ _ _ target child _ =>
      have supported : binarySupported op (.base .integer) = true := by simp [binarySupported, target]
      simp only [supported, ↓reduceIte]
      exact (binary_left_returned fuel (expr_returned fuel models ranges child)).rekey
    | .compareLeftAbrupt _ _ op _ _ _ _ child _ =>
      have supported : binarySupported op.binOp (.base .integer) = true := by simp [binarySupported]
      simp only [supported, ↓reduceIte]
      exact (binary_left_returned fuel (expr_returned fuel models ranges child)).rekey
    | .widthBinaryLeftAbrupt _ _ kind op _ _ _ _ _ child _ =>
      simp only [binarySupported_kind, ↓reduceIte]
      exact (binary_left_returned fuel (expr_returned fuel models ranges child)).rekey
    | .addRightAbrupt _ _ _ _ _ _ _ _ left right _
    | .subRightAbrupt _ _ _ _ _ _ _ _ left right _
    | .mulRightAbrupt _ _ _ _ _ _ _ _ left right _ =>
      exact (binary_right_returned fuel models ranges left
        (by simp [childKey, advanceKey, Nat.add_assoc]) (expr_returned fuel models ranges right)).rekey
    | .divModRightAbrupt _ _ op _ _ _ _ _ _ target left right _ =>
      have supported : binarySupported op (.base .integer) = true := by simp [binarySupported, target]
      simp only [supported, ↓reduceIte]
      exact (binary_right_returned fuel models ranges left
        (by simp [childKey, advanceKey, Nat.add_assoc]) (expr_returned fuel models ranges right)).rekey
    | .compareRightAbrupt _ _ op _ _ _ _ _ _ left right _ =>
      have supported : binarySupported op.binOp (.base .integer) = true := by simp [binarySupported]
      simp only [supported, ↓reduceIte]
      exact (binary_right_returned fuel models ranges left
        (by simp [childKey, advanceKey, Nat.add_assoc]) (expr_returned fuel models ranges right)).rekey
    | .widthBinaryRightAbrupt _ _ kind op _ _ _ _ _ _ _ left right _ =>
      simp only [binarySupported_kind, ↓reduceIte]
      exact (binary_right_returned fuel models ranges left
        (by simp [childKey, advanceKey, Nat.add_assoc]) (expr_returned fuel models ranges right)).rekey
    | .negAbrupt _ _ _ _ _ child _ =>
      simp only [negModeled_integer, ↓reduceIte]
      refine successAt_bind (expr_returned fuel models ranges child).rekey ?_
      intro tested covered
      refine successAt_before _ (fun own => ?_)
      exact indexed_success_pure _ (fun r h => then_left (covered r h))
    | .widthNegAbrupt _ _ kind _ _ _ not64 signed child _ =>
      simp only [negModeled_kind kind signed, ↓reduceIte]
      refine successAt_bind (expr_returned fuel models ranges child).rekey ?_
      intro tested covered
      refine successAt_before _ (fun own => ?_)
      exact indexed_success_pure _ (fun r h => then_left (covered r h))
    | .notAbrupt _ _ _ _ _ child _ =>
      refine successAt_bind (expr_returned fuel models ranges child).rekey ?_
      intro tested covered
      exact indexed_success_pure _ covered
    | .block _ _ _ _ _ _ child => exact (block_returned fuel models ranges child).rekey
    | .andRight _ _ _ _ _ _ _ condition child
    | .orRight _ _ _ _ _ _ _ condition child =>
      exact (shortCircuit_right_returned fuel models ranges condition child
        (by simp [childKey, advanceKey, Nat.add_assoc])).rekey
    | .andAbrupt _ _ _ _ _ _ child _
    | .orAbrupt _ _ _ _ _ _ child _ =>
      exact (shortCircuit_abrupt_returned fuel models ranges child).rekey
    | .iteAbrupt _ _ _ _ _ _ _ _ condition _
    | .elseIfAbrupt _ _ _ _ _ _ _ _ condition _
    | .ifOnlyAbrupt _ _ _ _ _ _ condition _ =>
      refine successAt_bind (expr_returned fuel models ranges condition).rekey ?_
      intro tested covered
      refine successAt_before _ (fun yes => ?_)
      refine successAt_before _ (fun no => ?_)
      exact indexed_success_pure _ (fun r h => merge_tested (covered r h))
    | .matchAbrupt _ _ _ _ _ _ _ _ child _ =>
      refine successAt_bind (expr_returned fuel models ranges child).rekey ?_
      intro tested covered
      split
      · refine successAt_before _ (fun _ => ?_)
        exact indexed_success_pure _ covered
      · refine successAt_before _ (fun known => ?_)
        cases known
        · cases tested.matchKind
          · refine successAt_before _ (fun _ => ?_)
            refine successAt_before _ (fun own => ?_)
            exact indexed_success_pure _ (fun value h => then_left (covered value h))
          · refine successAt_before _ (fun own => ?_)
            exact indexed_success_pure _ (fun value h => then_left (covered value h))
        · refine successAt_before _ (fun own => ?_)
          exact indexed_success_pure _ (fun value h => then_left (covered value h))
    | .matchInteger _ key source arms _ integer _ _ _ child selected =>
      refine successAt_bind (expr_normal fuel models ranges child).rekey ?_
      intro tested covered
      have inside := covered _ rfl
      simp only [contains_live inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeMatch_agrees _ _ _)) ?_
      intro recognized same
      have absent := range_match_at_integer_none (kind := .integer64)
        (arms := arms) models ranges child
      rw [same, absent]
      cases choice : tested.matchKind with
      | some kind =>
        have same : kind = .integer64 := (matchKind_contains (actual := .integer64) inside choice).symm
        subst kind
        refine successAt_bind (armList_returned fuel models ranges child inside selected).rekey ?_
        intro approx covered
        exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (covered r h))
      | none =>
        refine successAt_before _ (fun _ => ?_)
        refine successAt_bind indexed_success_unsupported ?_
        intro approx eq; subst approx
        exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (BaseValueApprox.unknown_contains r))
    | .matchWidth _ key kind source arms _ integer _ _ _ not64 child selected =>
      refine successAt_bind (expr_normal fuel models ranges child).rekey ?_
      intro tested covered
      have inside := covered _ rfl
      simp only [contains_live inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeMatch_agrees _ _ _)) ?_
      intro recognized same
      have absent := range_match_at_integer_none (kind := kind)
        (arms := arms) models ranges child
      rw [same, absent]
      cases choice : tested.matchKind with
      | some chosen =>
        have same : chosen = kind := (matchKind_contains inside choice).symm
        subst chosen
        refine successAt_bind (armListKind_returned fuel not64 models ranges child
          (BaseApprox.contains_rangeKind kind integer inside) selected).rekey ?_
        intro approx covered
        exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (covered r h))
      | none =>
        refine successAt_before _ (fun _ => ?_)
        refine successAt_bind indexed_success_unsupported ?_
        intro approx eq; subst approx
        exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (BaseValueApprox.unknown_contains r))
    | .matchResult env root source arms type sourceType result names tag payload outcome st armTrace recognized view child selected =>
      refine successAt_bind (expr_normal fuel models ranges child).rekey ?_
      intro tested covered
      have inside := covered _ rfl
      simp only [contains_live inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeMatch_agrees _ _ _)) ?_
      intro known same
      rw [same]
      cases found : rangeMatchAt abstract ⟨source, .base .unit, childKey root []⟩ arms with
      | none =>
        simp only [noninteger_matchKind_none inside (range_result_view_noninteger view)]
        refine successAt_before _ (fun _ => ?_)
        refine successAt_bind indexed_success_unsupported ?_
        intro approx eq; subst approx
        exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (BaseValueApprox.unknown_contains r))
      | some origin =>
        have actual : rangeMatchAt abstract ⟨source, sourceType, childKey root []⟩ arms = some origin := by
          simpa only [range_match_at_type] using
            (range_match_at_type abstract ⟨source, sourceType, childKey root []⟩ (.base .unit) arms).symm.trans found
        have matched := range_match_at_evaluated models ranges actual child
        have namesSame : origin.names = names := Option.some.inj (matched.symm.trans recognized)
        subst names
        refine successAt_bind
          (resultArmList_returned fuel models ranges found child matched view selected).rekey ?_
        intro result covered
        exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (covered r h))
    | .iteTrue _ _ _ _ _ _ _ _ _ condition child
    | .elseIfTrue _ _ _ _ _ _ _ _ _ condition child
    | .ifOnlyTrue _ _ _ _ _ _ _ condition child =>
      refine successAt_bind (expr_normal fuel models ranges condition).rekey ?_
      intro tested covered
      obtain ⟨inner, entry, related⟩ := branch_models models condition (covered _ rfl)
      refine successAt_bind (successAt_branch_selected entry
        (block_returned fuel related (ranges_branchEnv ranges entry) child).rekey) ?_
      intro positive covered
      refine successAt_before _ (fun negative => ?_)
      exact indexed_success_pure _ (fun r h => merge_yes (covered r h))
    | .iteFalse _ _ _ _ _ _ _ _ _ condition child =>
      refine successAt_bind (expr_normal fuel models ranges condition).rekey ?_
      intro tested covered
      obtain ⟨inner, entry, related⟩ := branch_models models condition (covered _ rfl)
      refine successAt_before _ (fun positive => ?_)
      refine successAt_bind (successAt_branch_selected entry
        (block_returned fuel related (ranges_branchEnv ranges entry) child).rekey) ?_
      intro negative covered
      exact indexed_success_pure _ (fun r h => merge_no (covered r h))
    | .elseIfFalse _ _ _ _ _ _ _ _ _ condition child =>
      refine successAt_bind (expr_normal fuel models ranges condition).rekey ?_
      intro tested covered
      obtain ⟨inner, entry, related⟩ := branch_models models condition (covered _ rfl)
      refine successAt_before _ (fun positive => ?_)
      refine successAt_bind (successAt_branch_selected entry
        (expr_returned fuel related (ranges_branchEnv ranges entry) child).rekey) ?_
      intro negative covered
      exact indexed_success_pure _ (fun r h => merge_no (covered r h))
termination_by 2 * fuel
decreasing_by all_goals omega

private theorem shortCircuit_right_returned (fuel : Nat) {abstract concrete left right truth key rightKey trace outcome rt}
    (models : Models abstract concrete)
    (ranges : abstract.ranges.Models concrete)
    (condition : EvalPartial concrete ⟨left, .base .boolean, key⟩ (.normal (.boolean truth)) trace)
    (child : EvalPartial concrete ⟨right, .base .boolean, rightKey⟩ outcome rt)
    (rightStart : rightKey = advanceKey key (surfaceSize left)) :
    SuccessAt key (shortCircuit fuel abstract left right truth)
      (fun approx => ReturnedCovered approx.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [shortCircuit]
    refine successAt_bind (expr_normal fuel models ranges condition).rekey ?_
    intro tested covered
    obtain ⟨inner, entry, related⟩ := branch_models models condition (covered _ rfl)
    refine successAt_bind (successAt_branch_selected entry
        ((expr_returned fuel related (ranges_branchEnv ranges entry) child).rekey rightStart.symm)) ?_
    intro continued covered
    refine successAt_before _ (fun short => ?_)
    exact indexed_success_pure _ (fun r h => merge_yes (covered r h))

termination_by 2 * fuel + 0
decreasing_by all_goals omega

private theorem shortCircuit_abrupt_returned (fuel : Nat) {abstract concrete left right truth key outcome trace}
    (models : Models abstract concrete) (ranges : abstract.ranges.Models concrete)
    (condition : EvalPartial concrete ⟨left, .base .boolean, key⟩ outcome trace) :
    SuccessAt key (shortCircuit fuel abstract left right truth) (fun a => ReturnedCovered a.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [shortCircuit]
    refine successAt_bind (expr_returned fuel models ranges condition).rekey ?_
    intro tested covered
    refine successAt_before _ (fun continued => ?_)
    refine successAt_before _ (fun shorted => ?_)
    exact indexed_success_pure _ (fun r h => merge_tested (covered r h))
termination_by 2 * fuel

theorem block_returned (fuel : Nat) {abstract concrete key body type outcome trace}
    (models : Models abstract concrete)
    (ranges : abstract.ranges.Models concrete) (eval : EvalBlock concrete key body type outcome trace) :
    SuccessAt key (block fuel abstract body) (fun approx => ReturnedCovered approx.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [block.eq_def]
    apply successAt_scope
    refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
    match eval with
    | .empty .. => exact indexed_success_pure _ (by intro r h; cases h)
    | .builderBind _ _ kind _ _ _ _ child =>
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.push_agrees _ _)) ?_
      intro inner eq; subst inner
      exact (block_returned fuel (models_extend (slot := .builder kind) models (value := none) trivial)
        (ranges_extend (slot := .builder kind) ranges none) child).rekey
    | .last _ _ _ _ _ _ child => exact (expr_returned fuel models ranges child).rekey
    | .lastBind _ _ _ _ _ result _ child
    | .lastDiscard _ _ _ _ result _ child
    | .lastPat _ _ _ _ _ _ result _ child =>
      refine successAt_bind (expr_returned fuel models ranges child).rekey ?_
      intro approx covered
      apply indexed_success_pure
      intro r h
      cases result <;> cases h
      exact then_left (covered r rfl)
    | .bind _ _ kind _ _ _ _ _ _ _ _ head tail =>
      apply successAt_get
      intro start atKey
      simp only [atKey]
      refine successAt_bind (expr_value_normal fuel models ranges head).rekey ?_
      intro approx modeled
      have inside := modeled
      simp only [contains_live inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeBind_agrees _ _ _ _ _)) ?_
      intro inner eq; subst inner
      refine successAt_bind (block_returned fuel
        (show Models (baseBindSource kind _ _ _ _) _ from
          bind_models kind models (eval_normal_typed head) inside)
        (range_save_result_of_eval models ranges head) tail).rekey ?_
      intro result covered
      exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (covered r h))
    | .discard _ _ _ _ _ _ _ _ _ _ head tail
    | .seq _ _ _ _ _ _ _ _ _ head tail =>
      refine successAt_bind (expr_value_normal fuel models ranges head).rekey ?_
      intro approx covered
      have inside := covered
      simp only [contains_live inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (block_returned fuel models ranges tail).rekey ?_
      intro result covered
      exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (covered r h))
    | .bindPat _ _ _ _ _ _ _ _ _ _ _ _ _ head bindings tail =>
      refine successAt_bind (expr_value_normal fuel models ranges head).rekey ?_
      intro approx covered
      have inside := covered
      simp only [contains_live inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.patternEnv_agrees _ _ _)) ?_
      intro inner eq; subst inner
      refine successAt_bind (block_returned fuel (pattern_models models (eval_normal_typed head) bindings)
        (pattern_ranges ranges bindings) tail).rekey ?_
      intro result covered
      exact indexed_success_pure _ (fun r h => then_right (contains_live inside) (covered r h))
    | .bindAbrupt _ _ _ _ _ _ _ _ _ head _ =>
      apply successAt_get
      intro start atKey
      simp only [atKey]
      refine successAt_bind (expr_returned fuel models ranges head).rekey ?_
      intro tested covered
      split
      · refine successAt_before _ (fun _ => ?_)
        exact indexed_success_pure _ covered
      · refine successAt_before _ (fun inner => ?_)
        refine successAt_before _ (fun tail => ?_)
        exact indexed_success_pure _ (fun r h => then_left (covered r h))
    | .discardAbrupt _ _ _ _ _ _ _ _ head _
    | .seqAbrupt _ _ _ _ _ _ _ head _
    | .bindPatAbrupt _ _ _ _ _ _ _ _ _ _ head _ =>
      refine successAt_bind (expr_returned fuel models ranges head).rekey ?_
      intro tested covered
      split
      · refine successAt_before _ (fun _ => ?_)
        exact indexed_success_pure _ covered
      · first
        | (refine successAt_before _ (fun tail => ?_)
           exact indexed_success_pure _ (fun r h => then_left (covered r h)))
        | (refine successAt_before _ (fun inner => ?_)
           refine successAt_before _ (fun tail => ?_)
           exact indexed_success_pure _ (fun r h => then_left (covered r h)))

termination_by 2 * fuel + 0
decreasing_by all_goals omega

private theorem armList_returned (fuel : Nat)
    {abstract concrete source normal key scrutineeKey integer arms type outcome trace st}
    (models : Models abstract concrete)
    (ranges : abstract.ranges.Models concrete)
    (scrutinee : EvalPartial concrete ⟨source, .base .integer, scrutineeKey⟩ (.normal (.integer integer)) st)
    (inside : Mem integer.toInt normal)
    (eval : EvalArms concrete key integer arms type outcome trace) :
    SuccessAt key (armList fuel abstract source normal arms) (fun approx => ReturnedCovered approx.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [armList, armListKind.eq_def]
    apply successAt_scope
    refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
    match eval with
    | .nil .. => exact indexed_success_pure _ (by intro r h; cases h)
    | .skip _ _ _ _ _ _ _ _ _ _ _ tail
    | .guardFalse _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail =>
      refine successAt_before _ (fun first => ?_)
      refine successAt_bind (armList_returned fuel models ranges scrutinee inside tail).rekey ?_
      intro rest covered
      exact indexed_success_pure _ (fun r h => join_right (covered r h))
    | .body _ _ _ _ _ _ _ _ _ _ selection body =>
      obtain ⟨inner, entry, related⟩ := match_selection_models models scrutinee inside selection
      have innerRanges := match_selection_ranges models ranges scrutinee inside selection entry
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.arm_agrees _ _ _ _ _)) ?_
        intro refined eq; rw [eq, entry]
        exact (block_returned fuel related innerRanges body).rekey
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
    | .guardTrue _ _ _ _ _ _ _ _ _ _ _ _ selection condition body =>
      obtain ⟨inner, entry, related⟩ := match_selection_models models scrutinee inside selection
      have innerRanges := match_selection_ranges models ranges scrutinee inside selection entry
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.arm_agrees _ _ _ _ _)) ?_
        intro refined eq; rw [eq, entry]
        refine successAt_bind (expr_normal fuel related innerRanges condition).rekey ?_
        intro tested covered
        obtain ⟨refined, atEnv, modeled⟩ := branch_models related condition (covered _ rfl)
        refine successAt_bind (successAt_branch_selected atEnv
          (block_returned fuel modeled (ranges_branchEnv innerRanges atEnv) body).rekey) ?_
        intro positive covered
        exact indexed_success_pure _ (fun r h => merge_yes (covered r h))
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
    | .guardAbrupt _ _ _ _ _ _ _ _ _ _ _ selection condition abrupt =>
      obtain ⟨inner, entry, related⟩ := match_selection_models models scrutinee inside selection
      have innerRanges := match_selection_ranges models ranges scrutinee inside selection entry
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.arm_agrees _ _ _ _ _)) ?_
        intro refined eq; rw [eq, entry]
        refine successAt_bind (expr_returned fuel related innerRanges condition).rekey ?_
        intro tested covered
        refine successAt_before _ (fun positive => ?_)
        exact indexed_success_pure _ (fun r h => merge_tested (covered r h))
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
termination_by 2 * fuel + 0
decreasing_by all_goals omega


private theorem armListKind_returned (fuel : Nat)
    {abstract concrete source key scrutineeKey arms type outcome trace st} {kind : IntKind}
    {normal : Interval kind} {integer : IntegerValue kind}
    (not64 : kind ≠ .integer64)
    (models : Models abstract concrete)
    (ranges : abstract.ranges.Models concrete)
    (scrutinee : EvalPartial concrete ⟨source, kind.type, scrutineeKey⟩ (.normal (.ofInteger kind integer)) st)
    (inside : Mem integer.toInt normal)
    (eval : EvalWidthArms concrete key kind integer arms type outcome trace) :
    SuccessAt key (armListKind fuel kind abstract source normal arms) (fun approx => ReturnedCovered approx.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [armListKind.eq_def]
    apply successAt_scope
    refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
    match eval with
    | .nil .. => exact indexed_success_pure _ (by intro r h; cases h)
    | .skip _ _ _ _ _ _ _ _ _ _ _ _ tail
    | .guardFalse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail =>
      refine successAt_before _ (fun first => ?_)
      refine successAt_bind (armListKind_returned fuel not64 models ranges scrutinee inside tail).rekey ?_
      intro rest covered
      exact indexed_success_pure _ (fun r h => join_right (covered r h))
    | .body _ _ _ _ _ _ _ _ _ _ _ selection body =>
      obtain ⟨inner, entry, related⟩ := match_width_selection_models models scrutinee inside selection not64
      have innerRanges := match_width_selection_ranges models ranges scrutinee inside selection not64 entry
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.armKind_agrees _ _ _ _ _)) ?_
        intro refined eq; rw [eq, entry]
        exact (block_returned fuel related innerRanges body).rekey
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
    | .guardTrue _ _ _ _ _ _ _ _ _ _ _ _ _ selection condition body =>
      obtain ⟨inner, entry, related⟩ := match_width_selection_models models scrutinee inside selection not64
      have innerRanges := match_width_selection_ranges models ranges scrutinee inside selection not64 entry
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.armKind_agrees _ _ _ _ _)) ?_
        intro refined eq; rw [eq, entry]
        refine successAt_bind (expr_normal fuel related innerRanges condition).rekey ?_
        intro tested covered
        obtain ⟨refined, atEnv, modeled⟩ := branch_models related condition (covered _ rfl)
        refine successAt_bind (successAt_branch_selected atEnv
          (block_returned fuel modeled (ranges_branchEnv innerRanges atEnv) body).rekey) ?_
        intro positive covered
        exact indexed_success_pure _ (fun r h => merge_yes (covered r h))
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
    | .guardAbrupt _ _ _ _ _ _ _ _ _ _ _ _ selection condition abrupt =>
      obtain ⟨inner, entry, related⟩ := match_width_selection_models models scrutinee inside selection not64
      have innerRanges := match_width_selection_ranges models ranges scrutinee inside selection not64 entry
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.armKind_agrees _ _ _ _ _)) ?_
        intro refined eq; rw [eq, entry]
        refine successAt_bind (expr_returned fuel related innerRanges condition).rekey ?_
        intro tested covered
        refine successAt_before _ (fun positive => ?_)
        exact indexed_success_pure _ (fun r h => merge_tested (covered r h))
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
termination_by 2 * fuel + 0
decreasing_by all_goals omega

private theorem resultArmList_returned (fuel : Nat)
    {abstract concrete input sourceType fullArms origin result tag payload key arms type outcome trace st}
    (models : Models abstract concrete) (ranges : abstract.ranges.Models concrete)
    (known : rangeMatchAt abstract input fullArms = some origin)
    (scrutinee : EvalPartial concrete { input with type := sourceType } (.normal result) st)
    (matched : rangeResultMatch concrete result fullArms = some origin.names)
    (view : origin.names.ResultView result tag payload)
    (eval : EvalResultArms concrete key origin.names result tag payload arms type outcome trace) :
    SuccessAt key (resultArmList fuel abstract input arms)
      (fun approx => ReturnedCovered approx.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [resultArmList.eq_def]
    apply successAt_scope
    refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
    match eval with
    | .nil .. => exact indexed_success_pure _ (by intro r h; cases h)
    | .skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    | .guardFalse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail =>
      refine successAt_before _ (fun first => ?_)
      refine successAt_bind
        (resultArmList_returned fuel models ranges known scrutinee matched view tail).rekey ?_
      intro rest covered
      exact indexed_success_pure _ (fun r h => join_right (covered r h))
    | .body _ _ _ _ _ _ _ _ _ _ _ _ _ selection body =>
      have innerModels := baseResultArmEnv_models (input := input) models selection
      have actualKnown : rangeMatchAt abstract { input with type := sourceType } fullArms = some origin := by
        simpa only [range_match_at_type] using known
      have innerRanges := baseResultArmEnv_ranges models ranges actualKnown scrutinee matched view selection
      rw [baseResultArmEnv_type] at innerRanges
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeArm_agrees _ _ _)) ?_
        intro inner same; subst inner
        exact (block_returned fuel innerModels innerRanges body).rekey
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
    | .guardTrue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ selection condition body =>
      have innerModels := baseResultArmEnv_models (input := input) models selection
      have actualKnown : rangeMatchAt abstract { input with type := sourceType } fullArms = some origin := by
        simpa only [range_match_at_type] using known
      have innerRanges := baseResultArmEnv_ranges models ranges actualKnown scrutinee matched view selection
      rw [baseResultArmEnv_type] at innerRanges
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeArm_agrees _ _ _)) ?_
        intro inner same; subst inner
        refine successAt_bind (expr_normal fuel innerModels innerRanges condition).rekey ?_
        intro tested covered
        obtain ⟨refined, entry, refinedModels⟩ := branch_models innerModels condition (covered _ rfl)
        refine successAt_bind (successAt_branch_selected entry
          (block_returned fuel refinedModels (ranges_branchEnv innerRanges entry) body).rekey) ?_
        intro positive covered
        exact indexed_success_pure _ (fun r h => merge_yes (covered r h))
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
    | .guardAbrupt _ _ _ _ _ _ _ _ _ _ _ _ _ _ selection condition abrupt =>
      have innerModels := baseResultArmEnv_models (input := input) models selection
      have actualKnown : rangeMatchAt abstract { input with type := sourceType } fullArms = some origin := by
        simpa only [range_match_at_type] using known
      have innerRanges := baseResultArmEnv_ranges models ranges actualKnown scrutinee matched view selection
      rw [baseResultArmEnv_type] at innerRanges
      refine successAt_bind (post := fun approx => ReturnedCovered approx.returned outcome) ?_ ?_
      · apply successAt_scope
        refine successAt_bind (indexed_success_scan_agrees _ _ (BudgetScan.rangeArm_agrees _ _ _)) ?_
        intro inner same; subst inner
        refine successAt_bind (expr_returned fuel innerModels innerRanges condition).rekey ?_
        intro tested covered
        refine successAt_before _ (fun positive => ?_)
        exact indexed_success_pure _ (fun r h => merge_tested (covered r h))
      · intro first covered
        refine successAt_before _ (fun rest => ?_)
        exact indexed_success_pure _ (fun r h => join_left (covered r h))
termination_by 2 * fuel + 0
decreasing_by all_goals omega


private theorem typed_arguments_returned (fuel : Nat)
    {abstract concrete key sources types outcome trace}
    (models : Models abstract concrete) (ranges : abstract.ranges.Models concrete)
    (eval : EvalTypedArguments concrete key (exprsChildren sources) types (.abrupt outcome) trace) :
    SuccessAt key (arguments fuel abstract sources) (fun a => ReturnedCovered a.returned outcome) := by
  cases fuel with
  | zero => exact (success_throw _ _).at _
  | succ fuel =>
    rw [arguments.eq_def]
    apply successAt_scope
    refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
    cases sources with
    | nil => cases eval
    | cons source rest =>
      cases eval with
      | headAbrupt _ _ _ _ _ _ _ _ head abrupt =>
        refine successAt_bind (expr_returned fuel models ranges head).rekey ?_
        intro tested covered
        split
        · haveI := walk_normal ((skip_walk fuel).2.2.1 rest)
          refine successAt_before _ (fun _ => ?_)
          exact indexed_success_pure _ covered
        · refine successAt_before _ (fun tail => ?_)
          exact indexed_success_pure _ (fun r h => then_left (covered r h))
      | tailAbrupt _ _ _ _ _ _ _ _ _ _ head tail =>
        refine successAt_bind (expr_value_normal fuel models ranges head).rekey ?_
        intro tested modeled
        simp only [contains_live modeled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine successAt_bind (typed_arguments_returned fuel models ranges tail).rekey ?_
        intro rest covered
        exact indexed_success_pure _ (fun r h => then_right (contains_live modeled) (covered r h))
termination_by 2 * fuel

end

/-- 完走した解析の返却域と、未対応・停止の全値域を同じ報告へ接続する。 -/
theorem report_returned {result : Except Halt BaseApprox} (ctx : Context) {outcome : EvalOutcome}
    (success : ∀ value, result = .ok value → ReturnedCovered value.returned outcome) :
    ReturnedCovered (report result ctx).returned outcome := by
  cases result with
  | error reason =>
    intro value _
    exact BaseValueApprox.unknown_contains value
  | ok approx =>
    rw [report_ok_returned]
    split
    · intro value _
      exact BaseValueApprox.unknown_contains value
    · exact success approx rfl

theorem analyzeExpr_returned (limits : Budget.Limits) (state : Budget.State) (fuel : Nat)
    {abstract concrete input outcome trace}
    (models : Models abstract concrete) (eval : EvalPartial concrete input outcome trace) :
    ReturnedCovered (analyzeExpr limits state fuel abstract input.key input.source).returned outcome := by
  unfold analyzeExpr
  cases run : expr fuel (resetRanges abstract) input.source limits { budget := state, next := input.key } with
  | mk result ctx =>
    apply report_returned
    intro approx ok
    exact expr_returned fuel (models_resetRanges models) (ranges_reset_models _ _) eval limits
      { budget := state, next := input.key } rfl approx (by simpa only [run] using ok)

private theorem bodyWork_returned (fuel : Nat) {seed : BodySeed} {concrete type key outcome trace}
    (models : Models (forget seed.initial) concrete)
    (eval : EvalPartial concrete ⟨bodyRoot seed.body, type, key⟩ outcome trace) :
    SuccessAt key (bodyWork fuel seed) (fun approx => ReturnedCovered approx.returned outcome) := by
  unfold bodyWork
  apply successAt_scope
  refine successAt_bind (first := scan (BudgetScan.forgetEnv seed.initial))
    (next := fun initial => expr fuel initial (bodyRoot seed.body))
    (indexed_success_scan_agrees _ _ (BudgetScan.forgetEnv_agrees seed.initial)) ?_
  intro initial eq
  subst initial
  exact (expr_returned fuel models (ranges_forget seed.initial concrete) eval).rekey

/-- 親と別本体は、それぞれ自身の入口キー・評価・共有予算で同じ定理を使う。 -/
theorem analyzeBody_returned (limits : Budget.Limits) (state : Budget.State) (fuel : Nat)
    (definition : String) {seed : BodySeed} {concrete type outcome trace}
    (models : Models (forget seed.initial) concrete)
    (eval : EvalPartial concrete ⟨bodyRoot seed.body, type, bodyRootKey definition⟩ outcome trace) :
    ReturnedCovered (analyzeBody limits state fuel definition seed).returned outcome := by
  unfold analyzeBody
  split
  · intro value _
    exact BaseValueApprox.unknown_contains value
  · split
    · intro value _
      exact BaseValueApprox.unknown_contains value
    · let initial : Context := { budget := state, next := bodyRootKey definition }
      let run := bodyWork fuel seed limits initial
      change ReturnedCovered (report run.1 run.2).returned outcome
      exact report_returned run.2 (fun approx ok =>
        bodyWork_returned fuel models eval limits initial rfl approx ok)

end Benitoite.Interval.BudgetAnalysis
