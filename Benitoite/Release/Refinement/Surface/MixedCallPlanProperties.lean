import Benitoite.Release.Refinement.Surface.OpenSurfaceSequence

/-! # 混在する引数計画の順序と範囲の具体化

ソース中の位置を評価列に付け、同じ式の複数の出現も位置ごとに区別する。
位置の厳密増加と元の計画との対応から、非値の引数だけをソース順に一度ずつ評価する。
-/
namespace Benitoite.Release.Refinement.Surface.MixedCallPlan
noncomputable section

/-- 評価する式に、元の引数列での位置を付ける。 -/
def indexedEvaluations {α : Type} (first : Nat) : List (ArgPlan α) → List (Nat × α)
  | [] => []
  | .direct _ :: rest => indexedEvaluations (first + 1) rest
  | .evaluate m :: rest => (first, m) :: indexedEvaluations (first + 1) rest

/-- 位置を忘れると、脱糖が読む同じ評価列になる。 -/
theorem indexedEvaluations_values {α : Type} (first : Nat) (plans : List (ArgPlan α)) :
    (indexedEvaluations first plans).map Prod.snd = argEvals plans := by
  induction plans generalizing first with
  | nil => rfl
  | cons plan rest ih => cases plan <;> simp [indexedEvaluations, argEvals, ih]

private theorem indexedEvaluations_lower {α : Type} (first : Nat) (plans : List (ArgPlan α)) :
    ∀ pair ∈ indexedEvaluations first plans, first ≤ pair.1 := by
  induction plans generalizing first with
  | nil => intro pair member; cases member
  | cons plan rest ih =>
    cases plan with
    | direct v =>
      intro pair member
      have h := ih (first + 1) pair member
      omega
    | evaluate m =>
      intro pair member
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.le_refl _
      · have h := ih (first + 1) pair member
        omega

/-- 評価列の位置は厳密に増える。同じ引数位置が重複することもない。 -/
theorem indexedEvaluations_ordered {α : Type} (first : Nat) (plans : List (ArgPlan α)) :
    (indexedEvaluations first plans).Pairwise (fun left right => left.1 < right.1) := by
  induction plans generalizing first with
  | nil => exact .nil
  | cons plan rest ih =>
    cases plan with
    | direct v => exact ih (first + 1)
    | evaluate m =>
      apply List.Pairwise.cons
      · intro pair member
        have h := indexedEvaluations_lower (first + 1) rest pair member
        omega
      · exact ih (first + 1)

/-- 非値の出現は元の計画のその位置と一対一に対応する。 -/
theorem indexedEvaluations_occurs {α : Type} (first : Nat) (plans : List (ArgPlan α)) (offset : Nat) (m : α) :
    (first + offset, m) ∈ indexedEvaluations first plans ↔ plans[offset]? = some (.evaluate m) := by
  induction plans generalizing first offset with
  | nil => simp [indexedEvaluations]
  | cons plan rest ih =>
    cases offset with
    | zero =>
      cases plan with
      | direct v =>
        simp only [Nat.add_zero, indexedEvaluations, List.getElem?_cons_zero]
        constructor
        · intro member
          have h := indexedEvaluations_lower (first + 1) rest (first, m) member
          omega
        · intro impossible; cases impossible
      | evaluate a =>
        simp only [Nat.add_zero, indexedEvaluations, List.mem_cons, List.getElem?_cons_zero,
          ArgPlan.evaluate.injEq, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · rintro (same | member)
          · exact same.symm
          · have h := indexedEvaluations_lower (first + 1) rest (first, m) member
            omega
        · intro same; exact Or.inl same.symm
    | succ offset =>
      have shift : first + (offset + 1) = (first + 1) + offset := by omega
      cases plan with
      | direct v => simpa only [indexedEvaluations, List.getElem?_cons_succ, shift] using ih (first + 1) offset
      | evaluate a =>
        simp only [indexedEvaluations, List.mem_cons, List.getElem?_cons_succ]
        have notHead : (first + (offset + 1), m) ≠ (first, a) := by
          intro equal
          have hn := congrArg Prod.fst equal
          simp only at hn
          omega
        have noHead : (first + (offset + 1), m) = (first, a) ↔ False := by
          constructor
          · intro equal; exact notHead equal
          · intro impossible; cases impossible
        rw [noHead, false_or, shift]
        exact ih (first + 1) offset

/-- 計画の値列は、評価を省く値も含めて全引数の一位置ずつを保つ。 -/
theorem argValues_length {α : Type} (plans : List (ArgPlan α)) (shift : Nat) :
    (argValues shift plans).length = plans.length := by
  induction plans with
  | nil => rfl
  | cons plan rest ih => cases plan <;> simp [argValues, ih]

/-- 最後に渡す値列の direct の位置は、元の値を総束縛数だけ移した位置である。 -/
theorem argValues_direct_at {α : Type} (before after : List (ArgPlan α)) (v : Val) (shift : Nat) :
    (argValues shift (before ++ .direct v :: after))[before.length]? = some (v.rename (· + shift)) := by
  induction before with
  | nil => rfl
  | cons plan rest ih => cases plan <;> simp [argValues, ih]

/-- 評価する引数の参照は、その右に残る評価数で決まり、direct の個数には依存しない。 -/
theorem argValues_evaluate_at {α : Type} (before after : List (ArgPlan α)) (m : α) (shift : Nat) :
    (argValues shift (before ++ .evaluate m :: after))[before.length]? = some (.var (argEvals after).length) := by
  induction before with
  | nil => rfl
  | cons plan rest ih => cases plan <;> simp [argValues, ih]

/-- 評価列の前半の後に後半の束縛が続き、後半では前半の束縛数だけ元の文脈を移す。 -/
theorem letChain_append (depth : Nat) (before after : List Comp) (body : Comp) :
    letChain depth (before ++ after) body =
      letChain depth before (letChain (depth + before.length) after body) := by
  induction before generalizing depth with
  | nil => simp [letChain]
  | cons m rest ih => simp [letChain, ih, Nat.add_assoc, Nat.add_comm 1]

/-- 全式の脱糖列では zipWith の切詰めは起こらない。 -/
theorem compiledPlan_length (args : Exprs) (op : OpPrim) :
    (args.compilePlan (desugarExprs op args)).length = args.length := by
  simp only [Exprs.compilePlan, List.length_zipWith, Exprs.argPlan_length, compiled_length, Nat.min_self]

/-- 範囲の具体化は、direct と evaluate の分類を変えない。 -/
def instantiatePlan (ranges : List RangeExpr) : ArgPlan → ArgPlan
  | .direct v => .direct (v.instR ranges)
  | .evaluate m => .evaluate (m.instR ranges)

/-- 評価する計算列の範囲は、その列の順序を保って具体化する。 -/
theorem argEvals_instR (plans : List ArgPlan) (ranges : List RangeExpr) :
    argEvals (plans.map (instantiatePlan ranges)) = (argEvals plans).map (Comp.instR ranges) := by
  induction plans with
  | nil => rfl
  | cons plan rest ih => cases plan <;> simp [instantiatePlan, argEvals, ih]

/-- 最後の値列も、同じ束縛位置を使ったまま具体化する。 -/
theorem argValues_instR (plans : List ArgPlan) (ranges : List RangeExpr) (shift : Nat) :
    argValues shift (plans.map (instantiatePlan ranges)) = (argValues shift plans).map (Val.instR ranges) := by
  induction plans with
  | nil => rfl
  | cons plan rest ih =>
    cases plan with
    | direct v =>
      simp only [List.map_cons, instantiatePlan, argValues, ih]
      congr 1
      simpa only [shiftIndex_add] using (OpenRangeRename.val_instR_shift v ranges shift 0).symm
    | evaluate m =>
      simp only [List.map_cons, instantiatePlan, argValues, argEvals_instR, List.length_map, ih]
      congr 1
      cases ranges <;> rfl

/-- 計画の評価列を具体化する場合も、let の数と順序は変わらない。 -/
theorem letChain_plan_instR (ranges : List RangeExpr) (depth : Nat) (plans : List ArgPlan) (body : Comp) :
    (letChain depth (argEvals plans) body).instR ranges =
      letChain depth (argEvals (plans.map (instantiatePlan ranges))) (body.instR ranges) := by
  rw [OpenSurface.letChain_instR, argEvals_instR]

end
end Benitoite.Release.Refinement.Surface.MixedCallPlan
