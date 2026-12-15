import Benitoite.Release.Refinement.Surface.CheckInput

/-! # 判定の結果と条件分岐のための命題論理の証明書の候補

否定標準形を分解し、同じ原子の肯定と否定、又は閉じた評価との矛盾だけを探す。
候補は既存の証明書の検査器が再検査する。整数の不等式の探索は行わない。
-/
namespace Benitoite.Release.Refinement.Surface.CheckPropositional

private def weight : NNF → Nat
  | .and a b | .or a b => 1 + weight a + weight b
  | _ => 1

private def booleanConflict (p q : Pred) (i j count : Nat) : Option Refutation :=
  match p, q with
  | .compare .boolean .eq t (.boolean b), .compare .boolean .eq u (.boolean c) =>
      if termEq t u && decide (b ≠ c) then
        some (.builtin ⟨.not (.and p q), .booleanApart, [t], []⟩
          (.cases (.consume (.closeAtom i count)) (.consume (.closeAtom j count))))
      else none
  | _, _ => none

/-- 線形の事実も番号を使う。後から対にするのは符号付き原子だけである。 -/
private structure Facts where
  size : Nat := 0
  literals : Array (Pred × Bool × Nat) := #[]

private inductive Fact where
  | linear (constraint : Linear)
  | literal (atom : Pred) (negative : Bool)

/-- 既存の事実は直前の訪問で矛盾なしと確認した。追加が作る対だけを前から調べ、
原子の矛盾を真偽の等号による矛盾より先に選ぶ。 -/
private def literalConflict (facts : Facts) (p : Pred) (negative : Bool) : Option Refutation := Id.run do
  let mut boolean := none
  for (q, oldNegative, i) in facts.literals do
    if negative && !oldNegative && predEq q p then
      return some (.closeAtom i facts.size)
    if !negative && oldNegative && predEq p q then
      return some (.closeAtom facts.size i)
    if !negative && !oldNegative && boolean.isNone then
      boolean := booleanConflict q p i facts.size (facts.size + 1)
  return boolean

private def appendFact (facts : Facts) : Fact → Facts × Option Refutation
  | .linear l =>
    let conflict := if CertificateKernel.closeLinear [.linear l] 0 then some (.closeLinear facts.size) else none
    ({facts with size := facts.size + 1}, conflict)
  | .literal p negative =>
    let conflict := literalConflict facts p negative
    (⟨facts.size + 1, facts.literals.push (p, negative, facts.size)⟩, conflict)

private def closedConflict (facts : Facts) : Option Refutation :=
  facts.literals.findSome? fun (atom, negative, i) =>
    let goal := if negative then atom else .not atom
    if goal.closedTrue then
      let leaf : PreparedLeaf := ⟨goal, .closed, [], []⟩
      some (.builtin leaf (.consume (if negative then .closeAtom facts.size i else .closeAtom i facts.size)))
    else none

private def visit : StepAccounting.Action := .work .search .node

private def search :
    Nat → List NNF → Facts → Option Fact → StepAccounting.StepState →
      Except StepAccounting.StepState (Option Refutation × StepAccounting.StepState)
  | 0, _, _, _, meter => .ok (none, meter)
  | fuel + 1, todo, shared, added, meter => do
    let next ← (StepAccounting.stepAction meter visit).mapError (fun _ => meter)
    let (facts, conflict) := match added with
      | none => (shared, none)
      | some fact => appendFact shared fact
    match conflict with
    | some proof => return (some proof, next)
    | none => match todo with
      | [] => return (closedConflict facts, next)
      | .falsity :: _ => return (some (.consume (.closeAtom 0 0)), next)
      | .truth :: rest =>
          let (proof, final) ← search fuel rest facts none next
          return (proof.map Refutation.consume, final)
      | .and a b :: rest =>
          let (proof, final) ← search fuel (a :: b :: rest) facts none next
          return (proof.map Refutation.consume, final)
      | .or a b :: rest =>
          let (left, afterLeft) ← search fuel (a :: rest) facts none next
          match left with
          | none => return (none, afterLeft)
          | some left =>
            let (right, final) ← search fuel (b :: rest) facts none afterLeft
            return (right.map (.cases left), final)
      | .linear l :: rest =>
          let (proof, final) ← search fuel rest facts (some (.linear l)) next
          return (proof.map Refutation.consume, final)
      | .literal p negative :: rest =>
          let (proof, final) ← search fuel rest facts (some (.literal p negative)) next
          return (proof.map Refutation.consume, final)

private def searchGoal (premise : Pred) (premises : List Pred) (goal : Pred)
    (meter : StepAccounting.StepState) :
    Except StepAccounting.StepState (Option Certificate × StepAccounting.StepState) := do
  let keys := premise.linearKeys ++ goal.linearKeys
  match normalize keys (.and premise (.not goal)) false with
  | none => return (none, meter)
  | some nnf =>
    let (proof, final) ←
      search (weight nnf + 1) [nnf] {} none meter
    let some proof := proof | return (none, final)
    let certificate := Certificate.refute proof
    if certificate.check [] .empty [] premises goal then return (some certificate, final)
    else return (none, final)

private def closed (goal : Pred) : Certificate := .leaf ⟨goal, .closed, [], []⟩

private def directProof (indexed : List (Pred × Nat)) (goal : Pred) : Option Certificate :=
  if let some (_, i) := indexed.find? (fun (p, _) => predEq p goal) then some (.use i)
  else if goal.closedTrue then some (closed goal)
  else none

private def proveGoal (premise : Pred) (premises : List Pred)
    (indexed : List (Pred × Nat)) (goal : Pred) (meter : StepAccounting.StepState) :
    Except StepAccounting.StepState (Option Certificate × StepAccounting.StepState) := do
  if let some proof := directProof indexed goal then
    return (some proof, meter)
  match goal with
  | .and p q =>
    let next ← (StepAccounting.stepAction meter visit).mapError (fun _ => meter)
    let (left, afterLeft) ← proveGoal premise premises indexed p next
    let some left := left | return (none, afterLeft)
    let (right, afterRight) ← proveGoal premise premises indexed q afterLeft
    return (right.map (Certificate.andGoal p q left), afterRight)
  | _ => searchGoal premise premises goal meter
termination_by structural goal

private def hasDisjunction : NNF → Bool
  | .or .. => true
  | .and p q => hasDisjunction p || hasDisjunction q
  | _ => false

/-- 直接閉じられる部分がなく、前提の分解に分岐がないときは、
 連言全体の反証を探索して前提の分解を一度にまとめる。 -/
private def preferWholeGoal (premise : Pred) (indexed : List (Pred × Nat)) (goal : Pred) : Bool :=
  match goal with
  | .and _ _ =>
      let nnf := normalize premise.linearKeys premise false
      nnf.any (fun p => !hasDisjunction p) &&
        (directProof indexed goal).isNone &&
        goal.conjuncts.all (fun part => (directProof indexed part).isNone)
  | _ => false

/-- 探索の訪問を一節点ずつ計上する。連言を分ける場合は左右で計器を共有する。
 停止時は、計上済みの訪問に拒まれた一操作を続けて返す。 -/
def automatic (limit : Nat) (premises : List Pred) (goal : Pred) :
    CheckSubtyping.LogicCertificate :=
  let ps := (Pred.ofConjuncts premises).conjuncts
  let premise := Pred.ofConjuncts ps
  let indexed := ps.zipIdx
  let meter := StepAccounting.initial limit
  let result :=
    if preferWholeGoal premise indexed goal then searchGoal premise premises goal meter
    else proveGoal premise premises indexed goal meter
  match result with
  | .ok (some certificate, final) => {certificate, actions := List.replicate final.used visit}
  | .ok (none, final) => {certificate := closed goal, actions := List.replicate final.used visit}
  | .error stopped => {certificate := closed goal, actions := List.replicate (stopped.used + 1) visit}

end Benitoite.Release.Refinement.Surface.CheckPropositional
