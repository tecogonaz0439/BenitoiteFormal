import Benitoite.Exchange.RefinedJson
import Benitoite.Release.Refinement.Surface.CertificateScan

namespace Benitoite.Release.Refinement.Surface.ProofSearchExamples
open Lean hiding Term
open Benitoite.Exchange

private def emptyProgram : Program := {defs := fun _ => none, cons := fun _ => none}

private def input (program : Program) : Check.Input :=
  { D := program.declarations
    builtinSource := .custom {
      sig := fun _ => none, delta := fun _ _ _ _ _ => none
      ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False
      isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False
      refGet := "get", refSet := "set" }
    opPrim := fun _ _ => none
    formation := { atoms := [], ctors := fun _ => [] }
    defs := []
    proofSteps := 4096 }

private def flag (i : Nat) : Pred := .compare .boolean .eq (.var i) (.boolean true)

private def choice (i j : Nat) : Pred :=
  .or (.and (flag i) (flag j)) (.and (.not (flag i)) (.not (flag j)))

private def strict (limit : Nat) (premises : List Pred) (goal : Pred) (variables : Nat := 5) :=
  let ctx : Ctx := List.replicate variables (some (.base .boolean))
  let result := Ty.refined (.base .integer) (goal.shiftV 1 0)
  let term := Block.last (.literal (.integer ⟨1, by decide⟩))
  CheckDeclarations.bodyResult {input emptyProgram with proofSteps := limit} [] [] ctx premises
    [0, 1, 1, 0] term result .empty

private def left : Pred := choice 0 1
private def right : Pred := choice 2 3
private def conjunction : Pred := .and left right
private def both : Certificate := .andGoal left right (.use 0) (.use 1)

#guard (strict 1 [conjunction] conjunction).isOk &&
  CertificateKernel.check conjunction conjunction both
#guard [ [left], [left, choice 2 4] ].all fun premises =>
  !CertificateKernel.check (Pred.ofConjuncts premises) conjunction both &&
    match strict 4096 premises conjunction with
    | .error err => err.kind == .rejected && err.reason == "type or certificate check failed"
    | .ok () => false

private def countedPremises : List Pred := [.or (flag 0) (flag 0), .or (flag 1) (flag 1)]
private def countedGoal : Pred := .and (flag 0) (flag 1)

-- 目標の分割 1 回と、各目標の反証 19 訪問ずつを同じ上限で数える。
#guard match strict 38 countedPremises countedGoal with
  | .error err => err.kind == .unknown && err.reason == "proof accounting stopped"
  | .ok () => false
#guard (strict 39 countedPremises countedGoal).isOk

private def manyPremises : List Pred := (List.range 100).map flag
private def manyGoal : Pred :=
  (List.range 7).foldl (fun goal i => .and goal (.or (flag 0) (flag (101 + i))))
    (.or (flag 0) (flag 100))

-- どの部分も flag 0 から従う。前提を各部分で読み直すと 231 手では閉じない。
#guard match strict 230 manyPremises manyGoal 108 with
  | .error err => err.kind == .unknown && err.reason == "proof accounting stopped"
  | .ok () => false
#guard (strict 231 manyPremises manyGoal 108).isOk

#guard toJson both == Json.mkObj [("error", toJson "internal conjunction certificate cannot be exchanged")]
#guard (fromJson? (toJson both) : Except String Certificate) matches .error _

private def bool : Ty := .base .boolean
private def conditionType : Ty :=
  .refined bool (.or (.compare .boolean .eq (.var 0) (.boolean false)) (flag 1))

private def optionalFact (limit : Nat) (opened hasFact needsFact : Bool) : Def :=
  let condition := if hasFact then conditionType else bool
  let yes := if needsFact then Block.last (.local 1) else .last .unit
  let no := if needsFact then Block.last (.literal (.boolean true)) else .last .unit
  { tparams := [], neffs := 0, names := ["x", "c"], params := [bool, condition]
    ret := if needsFact then .refined bool (flag 0) else .base .unit
    eff := .empty, proofSteps := some limit, rangeParams := if opened then [.path] else []
    body := .last (.ite (.local 0) yes no) }

private def checkFact (limit : Nat) (opened hasFact needsFact : Bool) : Check.Result Unit :=
  CheckDeclarations.checkDef (input emptyProgram) [0, 0] (optionalFact limit opened hasFact needsFact)

#guard [false, true].all fun opened =>
  (checkFact 1 opened true false).isOk && (checkFact 1000 opened true false).isOk &&
  (checkFact 1 opened false false).isOk &&
  (checkFact 1000 opened true true).isOk && !(checkFact 1 opened true true).isOk

private def suppliedBranch : CheckSubtyping.ExchangeCertificate :=
  ⟨.use 0, [.work .search .node, .work .search .node]⟩

#guard [false, true].all fun opened =>
  let q := {input emptyProgram with logicCertificates := fun path index =>
    if path == [0, 0, 1, 0] && index == 1 then some suppliedBranch else none}
  match CheckDeclarations.checkDef q [0, 0] (optionalFact 1 opened true false) with
  | .error err => err.kind == .unknown && err.reason == "proof accounting stopped"
  | .ok () => false

private def andFalseDef (limit : Nat) (opened needsFact : Bool) : Def :=
  let d := optionalFact limit opened true needsFact
  let yes := if needsFact then Block.last (.local 1) else .last .unit
  let no := if needsFact then Block.last (.literal (.boolean true)) else .last .unit
  {d with body := .last (.ite (.and (.literal (.boolean true)) (.local 0)) yes no)}

private def consumeProof (n : Nat) (proof : Refutation) : Refutation :=
  (List.replicate n ()).foldl (fun next _ => .consume next) proof

-- 右辺の部分型の証明書を固定し、偽の子の探索だけを手数不足にする。
private def andSubtypeProof : CheckSubtyping.ExchangeCertificate :=
  let isFalse := boolCond (.var 0) false
  let isTrue := boolCond (.var 0) true
  let apart : PreparedLeaf := ⟨.not (.and isFalse isTrue), .booleanApart, [.var 0], []⟩
  let left := consumeProof 3 (.builtin apart (.cases (.consume (.closeAtom 0 3))
    (.consume (.closeAtom 2 3))))
  let right := consumeProof 6 (.closeAtom 0 4)
  ⟨.refute (consumeProof 2 (.cases (.consume (.cases left left)) (.consume (.cases right right)))), []⟩

private def andFalseProof : CheckSubtyping.ExchangeCertificate :=
  let leaf : PreparedLeaf := ⟨.not (boolCond (.boolean false) true), .closed, [], []⟩
  let left := consumeProof 6 (.builtin leaf (.consume (.closeAtom 1 4)))
  let right := consumeProof 6 (.closeAtom 0 3)
  ⟨.refute (.consume (.cases left right)), [.work .search .node, .work .search .node]⟩

private def andProofs (supplyFalse : Bool) (path : List Nat) (index : Nat) :
    Option CheckSubtyping.ExchangeCertificate :=
  if index != 0 then none
  else if path == [0, 0, 1, 0, 0, 3] then some andSubtypeProof
  else if supplyFalse && path == [0, 0, 1, 0, 0, 2] then some andFalseProof
  else none

private def andFalseCheck (limit : Nat) (opened needsFact supplyFalse : Bool) : Check.Result Unit :=
  let q := {input emptyProgram with logicCertificates := andProofs supplyFalse}
  CheckDeclarations.checkDef q [0, 0] (andFalseDef limit opened needsFact)

#guard [false, true].all fun opened =>
  (andFalseCheck 1 opened false false).isOk &&
  !(andFalseCheck 1 opened true false).isOk &&
  (andFalseCheck 1000 opened true false).isOk &&
  (andFalseCheck 1000 opened true true).isOk &&
  match andFalseCheck 1 opened true true with
  | .error err => err.kind == .unknown && err.reason == "proof accounting stopped"
  | .ok () => false

private def andFalseScan (opened supplied speculate : Bool) : Bool :=
  let definition := andFalseDef 1 opened false
  let program : Program := {emptyProgram with
    defs := fun n => if n == "probe" then some definition else none}
  match CertificateScan.collectWith {input program with defs := ["probe"]}
      program 1 (fun _ => {logic := andProofs supplied, speculate}) with
  | .error _ => false
  | .ok scan => scan.formationErrors.isEmpty && scan.bodies.length == 6 &&
      scan.bodies.all fun body =>
        match body.outcome with
        | .error _ => false
        | .ok draft =>
            let key : CertificateScan.Key := ⟨[0, 0, 1, 0, 0, 2], 0⟩
            let observations := draft.observations.filter (fun row => row.query.key == key)
            if body.candidate.bindingMode == .ordinary then
              draft.progress == .checked && observations.isEmpty
            else if supplied then
              draft.progress == .stopped && draft.obligations.contains (key, .andFalse) &&
              (match observations with
                | [row] => (row.evidence matches .stopped (some .stepsExhausted))
                | _ => false)
            else if speculate then
              draft.progress == .pending && draft.obligations.contains (key, .andFalse) &&
              (match observations with
                | [row] =>
                    let query := row.query
                    let proof := CheckInfer.logicProof {searchLimit := 1}
                      query.premises key.path key.index query.goal
                    query.limit == 1 && (row.evidence matches .pending) &&
                      (proof.result 1 query.premises query.goal matches .unknown (some .stepsExhausted))
                | _ => false)
            else draft.progress == .checked && observations.isEmpty

-- 仮置きを外した走査では、未供給なら素の Boolean の案内で進める。
-- 供給済みなら同じ鍵に打切りを残す。
-- 仮置きした走査で得た照会は、未供給の自動探索でも手数不足になる。
#guard [false, true].all fun opened =>
  andFalseScan opened false false && andFalseScan opened true false && andFalseScan opened false true

private def declinedRequired : CertificateScan.Draft :=
  let goal := flag 0
  let premises := [Pred.or goal goal]
  let proof := CertificateScan.taggedProofWith
    {searchLimit := 1, answer := fun _ _ _ => (none, true)} premises [0, 1] 0 goal
  CertificateScan.proofDraft [some bool] proof 1 premises goal

#guard match declinedRequired.observations with
  | [row] => (row.evidence matches .declined) && declinedRequired.pendingKeys.isEmpty &&
      declinedRequired.progress == .failed
  | _ => false

private def wideSearch (limit : Nat) : Def :=
  let repeated := Pred.or (flag 2) (flag 2)
  let last := Pred.or (flag 1) (flag 1)
  { tparams := [], neffs := 0, names := ["a", "b", "f"]
    params := [bool, bool, .refined bool (Pred.ofConjuncts (List.replicate 9 repeated ++ [last]))]
    ret := .refined (.base .integer) (flag 2), eff := .empty, proofSteps := some limit
    body := .last (.literal (.integer ⟨1, by decide⟩)) }

private def wideScan (limit multiplier : Nat) : Check.Result CertificateScan.ScanResult :=
  let definition := wideSearch limit
  let program : Program := {emptyProgram with
    defs := fun n => if n == "probe" then some definition else none}
  CertificateScan.collectWith {input program with defs := ["probe"]} program multiplier (fun _ => {})

-- 九つの選言を辿ってから最後の選言を使う。継承の既定 4096 手では閉じない。
#guard match CheckDeclarations.checkDef (input emptyProgram) [0, 0] (wideSearch 4096) with
  | .error err => err.kind == .unknown && err.reason == "proof accounting stopped"
  | .ok () => false
#guard (CheckDeclarations.checkDef (input emptyProgram) [0, 0] (wideSearch 32768)).isOk
#guard (CheckDeclarations.checkDef (input emptyProgram) [0, 0]
  {wideSearch 32768 with rangeParams := [.path]}).isOk
#guard match wideScan 4096 1, wideScan 4096 8 with
  | .ok low, .ok high =>
    let statuses := fun (result : CertificateScan.ScanResult) =>
      result.bodies.map fun b => b.outcome.toOption.map (·.progress)
    low.formationErrors.isEmpty && high.formationErrors.isEmpty &&
      statuses low == List.replicate 6 (some .pending) &&
      statuses high == List.replicate 6 (some .checked)
  | _, _ => false

end Benitoite.Release.Refinement.Surface.ProofSearchExamples
