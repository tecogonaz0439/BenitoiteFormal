import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 依存する関数値と、NonEmptyList の値の分岐の合流の実入口の局所確認

前半は、精密な結果 `Integer{r | r = List.length(xs)}` を持つ `List.length`（p262、`StandardListLengthResponse.signature`）を、
結果の篩が引数を参照する関数型（依存する関数型）の引数の位置へ関数の値として渡す形である。関数型の部分型は、
引数を逆変、結果を共変に比べる（設計書 01-12「Surface checking and acceptance with refinements」）。

後半は、`NonEmptyList[Integer]`（展開済みの `nonemptyType`。設計書 03-06「NonEmptyList」）の引数を、条件分岐と照合の
一方の腕で `Option.Some`・`Result.Ok` に包んで返し、他方の腕で `Option.None`・`Result.Error` を返す形である。
期待の型 `Option[NonEmptyList[Integer]]`・`Result[NonEmptyList[Integer], String]` は各腕へ渡る。

各入力は、検査する証明書を渡さない入力と、核（`Certificate.check`）が再検査した証明書だけを渡す入力の二通りで判断する。
宣言表・証明書の探索は `PredicateBranchEntryExamples` と同じである。
-/
namespace Benitoite.Release.Refinement.Surface.DependentValueMergeEntryExamples
open CheckTables
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] StandardModel.length_signature

private def unit : Ty := .base .unit
private def int : Ty := .base .integer
private def ints : Ty := .list int
private def str : Ty := .base .string
private def ne : Ty := nonemptyType int
private def len (t : Term) : Term := .measure .listLength t

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

private def call (name : String) (labels : List String) (es : List Expr) : Expr :=
  .call (.funName name [] []) (labels.map some) (List.range es.length) (args es)

private def zero : Expr := .literal (.integer ⟨0, by decide⟩)

/-! ### (1) 依存する関数値

`function apply(g: function(xs: List[Integer]) -> Integer{r | r = List.length(xs)}, ys: List[Integer])
-> Integer{v | v = List.length(ys)}`、`return g(xs: ys)`。apply の結果の篩の `.var 0` は v、`.var 1` は ys。
本体の局所は ys が 0、g が 1。結果の篩が引数を参照する関数型は `Ty.dependentFn` で書く（`Ty.fn` の結果の型は
関数の引数を束縛しない）。 -/

/-- 依存する関数型 `function(xs: List[Integer]) -> Integer{r | r = List.length(xs) + extra}`（`Ty.dependentFn`。
`extra` が 0 なら `+ extra` を書かない）。結果の篩の `.var 0` は r、`.var 1` は xs。 -/
private def lengthFn (extra : Int) : Ty :=
  .dependentFn (.param "xs" ints (.done
    (.refined int (.eq (.var 0) (if extra == 0 then len (.var 1) else .add (len (.var 1)) (.integer extra)))) Eff.empty))

private def applyDef : Def :=
  definition ["g", "ys"] [lengthFn 0, ints] (.refined int (.eq (.var 0) (len (.var 1))))
    (.last (.call (.local 1) [some "xs"] [0] (args [.local 0])))

/-- `List.length`（組込み。呼び出しと同じく `primName`）を関数の値として書く。 -/
private def lengthValue : Expr := .primName "List.length" [int] [] []

/-- `function probe(ys: List[Integer]) -> Integer{v | v = List.length(ys)}`、`return apply(g: <g>, ys: ys)`。 -/
private def probeDef (g : Expr) : Def :=
  definition ["ys"] [ints] (.refined int (.eq (.var 0) (len (.var 1))))
    (.last (call "apply" ["g", "ys"] [g, .local 0]))

/-- 篩の無い結果を返す `function plain(xs: List[Integer]) -> Integer`、`return 0`。 -/
private def plainDef : Def := definition ["xs"] [ints] int (.last zero)

private def lengthCall (e : Expr) : Expr :=
  .call (.primName "List.length" [int] [] []) [some "xs"] [0] (args [e])

/-- 利用者の関数 `function exact(xs: List[Integer]) -> Integer{r | r = List.length(xs) + extra}`、
`return List.length(xs: xs)`（`extra` が 0 のときだけ本体が結果の篩に合う）。 -/
private def exactDef : Def := definition ["xs"] [ints] (.refined int (.eq (.var 0) (len (.var 1)))) (.last (lengthCall (.local 0)))

/-- 結果の篩が `List.length(xs) + 1` の関数型の引数を持つ apply（関数の値として List.length を渡すと合わない）。 -/
private def applyBeyondDef : Def :=
  definition ["g", "ys"] [lengthFn 1, ints] (.refined int (.eq (.var 0) (.add (len (.var 1)) (.integer 1))))
    (.last (.call (.local 1) [some "xs"] [0] (args [.local 0])))
private def probeBeyondDef (g : Expr) : Def :=
  definition ["ys"] [ints] int (.last (call "apply" ["g", "ys"] [g, .local 0]))

/-! ### (2) NonEmptyList の値の分岐の合流

`function f(b: Boolean, xs: NonEmptyList[Integer]) -> Option[NonEmptyList[Integer]]`。本体の局所は xs が 0、b が 1。
照合の腕は対象を新しい変数として加えるので、束縛の無い腕の中の局所は対象が 0、xs が 1、b が 2 である。 -/

private def okC : ConName := "Result.Ok"
private def errC : ConName := "Result.Error"
private def resultTy (a e : Ty) : Ty := .data "Result" [a, e]
private def optionTy (a : Ty) : Ty := .data "Option" [a]
private def boolean : Ty := .base .boolean
private def empty : Expr := .literal (.string "empty")

private def some' (a : Ty) (e : Expr) : Expr := .conCall "Option.Some" [a] (args [e])
private def none' (a : Ty) : Expr := .nullCon "Option.None" [a]
private def ok (a : Ty) (e : Expr) : Expr := .conCall okC [a, str] (args [e])
private def err (a : Ty) : Expr := .conCall errC [a, str] (args [empty])

/-- `return if b then Option.None else Option.Some(xs) end if`。`elem` は返す型の要素（対照では List[Integer]）、
`param` は xs の型。 -/
private def optionIfDef (param elem : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] (optionTy elem)
    (.last (.ite (.local 1) (.last (none' elem)) (.last (some' elem (.local 0)))))

/-- `return match b with case true -> Result.Error("empty") case false -> Result.Ok(xs) end match`。 -/
private def resultMatchDef (param elem : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] (resultTy elem str)
    (.last (.matchE (resultTy elem str) (.local 1)
      (.cons [⟨.boolean true, []⟩] none (.last (err elem))
        (.cons [⟨.boolean false, []⟩] none (.last (ok elem (.local 1))) .nil))))

/-- 同じ形を `if` で書く `return if b then Result.Error("empty") else Result.Ok(xs) end if`。 -/
private def resultIfDef (param elem : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] (resultTy elem str)
    (.last (.ite (.local 1) (.last (err elem)) (.last (ok elem (.local 0)))))

/-- `return match b with case true -> Option.None case false -> Option.Some(xs) end match`。 -/
private def optionMatchDef (param elem : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] (optionTy elem)
    (.last (.matchE (optionTy elem) (.local 1)
      (.cons [⟨.boolean true, []⟩] none (.last (none' elem))
        (.cons [⟨.boolean false, []⟩] none (.last (some' elem (.local 1))) .nil))))

/-- 合流しない一つの腕だけの対照 `return Option.Some(xs)`。 -/
private def optionDirectDef (param elem : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] (optionTy elem) (.last (some' elem (.local 0)))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def input (defs : List (String × Def)) : Check.Input where
  D := (source defs).declarations
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => name == "List.length" && ts.length == 1
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! ## 証明書の探索

`AndConditionEntryExamples` の探索（係数1の事実の結合を三つまで、閉じた述語の葉 `closed`）に、
`ListLiteralEntryExamples` の登録済みの補題 `listValueLength` の葉を加えた。証明書は核の `Certificate.check` を
通ったものだけを渡す。 -/

private def combineConflict (keys : KeyTable) (facts : List NNF) (ids : List Nat) : Option Refutation := do
  let terms := ids.map (·, 1)
  let sum ← linearCombination keys.length facts terms
  if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
    some (.derive (.combine terms sum) (.closeLinear facts.length))
  else none

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let pairs := facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else combineConflict keys facts [i, j]
  let closed := facts.zipIdx.findSome? fun (fact, i) => match fact with
    | .literal p true => if p.closedTrue then some (.builtin ⟨p, .closed, [], []⟩
        (.consume (.closeAtom facts.length i))) else none
    | .literal p false => if (Pred.not p).closedTrue then some (.builtin ⟨.not p, .closed, [], []⟩
        (.consume (.closeAtom i facts.length))) else none
    | _ => none
  match pairs.orElse (fun _ => closed) with
  | some proof => some proof
  | none =>
    let n := facts.length
    (List.range n).findSome? fun i => (List.range n).findSome? fun j =>
      if i < j then (List.range n).findSome? fun k =>
        if j < k then combineConflict keys facts [i, j, k] else none
      else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match linearConflict keys facts with
    | some proof => some proof
    | none => match todo with
      | [] => none
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

/-- 線形の鍵に現れる `List.length(listValue slots)` ごとの `listValueLength` の葉。 -/
private def literalLeaves (keys : KeyTable) : List PreparedLeaf :=
  let lists := keys.filterMap fun t => match t with
    | .measure .listLength (.listValue slots) => some slots
    | _ => none
  (lists.foldl (fun acc slots => if acc.any (· == slots) then acc else acc ++ [slots]) []).map fun slots =>
    ⟨.eq (.measure .listLength (.listValue slots)) (.integer slots.length), .listValueLength, [.listValue slots], []⟩

private def refuteWith (query : CheckSubtyping.LogicQuery) (leaves : List PreparedLeaf) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys ++ leaves.flatMap (·.predicate.linearKeys)
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let todo ← (leaves.reverse.mapM fun l => normalize keys l.predicate false).map (· ++ [nnf])
  let proof ← proofSearch keys (todo.foldl (fun n q => n + nnfWeight q) 1) todo []
  let c : Certificate := .refute (leaves.foldr Refutation.builtin proof)
  if c.check [] .empty [] query.premises query.goal then some c else none

/-- 葉を使わない反駁を先に試し、閉じなければ `listValueLength` の葉を加えて試す。 -/
private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate :=
  (refuteWith query []).orElse fun _ =>
    let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
    match literalLeaves (premise.linearKeys ++ query.goal.linearKeys) with
    | [] => none
    | leaves => refuteWith query leaves

private def bodyQueries (q : Check.Input) (certs : CheckInfer.Certificates) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q certs rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q certs rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 問い合わせを集めるための仮の証明書（`AndConditionEntryExamples` と同じ）。核の検査を通らないので受理に使わない。 -/
private def probeLogic : List Nat → Nat → Option CheckSubtyping.ExchangeCertificate :=
  fun _ index => some { certificate := .use index, actions := [] }

/-- 準備の段の後の入力と本体で推論し、各論理の問い合わせを位置・番号とともに集める。 -/
private def probedQueries (defs : List (String × Def)) : List (List Nat × Nat × CheckSubtyping.LogicQuery) :=
  let ready := CheckPreparation.prepare (input defs) (source defs)
  (defs.zipIdx.flatMap fun ((name, _), i) => match ready.program.defs name with
    | none => []
    | some d => bodyQueries ready.input { logic := probeLogic } (CheckAdmissible.telQ d.neffs d.toFunDecl.tel)
        d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap fun c => match c.certificate, c.query with
    | .use index, some query => some (query.path, index, query)
    | _, _ => none

private def requestedQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  (probedQueries defs).map fun (_, _, query) => query

/-- 同じ位置と番号の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := probedQueries defs
  { q with logicCertificates := fun path index =>
      let here := (queries.filter fun (p, k, _) => p == path && k == index).map fun (_, _, query) => query
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

private def entry (certified : Bool) (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (if certified then certifiedInput defs else input defs) accept (source defs)

private def accepted (certified : Bool) (defs : List (String × Def)) : Bool := (entry certified defs).toBool

/-- 推論の成功の後の義務の再検査（`Check.proofFailure`）で断る。 -/
private def obligationRejected (certified : Bool) (defs : List (String × Def)) : Bool :=
  match entry certified defs with
  | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

/-- 証明書の有無のどちらでも義務の段で断り、推論が求めた問い合わせの中に核の検査を通る証明書を持たないものがある。 -/
private def proofRejected (defs : List (String × Def)) : Bool :=
  obligationRejected false defs && obligationRejected true defs &&
  (requestedQueries defs).any (fun query => (queryCertificate query).isNone)

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`AndConditionEntryExamples` と同じ形）。 -/
elab "dependent_merge% " label:str "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. =>
    Lean.logInfo m!"{label.getString}: {e}"
    return e
  | .step value .. =>
    Lean.logInfo m!"{label.getString}: {value}"
    return value

elab "#dependent_merge_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 判断

拒否は全て、推論が成功した後の義務の再検査（`reason = "type or certificate check failed"`）での拒否である。 -/

/-! ### (1) 依存する関数値 -/

private def lengthApply : List (String × Def) := [("apply", applyDef), ("probe", probeDef lengthValue)]

#guard dependent_merge% "(1) List.length を依存する関数型の引数へ渡す形の受理（証明書なし）" (accepted false lengthApply)
#guard dependent_merge% "(1) 受理（証明書あり）" (accepted true lengthApply)
#guard dependent_merge% "(1 利用者) 同じ結果の篩を持つ利用者の関数の受理（証明書なし）"
  (accepted false [("apply", applyDef), ("exact", exactDef), ("probe", probeDef (.funName "exact" [] []))])
#guard dependent_merge% "(1 篩なし) 結果に篩の無い関数の値の拒否"
  (proofRejected [("apply", applyDef), ("plain", plainDef), ("probe", probeDef (.funName "plain" [] []))])
#guard dependent_merge% "(1 合わない) 結果の篩が List.length(xs) + 1 の関数型の位置へ List.length を渡す形の拒否"
  (proofRejected [("apply", applyBeyondDef), ("probe", probeBeyondDef lengthValue)])

/-! ### (2) NonEmptyList の値の分岐の合流 -/

#guard dependent_merge% "(2 if Option) 受理（証明書なし）" (accepted false [("f", optionIfDef ne ne)])
#guard dependent_merge% "(2 if Option) 受理（証明書あり）" (accepted true [("f", optionIfDef ne ne)])
#guard dependent_merge% "(2 match Result) 受理（証明書なし）" (accepted false [("f", resultMatchDef ne ne)])
#guard dependent_merge% "(2 match Result) 受理（証明書あり）" (accepted true [("f", resultMatchDef ne ne)])
#guard dependent_merge% "(2 match Option) 受理（証明書なし）" (accepted false [("f", optionMatchDef ne ne)])
#guard dependent_merge% "(2 if Result) 受理（証明書なし）" (accepted false [("f", resultIfDef ne ne)])
#guard dependent_merge% "(2 直接) 合流しない Option.Some(xs) の受理（証明書なし）" (accepted false [("f", optionDirectDef ne ne)])
#guard dependent_merge% "(2 対照 if) 空かもしれない List[Integer] を包む形の拒否" (proofRejected [("f", optionIfDef ints ne)])
#guard dependent_merge% "(2 対照 match) 拒否" (proofRejected [("f", resultMatchDef ints ne)])
#guard dependent_merge% "(2 対照 篩なし if) 返す型も List[Integer] なら受理" (accepted false [("f", optionIfDef ints ints)])
#guard dependent_merge% "(2 対照 篩なし match) 受理" (accepted false [("f", resultMatchDef ints ints)])

#print axioms certifiedInput
#print axioms accepted
#print axioms obligationRejected
#print axioms proofRejected

end
end Benitoite.Release.Refinement.Surface.DependentValueMergeEntryExamples
