import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # List の空判定・前置き・連結・反転の精密な行を使う実入口の局所確認

合成表の p261・p263・p256・p265 は、結果の型に入力列の長さとの関係を持つ
（`StandardListLengthRelations.isEmptySignature`・`prependSignature`・`concatenateSignature`・`reverseSignature`）。
ここでは、その関係を使う小さなプログラムを実入口 `CheckAccept.checkProgramAccepted` が受理し、関係を越える主張を
型検査の `rejected` で断ることを示す。入力は表層の構文で書ける形（`=`・`<`・`+`・真偽の定数）に限り、
処理系の `refinement_domains` の行と同じ形にする（設計書 07-04「Correspondence with 01-12」）。

公開名 `NonEmptyList.head` の呼び方・宣言表・論理の証明書の探索は `NonEmptyListEntryExamples` と同じである。
証明書は核（`Certificate.check`）が再検査したものだけを渡し、検査を通らない候補は none のままにする。
-/
namespace Benitoite.Release.Refinement.Surface.ListLengthRelationEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-- 精密な四つの署名（p261・p263・p256・p265）だけを組込みの表から引く。 -/
private theorem isEmpty_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.isEmpty" = some StandardModel.Primitive.p261.signature := rfl
private theorem prepend_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.prepend" = some StandardModel.Primitive.p263.signature := rfl
private theorem concatenate_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.concatenate" = some StandardModel.Primitive.p256.signature := rfl
private theorem reverse_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.reverse" = some StandardModel.Primitive.p265.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] isEmpty_lookup prepend_lookup concatenate_lookup reverse_lookup

private def unit : Ty := .base .unit
private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def ints : Ty := .list int
private def len (t : Term) : Term := .measure .listLength t

/-- 公開名は公開名の表の `composed` の鍵で合成表を引く（`PublicNames.publicKey`）。 -/
private def standardDecl (name : String) : Option FunDecl := do
  let key ← PublicNames.publicKey name
  let d ← (StandardModel.program []).defs key
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def call (name : String) (types : List Ty) (effs : List Eff) (labels : List String)
    (es : List Expr) : Expr :=
  .call (.funName name types effs) (labels.map some) (List.range es.length) (args es)

private def prim (name : String) (labels : List String) (es : List Expr) : Expr :=
  .call (.primName name [int] [] []) (labels.map some) (List.range es.length) (args es)

private def head (e : Expr) : Expr := call "NonEmptyList.head" [int] [] ["value"] [e]
private def isEmpty (xs : Expr) : Expr := prim "List.isEmpty" ["xs"] [xs]
private def prepend (xs x : Expr) : Expr := prim "List.prepend" ["xs", "x"] [xs, x]
private def concatenate (xs ys : Expr) : Expr := prim "List.concatenate" ["xs", "ys"] [xs, ys]
private def reverse (xs : Expr) : Expr := prim "List.reverse" ["xs"] [xs]

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-- `excess` が真なら、右辺に 1 を足して契約を越える主張にする。 -/
private def plusExcess (excess : Bool) (t : Term) : Term := if excess then .add t (.integer 1) else t

/-! ## 入力の定義

表層の構文で書いた形を各定義の注釈に記す。局所の番号は最後の引数が 0 であり、篩の中の `.var 0` は篩の対象、
`.var 1` 以降は後ろの引数から数える。 -/

/-- (a) `function use(rest: List[Integer], h: Integer) -> Integer`
`return NonEmptyList.head(value: List.prepend(xs: rest, x: h))`。 -/
private def prependHeadDef : Def :=
  definition ["rest", "h"] [ints, int] int (.last (head (prepend (.local 1) (.local 0))))

/-- (a 束縛) `bind ys: List[Integer]{v | List.length(v) = List.length(rest) + 1} <- List.prepend(xs: rest, x: h)` の後に
`return NonEmptyList.head(value: ys)`。束縛の型は精密な `List.prepend` の結果型である。 -/
private def prependBoundDef : Def :=
  definition ["rest", "h"] [ints, int] int
    (.bind .bind (.refined ints (.eq (len (.var 0)) (.add (len (.var 2)) (.integer 1))))
      (prepend (.local 1) (.local 0)) (.last (head (.local 0))))

/-- (a 対照) 同じ束縛の後に、prepend へ渡した `rest`（番号 2）を head へ渡す。 -/
private def prependRestDef : Def :=
  definition ["rest", "h"] [ints, int] int
    (.bind .bind (.refined ints (.eq (len (.var 0)) (.add (len (.var 2)) (.integer 1))))
      (prepend (.local 1) (.local 0)) (.last (head (.local 2))))

/-- (b) `function same(xs: List[Integer]) -> List[Integer]{v | List.length(v) = List.length(xs)}`
`return List.reverse(xs: xs)`。対照は右辺に `+ 1` を足す。 -/
private def reverseDef (excess : Bool) : Def :=
  definition ["xs"] [ints] (.refined ints (.eq (len (.var 0)) (plusExcess excess (len (.var 1)))))
    (.last (reverse (.local 0)))

/-- (c) `function joined(xs: List[Integer], ys: List[Integer])`
`-> List[Integer]{v | List.length(v) = List.length(xs) + List.length(ys)}`、`return List.concatenate(xs: xs, ys: ys)`。
対照は右辺に `+ 1` を足す。 -/
private def concatenateDef (excess : Bool) : Def :=
  definition ["xs", "ys"] [ints, ints]
    (.refined ints (.eq (len (.var 0)) (plusExcess excess (.add (len (.var 2)) (len (.var 1))))))
    (.last (concatenate (.local 1) (.local 0)))

/-- (d) `function empty(xs: List[Integer]{v | List.length(v) = 0}) -> Boolean{r | r = true}`
`return List.isEmpty(xs: xs)`。`nonempty` が真なら引数の篩を `0 < List.length(v)` にする（対照）。 -/
private def isEmptyDef (nonempty : Bool) (result : Bool) : Def :=
  definition ["xs"]
    [.refined ints (if nonempty then .lt (.integer 0) (len (.var 0)) else .eq (len (.var 0)) (.integer 0))]
    (.refined bool (boolCond (.var 0) result)) (.last (isEmpty (.local 0)))

/-- (d 否定) `function empty(xs: List[Integer]{v | 0 < List.length(v)}) -> Boolean{r | not (r = true)}`
`return List.isEmpty(xs: xs)`。 -/
private def isEmptyNotTrueDef : Def :=
  definition ["xs"] [.refined ints (.lt (.integer 0) (len (.var 0)))]
    (.refined bool (.not (boolCond (.var 0) true))) (.last (isEmpty (.local 0)))

/-- (e) 逆変の位置: callback の引数の篩が先行する `xs` のスロットを参照する。
`function consume(xs: List[Integer], f: function(value: List[Integer]{v | List.length(v) = List.length(xs)}) -> Integer)`
`-> Integer`、`return f(value: List.reverse(xs: xs))`。対照は引数の篩の右辺に `+ 1` を足す。 -/
private def consumerDef (excess : Bool) : Def :=
  definition ["xs", "f"]
    [ints, .fn ["value"] [.refined ints (.eq (len (.var 0)) (plusExcess excess (len (.var 1))))] int Eff.empty]
    int (.last (.call (.local 0) [some "value"] [0] (args [reverse (.local 1)])))

/-- (f) 逆変の位置で非空を要求する callback へ、前置きの結果を渡す。
`function consume(xs: List[Integer], h: Integer, f: function(value: List[Integer]{v | 0 < List.length(v)}) -> Integer)`
`-> Integer`、`return f(value: List.prepend(xs: xs, x: h))`。`plain` が真なら `f(value: xs)` を渡す（対照）。 -/
private def nonemptyConsumerDef (plain : Bool) : Def :=
  definition ["xs", "h", "f"]
    [ints, int, .fn ["value"] [.refined ints (.lt (.integer 0) (len (.var 0)))] int Eff.empty]
    int (.last (.call (.local 0) [some "value"] [0]
      (args [if plain then .local 2 else prepend (.local 2) (.local 1)])))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

/-- 四つの精密な署名の許容は、型引数がちょうど一つであること（`StandardListLengthRelations` の各署名）。 -/
private def listRelationName (name : String) : Bool :=
  name == "List.isEmpty" || name == "List.prepend" || name == "List.concatenate" || name == "List.reverse"

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => listRelationName name && ts.length == 1
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の比較の連言の含意には、検査する証明書を渡す。探索は `NonEmptyListEntryExamples` と同じく、二つの事実の
結合・枝の末尾の三つの事実の結合・登録済みの補題 measureNonnegative の葉（List の長さの非負）である。 -/

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else do
      let sum ← linearCombination keys.length facts [(i, 1), (j, 1)]
      if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
        some (.derive (.combine [(i, 1), (j, 1)] sum) (.closeLinear facts.length))
      else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def tripleConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) => facts.zipIdx.findSome? fun (_, k) => do
    let sum ← linearCombination keys.length facts [(i, 1), (j, 1), (k, 1)]
    if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
      some (.derive (.combine [(i, 1), (j, 1), (k, 1)] sum) (.closeLinear facts.length))
    else none

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match linearConflict keys facts with
    | some proof => some proof
    | none => match todo with
      | [] => tripleConflict keys facts
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

private def nonnegativeLeaves (keys : KeyTable) : List PreparedLeaf :=
  keys.filterMap fun t => match t with
    | .measure .listLength u => some ⟨.le (.integer 0) (.measure .listLength u), .measureNonnegative, [u], []⟩
    | _ => none

private def refuteWith (premise goal : Pred) (leaves : List PreparedLeaf) : Option Certificate := do
  let keys := premise.linearKeys ++ goal.linearKeys ++ leaves.flatMap (·.predicate.linearKeys)
  let nnf ← normalize keys (.and premise (.not goal)) false
  let extra ← leaves.mapM fun l => normalize keys l.predicate false
  let proof ← proofSearch keys (nnfWeight nnf + 1 + (extra.map nnfWeight).sum) (extra.reverse ++ [nnf]) []
  pure (.refute (leaves.foldr (fun l rest => .builtin l rest) proof))

private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate :=
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let checked (c : Certificate) : Option Certificate :=
    if c.check [] .empty [] query.premises query.goal then some c else none
  match (refuteWith premise query.goal []).bind checked with
  | some c => some c
  | none => (refuteWith premise query.goal
      (nonnegativeLeaves (premise.linearKeys ++ query.goal.linearKeys))).bind checked

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 同じ位置の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)
  { q with logicCertificates := fun path _ =>
      let here := queries.filter (·.path == path)
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

private def entry (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (certifiedInput defs) accept (source defs)

/-- 実入口が受理する。 -/
private def accepted (defs : List (String × Def)) : Bool := (entry defs).toBool

/-- 実入口が型付けの誤りで断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def rejected (defs : List (String × Def)) : Bool :=
  match entry defs with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`NonEmptyListEntryExamples` と同じ形）。 -/
elab "list_relation_entry% " label:str "(" e:term ")" : term => do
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

-- StandardListLengthRelations.prependSignature（p263）・PublicNames.publicKey・StandardSafe.publicHeadTel（b031）:
-- len(r) = len(rest) + 1 から 0 < len(r)。
#guard list_relation_entry% "(a) prepend の結果を NonEmptyList.head へ渡す受理"
  (accepted [("use", prependHeadDef)])
#guard list_relation_entry% "(a 束縛) prepend の結果の束縛を head へ渡す受理"
  (accepted [("use", prependBoundDef)])
-- 対照: 長さの非負の葉を加えても、prepend へ渡した rest は非空にならない。
#guard list_relation_entry% "(a 対照) prepend の入力 rest の拒否"
  (rejected [("use", prependRestDef)])
-- StandardListLengthRelations.reverseSignature（p265）: len(r) = len(xs)。
#guard list_relation_entry% "(b) reverse の長さの等号の受理" (accepted [("same", reverseDef false)])
#guard list_relation_entry% "(b 対照) reverse の長さが1多いという主張の拒否" (rejected [("same", reverseDef true)])
-- StandardListLengthRelations.concatenateSignature（p256）: len(r) = len(xs) + len(ys)。
#guard list_relation_entry% "(c) concatenate の長さの和の受理" (accepted [("joined", concatenateDef false)])
#guard list_relation_entry% "(c 対照) concatenate の長さが和より1多いという主張の拒否"
  (rejected [("joined", concatenateDef true)])
-- StandardListLengthRelations.isEmptySignature（p261）: r = true ⇔ len(xs) = 0。
#guard list_relation_entry% "(d) 長さ0の列の isEmpty が真である受理" (accepted [("empty", isEmptyDef false true)])
#guard list_relation_entry% "(d 否定) 非空の列の isEmpty が真でない受理" (accepted [("empty", isEmptyNotTrueDef)])
-- 受理の境界: 核の葉 booleanApart は「r = true と r = false の両方は成り立たない」だけを与え、真偽の網羅
-- （r = true か r = false）の葉は無い。このため not (r = true) から r = false を導けず、同じ入力で結果の篩を
-- r = false と書いた形は今の実入口が断る。処理系はこの形を受理して Lean の受理の範囲を越えてはならない。
#guard list_relation_entry% "(d 境界) 非空の列の isEmpty を r = false と書いた形の拒否"
  (rejected [("empty", isEmptyDef true false)])
#guard list_relation_entry% "(d 対照) 非空の列の isEmpty が真という主張の拒否" (rejected [("empty", isEmptyDef true true)])
#guard list_relation_entry% "(d 対照2) 長さ0の列の isEmpty が偽という主張の拒否" (rejected [("empty", isEmptyDef false false)])
-- 逆変の位置（共通の指示4）: callback の引数の篩が先行する xs のスロットを参照する。
#guard list_relation_entry% "(e) reverse の結果を同じ長さを要求する callback へ渡す受理"
  (accepted [("consume", consumerDef false)])
#guard list_relation_entry% "(e 対照) 1多い長さを要求する callback への拒否"
  (rejected [("consume", consumerDef true)])
#guard list_relation_entry% "(f) prepend の結果を非空を要求する callback へ渡す受理"
  (accepted [("consume", nonemptyConsumerDef false)])
#guard list_relation_entry% "(f 対照) 篩の無い xs を非空を要求する callback へ渡す拒否"
  (rejected [("consume", nonemptyConsumerDef true)])

#print axioms isEmpty_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms rejected

end
end Benitoite.Release.Refinement.Surface.ListLengthRelationEntryExamples
