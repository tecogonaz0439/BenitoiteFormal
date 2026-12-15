import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # Set の大きさ・追加・削除・集合演算の精密な行を使う実入口の局所確認

合成表の p291・p284・p290・p293・p289・p286 は、結果の型に入力の Set の大きさとの関係を持つ
（`StandardSetSizeRelations.sizeSignature`・`addSignature`・`removeSignature`・`unionSignature`・
`intersectionSignature`・`differenceSignature`）。ここでは、その関係を使う小さなプログラムを実入口
`CheckAccept.checkProgramAccepted` が受理し、関係を越える主張を型検査の `rejected` で断ることを示す。入力は表層の構文で
書ける形（`=`・`<=`・`+`・`-`・`and`・`or`）に限り、処理系の `refinement_domains` の行と同じ形にする（設計書 07-04
「Correspondence with 01-12」）。`Set.size(s) - 1` は処理系の篩の写しと同じく `S(s) + (-1)` と書く。利用者が書く `p and q and r` は、
処理系の篩の写しと同じく左から積んだ `(p and q) and r` で書く。実引数は全て局所の名前か呼び出しであり、括弧を付けない。

宣言表・論理の証明書の探索は `MapSizeRelationEntryExamples`（`ListLengthRelationEntryExamples` と同じ）と同じである。
証明書は核（`Certificate.check`）が再検査したものだけを渡し、検査を通らない候補は none のままにする。
-/
namespace Benitoite.Release.Refinement.Surface.SetSizeRelationEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-- 精密な六つの署名（p291・p284・p290・p293・p289・p286）だけを組込みの表から引く。 -/
private theorem size_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Set.size" = some StandardModel.Primitive.p291.signature := rfl
private theorem add_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Set.add" = some StandardModel.Primitive.p284.signature := rfl
private theorem remove_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Set.remove" = some StandardModel.Primitive.p290.signature := rfl
private theorem union_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Set.union" = some StandardModel.Primitive.p293.signature := rfl
private theorem intersection_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Set.intersection" = some StandardModel.Primitive.p289.signature := rfl
private theorem difference_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Set.difference" = some StandardModel.Primitive.p286.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] size_lookup add_lookup remove_lookup union_lookup intersection_lookup difference_lookup

private def int : Ty := .base .integer
private def intSet : Ty := .set int
private def ssize (t : Term) : Term := .measure .setSize t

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

/-- Set の組込みは型引数 `[Integer]`（要素）で呼ぶ。 -/
private def prim (name : String) (labels : List String) (es : List Expr) : Expr :=
  .call (.primName name [int] [] []) (labels.map some) (List.range es.length) (args es)

private def size (s : Expr) : Expr := prim "Set.size" ["s"] [s]
private def add (s x : Expr) : Expr := prim "Set.add" ["s", "x"] [s, x]
private def remove (s x : Expr) : Expr := prim "Set.remove" ["s", "x"] [s, x]
private def union (a b : Expr) : Expr := prim "Set.union" ["a", "b"] [a, b]
private def intersection (a b : Expr) : Expr := prim "Set.intersection" ["a", "b"] [a, b]
private def difference (a b : Expr) : Expr := prim "Set.difference" ["a", "b"] [a, b]

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-! ## 入力の定義

表層の構文で書いた形を各定義の注釈に記す。局所の番号は最後の引数が 0 であり、篩の中の `.var 0` は篩の対象、
`.var 1` 以降は後ろの引数から数える。 -/

private def r : Term := .var 0

/-- (a) `function count(s: Set[Integer]) -> Integer{r | …}`、`return Set.size(s: s)`。篩の中の `.var 1` は s である。 -/
private def sizeDef (claim : Pred) : Def :=
  definition ["s"] [intSet] (.refined int claim) (.last (size (.local 0)))

/-- (b) `function put(s: Set[Integer], x: Integer) -> Set[Integer]{r | …}`、`return Set.add(s: s, x: x)`。
篩の中の `.var 2` は s である。 -/
private def addDef (claim : Pred) : Def :=
  definition ["s", "x"] [intSet, int] (.refined intSet claim) (.last (add (.local 1) (.local 0)))

/-- (c) `function drop(s: Set[Integer], x: Integer) -> Set[Integer]{r | …}`、`return Set.remove(s: s, x: x)`。
篩の中の `.var 2` は s である。 -/
private def removeDef (claim : Pred) : Def :=
  definition ["s", "x"] [intSet, int] (.refined intSet claim) (.last (remove (.local 1) (.local 0)))

/-- (d)〜(f) `function combine(a: Set[Integer], b: Set[Integer]) -> Set[Integer]{r | …}`、
`return Set.union(a: a, b: b)`（`Set.intersection`・`Set.difference` も同じ形）。篩の中の `.var 2` は a、`.var 1` は b である。 -/
private def algebraDef (body : Expr → Expr → Expr) (claim : Pred) : Def :=
  definition ["a", "b"] [intSet, intSet] (.refined intSet claim) (.last (body (.local 1) (.local 0)))

/-- (g) 入れ子の呼び出し: `function grown(s: Set[Integer], x: Integer) -> Integer{v | …}`、
`return Set.size(s: Set.add(s: s, x: x))`。篩の中の `.var 2` は s である。 -/
private def nestedDef (claim : Pred) : Def :=
  definition ["s", "x"] [intSet, int] (.refined int claim) (.last (size (add (.local 1) (.local 0))))

/-- (h) 逆変の位置: callback の引数の篩が先行する `a`・`b` のスロットを参照する。
`function joinTo(a: Set[Integer], b: Set[Integer], f: function(value: Set[Integer]{v | …}) -> Integer) -> Integer`、
`return f(value: Set.union(a: a, b: b))`。callback の引数の型は `f` の前の二つの引数の文脈で読むので、その篩の中の
`.var 1` が b、`.var 2` が a である。 -/
private def unionConsumerDef (claim : Pred) : Def :=
  definition ["a", "b", "f"]
    [intSet, intSet, .fn ["value"] [.refined intSet claim] int Eff.empty]
    int (.last (.call (.local 0) [some "value"] [0] (args [union (.local 2) (.local 1)])))

/-- (i) 逆変の位置で、追加の結果を大きさの上限を要求する callback へ渡す。
`function grow(s: Set[Integer], x: Integer, f: function(value: Set[Integer]{v | …}) -> Integer) -> Integer`、
`return f(value: Set.add(s: s, x: x))`。callback の引数の篩の中の `.var 1` が x、`.var 2` が s である。 -/
private def addConsumerDef (claim : Pred) : Def :=
  definition ["s", "x", "f"]
    [intSet, int, .fn ["value"] [.refined intSet claim] int Eff.empty]
    int (.last (.call (.local 0) [some "value"] [0] (args [add (.local 2) (.local 1)])))

/-! ### 主張

add・remove の s は `.var 2`、集合演算の a は `.var 2`、b は `.var 1` である。 -/

/-- `Set.size(r) = Set.size(s) or Set.size(r) = Set.size(s) + 1`（署名の述語と同じ二枝）。 -/
private def addBranches (s : Term) : Pred :=
  .or (.eq (ssize r) (ssize s)) (.eq (ssize r) (.add (ssize s) (.integer 1)))
/-- `Set.size(s) <= Set.size(r) and Set.size(r) <= Set.size(s) + 1`。 -/
private def addBounds (s : Term) : Pred :=
  .and (.le (ssize s) (ssize r)) (.le (ssize r) (.add (ssize s) (.integer 1)))
/-- `Set.size(r) = Set.size(s) + 1`（「`Set.add` の結果は常に n+1」の主張）。 -/
private def addAlwaysGrows (s : Term) : Pred := .eq (ssize r) (.add (ssize s) (.integer 1))
/-- `Set.size(r) = Set.size(s)`（常に n の主張）。 -/
private def alwaysSame (s : Term) : Pred := .eq (ssize r) (ssize s)
/-- `Set.size(r) <= Set.size(s)`。 -/
private def atMost (s : Term) : Pred := .le (ssize r) (ssize s)
/-- `Set.size(s) - 1 <= Set.size(r)`。 -/
private def removeLower (s : Term) : Pred := .le (.add (ssize s) (.integer (-1))) (ssize r)
/-- `Set.size(r) = Set.size(s) - 1`（常に n−1 の主張）。 -/
private def removeAlwaysShrinks (s : Term) : Pred := .eq (ssize r) (.add (ssize s) (.integer (-1)))

private def a : Term := .var 2
private def b : Term := .var 1

/-- `Set.size(r) <= Set.size(a) + Set.size(b)`（和の上限）。 -/
private def unionUpper : Pred := .le (ssize r) (.add (ssize a) (ssize b))
/-- `Set.size(a) <= Set.size(r) and Set.size(b) <= Set.size(r)`（両入力の大きさ以上）。 -/
private def unionLower : Pred := .and (.le (ssize a) (ssize r)) (.le (ssize b) (ssize r))
/-- `Set.size(a) <= Set.size(r) and Set.size(b) <= Set.size(r) and Set.size(r) <= Set.size(a) + Set.size(b)`。
処理系の篩の写しと同じく左から積む（`(p and q) and r`）。署名の述語（右結合）と結合の向きだけが異なる。 -/
private def unionFull : Pred :=
  .and (.and (.le (ssize a) (ssize r)) (.le (ssize b) (ssize r))) (.le (ssize r) (.add (ssize a) (ssize b)))
/-- `Set.size(r) = Set.size(a) + Set.size(b)`（「union は和に等しい」の主張）。 -/
private def unionIsSum : Pred := .eq (ssize r) (.add (ssize a) (ssize b))
/-- `Set.size(r) <= Set.size(a) and Set.size(r) <= Set.size(b)`（min(n,k) 以下）。 -/
private def intersectionBoth : Pred := .and (.le (ssize r) (ssize a)) (.le (ssize r) (ssize b))
/-- `Set.size(r) = Set.size(a)`（共通部分は左の入力に等しいという主張）。 -/
private def intersectionIsLeft : Pred := .eq (ssize r) (ssize a)
/-- `Set.size(r) <= Set.size(b)`（差集合は右の入力の大きさ以下という、`differenceSignature` にない上限の主張）。 -/
private def differenceRight : Pred := .le (ssize r) (ssize b)

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def setRelationName (name : String) : Bool :=
  name == "Set.size" || name == "Set.add" || name == "Set.remove" || name == "Set.union" ||
    name == "Set.intersection" || name == "Set.difference"

/-- 六つの精密な署名の許容は、型引数がちょうど一つで、それが鍵の制約を満たすこと
（`StandardSetSizeRelations.API.signature`）。ここでは要素が Integer のときだけ真とする（Integer は鍵の制約を満たす）。 -/
private def admitsSet (name : String) (ts : List Ty) : Bool :=
  match ts with
  | [.base .integer] => setRelationName name
  | _ => false

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => admitsSet name ts
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の比較の含意には、検査する証明書を渡す。探索は `ListLengthRelationEntryExamples` と同じく、二つの事実の
結合・枝の末尾の三つの事実の結合・登録済みの補題 measureNonnegative の葉（List の長さの非負）であり、論理和は
枝ごとに分ける。 -/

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

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`ListLengthRelationEntryExamples` と同じ形）。 -/
elab "set_relation_entry% " label:str "(" e:term ")" : term => do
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

-- StandardSetSizeRelations.sizeSignature（p291）: r = S(s)。
#guard set_relation_entry% "(a) size の結果が S(s) に等しい受理" (accepted [("count", sizeDef (.eq r (ssize (.var 1))))])
#guard set_relation_entry% "(a 対照) size の結果が S(s) より1多いという主張の拒否"
  (rejected [("count", sizeDef (.eq r (.add (ssize (.var 1)) (.integer 1))))])
-- StandardSetSizeRelations.addSignature（p284）: S(r) = S(s) ∨ S(r) = S(s) + 1。
#guard set_relation_entry% "(b) add の結果の大きさの二枝の受理" (accepted [("put", addDef (addBranches (.var 2)))])
#guard set_relation_entry% "(b 範囲) add の結果の大きさが n 以上 n+1 以下である受理"
  (accepted [("put", addDef (addBounds (.var 2)))])
-- 起こりやすい弱め方の対照: 同じ要素があれば大きさは変わらないので、常に n+1 とは言えない。
#guard set_relation_entry% "(b 対照) add の結果は常に n+1 という主張の拒否"
  (rejected [("put", addDef (addAlwaysGrows (.var 2)))])
#guard set_relation_entry% "(b 対照2) add の結果は常に n という主張の拒否"
  (rejected [("put", addDef (alwaysSame (.var 2)))])
-- StandardSetSizeRelations.removeSignature（p290）: S(r) = S(s) ∨ S(r) = S(s) + (-1)。
#guard set_relation_entry% "(c) remove の結果の大きさが n 以下である受理" (accepted [("drop", removeDef (atMost (.var 2)))])
#guard set_relation_entry% "(c 下限) remove の結果の大きさが n-1 以上である受理"
  (accepted [("drop", removeDef (removeLower (.var 2)))])
#guard set_relation_entry% "(c 対照) remove の結果は常に n-1 という主張の拒否"
  (rejected [("drop", removeDef (removeAlwaysShrinks (.var 2)))])
-- StandardSetSizeRelations.unionSignature（p293）: S(a) ≤ S(r) ∧ (S(b) ≤ S(r) ∧ S(r) ≤ S(a) + S(b))。
#guard set_relation_entry% "(d) union の結果の大きさが和以下である受理" (accepted [("join", algebraDef union unionUpper)])
#guard set_relation_entry% "(d 下限) union の結果の大きさが両入力以上である受理"
  (accepted [("join", algebraDef union unionLower)])
#guard set_relation_entry% "(d 全体) union の上下限の三つの連言（左から積む形）の受理"
  (accepted [("join", algebraDef union unionFull)])
-- 縮約があるので和に等しいとは言えない（`unionSignature` は上下限だけを持つ）。
#guard set_relation_entry% "(d 対照) union は和に等しいという主張の拒否" (rejected [("join", algebraDef union unionIsSum)])
-- StandardSetSizeRelations.intersectionSignature（p289）: S(r) ≤ S(a) ∧ S(r) ≤ S(b)。
#guard set_relation_entry% "(e) intersection の結果の大きさが両入力以下である受理"
  (accepted [("meet", algebraDef intersection intersectionBoth)])
#guard set_relation_entry% "(e 片側) intersection の結果の大きさが b 以下である受理"
  (accepted [("meet", algebraDef intersection (atMost b))])
#guard set_relation_entry% "(e 対照) intersection は a に等しいという主張の拒否"
  (rejected [("meet", algebraDef intersection intersectionIsLeft)])
-- StandardSetSizeRelations.differenceSignature（p286）: S(r) ≤ S(a)。
#guard set_relation_entry% "(f) difference の結果の大きさが a 以下である受理"
  (accepted [("minus", algebraDef difference (atMost a))])
-- `differenceSignature` にない上限: 差集合は右の入力の大きさとは関係しない。
#guard set_relation_entry% "(f 対照) difference は b 以下という主張の拒否"
  (rejected [("minus", algebraDef difference differenceRight)])
-- 入れ子の呼び出し: size(add(s, x)) は S(s) か S(s) + 1。
#guard set_relation_entry% "(g) 追加した集合の大きさが n+1 以下である受理"
  (accepted [("grown", nestedDef (.le r (.add (ssize (.var 2)) (.integer 1))))])
#guard set_relation_entry% "(g 対照) 追加した集合の大きさが n 以下という主張の拒否"
  (rejected [("grown", nestedDef (.le r (ssize (.var 2))))])
-- 逆変の位置（共通の指示4）: callback の引数の篩が先行する a・b・s のスロットを参照する。
#guard set_relation_entry% "(h) union の結果を a 以上を要求する callback へ渡す受理"
  (accepted [("joinTo", unionConsumerDef (.le (ssize a) (ssize r)))])
#guard set_relation_entry% "(h 対照) union の結果を和に等しいことを要求する callback への拒否"
  (rejected [("joinTo", unionConsumerDef unionIsSum)])
#guard set_relation_entry% "(i) add の結果を n+1 以下を要求する callback へ渡す受理"
  (accepted [("grow", addConsumerDef (.le (ssize r) (.add (ssize (.var 2)) (.integer 1))))])
#guard set_relation_entry% "(i 対照) add の結果を常に n+1 を要求する callback へ渡す拒否"
  (rejected [("grow", addConsumerDef (addAlwaysGrows (.var 2)))])

#print axioms size_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms rejected

end
end Benitoite.Release.Refinement.Surface.SetSizeRelationEntryExamples
