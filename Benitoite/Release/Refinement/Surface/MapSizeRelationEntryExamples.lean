import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # Map の大きさ・設定・削除・鍵と値の列の精密な行を使う実入口の局所確認

合成表の p276・p275・p274・p273・p278 は、結果の型に入力の Map の大きさとの関係を持つ
（`StandardMapSizeRelations.sizeSignature`・`setSignature`・`removeSignature`・`keysSignature`・`valuesSignature`）。
ここでは、その関係を使う小さなプログラムを実入口 `CheckAccept.checkProgramAccepted` が受理し、関係を越える主張を
型検査の `rejected` で断ることを示す。入力は表層の構文で書ける形（`=`・`<`・`<=`・`+`・`-`・`and`・`or`）に限り、
処理系の `refinement_domains` の行と同じ形にする（設計書 07-04「Correspondence with 01-12」）。`Map.size(m) - 1` は処理系の
篩の写しと同じく `M(m) + (-1)` と書く。実引数は全て局所の名前であり、括弧を付けない。

公開名 `NonEmptyList.head` の呼び方・宣言表・論理の証明書の探索は `ListLengthRelationEntryExamples` と同じである。
証明書は核（`Certificate.check`）が再検査したものだけを渡し、検査を通らない候補は none のままにする。
-/
namespace Benitoite.Release.Refinement.Surface.MapSizeRelationEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-- 精密な五つの署名（p276・p275・p274・p273・p278）だけを組込みの表から引く。 -/
private theorem size_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Map.size" = some StandardModel.Primitive.p276.signature := rfl
private theorem set_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Map.set" = some StandardModel.Primitive.p275.signature := rfl
private theorem remove_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Map.remove" = some StandardModel.Primitive.p274.signature := rfl
private theorem keys_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Map.keys" = some StandardModel.Primitive.p273.signature := rfl
private theorem values_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Map.values" = some StandardModel.Primitive.p278.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] size_lookup set_lookup remove_lookup keys_lookup values_lookup

private def int : Ty := .base .integer
private def ints : Ty := .list int
private def intMap : Ty := .map int int
private def len (t : Term) : Term := .measure .listLength t
private def msize (t : Term) : Term := .measure .mapSize t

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

/-- Map の組込みは型引数 `[Integer, Integer]`（鍵・値）で呼ぶ。 -/
private def prim (name : String) (labels : List String) (es : List Expr) : Expr :=
  .call (.primName name [int, int] [] []) (labels.map some) (List.range es.length) (args es)

private def head (e : Expr) : Expr := call "NonEmptyList.head" [int] [] ["value"] [e]
private def size (m : Expr) : Expr := prim "Map.size" ["m"] [m]
private def set (m k x : Expr) : Expr := prim "Map.set" ["m", "k", "value"] [m, k, x]
private def remove (m k : Expr) : Expr := prim "Map.remove" ["m", "k"] [m, k]
private def keys (m : Expr) : Expr := prim "Map.keys" ["m"] [m]
private def values (m : Expr) : Expr := prim "Map.values" ["m"] [m]

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-- `excess` が真なら、右辺に 1 を足して契約を越える主張にする。 -/
private def plusExcess (excess : Bool) (t : Term) : Term := if excess then .add t (.integer 1) else t

/-! ## 入力の定義

表層の構文で書いた形を各定義の注釈に記す。局所の番号は最後の引数が 0 であり、篩の中の `.var 0` は篩の対象、
`.var 1` 以降は後ろの引数から数える。 -/

/-- (a) `function count(m: Map[Integer, Integer]) -> Integer{r | r = Map.size(m)}`、`return Map.size(m: m)`。
対照は右辺に `+ 1` を足す。 -/
private def sizeDef (excess : Bool) : Def :=
  definition ["m"] [intMap] (.refined int (.eq (.var 0) (plusExcess excess (msize (.var 1)))))
    (.last (size (.local 0)))

/-- (b) `function ks(m: Map[Integer, Integer]) -> List[Integer]{v | List.length(v) = Map.size(m)}`、
`return Map.keys(m: m)`。(c) は同じ形で `Map.values(m: m)` を返す。対照は右辺に `+ 1` を足す。 -/
private def projectionDef (useValues excess : Bool) : Def :=
  definition ["m"] [intMap] (.refined ints (.eq (len (.var 0)) (plusExcess excess (msize (.var 1)))))
    (.last (if useValues then values (.local 0) else keys (.local 0)))

/-- `function put(m: Map[Integer, Integer], k: Integer, x: Integer) -> Map[Integer, Integer]{r | …}`、
`return Map.set(m: m, k: k, value: x)`。篩の中の `.var 3` は m である。 -/
private def setDef (claim : Pred) : Def :=
  definition ["m", "k", "x"] [intMap, int, int] (.refined intMap claim)
    (.last (set (.local 2) (.local 1) (.local 0)))

/-- `function drop(m: Map[Integer, Integer], k: Integer) -> Map[Integer, Integer]{r | …}`、
`return Map.remove(m: m, k: k)`。篩の中の `.var 2` は m である。 -/
private def removeDef (claim : Pred) : Def :=
  definition ["m", "k"] [intMap, int] (.refined intMap claim) (.last (remove (.local 1) (.local 0)))

/-- (f) `function first(m: Map[Integer, Integer]{v | 0 < Map.size(v)}) -> Integer`、
`return NonEmptyList.head(value: Map.keys(m: m))`。`plain` が真なら引数の篩を外す（対照）。 -/
private def keysHeadDef (plain : Bool) : Def :=
  definition ["m"] [if plain then intMap else .refined intMap (.lt (.integer 0) (msize (.var 0)))] int
    (.last (head (keys (.local 0))))

/-- (g) 逆変の位置: callback の引数の篩が先行する `m` のスロットを参照する。
`function consume(m: Map[Integer, Integer], f: function(value: List[Integer]{v | List.length(v) = Map.size(m)}) -> Integer)`
`-> Integer`、`return f(value: Map.values(m: m))`。対照は引数の篩の右辺に `+ 1` を足す。 -/
private def consumerDef (excess : Bool) : Def :=
  definition ["m", "f"]
    [intMap, .fn ["value"] [.refined ints (.eq (len (.var 0)) (plusExcess excess (msize (.var 1))))] int Eff.empty]
    int (.last (.call (.local 0) [some "value"] [0] (args [values (.local 1)])))

/-- (h) 逆変の位置で、設定の結果を大きさの上限を要求する callback へ渡す。
`function grow(m: Map[Integer, Integer], k: Integer, x: Integer,`
`f: function(value: Map[Integer, Integer]{v | …}) -> Integer) -> Integer`、`return f(value: Map.set(m: m, k: k, value: x))`。
callback の引数の型は `f` の前の三つの引数の文脈で読むので、その篩の中の `.var 1` が x、`.var 2` が k、
`.var 3` が m である。 -/
private def setConsumerDef (claim : Pred) : Def :=
  definition ["m", "k", "x", "f"]
    [intMap, int, int, .fn ["value"] [.refined intMap claim] int Eff.empty]
    int (.last (.call (.local 0) [some "value"] [0] (args [set (.local 3) (.local 2) (.local 1)])))

/-! ### set・remove の主張

`r` は `.var 0`。set の m は `.var 3`、remove の m は `.var 2` である。 -/

private def r : Term := .var 0

/-- `Map.size(r) = Map.size(m) or Map.size(r) = Map.size(m) + 1`（署名の述語と同じ二枝）。 -/
private def setBranches (m : Term) : Pred :=
  .or (.eq (msize r) (msize m)) (.eq (msize r) (.add (msize m) (.integer 1)))
/-- `Map.size(m) <= Map.size(r) and Map.size(r) <= Map.size(m) + 1`。 -/
private def setBounds (m : Term) : Pred :=
  .and (.le (msize m) (msize r)) (.le (msize r) (.add (msize m) (.integer 1)))
/-- `Map.size(r) = Map.size(m) + 1`（「`Map.set` の結果は常に n+1」の主張）。 -/
private def setAlwaysGrows (m : Term) : Pred := .eq (msize r) (.add (msize m) (.integer 1))
/-- `Map.size(r) = Map.size(m)`（常に n の主張）。 -/
private def setAlwaysSame (m : Term) : Pred := .eq (msize r) (msize m)
/-- `Map.size(r) <= Map.size(m)`。 -/
private def removeUpper (m : Term) : Pred := .le (msize r) (msize m)
/-- `Map.size(m) - 1 <= Map.size(r)`。 -/
private def removeLower (m : Term) : Pred := .le (.add (msize m) (.integer (-1))) (msize r)
/-- `Map.size(r) = Map.size(m) - 1`（常に n−1 の主張）。 -/
private def removeAlwaysShrinks (m : Term) : Pred := .eq (msize r) (.add (msize m) (.integer (-1)))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def mapRelationName (name : String) : Bool :=
  name == "Map.size" || name == "Map.set" || name == "Map.remove" || name == "Map.keys" || name == "Map.values"

/-- 五つの精密な署名の許容は、型引数がちょうど二つで、一つ目（鍵）が鍵の制約を満たすこと
（`StandardMapSizeRelations.API.signature`）。ここでは鍵が Integer のときだけ真とする（Integer は鍵の制約を満たす）。 -/
private def admitsMap (name : String) (ts : List Ty) : Bool :=
  match ts with
  | [.base .integer, _] => mapRelationName name
  | _ => false

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => admitsMap name ts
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
elab "map_relation_entry% " label:str "(" e:term ")" : term => do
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

-- StandardMapSizeRelations.sizeSignature（p276）: r = M(m)。
#guard map_relation_entry% "(a) size の結果が M(m) に等しい受理" (accepted [("count", sizeDef false)])
#guard map_relation_entry% "(a 対照) size の結果が M(m) より1多いという主張の拒否" (rejected [("count", sizeDef true)])
-- StandardMapSizeRelations.keysSignature（p273）: L(r) = M(m)。
#guard map_relation_entry% "(b) keys の長さが M(m) に等しい受理" (accepted [("ks", projectionDef false false)])
#guard map_relation_entry% "(b 対照) keys の長さが M(m) より1多いという主張の拒否"
  (rejected [("ks", projectionDef false true)])
-- StandardMapSizeRelations.valuesSignature（p278）: L(r) = M(m)。
#guard map_relation_entry% "(c) values の長さが M(m) に等しい受理" (accepted [("vs", projectionDef true false)])
#guard map_relation_entry% "(c 対照) values の長さが M(m) より1多いという主張の拒否"
  (rejected [("vs", projectionDef true true)])
-- StandardMapSizeRelations.setSignature（p275）: M(r) = M(m) ∨ M(r) = M(m) + 1。
#guard map_relation_entry% "(d) set の結果の大きさの二枝の受理" (accepted [("put", setDef (setBranches (.var 3)))])
#guard map_relation_entry% "(d 範囲) set の結果の大きさが n 以上 n+1 以下である受理"
  (accepted [("put", setDef (setBounds (.var 3)))])
-- 起こりやすい弱め方の対照: 同じ鍵があれば大きさは変わらないので、常に n+1 とは言えない。
#guard map_relation_entry% "(d 対照) set の結果は常に n+1 という主張の拒否"
  (rejected [("put", setDef (setAlwaysGrows (.var 3)))])
#guard map_relation_entry% "(d 対照2) set の結果は常に n という主張の拒否"
  (rejected [("put", setDef (setAlwaysSame (.var 3)))])
-- StandardMapSizeRelations.removeSignature（p274）: M(r) = M(m) ∨ M(r) = M(m) + (-1)。
#guard map_relation_entry% "(e) remove の結果の大きさが n 以下である受理" (accepted [("drop", removeDef (removeUpper (.var 2)))])
#guard map_relation_entry% "(e 下限) remove の結果の大きさが n-1 以上である受理"
  (accepted [("drop", removeDef (removeLower (.var 2)))])
#guard map_relation_entry% "(e 対照) remove の結果は常に n-1 という主張の拒否"
  (rejected [("drop", removeDef (removeAlwaysShrinks (.var 2)))])
-- keysSignature（p273）・PublicNames.publicKey・StandardSafe.publicHeadTel（b031）: L(keys) = M(m) と 0 < M(m) から
-- 0 < L(keys)。対照は m に篩が無い。
#guard map_relation_entry% "(f) 非空の Map の keys を NonEmptyList.head へ渡す受理" (accepted [("first", keysHeadDef false)])
#guard map_relation_entry% "(f 対照) 篩の無い Map の keys を head へ渡す拒否" (rejected [("first", keysHeadDef true)])
-- 逆変の位置（共通の指示4）: callback の引数の篩が先行する m のスロットを参照する。
#guard map_relation_entry% "(g) values の結果を同じ長さを要求する callback へ渡す受理"
  (accepted [("consume", consumerDef false)])
#guard map_relation_entry% "(g 対照) 1多い長さを要求する callback への拒否" (rejected [("consume", consumerDef true)])
#guard map_relation_entry% "(h) set の結果を n+1 以下を要求する callback へ渡す受理"
  (accepted [("grow", setConsumerDef (.le (msize (.var 0)) (.add (msize (.var 3)) (.integer 1))))])
#guard map_relation_entry% "(h 対照) set の結果を常に n+1 を要求する callback へ渡す拒否"
  (rejected [("grow", setConsumerDef (setAlwaysGrows (.var 3)))])

#print axioms size_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms rejected

end
end Benitoite.Release.Refinement.Surface.MapSizeRelationEntryExamples
