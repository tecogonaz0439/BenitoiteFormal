import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # リストのリテラルの長さと、精密な append・tail の結果を実入口で確認する

リストのリテラル `[e1, …, en]` を篩付きの List の位置へ置くと、要素を書いた順に束縛し、束縛した変数の列の
リストの値の項で篩を開いた述語を求める（`CheckInfer` の `.list` の `exprAs`、規則 `E_ListRefined`。
設計書 01-12「Lists, lambdas, conditionals, and match」）。開いた述語は束縛の変数をスロットに持つので閉じた評価では
閉じない。その長さの義務は、登録済みの補題 `listValueLength`（要素を並べたリストの値の長さはスロットの数）の
葉を含む証明書で閉じる。証明書を渡した実入口は、束縛の位置のリテラルを値の要素・値でない要素・局所の
変数の要素とも受理し、長さを越える主張を拒否する。証明書が無いとき（検査器の既定）は、束縛の位置の要素の
あるリテラルを拒否する（下の節に書く）。

呼び出しの引数の位置では、全ての要素が値であるリテラル（括弧で囲んでもよい）は、それ自体を値（`Expr.argValueOf?`
のリストの値）として束縛せずに渡し、元の値で依存列を具体化する（`E_CallDirectValues`・混在の `ArgPlan.direct`）。
引数の篩の義務はリストの値の項 `listValue` を開いた述語になり、同じ補題の葉で閉じる。値でない要素を含むリテラルは
今までどおり値でない引数として通常の型で束縛するので、長さの篩の位置へは渡せない。

後半は、精密な `List.append`（p255、`StandardHeadTail.appendSignature`）と `List.tail`（p267、`tailSignature`）
の結果を、局所の変数を挟んで使う形と、挟まずに入れ子にする形を比べる。束縛の型は処理系の交換の書き出しと
同じく、注釈の無い束縛では型検査の推論した型（全ての引数が値の呼び出しでは依存先を置き換えた精密な型、
値でない引数を持つ呼び出しでは層を落とした通常の型）を書く。
-/
namespace Benitoite.Release.Refinement.Surface.ListLiteralEntryExamples
open CheckTables
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-- 精密な `List.append`（p255）と `List.tail`（p267）の署名だけを組込みの表から引く。 -/
private theorem append_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.append" = some StandardModel.Primitive.p255.signature := rfl
private theorem tail_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.tail" = some StandardModel.Primitive.p267.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] append_lookup tail_lookup

private def unit : Ty := .base .unit
private def int : Ty := .base .integer
private def ints : Ty := .list int
private def len (t : Term) : Term := .measure .listLength t

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil
private def one : Expr := .literal (.integer ⟨1, by decide⟩)
private def two : Expr := .literal (.integer ⟨2, by decide⟩)

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-- `List[Integer]{v | List.length(v) = n}`。 -/
private def lengthIs (n : Int) : Ty := .refined ints (.eq (len (.var 0)) (.integer n))

/-- `bind a: List[Integer]{v | List.length(v) = n} <- [elems…]` の後に `()` を返す。 -/
private def literalDef (n : Int) (elems : List Expr) (names : List String := []) (params : List Ty := []) : Def :=
  definition names params unit (.bind .bind (lengthIs n) (.list int (args elems)) (.last .unit))

/-- 二つ目の引数の篩が一つ目の引数のスロットを参照する（逆変の位置。`excess` なら長さが 1 多い）。
`ys: List[Integer]{v | List.length(v) = List.length(xs) (+ 1)}`。 -/
private def sameDef (excess : Bool) : Def :=
  definition ["xs", "ys"]
    [ints, .refined ints (.eq (len (.var 0)) (if excess then .add (len (.var 1)) (.integer 1) else len (.var 1)))]
    unit (.last .unit)

private def sameCall (xs ys : Expr) : Expr :=
  .call (.funName "same" [] []) [some "xs", some "ys"] [0, 1] (args [xs, ys])

private def append (xs x : Expr) : Expr :=
  .call (.primName "List.append" [int] [] []) [some "xs", some "x"] [0, 1] (args [xs, x])
private def tail (xs : Expr) : Expr :=
  .call (.primName "List.tail" [int] [] []) [some "xs"] [0] (args [xs])

private def optionInts : Ty := .data "Option" [ints]

/-- `match t with case Option.None -> () case Option.Some(ys) -> some`。 -/
private def optionMatch (scrutinee : Expr) (some : Block) : Expr :=
  .matchE unit scrutinee
    (.cons [⟨.con none "Option.None" [], []⟩] none (.last .unit)
      (.cons [⟨.con none "Option.Some" [.var], [0]⟩] none some .nil))

/-- 局所の変数を挟む形:
```
bind a <- List.append(xs: xs, x: 1)      -- 型 List[Integer]{v | L(v) = L(xs) + 1}
bind t <- List.tail(xs: a)               -- 型 Option[List[Integer]]{r | tailPredicate(r, a)}
match t with
  case Option.None -> ()
  case Option.Some(ys) -> same(xs: xs, ys: ys)
end match
```
`precise` が偽なら、`a` と `t` の束縛の型を通常の型にする（層を持たない束縛の対照）。Some の腕の局所は
`ys` が 0、照合の対象が 1、`t` が 2、`a` が 3、`xs` が 4 である。 -/
private def localDef (precise : Bool) : Def :=
  let aTy : Ty := if precise then .refined ints (StandardHeadTail.appendPredicate (.var 0) (.var 1)) else ints
  let tTy : Ty := if precise then .refined optionInts (StandardHeadTail.tailPredicate (.var 0) (.var 1))
    else optionInts
  definition ["xs"] [ints] unit
    (.bind .bind aTy (append (.local 0) one)
      (.bind .bind tTy (tail (.local 0))
        (.last (optionMatch (.local 0) (.last (sameCall (.local 4) (.local 0)))))))

/-- 局所の変数を挟まない形 `bind t <- List.tail(xs: List.append(xs: xs, x: 1))`。外側の tail の引数は値でないので、
処理系の書き出しと同じく `t` の型は通常の `Option[List[Integer]]` である。`call` が偽なら Some の腕で
`bind zs: List[Integer] <- ys` だけを置く（拒否が呼び出しや照合そのものの失敗でないことの対照）。
Some の腕の局所は `ys` が 0、照合の対象が 1、`t` が 2、`xs` が 3 である。 -/
private def directDef (call : Bool) : Def :=
  definition ["xs"] [ints] unit
    (.bind .bind optionInts (tail (append (.local 0) one))
      (.last (optionMatch (.local 0)
        (if call then .last (sameCall (.local 3) (.local 0))
         else .bind .bind ints (.local 0) (.last .unit)))))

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
  -- appendSignature・tailSignature の許容は型引数がちょうど一つであること。
  admitsDec := fun name _ ts => (name == "List.append" || name == "List.tail") && ts.length == 1
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の線形の含意には、核（`Certificate.check`）が再検査する証明書を渡す。探索は、枝の事実の二つの原子の矛盾と、
線形の事実を係数1で四つまで足して全係数0・負の上限になる組を探す。等号は二つの `≤` に正規化されるので、
係数1の和で等号の連鎖を閉じられる。核の検査を通らない候補は none のままにし、含意の義務を省かない。 -/

private def atomConflict (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i) else none

/-- 線形の事実の番号から、大きさが 2 以上 `k` 以下の部分集合（番号の昇順）を作る。 -/
private def subsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | k + 1, i :: rest => (subsets k rest).map (i :: ·) ++ subsets (k + 1) rest

private def sumConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let linear := facts.zipIdx.filterMap fun (q, i) => q.linear?.map fun _ => i
  (subsets 4 linear).findSome? fun s => do
    if s.length < 2 then none else
    let sum ← linearCombination keys.length facts (s.map (·, 1))
    if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
      some (.derive (.combine (s.map (·, 1)) sum) (.closeLinear facts.length))
    else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match atomConflict facts with
    | some proof => some proof
    | none => match todo with
      | [] => sumConflict keys facts
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

/-- 線形の鍵に現れる `List.length(listValue slots)` ごとに、登録済みの補題 `listValueLength` の葉を作る。 -/
private def literalLeaves (keys : KeyTable) : List PreparedLeaf :=
  let lists := keys.filterMap fun t => match t with
    | .measure .listLength (.listValue slots) => some slots
    | _ => none
  (lists.foldl (fun acc slots => if acc.any (· == slots) then acc else acc ++ [slots]) []).map fun slots =>
    ⟨.eq (.measure .listLength (.listValue slots)) (.integer slots.length), .listValueLength, [.listValue slots], []⟩

/-- 反駁を探す。`leaves` の葉は `Refutation.builtin` で枝の先頭へ加え、核が葉を再検査する。
鍵の表は核と同じく、前提・目標・葉の述語の鍵の順に並べる。 -/
private def refuteWith (query : CheckSubtyping.LogicQuery) (leaves : List PreparedLeaf) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys ++ leaves.flatMap (·.predicate.linearKeys)
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let todo ← (leaves.reverse.mapM fun l => normalize keys l.predicate false).map (· ++ [nnf])
  let proof ← proofSearch keys (todo.foldl (fun n q => n + nnfWeight q) 1) todo []
  let c : Certificate := .refute (leaves.foldr Refutation.builtin proof)
  if c.check [] .empty [] query.premises query.goal then some c else none

/-- 補題の葉を使わない反駁を先に試し、閉じなければ `listValueLength` の葉を加えて試す。 -/
private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate :=
  (refuteWith query []).orElse fun _ =>
    let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
    match literalLeaves (premise.linearKeys ++ query.goal.linearKeys) with
    | [] => none
    | leaves => refuteWith query leaves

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

/-- 証明書を渡さない（`logicCertificates` が空で、検査器の既定の候補だけを使う）実入口。 -/
private def plainEntry (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (input defs) accept (source defs)

/-- 実入口が受理する。 -/
private def accepted (defs : List (String × Def)) : Bool := (entry defs).toBool

/-- 実入口が型付けの誤りで断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def rejected (defs : List (String × Def)) : Bool :=
  match entry defs with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`ListLengthEntryExamples` と同じ形）。 -/
elab "list_literal_entry% " "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. => return e
  | .step value .. => return value

/-- 実入口が型付けの誤りで断り、その種類が `rejected` で、位置が `path` である。 -/
private def rejectedAt (defs : List (String × Def)) (path : List Nat) : Bool :=
  match entry defs with
  | .error (.typing e) => e.kind == .rejected && e.path == path
  | _ => false

/-- 証明書を渡さない実入口が、位置 `path` で型付けの拒否（rejected）を返す。 -/
private def plainRejectedAt (defs : List (String × Def)) (path : List Nat) : Bool :=
  match plainEntry defs with
  | .error (.typing e) => e.kind == .rejected && e.path == path
  | _ => false

/-! ## リストのリテラル（規則 `E_ListRefined` の局所確認）

`E_ListRefined` の含意の義務の目標は、要素を束縛した変数をスロットに持つ
`List.length(listValue [some (var 1), some (var 0)]) = 2` であり、前提は要素の事実（`var 1 = 1`・`var 0 = 2` と
整数の範囲）だけである。`logicProof` の既定は閉じた葉（`Pred.closedTrue`）を使うが、`Pred.evalClosed` は
`WF 0` を前提にするので、自由な変数を含む目標は評価不能（none）になる。登録済みの補題 `listValueLength` は、
要素の値によらず `List.length(listValue slots) = slots.length` を出す（`BuiltinSchema.candidates`、健全性は
`BuiltinSchema.listValueLength_sound_at`）。その葉を `Refutation.builtin` で加えた証明書を渡すと、実入口は
要素のあるリテラルを受理し、長さを越える主張を拒否する。証明書を渡さない既定は今も拒否する。
空のリテラル `[]` の目標は閉じているので、証明書なしでも受理する。 -/

/-- `[1, 2]` の `E_ListRefined` の義務の目標（推論が `[0,0,1,0]` に出す問い合わせの目標）。 -/
private def literalGoal : Pred := .eq (len (.listValue [some (.var 1), some (.var 0)])) (.integer 2)

-- 推論の問い合わせ: `[0,0,1,0]` の目標が literalGoal である（要素の束縛の後のリストの値の項で開いた篩）。
#guard list_literal_entry% (let defs := [("use", literalDef 2 [one, two])]; let q := input defs;
  ((defs.zipIdx.flatMap fun ((_, d), i) => bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel)
    d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap (·.query)).any
      fun x => x.path == [0, 0, 1, 0] && predEq x.goal literalGoal)
-- 閉じた評価は WF 0 を満たさないので none である。
#guard list_literal_entry% (literalGoal.evalClosed.isNone)
-- 観測の上では、スロットが観測できなくても長さは 2 に決まる（義務そのものは成り立つ）。
#guard list_literal_entry% (match (len (.listValue [some (.var 1), some (.var 0)])).observe (fun _ => none) with
  | some (.integer 2) => true
  | _ => false)

-- 補題の葉: 目標そのものが listValueLength の候補であり、核の再検査を通る。
#guard list_literal_entry% ((Certificate.leaf ⟨literalGoal, .listValueLength,
  [.listValue [some (.var 1), some (.var 0)]], []⟩).check [] .empty [] [] literalGoal)
-- 長さ 3 の主張は同じ葉で閉じない。
#guard list_literal_entry% (!(Certificate.leaf ⟨.eq (len (.listValue [some (.var 1), some (.var 0)])) (.integer 3),
  .listValueLength, [.listValue [some (.var 1), some (.var 0)]], []⟩).check [] .empty [] []
    (.eq (len (.listValue [some (.var 1), some (.var 0)])) (.integer 3)))

-- E_ListRefined: `bind a: List[Integer]{v | List.length(v) = 2} <- [1, 2]` を受理する。
#guard list_literal_entry% (accepted [("use", literalDef 2 [one, two])])
-- 長さ 3 の主張は、リテラルの束縛の位置 `[0,0,1]` で型付けの拒否（rejected）になる。
#guard list_literal_entry% (rejectedAt [("use", literalDef 3 [one, two])] [0, 0, 1])
-- 値でない要素 `[1, block 2 end block]` も要素として束縛され、長さは要素の値によらないので、2 を受理し 3 を拒否する。
#guard list_literal_entry% (accepted [("use", literalDef 2 [one, .block (.last two)])])
#guard list_literal_entry% (rejectedAt [("use", literalDef 3 [one, .block (.last two)])] [0, 0, 1])
-- 要素が局所の変数 `[x, x]`（値の要素）でも同じである。
#guard list_literal_entry% (accepted [("use", literalDef 2 [.local 0, .local 0] ["x"] [int])])
#guard list_literal_entry% (rejectedAt [("use", literalDef 3 [.local 0, .local 0] ["x"] [int])] [0, 0, 1])
-- 空のリテラル `[]` の目標 `List.length(listValue []) = 0` は閉じているので受理し、1 は拒否する。
#guard list_literal_entry% (accepted [("use", literalDef 0 [])])
#guard list_literal_entry% (rejectedAt [("use", literalDef 1 [])] [0, 0, 1])
-- 証明書を渡さない既定は、要素のあるリテラルを今も同じ位置で拒否する（検査器の既定の候補は変えていない）。
-- 空のリテラルは証明書なしでも受理する。
#guard list_literal_entry% (plainRejectedAt [("use", literalDef 2 [one, two])] [0, 0, 1])
#guard list_literal_entry% ((plainEntry [("use", literalDef 0 [])]).toBool)

/-- 逆変の位置: `same(xs: xs, ys: <リテラル>)`。`xs` は `List[Integer]{v | List.length(v) = n}` で受け、局所の
`names`・`params` を後ろに足せる（局所の番号は最後の引数が 0）。引数の篩 `L(ys) = L(xs) (+1)` は先行する引数の
スロットを参照する。 -/
private def literalArgumentWith (n : Int) (literal : Expr) (names : List String := []) (params : List Ty := []) : Def :=
  definition ("xs" :: names) (lengthIs n :: params) unit
    (.last (sameCall (.local names.length) literal))

/-- `same(xs: xs, ys: [1, 2])`。 -/
private def literalArgumentDef (n : Int) : Def :=
  literalArgumentWith n (.list int (args [one, two]))

/-- 全ての要素が値のリテラルは、引数の位置で値 `.list [1, 2]` として渡す。 -/
private def literalTerm : Term := .listValue [some (.integer 1), some (.integer 2)]

#guard list_literal_entry% (match (Expr.list int (args [one, two])).argValueOf?.bind Val.toTerm? with
  | some t => termEq t literalTerm | none => false)
-- 括弧で囲んでも同じ値であり、値でない要素を含むリテラルは値でない。束縛と篩の導入の位置の `valueOf?` は
-- リテラルを値としない（`E_ListRefined` で要素を束縛する）。
#guard list_literal_entry% (match (Expr.paren (.list int (args [one, two]))).argValueOf?.bind Val.toTerm? with
  | some t => termEq t literalTerm | none => false)
#guard list_literal_entry% ((Expr.list int (args [one, .block (.last two)])).argValueOf?.isNone)
#guard list_literal_entry% ((Expr.list int (args [one, two])).valueOf?.isNone)

-- 引数の位置のリテラル（リテラルを値として読む前は、値でない引数として通常の型で束縛し、`[0,1,1]` で拒否していた）:
-- 全値の呼び出しとして元の値で依存列を具体化し、義務 `L(listValue [1, 2]) = L(xs)` を xs の篩 `L(xs) = 2` と
-- 補題の葉 `L(listValue [1, 2]) = 2` で閉じる。
#guard list_literal_entry% (accepted [("same", sameDef false), ("use", literalArgumentDef 2)])
-- 括弧で囲んだリテラルも同じ値として受理する。
#guard list_literal_entry% (accepted [("same", sameDef false),
  ("use", literalArgumentWith 2 (.paren (.list int (args [one, two]))))])
-- 局所の変数の要素 `[x, x]`（局所は `x` が 0、`xs` が 1）も値として渡し、受理する。
#guard list_literal_entry% (accepted [("same", sameDef false),
  ("use", literalArgumentWith 2 (.list int (args [.local 0, .local 0])) ["x"] [int])])
-- 対照: L(xs) = 3、及び長さを 1 越える篩（L(ys) = L(xs) + 1）は拒否する。
#guard list_literal_entry% (rejected [("same", sameDef false), ("use", literalArgumentDef 3)])
#guard list_literal_entry% (rejected [("same", sameDef true), ("use", literalArgumentDef 2)])
#guard list_literal_entry% (rejected [("same", sameDef false),
  ("use", literalArgumentWith 3 (.list int (args [.local 0, .local 0])) ["x"] [int])])
-- 長さ3のリテラルは L(xs) = 2 の篩に合わない。
#guard list_literal_entry% (rejected [("same", sameDef false),
  ("use", literalArgumentWith 2 (.list int (args [one, two, one])))])
-- 値でない要素を含むリテラル `[1, block 2 end block]` は今までどおり値でない引数として通常の
-- `List[Integer]` で束縛するので、長さの事実が無く `[0,1,1]` で拒否する（束縛の位置では受理する）。
#guard list_literal_entry% (rejectedAt [("same", sameDef false),
  ("use", literalArgumentWith 2 (.list int (args [one, .block (.last two)])))] [0, 1, 1])
-- 証明書を渡さない既定では、補題の葉が無いので引数の位置のリテラルも拒否する。
#guard list_literal_entry% (plainRejectedAt [("same", sameDef false), ("use", literalArgumentDef 2)] [0, 1, 1])

/-- 一つの引数の篩が長さを固定する `takes(xs: List[Integer]{v | List.length(v) = 2})`。 -/
private def takesDef : Def := definition ["xs"] [lengthIs 2] unit (.last .unit)

/-- `takes(xs: <リテラル>)` を返す本体。 -/
private def takesCallDef (literal : Expr) : Def :=
  definition [] [] unit (.last (.call (.funName "takes" [] []) [some "xs"] [0] (args [literal])))

#guard list_literal_entry% (accepted [("takes", takesDef), ("use", takesCallDef (.list int (args [one, two])))])
#guard list_literal_entry% (rejected [("takes", takesDef), ("use", takesCallDef (.list int (args [one, two, one])))])
#guard list_literal_entry% (rejected [("takes", takesDef), ("use", takesCallDef (.list int (args [one])))])

/-- 総称の組込みへのリテラル: `bind a: <型> <- List.append(xs: [1, 2], x: 1)`（p255、全値の呼び出し）。 -/
private def appendLiteralDef (ty : Ty) : Def :=
  definition [] [] unit (.bind .bind ty (append (.list int (args [one, two])) one) (.last .unit))

-- 期待の型 `List[T]` を型引数で具体化した位置でもリテラルの値を検査し、通常の List の束縛を受理する。
#guard list_literal_entry% (accepted [("use", appendLiteralDef ints)])
-- 精密な行の結果 `L(r) = L(listValue [1, 2]) + 1` と補題の葉で長さ3を受理し、長さ4を拒否する。
#guard list_literal_entry% (accepted [("use", appendLiteralDef (lengthIs 3))])
#guard list_literal_entry% (rejected [("use", appendLiteralDef (lengthIs 4))])

/-- 局所の変数を挟む形: `bind ys: List[Integer]{v | List.length(v) = 2} <- [1, 2]` の後に `same(xs: xs, ys: ys)`。
リテラルの束縛は `E_ListRefined` と補題の葉で閉じ、`ys` の篩が引数の位置（逆変の位置）の義務を閉じる。
局所は `ys` が 0、`xs` が 1 である。 -/
private def literalLocalArgumentDef (n : Int) : Def :=
  definition ["xs"] [lengthIs n] unit
    (.bind .bind (lengthIs 2) (.list int (args [one, two])) (.last (sameCall (.local 1) (.local 0))))

#guard list_literal_entry% (accepted [("same", sameDef false), ("use", literalLocalArgumentDef 2)])
-- 対照: L(xs) = 3 と、長さを 1 越える篩は拒否する。
#guard list_literal_entry% (rejected [("same", sameDef false), ("use", literalLocalArgumentDef 3)])
#guard list_literal_entry% (rejected [("same", sameDef true), ("use", literalLocalArgumentDef 2)])
-- 対照: 篩の無い引数へは同じリテラルを渡せる（拒否は呼び出しの形によらない）。
#guard list_literal_entry% (accepted [("same", definition ["xs", "ys"] [ints, ints] unit (.last .unit)),
  ("use", literalArgumentDef 2)])

/-! ## 精密な append と tail の結果（取りまとめの追加の確かめ） -/

-- 局所の変数を挟む形: appendSignature（p255）と tailSignature（p267）の値の引数の置き換えを二度使い、
-- Some の欄の長さ L(ys) = L(a) - 1 = L(xs) を same の引数の篩（逆変の位置）へ渡す。
#guard list_literal_entry% (accepted [("same", sameDef false), ("use", localDef true)])
-- 長さを越える主張（L(ys) = L(xs) + 1）の拒否。
#guard list_literal_entry% (rejected [("same", sameDef true), ("use", localDef true)])
-- 束縛の型を通常の型にすると a と xs の関係が無いので拒否する（関係は束縛の型を通る）。
#guard list_literal_entry% (rejected [("same", sameDef false), ("use", localDef false)])
-- 局所の変数を挟まない形: 外側の tail の引数は値でないので、t の型は通常の Option[List[Integer]] であり、
-- Some の欄と xs の関係は無い（closeCallResult の層の除去）。
#guard list_literal_entry% (rejected [("same", sameDef false), ("use", directDef true)])
-- 対照: 同じ入力で Some の腕の束縛を通常の List にすると受理する。
#guard list_literal_entry% (accepted [("same", sameDef false), ("use", directDef false)])


/-! ## 括弧で囲んだ頭の呼び出しのリストのリテラル

`directCallee`（`Surface/Desugar.lean`）は裸の名前だけを直接の頭にし、括弧で囲んだ頭 `.paren f` には `none` を返す。
`CheckInfer` の `.call` の `| none =>` の枝（間接の呼び出し、規則 `E_Call`）は、引数を期待の型なしに
`inferExprsFuel .related` で推論し、値の関係を `bindValue` → `bindingAt?`（`CheckValueBinding`）で付ける。
`bindingAt?` は `Expr.valueOf?` を使い、`valueOf?` はリストのリテラルを値にしない（`argValueOf?` だけが値にする）。
リテラルの推論の型は長さの篩の無い `List[Integer]`（`E_List`）なので、後続の引数の `List.length(xs)` を読む義務は
スロットの長さを知らずに閉じない。ここでは処理系が受理した三つの形（q01・q09・q11。q11 は逆変の位置）を、
証明書なしの入力と、上の探索（補題 `listValueLength` の葉と線形の結合）が見つけた核を通る証明書を載せた入力の
両方で実入口に渡し、断ることを確かめる。対照は裸の頭の同じ呼び出しと、スカラーの値の引数である。

`List.at` の宣言は `SafeGetEntryExamples` と同じく、公開名の表の合成側（`Internal.safeGet`）の標準の行を引く。 -/

/-- 安全な入口は公開名の表の合成側、衝突18名は精密側の本体（`publicTarget`）、他は同名の行を引く。 -/
private def standardKey (name : String) : String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some { composed := some key, .. } => key
  | _ => FunctionNames.publicTarget name

private def standardDecl (name : String) : Option FunDecl := do
  let d ← (StandardModel.program []).defs (standardKey name)
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

/-- `input` の宣言表に、利用者の定義に無い名前の標準の宣言（`List.at` など）を足す。 -/
private def stdInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  { q with D := { q.D with funs := fun name => (q.D.funs name).or (standardDecl name) } }

/-- 推論が求めた論理の問い合わせ（証明書を渡さない推論の案内から集める）。 -/
private def stdQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  let q := stdInput defs
  (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)

/-- `certifiedInput` と同じく、同じ位置の全ての問い合わせで核の検査を通る証明書だけを渡す。 -/
private def stdCertifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := stdInput defs
  let queries := stdQueries defs
  { q with logicCertificates := fun path _ =>
      let here := queries.filter (·.path == path)
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

/-- `certified` が真なら証明書を載せた入力、偽なら証明書を渡さない入力で実入口を呼ぶ。 -/
private def stdEntry (certified : Bool) (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (if certified then stdCertifiedInput defs else stdInput defs) accept (source defs)

private def stdAccepted (certified : Bool) (defs : List (String × Def)) : Bool := (stdEntry certified defs).toBool

/-- 実入口が型付けの誤りで断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def stdRejected (certified : Bool) (defs : List (String × Def)) : Bool :=
  match stdEntry certified defs with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

/-- 実入口の判断の要約（受理、または拒否の位置と理由）。 -/
private def stdOutcome (certified : Bool) (defs : List (String × Def)) : String × List Nat × String :=
  match stdEntry certified defs with
  | .ok _ => ("accepted", [], "")
  | .error (.typing e) => (if e.kind == .rejected then "rejected" else "unknown", e.path, e.reason)
  | .error (.cover _ _) => ("cover", [], "")

/-- 核を通る証明書が見つからなかった問い合わせの位置・前提・目標。 -/
private def unclosedQueries (defs : List (String × Def)) : List (List Nat × List Pred × Pred) :=
  ((stdQueries defs).filter fun query => (queryCertificate query).isNone).map
    fun query => (query.path, query.premises, query.goal)

elab "#list_literal_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

private def three : Expr := .literal (.integer ⟨3, by decide⟩)
private def atHead : Expr := .funName "List.at" [int] []

/-- q01 の形 `function use() -> Unit`、`bind y <- head(xs: [1, 2], i: i)`、`()`。注釈の無い束縛の型は
`List.at` の結果の型 `Integer`（`safeGet` の結果は篩を持たない）。 -/
private def atLiteralDef (head i : Expr) : Def :=
  definition [] [] unit
    (.bind .bind int (.call head [some "xs", some "i"] [0, 1] (args [.list int (args [one, two]), i])) (.last .unit))

/-- q09 の `function need(xs: List[Integer], k: Integer{v | v = List.length(xs)}) -> Unit`（`.var 1` は xs）。 -/
private def needLengthDef : Def :=
  definition ["xs", "k"] [ints, .refined int (.eq (.var 0) (len (.var 1)))] unit (.last .unit)

/-- q09 の形 `head(xs: [1, 2, 3], k: 3)`。 -/
private def needLengthCallDef (head : Expr) : Def :=
  definition [] [] unit
    (.last (.call head [some "xs", some "k"] [0, 1] (args [.list int (args [one, two, three]), three])))

/-- q11 の `function need(xs: List[Integer], g: function(x: Integer{v | v < List.length(xs)}) -> Unit) -> Unit`。
関数型の引数の篩の `.var 0` は v、`.var 1` は xs（逆変の位置でスロットを参照する篩）。 -/
private def needFnDef : Def :=
  definition ["xs", "g"] [ints, .fn ["x"] [.refined int (.lt (.var 0) (len (.var 1)))] unit Eff.empty] unit (.last .unit)

/-- q11 の `function h(x: Integer{v | v < 3}) -> Unit`。 -/
private def hDef : Def := definition ["x"] [.refined int (.lt (.var 0) (.integer 3))] unit (.last .unit)

/-- q11 の形 `head(xs: [1, 2, 3], g: h)`。 -/
private def needFnCallDef (head : Expr) : Def :=
  definition [] [] unit
    (.last (.call head [some "xs", some "g"] [0, 1] (args [.list int (args [one, two, three]), .funName "h" [] []])))

/-- 対照のスカラー `function need(n: Integer, x: Integer{v | v < n}) -> Unit`（`.var 1` は n）。 -/
private def needScalarDef : Def :=
  definition ["n", "x"] [int, .refined int (.lt (.var 0) (.var 1))] unit (.last .unit)

/-- 対照の形 `head(n: 2, x: 1)`。 -/
private def needScalarCallDef (head : Expr) : Def :=
  definition [] [] unit (.last (.call head [some "n", some "x"] [0, 1] (args [two, one])))

private def q01 (head : Expr) (i : Expr := one) : List (String × Def) := [("use", atLiteralDef head i)]
private def q09 (head : Expr) : List (String × Def) := [("need", needLengthDef), ("use", needLengthCallDef head)]
private def q11 (head : Expr) : List (String × Def) :=
  [("need", needFnDef), ("h", hDef), ("use", needFnCallDef head)]
private def scalar (head : Expr) : List (String × Def) := [("need", needScalarDef), ("use", needScalarCallDef head)]

private def needHead : Expr := .funName "need" [] []

-- (表) List.at の宣言表の行がある。
#guard list_literal_entry% ((standardDecl "List.at").isSome)

-- 対照（裸の頭）: `List.at(xs: [1, 2], i: 1)` は全値の呼び出し（E_CallDirectValues、`argValueOf?`）で、
-- 添字の義務 `0 <= 1 and 1 < L(listValue [1, 2])` は、要素が定数なので閉じた述語であり、証明書なしでも
-- 閉じた評価（`Pred.closedTrue`）で受理する。`i: 2` は証明書があっても断る。
#guard list_literal_entry% (stdAccepted true (q01 atHead))
#guard list_literal_entry% (stdAccepted false (q01 atHead))
#guard list_literal_entry% (stdRejected true (q01 atHead two))
-- q01 `(List.at)(xs: [1, 2], i: 1)`: 証明書の有無によらず断る（処理系は受理）。
#guard list_literal_entry% (stdRejected false (q01 (.paren atHead)))
#guard list_literal_entry% (stdRejected true (q01 (.paren atHead)))
#list_literal_result "括弧で囲んだ List.at とリストの長さ 証明書なし" (stdOutcome false (q01 (.paren atHead)))
#list_literal_result "括弧で囲んだ List.at とリストの長さ 証明書あり" (stdOutcome true (q01 (.paren atHead)))
#list_literal_result "括弧で囲んだ List.at とリストの長さ 閉じない問い合わせ" (unclosedQueries (q01 (.paren atHead)))

-- 対照（裸の頭）: `need(xs: [1, 2, 3], k: 3)` は証明書を載せると受理する。
#guard list_literal_entry% (stdAccepted true (q09 needHead))
-- q09 `(need)(xs: [1, 2, 3], k: 3)`: 証明書の有無によらず断る（処理系は受理）。
#guard list_literal_entry% (stdRejected false (q09 (.paren needHead)))
#guard list_literal_entry% (stdRejected true (q09 (.paren needHead)))
#list_literal_result "括弧で囲んだ頭と長さに等しい引数 証明書なし" (stdOutcome false (q09 (.paren needHead)))
#list_literal_result "括弧で囲んだ頭と長さに等しい引数 証明書あり" (stdOutcome true (q09 (.paren needHead)))
#list_literal_result "括弧で囲んだ頭と長さに等しい引数 閉じない問い合わせ" (unclosedQueries (q09 (.paren needHead)))

-- 対照（裸の頭）: `need(xs: [1, 2, 3], g: h)` は値の xs と値でない g の混在の呼び出し（E_CallDirect）で、
-- 逆変の位置の `{v | v < L(listValue [1, 2, 3])} ⊆ {v | v < 3}` を補題の葉で閉じて受理する。
#guard list_literal_entry% (stdAccepted true (q11 needHead))
-- q11 `(need)(xs: [1, 2, 3], g: h)`（逆変の位置）: 証明書の有無によらず断る（処理系は受理）。
#guard list_literal_entry% (stdRejected false (q11 (.paren needHead)))
#guard list_literal_entry% (stdRejected true (q11 (.paren needHead)))
#list_literal_result "括弧で囲んだ頭と関数引数の反変な位置 証明書なし" (stdOutcome false (q11 (.paren needHead)))
#list_literal_result "括弧で囲んだ頭と関数引数の反変な位置 証明書あり" (stdOutcome true (q11 (.paren needHead)))
#list_literal_result "括弧で囲んだ頭と関数引数の反変な位置 閉じない問い合わせ" (unclosedQueries (q11 (.paren needHead)))

-- 対照のスカラー: 裸の頭の `need(n: 2, x: 1)` は全値の呼び出しで閉じた義務 `1 < 2` になり、証明書なしで受理する。
-- 括弧の頭の `(need)(n: 2, x: 1)` は `bindingAt?` がスカラーの値に関係を付けるので、証明書を載せると受理する。
#guard list_literal_entry% (stdAccepted false (scalar needHead))
#guard list_literal_entry% (stdAccepted true (scalar (.paren needHead)))
#list_literal_result "スカラー（括弧の頭） 証明書なし" (stdOutcome false (scalar (.paren needHead)))


#print axioms append_lookup
#print axioms tail_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms rejected
#print axioms stdCertifiedInput
#print axioms stdAccepted
#print axioms stdRejected

end
end Benitoite.Release.Refinement.Surface.ListLiteralEntryExamples
