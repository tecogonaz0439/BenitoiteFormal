import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # NonEmptyList の公開名を使う実入口の局所確認

型の名前 `NonEmptyList[T]` は篩付きの List の別名 `List[T]{xs | 0 < List.length(xs)}` であり、表層の入力では
展開済みの `nonemptyType T` で書く（設計書 03-06「NonEmptyList」）。公開名は `PublicNames.publicKey` と同じ読み方で
合成表の精密な本体（b029〜b032、map は b105）を引き、公開の引数名 `values`・`value` で呼ぶ。
非空の値を得る方法は、`fromList` の成功の値、精密な `List.append` の結果、引数の篩で受けた値に限る。
照合の対象と外側の変数を結ぶ事実は作らないので、`case [h, ..rest]` の腕でも外側の列は非空にならない
（設計書 01-12「Elaborated surface syntax and surface typing」）。
-/
namespace Benitoite.Release.Refinement.Surface.NonEmptyListEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-- 精密な `List.append` の署名（p255、`StandardHeadTail.appendSignature`）だけを組込みの表から引く。 -/
private theorem append_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "List.append" = some StandardModel.Primitive.p255.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] append_lookup

private def unit : Ty := .base .unit
private def int : Ty := .base .integer
private def ints : Ty := .list int
private def nonemptyInts : Ty := nonemptyType int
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

private def fromList (e : Expr) : Expr := call "NonEmptyList.fromList" [int] [] ["values"] [e]
private def head (e : Expr) : Expr := call "NonEmptyList.head" [int] [] ["value"] [e]
private def tail (e : Expr) : Expr := call "NonEmptyList.tail" [int] [] ["value"] [e]
private def append (xs x : Expr) : Expr :=
  .call (.primName "List.append" [int] [] []) [some "xs", some "x"] [0, 1] (args [xs, x])

private def zero : Expr := .literal (.integer ⟨0, by decide⟩)

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

private def resultMatch (scrutinee : Expr) (success : Block) : Expr :=
  .matchE unit scrutinee
    (.cons [⟨.con none "Result.Ok" [.var], [0]⟩] none success
      (.cons [⟨.con none "Result.Error" [.wild], []⟩] none (.last .unit) .nil))

/-- (a) `match NonEmptyList.fromList(values: xs) with case Result.Ok(ne) -> head(value: ne)・tail(value: ne)`。
`tailTy` は tail の結果を束縛する型。対照では非空を主張する。 -/
private def fromListDef (tailTy : Ty) : Def :=
  definition ["xs"] [ints] unit (.last (resultMatch (fromList (.local 0))
    (.bind .bind int (head (.local 0))
      (.bind .bind tailTy (tail (.local 1)) (.last .unit)))))

/-- (b) `bind ys <- List.append(xs: rest, x: h)` の結果を `NonEmptyList.head(value: ys)` へ渡す。
束縛の型は精密な `List.append` の結果型（`len(ys) = len(rest) + 1`）である。 -/
private def appendBoundDef : Def :=
  definition ["rest", "h"] [ints, int] int
    (.bind .bind (.refined ints (.eq (len (.var 0)) (.add (len (.var 2)) (.integer 1))))
      (append (.local 1) (.local 0)) (.last (head (.local 0))))

/-- (b 対照) 同じ束縛の後に、append へ渡した `rest`（番号 2）を head へ渡す。 -/
private def appendRestDef : Def :=
  definition ["rest", "h"] [ints, int] int
    (.bind .bind (.refined ints (.eq (len (.var 0)) (.add (len (.var 2)) (.integer 1))))
      (append (.local 1) (.local 0)) (.last (head (.local 2))))

/-- (b 直接) `NonEmptyList.head(value: List.append(xs: rest, x: h))`。引数に値でない式を置く。 -/
private def appendDirectDef : Def :=
  definition ["rest", "h"] [ints, int] int (.last (head (append (.local 1) (.local 0))))

/-- (c) 引数の篩 `List[Integer]{v | 0 < List.length(v)}` で受けた値を渡す。 -/
private def refinedParamDef : Def :=
  definition ["xs"] [.refined ints (.lt (.integer 0) (len (.var 0)))] int (.last (head (.local 0)))

private def callbackTy : Ty := .fn ["value"] [int] int Eff.empty

/-- (d) `NonEmptyList.map(value: value, f: f)` の結果を `NonEmptyList[Integer]` として返す。
`ret` を変えて、長さを越える主張の対照にも使う。 -/
private def mapDef (ret : Ty) : Def :=
  definition ["value", "f"] [nonemptyInts, callbackTy] ret
    (.last (call "NonEmptyList.map" [int, int] [Eff.empty] ["value", "f"] [.local 1, .local 0]))

/-- (e) 空かもしれない `List[Integer]` を渡す。 -/
private def plainListDef : Def := definition ["xs"] [ints] int (.last (head (.local 0)))

/-- (f) `match xs with case [h, ..rest] -> NonEmptyList.head(value: xs) case [] -> 0`。照合は対象を新しい変数として
加える（E_Match。表層の局所の番号も一つ進む）ので、腕の中の局所は `rest` が 0、`h` が 1、照合の対象が 2、外側の
`xs` が 3 である。外側の `xs`（番号 3）を渡す。`inner` が真なら、同じ腕で照合が束縛した `h`（番号 1）を返す
対照にする。 -/
private def outerMatchDef (inner : Bool) (argument : Nat := 3) : Def :=
  definition ["xs"] [ints] int (.last (.matchE int (.local 0)
    (.cons [⟨.list [.var] (some .bind) [], [0, 1]⟩] none
        (.last (if inner then .local 1 else head (.local argument)))
      (.cons [⟨.list [] none [], []⟩] none (.last zero) .nil))))

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  -- appendSignature の許容は型引数がちょうど一つであること。
  admitsDec := fun name _ ts => name == "List.append" && ts.length == 1
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の比較の連言の含意には、交換の入力と同じく検査する証明書を渡す。探索は `CheckedRangeEntryExamples` の
二つの事実の結合に、枝の末尾の三つの事実の結合と、登録済みの補題 measureNonnegative の葉（List の長さの非負）を
足したものである。葉と結合は核（`Certificate.check`）が再検査し、検査を通らない候補は none のままにして、含意の
義務を省略しない。 -/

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

/-- 枝の末尾で、三つの事実を係数1で足す矛盾を探す（長さの非負と等号の二つの向きを結ぶ）。 -/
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

/-- 問い合わせの鍵に現れる List の長さごとに、登録済みの補題 measureNonnegative の葉（0 ≤ len(t)）を作る。
葉は核の検査（`PreparedLeaf.checkRaw`）が再検査する。 -/
private def nonnegativeLeaves (keys : KeyTable) : List PreparedLeaf :=
  keys.filterMap fun t => match t with
    | .measure .listLength u => some ⟨.le (.integer 0) (.measure .listLength u), .measureNonnegative, [u], []⟩
    | _ => none

/-- 葉を先に枝へ加えてから反証を探す。鍵の表は核と同じく、前提・目標・葉の順に並べる
（`Certificate.keys`・`Refutation.keys`）。 -/
private def refuteWith (premise goal : Pred) (leaves : List PreparedLeaf) : Option Certificate := do
  let keys := premise.linearKeys ++ goal.linearKeys ++ leaves.flatMap (·.predicate.linearKeys)
  let nnf ← normalize keys (.and premise (.not goal)) false
  let extra ← leaves.mapM fun l => normalize keys l.predicate false
  let proof ← proofSearch keys (nnfWeight nnf + 1 + (extra.map nnfWeight).sum) (extra.reverse ++ [nnf]) []
  pure (.refute (leaves.foldr (fun l rest => .builtin l rest) proof))

/-- 葉なしの証明を先に試し、失敗したときだけ長さの非負の葉を加える。どちらも核の検査を通ったものだけを返す。 -/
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

/-- 同じ位置に推論が複数の問い合わせを出すことがある（添字は検査器の内部の位置で、問い合わせの記録には無い）。
その位置の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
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

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`CheckedRangeEntryExamples` と同じ形）。 -/
elab "nonempty_entry% " label:str "(" e:term ")" : term => do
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

elab "#nonempty_entry_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

-- PublicNames.publicKey・StandardSafe.publicFromListTel・publicHeadTel・publicTailTel（b029・b031・b032）:
-- fromList の Ok の値（nonemptyType）を head・tail へ渡す。
#guard nonempty_entry% "(a) fromList の成功値の受理" (accepted [("use", fromListDef ints)])
-- 対照: tail の結果（長さは入力より1小さい）は空でありうるので、非空の主張を断る。
#guard nonempty_entry% "(a 対照) tail の結果の非空の主張の拒否" (rejected [("use", fromListDef nonemptyInts)])
-- StandardHeadTail.appendSignature（p255）・publicHeadTel（b031）: len(ys) = len(rest) + 1 から 0 < len(ys)。
#guard nonempty_entry% "(b) 精密な append の結果の受理" (accepted [("use", appendBoundDef)])
-- 対照: 長さの非負の葉を加えても、append へ渡した rest は非空にならない。
#guard nonempty_entry% "(b 対照) append の入力 rest の拒否" (rejected [("use", appendRestDef)])
-- 値でない引数（append の呼び出し）を直接置く形も、同じ篩で受理する。
#guard nonempty_entry% "(b 直接) 入れ子の append の受理" (accepted [("use", appendDirectDef)])
-- publicHeadTel（b031）: 引数の篩で受けた値を渡す。
#guard nonempty_entry% "(c) 引数の篩で受けた値の受理" (accepted [("use", refinedParamDef)])
-- StandardHeadTail.nonemptyPublicTel（b105）: map の結果（非空かつ同じ長さ）を nonemptyType で返す。
#guard nonempty_entry% "(d) map の結果の受理" (accepted [("use", mapDef nonemptyInts)])
-- 対照: map の結果の長さは入力と同じであり、1多いという主張を断る（Γ = [value, f]、自身が 0、value が 2）。
#guard nonempty_entry% "(d 対照) 長さを越える主張の拒否"
  (rejected [("use", mapDef (.refined ints (.eq (len (.var 0)) (.add (len (.var 2)) (.integer 1)))))])
-- publicHeadTel（b031）: 篩のない List は非空を含意しない。
#guard nonempty_entry% "(e) 空かもしれない List の拒否" (rejected [("use", plainListDef)])
-- 照合の対象が局所の変数 xs なので、照合した値を xs との関係付きで束縛し、腕の非空の事実が xs にも及ぶ。
#guard nonempty_entry% "(f) 照合の腕の外側の xs の受理" (accepted [("use", outerMatchDef false)])
-- 対照: 同じ照合の腕で束縛した h を返す形も受理する。
#guard nonempty_entry% "(f 対照) 同じ腕の h の受理" (accepted [("use", outerMatchDef true)])
-- 対照: 照合が加えた対象の変数（番号 2。ソースには名前が無い）は腕の非空の事実を持つ。(f) の番号が外側の xs を
-- 指していることの確認である。
#guard nonempty_entry% "(f 対照2) 照合の対象の変数の受理" (accepted [("use", outerMatchDef false 2)])

#print axioms append_lookup
#print axioms certifiedInput
#print axioms accepted
#print axioms rejected

end
end Benitoite.Release.Refinement.Surface.NonEmptyListEntryExamples
