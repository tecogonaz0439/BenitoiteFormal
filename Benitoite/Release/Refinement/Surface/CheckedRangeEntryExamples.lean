import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # Checked 系の成功値を使う実入口の局所確認

標準の合成表から得た宣言を使い、成功の腕でだけ篩の事実を利用する。
長さの引渡しと getFrom は、元の値を保持し、射影を直接渡す形と局所へ束縛する形を受理する。
（設計書 01-12「Elaborated surface syntax and surface typing」）。
-/
namespace Benitoite.Release.Refinement.Surface.CheckedRangeEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

private theorem comparison_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.lessOrEqual" = some StandardModel.Primitive.p041.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] comparison_lookup

private def int : Ty := .base .integer
private def ints : Ty := .list int

/-- 公開の射影は公開名の表の精密側を使う。検査関数は同名の合成表の行を使う。 -/
private def standardKey (name : String) : Option String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some entry => entry.composed
  | none => some name

private def standardDecl (name : String) : Option FunDecl := do
  let key ← standardKey name
  let d ← (StandardModel.program []).defs key
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

private def call (name : String) (types : List Ty) (labels : List String)
    (args : List Expr) : Expr :=
  .call (.funName name types []) (labels.map some) (List.range args.length)
    (args.foldr Exprs.cons .nil)

private def zero : Expr := .literal (.integer ⟨0, by decide⟩)
private def nine : Expr := .literal (.integer ⟨9, by decide⟩)
private def getter (name : String) (types : List Ty) (value : Expr) : Expr :=
  call name types ["checked"] [value]

private def requireLength : Def where
  tparams := []
  neffs := 0
  names := ["c", "xs"]
  params := [checkedLengthType StandardSafe.names int,
    .refined ints (.eq (length (.var 0)) (lengthField StandardSafe.names 2 (.var 1)))]
  ret := .base .unit
  eff := .empty
  body := .last .unit

private def resultMatch (scrutinee : Expr) (success : Block)
    (result : Ty := .base .unit) (failure : Expr := .unit) : Expr :=
  .matchE result scrutinee
    (.cons [⟨.con none "Result.Ok" [.var], [0]⟩] none success
      (.cons [⟨.con none "Result.Error" [.wild], []⟩] none (.last failure) .nil))

private def integerCall : Expr :=
  call "Range.checkInteger" [] ["minimum", "maximum", "value"] [zero, nine, .local 0]

private def integerUseDef : Def where
  tparams := []
  neffs := 0
  names := ["v"]
  params := [int]
  ret := .base .boolean
  eff := .empty
  body := .last (resultMatch integerCall
    (.last (.binary .le int (getter "Range.minimum" [] (.local 0))
      (getter "Range.value" [] (.local 0)))) (.base .boolean) (.literal (.boolean false)))

private def integerClaimDef (forbidden : Bool) : Def where
  tparams := []
  neffs := 0
  names := ["v"]
  params := [int]
  ret := .base .unit
  eff := .empty
  body := .last (resultMatch integerCall
    (.bind .bind (.refined (checkedIntegerType StandardSafe.names)
      (if forbidden then
        .lt (integerField StandardSafe.names 2 (.var 0)) (integerField StandardSafe.names 0 (.var 0)) else
        .le (integerField StandardSafe.names 0 (.var 0)) (integerField StandardSafe.names 2 (.var 0))))
      (.local 0) (.last .unit)))

private def uncheckedDef : Def where
  tparams := []
  neffs := 0
  names := ["v"]
  params := [int]
  ret := .base .unit
  eff := .empty
  body := .lastDiscard (getter "Range.value" [] integerCall)

private def lengthDef : Def where
  tparams := []
  neffs := 0
  names := ["xs"]
  params := [ints]
  ret := .base .unit
  eff := .empty
  body := .last (resultMatch
    (call "Range.checkLength" [int] ["minimum", "maximum", "values"] [zero, nine, .local 0])
    (.last (call "requireLength" [] ["c", "xs"]
      [.local 0, getter "Range.lengthValues" [int] (.local 0)])))

private def indexDef : Def where
  tparams := []
  neffs := 0
  names := ["xs", "i"]
  params := [ints, int]
  ret := .base .unit
  eff := .empty
  body := .last (resultMatch
    (call "Range.checkIndex" [int] ["index", "values"] [.local 0, .local 1])
    (.lastDiscard (call "Range.getFrom" [int, int] ["checked", "ys"]
      [.local 0, getter "Range.indexValues" [int] (.local 0)])))

/-- 射影を先に束縛し、その局所を長さの契約へ渡す。 -/
private def lengthBoundDef : Def :=
  { lengthDef with body := .last (resultMatch
    (call "Range.checkLength" [int] ["minimum", "maximum", "values"] [zero, nine, .local 0])
    (.bind .bind (.refined ints
      (.and (.eq (length (.var 0)) (lengthField StandardSafe.names 2 (.var 1)))
        (.and (.le (lengthField StandardSafe.names 0 (.var 1)) (length (.var 0)))
          (.le (length (.var 0)) (lengthField StandardSafe.names 1 (.var 1))))))
      (getter "Range.lengthValues" [int] (.local 0))
      (.last (call "requireLength" [] ["c", "xs"] [.local 1, .local 0])))) }

/-- 射影を先に束縛し、その局所を getFrom へ渡す。 -/
private def indexBoundDef : Def :=
  { indexDef with body := .last (resultMatch
    (call "Range.checkIndex" [int] ["index", "values"] [.local 0, .local 1])
    (.bind .bind (.refined ints (.eq (length (.var 0)) (length (indexValues StandardSafe.names (.var 1))))) (getter "Range.indexValues" [int] (.local 0))
      (.lastDiscard (call "Range.getFrom" [int, int] ["checked", "ys"] [.local 1, .local 0])))) }

/-- 空の List を同じ長さの引数だと主張する対照。成功した index の長さは正である。 -/
private def indexWrongDef : Def :=
  { indexDef with body := .last (resultMatch
    (call "Range.checkIndex" [int] ["index", "values"] [.local 0, .local 1])
    (.bind .bind (.refined ints (.eq (length (.var 0)) (.integer 0))) (.list int .nil)
      (.lastDiscard (call "Range.getFrom" [int, int] ["checked", "ys"] [.local 1, .local 0])))) }

/-- 別の成功値の射影には、最初の成功値と同じ長さを保証しない。 -/
private def lengthOtherCheckedDef : Def :=
  { lengthDef with
    names := ["xs", "ys"]
    params := [ints, ints]
    body := .last (resultMatch
      (call "Range.checkLength" [int] ["minimum", "maximum", "values"] [zero, nine, .local 1])
      (.last (resultMatch
        (call "Range.checkLength" [int] ["minimum", "maximum", "values"] [zero, nine, .local 2])
        (.last (call "requireLength" [] ["c", "xs"]
          [.local 2, getter "Range.lengthValues" [int] (.local 0)]))))) }

private def indexOtherCheckedDef : Def :=
  { indexDef with
    names := ["xs", "ys", "i"]
    params := [ints, ints, int]
    body := .last (resultMatch
      (call "Range.checkIndex" [int] ["index", "values"] [.local 0, .local 2])
      (.last (resultMatch
        (call "Range.checkIndex" [int] ["index", "values"] [.local 2, .local 3])
        (.lastDiscard (call "Range.getFrom" [int, int] ["checked", "ys"]
          [.local 2, getter "Range.indexValues" [int] (.local 0)]))))) }

/-- 成功した index に、長さ0の List を非値の式として直接渡す。 -/
private def indexWrongDirectDef : Def :=
  { indexDef with body := .last (resultMatch
    (call "Range.checkIndex" [int] ["index", "values"] [.local 0, .local 1])
    (.lastDiscard (call "Range.getFrom" [int, int] ["checked", "ys"]
      [.local 0, .list int .nil]))) }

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
  admitsDec := fun name _ ts => name == "%Integer.lessOrEqual" && ts.isEmpty
  opPrim := fun op ty => match op, ty with
    | .binary .le, .base .integer => some ("%Integer.lessOrEqual", [])
    | _, _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-- 開いた整数比較の連言には、交換の入力と同じく検査する証明書を渡す。
失敗した候補は none のままにし、含意の義務を省略しない。 -/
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

private def queryProof (query : CheckSubtyping.LogicQuery) : Option CheckSubtyping.ExchangeCertificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  let certificate := Certificate.refute proof
  if certificate.check [] .empty [] query.premises query.goal then
    some { certificate := certificate, actions := [] }
  else none

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body
  { q with logicCertificates := fun path _ => queries.findSome? fun certificate => do
      let query ← certificate.query
      if query.path == path then queryProof query else none }

private def accepted (defs : List (String × Def)) : Bool :=
  (CheckAccept.checkProgramAccepted (certifiedInput defs) accept (source defs)).toBool

/-- 実際に求めた問い合わせを調査用に列挙する。実入口の受理には使わない。 -/
private def requestedQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  let q := certifiedInput defs
  let certificates := defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body
  certificates.foldr (fun certificate rest => match certificate.query with
    | none => rest
    | some query => query :: rest) []

private def isLengthGoal : Pred → Bool
  | .eq (.measure .listLength _) _ => true
  | _ => false

private def lengthQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  (requestedQueries defs).filter fun query => isLengthGoal query.goal

/-- 全件を再束縛した旧経路で、射影の結果を外へ閉じる処理を単独で読む。 -/
private def closedProjection (indexed : Bool) : Option Ty := do
  let q := input []
  let name := if indexed then "Range.indexValues" else "Range.lengthValues"
  let declaration ← standardDecl name
  let t := CheckFormation.instTel q.formation declaration.tel [int] []
  let .param _ checked (.done result _) := t | none
  (CheckOuterValues.outerValues? q.D 1 [checked] [some (.var 0)] result).map Prod.fst

/-- 旧経路のdataの再束縛は、同じ構成子でも欄が異なる観測を排除しない。 -/
private def checkedObservation (indexed : Bool) (count : Nat) : Observation :=
  let values : Observation := .listValue (List.replicate count (some (.integer 0)))
  if indexed then .dataValue StandardSafe.names.checkedIndexCtor
    [some values, some (.integer 0), some (.integer 0)]
  else .dataValue StandardSafe.names.checkedLengthCtor
    [some (.integer 0), some (.integer 9), some (.integer count), some values]

/-- Γの先頭の自己束縛がある問い合わせと、実引数だけの問い合わせを区別する。 -/
private def missingLengthModel (indexed : Bool) (depth : Nat) : ObservationEnvModel := fun i =>
  if i < depth then some (.listValue [some (.integer 0)])
  else
    let j := i - depth
    if j == 1 then some (checkedObservation indexed 2)
    else if j == 2 then some (checkedObservation indexed 1)
    else if j == 3 then some (.dataValue "Result.Ok" [some (checkedObservation indexed 1)])
    else if indexed && j == 4 then some (.integer 0)
    else some (.listValue [some (.integer 0)])

private def modelOnQueries (indexed : Bool) (queries : List CheckSubtyping.LogicQuery) : Bool :=
  queries.any fun query => [0, 1].any fun depth =>
    query.premises.all (fun p => p.interpret SymbolModel.empty (missingLengthModel indexed depth)) &&
      !(query.goal.interpret SymbolModel.empty (missingLengthModel indexed depth))

private def hasLengthCountermodel (indexed : Bool) (defs : List (String × Def)) : Bool :=
  modelOnQueries indexed (lengthQueries defs)

/-- 二段階の診断も、元の問い合わせに同じ観測を適用する同じ条件である。 -/
private theorem model_stage_eq (indexed : Bool) (defs : List (String × Def)) :
    hasLengthCountermodel indexed defs = modelOnQueries indexed (lengthQueries defs) := rfl

/-- noncomputable な実入口を、既存の例と同じ cbv で評価して #guard へ渡す。 -/
elab "checked_range% " label:str "(" e:term ")" : term => do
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

/-- cbv は問い合わせのデータだけを求め、観測の評価にはカーネルの定義簡約を使う。
実入口の再生成と全前提の評価を残し、成功の既定値を与えない。 -/
elab "checked_model% " label:str "(" indexed:term ", " defs:term ")" : term => do
  let indexed ← Lean.Elab.Term.elabTermEnsuringType indexed (Lean.mkConst ``Bool)
  let qsyntax ← `(lengthQueries $defs)
  let queries ← Lean.Elab.Term.elabTerm qsyntax none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let queries ← Lean.instantiateMVars queries
  let queries ← match ← Lean.Meta.Tactic.Cbv.cbvEntry queries with
    | .rfl .. => pure queries
    | .step value .. => pure value
  let goal ← Lean.Meta.mkAppM ``modelOnQueries #[indexed, queries]
  let value ← Lean.Meta.withTransparency .all (Lean.Meta.whnf goal)
  Lean.logInfo m!"{label.getString}: {value}"
  return value

-- InternalContracts.checkInteger・checkedIntegerProjection: 成功値を精密な射影へ渡す。
#guard checked_range% "(a) 比較の受理" (accepted [("integer", integerUseDef)])
-- InternalContracts.checkLength・checkedLengthValues: 長さの等号を引数位置で使う。
#guard checked_range% "(b 直接) 依存する長さの受理"
  (accepted [("requireLength", requireLength), ("length", lengthDef)])
-- InternalContracts.checkIndex・sameLengthGet: 同じ長さの List を渡す。
#guard checked_range% "(c 直接) 同じ長さの List の受理" (accepted [("index", indexDef)])
#guard checked_range% "(b 局所束縛) 依存する長さの受理"
  (accepted [("requireLength", requireLength), ("length", lengthBoundDef)])
#guard checked_range% "(c 局所束縛) 依存する長さの受理" (accepted [("index", indexBoundDef)])
#guard checked_range% "(c 対照) 長さ0の別の List の拒否" (!(accepted [("index", indexWrongDef)]))
-- E_CallDirect: 同じ構成子の成功値であっても、別の検査の List と長さは結び付かない。
#guard checked_range% "(b 対照) 別の検査の List の拒否"
  (!(accepted [("requireLength", requireLength), ("length", lengthOtherCheckedDef)]))
#guard checked_range% "(c 対照) 別の検査の List の拒否" (!(accepted [("index", indexOtherCheckedDef)]))
#guard checked_range% "(c 直接の対照) 長さ0の List の拒否" (!(accepted [("index", indexWrongDirectDef)]))
-- 同じ篩の要求の正例が通ることも確かめ、別の理由で通る拒否にしない。
#guard checked_range% "(d の対照) 下限の篩の受理" (accepted [("within", integerClaimDef false)])
-- checkedIntegerType は value < minimum を含意しない。
#guard checked_range% "(d) 過剰な主張の拒否" (!(accepted [("overclaim", integerClaimDef true)]))
-- checkInteger の戻り値は Result であり、成功値の射影へ直接渡せない。
#guard checked_range% "(e) 未分岐の Result の拒否" (!(accepted [("unchecked", uncheckedDef)]))

elab "#checked_range_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

#checked_range_result "(b) 実入口の結果"
  (CheckAccept.checkProgramAccepted
    (certifiedInput [("requireLength", requireLength), ("length", lengthDef)]) accept
    (source [("requireLength", requireLength), ("length", lengthDef)]))
#checked_range_result "(c) 実入口の結果"
  (CheckAccept.checkProgramAccepted (certifiedInput [("index", indexDef)]) accept (source [("index", indexDef)]))

#checked_range_result "(b 対照) 別の検査の List の拒否箇所"
  (CheckAccept.checkProgramAccepted
    (certifiedInput [("requireLength", requireLength), ("length", lengthOtherCheckedDef)]) accept
    (source [("requireLength", requireLength), ("length", lengthOtherCheckedDef)]))
#checked_range_result "(c 対照) 別の検査の List の拒否箇所"
  (CheckAccept.checkProgramAccepted (certifiedInput [("index", indexOtherCheckedDef)]) accept
    (source [("index", indexOtherCheckedDef)]))
#checked_range_result "(c 直接の対照) 長さ0の List の拒否箇所"
  (CheckAccept.checkProgramAccepted (certifiedInput [("index", indexWrongDirectDef)]) accept
    (source [("index", indexWrongDirectDef)]))
#checked_range_result "(b 対照) 長さの義務"
  ((lengthQueries [("requireLength", requireLength), ("length", lengthOtherCheckedDef)]).map
    (fun query => (query.path, query.goal)))
#checked_range_result "(c 対照) 長さの義務"
  ((lengthQueries [("index", indexOtherCheckedDef)]).map (fun query => (query.path, query.goal)))
#checked_range_result "(c 直接の対照) 長さ0の List の義務"
  ((lengthQueries [("index", indexWrongDirectDef)]).map (fun query => (query.path, query.goal)))

#checked_range_result "(b 局所束縛) 実入口の結果"
  (CheckAccept.checkProgramAccepted
    (certifiedInput [("requireLength", requireLength), ("length", lengthBoundDef)]) accept
    (source [("requireLength", requireLength), ("length", lengthBoundDef)]))
#checked_range_result "(c 局所束縛) 実入口の結果"
  (CheckAccept.checkProgramAccepted (certifiedInput [("index", indexBoundDef)]) accept (source [("index", indexBoundDef)]))
#guard checked_range% "(b 旧経路) 射影の結果の基は List"
  (match closedProjection false with | some result => CheckCompare.rawTyEq StandardSupport.atoms result.core ints | none => false)
#guard checked_range% "(c 旧経路) 射影の結果は篩を持たない List"
  (match closedProjection true with | some result => CheckCompare.rawTyEq StandardSupport.atoms result ints | none => false)
#guard !(checked_model% "(b 直接の形) 現在の長さの義務の反モデルの存在"
  (false, [("requireLength", requireLength), ("length", lengthDef)]))
#guard !(checked_model% "(c 直接の形) 現在の長さの義務の反モデルの存在"
  (true, [("index", indexDef)]))

/-! ## 射影を局所に束縛し、その関係を注釈の篩と引数の篩で使う形

注釈の無い `bind m <- Range.NAME(c)` の束縛の型は、交換の書き出しが書く推論した型（依存先を `c` に置き換えた契約の
結果の型。`RangeProjectionEntryExamples` の `resultTy` と同じ）とする。成功の腕では `local 0` が成功値、`local 1` が
照合対象の束縛である。各形を、証明書なし（`input`）と、同じ位置の全ての問い合わせで核の検査を通る証明書付き
（`wideCertifiedInput`）の二つの入力で判断する。 -/

/-- `Range.minimum(c)` などの推論した型。`k` は束縛の型の中の `c` の番号（束縛の前の `c` の番号に1を足したもの）。 -/
private def integerProjected (position k : Nat) : Ty :=
  .refined int (.eq (.var 0) (integerField StandardSafe.names position (.var k)))

/-- `bind m <- Range.minimum(c)`、`bind x <- Range.value(c)` の後に `rest`（`local 0` が `x`、`local 1` が `m`）。
`c` は束縛の前の `local j`。 -/
private def bindMinimumValue (j : Nat) (rest : Block) : Block :=
  .bind .bind (integerProjected 0 (j + 1)) (getter "Range.minimum" [] (.local j))
    (.bind .bind (integerProjected 2 (j + 2)) (getter "Range.value" [] (.local (j + 1))) rest)

/-- `bind y: Integer{q | m <= q} <- x` の後に `m <= y` を返す（`local 0` が `x`、`local 1` が `m` の位置から）。 -/
private def lowerBoundUse : Block :=
  .bind .bind (.refined int (.le (.var 2) (.var 0))) (.local 0)
    (.last (.binary .le int (.local 2) (.local 0)))

/-- 受理の見込み: 同じ成功値 `c` の `minimum` と `value` を局所に束縛し、注釈の篩 `m <= q` で使う。 -/
private def integerLocalBoundDef : Def :=
  { integerUseDef with body := .last (resultMatch integerCall (bindMinimumValue 0 lowerBoundUse)
      (.base .boolean) (.literal (.boolean false))) }

/-- 処理系の探索入力の字面: `bind low <- Range.minimum(c)` の後に、注釈付きの束縛へ `Range.value(c)` を直接置く。 -/
private def integerLocalDirectDef : Def :=
  { integerUseDef with body := .last (resultMatch integerCall
      (.bind .bind (integerProjected 0 1) (getter "Range.minimum" [] (.local 0))
        (.bind .bind (.refined int (.le (.var 1) (.var 0))) (getter "Range.value" [] (.local 1))
          (.last (.binary .le int (.local 1) (.local 0)))))
      (.base .boolean) (.literal (.boolean false))) }

/-- `function atLeast(m: Integer, x: Integer{q | m <= q}) -> Unit`。 -/
private def atLeast : Def where
  tparams := []
  neffs := 0
  names := ["m", "x"]
  params := [int, .refined int (.le (.var 1) (.var 0))]
  ret := .base .unit
  eff := .empty
  body := .last .unit

/-- 受理の見込み: 局所に束縛した `m`・`x` を、`m <= x` を要する引数の篩へ渡す。 -/
private def integerLocalArgDef : Def :=
  { integerUseDef with
    ret := .base .unit
    body := .last (resultMatch integerCall
      (bindMinimumValue 0 (.last (call "atLeast" [] ["m", "x"] [.local 1, .local 0])))) }

/-- 拒否の見込み: 二つの検査の成功値 `c`・`d` について、`m` を `d` から、`x` を `c` から取り、`m <= x` を要する。 -/
private def integerLocalOtherCheckedDef : Def :=
  { integerUseDef with
    names := ["v", "w"]
    params := [int, int]
    body := .last (resultMatch
      (call "Range.checkInteger" [] ["minimum", "maximum", "value"] [zero, nine, .local 1])
      (.last (resultMatch
        (call "Range.checkInteger" [] ["minimum", "maximum", "value"] [zero, nine, .local 2])
        -- 内側の腕: local 0 が d、local 2 が c。
        (.bind .bind (integerProjected 0 1) (getter "Range.minimum" [] (.local 0))
          (.bind .bind (integerProjected 2 4) (getter "Range.value" [] (.local 3)) lowerBoundUse))
        (.base .boolean) (.literal (.boolean false))))
      (.base .boolean) (.literal (.boolean false))) }

/-- 拒否の見込み（引数の形）: `atLeast(m: Range.minimum(d) の局所, x: Range.value(c) の局所)`。 -/
private def integerLocalOtherArgDef : Def :=
  { integerLocalOtherCheckedDef with
    ret := .base .unit
    body := .last (resultMatch
      (call "Range.checkInteger" [] ["minimum", "maximum", "value"] [zero, nine, .local 1])
      (.last (resultMatch
        (call "Range.checkInteger" [] ["minimum", "maximum", "value"] [zero, nine, .local 2])
        (.bind .bind (integerProjected 0 1) (getter "Range.minimum" [] (.local 0))
          (.bind .bind (integerProjected 2 4) (getter "Range.value" [] (.local 3))
            (.last (call "atLeast" [] ["m", "x"] [.local 1, .local 0]))))))) }

/-- `function atMost(n: Integer, ys: List[Integer]{v | List.length(v) <= n}) -> Unit`。 -/
private def atMost : Def where
  tparams := []
  neffs := 0
  names := ["n", "ys"]
  params := [int, .refined ints (.le (length (.var 0)) (.var 1))]
  ret := .base .unit
  eff := .empty
  body := .last .unit

/-- CheckedLength: `bind n <- Range.lengthMaximum(c)`、`bind ys <- Range.lengthValues(c)` の後に `atMost(n: n, ys: ys)`。 -/
private def lengthLocalBoundDef : Def :=
  { lengthDef with body := .last (resultMatch
    (call "Range.checkLength" [int] ["minimum", "maximum", "values"] [zero, nine, .local 0])
    (.bind .bind (.refined int (.eq (.var 0) (lengthField StandardSafe.names 1 (.var 1))))
      (getter "Range.lengthMaximum" [int] (.local 0))
      (.bind .bind (.refined ints
        (.and (.eq (length (.var 0)) (lengthField StandardSafe.names 2 (.var 2)))
          (.and (.le (lengthField StandardSafe.names 0 (.var 2)) (length (.var 0)))
            (.le (length (.var 0)) (lengthField StandardSafe.names 1 (.var 2))))))
        (getter "Range.lengthValues" [int] (.local 1))
        (.last (call "atMost" [] ["n", "ys"] [.local 1, .local 0]))))) }

/-- CheckedIndex: `bind i <- Range.indexValue(c)` の後に `bind j: Integer{q | lower <= q} <- i`。 -/
private def indexLocalBoundDef (lower : Term) : Def :=
  { indexDef with body := .last (resultMatch
    (call "Range.checkIndex" [int] ["index", "values"] [.local 0, .local 1])
    (.bind .bind (.refined int
        (.and (.eq (.var 0) (indexValue StandardSafe.names (.var 1)))
          (.and (.le (.integer 0) (.var 0))
            (.lt (.var 0) (length (indexValues StandardSafe.names (.var 1)))))))
      (getter "Range.indexValue" [int] (.local 0))
      (.bind .bind (.refined int (.le lower (.var 0))) (.local 0) (.last .unit)))) }

/-! 証明書の探索は、枝の事実の二つの原子の矛盾と、線形の事実を係数1で四つまで足して全係数0・負の上限になる組を探す
（`RangeProjectionEntryExamples` の探索を四つまでにした）。核の検査（`Certificate.check`）を通らない候補は none の
ままにし、同じ位置の全ての問い合わせで通る証明書だけを渡す。 -/

private def atomConflict (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i) else none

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

private def wideSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match atomConflict facts with
    | some proof => some proof
    | none => match todo with
      | [] => sumConflict keys facts
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (wideSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (wideSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← wideSearch keys fuel (a :: rest) facts) (← wideSearch keys fuel (b :: rest) facts)
      | atom :: rest => (wideSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

private def wideCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← wideSearch keys (nnfWeight nnf + 1) [nnf] []
  let c : Certificate := .refute proof
  if c.check [] .empty [] query.premises query.goal then some c else none

private def localQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  let q := input defs
  (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)

/-- 同じ位置の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def wideCertifiedInput (defs : List (String × Def)) : Check.Input :=
  let queries := localQueries defs
  { input defs with logicCertificates := fun path _ =>
      let here := queries.filter (·.path == path)
      here.findSome? fun query => do
        let c ← wideCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

/-- 証明書なし（`false`）と付き（`true`）の実入口。 -/
private def localEntry (certified : Bool) (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (if certified then wideCertifiedInput defs else input defs) accept (source defs)

private def localAccepted (certified : Bool) (defs : List (String × Def)) : Bool :=
  (localEntry certified defs).toBool

/-- 実入口が型付けの段で、位置 `path` で断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def localRejectedAt (certified : Bool) (defs : List (String × Def)) (path : List Nat) : Bool :=
  match localEntry certified defs with
  | .error (.typing e) => e.kind == .rejected && e.path == path
  | _ => false

/-- 問い合わせごとの位置と、核の検査を通る証明書が見つかるか（調査用。実入口の受理には使わない）。 -/
private def localQueryProofs (defs : List (String × Def)) : List (List Nat × Bool) :=
  (localQueries defs).map fun query => (query.path, (wideCertificate query).isSome)

-- (f1) 同じ成功値の minimum・value を局所に束縛し、注釈の篩 m <= q で使う。線形の含意は証明書を要する。
#guard checked_range% "(f1) 証明書なしの拒否"
  (localRejectedAt false [("integer", integerLocalBoundDef)] [0, 0, 1])
#guard checked_range% "(f1) 証明書付きの受理" (localAccepted true [("integer", integerLocalBoundDef)])
-- (f2) 処理系の探索入力の字面。注釈付きの束縛へ射影の呼び出しを直接置く。呼び出しの結果を注釈の型へ渡す部分型の
-- 義務は呼び出しの位置に、引数 c の部分型の義務は引数の義務の位置（`CheckInfer.argumentObligation`、子 3）に出て、
-- 別の鍵を持つ（RangeProjectionEntryExamples の形 D と同じ）。
#guard checked_range% "(f2) 証明書なしの拒否"
  (localRejectedAt false [("integer", integerLocalDirectDef)] [0, 0, 1])
#guard checked_range% "(f2) 証明書付きの受理" (localAccepted true [("integer", integerLocalDirectDef)])
#checked_range_result "(f2) 問い合わせの位置と証明書の有無"
  (localQueryProofs [("integer", integerLocalDirectDef)])
-- (f3) 局所の m・x を m <= x を要する引数の篩へ渡す。
#guard checked_range% "(f3) 証明書なしの拒否"
  (localRejectedAt false [("atLeast", atLeast), ("integer", integerLocalArgDef)] [0, 1, 1])
#guard checked_range% "(f3) 証明書付きの受理"
  (localAccepted true [("atLeast", atLeast), ("integer", integerLocalArgDef)])
-- (g1)(g2) 別の検査の成功値の端点を混ぜる形は、証明書の有無によらず型付けの義務で拒否する。
#guard checked_range% "(g1) 証明書なしの拒否"
  (localRejectedAt false [("integer", integerLocalOtherCheckedDef)] [0, 0, 1])
set_option maxRecDepth 65536 in
#guard checked_range% "(g1) 証明書付きの拒否"
  (localRejectedAt true [("integer", integerLocalOtherCheckedDef)] [0, 0, 1])
#guard checked_range% "(g2) 証明書なしの拒否"
  (localRejectedAt false [("atLeast", atLeast), ("integer", integerLocalOtherArgDef)] [0, 1, 1])
set_option maxRecDepth 65536 in
#guard checked_range% "(g2) 証明書付きの拒否"
  (localRejectedAt true [("atLeast", atLeast), ("integer", integerLocalOtherArgDef)] [0, 1, 1])
-- (h) CheckedLength: lengthMaximum と lengthValues を局所に束縛し、長さの篩付きの引数へ渡す。
#guard checked_range% "(h) 証明書なしの拒否"
  (localRejectedAt false [("atMost", atMost), ("length", lengthLocalBoundDef)] [0, 1, 1])
#guard checked_range% "(h) 証明書付きの受理"
  (localAccepted true [("atMost", atMost), ("length", lengthLocalBoundDef)])
-- (i) CheckedIndex: 0 <= q は前提から示せる。0 + 0 <= q は線形の証明書を使う。
#guard checked_range% "(i) 元の下限での受理"
  (localAccepted false [("index", indexLocalBoundDef (.integer 0))])
#guard checked_range% "(i) 証明書なしの拒否"
  (localRejectedAt false [("index", indexLocalBoundDef (.add (.integer 0) (.integer 0)))] [0, 0, 1])
#guard checked_range% "(i) 証明書付きの受理"
  (localAccepted true [("index", indexLocalBoundDef (.add (.integer 0) (.integer 0)))])

#print axioms comparison_lookup
#print axioms certifiedInput
#print axioms wideCertifiedInput
#print axioms localEntry
#print axioms accepted
#print axioms model_stage_eq

end
end Benitoite.Release.Refinement.Surface.CheckedRangeEntryExamples
