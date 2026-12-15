import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # Map・Set の map・filter の精密な本体を使う実入口の局所確認

公開名 `Map.map`・`Map.filter`・`Set.map`・`Set.filter` は、合成表の精密側の本体 b108〜b111
（`StandardCollectionRefinedBodies` の `higherTel`）へ写る（`StandardModel.collisionBody`・
`FunctionNames.publicTarget`）。ここでは、その結果の大きさの関係を使う小さなプログラムを実入口
`CheckAccept.checkProgramAccepted` が受理し、関係を越える主張を断ることを示す。断る行は、型付けの推論が
成功した後の義務の証明の失敗（`Check.proofFailure` の `rejected`）であることまで確かめる
（設計書 07-04「Correspondence with 01-12」）。

入力は表層の構文で書ける形（`=`・`<=`）に限り、処理系の `refinement_domains` の行と同じ形にする。
宣言表・証明書の探索は `CheckedRangeEntryExamples` と同じであり、証明書は核（`Certificate.check`）が
再検査したものだけを渡す。
-/
namespace Benitoite.Release.Refinement.Surface.MapSetHigherEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

attribute [local cbv_opaque] StandardModel.builtins

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def intMap : Ty := .map int int
private def intSet : Ty := .set int
private def msize (t : Term) : Term := .measure .mapSize t
private def ssize (t : Term) : Term := .measure .setSize t

/-! ## 公開名から合成表の精密な本体へ -/

/-- 衝突18名の公開名は、合成表で `collisionBody` の本体の定義を引く（`StandardModel.publicTarget_defs`）。 -/
theorem public_defs (n : String) (body : StandardModel.Body) (hn : n ∈ FunctionNames.collisionNames)
    (hb : StandardModel.collisionBody n = some body) :
    (StandardModel.program []).defs (FunctionNames.publicTarget n) = some body.definition := by
  obtain ⟨b, hb', hd⟩ := StandardModel.publicTarget_defs (Program.Extends.refl _) hn
  rw [hb] at hb'
  cases hb'
  exact hd

theorem map_map_defs :
    (StandardModel.program []).defs (FunctionNames.publicTarget "Map.map") = some StandardModel.Body.b108.definition :=
  public_defs "Map.map" .b108 (by simp [FunctionNames.collisionNames]) rfl
theorem map_filter_defs :
    (StandardModel.program []).defs (FunctionNames.publicTarget "Map.filter") = some StandardModel.Body.b109.definition :=
  public_defs "Map.filter" .b109 (by simp [FunctionNames.collisionNames]) rfl
theorem set_map_defs :
    (StandardModel.program []).defs (FunctionNames.publicTarget "Set.map") = some StandardModel.Body.b110.definition :=
  public_defs "Set.map" .b110 (by simp [FunctionNames.collisionNames]) rfl
theorem set_filter_defs :
    (StandardModel.program []).defs (FunctionNames.publicTarget "Set.filter") = some StandardModel.Body.b111.definition :=
  public_defs "Set.filter" .b111 (by simp [FunctionNames.collisionNames]) rfl

/-- 実入口の宣言表は、公開名を `publicTarget` で合成表の精密側の本体の鍵へ写して引く。 -/
private def standardDecl (name : String) : Option FunDecl := do
  let d ← (StandardModel.program []).defs (FunctionNames.publicTarget name)
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

/-! ### 期待する精密な依存列

`higherTel` を字面で書き写したもの。結果は `.var 0`、callback は `.var 1`、元のコレクションは `.var 2` である。
Map.map だけが大きさの等号、他の三つは大きさの上限を持つ。 -/

private def mapCallback (ret : Ty) : Ty := .fn ["key", "value"] [.tvar 0, .tvar 1] ret (Eff.row 0)
private def setCallback (ret : Ty) : Ty := .fn ["value"] [.tvar 0] ret (Eff.row 0)

private def expectedTel (name : String) : Tel :=
  if name = "Map.map" then
    .param "m" (.map (.tvar 0) (.tvar 1)) (.param "f" (mapCallback (.tvar 2))
      (.done (.refined (.map (.tvar 0) (.tvar 2)) (.eq (msize (.var 0)) (msize (.var 2)))) (Eff.row 0)))
  else if name = "Map.filter" then
    .param "m" (.map (.tvar 0) (.tvar 1)) (.param "p" (mapCallback bool)
      (.done (.refined (.map (.tvar 0) (.tvar 1)) (.le (msize (.var 0)) (msize (.var 2)))) (Eff.row 0)))
  else if name = "Set.map" then
    .param "s" (.set (.tvar 0)) (.param "f" (setCallback (.tvar 1))
      (.done (.refined (.set (.tvar 1)) (.le (ssize (.var 0)) (ssize (.var 2)))) (Eff.row 0)))
  else
    .param "s" (.set (.tvar 0)) (.param "p" (setCallback bool)
      (.done (.refined (.set (.tvar 0)) (.le (ssize (.var 0)) (ssize (.var 2)))) (Eff.row 0)))

/-- 宣言表の行が期待する依存列・型パラメータの鍵の制約・効果の変数の数を持つ。 -/
private def declMatches (name : String) (keys : List Bool) : Bool :=
  match standardDecl name with
  | some d => CheckCompare.rawTelEq StandardSupport.atoms d.tel (expectedTel name) &&
      d.tparams.map (fun p => p.constraints.key) == keys && d.neffs == 1
  | none => false

/-! ## 入力の定義

局所の番号は最後の引数が 0 である。篩の中の `.var 0` は篩の対象、`.var 1` 以降は後ろの引数から数える。 -/

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def call (name : String) (types : List Ty) (labels : List String) (es : List Expr) : Expr :=
  .call (.funName name types [Eff.empty]) (labels.map some) (List.range es.length) (args es)

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-- 篩の無い callback の型。 -/
private def mapFn (ret : Ty) : Ty := .fn ["key", "value"] [int, int] ret Eff.empty
private def setFn (ret : Ty) : Ty := .fn ["value"] [int] ret Eff.empty

/-- (a) `function probe(m: Map[Integer, Integer], f: function(key: Integer, value: Integer) -> Integer)`
`-> Map[Integer, Integer]{r | Map.size(r) <op> Map.size(m)}`、`return Map.map(m: m, f: f)`。 -/
private def mapMapDef (claim : Pred) : Def :=
  definition ["m", "f"] [intMap, mapFn int] (.refined intMap claim)
    (.last (call "Map.map" [int, int, int] ["m", "f"] [.local 1, .local 0]))

/-- (b) `function probe(m: Map[Integer, Integer], p: function(key: Integer, value: Integer) -> Boolean)`
`-> Map[Integer, Integer]{r | Map.size(r) <op> Map.size(m)}`、`return Map.filter(m: m, p: p)`。 -/
private def mapFilterDef (claim : Pred) : Def :=
  definition ["m", "p"] [intMap, mapFn bool] (.refined intMap claim)
    (.last (call "Map.filter" [int, int] ["m", "p"] [.local 1, .local 0]))

/-- (c) `function probe(s: Set[Integer], f: function(value: Integer) -> Integer)`
`-> Set[Integer]{r | Set.size(r) <op> Set.size(s)}`、`return Set.map(s: s, f: f)`。 -/
private def setMapDef (claim : Pred) : Def :=
  definition ["s", "f"] [intSet, setFn int] (.refined intSet claim)
    (.last (call "Set.map" [int, int] ["s", "f"] [.local 1, .local 0]))

/-- (d) `function probe(s: Set[Integer], p: function(value: Integer) -> Boolean)`
`-> Set[Integer]{r | Set.size(r) <op> Set.size(s)}`、`return Set.filter(s: s, p: p)`。 -/
private def setFilterDef (claim : Pred) : Def :=
  definition ["s", "p"] [intSet, setFn bool] (.refined intSet claim)
    (.last (call "Set.filter" [int] ["s", "p"] [.local 1, .local 0]))

/-- 主張の述語。`r` は `.var 0`、元のコレクションは `.var 2`。 -/
private def mapEq : Pred := .eq (msize (.var 0)) (msize (.var 2))
private def mapLe : Pred := .le (msize (.var 0)) (msize (.var 2))
private def setEq : Pred := .eq (ssize (.var 0)) (ssize (.var 2))
private def setLe : Pred := .le (ssize (.var 0)) (ssize (.var 2))

/-- (e) 逆変の探り: callback の値の引数に篩を持つ関数値を渡す。
`function probe(m: Map[Integer, Integer], f: function(key: Integer, value: Integer{v | <pred>}) -> Integer)`
`-> Map[Integer, Integer]`、`return Map.map(m: m, f: f)`。`valuePred` の `.var 0` は v、`.var 1` は m である。
篩の無い関数型の引数の型は互いに依存せず、外側の文脈（先行する引数 m）で読む（`Ty.toTel` は後の引数を
一つずつずらす）。 -/
private def contraDef (valuePred : Pred) : Def :=
  definition ["m", "f"]
    [intMap, .fn ["key", "value"] [int, .refined int valuePred] int Eff.empty] intMap
    (.last (call "Map.map" [int, int, int] ["m", "f"] [.local 1, .local 0]))

/-- `0 <= v`。 -/
private def nonnegative : Pred := .le (.integer 0) (.var 0)
/-- `v <= Map.size(m)`（篩が先行するコレクションのスロットを参照する）。 -/
private def belowSize : Pred := .le (.var 0) (msize (.var 1))

/-- (e 対照) 同じ形で callback の値の引数に篩を持たない。篩だけが (e) との差である。 -/
private def contraPlainDef : Def :=
  definition ["m", "f"] [intMap, mapFn int] intMap
    (.last (call "Map.map" [int, int, int] ["m", "f"] [.local 1, .local 0]))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

/-- 型の制約の判定。Integer は鍵・等値の制約を満たす（標準の制約の表と同じ）。他は制約の無い型パラメータだけ。 -/
private def satInteger : CheckArguments.SatDec := fun _ a parameter =>
  match a with
  | .base .integer => true
  | _ => !parameter.equality && !parameter.key

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := satInteger
  admitsDec := fun _ _ _ => false
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の比較の含意には、検査する証明書を渡す。探索は `CheckedRangeEntryExamples` と同じく二つの事実の
結合であり、論理和は枝ごとに分ける。 -/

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

/-- 核の検査を通る証明書だけを返す。 -/
private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  let certificate := Certificate.refute proof
  if certificate.check [] .empty [] query.premises query.goal then some certificate else none

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 実際に求めた問い合わせ。推論が失敗した本体は問い合わせを持たない。 -/
private def requestedQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  let q := input defs
  (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)

/-- 同じ位置の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := requestedQueries defs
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

/-- 実入口が、推論の成功の後の義務の再検査（`Check.proofFailure`）で断る。打ち切りの `unknown` でも、
推論の段の型の不一致・名前解決の失敗（理由の文字列が異なる）でもない。加えて、推論が求めた問い合わせの中に、
核の検査を通る証明書を持たないものがある。 -/
private def proofRejected (defs : List (String × Def)) : Bool :=
  (match entry defs with
    | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
    | _ => false) &&
  (requestedQueries defs).any (fun query => (queryCertificate query).isNone)

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`MapSizeRelationEntryExamples` と同じ形）。 -/
elab "map_set_higher% " label:str "(" e:term ")" : term => do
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

elab "#map_set_higher_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 宣言表の行（b108〜b111） -/

-- StandardModel.collisionBody・FunctionNames.publicTarget・higherTel: 鍵の制約は Map の K、Set の T と U。
#guard map_set_higher% "(表) Map.map は b108 の精密な依存列" (declMatches "Map.map" [true, false, false])
#guard map_set_higher% "(表) Map.filter は b109 の精密な依存列" (declMatches "Map.filter" [true, false])
#guard map_set_higher% "(表) Set.map は b110 の精密な依存列" (declMatches "Set.map" [true, true])
#guard map_set_higher% "(表) Set.filter は b111 の精密な依存列" (declMatches "Set.filter" [true])

/-! ## 受理と拒否 -/

-- (a) higherTel true false（b108）: M(r) = M(m)。
#guard map_set_higher% "(a) Map.map の結果の大きさの等号の受理" (accepted [("probe", mapMapDef mapEq)])
#guard map_set_higher% "(a 上限) Map.map の結果の大きさの上限の受理" (accepted [("probe", mapMapDef mapLe)])
-- 拒否の三行で失敗する義務は一つであり、前提は署名の M(r) <= M(m)（S(r) <= S(s)）、目標は利用者の等号である。
-- (a) の等号は署名の述語と同じであり、論理の問い合わせを生じない。
-- (b) higherTel true true（b109）: M(r) <= M(m)。
#guard map_set_higher% "(b) Map.filter の結果の大きさの上限の受理" (accepted [("probe", mapFilterDef mapLe)])
#guard map_set_higher% "(b 対照) Map.filter の結果の大きさの等号の拒否（義務の証明の失敗）"
  (proofRejected [("probe", mapFilterDef mapEq)])
-- (c) higherTel false false（b110）: S(r) <= S(s)。異なる元が同じ値へ写るので等号は無い。
#guard map_set_higher% "(c) Set.map の結果の大きさの上限の受理" (accepted [("probe", setMapDef setLe)])
#guard map_set_higher% "(c 対照) Set.map の結果の大きさの等号の拒否（義務の証明の失敗）"
  (proofRejected [("probe", setMapDef setEq)])
-- (d) higherTel false true（b111）: S(r) <= S(s)。
#guard map_set_higher% "(d) Set.filter の結果の大きさの上限の受理" (accepted [("probe", setFilterDef setLe)])
#guard map_set_higher% "(d 対照) Set.filter の結果の大きさの等号の拒否（義務の証明の失敗）"
  (proofRejected [("probe", setFilterDef setEq)])

-- (e) 逆変の探り。TelLe.param は callback の入力を逆向き（期待の Integer ≤ 渡す Integer{v | …}）に要求する。
#guard map_set_higher% "(e 対照) 篩の無い callback の受理" (accepted [("probe", contraPlainDef)])
#guard map_set_higher% "(e) 0 <= v の篩を持つ callback の拒否（義務の証明の失敗）"
  (proofRejected [("probe", contraDef nonnegative)])
#guard map_set_higher% "(e2) v <= Map.size(m) の篩を持つ callback の拒否（義務の証明の失敗）"
  (proofRejected [("probe", contraDef belowSize)])
-- 失敗した義務は callback の値の引数の位置の一つだけで、前提は v・key の整数の範囲だけである。
#map_set_higher_result "(e) 実際の問い合わせ" ((requestedQueries [("probe", contraDef nonnegative)]).map
  (fun query => (query.path, query.premises, query.goal, (queryCertificate query).isSome)))
#map_set_higher_result "(e2) 実際の問い合わせ" ((requestedQueries [("probe", contraDef belowSize)]).map
  (fun query => (query.path, query.premises, query.goal, (queryCertificate query).isSome)))

#print axioms public_defs
#print axioms map_map_defs
#print axioms certifiedInput
#print axioms accepted
#print axioms proofRejected

end
end Benitoite.Release.Refinement.Surface.MapSetHigherEntryExamples
