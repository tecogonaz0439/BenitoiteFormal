import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # String.fromCharacters の精密な行を実入口が使う局所の例

合成した標準表の p309（`StandardStringOrdinaryResponse.FromCharacters.signature`）は、
結果の文字数と入力の文字の列の長さとの等号を返す。`checkProgramAccepted` がこの行を読み、
文字数の主張を受理し、バイト数の主張を拒否することを確かめる。拒否の例は型検査の `rejected` に限り、
予算不足の `unknown` を成功と数えない。 -/
namespace Benitoite.Release.Refinement.Surface.FromCharactersEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxHeartbeats 4000000

/-- 結果の篩。`bytes` が真ならバイト数、偽なら文字数を、`bound` と比べる。 -/
private def claim (bytes : Bool) (bound : Term) : Pred :=
  .eq (.measure (if bytes then .stringBytes else .stringCharacters) (.var 0)) bound

private def call (cs : Expr) : Expr :=
  .call (.primName "String.fromCharacters" [] [] []) [some "cs"] [0] (.cons cs .nil)

/-- `é` を含む長さ3の文字のリテラルの列。文字数は3、UTF-8 のバイト数は4である。 -/
private def letters : Expr :=
  .list (.base .character) (.cons (.literal (.character 'a'))
    (.cons (.literal (.character 'é')) (.cons (.literal (.character 'c')) .nil)))

/-- `function make() -> String{s | String.characterCount(s) = 3}`（`bytes` が真なら `String.byteLength(s) = 3`）。 -/
private def literalMaterial (bytes : Bool) : CheckTables.Materials := {defs := [
  ("make",{
    tparams := [],neffs := 0,names := [],params := [],
    ret := .refined (.base .string) (claim bytes (.integer 3)),
    eff := Eff.empty,
    body := .last (call letters)})]}

/-- 長さ3の篩を持つ引数から作る。`bytes` が真ならバイト数3を主張する。 -/
private def parameterMaterial (bytes : Bool) : CheckTables.Materials := {defs := [
  ("make",{
    tparams := [],neffs := 0,names := ["cs"],
    params := [.refined (.list (.base .character)) (.eq (.measure .listLength (.var 0)) (.integer 3))],
    ret := .refined (.base .string) (claim bytes (.integer 3)),
    eff := Eff.empty,
    body := .last (call (.local 0))})]}

/-- callback の引数の篩は、先行する cs のスロットを参照する（逆変の位置）。 -/
private def consumerMaterial (bytes : Bool) : CheckTables.Materials := {defs := [
  ("consume",{
    tparams := [],neffs := 0,names := ["cs","f"],
    params := [.list (.base .character),.fn ["value"]
      [.refined (.base .string) (claim bytes (.measure .listLength (.var 1)))] (.base .integer) Eff.empty],
    ret := .base .integer,eff := Eff.empty,
    body := .last (.call (.local 0) [some "value"] [0] (.cons (call (.local 1)) .nil))})]}

private def input (m : CheckTables.Materials) : Check.Input := m.input {
  D := m.declarations,builtinSource := .standard m.program.declarations.core,
  opPrim := fun _ _ => none,formation := {atoms := [],ctors := fun _ => []},proofSteps := 1000,
  satDec := fun _ _ p => !p.equality && !p.key,
  admitsDec := fun b _ ts => decide (b = "String.fromCharacters" ∧ ts.length = 0) }

private def required : CheckAccept.AcceptInput := {
  ok := "Ok",rules := fun _ => none,limits := ⟨⟨100,100⟩,⟨100,100⟩⟩,
  methodKey := fun i m => i ++ "." ++ m }

/-! ## 論理の証明書

受理の例は、呼出しの結果の等号 `characterCount(r) = List.length(cs)` と引数の長さの事実から、
目標の文字数を導く含意を要する。検査器が求めた問い合わせごとに反駁を探し、検査器の
`certificate.check` を通るものだけを渡す。証明書の検査は検査器が行うので、渡しても受理を広げない。
探索は `Surface/CheckedRangeEntryExamples.lean` と同じ形で、組み合わせる事実を三つまで試す。 -/

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let indices := facts.zipIdx.map Prod.snd
  let combined (terms : List (Nat × Int)) : Option Refutation := do
    let sum ← linearCombination keys.length facts terms
    if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
      some (.derive (.combine terms sum) (.closeLinear facts.length))
    else none
  indices.findSome? fun i => indices.findSome? fun j =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else (combined [(i, 1), (j, 1)]).orElse fun _ =>
      indices.findSome? fun k => combined [(i, 1), (j, 1), (k, 1)]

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

private def certified (m : CheckTables.Materials) : Check.Input :=
  let q := input m
  let queries := m.defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body
  { q with logicCertificates := fun path _ => queries.findSome? fun certificate => do
      let query ← certificate.query
      if query.path == path then queryProof query else none }

private theorem fromCharacters_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.fromCharacters" =
      some StandardStringOrdinaryResponse.FromCharacters.signature := rfl
/-- 型引数の無い組込みの呼出しは、判定の内部行の収集で公開の判定の名前と照らされる。
`String.fromCharacters` は公開の判定ではないので、照合は内部行を作らない。字面の照合を
`cbv` が文字列の比較で辿らないよう、同じ結論を先に示して使う。 -/
private theorem fromCharacters_not_predicate :
    PredicateCalls.apiOfName "String.fromCharacters" = none := by
  first | rfl | decide
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] fromCharacters_lookup fromCharacters_not_predicate

/-- 非計算的な標準表の実入口を簡約してから #guard で評価する。 -/
elab "from_characters_entry% " "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. => return e
  | .step value .. => return value

-- リテラルの列の受理の例は置かない。呼出しの結果を閉じるとき、リテラルの列の長さ3の事実が
-- 文字数の問い合わせの前提に入らない（前提は `characterCount(r) = List.length(cs)` だけ）。
-- 長さを渡す閉じ方は検査器の規則の側の事柄なので、この例のモジュールでは扱わない。

-- 同じ入力で、バイト数が3という主張を拒否する（`é` を含むので実際のバイト数は4）。
#guard from_characters_entry% (match CheckAccept.checkProgramAccepted
    (certified (literalMaterial true)) required (literalMaterial true).program with
  | .error (.typing error) => error.kind == .rejected
  | _ => false)

-- 引数の長さの篩からも、結果の文字数3を受理する。
#guard from_characters_entry% ((CheckAccept.checkProgramAccepted
  (certified (parameterMaterial false)) required (parameterMaterial false).program).toBool)

-- 文字数の等号からバイト数の等号を導かない。
#guard from_characters_entry% (match CheckAccept.checkProgramAccepted
    (certified (parameterMaterial true)) required (parameterMaterial true).program with
  | .error (.typing error) => error.kind == .rejected
  | _ => false)

-- 引数の位置でも、文字数が cs の長さに一致する値なら渡せる。
#guard from_characters_entry% ((CheckAccept.checkProgramAccepted
  (certified (consumerMaterial false)) required (consumerMaterial false).program).toBool)

-- 引数の期待型から、バイト数が cs の長さに一致するという事実を出どころへ加えない。
#guard from_characters_entry% (match CheckAccept.checkProgramAccepted
    (certified (consumerMaterial true)) required (consumerMaterial true).program with
  | .error (.typing error) => error.kind == .rejected
  | _ => false)

end
end Benitoite.Release.Refinement.Surface.FromCharactersEntryExamples
