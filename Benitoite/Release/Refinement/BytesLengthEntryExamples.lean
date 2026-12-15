import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # Bytes と String の長さ・相互変換の精密な行を実入口が使う局所の例

合成した標準表の p125・p129・p135・p295・p298（`StandardBytesPreciseResponse.signature`）は、
結果と入力との長さの関係を返す。`checkProgramAccepted` がこれらの行を読み、関係から導ける主張を
受理し、関係を越える主張を拒否することを確かめる。拒否の例は型検査の `rejected` に限り、
予算不足の `unknown` を成功と数えない。

受理の例は引数の篩から作る。リテラルの列とリテラルの文字列は拒否の例にだけ使う（呼出しの結果を
閉じるとき、リテラルの列の長さの事実が問い合わせの前提に入らないため）。 -/
namespace Benitoite.Release.Refinement.Surface.BytesLengthEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxHeartbeats 4000000

/-- 型引数の無い組込みの一引数の呼出し。 -/
private def prim (name arg : String) (e : Expr) : Expr :=
  .call (.primName name [] [] []) [some arg] [0] (.cons e .nil)

/-- 一つの関数だけを持つ材料。 -/
private def single (name : String) (names : List String) (params : List Ty) (ret : Ty) (body : Expr) :
    CheckTables.Materials := {defs := [
  (name,{
    tparams := [],neffs := 0,names := names,params := params,ret := ret,eff := Eff.empty,
    body := .last body})]}

/-- 文字数3の篩を持つ文字列から、`measure` の名前の組込みで数えて、結果が3だと主張する。
`function count(s: String{v | String.characterCount(v) = 3}) -> Integer{r | r = 3}`。 -/
private def charactersMaterial (name : String) : CheckTables.Materials :=
  single "count" ["s"] [.refined (.base .string) (.eq (.measure .stringCharacters (.var 0)) (.integer 3))]
    (.refined (.base .integer) (.eq (.var 0) (.integer 3))) (prim name "s" (.local 0))

/-- バイト数4の篩を持つ文字列から数えて、結果が4だと主張する。
`function count(s: String{v | String.byteLength(v) = 4}) -> Integer{r | r = 4}`。 -/
private def stringBytesMaterial (name : String) : CheckTables.Materials :=
  single "count" ["s"] [.refined (.base .string) (.eq (.measure .stringBytes (.var 0)) (.integer 4))]
    (.refined (.base .integer) (.eq (.var 0) (.integer 4))) (prim name "s" (.local 0))

/-- `é` を含むリテラルの文字列のバイト数を3だと主張する（実際は4）。
`function count() -> Integer{r | r = 3}`、本体は `String.byteLength(s: "aéc")`。 -/
private def literalStringMaterial : CheckTables.Materials :=
  single "count" [] [] (.refined (.base .integer) (.eq (.var 0) (.integer 3)))
    (prim "String.byteLength" "s" (.literal (.string "aéc")))

/-- 長さ2の篩を持つ Bytes の長さを `bound` だと主張する。
`function size(b: Bytes{v | Bytes.length(v) = 2}) -> Integer{r | r = bound}`。 -/
private def bytesLengthMaterial (bound : Int) : CheckTables.Materials :=
  single "size" ["b"] [.refined .bytes (.eq (.measure .bytesLength (.var 0)) (.integer 2))]
    (.refined (.base .integer) (.eq (.var 0) (.integer bound))) (prim "Bytes.length" "b" (.local 0))

/-- 長さ3の篩を持つ byte の列から作った Bytes の長さを `bound` だと主張する。
`function make(bs: List[Byte]{v | List.length(v) = 3}) -> Bytes{r | Bytes.length(r) = bound}`。 -/
private def fromListMaterial (bound : Int) : CheckTables.Materials :=
  single "make" ["bs"] [.refined (.list (.base .byte)) (.eq (.measure .listLength (.var 0)) (.integer 3))]
    (.refined .bytes (.eq (.measure .bytesLength (.var 0)) (.integer bound)))
    (prim "Bytes.fromList" "bs" (.local 0))

/-- 長さ3のリテラルの列から作った Bytes の長さを2だと主張する（実際は3）。
`function make() -> Bytes{r | Bytes.length(r) = 2}`、本体は `Bytes.fromList(bs: [1, 2, 3])`。 -/
private def literalListMaterial : CheckTables.Materials :=
  single "make" [] [] (.refined .bytes (.eq (.measure .bytesLength (.var 0)) (.integer 2)))
    (prim "Bytes.fromList" "bs" (.list (.base .byte) (.cons (.literal (.byte 1))
      (.cons (.literal (.byte 2)) (.cons (.literal (.byte 3)) .nil)))))

/-- 長さ2の篩を持つ Bytes から作った列の長さを `bound` だと主張する。
`function bytes(b: Bytes{v | Bytes.length(v) = 2}) -> List[Byte]{r | List.length(r) = bound}`。 -/
private def toListMaterial (bound : Int) : CheckTables.Materials :=
  single "bytes" ["b"] [.refined .bytes (.eq (.measure .bytesLength (.var 0)) (.integer 2))]
    (.refined (.list (.base .byte)) (.eq (.measure .listLength (.var 0)) (.integer bound)))
    (prim "Bytes.toList" "b" (.local 0))

/-- callback の引数の篩は、先行する引数のスロットを参照する（逆変の位置）。`other` が偽なら bs、
真なら cs の長さを参照する。本体は bs から作る。
`function consume(bs: List[Byte], cs: List[Byte], f: function(value: Bytes{r | Bytes.length(r) = List.length(bs)}) -> Integer) -> Integer`
（`other` が真なら `List.length(cs)`）、本体は `f(value: Bytes.fromList(bs: bs))`。 -/
private def fromListConsumerMaterial (other : Bool) : CheckTables.Materials :=
  single "consume" ["bs","cs","f"]
    [.list (.base .byte),.list (.base .byte),.fn ["value"]
      [.refined .bytes (.eq (.measure .bytesLength (.var 0))
        (.measure .listLength (.var (if other then 1 else 2))))] (.base .integer) Eff.empty]
    (.base .integer) (.call (.local 0) [some "value"] [0] (.cons (prim "Bytes.fromList" "bs" (.local 2)) .nil))

/-- callback の引数の篩は、先行する s の文字数を参照する（逆変の位置）。本体は `name` の組込みで数える。
`function consume(s: String, f: function(value: Integer{r | r = String.characterCount(s)}) -> Integer) -> Integer`、
本体は `f(value: <name>(s: s))`。 -/
private def countConsumerMaterial (name : String) : CheckTables.Materials :=
  single "consume" ["s","f"]
    [.base .string,.fn ["value"]
      [.refined (.base .integer) (.eq (.var 0) (.measure .stringCharacters (.var 1)))] (.base .integer) Eff.empty]
    (.base .integer) (.call (.local 0) [some "value"] [0] (.cons (prim name "s" (.local 1)) .nil))

private def input (name : String) (m : CheckTables.Materials) : Check.Input := m.input {
  D := m.declarations,builtinSource := .standard m.program.declarations.core,
  opPrim := fun _ _ => none,formation := {atoms := [],ctors := fun _ => []},proofSteps := 1000,
  satDec := fun _ _ p => !p.equality && !p.key,
  admitsDec := fun b _ ts => decide (b = name ∧ ts.length = 0) }

private def required : CheckAccept.AcceptInput := {
  ok := "Ok",rules := fun _ => none,limits := ⟨⟨100,100⟩,⟨100,100⟩⟩,
  methodKey := fun i m => i ++ "." ++ m }

/-! ## 論理の証明書

受理の例は、呼出しの結果の等号と引数の篩の事実から目標を導く含意を要する。検査器が求めた
問い合わせごとに反駁を探し、検査器の `certificate.check` を通るものだけを渡す。証明書の検査は
検査器が行うので、渡しても受理を広げない。探索は `StringFromCharactersEntryExamples.lean` と
同じ形で、組み合わせる事実を三つまで試す。 -/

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

private def certified (name : String) (m : CheckTables.Materials) : Check.Input :=
  let q := input name m
  let queries := m.defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body
  { q with logicCertificates := fun path _ => queries.findSome? fun certificate => do
      let query ← certificate.query
      if query.path == path then queryProof query else none }

/-- 受理されるか。 -/
private def accepts (name : String) (m : CheckTables.Materials) : Bool :=
  (CheckAccept.checkProgramAccepted (certified name m) required m.program).toBool

/-- 型検査の `rejected` で拒否されるか（予算不足の `unknown` は数えない）。 -/
private def rejects (name : String) (m : CheckTables.Materials) : Bool :=
  match CheckAccept.checkProgramAccepted (certified name m) required m.program with
  | .error (.typing error) => error.kind == .rejected
  | _ => false

/-! ## 実表の参照と、判定の名前でないことの補題

`cbv` が `StandardModel.builtins` を開かず、五つの名前の署名だけを書き換えで読むようにする。
型引数の無い組込みの呼出しは判定の内部行の収集で公開の判定の名前（`PredicateCalls.apiOfName`）と
照らされる。五つの名前はどれも判定ではないので、字面の照合を文字列の比較で辿らないよう、
同じ結論を先に示して使う。 -/

private theorem byteLength_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.byteLength" =
      some (StandardBytesPreciseResponse.signature .stringBytes) := rfl
private theorem characterCount_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.characterCount" =
      some (StandardBytesPreciseResponse.signature .stringCharacters) := rfl
private theorem bytesLength_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Bytes.length" =
      some (StandardBytesPreciseResponse.signature .bytesLength) := rfl
private theorem fromList_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Bytes.fromList" =
      some (StandardBytesPreciseResponse.signature .bytesFromList) := rfl
private theorem toList_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Bytes.toList" =
      some (StandardBytesPreciseResponse.signature .bytesToList) := rfl

private theorem byteLength_not_predicate : PredicateCalls.apiOfName "String.byteLength" = none := by
  first | rfl | decide
private theorem characterCount_not_predicate :
    PredicateCalls.apiOfName "String.characterCount" = none := by
  first | rfl | decide
private theorem bytesLength_not_predicate : PredicateCalls.apiOfName "Bytes.length" = none := by
  first | rfl | decide
private theorem fromList_not_predicate : PredicateCalls.apiOfName "Bytes.fromList" = none := by
  first | rfl | decide
private theorem toList_not_predicate : PredicateCalls.apiOfName "Bytes.toList" = none := by
  first | rfl | decide

attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] byteLength_lookup characterCount_lookup bytesLength_lookup fromList_lookup
  toList_lookup byteLength_not_predicate characterCount_not_predicate bytesLength_not_predicate
  fromList_not_predicate toList_not_predicate

/-- 非計算的な標準表の実入口を簡約してから #guard で評価する。 -/
elab "bytes_entry% " "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. => return e
  | .step value .. => return value

/-! ## String.characterCount と String.byteLength -/

-- 文字数の篩から、文字数の結果が3であることを受理する。
#guard bytes_entry% (accepts "String.characterCount" (charactersMaterial "String.characterCount"))

-- 文字数の篩から、バイト数の結果が3であることを導かない。
#guard bytes_entry% (rejects "String.byteLength" (charactersMaterial "String.byteLength"))

-- バイト数の篩から、バイト数の結果が4であることを受理する。
#guard bytes_entry% (accepts "String.byteLength" (stringBytesMaterial "String.byteLength"))

-- バイト数の篩から、文字数の結果が4であることを導かない。
#guard bytes_entry% (rejects "String.characterCount" (stringBytesMaterial "String.characterCount"))

-- `é` を含むリテラルの文字列のバイト数を3とする主張を拒否する（実際は4）。
#guard bytes_entry% (rejects "String.byteLength" literalStringMaterial)

-- 引数の位置でも、s の文字数に等しい値なら渡せる。
-- この組の二件は、実入口の式を簡約する `cbv` の段数が既定の上限（100,000）を超えるので、上限だけを
-- 上げる。検査器の予算（`proofSteps`）と判定は変えない。
set_option cbv.maxSteps 2000000 in
#guard bytes_entry% (accepts "String.characterCount" (countConsumerMaterial "String.characterCount"))

-- 引数の期待型から、バイト数が s の文字数に等しいという事実を出どころへ加えない。
set_option cbv.maxSteps 2000000 in
#guard bytes_entry% (rejects "String.byteLength" (countConsumerMaterial "String.byteLength"))

/-! ## Bytes.length -/

-- 長さ2の篩から、結果が2であることを受理する。
#guard bytes_entry% (accepts "Bytes.length" (bytesLengthMaterial 2))

-- 長さ2の篩から、結果が3であることを導かない。
#guard bytes_entry% (rejects "Bytes.length" (bytesLengthMaterial 3))

/-! ## Bytes.fromList -/

-- 長さ3の列から作った Bytes の長さが3であることを受理する。
#guard bytes_entry% (accepts "Bytes.fromList" (fromListMaterial 3))

-- 長さ3の列から作った Bytes の長さが4であることを導かない。
#guard bytes_entry% (rejects "Bytes.fromList" (fromListMaterial 4))

-- 長さ3のリテラルの列から作った Bytes の長さを2とする主張を拒否する。
#guard bytes_entry% (rejects "Bytes.fromList" literalListMaterial)

-- 引数の位置でも、長さが bs の長さに等しい Bytes なら渡せる。
#guard bytes_entry% (accepts "Bytes.fromList" (fromListConsumerMaterial false))

-- 引数の期待型が別の引数 cs の長さを参照するなら、bs から作った Bytes を渡せない。
#guard bytes_entry% (rejects "Bytes.fromList" (fromListConsumerMaterial true))

/-! ## Bytes.toList -/

-- 長さ2の Bytes から作った列の長さが2であることを受理する。
#guard bytes_entry% (accepts "Bytes.toList" (toListMaterial 2))

-- 長さ2の Bytes から作った列の長さが3であることを導かない。
#guard bytes_entry% (rejects "Bytes.toList" (toListMaterial 3))

end
end Benitoite.Release.Refinement.Surface.BytesLengthEntryExamples
