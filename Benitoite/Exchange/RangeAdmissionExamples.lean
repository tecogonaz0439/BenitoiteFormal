import Benitoite.Exchange.OpenRangeAdmission
import Benitoite.Release.Refinement.Surface.CheckOpenArgumentLeaves
import Benitoite.Release.Refinement.ScopeSignatures
import Benitoite.Release.Refinement.Surface.CheckArguments

/-! # 交換層の範囲許容と署名の種類・個数の境界

実入口の JSON による再現は、処理系が書き出した保存入力で行う。ここでは共通経路を全14行で確認する。
-/
namespace Benitoite.Exchange.RangeAdmissionExamples
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface

private def input : BuiltinInput where
  group := "golden"
  name := "range-admission"
  prims := []
  effects := []
  resources := []
  dataDecls := []
  summaries := []
  statePure := []
  supplementalData := []
  supplementalPrims := []
  effKinds := []
  valKinds := []
  admitsR := (ScopeSignatures.entries.filter (fun (_, s) => !s.rkinds.isEmpty)).map fun (n, _) =>
    ⟨n, if n == "Scope.widenPathIn" || n == "Http.widenRequestIn" then .covers 0 1 else .any⟩
  valContents := []

private def accepted (n : String) (rs : List RangeExpr) : Bool :=
  match ScopeSignatures.entries.lookup n with
  | none => false
  | some s => CheckArguments.rangeAdmissible (admitsRDecOf input) n s rs

-- File の六行・path の検査二行・射影は、三つの形を同じ経路で許す。
#guard ["File.readTextIn", "File.readBytesIn", "File.writeTextIn", "File.appendTextIn",
    "File.writeBytesIn", "File.appendBytesIn", "Scope.checkPathIn", "Scope.checkPathInAt",
    "Scope.pathInValue"].all fun n =>
  ([.path (.exact ["data", "a"]), .based .root (.exact ["a"]), .secrets] : List RangeExpr).all
    fun r => accepted n [r] && !accepted n [] && !accepted n [r, r] &&
      !accepted n [.host (.name (.exact ["example", "com"]))]

-- Http の三行は endpoint を許し、path の起点付き・secrets は種類の違いで拒否する。
private def endpoint : RangeExpr := .endpoint ⟨.name (.exact ["example", "com"]), ⟨443,443⟩⟩
#guard ["Http.sendIn", "Http.checkRequestIn", "Http.requestInValue"].all fun n =>
  accepted n [endpoint] && !accepted n [.based .root (.exact ["a"])] &&
    !accepted n [.secrets] && !accepted n [] && !accepted n [endpoint, endpoint]

-- 拡大は同一起点と secrets、Top を扱い、逆向き・起点違い・形の混同を拒否する。
private def inner : RangeExpr := .based .root (.exact ["a", "b"])
private def outer : RangeExpr := .based .root (.tree ["a"])
#guard accepted "Scope.widenPathIn" [inner, outer] &&
  accepted "Scope.widenPathIn" [.secrets, .secrets] &&
  accepted "Scope.widenPathIn" [.secrets, .top] &&
  accepted "Scope.widenPathIn" [inner, .top] &&
  !accepted "Scope.widenPathIn" [outer, inner] &&
  !accepted "Scope.widenPathIn" [inner, .based .cwd (.tree ["a"])] &&
  !accepted "Scope.widenPathIn" [.secrets, outer] &&
  !accepted "Scope.widenPathIn" [inner, .path (.tree ["a"])] &&
  !accepted "Scope.widenPathIn" [inner] &&
  !accepted "Scope.widenPathIn" [endpoint, endpoint]

#guard accepted "Http.widenRequestIn" [endpoint, endpoint] &&
  accepted "Http.widenRequestIn" [endpoint, .top] &&
  !accepted "Http.widenRequestIn" [endpoint] &&
  !accepted "Http.widenRequestIn" [inner, outer] &&
  !accepted "Http.widenRequestIn" [.secrets, .secrets]

-- 交換の同じ構成表で、開いた列の個数・種類と被覆の向きを保つ。
private def acceptedOpen (ks : List Scope.Domain.Kind) (n : String) (xs : List RangeIx) : Bool :=
  match ScopeSignatures.entries.lookup n with
  | none => false
  | some s =>
    let B := builtinsOf input [] []
    CheckOpenArguments.rangeArguments ks xs s.rkinds &&
      CheckOpenArguments.ranges (.checkedCustom B (openRangeAdmissionOf input [] [])) (admitsRDecOf input) n s xs

#guard acceptedOpen [.path] "Scope.checkPathInAt" [.rvar 0] &&
  !acceptedOpen [.path] "Scope.checkPathInAt" [] &&
  !acceptedOpen [.path] "Scope.checkPathInAt" [.rvar 0, .rvar 0] &&
  !acceptedOpen [.path] "Scope.checkPathInAt" [.rvar 1] &&
  !acceptedOpen [.endpoint] "Scope.checkPathInAt" [.rvar 0]

#guard acceptedOpen [.path, .path] "Scope.widenPathIn" [.rvar 0, .rvar 0] &&
  acceptedOpen [.path, .path] "Scope.widenPathIn" [.rvar 1, .rvar 1] &&
  acceptedOpen [.path] "Scope.widenPathIn" [.rvar 0, .fixed .top] &&
  !acceptedOpen [.path, .path] "Scope.widenPathIn" [.rvar 0, .rvar 1] &&
  !acceptedOpen [.path, .path] "Scope.widenPathIn" [.rvar 1, .rvar 0]

end Benitoite.Exchange.RangeAdmissionExamples
