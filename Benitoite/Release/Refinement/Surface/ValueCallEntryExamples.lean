import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMethodRangeExamples
import Benitoite.Release.Refinement.Surface.CheckOperationRangeExamples

/-! # 値を保持する呼び出しの頭と引数配置を実入口で確認する

名前付きの引数はソース順に抽出し、宣言順に並べて具体化する。
範囲と辞書は通常の宣言・実装の表から検査する（設計書 01-12「Calls」）。
-/
namespace Benitoite.Release.Refinement.Surface.ValueCallEntryExamples
noncomputable section
open CheckTables

private def unit : Ty := .base .unit
private def bool : Ty := .base .boolean
private def int : Ty := .base .integer
private def accept : CheckAccept.AcceptInput :=
  { ok := "Ok", rules := fun _ => none, limits := ⟨⟨100,100⟩,⟨100,100⟩⟩,
    methodKey := fun i m => i ++ "." ++ m }

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Expr)
    (ks : List Scope.Domain.Kind := []) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret,
    eff := Eff.empty, rangeParams := ks, body := .last body }

/-- 空の組込み制約だけを満たす通常の有限表を、辞書の代表にも使う。 -/
private def baseInput : Check.Input :=
  let limit := 1000
  { CheckMethodRangeExamples.input with
    builtinSource := .custom {CheckMethodRangeExamples.builtins with sat := fun _ _ p => p = {}},
    satDec := fun _ _ p => !p.equality && !p.key
    proofSteps := limit
    functionSteps := fun _ => limit
    methodSteps := fun _ _ => limit }

private def accepted (materials : Materials) : Bool :=
  (CheckAccept.checkProgramAccepted (materials.input baseInput)
    accept materials.program).toBool

/-- 異なる型の二引数で、ソース順と宣言順を区別する。 -/
private def ordered : Def := definition ["flag", "value"] [bool, unit] bool (.local 1)
private def reordered (positions : List Nat) : Expr :=
  .call (.funName "ordered" [] []) [some "value", some "flag"] positions
    (.cons .unit (.cons (.literal (.boolean true)) .nil))
private def named (positions : List Nat) : Materials :=
  { defs := [("ordered", ordered), ("main", definition [] [] bool (reordered positions))] }

-- CallOk と E_CallDirectValues: 異なる型を持つ引数を宣言順へ並べる。誤った位置・重複を拒否する。
#guard accepted (named [1,0])
#guard !(accepted (named [0,1]))
#guard !(accepted (named [1,1]))

/-- メソッドの頭は辞書を受け取り、範囲を同じ列で具体化する。 -/
private def methodCaller (ks : List Scope.Domain.Kind) (ix : RangeIx) (ranges : List RangeIx) : Def :=
  definition ["dictionary", "path"] [.dict "Paths" unit, CheckMethodRangeExamples.pathTy ix]
    (CheckMethodRangeExamples.pathTy ix)
    (.call (.methName (.local 1) "id" [] [] [] ["path"]
      [CheckMethodRangeExamples.pathTy ix] (CheckMethodRangeExamples.pathTy ix) Eff.empty ranges) [some "path"] [0] (.cons (.local 0) .nil)) ks
private def methodMaterials (ks : List Scope.Domain.Kind) (ix : RangeIx) (ranges : List RangeIx) : Materials :=
  { CheckMethodRangeExamples.materials with defs := [("main", methodCaller ks ix ranges)] }

-- CallHeadTy.methRanges / E_CallDirectValues: 閉じた RangesFit と開いた同じ Instance を保つ。
#guard accepted (methodMaterials [] (.fixed .top) [.fixed .top])
#guard accepted (methodMaterials [.path] (.rvar 0) [.rvar 0])
#guard !(accepted (methodMaterials [] (.fixed .top) []))
#guard !(accepted (methodMaterials [.host] (.fixed .top) [.rvar 0]))

/-- 関数の宣言の範囲列も、閉じた呼び出しと開いた呼び出しで保つ。 -/
private def rangeIdentity : Def :=
  definition ["path"] [CheckMethodRangeExamples.pathTy (.rvar 0)]
    (CheckMethodRangeExamples.pathTy (.rvar 0)) (.local 0) [.path]
private def rangeFunction (ks : List Scope.Domain.Kind) (ix : RangeIx) (ranges : List RangeIx) : Materials :=
  { defs := [("identity", rangeIdentity),
      ("main", definition ["path"] [CheckMethodRangeExamples.pathTy ix]
        (CheckMethodRangeExamples.pathTy ix)
        (.call (.funName "identity" [] [] ranges) [none] [0] (.cons (.local 0) .nil)) ks)] }

-- CallHeadTy.fn / RangesFit: 同じ範囲変数を引数と結果へ具体化し、個数・種類の誤りを拒否する。
#guard accepted (rangeFunction [] (.fixed .top) [.fixed .top])
#guard accepted (rangeFunction [.path] (.rvar 0) [.rvar 0])
#guard !(accepted (rangeFunction [] (.fixed .top) []))
#guard !(accepted (rangeFunction [.host] (.fixed .top) [.rvar 0]))

/-- 外部の宣言は篩付きの後続引数を持つ。 -/
private def externalSignature : ExternalSignature :=
  ⟨⟨0⟩, "same", [], [],
    .param "x" int (.param "y" (.refined int (.eq (.var 0) (.var 1))) (.done unit Eff.empty)), []⟩
private def externalCall (second : Expr) : Expr :=
  .call (.externalName ⟨0⟩ []) [some "y", some "x"] [1,0]
    (.cons second (.cons (.local 0) .nil))
private def externalMaterials (second : Expr) (ks : List Scope.Domain.Kind := []) : Materials :=
  { defs := [("main", definition ["other", "x"] [int,int] unit (externalCall second) ks)],
    externals := [(.function ⟨0⟩, .function ⟨0⟩ externalSignature)] }

-- E_CallExternalValues: 元の同じ実値で後続の等号を満たす。無関係の値へは広げない。
#guard accepted (externalMaterials (.local 0))
#guard !(accepted (externalMaterials (.local 1)))
#guard accepted (externalMaterials (.local 0) [.path])
#guard !(accepted (externalMaterials (.local 1) [.path]))

/-- 辞書付きの関数も、公開の引数位置の前に辞書を置く。 -/
private def marker : ClassMaterial := ⟨.value, [], []⟩
private def identity : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["value"], params := [.tvar 0],
    ret := .tvar 0, eff := Eff.empty, dictParams := [("Marker",0)], body := .last (.local 0) }
private def dictCall (dictionary : Nat) : Expr :=
  .call (.funDicts "identity" [unit] [] [.local dictionary] ["value"] [unit] unit Eff.empty)
    [some "value"] [0] (.cons (.local 0) .nil)
private def dictMaterials (dictionary : Nat) : Materials :=
  { defs := [("identity", identity),
      ("main", definition ["dictionary","value"] [.dict "Marker" unit,unit] unit (dictCall dictionary))],
    classes := [("Marker", marker)] }

-- CallHeadTy.fnDicts / DictEv.toValList: 辞書は先頭、位置表は公開引数だけに適用する。
#guard accepted (dictMaterials 1)
#guard !(accepted (dictMaterials 0))

/-- 操作も同じ辞書の前置を使い、効果は宣言した Source のままにする。 -/
private def operation : OpDecl :=
  { eff := "Source", tparams := [{}], names := ["dictionary","value"], params := [.dict "Marker" (.tvar 0),.tvar 0],
    ret := .tvar 0, dictParams := [("Marker",0)] }
private def operationMaterials (dictionary : Nat) : Materials :=
  { defs := [("main", {definition ["dictionary","value"] [.dict "Marker" unit,unit] unit
        (.call (.opDicts "fetch" [unit] [.local dictionary] ["value"] [unit] unit Eff.empty)
          [some "value"] [0] (.cons (.local 0) .nil)) with eff := (.mk (fun a => decide (a = .name "Source" (.fixed .top))) [])})],
    classes := [("Marker",marker)], ops := [("fetch",operation)], effects := [("Source",["fetch"])] }

private def acceptedOperation (dictionary : Nat) : Bool :=
  let m := operationMaterials dictionary
  (CheckAccept.checkProgramAccepted (m.input {baseInput with formation := CheckOperationRangeExamples.input.formation}) accept m.program).toBool

-- CallHeadTy.opDictsRanges: 辞書を省略せず、引数と効果も検査する。
#guard acceptedOperation 1
#guard !(acceptedOperation 0)

/-- 非値を先に書いても、最後の参照だけを宣言順へ並べる。 -/
private def mixedNamed (positions : List Nat) : Materials :=
  { defs := [("ordered", ordered), ("main", definition [] [] bool
      (.call (.funName "ordered" [] []) [some "value", some "flag"] positions
        (.cons (.paren .unit) (.cons (.literal (.boolean true)) .nil))))] }

-- E_CallDirect / CallOk: 元の引数数で並べ、非値一個だけを束縛する。
#guard accepted (mixedNamed [1,0])
#guard !(accepted (mixedNamed [0,1]))
#guard !(accepted (mixedNamed [1,1]))

/-- 非値の結果の等号は、呼ぶ関数の宣言した契約から得る。 -/
private def sameValue : Def := definition ["x"] [int]
  (.refined int (.eq (.var 0) (.var 1))) (.local 0)
private def mixedExternal (index : Nat) (ks : List Scope.Domain.Kind := []) : Materials :=
  let second : Expr := .call (.funName "sameValue" [] []) [some "x"] [0] (.cons (.local index) .nil)
  { (externalMaterials second ks) with defs := [("sameValue",sameValue),
    ("main",definition ["other","x"] [int,int] unit (externalCall second) ks)] }

-- E_CallExternal: 非値の y は一度評価し、値の x は元の値のまま依存先に使う。
#guard accepted (mixedExternal 0)
#guard !(accepted (mixedExternal 1))
#guard accepted (mixedExternal 0 [.path])
#guard !(accepted (mixedExternal 1 [.path]))

/-- 辞書の根拠は引数の評価で束縛し直さず、追加した束縛の下へ移す。 -/
private def mixedDictCall (dictionary : Nat) : Materials :=
  { (dictMaterials dictionary) with defs := [("identity", identity),
    ("main", definition ["dictionary","value"] [.dict "Marker" unit,unit] unit
      (.call (.funDicts "identity" [unit] [] [.local dictionary] ["value"] [unit] unit Eff.empty)
        [some "value"] [0] (.cons (.paren (.local 0)) .nil)))] }

-- E_CallDirect / CallHeadTy.fnDicts: 評価する引数と辞書の位置を混同しない。
#guard accepted (mixedDictCall 1)
#guard !(accepted (mixedDictCall 0))

/-- メソッドでも値の path と非値の flag を混在させ、同じ範囲を結果へ保つ。 -/
private def mixedRangeMethod : MethSig :=
  ⟨[], 0, ["path","flag"], [CheckMethodRangeExamples.pathTy (.rvar 0),bool],
    CheckMethodRangeExamples.pathTy (.rvar 0), Eff.empty, [.path]⟩
private def mixedMethod (ks : List Scope.Domain.Kind) (ix : RangeIx) (ranges : List RangeIx) : Materials :=
  { classes := [("MixPaths", ⟨.value, [], [("choose",mixedRangeMethod)]⟩)],
    defs := [("main", definition ["dictionary","path","flag"]
      [.dict "MixPaths" unit,CheckMethodRangeExamples.pathTy ix,bool]
      (CheckMethodRangeExamples.pathTy ix)
      (.call (.methName (.local 2) "choose" [] [] [] ["path","flag"]
        [CheckMethodRangeExamples.pathTy ix,bool] (CheckMethodRangeExamples.pathTy ix) Eff.empty ranges) [some "path",some "flag"] [0,1]
        (.cons (.local 1) (.cons (.paren (.local 0)) .nil))) ks)] }

-- E_CallDirect / CallHeadTy.methRanges: 非値一個だけを束縛し、辞書と範囲を保つ。
#guard accepted (mixedMethod [] (.fixed .top) [.fixed .top])
#guard !(accepted (mixedMethod [] (.fixed .top) []))
#guard accepted (mixedMethod [.path] (.rvar 0) [.rvar 0])
#guard !(accepted (mixedMethod [.host] (.fixed .top) [.rvar 0]))

/-- 後続引数の関数の引数型が、最初の値引数を参照する。 -/
private def sameArgument : Ty := .refined int (.eq (.var 0) (.var 1))
private def usesArgument : Ty := .fn ["value"] [sameArgument] unit Eff.empty
private def higherOrder (argument : Expr) : Materials :=
  { defs := [("consume", definition ["x", "f"] [int, usesArgument] unit .unit),
    ("main", definition ["x", "f"] [int, usesArgument] unit
      (.call (.funName "consume" [] []) [some "x",some "f"] [0,1]
        (.cons argument (.cons (.paren (.local 0)) .nil))))] }

-- E_CallDirect / ValsTel: スロットを参照する篩が逆変の位置にあっても、元の依存先を保つ。
#guard accepted (higherOrder (.local 1))
#guard !(accepted (higherOrder (.literal (.integer ⟨0, by decide⟩))))

/-- 間接呼出しとパイプ・穴のある部分適用は、既存の規則を使う。 -/
private def identityUnit : Def := definition ["value"] [unit] unit (.local 0)
private def legacy (expression : Expr) (ret : Ty := unit) : Materials :=
  { defs := [("identity", identityUnit), ("main", definition [] [] ret expression)] }
private def identityHead : Expr := .funName "identity" [] []

-- E_PipeCallDirect / E_PartialCallDirect / E_Call: 全値分岐への対象拡大はしない。
#guard accepted (legacy (.pipe .unit identityHead))
#guard accepted (legacy (.partialCall identityHead ["value"] (.hole none 0 unit .nil) unit Eff.empty)
  (.fn ["value"] [unit] unit Eff.empty))
#guard accepted (legacy (.call (.paren identityHead) [none] [0] (.cons .unit .nil)))
#guard !(accepted (legacy (.call (.paren identityHead) [none] [0] (.cons (.literal (.boolean true)) .nil))))

-- E_Resume: 既存の操作の節内の resume を含む同じプログラムで受理する。
#guard (let m : Materials :=
  { defs := [("main", CheckOperationRangeExamples.caller [.host] (.rvar 0))],
    ops := [("fetch",CheckOperationRangeExamples.operation)], effects := [("Source",["fetch"])] }
  (CheckAccept.checkProgramAccepted (m.input {baseInput with formation := CheckOperationRangeExamples.input.formation}) accept m.program).toBool)

end
end Benitoite.Release.Refinement.Surface.ValueCallEntryExamples
