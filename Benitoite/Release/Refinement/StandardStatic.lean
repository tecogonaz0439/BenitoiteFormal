import Benitoite.Release.Refinement.StandardModelSignatures
import Benitoite.Release.Refinement.StandardData
import Benitoite.Release.Refinement.Surface.Syntax

/-! # 標準の静的な宣言の有限表

検査と結合が読む標準宣言の材料を、正規の鍵と宣言順で保持する。入力内の束縛番号は交換側の参照表で扱う。
（設計書 07-04「Correspondence with 01-12」）
-/
namespace Benitoite.Release.Refinement.StandardStatic

/-- 同じ綴りを持ちうる宣言を、交換で参照する種別で区別する。 -/
inductive KeyKind where
  | function | implementation | «class» | method | super
  | data | constructor | opaque | constant | alias | accessor | tester
  | primitive | operation | effect
  deriving DecidableEq, Repr

/-- 正規鍵。メソッドと super の本体の鍵は実装を所有者とする。 -/
structure Key where
  kind : KeyKind
  name : String
  deriving DecidableEq, Repr

/-- 同じ版と構成で採取した標準表の識別子。 -/
structure Identity where
  revision : Nat
  profile : String
  digest : String
  deriving DecidableEq, Repr

/-- 宣言順を持つ効果。`Fail` のエラー型は名前付きの効果原子と区別する。 -/
inductive EffectAtom where
  | atom (value : Atom)
  | failure (type : Ty)

/-- 引数と結果の型を先行する引数の下で読む有限の署名。行パラメータごとに NoFail の値を保持する。 -/
structure Signature where
  tparams : TypeCtx
  effParams : List Bool
  dictParams : List (ClassName × Nat)
  names : List String
  params : List Ty
  ret : Ty
  eff : List EffectAtom
  rangeParams : List Scope.Domain.Kind
  proofSteps : Option Nat

/-- 範囲の適格性を別に検査した上で適用する、有限の範囲引数の規則。 -/
inductive RangeAdmission where
  | any
  | covers (inner outer : Nat)
  deriving DecidableEq

/-- 操作所属と潜在効果から独立した実行区分。 -/
inductive Execution where
  | existing (kind : PrimKind)
  | resourceClose
  | resourceRequest
  deriving DecidableEq

/-- 静的な実行区分に対応する核の区分。 -/
def Execution.kind : Execution → PrimKind
  | .existing kind => kind
  | .resourceClose => .resourceClose
  | .resourceRequest => .resourceRequest

/-- 合成済みの署名は対応する定義を引く。採取する署名は ordered の制約も保持する。 -/
inductive PrimitiveSignature where
  | composed (primitive : StandardModel.Primitive)
  | declared (signature : Signature) (orderedParams : List Bool)

/-- `opEff` は操作の所属であり、起点発行は `issuerEff` に保持する。 -/
structure PrimitiveRow where
  signature : PrimitiveSignature
  execution : Execution
  opEff : Option EffName
  issuerEff : Option EffName
  shape : Scope.Signature.IOShape
  admitsR : Option RangeAdmission

/-- 演算子と型の組に対する、通常と精密の組込みの解決先。 -/
structure OperatorRow where
  op : String
  operand : Option Ty
  ordinary : PrimName
  precise : Option PrimName

/-- 組込み以外の標準の操作の宣言。 -/
structure OperationRow where
  signature : Signature
  effect : EffName
  declaredRange : RangeIx

/-- 操作と発行は別々の宣言順で保持する。空の `State` にも行を持つ。 -/
structure EffectRow where
  ops : List OpName
  issuers : List PrimName
  declaredRange : RangeIx
  kind : Option Scope.Domain.Kind

/-- ハンドラが参照する全所属。発行だけの列も元の行から引ける。 -/
def EffectRow.members (row : EffectRow) : List String := row.ops ++ row.issuers

/-- 対象の種類と保持する内容型は、資源であるかどうかと独立に保持する。 -/
structure OpaqueRow where
  arity : Nat
  isResource : Bool
  targetKind : Option Scope.Domain.Kind
  content : Option Ty

/-- 定数の宣言型と閉じた表層の本体。 -/
structure ConstantRow where
  type : Ty
  body : Surface.Expr

/-- 既存の核本体は署名と本体を同じ定義から引く。追加の本体は表層の検査材料を持つ。 -/
inductive FunctionRow where
  | core (body : StandardModel.Body)
  | surface (signature : Signature) (view : List DataName) (body : Surface.Block)
  | accessor (constructor : ConName) (field : Nat)
  | tester (constructor : ConName)

/-- クラスのメソッドと super は、それぞれ原宣言の順で保持する。 -/
structure ClassRow where
  argumentKind : TyKind
  methods : List (MethName × Signature)
  supers : List ClassName

/-- 実装が持つメソッド本体と、クラスにおける宣言の鍵。 -/
structure MethodBody where
  member : MethName
  bodyKey : String
  view : List DataName
  body : Surface.Block

/-- 実装が持つ super の辞書と、対応するクラスの鍵。 -/
structure SuperBody where
  cls : ClassName
  bodyKey : String
  dictionary : Surface.DictEv

/-- メソッドと super の本体の順序および所有者を保持する。 -/
structure ImplementationRow where
  signature : Surface.ImplSig
  methods : List MethodBody
  supers : List SuperBody

/-- 専用の判断で扱う `Fail` の効果と操作の鍵。 -/
structure FailureRow where
  effect : EffName
  operation : OpName

/-- 一つの構成の標準宣言。注釈の別名と対象外の在庫も元の鍵で保持する。 -/
structure Catalog where
  identity : Identity
  primitives : List (PrimName × PrimitiveRow)
  operators : List OperatorRow
  operations : List (OpName × OperationRow)
  effects : List (EffName × EffectRow)
  failure : FailureRow
  effectAliases : List (String × List EffName)
  dataTypes : List (DataName × DataRow)
  opaqueTypes : List (OpaqueName × OpaqueRow)
  aliases : List (String × Surface.AliasDecl)
  constants : List (String × ConstantRow)
  functions : List (FunName × FunctionRow)
  classes : List (ClassName × ClassRow)
  implementations : List (ImplName × ImplementationRow)
  outside : List (Key × String)

/-- 既存の全核本体の鍵を再利用する有限列。 -/
def coreFunctions : List (FunName × FunctionRow) :=
  StandardModel.Body.all.map fun body => (body.key, .core body)

/-- 既存の合成済みの署名の鍵と、その署名を供給する定義。 -/
def composedSignatures : List (PrimName × PrimitiveSignature) :=
  StandardModel.Primitive.all.map fun primitive => (primitive.name, .composed primitive)

/-- 標準側と結合先の双方が使う metadata の lookup。 -/
def Catalog.dataInfo (table : Catalog) (name : DataName) : Option DataVarianceDecl :=
  (table.dataTypes.lookup name).map DataRow.metadata

/-- 登録済みの空の列と未登録の効果を区別する所属の lookup。 -/
def Catalog.effectMembers (table : Catalog) (name : EffName) : Option (List String) :=
  (table.effects.lookup name).map EffectRow.members

end Benitoite.Release.Refinement.StandardStatic
