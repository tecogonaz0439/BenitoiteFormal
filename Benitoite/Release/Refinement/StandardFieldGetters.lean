import Benitoite.Release.Refinement.StandardSafeBodies

/-! # Range の三つの記録型の生成取得の本体

処理系は record の欄の取り出し（生成取得）に、受け取った記録の欄の観測との関係を結果の篩に持つ署名を与える
（整数の欄は `#0 = 欄`、列の欄は長さの等式。設計書 01-05「Records (first release)」）。合成表の旧核の取得の鍵
（`Benitoite.Range.CheckedInteger.minimum` など九行）は、この署名と、欄を一つ束縛する一腕の構成子パターンの本体
を持つ。本体は旧核の取得と同じであり、署名だけが篩付きの結果を持つ。型付けは合成表の本体の型付けの環境で示す
（`StandardSafe.Composed.field_getter_typed_of`）。 -/
namespace Benitoite.Release.Refinement.StandardSafe
open InternalContracts
noncomputable section

/-- 篩付きの結果を持つ九つの生成取得。欄が型パラメータである `CheckedIndex.element` は結果の篩を持たない。 -/
inductive FieldGetter where
  | integerMinimum | integerMaximum | integerValue
  | lengthMinimum | lengthMaximum | length | lengthValues
  | indexValues | index
  deriving DecidableEq

def FieldGetter.owner : FieldGetter → String
  | .integerMinimum | .integerMaximum | .integerValue => names.checkedInteger
  | .lengthMinimum | .lengthMaximum | .length | .lengthValues => names.checkedLength
  | .indexValues | .index => names.checkedIndex

def FieldGetter.context : FieldGetter → TypeCtx
  | .integerMinimum | .integerMaximum | .integerValue => []
  | _ => C

def FieldGetter.fields : FieldGetter → List Ty
  | .integerMinimum | .integerMaximum | .integerValue => [.base .integer,.base .integer,.base .integer]
  | .lengthMinimum | .lengthMaximum | .length | .lengthValues =>
    [.base .integer,.base .integer,.base .integer,.list (.tvar 0)]
  | .indexValues | .index => [.list (.tvar 0),.base .integer,.tvar 0]

def FieldGetter.position : FieldGetter → Nat
  | .integerMinimum | .lengthMinimum | .indexValues => 0
  | .integerMaximum | .lengthMaximum | .index => 1
  | .integerValue | .length => 2
  | .lengthValues => 3

def FieldGetter.field : FieldGetter → String
  | .integerMinimum | .lengthMinimum => "minimum"
  | .integerMaximum | .lengthMaximum => "maximum"
  | .integerValue => "value" | .length => "length"
  | .lengthValues | .indexValues => "values" | .index => "index"

/-- 合成表の鍵（旧核の取得の鍵）。 -/
def FieldGetter.name (g : FieldGetter) : String := g.owner ++ "." ++ g.field

/-- 欄の結果の sort。列の欄は長さの等式と観測の等号で観測する。 -/
def FieldGetter.sort : FieldGetter → «Sort»
  | .lengthValues | .indexValues => .list
  | _ => .integer

/-- 欄の link の測度は使わない（列の欄は `fieldRelation` の list の行を使う）。 -/
def FieldGetter.measure : FieldGetter → Option Measure := fun _ => none

/-- 記録型の型引数。 -/
def FieldGetter.args : FieldGetter → List Ty
  | .integerMinimum | .integerMaximum | .integerValue => []
  | _ => [a]

/-- 引数の型。受け取る記録型に篩はない。 -/
def FieldGetter.input (g : FieldGetter) : Ty := .data g.owner g.args
def FieldGetter.carrier (g : FieldGetter) : Ty := g.fields.getD g.position (.base .unit)
def FieldGetter.ref (g : FieldGetter) : FieldRef :=
  ⟨g.owner,g.owner,g.position,g.sort⟩

/-- 結果と、引数（番号 1）の欄の観測との関係。 -/
def FieldGetter.predicate (g : FieldGetter) : Pred :=
  fieldRelation g.sort [] none (.var 0) (.field g.ref (.var 1))

def FieldGetter.result (g : FieldGetter) : Ty := .refined g.carrier g.predicate
def FieldGetter.tel (g : FieldGetter) : Tel := .param "value" g.input (.done g.result Eff.empty)

def FieldGetter.pattern (g : FieldGetter) : Pat :=
  .con g.owner (g.fields.zipIdx.map fun (_,i) => if i=g.position then .var else .wild)
def FieldGetter.alts (g : FieldGetter) : List Alt := [⟨g.pattern,[0]⟩]
def FieldGetter.links (g : FieldGetter) : List FieldLink := [⟨0,0,[g.ref],g.measure,[],none,.integer,none⟩]
def FieldGetter.body (g : FieldGetter) : Comp := .match (.var 0) [.mk g.alts none (.ret (.var 0))]
def FieldGetter.row (g : FieldGetter) : StandardContracts.Row :=
  ⟨g.name,g.context,0,g.tel,some g.body,.core,[]⟩

/-- 合成表の本体。 -/
def FieldGetter.definition (g : FieldGetter) : Def :=
  (g.row.definition : Option Def).getD ⟨g.context,0,["value"],[g.input],g.result,Eff.empty,g.body,[]⟩

theorem FieldGetter.row_definition (g : FieldGetter) : g.row.definition = some g.definition := rfl

end
end Benitoite.Release.Refinement.StandardSafe
