import Benitoite.Release.Refinement.LogicSymbol
import Benitoite.Release.Refinement.ValueShiftSyntax

/-!
# 論理の定義の表と、結果の篩を使える記号

篩の論理の導出 `Entails` と健全性の前提が添字に持つ表である（設計書 01-12「Refinement logic and its
soundness」）。定義の表 `LogicDefs` は利用者の関数の節を持ち、`ResultScope` は結果の篩の葉を使える記号と、
本体の検査のときだけ今の成分と measure の項と、型の主張の列を持つ。

今の論理は利用者の関数を持たないので、表はいつも空であり、健全性の前提 `LogicDefs.WellFounded`・
`LogicDefs.ResultsHold` は条件を置かない。名前と型は健全性の言明の形として固定し、利用者の関数を入れる単位が
中身を足す。
-/
namespace Benitoite.Release.Refinement

/-- 定義の節。`guard` は引数の篩と経路の条件と前の腕の除外を含む。`result` はその経路の本体の結果の項である。
引数は値変数として読む（最後の引数が番号 0）。 -/
structure LogicClause where
  guard : Pred
  result : Term

/-- 停止の measure。引数の変数で書いた整数の項（最後の引数が番号 0）か、既定の構造の measure の引数の位置。 -/
inductive MeasureKind where
  /-- `decreases e`（`e` の中の呼出しは前の成分の関数だけである）。既定の整数の measure は引数の変数 `.var i`、
  再帰しない関数の measure は `.integer 0`（停止の義務の列は空）で表す。 -/
  | metric (e : Term)
  /-- 既定: リストの引数の構造の再帰（長さ）。`i` は宣言の左から 0 始まりの仮引数の位置（変数の番号ではない）。 -/
  | listLength (i : Nat)
  /-- 既定: data か list の引数の構造の再帰（`dataSize`）。`i` は宣言の左から 0 始まりの仮引数の位置（変数の番号では
  ない）。 -/
  | dataSize (i : Nat)

/-- 停止の義務の記述。本体の同じ成分の関数の呼出しごとに一つで、`callee` の measure が呼出しの引数で 0 以上かつ
今の関数の measure より小さいことを、`argGuard`（同じ成分の関数を呼ぶ最上位の篩を除く）・経路の条件 `path`・前の
成分の結果の篩の下で示す。`arguments` は呼出しの引数の項で、呼ばれる側の宣言の仮引数の順に並べる（項に写せない
引数は `none` で、その義務は示せないものとし、既定値に置き換えない）。`arguments` と `path` の変数の番号は呼出し元の
関数の引数の文脈（最後の引数が番号 0）で読む。本体の局所の束縛は、`reflectBody` が項へ代入してから保存する。義務の
証明書は定義の表に置かず、`TerminationEvidence` が義務の列と番号で対応させて持つ。`typeArgs` は呼出しの型引数で、
多相の呼ばれる側の measure を呼出しの位置で具体化するために持つ。`typeArgs` は呼出しの位置の文脈の型のまま持ち
（篩の中の値変数は、`arguments`・`path` と違い、束縛を代入する前の局所を指しうる）、measure の具体化では篩を消した型
だけを読む（measure は整数の項で、型引数は sort の位置だけに効く）。 -/
structure MetricObligation where
  callee : FunName
  arguments : List (Option Term)
  path : List Pred
  typeArgs : List Ty := []

/-- 利用者の関数の定義。`tparams` は型パラメータの数、`params`・`ret` は宣言の型（入れ子の篩を含む）である。
`argumentRefinements` は引数ごとの最上位の篩、`evalGuard` は評価の guard（同じ成分の関数を呼ぶ最上位の篩の連言の項を、項ごとに除いた
`argumentRefinements` の連言）、`component` は強連結成分の番号（前の成分ほど小さい）、`obligations` は停止の義務の
記述の列である。 -/
structure LogicDef where
  sig : SymbolSig
  tparams : Nat
  params : List Ty
  ret : Ty
  argumentRefinements : List Pred
  evalGuard : Pred
  resultRefinement : Pred
  clauses : List LogicClause
  component : Nat
  measure : MeasureKind
  obligations : List MetricObligation

/-- 定義の表。宣言の表と区別する。 -/
abbrev LogicDefs := List (FunName × LogicDef)

/-- 表の定義が整礎である（停止を示した定義だけを持つ）。今の論理の表は空で、条件を置かない。 -/
def LogicDefs.WellFounded (_L : LogicDefs) : Prop := True

/-- `allowed` の記号の結果の篩が、標準のモデルで成り立つ。今の論理の表は空で、条件を置かない。 -/
def LogicDefs.ResultsHold (_L : LogicDefs) (_allowed : List FunName) : Prop := True

theorem LogicDefs.wellFounded_nil : LogicDefs.WellFounded [] := trivial
theorem LogicDefs.resultsHold_nil (allowed : List FunName) : LogicDefs.ResultsHold [] allowed := trivial

/-- 結果の篩の葉を使える記号と、本体の検査のときだけ今の成分と measure の項。`typed` は型の主張の列で、主張
`(t, a)` は項 `t` の値が型 `a` の数学の意味を満たすことを葉の検査に許す（文脈の変数の型と、部分型で確かめた型）。 -/
structure ResultScope where
  allowed : List FunName
  recursion : Option (List FunName × Term)
  typed : List (Term × Ty) := []

/-- 結果の篩を使わない範囲（`@reflect` の関数の無いプログラムと、置換を明示する導出の検査）。 -/
def ResultScope.empty : ResultScope := ⟨[], none, []⟩

/-- 束縛の下に入るたびに measure の項と型の主張の番号をずらす。 -/
def ResultScope.shiftV (A : ResultScope) (k c : Nat) : ResultScope :=
  ⟨A.allowed,
    A.recursion.map (fun (fs, m) => (fs, termBind (fun i => some (.var (shiftIndex k c i))) m)),
    A.typed.map (fun (t, a) => (termBind (fun i => some (.var (shiftIndex k c i))) t, a.shiftV k c))⟩

/-- 自己の変数（番号 0）を型 `a` で束縛した下の範囲。一つずらし、自己の変数の主張を先頭に置く（`Ctx.extend` と
同じ形）。 -/
def ResultScope.extend (A : ResultScope) (a : Ty) : ResultScope :=
  ⟨A.allowed, (A.shiftV 1 0).recursion, (.var 0, a.shiftV 1 0) :: (A.shiftV 1 0).typed⟩

@[simp] theorem ResultScope.empty_shiftV (k c : Nat) : ResultScope.empty.shiftV k c = .empty := rfl
@[simp] theorem ResultScope.extend_allowed (A : ResultScope) (a : Ty) : (A.extend a).allowed = A.allowed := rfl
@[simp] theorem ResultScope.extend_recursion (A : ResultScope) (a : Ty) :
    (A.extend a).recursion = (A.shiftV 1 0).recursion := rfl
@[simp] theorem ResultScope.extend_typed (A : ResultScope) (a : Ty) :
    (A.extend a).typed = (.var 0, a.shiftV 1 0) :: (A.shiftV 1 0).typed := rfl

end Benitoite.Release.Refinement
