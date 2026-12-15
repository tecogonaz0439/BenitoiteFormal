import Benitoite.Release.Refinement.LogicSymbol
import Benitoite.Release.Refinement.ValueShiftSyntax

/-!
# 論理の定義の表と、結果の篩を使える記号

篩の論理の導出 `Entails` と健全性の前提が添字に持つ表である（設計書 01-12「Refinement logic and its
soundness」）。定義の表 `LogicDefs` は利用者の関数の節を持ち、`ResultScope` は結果の篩の葉を使える記号と、
本体の検査のときだけ今の成分と measure の項を持つ。

今の論理は利用者の関数を持たないので、表はいつも空であり、健全性の前提 `LogicDefs.WellFounded`・
`LogicDefs.ResultsHold` は条件を置かない。名前と型は健全性の言明の形として固定し、利用者の関数を入れる単位が
中身を足す。
-/
namespace Benitoite.Release.Refinement

/-- 定義の節。`guard` は引数の篩と経路の条件と前の腕の除外を含む。 -/
structure LogicClause where
  guard : Pred
  result : Term

/-- 利用者の関数の定義。 -/
structure LogicDef where
  sig : SymbolSig
  argumentRefinements : List Pred
  resultRefinement : Pred
  clauses : List LogicClause

/-- 定義の表。宣言の表と区別する。 -/
abbrev LogicDefs := List (FunName × LogicDef)

/-- 表の定義が整礎である（停止を示した定義だけを持つ）。今の論理の表は空で、条件を置かない。 -/
def LogicDefs.WellFounded (_L : LogicDefs) : Prop := True

/-- `allowed` の記号の結果の篩が、標準のモデルで成り立つ。今の論理の表は空で、条件を置かない。 -/
def LogicDefs.ResultsHold (_L : LogicDefs) (_allowed : List FunName) : Prop := True

theorem LogicDefs.wellFounded_nil : LogicDefs.WellFounded [] := trivial
theorem LogicDefs.resultsHold_nil (allowed : List FunName) : LogicDefs.ResultsHold [] allowed := trivial

/-- 結果の篩の葉を使える記号と、本体の検査のときだけ今の成分と measure の項。 -/
structure ResultScope where
  allowed : List FunName
  recursion : Option (List FunName × Term)

/-- 結果の篩を使わない範囲（`@reflect` の関数の無いプログラムと、置換を明示する導出の検査）。 -/
def ResultScope.empty : ResultScope := ⟨[], none⟩

/-- 束縛の下に入るたびに measure の項の番号をずらす。 -/
def ResultScope.shiftV (A : ResultScope) (k c : Nat) : ResultScope :=
  { A with recursion := A.recursion.map fun (fs, m) =>
      (fs, termBind (fun i => some (.var (shiftIndex k c i))) m) }

/-- measure の項を置換で写す（`Entails.bind` が使う）。 -/
def ResultScope.bind (A : ResultScope) (ν : ObservationEnv) : ResultScope :=
  { A with recursion := A.recursion.map fun (fs, m) => (fs, termBind ν m) }

@[simp] theorem ResultScope.empty_shiftV (k c : Nat) : ResultScope.empty.shiftV k c = .empty := rfl
@[simp] theorem ResultScope.empty_bind (ν : ObservationEnv) : ResultScope.empty.bind ν = .empty := rfl

end Benitoite.Release.Refinement
