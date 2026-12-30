import Benitoite.Release.Refinement.MathReadingResultStep
import Benitoite.Release.Refinement.MathReadingClaimsHoldsSubst
import Benitoite.Release.Refinement.MathReadingSubstMeaning
import Benitoite.Release.Refinement.ReflectLeafRows
import Benitoite.Release.Refinement.Surface.ReflectDefsSafe

/-!
# 利用者の関数の定義を読む葉の行の健全性の前提の形

利用者の関数の定義を読む葉（`ReflectLeafKind`）の健全性と、葉の行の前提を範囲から与える定理（`ScopeLeaves.of_scope`）が
受ける前提の形を定める。証明はまだ置かない。

- 停止の前提 `LogicDefs.ArgsWellSorted`: 関数は表にあり、型引数の sort の列の長さが型パラメータの数に等しく、引数の観測が
  行の引数の表に合う。引数の数学の意味（`MathArgs`）と閉じた型引数を求めない。評価器は評価の guard を節より先に読み、
  篩の外の引数では値を持たずに止まるので、停止はこの前提だけで述べられる。
- 範囲の展開の停止 `LogicDefs.ScopeUnfoldTerminates`: 範囲で展開してよい関数（`ReflectLeaf.unfoldable`）は、引数の sort の
  合う全ての適用で停止する。`unfold` の葉は、展開する適用の停止と評価の guard の真から、定義の式で節の値を読む。
- 表の整形式 `LogicDefs.LeafTableOk`: 評価の guard の条件、構成子の表の欄の読む位置と欄の篩の署名に型変数が無いこと、
  各行の条件（`LogicDef.LeafRowOk`）の連言。欄の篩の署名に型変数が無いことは、呼ぶ側の型引数の割当で成り立つ data の
  値の意味を、呼ばれる側の型引数の割当へ移すのに要る。各行の条件は、型変数の位置の条件（`LogicDef.RowTypeArgsSafe`）、
  仮引数と結果の型の篩の署名が閉じていること（`LogicDef.declSigsClosed?`）、引数の篩・節・measure の記号の適用の
  署名の型変数の番号と、仮引数と結果の型の型変数の番号が型パラメータの数より小さいこと、仮引数と結果の型の読む
  位置に型変数の適用が無いこと、引数の篩が仮引数の型の最上位の篩を全ての引数の範囲へ写した列であること、結果の篩が
  結果の型の最上位の篩の連言であることである。結果の型の型変数の番号が型パラメータの数以上だと、署名の具体化
  （`SortSlot.substTypeAt`）が番号をずらし、適用の値が結果の型と別の sort にそろう。消した型（`Ty.erase`）は型変数の
  適用を観測の無い型に潰すので、型変数の適用は番号の条件と別に断る。
- 結論の形 `ScopeLeavesFromStd`: 閉じた型引数 `ts` の割当を置いた標準のモデルで、sort の表に合う環境・範囲の成り立ち・
  型引数を代入した主張の成り立ち・範囲の展開の停止から、葉の行の前提が成り立つ。
-/
namespace Benitoite.Release.Refinement

/-- 停止の前提: 関数は表にあり、型引数の sort の列の長さが型パラメータの数に等しく、引数の観測が行の引数の表に合う
（標準のモデルに型引数の割当を置いて読む）。 -/
def LogicDefs.ArgsWellSorted (L : LogicDefs) (f : FunName) (τs : List (Option «Sort»))
    (os : List (Option Observation)) : Prop :=
  ∃ d, L.lookup f = some d ∧ τs.length = d.tparams ∧
    (ObservationEnvModel.ofArgs os).WellSorted (L.standardModel.withTypeArgs τs) d.argTable

/-- 範囲の展開の停止: 範囲 `A` で展開してよい関数は、引数の sort の合う全ての適用で停止する。 -/
def LogicDefs.ScopeUnfoldTerminates (L : LogicDefs) (A : ResultScope) : Prop :=
  ∀ g, ReflectLeaf.unfoldable A g = true →
    ∀ τs os, L.ArgsWellSorted g τs os → ∃ N o, L.evalFuel N g τs os = some o

/-- 記号の適用の署名の型変数の番号が型パラメータの数 `n` より小さい（項）。 -/
def Term.sigsBelow (n : Nat) (t : Term) : Bool := t.allSigs? (SymbolSig.tvarsBelow? n)

/-- 記号の適用の署名の型変数の番号が型パラメータの数 `n` より小さい（述語）。 -/
def Pred.sigsBelow (n : Nat) (p : Pred) : Bool := p.allSigs? (SymbolSig.tvarsBelow? n)

/-- 行の引数の篩・節・measure の項の記号の適用の署名と、仮引数と結果の型の型変数の番号が、型パラメータの数より小さい。
結果の篩の署名は調べない。その引数・結果・型引数の位置が型変数でないことは、結果の型の篩の署名が閉じていること
（`LogicDef.declSigsClosed?`）が与え、葉の健全性はそれだけを読む。 -/
def LogicDef.rowTVarsBelow? (r : LogicDef) : Bool :=
  r.argumentRefinements.all (Pred.sigsBelow r.tparams) &&
    r.clauses.all (fun cl => cl.guard.sigsBelow r.tparams && cl.result.sigsBelow r.tparams) &&
    (match r.measure with
     | .metric t => t.sigsBelow r.tparams
     | _ => true) &&
    r.params.all (fun a => a.erase.tvarsBelow? r.tparams) && r.ret.erase.tvarsBelow? r.tparams

/-- 仮引数の型の最上位の篩を、全ての引数の範囲へ写した列（引数ごとに一つの連言）。 -/
def LogicDef.paramRefinements (r : LogicDef) : List Pred :=
  let n := r.params.length
  (List.range n).zip r.params |>.map fun (i, a) =>
    Pred.ofConjuncts (a.refinementPredicates.map (predBind (Surface.argumentRefinementEnv n i)))

/-- 葉の健全性が読む行の条件。仮引数と結果の型の読む位置に型変数の適用が無いことを含む。 -/
def LogicDef.LeafRowOk (r : LogicDef) : Prop :=
  r.RowTypeArgsSafe ∧ r.declSigsClosed? = true ∧ r.rowTVarsBelow? = true ∧
    (∀ a ∈ r.params, a.ReadPredsAt (fun _ _ => True)) ∧ r.ret.ReadPredsAt (fun _ _ => True) ∧
    r.argumentRefinements = r.paramRefinements ∧ r.resultRefinement = Pred.ofConjuncts r.ret.refinementPredicates

/-- 葉の健全性が読む表の整形式: 評価の guard の条件、構成子の表の欄の読む位置と欄の篩の署名に型変数が無いこと、各行の
条件。 -/
def LogicDefs.LeafTableOk (cons : ConName → Option ConDecl) (L : LogicDefs) : Prop :=
  L.EvalGuardOk ∧ ConsFieldsReadable cons ∧ ConsFieldsNoTVar cons ∧ ∀ f r, L.lookup f = some r → r.LeafRowOk

/-- 葉の行の前提を、閉じた型引数 `ts` の割当を置いた標準のモデルで、sort の表に合う環境・範囲の成り立ち・型引数を代入した
主張の成り立ち・範囲の展開の停止から与える形（`ScopeLeaves.of_scope` の結論）。 -/
def ScopeLeavesFromStd (cons : ConName → Option ConDecl) (L : LogicDefs) : Prop :=
  ∀ (ts : List Ty) (A : ResultScope) (S : List SortSlot) (η : ObservationEnvModel),
    (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
    η.WellSorted (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) S →
    ScopeHoldsAt cons L (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) η A →
    ClaimsHoldAtSubst cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts η A →
    L.ScopeUnfoldTerminates A →
    ScopeLeaves L A S (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) η

end Benitoite.Release.Refinement
