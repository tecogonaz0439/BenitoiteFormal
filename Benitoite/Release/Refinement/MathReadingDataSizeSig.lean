import Benitoite.Release.Refinement.MathReadingMeasureModels
import Benitoite.Release.Refinement.Surface.ReflectCall

/-!
# 値の大きさの measure の項の署名を仮引数の型から選ぶ（試行）

既定の measure `dataSize` の項 `.app (.builtin .dataSize) (dataSizeSig s) [some t]` の署名の sort `s` は、引数の値の
sort に合わせる（`LogicDef.measureAt_dataSize_term`）。検査器が項を作るときは値を知らないので、`s` を仮引数の型の
`Ty.reflectSlot`（`.fixed .data` か `.fixed .list`。`DefaultMeasureChoice.fits` の `.dataArg` が受ける二つの場合）から
選ぶ。引数が仮引数の型の数学の意味を満たせば（`MathArgs` の一つの位置）、値は観測を持ち、その sort は `s` なので
（`Surface.Ty.reflectSlot_fixed_iff`・`MathMeaning.observed`）、選んだ署名の項の値は行の measure の値である
（`LogicDef.measureAt_dataSize_of_slot`）。

リストの値に data の署名を当てると、引数のそろえ方（`symArgs` の `Observation.alignTo`）が data の既定値に潰すので、
値は 0 になる（例 `DataSizeSigExample.list_with_data_sig`）。どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-- 既定の measure `dataSize i` の行で、`i` 番目の引数の観測が、型の位置が `.fixed s`（`s` は data かリスト）の
型 `a` の数学の意味を満たし、項 `t` が引数の環境でその観測を読むなら、署名 `dataSizeSig s` の大きさの項の値と行の
measure の値は、同じ整数である。 -/
theorem LogicDef.measureAt_dataSize_of_slot {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i)
    {cons : ConName → Option ConDecl} {ι ι' : SymbolModel} {η : ObservationEnvModel} {a : Ty} {s : «Sort»}
    {os : List (Option Observation)} (hslot : a.reflectSlot = .fixed s) (hs : s = .data ∨ s = .list)
    (ha : MathMeaning cons ι' η a (os[i]?).join) {t : Term}
    (ht : t.interpret ι (ObservationEnvModel.ofArgs os) = (os[i]?).join) :
    ∃ n : Int, (Term.app (.builtin .dataSize) (dataSizeSig s) [some t]).interpret ι (ObservationEnvModel.ofArgs os) =
        some (.integer n) ∧ d.measureAt ι os = some n := by
  obtain ⟨ob, hob, hsort⟩ := ha.observed ((Surface.Ty.reflectSlot_fixed_iff a).mp hslot)
  have hs' : ob.sort = .data ∨ ob.sort = .list := by rw [hsort]; exact hs
  obtain ⟨h1, h2⟩ := LogicDef.measureAt_dataSize_term hm hob hs' ht
  rw [hsort] at h1
  exact ⟨_, h1, h2⟩

/-- 引数の列の数学の意味（`MathArgs`）の `i` 番目の仮引数の型の位置が `.fixed s`（`s` は data かリスト）なら、署名
`dataSizeSig s` の大きさの項の値と行の measure の値は、同じ整数である。 -/
theorem LogicDef.measureAt_dataSize_of_mathArgs {d : LogicDef} {i : Nat} (hm : d.measure = .dataSize i)
    {cons : ConName → Option ConDecl} {ι ι' : SymbolModel} {as : List Ty} {a : Ty} {s : «Sort»}
    {os : List (Option Observation)} (hargs : MathArgs cons ι' as os) (hp : as[i]? = some a)
    (hslot : a.reflectSlot = .fixed s) (hs : s = .data ∨ s = .list) {t : Term}
    (ht : t.interpret ι (ObservationEnvModel.ofArgs os) = (os[i]?).join) :
    ∃ n : Int, (Term.app (.builtin .dataSize) (dataSizeSig s) [some t]).interpret ι (ObservationEnvModel.ofArgs os) =
        some (.integer n) ∧ d.measureAt ι os = some n := by
  have hi : i < os.length := by
    rw [← hargs.1]
    exact (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨o, ho⟩ : ∃ o, os[i]? = some o := ⟨os[i], List.getElem?_eq_getElem hi⟩
  have hmean := hargs.2 i a o hp ho
  have hj : (os[i]?).join = o := by rw [ho]; rfl
  exact LogicDef.measureAt_dataSize_of_slot hm hslot hs (by rw [hj]; exact hmean) ht

namespace DataSizeSigExample

def leaf : Observation := .dataValue "Leaf" []
def node : Observation := .dataValue "Node" [some leaf]
/-- リストの値 `[Node(Leaf), Leaf]`（大きさ 5）。 -/
def xs : Observation := .listValue [some node, some leaf]

/-- リストの型の位置は `.fixed .list` で、署名は `dataSizeSig .list` を選ぶ。 -/
theorem list_slot : (Ty.list (.base .integer)).reflectSlot = .fixed .list := rfl

/-- 選んだ署名の項は、リストの値の大きさ 5 を返す。 -/
theorem list_with_list_sig :
    (Term.app (.builtin .dataSize) (dataSizeSig .list) [some (.var 0)]).interpret SymbolModel.empty
      (ObservationEnvModel.ofArgs [some xs]) = some (.integer 5) := rfl

/-- data の署名をリストの値に当てると、値は 0 になる（引数を data の既定値に潰す）。 -/
theorem list_with_data_sig :
    (Term.app (.builtin .dataSize) (dataSizeSig .data) [some (.var 0)]).interpret SymbolModel.empty
      (ObservationEnvModel.ofArgs [some xs]) = some (.integer 0) := rfl

end DataSizeSigExample

end Benitoite.Release.Refinement
