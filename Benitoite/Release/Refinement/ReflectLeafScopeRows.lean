import Benitoite.Release.Refinement.ReflectLeafScope
import Benitoite.Release.Refinement.MathReadingRowReadPreds

/-!
# 定義の表の行の型の型変数の番号

葉の健全性が読む行の条件（`LogicDef.LeafRowOk`）のうち、仮引数と結果の型についての部分を、定義の表の行
（`Program.reflectDefRow?`）が満たすことを示す。

- 整形式の型（`Ty.WF nr nt nv`）を消した型の型変数の番号は `nt` より小さい（`Ty.erase_tvarsBelow_of_wf`）。
- 行の仮引数と結果の型は、宣言の型から範囲の変数を消した型で、行の型パラメータの数は宣言の型パラメータの数である
  （`Program.reflectDefRow?_types`）。宣言の型が型パラメータの文脈で整形式なら、行の型の型変数の番号は行の型パラメータの
  数より小さい（`Surface.Program.reflectDefRow?_tvarsBelow`）。
- 読む位置に型変数の適用が無いことは、`Surface.Program.reflectDefRow?_readPredsAt` が与える。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 整形式の型を消した型の型変数の番号は、型の文脈の大きさより小さい。 -/
  theorem Ty.erase_tvarsBelow_of_wf {nr nt nv : Nat} : (a : Ty) → a.WF nr nt nv → a.erase.tvarsBelow? nt = true
    | .refined a _, h => by
        rw [Ty.erase]
        exact Ty.erase_tvarsBelow_of_wf a h.1
    | .data _ args, h => by
        rw [Ty.erase]
        simp only [ErasedTy.tvarsBelow?]
        exact Ty.eraseList_tvarsBelow_of_wf args h
    | .list a, h => by
        rw [Ty.erase]
        simp only [ErasedTy.tvarsBelow?]
        exact Ty.erase_tvarsBelow_of_wf a h
    | .map k v, h => by
        rw [Ty.erase]
        simp only [ErasedTy.tvarsBelow?, Bool.and_eq_true]
        exact ⟨Ty.erase_tvarsBelow_of_wf k h.1, Ty.erase_tvarsBelow_of_wf v h.2⟩
    | .set a, h => by
        rw [Ty.erase]
        simp only [ErasedTy.tvarsBelow?]
        exact Ty.erase_tvarsBelow_of_wf a h
    | .tvar i, h => by
        rw [Ty.erase]
        simp only [ErasedTy.tvarsBelow?, decide_eq_true_eq]
        exact h
    | .base b, _ => by cases b <;> simp [Ty.erase, ErasedTy.tvarsBelow?]
    | .bytes, _ | .scoped _ _ _, _ => by simp [Ty.erase, ErasedTy.tvarsBelow?]
    | .opaque _ _, _ | .fn _ _ _ _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _ | .dict _ _, _ | .ctor _, _
    | .dependentFn _, _ | .external _ _, _ | .tapp _ _, _ | .pathBases, _ | .scopePattern _, _ => by
        simp [Ty.erase, ErasedTy.tvarsBelow?]
  /-- 整形式の型の列を消した列の型変数の番号は、型の文脈の大きさより小さい。 -/
  theorem Ty.eraseList_tvarsBelow_of_wf {nr nt nv : Nat} :
      (as : List Ty) → Ty.WFList nr nt nv as → ErasedTyList.tvarsBelow? nt (Ty.eraseList as) = true
    | [], _ => by
        rw [Ty.eraseList]
        rfl
    | a :: as, h => by
        rw [Ty.eraseList]
        simp only [ErasedTyList.tvarsBelow?, Bool.and_eq_true]
        exact ⟨Ty.erase_tvarsBelow_of_wf a h.1, Ty.eraseList_tvarsBelow_of_wf as h.2⟩
end

/-- 宣言の仮引数と結果の型が型パラメータの文脈で整形式なら、定義の表の行の仮引数と結果の型を消した型の型変数の番号は、
行の型パラメータの数より小さい。 -/
theorem Surface.Program.reflectDefRow?_tvarsBelow {formation : Surface.CheckFormation.Input}
    {guideOf : FunName → Option Surface.Check.Guide} {p : Surface.Program} {U : ReflectUniverse}
    {R : Surface.ReflectEnv} {choice : FunName → Option Surface.DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (h : p.reflectDefRow? formation guideOf U R choice f = some r)
    (hdef : ∀ d, p.defs f = some d → (∀ a ∈ d.params, ∃ nr nv, a.WF nr d.tparams.length nv) ∧
      ∃ nr nv, d.ret.WF nr d.tparams.length nv) :
    (r.params.all fun a => a.erase.tvarsBelow? r.tparams) = true ∧ r.ret.erase.tvarsBelow? r.tparams = true := by
  obtain ⟨d, _, _, hd, _, _, ht, hp, hr, _⟩ := Surface.Program.reflectDefRow?_types h
  obtain ⟨hps, nr, nv, hret⟩ := hdef d hd
  rw [ht, hp, hr]
  refine ⟨List.all_eq_true.mpr fun a ha => ?_, Ty.erase_tvarsBelow_of_wf _ (Ty.wf_eraseRanges _ hret)⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨nr', nv', hw⟩ := hps b hb
  exact Ty.erase_tvarsBelow_of_wf _ (Ty.wf_eraseRanges _ hw)

end Benitoite.Release.Refinement
