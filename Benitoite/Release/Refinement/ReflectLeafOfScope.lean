import Benitoite.Release.Refinement.ReflectLeafResultRec
import Benitoite.Release.Refinement.ReflectLeafScope
import Benitoite.Release.Refinement.ScopeLeaves

/-!
# 葉の行の前提を範囲の成り立ちから与える

`ScopeLeaves.of_scope`: 表が葉の条件を満たせば、閉じた型引数の割当を置いた標準のモデルで、sort の表に合う環境・範囲の
成り立ち・型引数を代入した主張の成り立ち・範囲の展開の停止から、葉の行の前提 `ScopeLeaves` が成り立つ。葉の行の検査
`ReflectLeaf.check` の場合ごとに、`unfold` は `ReflectLeaf.unfoldCheck_sound`、`appResult` は
`ReflectLeaf.appResult_sound`、`appResultRec` は `ReflectLeaf.appResultRec_sound`、`appCongr` は
`ReflectLeaf.congrCheck_sound` を使う。
-/
namespace Benitoite.Release.Refinement

/-- 表が葉の条件を満たせば、葉の行の前提を範囲の成り立ちから与える形が成り立つ。 -/
theorem ScopeLeaves.of_scope {cons : ConName → Option ConDecl} {L : LogicDefs} (htab : L.LeafTableOk cons) :
    ScopeLeavesFromStd cons L := by
  intro ts_out A S η hout _ hη hscope hcl hterm A₀ S₀ ν hA hν Φ k l h _
  cases k with
  | unfold f ts c =>
    simp only [ReflectLeaf.check] at h
    split at h
    · rename_i d hd
      exact ReflectLeaf.unfoldCheck_sound (ι := L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) htab.1 hd
        (htab.2.2.2 f d hd) hA hν rfl hη hterm h
    · cases h
  | appResult f ts =>
    simp only [ReflectLeaf.check] at h
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true] at h
      exact ReflectLeaf.appResult_sound htab hd hout rfl hA hν hη hscope hcl h.1 h.2
    · simp at h
  | appResultRec f ts =>
    simp only [ReflectLeaf.check] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i fs m hrec
        simp only [Bool.and_eq_true] at h
        exact ReflectLeaf.appResultRec_sound htab hd hout rfl hA hν hη hscope hcl hrec h.1 h.2
      · cases h
    · cases h
  | appCongr f ts =>
    simp only [ReflectLeaf.check] at h
    split at h
    · exact ReflectLeaf.congrCheck_sound hν hη h
    · cases h

end Benitoite.Release.Refinement
