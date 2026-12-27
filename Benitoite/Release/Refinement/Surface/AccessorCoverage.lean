import Benitoite.Release.Refinement.Surface.CheckPatterns

/-! # 一つの構成子のパターンの網羅の判定と、data の構成子の一意性

有限の網羅の判定（`Coverage.coverage`）は、data の型の問いを、宣言の構成子の一覧（`ctors d`）の各構成子へ特殊化する。
パターンの列が一つの構成子 `c` のパターンだけなら、`c` と違う構成子へ特殊化した行列は空になり、空の行列の問いは常に
有用（反例を持つ）なので、判定は網羅を返さない。したがって、判定が網羅を返せば、一覧の構成子は全て `c` である
（`Coverage.coverage_singleCon`）。構成子の一覧が宣言の構成子を全て含めば（`CtorsComplete`）、その data の宣言の
構成子は `c` だけである（`CheckPatterns.exhaustiveWithView_singleCon`）。

意味の網羅性（`Exhaustive`）からは、この一意性は出ない。住む値の無い構成子（例えば篩が 64 bit の値で満たせない欄を
持つ構成子）は、意味の網羅性では無視されるが、数学の読みでは観測を持ち得る。欄の参照の関数の検査
（`Exchange/CheckInput.lean` の `checkAccessor`）は有限の判定を走らせるので、その成功からこの一意性が出る。 -/
namespace Benitoite.Release.Refinement
namespace Coverage

/-- 空の行列の問いは、燃料・型の列・問いによらず有用である（反例を持つ）。 -/
theorem usefulFuelWithView_nilRows_isSome (P : Program) (ctors : DataName → List ConName) (view : CoverageView) :
    ∀ (fuel : Nat) (tys : List Ty) (q : List Pat), (usefulFuelWithView P ctors view fuel tys [] q).witness.isSome = true
  | 0, tys, q => by simp [usefulFuelWithView, fallback]
  | fuel + 1, tys, q => by
    cases tys <;> cases q <;> simp [usefulFuelWithView, fallback] <;> (try split) <;> simp_all [fallback]

/-- 最初の有用な形を選ぶ段が反例を持たなければ、どの形も反例を持たない。 -/
theorem firstUseful_none_mem {f : Shape → UsefulnessResult} :
    ∀ {ss : List Shape}, (firstUseful f ss).witness = none → ∀ s ∈ ss, (f s).witness = none
  | [], _, s, hs => by cases hs
  | s0 :: ss, h, s, hs => by
    simp only [firstUseful] at h
    split at h
    · rename_i hw
      rw [h] at hw
      simp at hw
    · rename_i hw
      rcases List.mem_cons.mp hs with rfl | hs
      · simpa using hw
      · exact firstUseful_none_mem h s hs

theorem compatible_wild (P : Program) (ty : Ty) : compatible P ty .wild = true := by
  simp [compatible, isWild]

/-- 一つの構成子のパターンの行と、ワイルドカードの問いの有用性: 反例が無ければ、data の構成子の一覧は全てその構成子
である。 -/
theorem usefulFuelWithView_singleCon {P : Program} {ctors : DataName → List ConName} {F : Nat} {d : DataName}
    {ts : List Ty} {c : ConName} {ps : List Pat}
    (h : (usefulFuelWithView P ctors closedView (F + 1) [.data d ts] [[.con c ps]] [.wild]).witness = none) :
    ∀ c' ∈ ctors d, c' = c := by
  intro c' hc'
  by_cases hcomp : compatible P (.data d ts) (.con c ps) = true
  · have hrows : List.filter (fun row => Option.any (compatible P (.data d ts)) row.head?) [[.con c ps]] =
        [[.con c ps]] := by simp [hcomp]
    simp only [usefulFuelWithView, compatible_wild, isWild, List.filter_cons, List.filter_nil,
      List.length_cons, List.length_nil] at h
    simp [isWild, hrows] at h
    have hs := firstUseful_none_mem h
      (match conFields P d ts c' with | some fields => Shape.con c' fields | none => Shape.invalidCon c')
      (by rw [shapesWithView_closed]; simp only [shapes, Ty.core]; exact List.mem_map.mpr ⟨c', hc', rfl⟩)
    by_cases hcc : c' = c
    · exact hcc
    · exfalso
      have hne : ¬ c = c' := fun h' => hcc h'.symm
      cases hm : conFields P d ts c' <;> simp only [hm] at hs <;>
        simp [specialize, isWild, specializeRows, hne] at hs <;>
        obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.mp
          (usefulFuelWithView_nilRows_isSome P ctors closedView F _ (List.replicate _ Pat.wild)) <;>
        rw [hws] at hs <;> revert hs <;> split <;> first | (split <;> simp [fallback]) | simp [hws]
  · simp [usefulFuelWithView, hcomp, compatible_wild, fallback] at h

/-- 一つの構成子 `c` のパターンの列の網羅の判定が網羅を返せば、data の構成子の一覧は全て `c` である。 -/
theorem coverage_singleCon {P : Program} {ctors : DataName → List ConName} {d : DataName} {ts : List Ty}
    {c : ConName} {ps : List Pat} (h : coverage P ctors closedView (.data d ts) [.con c ps] = .exhaustive) :
    ∀ c' ∈ ctors d, c' = c := by
  unfold coverage classify at h
  split at h
  · cases h
  split at h
  case h_2 => cases h
  rename_i hw
  simp only [initialDomain, domainReport, InitialDomain.baseType, InitialDomain.query, usefulReportWithView,
    fuelFor, List.map_cons, List.map_nil] at hw
  exact usefulFuelWithView_singleCon hw

end Coverage

namespace Surface

/-- 一つの構成子 `c` のパターンの列の網羅の判定が通り、構成子の一覧が宣言の構成子を全て含めば、その data の宣言の
構成子は `c` だけである。 -/
theorem CheckPatterns.exhaustiveWithView_singleCon {D : Declarations} {ctors : DataName → List ConName}
    {d : DataName} {ts : List Ty} {c : ConName} {ps : List Pat} (hc : CtorsComplete D.core ctors)
    (h : CheckPatterns.exhaustiveWithView D ctors closedView (.data d ts) [.con c ps] = true) :
    ∀ c' cd', D.cons c' = some cd' → cd'.data = d → c' = c := by
  intro c' cd' hcd hd
  unfold CheckPatterns.exhaustiveWithView at h
  split at h
  · rename_i hcov
    exact Coverage.coverage_singleCon hcov c' (hd ▸ hc c' cd' hcd)
  · cases h
  · cases h

/-- 欄の参照の関数の網羅の判定（`checkAccessor` が走らせる有限の判定）が通れば、その data の宣言の構成子は欄の参照の
構成子だけである。 -/
theorem CheckPatterns.accessor_singleCon {D : Declarations} {ctors : DataName → List ConName} {c : ConName}
    {cd : ConDecl} {k : Nat} (hc : CtorsComplete D.core ctors)
    (h : CheckPatterns.exhaustiveWithView D ctors closedView
      (.data cd.data ((List.range cd.ntys).map Ty.tvar)) [accessorPattern c cd.args.length k] = true) :
    ∀ c' cd', D.cons c' = some cd' → cd'.data = cd.data → c' = c :=
  CheckPatterns.exhaustiveWithView_singleCon hc h

/-- 構成子の一覧が宣言の構成子を全て含み、data の型の一覧が一つの構成子 `c` だけなら、その data の宣言の構成子は `c`
だけである（record の更新の写しは、構成子の一覧のこの形を確かめる）。 -/
theorem ctorsOf_singleCon {P : Refinement.Program} {ctors : DataName → List ConName} (hc : CtorsComplete P ctors)
    {d : DataName} {c : ConName} (h : ctors d = [c]) : ∀ c' cd', P.cons c' = some cd' → cd'.data = d → c' = c := by
  intro c' cd' hcd hd
  have hmem : c' ∈ ctors d := hd ▸ hc c' cd' hcd
  rw [h] at hmem
  exact List.mem_singleton.mp hmem

end Surface
end Benitoite.Release.Refinement
