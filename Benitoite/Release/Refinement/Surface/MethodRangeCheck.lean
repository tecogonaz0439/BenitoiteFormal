import Benitoite.Release.Refinement.Surface.OpenSurfaceCalls

/-! # メソッドの範囲実引数の有限な条件

個数、固定範囲の形成、呼出し元の範囲変数の種類を既存の `RangeArguments` で検査する。
メソッド自身の種類列は実引数の照合先であり、辞書と行の文脈を変更しない。
-/
namespace Benitoite.Release.Refinement.Surface
noncomputable section

/-- メソッドの宣言と呼出し元の範囲文脈による有限な照合。 -/
abbrev MethodRangeCheck (ks : List Scope.Domain.Kind) (ms : MethSig) (xs : List RangeIx) : Prop :=
  RangeArguments ks xs ms.rkinds

/-- 一度の有限な照合は、呼出し元の全具体化で種類の合う閉じた実引数を与える。 -/
theorem MethodRangeCheck.sound {ks ms xs} (h : MethodRangeCheck ks ms xs)
    (σ : OpenSurface.Instance ks) :
    RangesFit (xs.map (OpenSurface.closeRange σ.val)) ms.rkinds :=
  OpenSurface.ranges_fit_close h σ.property

/-- 全具体化で、項の範囲添字も同じ閉じた実引数列になる。 -/
theorem MethodRangeCheck.close {ks ms xs} (h : MethodRangeCheck ks ms xs)
    (σ : OpenSurface.Instance ks) :
    xs.map (fun ix => ix.inst σ.val) =
      (xs.map (OpenSurface.closeRange σ.val)).map RangeIx.fixed :=
  OpenSurface.ranges_close h σ.property

/-- 空種類の照合は空実引数に限り、空実引数は空種類に限る。 -/
theorem MethodRangeCheck.no_ranges {ks ms xs} (hk : ms.rkinds = []) :
    MethodRangeCheck ks ms xs ↔ xs = [] := by
  constructor
  · intro h
    exact List.eq_nil_of_length_eq_zero (by simpa only [hk, List.length_nil] using h.1)
  · intro h
    subst xs
    exact ⟨by simp [hk], by intro i ix k hi; cases hi⟩

/-- 固定実引数の旧条件は、任意の呼出し元の有限な照合にも使える。 -/
theorem MethodRangeCheck.of_fixed {ks ms rs} (h : RangesFit rs ms.rkinds) :
    MethodRangeCheck ks ms (rs.map RangeIx.fixed) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro i ix k hi hk
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using hi)
  obtain ⟨hw, hc⟩ := h.2.2 r (List.mem_of_getElem? hr)
  exact ⟨hw, hc, h.2.1 i r k hr hk⟩


namespace MethodRangeCheckExamples

def method : MethSig where
  tparams := []
  neffs := 0
  names := []
  params := []
  ret := .base .unit
  eff := Eff.empty
  rkinds := [.path]

theorem caller_variable : MethodRangeCheck [.host, .path] method [.rvar 1] := by
  refine ⟨rfl, ?_⟩
  intro i ix k hi hk
  cases i with
  | zero => cases hi; cases hk; rfl
  | succ i => simp at hi

theorem wrong_kind : ¬ MethodRangeCheck [.host, .path] method [.rvar 0] := by
  intro h
  have hx := h.2 0 (.rvar 0) .path rfl rfl
  cases hx

theorem wrong_count : ¬ MethodRangeCheck [.path] method [] := by
  intro h
  have hx := h.1
  cases hx

theorem all_instances (σ : OpenSurface.Instance [.host, .path]) :
    RangesFit ([RangeIx.rvar 1].map (OpenSurface.closeRange σ.val)) method.rkinds :=
  caller_variable.sound σ

end MethodRangeCheckExamples

end
end Benitoite.Release.Refinement.Surface
