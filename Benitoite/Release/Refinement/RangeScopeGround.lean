import Benitoite.Release.Refinement.RangeScopeAlgebra
import Benitoite.Release.Refinement.AtPrepare

/-! # 実行時のground判定が認める値の範囲閉性

この判定は関数などを認めないので、一般の`Val.Ground`より強く、型注釈内も閉じる。
-/
namespace Benitoite.Release.Refinement

mutual
  theorem groundTy_rangesScoped {a : Ty} (h : groundTy a = true) : a.RangesScoped 0 := by
    cases a <;> simp only [groundTy,Bool.false_eq_true] at h <;> try contradiction
    all_goals try trivial
    case data d ts => exact groundTys_rangesScoped h
    case list a => exact groundTy_rangesScoped (a := a) h
    case refined a p => exact groundTy_rangesScoped (a := a) (Bool.and_eq_true_iff.mp h).1
  theorem groundTys_rangesScoped {ts : List Ty} (h : groundTys ts = true) : rangesScopedTypes 0 ts := by
    cases ts with
    | nil => trivial
    | cons a ts =>
      obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨groundTy_rangesScoped ha,groundTys_rangesScoped ht⟩
end

mutual
  theorem groundVal_rangesScoped {v : Val} (h : groundVal v = true) : v.RangesScoped 0 := by
    cases v <;> simp only [groundVal,Bool.false_eq_true] at h <;> try contradiction
    all_goals try trivial
    case list vs => exact groundVals_rangesScoped h
    case con c ts vs =>
      obtain ⟨ht,hv⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨rangesScopedTypes_iff.mp (groundTys_rangesScoped ht),groundVals_rangesScoped hv⟩
  theorem groundVals_rangesScoped {vs : List Val} (h : groundVals vs = true) : Val.RangesScopedList 0 vs := by
    cases vs with
    | nil => trivial
    | cons v vs =>
      obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨groundVal_rangesScoped hv,groundVals_rangesScoped ht⟩
end

end Benitoite.Release.Refinement
