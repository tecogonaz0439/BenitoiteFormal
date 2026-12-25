import Benitoite.Release.Refinement.Surface.ReflectDeclarations

/-!
# 表層の写しは値の大きさの記号を作らない

論理の組込み `LogicBuiltin.dataSize` は停止の義務の measure を項で読むための記号で、利用者の篩と本体には現れない。
表層の宣言・本体・`decreases` の写しが組込みの記号の適用を作るのは、整数の除算と剰余（`Expr.reflectValue?` と
`Expr.reflectCases?` の `intDiv`・`intMod`）、リストのパターンの要素と残り（`listAtTerm`・`listSliceTerm`）と、組込みの
呼出しの写し `ReflectTermEnv.primCallObserved?` だけである。前の二つは記号を字面で `intDiv`・`intMod`・`listAt`・
`listSlice` に決める。後者について、写した項の最外が `dataSize` の適用になるのは、引数の項を
そのまま返す場合（幅を広げる変換）に限ることを示す。したがって写しの作る新しい記号の適用は `dataSize` にならない。
-/
namespace Benitoite.Release.Refinement

/-- 項の最外の記号の適用の組込み。 -/
def Term.headBuiltin? : Term → Option LogicBuiltin
  | .app (.builtin b) _ _ => some b
  | _ => none

namespace Surface

/-- 幅を広げる変換の写しは、引数の項をそのまま返す。 -/
theorem reflectWidenTerm?_mem {positions : List Nat} {xs : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (h : reflectWidenTerm? positions xs = some (t, a)) : ∃ x ∈ xs, x.1 = t := by
  unfold reflectWidenTerm? at h
  split at h
  · rename_i x
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨x, List.mem_singleton_self x, h.1⟩
    · cases h
  · cases h

/-- 長さ・大きさの measure の項の写しの形の最外は、記号の適用でない。 -/
private theorem measure_if_head {m : Measure} {u : Term} {w w' : Option ErasedTy} {r : ErasedTy} {t : Term}
    {a : ErasedTy} (h : (if (w == w') = true then some (Term.measure m u, r) else none) = some (t, a)) :
    t.headBuiltin? = none := by
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  · cases h

/-- 長さ・大きさの measure の写しの最外は、記号の適用でない。 -/
theorem reflectMeasureTerm?_head {b : PrimName} {ts : List Ty} {positions : List Nat} {xs : List (Term × ErasedTy)}
    {t : Term} {a : ErasedTy} (h : reflectMeasureTerm? b ts positions xs = some (t, a)) : t.headBuiltin? = none := by
  unfold reflectMeasureTerm? at h
  split at h
  · exact measure_if_head h
  · cases h

/-- 組込みの呼出しの写しの最外が `dataSize` の適用なら、それは引数の項の一つである（写しは `dataSize` の適用を新しく
作らない）。 -/
theorem ReflectTermEnv.primCallObserved?_dataSize {E : ReflectTermEnv} {b : PrimName} {ts : List Ty}
    {positions : List Nat} {srcs : List Expr} {xs : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (h : E.primCallObserved? b ts positions srcs xs = some (t, a)) (ht : t.headBuiltin? = some .dataSize) :
    ∃ x ∈ xs, x.1 = t := by
  unfold ReflectTermEnv.primCallObserved? at h
  split at h
  · cases h
  · split at h
    · split at h
      · exact reflectWidenTerm?_mem h
      · cases h
    · split at h
      · split at h
        · split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1] at ht
              cases ht
            · cases h
          · cases h
        · cases h
      · split at h
        · split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1] at ht
              cases ht
            · cases h
          · cases h
        · rw [reflectMeasureTerm?_head h] at ht
          cases ht

/- 写しが組込みの記号の適用を作る部品の最外の記号: どれも `dataSize` でない。 -/
example : (regexMatchTerm (.string "a") (.string "b")).headBuiltin? = some .regexMatch := rfl
example : (regexPatternTerm (.string "b")).headBuiltin? = some .regexPattern := rfl
example (s : «Sort») (l k : Term) (rd : Option (DataName × ErasedTyList)) :
    (listAtTerm s l k rd).headBuiltin? = some .listAt := rfl
example (l a b : Term) : (listSliceTerm l a b).headBuiltin? = some .listSlice := rfl

end Surface

end Benitoite.Release.Refinement
