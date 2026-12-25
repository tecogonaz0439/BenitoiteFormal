import Benitoite.Release.Refinement.MathReadingValue

/-!
# 部分値の範囲の対象の整形式

値が保持する範囲の対象の整形式（`Val.TargetsWF`）は、リストの部分列（`listSlice` の値）、リストの要素（`listAt` の
値）、構成子の欄（欄の射影の値）に受け継がれる。型付けから得る整形式（`HasTypeVQ.targets_wf`）を、部分値を読む葉の
健全性へ渡すときに使う。
-/
namespace Benitoite.Release.Refinement

theorem Val.targetsWFList_iff : (vs : List Val) → (Val.TargetsWFList vs ↔ ∀ v ∈ vs, v.TargetsWF)
  | [] => by simp [Val.TargetsWFList]
  | v :: vs => by simp [Val.TargetsWFList, Val.targetsWFList_iff vs]

theorem Val.TargetsWFList.getElem {vs : List Val} {i : Nat} {v : Val} (h : Val.TargetsWFList vs)
    (hv : vs[i]? = some v) : v.TargetsWF :=
  (Val.targetsWFList_iff vs).1 h v (List.mem_of_getElem? hv)

theorem Val.TargetsWFList.sublist {vs ws : List Val} (h : Val.TargetsWFList vs) (hs : ws.Sublist vs) :
    Val.TargetsWFList ws :=
  (Val.targetsWFList_iff ws).2 fun v hv => (Val.targetsWFList_iff vs).1 h v (hs.subset hv)

/-- リストの部分列（`listSlice` の値の形 `(elems.drop a).take n`）は、元のリストの値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.list_slice {elems : List Val} (h : (Val.list elems).TargetsWF) (a n : Nat) :
    (Val.list ((elems.drop a).take n)).TargetsWF := by
  simp only [Val.TargetsWF]
  exact h.list_elems.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-- リストの要素（`listAt` の値）は、元のリストの値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.list_getElem {elems : List Val} {i : Nat} {v : Val} (h : (Val.list elems).TargetsWF)
    (hv : elems[i]? = some v) : v.TargetsWF :=
  h.list_elems.getElem hv

/-- 構成子の値の欄（欄の射影の値）は、元の値の範囲の対象の整形式を受け継ぐ。 -/
theorem Val.TargetsWF.con_getElem {c : ConName} {tys : List Ty} {args : List Val} {i : Nat} {v : Val}
    (h : (Val.con c tys args).TargetsWF) (hv : args[i]? = some v) : v.TargetsWF :=
  h.con_args.getElem hv

end Benitoite.Release.Refinement
