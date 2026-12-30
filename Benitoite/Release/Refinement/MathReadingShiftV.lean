import Benitoite.Release.Refinement.MathReading
import Benitoite.Release.Refinement.LogicSound
import Benitoite.Release.Refinement.ConjunctionMeaning
import Benitoite.Release.Refinement.ObservationInterpretation
import Benitoite.Release.Refinement.ScopePublicValues
import Benitoite.Release.Refinement.TypeBounds

/-!
# 値の変数の番号のずらしと型の数学の意味

値の番号をずらした型を、番号の対応する環境で読む数学の意味は、もとの型の意味と同じである（`MathMeaning.shiftV`）。
一つの束縛の下の形（`MathMeaning.shift_withSelf`）は、結果の篩の範囲の主張を自己を置いた環境へ移すときと、文脈の型の
数学の意味（`MathReadingCtx.lean`）で使う。
-/
namespace Benitoite.Release.Refinement

/-! ## 値の変数の番号のずらしと、自己を置いた環境 -/

/-- 値の番号をずらした述語を自己を置いた環境で読む値は、もとの述語を、番号を戻した環境で読む値である（自己は
ずらさない）。 -/
theorem ObservationEnvModel.withSelf_shiftIndex {η η' : ObservationEnvModel} {k c : Nat}
    (hη : ∀ i, η' (shiftIndex k c i) = η i) (o : Option Observation) :
    (fun i => (η'.withSelf o) (shiftIndex k (c + 1) i)) = η.withSelf o := by
  funext i
  cases i with
  | zero => simp [shiftIndex, ObservationEnvModel.withSelf]
  | succ i =>
    have he : shiftIndex k (c + 1) (i + 1) = shiftIndex k c i + 1 := by
      unfold shiftIndex
      split <;> split <;> omega
    rw [he]
    exact hη i

mutual
  /-- 型の数学の意味は、値の番号のずらしで保たれる（ずらした型を、番号の対応する環境で読む）。data の形は構成子の
  欄の型が値の変数について閉じていることを持つので、欄の型の代入とずらしが入れ替わる。 -/
  theorem MathMeaning.shiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {a : Ty} {o : Option Observation}
      (h : MathMeaning cons ι η a o) : MathMeaning cons ι η' (a.shiftV k c) o :=
    match h with
    | .mk hs hp => .mk (by rw [Ty.norm_shiftV, Ty.core_shiftV]; exact MathShape.shiftV hη hs) (by
        rw [Ty.norm_shiftV, Ty.predicates_shiftV]
        intro p hp'
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
        rw [Pred.shiftV, Pred.interpret_rename_model, ObservationEnvModel.withSelf_shiftIndex hη]
        exact hp q hq)
  theorem MathShape.shiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {t : Ty} {o : Option Observation}
      (h : MathShape cons ι η t o) : MathShape cons ι η' (t.shiftV k c) o :=
    match h with
    | .unobserved hs => .unobserved (by rw [Ty.sort?_shiftV]; exact hs)
    | .sorted hs hd hl hob => .sorted (by rw [Ty.sort?_shiftV]; exact hs) hd hl hob
    | @MathShape.data _ _ _ d ts c' fs cd hc hd hn hw hf => by
      simp only [Ty.shiftV, shiftVTys_eq_map]
      refine .data hc hd (by rw [List.length_map]; exact hn) hw ?_
      have he : cd.args.map (Ty.subst (ts.map (Ty.shiftV k c)) []) =
          (cd.args.map (Ty.subst ts [])).map (Ty.shiftV k c) := by
        rw [List.map_map]
        exact List.map_congr_left (fun b hb => (Ty.subst_shiftV_closed (hw b hb) ts k c).symm)
      rw [he]
      exact MathMeanings.shiftV hη hf
    | .list hx => by
      simp only [Ty.shiftV]
      exact .list (MathMeaningEach.shiftV hη hx)
  theorem MathMeanings.shiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {as : List Ty} {os : List (Option Observation)}
      (h : MathMeanings cons ι η as os) : MathMeanings cons ι η' (as.map (Ty.shiftV k c)) os :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.shiftV hη h) (MathMeanings.shiftV hη hs)
  theorem MathMeaningEach.shiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {a : Ty} {xs : List (Option Observation)}
      (h : MathMeaningEach cons ι η a xs) : MathMeaningEach cons ι η' (a.shiftV k c) xs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.shiftV hη h) (MathMeaningEach.shiftV hη hs)
end

/-- 自己を置いた環境は、番号を一つずらした読みで外の環境と対応する。 -/
theorem ObservationEnvModel.withSelf_shift_one (η : ObservationEnvModel) (o : Option Observation) :
    ∀ i, (η.withSelf o) (shiftIndex 1 0 i) = η i := by
  intro i
  simp [shiftIndex, ObservationEnvModel.withSelf]

/-- 一つの束縛の下の型の意味: 外の環境で型 `a` の意味を満たす観測は、自己を置いた環境で、一つずらした型の意味を
満たす。 -/
theorem MathMeaning.shift_withSelf {cons ι η a o} (o' : Option Observation) (h : MathMeaning cons ι η a o) :
    MathMeaning cons ι (η.withSelf o') (a.shiftV 1 0) o :=
  h.shiftV (ObservationEnvModel.withSelf_shift_one η o')

end Benitoite.Release.Refinement
