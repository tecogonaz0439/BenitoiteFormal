import Benitoite.Release.Refinement.MathReadingObligations

/-!
# 含意の義務の列を作る関数と、分散の検査を通る表での data の移しの例
-/
namespace Benitoite.Release.Refinement

open Benitoite.Release.Refinement.Surface.CheckCompare

namespace ObligationExample

open VarianceExample

/-- 分散の表は `Option` の例のプログラムの表。 -/
def optV : DataName → Nat → List Variance := optionProgram.varianceFor

/-- `List[Integer{v | 0 < v}]` から `List[Integer{v | 0 <= v}]` は、要素の型の義務一つ。 -/
theorem list_pos_nonNeg : mathObligations [] optV 5 (.list posInt) (.list nonNegInt) =
    some [(posInt, .le (.integer 0) (.var 0))] := rfl

/-- 共変の data: `Option[Integer{v | 0 < v}]` から `Option[Integer{v | 0 <= v}]` は、型引数の義務一つ。 -/
theorem option_cov : mathObligations [] optV 5 (.data "Option" [posInt]) (.data "Option" [nonNegInt]) =
    some [(posInt, .le (.integer 0) (.var 0))] := rfl

/-- 不変の data（宣言の無い `Box`）では、正規形の違う型引数は断る（計算できる判定で）。 -/
theorem box_inv : mathObligations [] optV 5 (.data "Box" [posInt]) (.data "Box" [nonNegInt]) = none := by decide

/-- 不変の data でも、同じ型引数は義務なしで通る。 -/
theorem box_same : mathObligations [] optV 5 (.data "Box" [posInt]) (.data "Box" [posInt]) = some [] := rfl

/-- 分散の表の長さが型引数の列より短い表（型引数二つの `Option`）では断る（残りの型引数を捨てない）。 -/
theorem short_table : mathObligations [] (fun _ _ => [.covariant]) 5
    (.data "Pair" [posInt, .base .integer]) (.data "Pair" [posInt, nonNegInt]) = none := by decide

/-- 篩を忘れる向きは義務が無い。 -/
theorem forget : mathObligations [] optV 5 posInt (.base .integer) = some [] := rfl

/-- 観測を持たない型（`Lazy[Integer]`）への引数は最上位の篩だけ（ここでは無い）。`Ty.LeQR .math` には
`Integer` から `Lazy[Integer]` の導出は無いが、数学の意味は移る（`Lazy` の型は観測を持たない）。 -/
theorem lazy_any : mathObligations [] optV 5 (.base .integer) (.lazy (.base .integer)) = some [] := rfl

/-- sort の違う型は断る。 -/
theorem sort_mismatch : mathObligations [] optV 5 (.base .string) (.base .integer) = none := by decide

end ObligationExample

namespace ObligationExample

open VarianceExample

/-- 照らしの関数が断るが意味は移る例（完全性の反例）。 -/
theorem box_incomplete (ι : SymbolModel) (η : ObservationEnvModel) :
    (∀ o, MathMeaning (fun _ => none) ι η (.data "Box" [posInt]) o →
      MathMeaning (fun _ => none) ι η (.data "Box" [nonNegInt]) o) ∧
    mathObligations [] optV 5 (.data "Box" [posInt]) (.data "Box" [nonNegInt]) = none :=
  ⟨fun _ h => h.data_noCons.elim, box_inv⟩

end ObligationExample

namespace VarianceExample

/-- `0 < v` から `0 <= v` を導く線形算術の証明書（前提と目標の否定を正規化した二つの線形の事実の和が矛盾する）。 -/
def posNonNegCertificate : Certificate :=
  .refute (.consume (.consume (.consume (.derive (.combine [(0,1),(1,1)] ⟨[0,0],(-2)⟩) (.closeLinear 2)))))

theorem posNonNegCertificate_check (L : LogicDefs) :
    CertificateKernel.check L .empty [] (.lt (.integer 0) (.var 0)) (.le (.integer 0) (.var 0))
      posNonNegCertificate = true := rfl

/-- 要素の型の数学の読みの部分型 `Integer{v | 0 < v} ≤ Integer{v | 0 <= v}`（篩の規則と証明書で、どの表・範囲・文脈
でも成り立つ）。 -/
theorem posInt_le_nonNegInt (L : LogicDefs) (A : ResultScope) (Γ : Ctx) (Φ : List Pred) :
    Ty.LeQR .math optionProgram L A Γ Φ posInt nonNegInt :=
  .refine .refl (by simp [Pred.Sorted, Term.HasSort, Term.References, Term.Shape, Term.VarsIn, Ctx.Readable, Ordinary, Ty.HasSort, Ty.sort?])
    (by simp [Pred.Sorted, Term.HasSort, Term.References, Term.Shape, Term.VarsIn, Ctx.Readable, Ordinary, Ty.HasSort, Ty.sort?])
    (Entails.checkedNil (c := posNonNegCertificate) (posNonNegCertificate_check L) (.hyp List.mem_cons_self))

/-- `option_pos_nonNeg` の前提を外した形。 -/
theorem option_pos_nonNeg_closed (L : LogicDefs) (A : ResultScope) (Γ : Ctx) (Φ : List Pred) :
    TypeArgsLeR .math optionProgram L A Γ Φ (optionProgram.varianceFor "Option" [posInt].length)
      [posInt] [nonNegInt] :=
  option_pos_nonNeg (posInt_le_nonNegInt L A Γ Φ)

/-- data の規則の例: `Option[Integer{v | 0 < v}] ≤ Option[Integer{v | 0 <= v}]`。 -/
theorem option_data_pos_nonNeg (L : LogicDefs) (A : ResultScope) (Γ : Ctx) (Φ : List Pred) :
    Ty.LeQR .math optionProgram L A Γ Φ (.data "Option" [posInt]) (.data "Option" [nonNegInt]) :=
  .data (option_pos_nonNeg_closed L A Γ Φ)

/-- 値の変数を読む篩を型引数に持つ例（`k = 1`）: 外の変数 `x`（番号 0）を読む型 `Integer{v | x < v}` の文脈の下で、
`Option[Integer{v | x < v}]` から `Option[Integer]` が導ける（篩を忘れる規則。照合の対象は束縛の下で `shiftV 1 0`
される）。 -/
theorem option_outer_forget (L : LogicDefs) (A : ResultScope) (Φ : List Pred) :
    Ty.LeQR .math optionProgram L A [some (.base .integer)] Φ
      (.data "Option" [.refined (.base .integer) (.lt (.var 1) (.var 0))]) (.data "Option" [.base .integer]) := by
  refine .data ?_
  rw [show [Ty.refined (.base .integer) (.lt (.var 1) (.var 0))].length = 1 from rfl, optionProgram_variance]
  exact .covariant_cons .forget .nil

end VarianceExample

namespace OptionDataExample

def someCon : ConDecl := ⟨"Option", 1, [.tvar 0]⟩
def noneCon : ConDecl := ⟨"Option", 1, []⟩

/-- `Some` と `None` の構成子を持つ `Option` の表。 -/
def optP : Program := { VarianceExample.optionProgram with
  cons := fun c => if c = "Some" then some someCon else if c = "None" then some noneCon else none }

theorem optP_variance : optP.varianceFor "Option" 1 = [.covariant] := by
  simp [Program.varianceFor, optP, VarianceExample.optionProgram]

theorem optP_valid : optP.VarianceValid := by
  constructor
  · intro d info hi
    simp only [optP, VarianceExample.optionProgram] at hi
    split at hi
    · rename_i eq; subst d; cases hi
      refine ⟨rfl, ?_, by simp, by simp⟩
      intro i variance hv unused
      cases i with
      | zero =>
        cases Option.some.inj hv
        exact False.elim (unused ⟨"Some", someCon, .tvar 0, by simp [optP], rfl, by simp [someCon],
          by simp [Ty.ParamOccurs]⟩)
      | succ i => simp at hv
    · cases hi
  · intro c cd hc
    simp only [optP] at hc
    split at hc
    · cases hc
      constructor
      · intro info hi; simp [optP, VarianceExample.optionProgram, someCon] at hi; cases hi; rfl
      · intro a ha; cases List.mem_singleton.mp ha
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        all_goals simp [Ty.WF, Ty.Sorted, Ty.Declared, Ty.HasKind, Ty.VarianceOK,
          Program.varianceFor, optP, VarianceExample.optionProgram, someCon, TypeCtx.valueParam, Variance.accepts]
    · split at hc
      · cases hc
        constructor
        · intro info hi; simp [optP, VarianceExample.optionProgram, noneCon] at hi; cases hi; rfl
        · intro a ha; simp [noneCon] at ha
      · cases hc

/-- 構成子を持つ表で、`math_sound` の data の場合を一般の補題 `DataTransport.of_valid` で使う形:
`Option[Integer{v | 0 < v}]` の数学の意味は `Option[Integer{v | 0 <= v}]` の数学の意味へ移る。 -/
theorem option_sound {L : LogicDefs} (hL : L.WellFounded) (hR : L.ResultsHold ResultScope.empty.allowed)
    {ι : SymbolModel} (hι : ι.Standard L) {η : ObservationEnvModel} :
    ∀ o, MathMeaning optP.cons ι η (.data "Option" [VarianceExample.posInt]) o →
      MathMeaning optP.cons ι η (.data "Option" [VarianceExample.nonNegInt]) o := by
  have h : Ty.LeQR .math optP L .empty [] [] (.data "Option" [VarianceExample.posInt])
      (.data "Option" [VarianceExample.nonNegInt]) := by
    refine .data ?_
    rw [show [VarianceExample.posInt].length = 1 from rfl, optP_variance]
    refine .covariant_cons ?_ .nil
    exact .refine .refl (by simp [Pred.Sorted, Term.HasSort, Term.References, Term.Shape, Term.VarsIn, Ctx.Readable, Ordinary, Ty.HasSort, Ty.sort?])
      (by simp [Pred.Sorted, Term.HasSort, Term.References, Term.Shape, Term.VarsIn, Ctx.Readable, Ordinary, Ty.HasSort, Ty.sort?])
      (Entails.checkedNil (c := VarianceExample.posNonNegCertificate) (VarianceExample.posNonNegCertificate_check L)
        (.hyp List.mem_cons_self))
  exact h.math_sound hL hR hι (DataTransport.of_valid rfl optP_valid) rfl rfl rfl

end OptionDataExample

end Benitoite.Release.Refinement
