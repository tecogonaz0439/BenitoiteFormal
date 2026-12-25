import Benitoite.Release.Refinement.MathReadingSigs
import Benitoite.Release.Refinement.Surface.CheckCompare

/-!
# 型の構造を照らして含意の義務の列を作る関数と、その健全性

変数の型 `a` から引数の型 `b` への数学の読みの部分型を、核が型の構造を照らして確かめる形の試行である。関数
`mathObligations` は、二つの型の構造を比べて、含意の義務 `(t, q)` の列を返す。義務 `(t, q)` は「観測が型 `t` の数学の
意味を満たせば、その観測を自己に置いた環境で述語 `q` が成り立つ」の意味である。比べ方は次のとおりである。

- `b` が観測を持たなければ、`b` の最上位の篩だけを義務にする（源は `a`）。
- `a` と `b` の sort が違えば断る（`none`）。
- リストは要素の型の対の義務と、最上位の篩の義務。
- 同じ名前の data は、分散の表 `V d n` の位置ごとに、共変は同じ向き、反変は逆の向きの対の義務、不変は正規形の一致
  （計算できる `normTyEq`。`LeCertificate.check` の不変の位置と同じ仕組み）。型引数の列の長さが違うか、分散の表の長さが
  型引数の列の長さと違えば断る（短い表で残りの型引数を確かめずに捨てない）。
- data・リスト以外の同じ sort の型は、最上位の篩の義務だけ。

健全性（`mathObligations_sound`）は、義務が全て成り立てば型 `a` の数学の意味が型 `b` の数学の意味へ移ることである。
`Ty.LeQR .math` の導出を結論にはしない（`Integer` から `Lazy[Integer]`、名前や範囲の違う範囲の型、鍵の型の違う写像の型
では義務が空になるが、`Ty.LeQR .math` の導出は無い）。data の位置は、型引数の移しから data の型の意味を移す性質
（`DataTransport`）と、分散の表がプログラムの表であることを前提に置く。正規形の一致の判定は、判定が真なら正規形が
等しいこと（`normTyEq_spec` の有限の支持の条件の下で成り立つ）を前提に置く。

どれも核の検査・型付けの規則・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

open Benitoite.Release.Refinement.Surface.CheckCompare

/-- 型引数の列の義務。`rec` は一つ小さい燃料の照らしの関数である。列の長さが合わなければ断る。 -/
def argsObligations (s : List Atom) (rec : Ty → Ty → Option (List (Ty × Pred))) :
    List Variance → List Ty → List Ty → Option (List (Ty × Pred))
  | [], [], [] => some []
  | v :: vs, x :: xs, y :: ys =>
    let here : Option (List (Ty × Pred)) := match v with
      | .covariant => rec x y
      | .contravariant => rec y x
      | .invariant => if normTyEq s x y then some [] else none
    match here, argsObligations s rec vs xs ys with
    | some o1, some o2 => some (o1 ++ o2)
    | _, _ => none
  | _, _, _ => none

/-- 型の構造を照らして義務の列を作る（最後の `Nat` は再帰の燃料）。 -/
def mathObligations (s : List Atom) (V : DataName → Nat → List Variance) : Nat → Ty → Ty → Option (List (Ty × Pred))
  | 0, _, _ => none
  | n + 1, a, b =>
    let top := b.refinementPredicates.map (fun q => (a, q))
    match b.sort? with
    | none => some top
    | some srt =>
      if a.sort? = some srt then
        match a.core, b.core with
        | .list x, .list y => (mathObligations s V n x y).map (top ++ ·)
        | .data d xs, .data d' ys =>
          if d = d' ∧ xs.length = ys.length ∧ (V d xs.length).length = xs.length then
            (argsObligations s (mathObligations s V n) (V d xs.length) xs ys).map (top ++ ·)
          else none
        | _, _ => if srt ≠ .data ∧ srt ≠ .list then some top else none
      else none

/-- 義務 `(t, q)` が記号の意味 `ι` と環境 `η` で成り立つ。 -/
def ObligationHolds (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (ob : Ty × Pred) : Prop :=
  ∀ o, MathMeaning cons ι η ob.1 o → ob.2.interpret ι (η.withSelf o) = true

private theorem Ty.sort?_norm_core_obl (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core_obl a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 最上位の篩の義務が成り立てば、型の形を満たす観測は型の意味を満たす。 -/
private theorem MathMeaning.of_top {cons ι η a b o} (hs : MathShape cons ι η b.norm.core o)
    (ha : MathMeaning cons ι η a o)
    (htop : ∀ ob ∈ b.refinementPredicates.map (fun q => (a, q)), ObligationHolds cons ι η ob) :
    MathMeaning cons ι η b o := by
  refine .mk hs (fun p hp => ?_)
  rw [Ty.predicates_norm] at hp
  exact htop (a, p) (List.mem_map.mpr ⟨p, hp, rfl⟩) o ha

/-- 型の形は、正規形の核の型が同じ型の間で移る。 -/
private theorem MathMeaning.shape_of {cons ι η a o} (h : MathMeaning cons ι η a o) : MathShape cons ι η a.norm.core o := by
  cases h with
  | mk hs _ => exact hs

/-- 型引数の列の義務の健全性: 一つ小さい燃料の照らしの関数が健全なら、義務の列が成り立つとき位置ごとの意味の移しが
成り立つ。 -/
theorem argsObligations_sound {cons ι η s} {rec : Ty → Ty → Option (List (Ty × Pred))}
    (hN : ∀ x y, normTyEq s x y = true → x.norm = y.norm)
    (hrec : ∀ x y obs, rec x y = some obs → (∀ ob ∈ obs, ObligationHolds cons ι η ob) →
      ∀ o, MathMeaning cons ι η x o → MathMeaning cons ι η y o) :
    ∀ vs xs ys obs, argsObligations s rec vs xs ys = some obs → (∀ ob ∈ obs, ObligationHolds cons ι η ob) →
      ArgsTransport cons ι η vs xs ys
  | [], [], [], _, _, _ => ArgsTransport.nil
  | v :: vs, x :: xs, y :: ys, obs, h, hobs => by
    simp only [argsObligations] at h
    split at h
    · rename_i o1 o2 h1 h2
      cases h
      have ht := argsObligations_sound hN hrec vs xs ys o2 h2
        (fun ob hob => hobs ob (List.mem_append_right _ hob))
      have h1' : ∀ ob ∈ o1, ObligationHolds cons ι η ob := fun ob hob => hobs ob (List.mem_append_left _ hob)
      refine ArgsTransport.cons ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩ ht
      · subst hv; exact hrec x y o1 h1 h1'
      · subst hv; exact hrec y x o1 h1 h1'
      · subst hv
        simp only at h1
        split at h1
        · rename_i he; exact hN x y he
        · cases h1
    · cases h
  | [], [], _ :: _, _, h, _ => by simp [argsObligations] at h
  | [], _ :: _, _, _, h, _ => by simp [argsObligations] at h
  | _ :: _, [], _, _, h, _ => by simp [argsObligations] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [argsObligations] at h

/-- 照らしの関数の健全性: 義務が全て成り立てば、型 `a` の数学の意味は型 `b` の数学の意味へ移る。 -/
theorem mathObligations_sound {cons ι s V P} (hD : DataTransport cons ι P)
    (hV : ∀ d n, V d n = P.varianceFor d n) (hN : ∀ x y, normTyEq s x y = true → x.norm = y.norm)
    {η : ObservationEnvModel} :
    ∀ n a b obs, mathObligations s V n a b = some obs → (∀ ob ∈ obs, ObligationHolds cons ι η ob) →
      ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o
  | 0, _, _, _, h, _ => by simp [mathObligations] at h
  | n + 1, a, b, obs, h, hobs => by
    intro o ha
    simp only [mathObligations] at h
    split at h
    · rename_i hb
      cases h
      exact MathMeaning.of_top (.unobserved (by rw [Ty.sort?_norm_core_obl]; exact hb)) ha hobs
    · rename_i srt hb
      split at h
      · rename_i has
        split at h
        · rename_i x y hac hbc
          obtain ⟨obs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          have hih := mathObligations_sound hD hV hN n x y obs' h'
            (fun ob hob => hobs ob (List.mem_append_right _ hob))
          have hsa := ha.shape_of
          rw [Ty.core_norm, hac] at hsa
          simp only [Ty.norm] at hsa
          generalize he : Ty.list x.norm = t at hsa
          cases hsa with
          | unobserved h0 => subst he; simp [Ty.sort?] at h0
          | sorted h0 _ hl _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
          | data => cases he
          | list hx =>
            cases he
            refine MathMeaning.of_top ?_ ha (fun ob hob => hobs ob (List.mem_append_left _ hob))
            rw [Ty.core_norm, hbc]
            simp only [Ty.norm]
            exact .list (MathMeaningEach.map (fun o h =>
              (MathMeaning.norm_iff y o).mpr (hih o ((MathMeaning.norm_iff x o).mp h))) _ hx)
        · rename_i d xs d' ys hac hbc
          split at h
          · rename_i hc
            obtain ⟨rfl, hl, hvl⟩ := hc
            obtain ⟨obs', h', rfl⟩ := Option.map_eq_some_iff.mp h
            have hargs := argsObligations_sound hN
              (fun x y obs hxy hh => mathObligations_sound hD hV hN n x y obs hxy hh) _ xs ys obs' h'
              (fun ob hob => hobs ob (List.mem_append_right _ hob))
            rw [hV] at hargs
            have hsa := ha.shape_of
            rw [Ty.core_norm, hac] at hsa
            have hda : MathMeaning cons ι η (.data d xs) o :=
              .mk (by simpa only [Ty.core_norm, Ty.core] using hsa) (by simp [Ty.refinementPredicates])
            have hdb := hD η d xs ys hargs o hda
            refine MathMeaning.of_top ?_ ha (fun ob hob => hobs ob (List.mem_append_left _ hob))
            rw [Ty.core_norm, hbc]
            simpa only [Ty.core_norm, Ty.core] using hdb.shape_of
          · cases h
        · rename_i hnot
          split at h
          · rename_i hsrt
            cases h
            obtain ⟨ob, rfl, hob⟩ := ha.observed has
            exact MathMeaning.of_top (.sorted (by rw [Ty.sort?_norm_core_obl]; exact hb) hsrt.1 hsrt.2 hob) ha hobs
          · cases h
      · cases h

/-! ## 例 -/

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

/-- 分散の表が不変だけの位置からなる data では、型引数の移しから data の型の意味が移る（正規形が等しくなる）。共変・
反変の位置を持つ data の移し（`DataTransport` の一般の形）は、構成子の欄の型の極性に沿う帰納が要り、ここでは示さない。 -/
theorem MathMeaning.data_of_allInvariant {cons ι η d as bs o} {vs : List Variance}
    (hinv : ∀ v ∈ vs, v = Variance.invariant) (ht : ArgsTransport cons ι η vs as bs)
    (h : MathMeaning cons ι η (.data d as) o) : MathMeaning cons ι η (.data d bs) o := by
  obtain ⟨ha, hb, hp⟩ := ht
  have hn : as.map Ty.norm = bs.map Ty.norm := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases hvi : vs[i]? with
    | none =>
      have h1 : as[i]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp hvi; omega)
      have h2 : bs[i]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp hvi; omega)
      rw [h1, h2]
    | some v =>
      have hi : i < vs.length := by
        rcases List.getElem?_eq_some_iff.mp hvi with ⟨hi, _⟩; exact hi
      rw [List.getElem?_eq_getElem (by omega : i < as.length), List.getElem?_eq_getElem (by omega : i < bs.length)]
      simp only [Option.map_some, Option.some.injEq]
      exact (hp i v _ _ hvi (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)).2.2
        (hinv v (List.mem_of_getElem? hvi))
  exact MathMeaning.of_norm_eq (by simp only [Ty.norm, Ty.normTys_eq_map, hn]) h

/-! ## 逆の向き（完全性）

最上位の篩の義務は逆の向きも成り立つ: 型 `a` の意味が型 `b` の意味へ移るなら、`b` の最上位の篩の義務は全て成り立つ。
内側の位置の義務と、断る場合（`none`）は逆の向きが成り立たない。例 `box_incomplete` は、構成子の無い表では
`Box[Integer{v | 0 < v}]` の意味を満たす観測が無いので意味は移るが、照らしの関数は不変の位置で断る形である。 -/

/-- 最上位の篩の義務の完全性。 -/
theorem topObligations_complete {cons ι η a b}
    (h : ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o) :
    ∀ ob ∈ b.refinementPredicates.map (fun q => (a, q)), ObligationHolds cons ι η ob := by
  intro ob hob o ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hob
  cases h o ha with
  | mk _ hp => exact hp q (by rw [Ty.predicates_norm]; exact hq)

/-- 構成子の無い表では、data の型の意味を満たす観測は無い。 -/
theorem MathMeaning.data_noCons {ι η d ts o} (h : MathMeaning (fun _ => none) ι η (.data d ts) o) : False := by
  cases h with
  | mk hs _ =>
    simp only [Ty.norm, Ty.normTys_eq_map, Ty.core] at hs
    generalize he : Ty.data d (ts.map Ty.norm) = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact hd h0.symm
    | data hc => cases hc
    | list => cases he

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

end Benitoite.Release.Refinement
