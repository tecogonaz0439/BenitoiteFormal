import Benitoite.Release.Refinement.MathReadingSigs
import Benitoite.Release.Refinement.Surface.CheckCompare
import Benitoite.Release.Refinement.VarianceTransport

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
（`DataTransport`）と、分散の表がプログラムの表であることを前提に置く。正規形の一致の判定は、有限の原子の列 `s` で比べる
ので、二つの型が `s` に支持されること（`Ty.Support`）を前提に置き、`normTyEq_spec` で正規形の一致に移す（`s` に無い原子を
持つ型では、判定は真も偽も誤って返しうる）。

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
    (hrec : ∀ x y obs, x.Support (· ∈ s) → y.Support (· ∈ s) → rec x y = some obs →
      (∀ ob ∈ obs, ObligationHolds cons ι η ob) → ∀ o, MathMeaning cons ι η x o → MathMeaning cons ι η y o) :
    ∀ vs xs ys obs, Ty.SupportList (· ∈ s) xs → Ty.SupportList (· ∈ s) ys →
      argsObligations s rec vs xs ys = some obs → (∀ ob ∈ obs, ObligationHolds cons ι η ob) →
      ArgsTransport cons ι η vs xs ys
  | [], [], [], _, _, _, _, _ => ArgsTransport.nil
  | v :: vs, x :: xs, y :: ys, obs, hxs, hys, h, hobs => by
    obtain ⟨hx, hxs⟩ := hxs
    obtain ⟨hy, hys⟩ := hys
    simp only [argsObligations] at h
    split at h
    · rename_i o1 o2 h1 h2
      cases h
      have ht := argsObligations_sound hrec vs xs ys o2 hxs hys h2
        (fun ob hob => hobs ob (List.mem_append_right _ hob))
      have h1' : ∀ ob ∈ o1, ObligationHolds cons ι η ob := fun ob hob => hobs ob (List.mem_append_left _ hob)
      refine ArgsTransport.cons ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩ ht
      · subst hv; exact hrec x y o1 hx hy h1 h1'
      · subst hv; exact hrec y x o1 hy hx h1 h1'
      · subst hv
        simp only at h1
        split at h1
        · rename_i he; exact (normTyEq_spec hx hy).mp he
        · cases h1
    · cases h
  | [], [], _ :: _, _, _, _, h, _ => by simp [argsObligations] at h
  | [], _ :: _, _, _, _, _, h, _ => by simp [argsObligations] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [argsObligations] at h
  | _ :: _, _ :: _, [], _, _, _, h, _ => by simp [argsObligations] at h

/-- 照らしの関数の健全性: 二つの型が原子の列 `s` に支持されるとき、義務が全て成り立てば、型 `a` の数学の意味は型 `b`
の数学の意味へ移る。 -/
theorem mathObligations_sound {cons ι s V P} (hD : DataTransport cons ι P)
    (hV : ∀ d n, V d n = P.varianceFor d n) {η : ObservationEnvModel} :
    ∀ n a b obs, a.Support (· ∈ s) → b.Support (· ∈ s) → mathObligations s V n a b = some obs →
      (∀ ob ∈ obs, ObligationHolds cons ι η ob) → ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o
  | 0, _, _, _, _, _, h, _ => by simp [mathObligations] at h
  | n + 1, a, b, obs, hpa, hpb, h, hobs => by
    have hca := (Ty.support_core_iff _ a).mpr hpa
    have hcb := (Ty.support_core_iff _ b).mpr hpb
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
          rw [hac] at hca
          rw [hbc] at hcb
          simp only [Ty.Support] at hca hcb
          have hih := mathObligations_sound hD hV n x y obs' hca hcb h'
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
            rw [hac] at hca
            rw [hbc] at hcb
            simp only [Ty.Support] at hca hcb
            have hargs := argsObligations_sound
              (fun x y obs hx hy hxy hh => mathObligations_sound hD hV n x y obs hx hy hxy hh) _ xs ys obs'
              hca hcb h' (fun ob hob => hobs ob (List.mem_append_right _ hob))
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
反変の位置を持つ data の移し（`DataTransport` の一般の形）は、宣言の分散の検査 `Program.VarianceValid` から、構成子の
欄の型の極性に沿う帰納で示す（下の `DataTransport.of_valid`）。 -/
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

/-! ## 宣言の分散の検査を通る表での data の移し

`DataTransport` を、構成子の表がプログラムの表で宣言の分散の検査（`Program.VarianceValid`）を通るときに示す。
data の型の意味は観測の data の値の欄を通して入れ子になるので、観測の大きさの上限 `k` で区切った形
（`ArgsTransportBounded`・`DataTransportBounded`）を `k` の強い帰納法で示し、各段では欄の型の構造の帰納法で
極性（`Ty.VarianceOK`）に沿って移す。 -/

/-- 観測の大きさが `m` より小さい観測についての、極性に沿った数学の意味の移し。 -/
def MathPolar (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (m : Nat) :
    Polarity → Ty → Ty → Prop
  | .positive, x, y => ∀ o, sizeOf o < m → MathMeaning cons ι η x o → MathMeaning cons ι η y o
  | .negative, x, y => ∀ o, sizeOf o < m → MathMeaning cons ι η y o → MathMeaning cons ι η x o
  | .both, x, y => x.norm = y.norm

/-- `ArgsTransport` を、観測の大きさが `k` より小さい観測に限った形。 -/
def ArgsTransportBounded (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (k : Nat) (vs : List Variance) (as bs : List Ty) : Prop :=
  as.length = vs.length ∧ bs.length = vs.length ∧
    ∀ (i : Nat) (v : Variance) (a b : Ty), vs[i]? = some v → as[i]? = some a → bs[i]? = some b →
      MathPolar cons ι η k v.polarity a b

/-- `DataTransport` を、観測の大きさが `k` より小さい観測に限った形。 -/
def DataTransportBounded (cons : ConName → Option ConDecl) (ι : SymbolModel) (P : Program) (k : Nat) : Prop :=
  ∀ η d as bs, ArgsTransportBounded cons ι η k (P.varianceFor d as.length) as bs →
    ∀ o, sizeOf o < k → MathMeaning cons ι η (.data d as) o → MathMeaning cons ι η (.data d bs) o

theorem MathPolar.of_norm_eq {cons ι η m} (p : Polarity) {x y : Ty} (h : x.norm = y.norm) :
    MathPolar cons ι η m p x y := by
  cases p
  · exact fun _ _ hx => MathMeaning.of_norm_eq h hx
  · exact fun _ _ hy => MathMeaning.of_norm_eq h.symm hy
  · exact h

theorem MathPolar.mono {cons ι η m m'} (hm : m' ≤ m) {p x y} (h : MathPolar cons ι η m p x y) :
    MathPolar cons ι η m' p x y := by
  cases p
  · exact fun o ho hx => h o (Nat.lt_of_lt_of_le ho hm) hx
  · exact fun o ho hy => h o (Nat.lt_of_lt_of_le ho hm) hy
  · exact h

theorem MathPolar.norm {cons ι η m p x y} (h : MathPolar cons ι η m p x y) :
    MathPolar cons ι η m p x.norm y.norm := by
  cases p
  · exact fun o ho hx => (MathMeaning.norm_iff y o).mpr (h o ho ((MathMeaning.norm_iff x o).mp hx))
  · exact fun o ho hy => (MathMeaning.norm_iff x o).mpr (h o ho ((MathMeaning.norm_iff y o).mp hy))
  · show x.norm.norm = y.norm.norm
    rw [Ty.norm_idem, Ty.norm_idem]; exact h

/-- 極性を裏返すと、二つの型を入れ替えた移しになる。 -/
theorem MathPolar.flip {cons ι η m p x y} (h : MathPolar cons ι η m p.flip x y) :
    MathPolar cons ι η m p y x := by
  cases p
  · exact h
  · exact h
  · exact (show x.norm = y.norm from h).symm

@[simp] theorem Polarity.positive_compose (v : Variance) : Polarity.positive.compose v = v.polarity := by
  cases v <;> rfl

@[simp] theorem Polarity.negative_compose (v : Variance) : Polarity.negative.compose v = v.polarity.flip := by
  cases v <;> rfl

/-- 型の変数の位置ごとの移しを持つ代入の環境の組。 -/
structure MathEnvRel (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (m : Nat)
    (vs : List Variance) (θ τ : SubstEnv) : Prop where
  types : ∀ (i : Nat) (v : Variance), vs[i]? = some v → MathPolar cons ι η m v.polarity (θ.types i) (τ.types i)
  rows : θ.rows = τ.rows
  ranges : θ.ranges = τ.ranges
  values : θ.values = τ.values

theorem MathEnvRel.eq {cons ι η m vs θ τ} (h : MathEnvRel cons ι η m vs θ τ) : VarianceEnvEq vs θ τ :=
  ⟨fun i hi => h.types i .invariant hi, h.rows, h.ranges, h.values⟩

theorem MathEnvRel.param {cons ι η m vs θ τ i p} (h : MathEnvRel cons ι η m vs θ τ)
    (hi : ∃ v, vs[i]? = some v ∧ v.accepts p) : MathPolar cons ι η m p (θ.types i) (τ.types i) := by
  obtain ⟨v, hv, hp⟩ := hi
  have hr := h.types i v hv
  cases v <;> cases p <;> simp only [Variance.accepts] at hp <;> try contradiction
  all_goals first | exact hr | exact MathPolar.of_norm_eq _ hr

private theorem sizeOf_mem_lt {o : Option Observation} {xs : List (Option Observation)} (h : o ∈ xs) :
    sizeOf o < sizeOf xs := List.sizeOf_lt_of_mem h

/-- 要素ごとの意味を、要素ごとの写しで移す。 -/
theorem MathMeaningEach.map_mem {cons ι η a b} :
    ∀ xs, (∀ o ∈ xs, MathMeaning cons ι η a o → MathMeaning cons ι η b o) →
      MathMeaningEach cons ι η a xs → MathMeaningEach cons ι η b xs
  | [], _, _ => .nil
  | o :: os, f, h => by
    cases h with
    | cons h hs =>
      exact .cons (f o List.mem_cons_self h)
        (MathMeaningEach.map_mem os (fun o' ho' => f o' (List.mem_cons_of_mem _ ho')) hs)

/-- 欄ごとの意味を、欄の型ごとの写しで移す。 -/
theorem MathMeanings.map_mem {cons ι η} {f g : Ty → Ty} :
    ∀ (as : List Ty) (fs : List (Option Observation)),
      (∀ a ∈ as, ∀ o ∈ fs, MathMeaning cons ι η (f a) o → MathMeaning cons ι η (g a) o) →
      MathMeanings cons ι η (as.map f) fs → MathMeanings cons ι η (as.map g) fs
  | [], _, _, h => by cases h; exact .nil
  | a :: as, fs, hf, h => by
    cases h with
    | cons h hs =>
      exact .cons (hf a List.mem_cons_self _ List.mem_cons_self h)
        (MathMeanings.map_mem as _ (fun a' ha' o ho => hf a' (List.mem_cons_of_mem _ ha') o
          (List.mem_cons_of_mem _ ho)) hs)

/-- 観測の大きさの上限の下で、リストの型の意味は要素の型の写しで移る。 -/
theorem MathPolar.list {cons ι η m p x y} (h : MathPolar cons ι η m p x y) :
    MathPolar cons ι η m p (.list x) (.list y) := by
  have key : ∀ {x y : Ty}, (∀ o, sizeOf o < m → MathMeaning cons ι η x o → MathMeaning cons ι η y o) →
      ∀ o, sizeOf o < m → MathMeaning cons ι η (.list x) o → MathMeaning cons ι η (.list y) o := by
    intro x y f o ho hx
    cases hx with
    | mk hs _ =>
      simp only [Ty.norm, Ty.core] at hs
      generalize he : Ty.list x.norm = t at hs
      cases hs with
      | unobserved h0 => subst he; simp [Ty.sort?] at h0
      | sorted h0 _ hl _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
      | data => cases he
      | @list _ xs hxs =>
        cases he
        refine .mk ?_ (by simp [Ty.predicates_norm, Ty.refinementPredicates])
        simp only [Ty.norm, Ty.core]
        refine .list (MathMeaningEach.map_mem _ (fun o' hm h' => ?_) hxs)
        have hlt : sizeOf o' < m := by
          have h1 := sizeOf_mem_lt hm
          simp only [Option.some.sizeOf_spec, Observation.listValue.sizeOf_spec] at ho
          omega
        exact (MathMeaning.norm_iff y o').mpr (f o' hlt ((MathMeaning.norm_iff x o').mp h'))
  cases p
  · exact key h
  · exact key h
  · show (Ty.list x).norm = (Ty.list y).norm
    simp only [Ty.norm]; exact congrArg Ty.list (show x.norm = y.norm from h)

mutual
  /-- 欄の型の極性に沿った移し: 代入の環境の組が位置ごとに移り、観測の大きさが `m` より小さい data の移しがあるとき、
  型の極性の検査を通る型は、二つの環境で束ねた型の間で移る。 -/
  theorem Ty.mathPolar_rawBind {cons ι P m} (H : DataTransportBounded cons ι P m) {η vs θ τ}
      (he : MathEnvRel cons ι η m vs θ τ) (a : Ty) (p : Polarity) (h : a.VarianceOK P vs p) :
      MathPolar cons ι η m p (a.rawBind θ) (a.rawBind τ) := by
    by_cases hb : p = .both
    · subst p; exact Ty.VarianceOK.invariant a h he.eq
    cases a with
    | tvar i => exact he.param h
    | base _ | bytes | ctor _ | pathBases | scopePattern _ => exact .of_norm_eq p rfl
    | «opaque» o ix => apply MathPolar.of_norm_eq p; simp only [Ty.rawBind, he.ranges]
    | «scoped» o k ix => apply MathPolar.of_norm_eq p; simp only [Ty.rawBind, he.ranges]
    | reference a => exact .of_norm_eq p (Ty.VarianceOK.invariant (.reference a) h he.eq)
    | set a => exact .of_norm_eq p (Ty.VarianceOK.invariant (.set a) h he.eq)
    | dict cl a => exact .of_norm_eq p (Ty.VarianceOK.invariant (.dict cl a) h he.eq)
    | cont a b e => exact .of_norm_eq p (Ty.VarianceOK.invariant (.cont a b e) h he.eq)
    | external id as => exact .of_norm_eq p (Ty.VarianceOK.invariant (.external id as) h he.eq)
    | tapp i as => exact .of_norm_eq p (Ty.VarianceOK.invariant (.tapp i as) h he.eq)
    | list a => exact (Ty.mathPolar_rawBind H he a p h).list
    | lazy a =>
      have hu : ∀ x : Ty, ∀ o, MathMeaning cons ι η (.lazy x) o :=
        fun x o => .of_unobserved (by simp [Ty.sort?]) (by simp [Ty.refinementPredicates])
      cases p
      · exact fun o _ _ => hu _ o
      · exact fun o _ _ => hu _ o
      · exact False.elim (hb rfl)
    | fn ns ps r e =>
      have hu : ∀ ps r e, ∀ o, MathMeaning cons ι η (.fn ns ps r e) o :=
        fun _ _ _ o => .of_unobserved (by simp [Ty.sort?]) (by simp [Ty.refinementPredicates])
      cases p
      · exact fun o _ _ => hu _ _ _ o
      · exact fun o _ _ => hu _ _ _ o
      · exact False.elim (hb rfl)
    | dependentFn t =>
      have hu : ∀ t, ∀ o, MathMeaning cons ι η (.dependentFn t) o :=
        fun _ o => .of_unobserved (by simp [Ty.sort?]) (by simp [Ty.refinementPredicates])
      cases p
      · exact fun o _ _ => hu _ o
      · exact fun o _ _ => hu _ o
      · exact False.elim (hb rfl)
    | map k a =>
      have hu : ∀ k a k' a', ∀ o, MathMeaning cons ι η (.map k a) o → MathMeaning cons ι η (.map k' a') o :=
        fun _ _ _ _ _ h => MathMeaning.sorted_transfer (s := .map) (by simp [Ty.sort?]) (by simp [Ty.sort?])
          (by decide) (by decide) (by simp [Ty.refinementPredicates]) h
      cases p
      · exact fun o _ h => hu _ _ _ _ o h
      · exact fun o _ h => hu _ _ _ _ o h
      · exact False.elim (hb rfl)
    | refined a q =>
      have hr := Ty.mathPolar_rawBind H he a p h
      change MathPolar cons ι η m p (.refined (a.rawBind θ) (predBind (upValues θ.values) q))
        (.refined (a.rawBind τ) (predBind (upValues τ.values) q))
      rw [he.values]
      cases p
      · exact fun o ho hx => MathMeaning.refined_iff.mpr
          ⟨hr o ho (MathMeaning.refined_iff.mp hx).1, (MathMeaning.refined_iff.mp hx).2⟩
      · exact fun o ho hx => MathMeaning.refined_iff.mpr
          ⟨hr o ho (MathMeaning.refined_iff.mp hx).1, (MathMeaning.refined_iff.mp hx).2⟩
      · exact False.elim (hb rfl)
    | data d as =>
      have hr := Ty.mathPolar_args H he (P.varianceFor d as.length) as p h
      have hl : (rawBindTys θ as).length = as.length := by simp [rawBindTys_eq_map]
      have hl' : (rawBindTys τ as).length = as.length := by simp [rawBindTys_eq_map]
      cases p
      · refine fun o ho hx => H η d _ _ ⟨by rw [hl]; simp, by rw [hl']; simp, ?_⟩ o ho hx
        intro i v x y hv hx hy
        rw [hl] at hv
        simp only [rawBindTys_eq_map, List.getElem?_map, Option.map_eq_some_iff] at hx hy
        obtain ⟨x0, hx0, rfl⟩ := hx
        obtain ⟨y0, hy0, rfl⟩ := hy
        rw [hx0] at hy0; cases hy0
        simpa using hr.2 i v x0 hv hx0
      · refine fun o ho hy => H η d _ _ ⟨by rw [hl']; simp, by rw [hl]; simp, ?_⟩ o ho hy
        intro i v x y hv hx hy
        rw [hl'] at hv
        simp only [rawBindTys_eq_map, List.getElem?_map, Option.map_eq_some_iff] at hx hy
        obtain ⟨x0, hx0, rfl⟩ := hx
        obtain ⟨y0, hy0, rfl⟩ := hy
        rw [hx0] at hy0; cases hy0
        exact MathPolar.flip (by simpa using hr.2 i v x0 hv hx0)
      · exact False.elim (hb rfl)
  theorem Ty.mathPolar_args {cons ι P m} (H : DataTransportBounded cons ι P m) {η vs θ τ}
      (he : MathEnvRel cons ι η m vs θ τ) (ws : List Variance) (as : List Ty) (p : Polarity)
      (h : varianceArgsOK P vs p ws as) :
      as.length = ws.length ∧ ∀ (i : Nat) (w : Variance) (a : Ty), ws[i]? = some w → as[i]? = some a →
        MathPolar cons ι η m (p.compose w) (a.rawBind θ) (a.rawBind τ) := by
    cases ws <;> cases as <;> simp only [varianceArgsOK] at h
    case nil.nil => exact ⟨rfl, fun _ _ _ hw => by simp at hw⟩
    case cons.cons w ws a as =>
      have h0 := Ty.mathPolar_rawBind H he a (p.compose w) h.1
      have hs := Ty.mathPolar_args H he ws as p h.2
      refine ⟨by simp [hs.1], fun i w' a' hw ha => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw ha
        subst hw ha; exact h0
      | succ i =>
        simp only [List.getElem?_cons_succ] at hw ha
        exact hs.2 i w' a' hw ha
    all_goals contradiction
end

/-- 型の引数の組の位置ごとの移しから、`typeEnvAt` の環境の組の移しを作る。 -/
theorem ArgsTransportBounded.env {cons ι η k vs as bs} (h : ArgsTransportBounded cons ι η k vs as bs) :
    MathEnvRel cons ι η k vs (typeEnvAt 0 (as.map Ty.norm) []) (typeEnvAt 0 (bs.map Ty.norm) []) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro i v hv
  obtain ⟨hla, hlb, hp⟩ := h
  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
  have hia : i < as.length := hla ▸ hi
  have hib : i < bs.length := hlb ▸ hi
  have hr := (hp i v as[i] bs[i] hv (List.getElem?_eq_getElem hia) (List.getElem?_eq_getElem hib)).norm
  simpa only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map, hia, hib,
    List.getElem?_map, List.getElem?_eq_getElem, Option.map_some, Option.getD_some, shiftTypes_zero] using hr

/-- 宣言の分散の検査を通る表で、観測の大きさの上限ごとに data の移しが成り立つ。 -/
theorem DataTransportBounded.of_valid {ι P} (hV : P.VarianceValid) :
    ∀ k, DataTransportBounded P.cons ι P k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k IH =>
  intro η d as bs ht o ho h
  cases h with
  | mk hs _ =>
    simp only [Ty.norm, Ty.normTys_eq_map, Ty.core] at hs
    generalize he : Ty.data d (as.map Ty.norm) = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hd
    | list => cases he
    | @data d' ts c fs cd hc hd hn hwf hms =>
      injection he with he1 he2
      subst he1; subst he2
      simp only [List.length_map] at hn
      have hm : sizeOf (some (Observation.dataValue c fs)) < k := ho
      have H := IH _ hm
      have hlb : bs.length = as.length := by
        rw [ht.2.1, Program.varianceFor_length]
      have henv := (show ArgsTransportBounded P.cons ι η (sizeOf (some (Observation.dataValue c fs)))
          (P.varianceFor d as.length) as bs from
        ⟨ht.1, ht.2.1, fun i v a b hv ha hb => (ht.2.2 i v a b hv ha hb).mono (Nat.le_of_lt hm)⟩).env
      have hfield : ∀ a ∈ cd.args, Ty.VarianceOK P (P.varianceFor d as.length) .positive a := by
        intro a ha
        have := ((hV.2 c cd hc).2 a ha).2.2
        rwa [hd, hn] at this
      refine .mk ?_ (by simp [Ty.norm, Ty.refinementPredicates])
      simp only [Ty.norm, Ty.normTys_eq_map, Ty.core]
      refine .data hc hd (by simp [hn, hlb]) hwf ?_
      refine MathMeanings.map_mem _ _ (fun a ha o' hmem h' => ?_) hms
      have hlt : sizeOf o' < sizeOf (some (Observation.dataValue c fs)) := by
        have h1 := sizeOf_mem_lt hmem
        simp only [Option.some.sizeOf_spec, Observation.dataValue.sizeOf_spec]
        omega
      have hr := Ty.mathPolar_rawBind H henv a .positive (hfield a ha)
      simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind] at h' ⊢
      exact (MathMeaning.norm_iff _ o').mpr (hr o' hlt ((MathMeaning.norm_iff _ o').mp h'))

/-- 構成子の表がプログラムの表で、宣言の分散の検査を通るとき、data の型の意味は型引数の移しで移る。 -/
theorem DataTransport.of_valid {cons ι P} (hc : cons = P.cons) (hV : P.VarianceValid) :
    DataTransport cons ι P := by
  subst hc
  intro η d as bs ht o h
  refine DataTransportBounded.of_valid hV (sizeOf o + 1) η d as bs ⟨ht.1, ht.2.1, ?_⟩ o (Nat.lt_succ_self _) h
  intro i v a b hv ha hb
  have hh := ht.2.2 i v a b hv ha hb
  cases v
  · exact fun o' _ => hh.1 rfl o'
  · exact fun o' _ => hh.2.1 rfl o'
  · exact hh.2.2 rfl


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

/-! ## `DataTransport` を前提に置かない数学の読みの健全性 -/

/-- 閉じた文脈の数学の読みの導出は、構成子の表がプログラムの表で宣言の分散の検査を通るとき、数学の意味を保つ。 -/
theorem Ty.LeQR.math_sound_valid {P L A Γ Φ a b} (hL : L.WellFounded)
    (hR : L.ResultsHold ResultScope.empty.allowed) {ι : SymbolModel} (hι : ι.Standard L)
    {η : ObservationEnvModel} (hV : P.VarianceValid)
    (h : Ty.LeQR .math P L A Γ Φ a b) (hA : A = .empty) (hΓ : Γ = []) (hΦ : Φ = []) :
    ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  h.math_sound hL hR hι (DataTransport.of_valid rfl hV) hA hΓ hΦ

/-- 開いた文脈と範囲の数学の読みの導出は、構成子の表がプログラムの表で宣言の分散の検査を通るとき、数学の意味を保つ。 -/
theorem Ty.LeQR.math_sound_open_valid {P L A Γ Φ a b} (hL : L.WellFounded) {ι : SymbolModel} (hι : ι.Standard L)
    (hV : P.VarianceValid) (h : Ty.LeQR .math P L A Γ Φ a b) :
    ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
      (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) → ScopeHoldsAt P.cons L ι η A →
      ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  h.math_sound_open hL hι (DataTransport.of_valid rfl hV)

/-- 閉じた文脈と空の範囲の形。 -/
theorem Ty.LeQR.math_sound_closed_valid {P L a b} (hL : L.WellFounded) {ι : SymbolModel} (hι : ι.Standard L)
    {η : ObservationEnvModel} (hV : P.VarianceValid) (h : Ty.LeQR .math P L .empty [] [] a b) :
    ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  h.math_sound_closed hL hι (DataTransport.of_valid rfl hV)

/-- 文脈の変数の引数の形。 -/
theorem ObservationEnvModel.MathCtx.var_le_valid {P L A Γ Φ a b} {ι : SymbolModel}
    {η : ObservationEnvModel} {i : Nat} (hL : L.WellFounded) (hι : ι.Standard L)
    (h : ObservationEnvModel.MathCtx P.cons ι η Γ)
    (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) (hA : ScopeHoldsAt P.cons L ι η A) (hi : Γ[i]? = some (some a))
    (hV : P.VarianceValid) (hle : Ty.LeQR .math P L A Γ Φ a b) : MathMeaning P.cons ι η b (η i) :=
  ObservationEnvModel.MathCtx.var_le hL hι h hΦ hA hi (DataTransport.of_valid rfl hV) hle

/-- 照らしの関数の健全性の、`DataTransport` を前提に置かない形。 -/
theorem mathObligations_sound_valid {ι s V} {P : Program} (hP : P.VarianceValid)
    (hV : ∀ d n, V d n = P.varianceFor d n) {η : ObservationEnvModel} :
    ∀ n a b obs, a.Support (· ∈ s) → b.Support (· ∈ s) → mathObligations s V n a b = some obs →
      (∀ ob ∈ obs, ObligationHolds P.cons ι η ob) → ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  mathObligations_sound (DataTransport.of_valid rfl hP) hV


/-! ## 義務の証明書から義務の成り立ちへ -/

/-- 義務の証明書から義務の成り立ちへ（`mathObligations_sound` が前提に置く `ObligationHolds` を、論理の証明書から
得る向き）。証明書は `Ty.LeQR` の `introduce` の規則と同じ形（自己に型 `a` の変数を足した文脈、一つずらした範囲、
数学の読みの仮定 `assumptionsWith .math Γ Φ a`）である。文脈の数学の意味・前提の述語・範囲の成り立ちの下で、
義務 `(a, q)` は成り立つ。 -/
theorem Entails.obligationHolds {cons : ConName → Option ConDecl} {L : LogicDefs} {A : ResultScope} {Γ : Ctx}
    {Φ : List Pred} {a : Ty} {q : Pred} (hL : L.WellFounded)
    (h : Entails L (A.shiftV 1 0) (Γ.extend a).sortTable (assumptionsWith .math Γ Φ a) q)
    {ι : SymbolModel} (hι : ι.Standard L) {η : ObservationEnvModel} (hΓ : ObservationEnvModel.MathCtx cons ι η Γ)
    (hA : ScopeHoldsAt cons L ι η A) (hΦ : ∀ p ∈ Φ, p.interpret ι η = true) :
    ObligationHolds cons ι η (a, q) := by
  intro o ho
  have hF : ∀ p ∈ Γ.factsWith .math ++ Φ, p.interpret ι η = true := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact ObservationEnvModel.MathCtx.facts hΓ p hp
    · exact hΦ p hp
  exact h.sound_scopeAt hL ι hι (η.withSelf o) (ObservationEnvModel.MathCtx.wellSorted (hΓ.extend ho))
    (hA.shift o) (ho.openAssumptions hF)

end Benitoite.Release.Refinement
