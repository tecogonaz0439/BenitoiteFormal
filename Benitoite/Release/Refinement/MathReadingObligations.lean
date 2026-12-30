import Benitoite.Release.Refinement.MathReadingObligationCheck

/-!
# 宣言の分散の検査を通る表での data の移しと、義務の証明書から義務の成り立ちへ

`DataTransport` を、構成子の表がプログラムの表で宣言の分散の検査（`Program.VarianceValid`）を通るときに示し、
`DataTransport` を前提に置かない数学の読みの健全性を述べる。最後に、義務の証明書から義務の成り立ちを得る。
型の構造を照らして含意の義務の列を作る関数と、その健全性は `MathReadingObligationCheck.lean`、例は
`MathReadingObligationsExamples.lean` にある。
-/
namespace Benitoite.Release.Refinement

open Benitoite.Release.Refinement.Surface.CheckCompare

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

/-! ## `DataTransport` を前提に置かない数学の読みの健全性 -/

/-- 閉じた文脈の数学の読みの導出は、構成子の表がプログラムの表で宣言の分散の検査を通るとき、数学の意味を保つ。 -/
theorem Ty.LeQR.math_sound_valid {P L A Γ Φ a b} {ι : SymbolModel} {η : ObservationEnvModel}
    (hK : ScopeLeavesFrom P.cons L ι) (hV : P.VarianceValid)
    (h : Ty.LeQR .math P L A Γ Φ a b) (hA : A = .empty) (hΓ : Γ = []) (hΦ : Φ = []) :
    ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  h.math_sound hK (DataTransport.of_valid rfl hV) hA hΓ hΦ

/-- 開いた文脈と範囲の数学の読みの導出は、構成子の表がプログラムの表で宣言の分散の検査を通るとき、数学の意味を保つ。 -/
theorem Ty.LeQR.math_sound_open_valid {P L A Γ Φ a b} {ι : SymbolModel} (hK : ScopeLeavesFrom P.cons L ι)
    (hV : P.VarianceValid) (h : Ty.LeQR .math P L A Γ Φ a b) :
    ∀ η : ObservationEnvModel, η.WellSorted ι Γ.sortTable →
      (∀ q ∈ Γ.factsWith .math ++ Φ, q.interpret ι η = true) → ScopeHoldsAt P.cons L ι η A →
      ClaimsHoldAt P.cons ι η A → ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  h.math_sound_open hK (DataTransport.of_valid rfl hV)

/-- 閉じた文脈と空の範囲の形。 -/
theorem Ty.LeQR.math_sound_closed_valid {P L a b} {ι : SymbolModel} {η : ObservationEnvModel}
    (hK : ScopeLeavesFrom P.cons L ι) (hV : P.VarianceValid) (h : Ty.LeQR .math P L .empty [] [] a b) :
    ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  h.math_sound_closed hK (DataTransport.of_valid rfl hV)

/-- 文脈の変数の引数の形。 -/
theorem ObservationEnvModel.MathCtx.var_le_valid {P L A Γ Φ a b} {ι : SymbolModel}
    {η : ObservationEnvModel} {i : Nat} (hK : ScopeLeavesFrom P.cons L ι)
    (h : ObservationEnvModel.MathCtx P.cons ι η Γ)
    (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) (hA : ScopeHoldsAt P.cons L ι η A) (hC : ClaimsHoldAt P.cons ι η A)
    (hi : Γ[i]? = some (some a))
    (hV : P.VarianceValid) (hle : Ty.LeQR .math P L A Γ Φ a b) : MathMeaning P.cons ι η b (η i) :=
  ObservationEnvModel.MathCtx.var_le hK h hΦ hA hC hi (DataTransport.of_valid rfl hV) hle

/-- 照らしの関数の健全性の、`DataTransport` を前提に置かない形。 -/
theorem mathObligations_sound_valid {ι s V} {P : Program} (hP : P.VarianceValid)
    (hV : ∀ d n, V d n = P.varianceFor d n) {η : ObservationEnvModel} :
    ∀ n a b obs, a.Support (· ∈ s) → b.Support (· ∈ s) → mathObligations s V n a b = some obs →
      (∀ ob ∈ obs, ObligationHolds P.cons ι η ob) → ∀ o, MathMeaning P.cons ι η a o → MathMeaning P.cons ι η b o :=
  mathObligations_sound (DataTransport.of_valid rfl hP) hV


/-! ## 義務の証明書から義務の成り立ちへ -/

/-- 義務の証明書から義務の成り立ちへ（`mathObligations_sound` が前提に置く `ObligationHolds` を、論理の証明書から
得る向き）。証明書は `Ty.LeQR` の `introduce` の規則と同じ形（自己に型 `a` の変数を足した文脈、自己の型の主張を
足した範囲 `A.extend a`、数学の読みの仮定 `assumptionsWith .math Γ Φ a`）である。文脈の数学の意味・前提の述語・範囲と型の主張の成り立ちの下で、
葉の行の前提を与える仮定（`ScopeLeavesFrom`）により、義務 `(a, q)` は成り立つ。 -/
theorem Entails.obligationHolds {cons : ConName → Option ConDecl} {L : LogicDefs} {A : ResultScope} {Γ : Ctx}
    {Φ : List Pred} {a : Ty} {q : Pred}
    (h : Entails L (A.extend a) (Γ.extend a).sortTable (assumptionsWith .math Γ Φ a) q)
    {ι : SymbolModel} (hK : ScopeLeavesFrom cons L ι) {η : ObservationEnvModel}
    (hΓ : ObservationEnvModel.MathCtx cons ι η Γ) (hA : ScopeHoldsAt cons L ι η A) (hC : ClaimsHoldAt cons ι η A)
    (hΦ : ∀ p ∈ Φ, p.interpret ι η = true) :
    ObligationHolds cons ι η (a, q) := by
  intro o ho
  have hF : ∀ p ∈ Γ.factsWith .math ++ Φ, p.interpret ι η = true := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact ObservationEnvModel.MathCtx.facts hΓ p hp
    · exact hΦ p hp
  exact h.sound_scopeAt ι (η.withSelf o)
    (hK _ _ _ (ObservationEnvModel.MathCtx.wellSorted (hΓ.extend ho)) (hA.extend a o) (hC.extend ho))
    (ho.openAssumptions hF)

end Benitoite.Release.Refinement
