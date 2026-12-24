import Benitoite.Release.Refinement.MathReading
import Benitoite.Release.Refinement.LogicSound
import Benitoite.Release.Refinement.ConjunctionMeaning
import Benitoite.Release.Refinement.ObservationInterpretation

/-!
# 数学の読みの部分型の健全性と、結果の篩の範囲が成り立つことの形

閉じた文脈と空の範囲で、数学の読みの部分型 `Ty.LeQR .math` の導出が `MathMeaning` を保つことを示す。今の
`Ty.LeQ` の篩の規則は担い手の事実（整数の型の幅）を仮定するので、数学の読みへは持ち込まない。その結果、
`Integer ≤ {self : Integer | self ≤ 2^63 − 1}` は実行時の読みでは導けるが、数学の読みでは導けない。

後半は、結果の篩の範囲 `ResultScope` が記号の意味と環境で成り立つことの形である。範囲の関数の行の結果の篩が
全ての型引数の具体化と引数で成り立つことと、本体の検査の範囲（`recursion`）では measure の値が今の環境の値より
小さい引数で同じ成分の関数の結果の篩が成り立つこと（縮小する再帰の帰納の仮定）を含める。どれも型付けの規則・
定義の表の健全性・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 閉じた文脈の仮定 -/

@[simp] theorem Ctx.factsWith_nil (r : Reading) : Ctx.factsWith r [] = [] := by
  simp [Ctx.factsWith]

/-- 数学の読みの型の仮定は、型の篩の述語である。 -/
theorem Ty.assumeWith_math_mem {a : Ty} {p : Pred} (hp : p ∈ a.assumeWith .math) :
    p ∈ a.refinementPredicates := by
  unfold Ty.assumeWith at hp
  generalize a.core = c at hp
  cases c <;> simp_all [Reading.carrier]

/-- 意味を持つ観測は、閉じた文脈の数学の読みの仮定を満たす。 -/
theorem MathMeaning.closedAssumptions {cons ι η a o} (h : MathMeaning cons ι η a o) :
    ∀ q ∈ assumptionsWith .math [] [] a, q.interpret ι (η.withSelf o) = true := by
  intro q hq
  simp only [assumptionsWith, Ctx.factsWith_nil, List.append_nil, List.map_nil] at hq
  cases h with
  | mk _ hp => exact hp q (by rw [Ty.predicates_norm]; exact Ty.assumeWith_math_mem hq)

/-- 意味を持つ観測を自己に置いた環境は、閉じた文脈の sort の表に合う。 -/
theorem MathMeaning.wellSorted_self {cons ι η a o} (h : MathMeaning cons ι η a o) :
    (η.withSelf o).WellSorted ι (Ctx.sortTable [some a]) := by
  rw [Ctx.sortTable_cons_some, Ctx.sortTable_nil]
  refine ObservationEnvModel.wellSorted_cons ?_ (ObservationEnvModel.wellSorted_nil _ _)
  intro s hs
  cases ha : a.sort? with
  | none => simp [Ty.sortSlot, ha, SortSlot.resolve] at hs
  | some s' =>
    simp only [Ty.sortSlot, ha, SortSlot.resolve, Option.some.injEq] at hs
    subst hs
    obtain ⟨ob, ho, hob⟩ := h.observed ha
    exact ⟨ob, by show o = some ob; exact ho, hob⟩

/-! ## 数学の読みの部分型の健全性 -/

/-- 閉じた文脈と空の範囲の数学の読みの導出は、数学の意味を保つ。篩の規則の導出は `Entails.sound` で読み、
その前提（表の整礎、範囲の結果の篩、標準のモデルとの一致）を補題の前提に置く。 -/
theorem Ty.LeQR.math_sound {P L A Γ Φ a b} (hL : L.WellFounded)
    (hR : L.ResultsHold ResultScope.empty.allowed) {ι : SymbolModel} (hι : ι.Standard L)
    {cons : ConName → Option ConDecl} {η : ObservationEnvModel}
    (h : Ty.LeQR .math P L A Γ Φ a b) (hA : A = .empty) (hΓ : Γ = []) (hΦ : Φ = []) :
    ∀ o, MathMeaning cons ι η a o → MathMeaning cons ι η b o := by
  induction h with
  | ofLeQ hr _ => cases hr
  | refl => exact fun _ h => h
  | convert he => exact fun _ h => h.of_norm_eq he
  | forget => exact fun _ h => (MathMeaning.refined_iff.mp h).1
  | trans _ _ ih₁ ih₂ => exact fun o h => ih₂ hA hΓ hΦ o (ih₁ hA hΓ hΦ o h)
  | fn_effect _ => exact fun _ _ => .of_unobserved rfl rfl
  | list _ ih => exact fun _ h => MathMeaning.list_of (ih hA hΓ hΦ) h
  | lazy _ _ => exact fun _ _ => .of_unobserved rfl rfl
  | map_value _ _ _ =>
    exact fun _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
  | «scoped» _ =>
    exact fun _ h => h.sorted_transfer (by rfl) (by rfl) (by intro h; cases h) (by intro h; cases h) rfl
  | scoped_forget => exact fun _ _ => .of_unobserved rfl rfl
  | introduce _ he =>
    subst hA hΓ hΦ
    intro o h
    refine MathMeaning.refined_iff.mpr ⟨h, (Pred.interpret_conjuncts _ _).mp ?_⟩
    exact Entails.sound hL (by simpa only [ResultScope.shiftV_allowed] using hR) he ι hι (η.withSelf o)
      h.wellSorted_self h.closedAssumptions
  | refine _ _ _ he ih =>
    subst hA hΓ hΦ
    intro o h
    obtain ⟨ha, hp⟩ := MathMeaning.refined_iff.mp h
    refine MathMeaning.refined_iff.mpr ⟨ih rfl rfl rfl o ha, (Pred.interpret_conjuncts _ _).mp ?_⟩
    refine Entails.sound hL (by simpa only [ResultScope.shiftV_allowed] using hR) he ι hι (η.withSelf o)
      ha.wellSorted_self ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Pred.interpret_conjuncts _ _).mpr hp
    · exact ha.closedAssumptions x hx
  | param _ _ => exact fun _ _ => .of_unobserved rfl rfl

/-! ## 64 ビットの上限の篩 -/

/-- 64 ビットの上限の篩を持つ整数の型 `{self : Integer | self ≤ 2^63 − 1}`。 -/
def int64UpperTy : Ty := .refined (.base .integer) (.le (.var 0) (.integer 9223372036854775807))

/-- `2 ^ 70` は `Integer` の数学の意味を満たす。 -/
theorem MathMeaning.integer_two_pow_seventy (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (η : ObservationEnvModel) : MathMeaning cons ι η (.base .integer) (some (.integer (2 ^ 70))) :=
  MathMeaning.integer _ _ _ _

/-- `2 ^ 70` は `{self : Integer | self ≤ 2^63 − 1}` の数学の意味を満たさない。 -/
theorem MathMeaning.not_int64Upper_two_pow_seventy (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (η : ObservationEnvModel) : ¬ MathMeaning cons ι η int64UpperTy (some (.integer (2 ^ 70))) := by
  intro h
  have h2 := (MathMeaning.refined_iff.mp h).2 (.le (.var 0) (.integer 9223372036854775807))
    (by simp [Pred.conjuncts])
  simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
    Observation.sort] at h2

/-- 数学の読みでは、`Integer ≤ {self : Integer | self ≤ 2^63 − 1}` は導けない（閉じた文脈と空の範囲）。 -/
theorem Ty.LeQR.math_not_integer_int64Upper {P L} (hL : L.WellFounded)
    (hR : L.ResultsHold ResultScope.empty.allowed) {ι : SymbolModel} (hι : ι.Standard L) :
    ¬ Ty.LeQR .math P L .empty [] [] (.base .integer) int64UpperTy := fun h =>
  MathMeaning.not_int64Upper_two_pow_seventy (fun _ => none) ι (fun _ => none)
    (h.math_sound hL hR hι rfl rfl rfl _ (MathMeaning.integer_two_pow_seventy _ _ _))

/-- 今の部分型（実行時の読みの仮定）は、`Integer` の担い手の幅から `Integer ≤ {self ≤ 2^63 − 1}` を導く。
`ofLeQ` が読みを問わなかった形では、この導出がそのまま数学の読みの導出にもなった。 -/
theorem Ty.LeQ.integer_int64Upper (P : Program) : Ty.LeQ P [] [] (.base .integer) int64UpperTy :=
  .introduce (by decide)
    (.hyp (by simp [assumptions, Ty.assume, Ty.carrierFacts, integerBounds, Ty.refinementPredicates, Ctx.facts]))

/-- 同じ導出は、実行時の読みの導出である。 -/
theorem Ty.LeQR.runtime_integer_int64Upper (P : Program) (L : LogicDefs) (A : ResultScope) :
    Ty.LeQR .runtime P L A [] [] (.base .integer) int64UpperTy :=
  (Ty.LeQ.integer_int64Upper P).toLeQR L A

/-! ## 結果の篩の範囲が成り立つこと -/

/-- 引数の観測の列の環境（最後の引数が番号 0。列の外と観測の無い引数は `none`）。 -/
def ObservationEnvModel.ofArgs (os : List (Option Observation)) : ObservationEnvModel :=
  fun i => (os.reverse[i]?).join

/-- 型変数の割当を、型引数の sort の列に替えた記号の意味（多相の関数の一つの具体化）。 -/
def SymbolModel.withTypeArgs (ι : SymbolModel) (τs : List (Option «Sort»)) : SymbolModel :=
  { ι with tvarSort := fun i => (τs[i]?).join }

/-- 行の measure の値。`metric` は引数の環境での項の値、`listLength` は宣言の位置の引数のリストの長さである。
`dataSize` は観測の大きさの関数をまだ持たないので値を持たない（その行の帰納の仮定は空になる）。 -/
def LogicDef.measureAt (d : LogicDef) (ι : SymbolModel) (os : List (Option Observation)) : Option Int :=
  match d.measure with
  | .metric e =>
    match e.interpret ι (ObservationEnvModel.ofArgs os) with
    | some (.integer n) => some n
    | _ => none
  | .listLength i =>
    match (os[i]?).join with
    | some (.listValue xs) => some xs.length
    | _ => none
  | .dataSize _ => none

/-- 記号の意味 `ι` で、関数 `f` の行の結果の篩が、型引数の sort の列 `τs` と引数の観測の列 `os` の適用で成り立つ:
引数の篩が真なら、適用は観測を持ち、自己を番号 0・引数を 1 から読む結果の篩が真である。 -/
def LogicDefs.ResultHoldsAt (L : LogicDefs) (ι : SymbolModel) (f : FunName)
    (τs : List (Option «Sort»)) (os : List (Option Observation)) : Prop :=
  ∀ d, L.lookup f = some d → τs.length = d.tparams → os.length = d.params.length →
    (∀ p ∈ d.argumentRefinements, p.interpret (ι.withTypeArgs τs) (ObservationEnvModel.ofArgs os) = true) →
    ∃ r, ι.apply (.defined f) τs os = some r ∧
      d.resultRefinement.interpret (ι.withTypeArgs τs) ((ObservationEnvModel.ofArgs os).withSelf (some r)) = true

/-- 記号の意味 `ι` と環境 `η` での範囲 `A` の成り立ち。`A.allowed` の関数は全ての具体化と引数で結果の篩を満たし、
`A.recursion = some (fs, m)` なら、`fs` の関数は、measure の値が 0 以上で `m` の `η` での値より小さい全ての具体化と
引数で結果の篩を満たす。 -/
def ScopeHoldsAt (L : LogicDefs) (ι : SymbolModel) (η : ObservationEnvModel) (A : ResultScope) : Prop :=
  (∀ f ∈ A.allowed, ∀ τs os, L.ResultHoldsAt ι f τs os) ∧
  ∀ fs m, A.recursion = some (fs, m) → ∀ g ∈ fs, ∀ d, L.lookup g = some d → ∀ τs os k n,
    d.measureAt (ι.withTypeArgs τs) os = some k → m.interpret ι η = some (.integer n) → 0 ≤ k → k < n →
    L.ResultHoldsAt ι g τs os

/-- 標準のモデル `std` での範囲の成り立ち（`std` は成分ごとの評価器が与える。ここでは引数に置く）。 -/
def ScopeHoldsStd (std : SymbolModel) (L : LogicDefs) (η : ObservationEnvModel) (A : ResultScope) : Prop :=
  ScopeHoldsAt L std η A

/-- 空の範囲は、どの記号の意味と環境でも成り立つ。 -/
theorem ScopeHoldsAt.empty (L : LogicDefs) (ι : SymbolModel) (η : ObservationEnvModel) :
    ScopeHoldsAt L ι η .empty :=
  ⟨fun f hf => by simp [ResultScope.empty] at hf, fun fs m h => by simp [ResultScope.empty] at h⟩

/-- 空の表の行は無いので、空の表の範囲はどの範囲でも成り立つ。 -/
theorem LogicDefs.resultHoldsAt_nil (ι : SymbolModel) (f : FunName) (τs : List (Option «Sort»))
    (os : List (Option Observation)) : LogicDefs.ResultHoldsAt [] ι f τs os := by
  intro d hd
  simp at hd

theorem ScopeHoldsAt.nil (ι : SymbolModel) (η : ObservationEnvModel) (A : ResultScope) :
    ScopeHoldsAt [] ι η A :=
  ⟨fun f _ τs os => LogicDefs.resultHoldsAt_nil ι f τs os,
    fun _ _ _ g _ _ _ τs os _ _ _ _ _ _ => LogicDefs.resultHoldsAt_nil ι g τs os⟩

/-- 本体の外の範囲（measure の項を持たない）の成り立ちは、使える関数の結果の篩だけである。 -/
theorem ScopeHoldsAt.iff_of_noRecursion {L ι η A} (h : A.recursion = none) :
    ScopeHoldsAt L ι η A ↔ ∀ f ∈ A.allowed, ∀ τs os, L.ResultHoldsAt ι f τs os := by
  constructor
  · exact fun hs => hs.1
  · intro ha
    exact ⟨ha, fun fs m hm => by rw [h] at hm; cases hm⟩

/-- 一つずらした measure の項を、自己を置いた環境で読む値は、もとの項をもとの環境で読む値である。 -/
theorem Term.interpret_shift_withSelf (ι : SymbolModel) (η : ObservationEnvModel) (o : Option Observation)
    (m : Term) :
    (termBind (fun i => some (.var (shiftIndex 1 0 i))) m).interpret ι (η.withSelf o) = m.interpret ι η := by
  have hf : (fun i => (η.withSelf o) (shiftIndex 1 0 i)) = η := by
    funext i
    simp [shiftIndex, ObservationEnvModel.withSelf]
  simp only [termBind]
  rw [Term.interpret_rename_model m (shiftIndex 1 0) (η.withSelf o), hf]

/-- 自己の変数を束縛した下では、範囲を一つずらしても成り立つ（`Ty.LeQR` の篩の規則が渡す範囲）。 -/
theorem ScopeHoldsAt.shift {L ι η A} (o : Option Observation) (h : ScopeHoldsAt L ι η A) :
    ScopeHoldsAt L ι (η.withSelf o) (A.shiftV 1 0) := by
  refine ⟨by simpa only [ResultScope.shiftV_allowed] using h.1, ?_⟩
  intro fs m' hm g hg d hd τs os k n hk hn h0 hlt
  cases hA : A.recursion with
  | none => simp [ResultScope.shiftV, hA] at hm
  | some p =>
    obtain ⟨fs₀, m⟩ := p
    simp only [ResultScope.shiftV, hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact h.2 _ m hA g hg d hd τs os k n hk (by rw [← Term.interpret_shift_withSelf ι η o m]; exact hn) h0 hlt

/-- 範囲の成り立ちを前提に置く健全性の形。今の論理の規則は結果の篩の葉を持たないので、今の `Entails.sound` から
得る（今の `LogicDefs.ResultsHold` は条件を置かない）。 -/
theorem Entails.sound_scopeAt {L A S Φ p} (hL : L.WellFounded) (h : Entails L A S Φ p) :
    ∀ ι : SymbolModel, ι.Standard L → ∀ η : ObservationEnvModel, η.WellSorted ι S →
      ScopeHoldsAt L ι η A → (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun ι hι η hη _ hm => h.sound hL trivial ι hι η hη hm

/-- 標準のモデルでの範囲の成り立ちを前提に置く形は、上の形に標準のモデルを代入したものである。 -/
theorem Entails.sound_std {L A S Φ p} (hL : L.WellFounded) (h : Entails L A S Φ p) (std : SymbolModel)
    (hstd : std.Standard L) (η : ObservationEnvModel) (hη : η.WellSorted std S) (hs : ScopeHoldsStd std L η A)
    (hm : ∀ q ∈ Φ, q.interpret std η = true) : p.interpret std η = true :=
  h.sound_scopeAt hL std hstd η hη hs hm

end Benitoite.Release.Refinement
