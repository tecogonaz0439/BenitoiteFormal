import Benitoite.Release.Refinement.MathReadingSound

/-!
# 文脈の変数の型の数学の意味を運ぶ健全性の形（試行）

論理の導出 `Entails` の健全性は、環境が文脈の sort の表に合うこと（`ObservationEnvModel.WellSorted`）だけを前提に
置く。この表はリストと data の要素・欄の sort を持たないので、利用者の関数の適用の結果の篩や定義の式を、引数が型の
数学の意味を満たす適用に限って使う葉は、その前提を表から出せない。ここでは、環境が文脈の各変数の型の数学の意味を
満たすこと（`ObservationEnvModel.MathCtx`）を前提に置く健全性の形を置き、今の健全性から得られることと、葉の引数の
形ごとに引数の数学の意味を出せるかを示す。どれも型付けの規則・論理の導出の定義・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 文脈の型の数学の意味を満たす環境 -/

/-- 自己の変数を文脈の変数 `i` に開いた述語は、自己に `η i` を置いた環境で読む値になる。 -/
theorem Pred.interpret_open_var (ι : SymbolModel) (p : Pred) (i : Nat) (η : ObservationEnvModel) :
    (p.open (.var i)).interpret ι η = p.interpret ι (η.withSelf (η i)) := by
  have h : p.open (.var i) =
      predBind (fun j => some (.var ((fun j => match j with | 0 => i | j + 1 => j) j))) p := by
    unfold Pred.open
    congr 1
    funext j
    cases j <;> rfl
  rw [h, Pred.interpret_rename_model]
  congr 1
  funext j
  cases j <;> rfl

/-- 環境が文脈の各変数の型の数学の意味を満たす（文脈の位置 `i` の型は、文脈の全体の番号で外の変数を読み、自己が
`η i` である）。 -/
def ObservationEnvModel.MathCtx (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (Γ : Ctx) : Prop :=
  ∀ i a, Γ[i]? = some (some a) → MathMeaning cons ι η a (η i)

/-- 文脈の型の数学の意味を満たす環境は、文脈の sort の表に合う。 -/
theorem ObservationEnvModel.MathCtx.wellSorted {cons ι} {η : ObservationEnvModel} {Γ : Ctx}
    (h : ObservationEnvModel.MathCtx cons ι η Γ) :
    ObservationEnvModel.WellSorted ι η Γ.sortTable := by
  intro i σ s hi hr
  cases hg : Γ[i]? with
  | none =>
    have h0 : Γ.sortTable[i]? = none := by simp [Ctx.sortTable, hg]
    rw [h0] at hi
    cases hi
  | some x =>
    cases x with
    | none =>
      have h0 : Γ.sortTable[i]? = some .unobserved := by simp [Ctx.sortTable, hg]
      rw [h0, Option.some.injEq] at hi
      subst hi
      simp [SortSlot.resolve] at hr
    | some a =>
      rw [Ctx.sortTable_getElem? hg, Option.some.injEq] at hi
      subst hi
      cases ha : a.sort? with
      | none => simp [Ty.sortSlot, ha, SortSlot.resolve] at hr
      | some s' =>
        simp only [Ty.sortSlot, ha, SortSlot.resolve, Option.some.injEq] at hr
        subst hr
        exact (h i a hg).observed ha

/-- 文脈の型の数学の意味を満たす環境では、文脈の数学の読みの事実が真である。 -/
theorem ObservationEnvModel.MathCtx.facts {cons ι} {η : ObservationEnvModel} {Γ : Ctx}
    (h : ObservationEnvModel.MathCtx cons ι η Γ) :
    ∀ q ∈ Γ.factsWith .math, q.interpret ι η = true := by
  intro q hq
  simp only [Ctx.factsWith, List.mem_flatMap] at hq
  obtain ⟨⟨x, i⟩, hmem, hq⟩ := hq
  have hg : Γ[i]? = some x := List.mem_zipIdx_iff_getElem?.mp hmem
  cases x with
  | none => simp at hq
  | some a =>
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Pred.interpret_open_var]
    cases h i a hg with
    | mk _ hps => exact hps p (by rw [Ty.predicates_norm]; exact Ty.assumeWith_math_mem hp)

/-! ## 健全性の形 -/

/-- 文脈の型の数学の意味を前提に置く健全性の形。今の論理の規則は結果の篩と定義の式の葉を持たないので、
`Entails.sound_scopeAt` から得る（前提の `MathCtx` は sort の表に合うことを含む）。 -/
theorem Entails.sound_mathCtx {cons L A Γ Φ p} (hL : L.WellFounded) (h : Entails L A Γ.sortTable Φ p) :
    ∀ ι : SymbolModel, ι.Standard L → ∀ η : ObservationEnvModel, ObservationEnvModel.MathCtx cons ι η Γ →
      ScopeHoldsAt cons L ι η A → (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun ι hι η hη hA hm => h.sound_scopeAt hL ι hι η (ObservationEnvModel.MathCtx.wellSorted hη) hA hm

/-- 照会の仮定が文脈の数学の読みの事実と前提の述語のとき、文脈の事実は前提から外れる。 -/
theorem Entails.sound_mathCtx_facts {cons L A Γ Φ p} (hL : L.WellFounded)
    (h : Entails L A Γ.sortTable (Γ.factsWith .math ++ Φ) p) :
    ∀ ι : SymbolModel, ι.Standard L → ∀ η : ObservationEnvModel, ObservationEnvModel.MathCtx cons ι η Γ →
      ScopeHoldsAt cons L ι η A → (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true := by
  intro ι hι η hη hA hm
  refine h.sound_mathCtx hL ι hι η hη hA ?_
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact ObservationEnvModel.MathCtx.facts hη q hq
  · exact hm q hq

/-! ## 葉の引数の形ごとの数学の意味 -/

/-- 文脈の変数の引数: 変数の型から引数の型への数学の読みの部分型の導出があれば、変数の値は引数の型の数学の意味を
満たす（外の環境は文脈の型の意味を満たす）。 -/
theorem ObservationEnvModel.MathCtx.var_le {P L A Γ Φ a b} {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {i : Nat} (hL : L.WellFounded) (hι : ι.Standard L)
    (h : ObservationEnvModel.MathCtx cons ι η Γ)
    (hΦ : ∀ q ∈ Φ, q.interpret ι η = true) (hA : ScopeHoldsAt cons L ι η A) (hi : Γ[i]? = some (some a))
    (hle : Ty.LeQR .math P L A Γ Φ a b) : MathMeaning cons ι η b (η i) := by
  refine hle.math_sound_open hL hι η (ObservationEnvModel.MathCtx.wellSorted h) ?_ hA (η i) (h i a hi)
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact ObservationEnvModel.MathCtx.facts h q hq
  · exact hΦ q hq

/-- 要素ごとの意味は、要素の属を問う。 -/
theorem MathMeaningEach.mem {cons ι η a} :
    ∀ xs : List (Option Observation), MathMeaningEach cons ι η a xs → ∀ x ∈ xs, MathMeaning cons ι η a x
  | [], _, x, hx => by simp at hx
  | _ :: os, h, x, hx => by
    cases h with
    | cons h hs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact MathMeaningEach.mem os hs x hx

theorem MathMeaningEach.of_mem {cons ι η a} :
    ∀ xs : List (Option Observation), (∀ x ∈ xs, MathMeaning cons ι η a x) → MathMeaningEach cons ι η a xs
  | [], _ => .nil
  | _ :: os, h =>
    .cons (h _ List.mem_cons_self) (MathMeaningEach.of_mem os (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- リストの型の意味は、リストの観測で、全ての要素が要素の型の意味を満たすことである（二つの向き）。 -/
theorem MathMeaning.list_elems {cons ι η a o} (h : MathMeaning cons ι η (.list a) o) :
    ∃ xs, o = some (.listValue xs) ∧ ∀ x ∈ xs, MathMeaning cons ι η a x := by
  cases h with
  | mk hs _ =>
    simp only [Ty.norm, Ty.core] at hs
    generalize he : Ty.list a.norm = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | data => cases he
    | list hx =>
      cases he
      exact ⟨_, rfl, fun x hx' => (MathMeaning.norm_iff a x).mp (MathMeaningEach.mem _ hx x hx')⟩

theorem MathMeaning.list_mk {cons ι η a} {xs : List (Option Observation)}
    (h : ∀ x ∈ xs, MathMeaning cons ι η a x) : MathMeaning cons ι η (.list a) (some (.listValue xs)) := by
  refine .mk ?_ (by simp [Ty.predicates_norm, Ty.refinementPredicates])
  simp only [Ty.norm, Ty.core]
  exact .list (MathMeaningEach.of_mem _ (fun x hx => (MathMeaning.norm_iff a x).mpr (h x hx)))

/-- 要素の型の意味を、別の記号の意味と環境の意味へ移せれば、リストの型の意味も移る。 -/
theorem MathMeaning.list_transfer {cons cons' ι ι' η η' a a' o}
    (f : ∀ x, MathMeaning cons ι η a x → MathMeaning cons' ι' η' a' x)
    (h : MathMeaning cons ι η (.list a) o) : MathMeaning cons' ι' η' (.list a') o := by
  obtain ⟨xs, rfl, hx⟩ := h.list_elems
  exact MathMeaning.list_mk (fun x hm => f x (hx x hm))

/-- `Integer` の意味は、記号の意味と環境に依らない。 -/
theorem MathMeaning.integer_transfer {cons cons' ι ι' η η' o} (h : MathMeaning cons ι η (.base .integer) o) :
    MathMeaning cons' ι' η' (.base .integer) o := by
  obtain ⟨ob, rfl, hob⟩ := h.observed (s := .integer) rfl
  cases ob <;> simp [Observation.sort] at hob
  exact MathMeaning.integer _ _ _ _

/-- 篩 `0 ≤ self`。 -/
def nonNegSelf : Pred := .le (.integer 0) (.var 0)

/-- `Integer{v | 0 ≤ v}` の意味は、記号の意味と環境に依らない（篩は自己だけを読む）。 -/
theorem MathMeaning.nonNeg_transfer {cons cons' ι ι' η η' o}
    (h : MathMeaning cons ι η (.refined (.base .integer) nonNegSelf) o) :
    MathMeaning cons' ι' η' (.refined (.base .integer) nonNegSelf) o := by
  obtain ⟨hb, hp⟩ := MathMeaning.refined_iff.mp h
  obtain ⟨ob, rfl, hob⟩ := hb.observed (s := .integer) rfl
  cases ob <;> simp [Observation.sort] at hob
  case integer n =>
    have h0 := hp nonNegSelf (by simp [nonNegSelf, Pred.conjuncts])
    simp [nonNegSelf, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort] at h0
    refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
    simp [nonNegSelf, Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, h0]

/-- 正規形の核の sort は型の sort である（`MathReading.lean` の同名の補題と同じ。そちらは外から見えない）。 -/
private theorem Ty.sort?_norm_core_ctx (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core_ctx a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- data・リストでない sort を持つ型（入れ子の篩を持たない）の意味は、sort の合う観測で最上位の篩が真であることである。
引数の型がこの形なら、葉の引数はどの形の項でもよい（sort は sort の表が、篩は葉の引数の篩の義務が与える）。 -/
theorem MathMeaning.of_scalar {cons ι η a s ob} (ha : a.sort? = some s) (hd : s ≠ .data) (hl : s ≠ .list)
    (hob : ob.sort = s) (hp : ∀ p ∈ a.refinementPredicates, p.interpret ι (η.withSelf (some ob)) = true) :
    MathMeaning cons ι η a (some ob) :=
  .mk (.sorted (by rw [Ty.sort?_norm_core_ctx]; exact ha) hd hl hob) (by rw [Ty.predicates_norm]; exact hp)

/-- 一つの引数の列の意味は、その引数の型の意味である（引数の型は前の引数の無い環境で読む）。 -/
theorem MathArgs.single {cons ι a o} (h : MathMeaning cons ι (ObservationEnvModel.ofArgs []) a o) :
    MathArgs cons ι [a] [o] := by
  refine ⟨rfl, ?_⟩
  intro i b x hb hx
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hx
    subst hb hx
    simpa using h
  | succ i => simp at hb

/-- 例（`sum(xs: List[Integer])`）: 文脈の変数 `xs : List[Integer]` を引数にする葉では、文脈の型の数学の意味から
引数の列の意味が出る（どの記号の意味の具体化でも）。 -/
theorem MathCtx.sum_var_args {cons ι} {η : ObservationEnvModel} {Γ : Ctx} {i : Nat}
    (h : ObservationEnvModel.MathCtx cons ι η Γ)
    (hi : Γ[i]? = some (some (.list (.base .integer)))) (ι' : SymbolModel) :
    MathArgs cons ι' [.list (.base .integer)] [η i] :=
  MathArgs.single ((h i _ hi).list_transfer (fun _ hx => hx.integer_transfer))

/-- 例（`total(xs: List[Integer{v | 0 ≤ v}])`）: 入れ子の篩を持つ型の文脈の変数でも、文脈の型の数学の意味から
引数の列の意味が出る。 -/
theorem MathCtx.total_var_args {cons ι} {η : ObservationEnvModel} {Γ : Ctx} {i : Nat}
    (h : ObservationEnvModel.MathCtx cons ι η Γ)
    (hi : Γ[i]? = some (some (.list (.refined (.base .integer) nonNegSelf)))) (ι' : SymbolModel) :
    MathArgs cons ι' [.list (.refined (.base .integer) nonNegSelf)] [η i] :=
  MathArgs.single ((h i _ hi).list_transfer (fun _ hx => hx.nonNeg_transfer))

/-- 対照: sort の表に合うだけの環境では、`List[Integer]` の変数の値は型の意味を満たすとは限らない（要素が文字列の
リストも sort の表に合う）。 -/
theorem wellSorted_not_mathCtx (cons : ConName → Option ConDecl) (ι : SymbolModel) :
    ObservationEnvModel.WellSorted ι (fun _ => some (.listValue [some (.string "a")]))
      (Ctx.sortTable [some (.list (.base .integer))]) ∧
    ¬ MathMeaning cons ι (fun _ => none) (.list (.base .integer)) (some (.listValue [some (.string "a")])) := by
  refine ⟨?_, ?_⟩
  · intro i σ s hi hr
    cases i with
    | zero =>
      simp only [Ctx.sortTable_cons_some, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [Ty.sortSlot, Ty.sort?, SortSlot.resolve, Option.some.injEq] at hr
      subst hr
      exact ⟨_, rfl, rfl⟩
    | succ i => simp at hi
  · intro h
    obtain ⟨xs, hxs, hx⟩ := h.list_elems
    simp only [Option.some.injEq, Observation.listValue.injEq] at hxs
    subst hxs
    obtain ⟨ob, ho, hob⟩ := (hx _ List.mem_cons_self).observed (s := .integer) rfl
    cases ho
    simp [Observation.sort] at hob

/-- 閉じた値の引数 `[1, 2]`: 項の解釈は、どの記号の意味と環境でも `List[Integer]` の意味を満たす。 -/
theorem closed_list_meaning (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
    MathMeaning cons ι η (.list (.base .integer))
      ((Term.listValue [some (.integer 1), some (.integer 2)]).interpret ι η) := by
  simp only [Term.interpret, interpretSlots]
  refine MathMeaning.list_mk ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact MathMeaning.integer _ _ _ _

/-- パターンで束縛した変数（`[h, ..t]`）: リストの型の意味を満たす値の先頭は要素の型の意味を、残りはリストの型の
意味を満たす。 -/
theorem MathMeaning.list_head_tail {cons ι η a x} {xs : List (Option Observation)}
    (h : MathMeaning cons ι η (.list a) (some (.listValue (x :: xs)))) :
    MathMeaning cons ι η a x ∧ MathMeaning cons ι η (.list a) (some (.listValue xs)) := by
  obtain ⟨ys, hys, hy⟩ := h.list_elems
  simp only [Option.some.injEq, Observation.listValue.injEq] at hys
  subst hys
  exact ⟨hy x List.mem_cons_self, MathMeaning.list_mk (fun y hm => hy y (List.mem_cons_of_mem _ hm))⟩

/-- 組込みの `listSlice` の結果（範囲の内は部分の列、範囲の外は既定値 `[]` にそろう）: どちらもリストの型の意味を
満たす。 -/
theorem MathMeaning.list_drop_take {cons ι η a} {xs : List (Option Observation)}
    (h : MathMeaning cons ι η (.list a) (some (.listValue xs))) (i j : Nat) :
    MathMeaning cons ι η (.list a) (some (.listValue ((xs.drop i).take j))) := by
  obtain ⟨ys, hys, hy⟩ := h.list_elems
  simp only [Option.some.injEq, Observation.listValue.injEq] at hys
  subst hys
  exact MathMeaning.list_mk (fun y hm => hy y (List.mem_of_mem_drop (List.mem_of_mem_take hm)))

theorem MathMeaning.list_default {cons ι η a} :
    MathMeaning cons ι η (.list a) (some (Observation.default .list)) :=
  MathMeaning.list_mk (by simp)

/-- 組込みの `listAt` の範囲の外の値は要素の sort の既定値にそろう。要素の型が篩を持つと、既定値は意味を満たさない
（`Integer{v | 0 < v}` の既定値 0）。 -/
theorem listAt_default_not_pos (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
    ¬ MathMeaning cons ι η (.refined (.base .integer) (.lt (.integer 0) (.var 0)))
      (some (Observation.default .integer)) := by
  intro h
  have h0 := (MathMeaning.refined_iff.mp h).2 (.lt (.integer 0) (.var 0)) (by simp [Pred.conjuncts])
  simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
    Observation.sort, Observation.default] at h0

/-- data の要素の既定値 `dataValue "" []` は、名前 `""` の構成子が無ければ、どの data の型の意味も満たさない。 -/
theorem listAt_default_not_data {cons : ConName → Option ConDecl} (hc : cons "" = none) (ι : SymbolModel)
    (η : ObservationEnvModel) (d : DataName) (ts : List Ty) :
    ¬ MathMeaning cons ι η (.data d ts) (some (.dataValue "" [])) := by
  intro h
  cases h with
  | mk hs _ =>
    generalize he : (Ty.data d ts).norm.core = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.norm, Ty.core, Ty.sort?] at h0
    | sorted _ hd _ hob => simp [Observation.sort] at hob; exact hd hob.symm
    | data hcd _ _ _ => rw [hc] at hcd; cases hcd

theorem Observation.default_data : Observation.default .data = .dataValue "" [] := rfl

/-- 利用者の `@reflect` の関数の適用の結果（入れ子の葉）: 内側の関数が範囲にあり（`ScopeHoldsAt` の一つ目）、
内側の引数が引数の型の意味と引数の篩を満たせば、内側の適用の値は内側の結果の型の意味を満たす。この意味は内側の
型引数の割当の記号の意味で読むので、外の引数の意味（外の記号の意味で読む）へ移すには、結果の型が割当に依らない
ことが別に要る。 -/
theorem ScopeHoldsAt.nested {cons L ι η A g d ts os} (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) (d.ret.subst ts [])
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  hA.1 g hg ts os d hd hl hw ho ha hr

/-! ## 型引数の中の署名の型変数 -/

namespace TypeArgCapture

/-- 型変数 0 で具体化した記号 `size` の署名（篩の中の署名の型変数は `Ty.WF` も `Pred.WF` も閉じない）。 -/
def sizeSig : SymbolSig :=
  { arguments := [.tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }

/-- `Integer{v | size[U](v) = 0}`（`U` は呼ぶ側の型変数 0）。 -/
def capturedArg : Ty :=
  .refined (.base .integer) (.eq (.app (.defined "size") sizeSig [some (.var 0)]) (.integer 0))

/-- この型は `Ty.WF 0 0 0` を満たす（型の中に型変数が無く、篩の値の変数は自己だけである）。 -/
theorem capturedArg_wf : capturedArg.WF 0 0 0 := by
  simp [capturedArg, sizeSig, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, varsInSlots, varsInSlot, Ty.NotContCore, Ty.core]

/-- 結果の篩の範囲で型引数を `[capturedArg]` に具体化すると、篩の中の `size` の型引数は具体化の sort（整数）に読まれ、
呼ぶ側の割当（例えば `U` の sort が文字列）では読まれない。 -/
theorem capturedArg_reads (ι : SymbolModel) (hU : ι.tvarSort 0 = some .string) :
    sizeSig.resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts [capturedArg])) = [some .integer] ∧
      sizeSig.resolvedTypeArgs ι = [some .string] := by
  simp [SymbolSig.resolvedTypeArgs, SymbolModel.withTypeArgs, Ty.typeArgSorts, sizeSig, SortSlot.resolve, capturedArg,
    Ty.sort?, hU]

end TypeArgCapture

end Benitoite.Release.Refinement
