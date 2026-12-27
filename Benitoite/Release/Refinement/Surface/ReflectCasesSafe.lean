import Benitoite.Release.Refinement.Surface.ReflectTypeArgsSafe

/-!
# 節とパターンの生成の安全

本体の写し（`ReflectBody.lean`）の基本の操作が、型変数の位置の条件（`Term.TypeArgsSafe`・`ReflectValue.Safe`）を
保つこと。

- 安全の定義は、場合の guard（`ReflectSlotCase.GuardSafe`）、場合の値（`ReflectSlotCase.ValueSafe`）、停止の義務
  （`MetricObligation.ArgsSafe`）、パターンの束縛の列（`ReflectBindsSafe`）を分ける。写しの結果の条件
  `ReflectSlotOut.Safe` は、場合と義務の条件の連言である。義務の条件は実引数の項と経路の条件の項だけを見る。義務の
  実引数（値の型を捨てた列）の出所は、直積の組の値の列の出所（`reflectProduct_origin`）に記録する。実引数と具体化した
  仮引数の対応には、さらに `reflectArgsInOrder` の並べ替えと、同じ組についての `call?` の成功を使う。
- guard と場合分け（`reflectAnd`・`reflectNot`・`reflectOrList`・`reflectLive`・`reflectPredCases`・`reflectTermCases`・
  `reflectCasesPred?`）、直積と結合（`reflectProduct`・`reflectCombineProd`・`reflectCombine`・`reflectCombinePred`・
  `reflectOuts`）は、子の場合が安全なら安全な場合を作る。
- 欄とリスト（`reflectFieldTerm?`・`reflectElemValue?`・`listAt`・`listSlice`・長さと添字の項）、パターンの照合
  （`Pattern.reflectMatch?` と三つの列の照合）、選択肢（`reflectAlternatives?`・`reflectAltSelections?`）は、照合する値が
  安全なら、安全な条件と束縛を作る。リストの要素の照合は、要素の値を作る関数 `atK` が安全な値だけを作ることを前提に
  置き、`Pattern.reflectMatch?` が実際に渡す二つの関数（前の要素の整数の添字、後ろの要素の長さからの添字）について
  その前提を示す。`_` は要素の値を作らない。観測を持たない要素は項を持たない値になり、型変数のままの要素の値は作らない。
-/

namespace Benitoite.Release.Refinement

namespace Surface
open Check CheckAdmissible

/-! ## 節と出力の安全の定義 -/

/-- 場合の guard の条件: guard の述語の全ての項が型変数の位置の条件を満たす。 -/
def ReflectSlotCase.GuardSafe (S : List SortSlot) (c : ReflectSlotCase) : Prop := Pred.TypeArgsSafe S c.1

/-- 場合の値の条件: 値の項と型が `ReflectValue.Safe` である。 -/
def ReflectSlotCase.ValueSafe (S : List SortSlot) (c : ReflectSlotCase) : Prop := ReflectValue.Safe S (c.2.1, c.2.2)

/-- 場合の条件: guard と値の条件の連言。 -/
def ReflectSlotCase.Safe (S : List SortSlot) (c : ReflectSlotCase) : Prop :=
  ReflectSlotCase.GuardSafe S c ∧ ReflectSlotCase.ValueSafe S c

/-- 停止の義務の条件: 実引数の項と経路の条件の項が型変数の位置の条件を満たす。実引数と仮引数の位置の対応は置かない。 -/
def MetricObligation.ArgsSafe (S : List SortSlot) (o : MetricObligation) : Prop :=
  Term.TypeArgsSafeSlots S o.arguments ∧ ∀ p ∈ o.path, Pred.TypeArgsSafe S p

/-- 写しの結果の条件: 全ての場合と全ての停止の義務が条件を満たす。 -/
def ReflectSlotOut.Safe (S : List SortSlot) (o : ReflectSlotOut) : Prop :=
  (∀ c ∈ o.cases, ReflectSlotCase.Safe S c) ∧ ∀ ob ∈ o.obligations, MetricObligation.ArgsSafe S ob

/-- パターンの束縛の列の条件: 全ての束縛の値の項と篩を消した型が `ReflectValue.Safe` である。 -/
def ReflectBindsSafe (S : List SortSlot) (bs : List (Option Term × Ty)) : Prop :=
  ∀ b ∈ bs, ReflectValue.Safe S (b.1, b.2.erase)

theorem ReflectBindsSafe.nil {S : List SortSlot} : ReflectBindsSafe S [] := by
  intro b hb; cases hb

theorem ReflectBindsSafe.append {S : List SortSlot} {b1 b2 : List (Option Term × Ty)}
    (h1 : ReflectBindsSafe S b1) (h2 : ReflectBindsSafe S b2) : ReflectBindsSafe S (b1 ++ b2) := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact h1 b hb
  · exact h2 b hb

theorem ReflectBindsSafe.singleton {S : List SortSlot} {b : Option Term × Ty}
    (h : ReflectValue.Safe S (b.1, b.2.erase)) : ReflectBindsSafe S [b] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx; exact h

/-- 束縛の列の条件は、環境に積んだ後の環境の条件を与える。 -/
theorem ReflectTermEnv.Safe.pushBinds {S : List SortSlot} {E : ReflectTermEnv} (hE : E.Safe S)
    {bs : List (Option Term × Ty)} (h : ReflectBindsSafe S bs) : (E.pushAll bs).Safe S :=
  ReflectTermEnv.Safe.pushAll bs hE h

/-! ## guard と場合分け -/

theorem reflectAnd_typeArgsSafe {S : List SortSlot} {p q : Pred} (hp : Pred.TypeArgsSafe S p)
    (hq : Pred.TypeArgsSafe S q) : Pred.TypeArgsSafe S (reflectAnd p q) := by
  unfold reflectAnd
  split <;> first | exact hq | exact hp | exact True.intro | exact ⟨hp, hq⟩

theorem reflectNot_typeArgsSafe {S : List SortSlot} {p : Pred} (hp : Pred.TypeArgsSafe S p) :
    Pred.TypeArgsSafe S (reflectNot p) := by
  unfold reflectNot
  split <;> first | exact True.intro | exact hp

theorem reflectOrList_typeArgsSafe {S : List SortSlot} :
    (ps : List Pred) → (∀ p ∈ ps, Pred.TypeArgsSafe S p) → Pred.TypeArgsSafe S (reflectOrList ps)
  | [], _ => True.intro
  | [p], h => h p (by simp)
  | p :: q :: ps, h => by
      show Pred.TypeArgsSafe S (.or p (reflectOrList (q :: ps)))
      exact ⟨h p (by simp), reflectOrList_typeArgsSafe (q :: ps) (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩

theorem reflectBoolAtom_typeArgsSafe {S : List SortSlot} {t : Term} (ht : t.TypeArgsSafe S) :
    Pred.TypeArgsSafe S (reflectBoolAtom t) := by
  unfold reflectBoolAtom
  split <;> first | exact True.intro | exact ⟨ht, True.intro⟩

theorem reflectLive_mem {cs : List ReflectSlotCase} {c : ReflectSlotCase} (h : c ∈ reflectLive cs) : c ∈ cs :=
  (List.mem_filter.mp h).1

theorem reflectLive_safe {S : List SortSlot} {cs : List ReflectSlotCase}
    (h : ∀ c ∈ cs, ReflectSlotCase.Safe S c) : ∀ c ∈ reflectLive cs, ReflectSlotCase.Safe S c :=
  fun c hc => h c (reflectLive_mem hc)

theorem ReflectSlotCase.guarded_safe {S : List SortSlot} {p : Pred} {c : ReflectSlotCase}
    (hp : Pred.TypeArgsSafe S p) (hc : ReflectSlotCase.Safe S c) :
    ReflectSlotCase.Safe S (ReflectSlotCase.guarded p c) :=
  ⟨reflectAnd_typeArgsSafe hp hc.1, hc.2⟩

theorem reflectPredCases_safe {S : List SortSlot} {g P : Pred} (hg : Pred.TypeArgsSafe S g)
    (hP : Pred.TypeArgsSafe S P) : ∀ c ∈ reflectPredCases g P, ReflectSlotCase.Safe S c := by
  intro c hc
  have hc := reflectLive_mem hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨reflectAnd_typeArgsSafe hg hP, True.intro, rfl⟩
  · exact ⟨reflectAnd_typeArgsSafe hg (reflectNot_typeArgsSafe hP), True.intro, rfl⟩

theorem reflectTermCases_safe {S : List SortSlot} {g : Pred} {x : ReflectValue} (hg : Pred.TypeArgsSafe S g)
    (hx : ReflectValue.Safe S x) : ∀ c ∈ reflectTermCases g x, ReflectSlotCase.Safe S c := by
  obtain ⟨t, a⟩ := x
  cases t with
  | none =>
    intro c hc
    simp only [reflectTermCases, List.mem_singleton] at hc
    subst hc; exact ⟨hg, hx⟩
  | some t =>
    simp only [reflectTermCases]
    split
    · exact reflectPredCases_safe hg (reflectBoolAtom_typeArgsSafe hx.1)
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc; exact ⟨hg, hx⟩

/-- 真偽値の場合の一つの組の条件（偽を除き、guard と原子の連言）。 -/
theorem reflectCasesPred_atom_safe {S : List SortSlot} {g : Pred} {t : Term} {q : Pred} (hg : Pred.TypeArgsSafe S g)
    (ht : t.TypeArgsSafe S)
    (hq : (match reflectBoolAtom t with
      | .falsity => none
      | a => some (reflectAnd g a) : Option Pred) = some q) : Pred.TypeArgsSafe S q := by
  revert hq
  have hA := reflectBoolAtom_typeArgsSafe (S := S) ht
  generalize reflectBoolAtom t = a0 at hA ⊢
  intro hq
  cases a0 <;> first | (cases hq; exact reflectAnd_typeArgsSafe hg hA) | cases hq

/-- 真偽値の場合の列が真になる条件は、場合が安全なら条件を満たす。 -/
theorem reflectCasesPred?_safe {S : List SortSlot} {cs : List ReflectSlotCase} {p : Pred}
    (hcs : ∀ c ∈ cs, ReflectSlotCase.Safe S c) (h : reflectCasesPred? cs = some p) : Pred.TypeArgsSafe S p := by
  unfold reflectCasesPred? at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  apply reflectOrList_typeArgsSafe
  intro q hq
  obtain ⟨⟨g, t⟩, hm, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨c, hc, he⟩ := reflectMapM_mem hbs (g, t) hm
  have hsafe := hcs c hc
  have hgt : Pred.TypeArgsSafe S g ∧ t.TypeArgsSafe S := by
    obtain ⟨cg, ct, ca⟩ := c
    dsimp only at he
    split at he
    · obtain ⟨t', ht', he'⟩ := Option.map_eq_some_iff.mp he
      subst ht'
      cases he'
      exact ⟨hsafe.1, hsafe.2.1⟩
    · cases he
  exact reflectCasesPred_atom_safe hgt.1 hgt.2 hq

/-! ## 直積と結合 -/

/-- 直積の組の値の列の出所: 値の列は子の場合の列と同じ長さで、各位置の値はその位置の子のある場合の値である。この関係は
書いた順の各位置の値の出所だけを記録する。停止の義務の実引数（値の型を捨てた列）と具体化した仮引数の対応には、さらに
`reflectArgsInOrder` の並べ替えと、同じ組についての `call?` の成功（並べた値の型が具体化した仮引数の型に等しい）を使う。
選んだ各場合の guard と直積の guard の関係は記録しない。 -/
def ReflectProductOrigin : List (List ReflectSlotCase) → List ReflectValue → Prop
  | [], [] => True
  | cs :: css, v :: vs => (∃ g, (g, v.1, v.2) ∈ cs) ∧ ReflectProductOrigin css vs
  | _, _ => False

theorem reflectProduct_origin : (css : List (List ReflectSlotCase)) → ∀ x ∈ reflectProduct css,
    ReflectProductOrigin css x.2
  | [], x, hx => by
      simp only [reflectProduct, List.mem_singleton] at hx
      subst hx; exact True.intro
  | cs :: rest, x, hx => by
      simp only [reflectProduct] at hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨g, t, a⟩ := c
      obtain ⟨⟨g', xs⟩, hr, rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨g, hc⟩, reflectProduct_origin rest (g', xs) hr⟩

/-- 直積の組の guard と値は、子の場合が安全なら安全である。 -/
theorem reflectProduct_safe {S : List SortSlot} : (css : List (List ReflectSlotCase)) →
    (∀ cs ∈ css, ∀ c ∈ cs, ReflectSlotCase.Safe S c) →
    ∀ x ∈ reflectProduct css, Pred.TypeArgsSafe S x.1 ∧ ∀ v ∈ x.2, ReflectValue.Safe S v
  | [], _, x, hx => by
      simp only [reflectProduct, List.mem_singleton] at hx
      subst hx
      exact ⟨True.intro, fun v hv => by cases hv⟩
  | cs :: rest, hcs, x, hx => by
      simp only [reflectProduct] at hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨g, t, a⟩ := c
      obtain ⟨⟨g', xs⟩, hr, rfl⟩ := List.mem_map.mp hx
      have hc' := hcs cs (by simp) (g, t, a) hc
      have ih := reflectProduct_safe rest (fun cs' h => hcs cs' (List.mem_cons_of_mem _ h)) (g', xs) hr
      refine ⟨reflectAnd_typeArgsSafe hc'.1 ih.1, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hc'.2
      · exact ih.2 v hv

theorem reflectCombineProd_safe {S : List SortSlot} {prod : List (Pred × List ReflectValue)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase}
    (hprod : ∀ x ∈ prod, Pred.TypeArgsSafe S x.1 ∧ ∀ v ∈ x.2, ReflectValue.Safe S v)
    (hb : ∀ xs v, (∀ x ∈ xs, ReflectValue.Safe S x) → build xs = some v → ReflectValue.Safe S v)
    (h : reflectCombineProd prod build = some cs) : ∀ c ∈ cs, ReflectSlotCase.Safe S c := by
  unfold reflectCombineProd at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hgx := hprod (g, xs) hx
  exact reflectTermCases_safe hgx.1 (hb xs v hgx.2 hv) c hc

theorem reflectCombine_safe {S : List SortSlot} {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase}
    (hcs : ∀ cs ∈ children, ∀ c ∈ cs, ReflectSlotCase.Safe S c)
    (hb : ∀ xs v, (∀ x ∈ xs, ReflectValue.Safe S x) → build xs = some v → ReflectValue.Safe S v)
    (h : reflectCombine children build = some cs) : ∀ c ∈ cs, ReflectSlotCase.Safe S c :=
  reflectCombineProd_safe (reflectProduct_safe children hcs) hb h

theorem reflectCombinePred_safe {S : List SortSlot} {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option Pred} {cs : List ReflectSlotCase}
    (hcs : ∀ cs ∈ children, ∀ c ∈ cs, ReflectSlotCase.Safe S c)
    (hb : ∀ xs P, (∀ x ∈ xs, ReflectValue.Safe S x) → build xs = some P → Pred.TypeArgsSafe S P)
    (h : reflectCombinePred children build = some cs) : ∀ c ∈ cs, ReflectSlotCase.Safe S c := by
  unfold reflectCombinePred at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hgx := reflectProduct_safe children hcs (g, xs) hx
  exact reflectPredCases_safe hgx.1 (hb xs P hgx.2 hP) c hc

theorem reflectOuts_safe {S : List SortSlot} {os : List ReflectSlotOut} (h : ∀ o ∈ os, ReflectSlotOut.Safe S o) :
    (∀ cs ∈ (reflectOuts os).1, ∀ c ∈ cs, ReflectSlotCase.Safe S c) ∧
      ∀ ob ∈ (reflectOuts os).2, MetricObligation.ArgsSafe S ob := by
  refine ⟨?_, ?_⟩
  · intro cs hcs
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hcs
    exact (h o ho).1
  · intro ob hob
    obtain ⟨o, ho, hob⟩ := List.mem_flatMap.mp hob
    exact (h o ho).2 ob hob

/-- 一つの項の式の写しは、環境が安全なら安全である（義務は無い）。 -/
theorem reflectTermOut?_safe {S : List SortSlot} {E : ReflectTermEnv} (hE : E.Safe S) {e : Expr}
    {o : ReflectSlotOut} (h : reflectTermOut? E e = some o) : ReflectSlotOut.Safe S o := by
  unfold reflectTermOut? at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨reflectTermCases_safe True.intro (Expr.reflectValue?_safe hE hx), fun ob hob => by cases hob⟩

/-! ## 欄とリスト -/

/-- 型の最上位の篩を外しても、篩を消した型は同じである。 -/
theorem Ty.stripTopRefinements_erase (a : Ty) : a.stripTopRefinements.erase = a.erase := by
  induction a using Ty.stripTopRefinements.induct with
  | case1 a p ih =>
    rw [show (Ty.refined a p).stripTopRefinements = a.stripTopRefinements from rfl, ih]; simp only [Ty.erase]
  | case2 a h => rw [Ty.stripTopRefinements.eq_2 a h]

/-- 構成子の欄を具体化できる照合する値の型は data である。 -/
theorem ReflectBodyEnv.conFields?_data {B : ReflectBodyEnv} {c : ConName} {a : Ty} {d : DataName} {fs : List Ty}
    (h : B.conFields? c a = some (d, fs)) : a.erase.reflectSlot = .fixed .data := by
  unfold ReflectBodyEnv.conFields? at h
  split at h
  · next d0 ts he => rw [← Ty.stripTopRefinements_erase, he]; simp [Ty.erase, ErasedTy.reflectSlot]
  · cases h

/-- 構成子の欄の値は、照合する値の項が条件を満たす data の項なら安全である。 -/
theorem reflectFieldTerm?_safe {S : List SortSlot} {d : DataName} {c : ConName} {k : Nat} {fty : Ty} {s : Term}
    {v : Option Term} (hs : s.TypeArgsSafe S) (hd : s.SortsAs S .data)
    (h : reflectFieldTerm? d c k fty (some s) = some v) : ReflectValue.Safe S (v, fty.erase) :=
  reflectFieldValue?_safe hs hd h

/-- 要素の値は、リストの項と添字の項が条件を満たすなら安全である。固定の sort の要素は `listAt` の項、観測が無い要素は
結果の位置が `unobserved` の `listAt` の項である。 -/
theorem reflectElemValue?_safe {S : List SortSlot} {e : Ty} {s k : Term} {rd : Option (DataName × ErasedTyList)}
    {v : Option Term} (hs : s.TypeArgsSafe S) (hk : k.TypeArgsSafe S) (h : reflectElemValue? e s k rd = some v) :
    ReflectValue.Safe S (v, e.erase) := by
  unfold reflectElemValue? at h
  revert h
  cases ha : e.erase.reflectSlot with
  | fixed so =>
    intro h; cases h
    refine ⟨⟨Term.tvarArgsIn_fixed [.list, .integer] _, hs, hk, True.intro⟩, ?_⟩
    show Term.SlotIn S _ e.erase.reflectSlot
    rw [ha]; rfl
  | unobserved =>
    intro h; cases h
    refine ⟨⟨Term.tvarArgsIn_fixed [.list, .integer] _, hs, hk, True.intro⟩, ?_⟩
    show Term.SlotIn S _ e.erase.reflectSlot
    rw [ha]; trivial
  | tvar _ => intro h; cases h

/-- 型変数のままの要素の値は作らない。 -/
theorem reflectElemValue?_tvar {e : Ty} {s k : Term} {rd : Option (DataName × ErasedTyList)} {i : Nat}
    (ha : e.erase.reflectSlot = .tvar i) : reflectElemValue? e s k rd = none := by
  unfold reflectElemValue?; rw [ha]

/-- 観測の無い要素の値は、結果の位置が `unobserved` の `listAt` の項である。 -/
theorem reflectElemValue?_unobserved {e : Ty} {s k : Term} {rd : Option (DataName × ErasedTyList)}
    (ha : e.erase.reflectSlot = .unobserved) : reflectElemValue? e s k rd = some (some (listAtUnobservedTerm s k)) := by
  unfold reflectElemValue?; rw [ha]

/-- リストの長さの項は、リストの項が条件を満たすなら条件を満たす。 -/
theorem listLength_typeArgsSafe {S : List SortSlot} {s : Term} (hs : s.TypeArgsSafe S) :
    (Term.measure .listLength s).TypeArgsSafe S := hs

/-- 残りの束縛の `listSlice` の項は、リストの項と端の項が条件を満たすなら、リストの型について安全である。 -/
theorem listSlice_safe {S : List SortSlot} {s i j : Term} {e : Ty} (hs : s.TypeArgsSafe S) (hi : i.TypeArgsSafe S)
    (hj : j.TypeArgsSafe S) : ReflectValue.Safe S (some (listSliceTerm s i j), (Ty.list e).erase) := by
  have hl : (Ty.list e).erase.reflectSlot = .fixed .list := by simp [Ty.erase, ErasedTy.reflectSlot]
  refine ⟨⟨Term.tvarArgsIn_fixed [.list, .integer, .integer] _, hs, hi, hj, True.intro⟩, ?_⟩
  show Term.SlotIn S _ (Ty.list e).erase.reflectSlot
  rw [hl]; rfl

/-! ## パターンと束縛 -/

/-- 要素のパターンの列の照合で、`_` は要素の値を作らない。 -/
theorem Pattern.reflectMatchElems?_wild (B : ReflectBodyEnv) (e : Ty) (atK : Nat → Option (Option Term)) (k : Nat) :
    Pattern.reflectMatchElems? B e atK k [.wild] = some (.truth, []) := by
  simp [Pattern.reflectMatchElems?, reflectAnd]

mutual
  /-- パターンの照合の条件と束縛は、照合する値が安全なら安全である。 -/
  theorem Pattern.reflectMatch?_safe {S : List SortSlot} (B : ReflectBodyEnv) :
      (pat : Pattern) → (s : Option Term) → (a : Ty) → (r : Pred × List (Option Term × Ty)) →
      ReflectValue.Safe S (s, a.erase) → Pattern.reflectMatch? B s a pat = some r →
      Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2
    | .wild, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        cases h; exact ⟨True.intro, ReflectBindsSafe.nil⟩
    | .var, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        cases h; exact ⟨True.intro, ReflectBindsSafe.singleton hs⟩
    | .unit, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, he⟩ := Option.map_eq_some_iff.mp h
        subst he; exact ⟨True.intro, ReflectBindsSafe.nil⟩
    | .integer n, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, he⟩ := Option.map_eq_some_iff.mp h
        subst he; exact ⟨⟨hs.1, True.intro⟩, ReflectBindsSafe.nil⟩
    | .negInt n, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, he⟩ := Option.map_eq_some_iff.mp h
        subst he; exact ⟨⟨hs.1, True.intro⟩, ReflectBindsSafe.nil⟩
    | .boolean b, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, he⟩ := Option.map_eq_some_iff.mp h
        subst he; exact ⟨⟨hs.1, True.intro⟩, ReflectBindsSafe.nil⟩
    | .character c, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, he⟩ := Option.map_eq_some_iff.mp h
        subst he; exact ⟨⟨hs.1, True.intro⟩, ReflectBindsSafe.nil⟩
    | .string t, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, he⟩ := Option.map_eq_some_iff.mp h
        subst he; exact ⟨⟨hs.1, True.intro⟩, ReflectBindsSafe.nil⟩
    | .range lo hi, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, hb⟩ := Option.bind_eq_some_iff.mp h
        have hst : st.TypeArgsSafe S := hs.1
        split at hb
        · cases hb; exact ⟨⟨⟨True.intro, hst⟩, hst, True.intro⟩, ReflectBindsSafe.nil⟩
        · cases hb; exact ⟨⟨⟨True.intro, hst⟩, hst, True.intro⟩, ReflectBindsSafe.nil⟩
        · cases hb
    | .con _ c args, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, hb⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨d, fs⟩, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨⟨p, bs⟩, hf, hb⟩ := Option.map_eq_some_iff.mp hb
        subst hb
        have hst : st.TypeArgsSafe S := hs.1
        have h2 : Term.SlotIn S st a.erase.reflectSlot := hs.2
        rw [ReflectBodyEnv.conFields?_data hc] at h2
        have ih := Pattern.reflectMatchFields?_safe B st hst h2 d c 0 fs args _ hf
        exact ⟨reflectAnd_typeArgsSafe hst ih.1, ih.2⟩
    | .record c n positions args, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, hb⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨d, fs⟩, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
        have hst : st.TypeArgsSafe S := hs.1
        have h2 : Term.SlotIn S st a.erase.reflectSlot := hs.2
        rw [ReflectBodyEnv.conFields?_data hc] at h2
        try dsimp only at hb
        split at hb
        · obtain ⟨⟨p, bs⟩, hf, hb⟩ := Option.map_eq_some_iff.mp hb
          subst hb
          have ih := Pattern.reflectMatchRecord?_safe B st hst h2 d c fs positions args _ hf
          refine ⟨reflectAnd_typeArgsSafe hst ih.1, ?_⟩
          intro b hb
          obtain ⟨kb, hkb, hb⟩ := List.mem_flatMap.mp hb
          exact ih.2 kb ((List.mergeSort_perm _ _).mem_iff.mp hkb) b hb
        · cases hb
    | .list before rest after, s, a, r, hs, h => by
        rw [Pattern.reflectMatch?] at h
        obtain ⟨st, rfl, hb⟩ := Option.bind_eq_some_iff.mp h
        have hst : st.TypeArgsSafe S := hs.1
        split at hb
        · next e _ =>
          obtain ⟨⟨p1, b1⟩, h1, hb⟩ := Option.bind_eq_some_iff.mp hb
          obtain ⟨⟨p2, b2⟩, h2, hb⟩ := Option.map_eq_some_iff.mp hb
          subst hb
          obtain ⟨r1a, r1b⟩ := Pattern.reflectMatchElems?_safe B e _
            (by intro k t ht; exact reflectElemValue?_safe hst (by exact True.intro) ht) 0 before _ h1
          obtain ⟨r2a, r2b⟩ := Pattern.reflectMatchElems?_safe B e _
            (by intro k t ht; exact reflectElemValue?_safe hst (by exact ⟨hst, True.intro⟩) ht) 0 after _ h2
          refine ⟨reflectAnd_typeArgsSafe ?_ (reflectAnd_typeArgsSafe r1a r2a), ?_⟩
          · cases rest
            · exact ⟨hst, True.intro⟩
            · exact ⟨True.intro, hst⟩
          · refine ReflectBindsSafe.append (ReflectBindsSafe.append r1b ?_) r2b
            cases rest with
            | none => exact ReflectBindsSafe.nil
            | some rr =>
              cases rr with
              | bind => exact ReflectBindsSafe.singleton (listSlice_safe hst True.intro ⟨hst, True.intro⟩)
              | skip => exact ReflectBindsSafe.nil
        · cases hb

  /-- 構成子の欄の列のパターンの照合は、照合する値の項が条件を満たす data の項なら、安全な条件と束縛を作る。 -/
  theorem Pattern.reflectMatchFields?_safe {S : List SortSlot} (B : ReflectBodyEnv) (s : Term)
      (hs : s.TypeArgsSafe S) (hd : s.SortsAs S .data) (d : DataName) (c : ConName) :
      (k : Nat) → (ftys : List Ty) → (qs : List Pattern) → (r : Pred × List (Option Term × Ty)) →
      Pattern.reflectMatchFields? B s d c k ftys qs = some r → Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2
    | _, [], [], r, h => by
        rw [Pattern.reflectMatchFields?] at h
        cases h; exact ⟨True.intro, ReflectBindsSafe.nil⟩
    | k, fty :: ftys, q :: qs, r, h => by
        unfold Pattern.reflectMatchFields? at h
        dsimp only at h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        have ihq : ∀ t r, ReflectValue.Safe S (t, fty.erase) → Pattern.reflectMatch? B t fty q = some r →
            Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2 :=
          fun t r ht h => Pattern.reflectMatch?_safe B q t fty r ht h
        have r2 := Pattern.reflectMatchFields?_safe B s hs hd d c (k + 1) ftys qs _ h2
        have r1 : Pred.TypeArgsSafe S p1 ∧ ReflectBindsSafe S b1 := by
          cases q <;> first
            | (cases h1; exact ⟨True.intro, ReflectBindsSafe.nil⟩)
            | (obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
               exact ihq t _ (reflectFieldTerm?_safe hs hd ht) h1)
        exact ⟨reflectAnd_typeArgsSafe r1.1 r2.1, ReflectBindsSafe.append r1.2 r2.2⟩
    | _, [], _ :: _, r, h => by simp [Pattern.reflectMatchFields?] at h
    | _, _ :: _, [], r, h => by simp [Pattern.reflectMatchFields?] at h

  /-- record のパターンの書いた欄の照合は、照合する値の項が条件を満たす data の項なら、安全な条件と束縛を作る。 -/
  theorem Pattern.reflectMatchRecord?_safe {S : List SortSlot} (B : ReflectBodyEnv) (s : Term)
      (hs : s.TypeArgsSafe S) (hd : s.SortsAs S .data) (d : DataName) (c : ConName) (fs : List Ty) :
      (ks : List Nat) → (qs : List Pattern) → (r : Pred × List (Nat × List (Option Term × Ty))) →
      Pattern.reflectMatchRecord? B s d c fs ks qs = some r →
      Pred.TypeArgsSafe S r.1 ∧ ∀ kb ∈ r.2, ReflectBindsSafe S kb.2
    | [], [], r, h => by
        rw [Pattern.reflectMatchRecord?] at h
        cases h; exact ⟨True.intro, fun _ hb => by cases hb⟩
    | k :: ks, q :: qs, r, h => by
        unfold Pattern.reflectMatchRecord? at h
        dsimp only at h
        obtain ⟨fty, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        have ihq : ∀ t r, ReflectValue.Safe S (t, fty.erase) → Pattern.reflectMatch? B t fty q = some r →
            Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2 :=
          fun t r ht h => Pattern.reflectMatch?_safe B q t fty r ht h
        have r2 := Pattern.reflectMatchRecord?_safe B s hs hd d c fs ks qs _ h2
        have r1 : Pred.TypeArgsSafe S p1 ∧ ReflectBindsSafe S b1 := by
          cases q <;> first
            | (cases h1; exact ⟨True.intro, ReflectBindsSafe.nil⟩)
            | (obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
               exact ihq t _ (reflectFieldTerm?_safe hs hd ht) h1)
        refine ⟨reflectAnd_typeArgsSafe r1.1 r2.1, ?_⟩
        intro kb hkb
        rcases List.mem_cons.mp hkb with rfl | hkb
        · exact r1.2
        · exact r2.2 kb hkb
    | [], _ :: _, r, h => by simp [Pattern.reflectMatchRecord?] at h
    | _ :: _, [], r, h => by simp [Pattern.reflectMatchRecord?] at h

  /-- リストの要素のパターンの照合は、要素の値を作る関数 `atK` が安全な値だけを作るなら、安全な条件と束縛を作る。 -/
  theorem Pattern.reflectMatchElems?_safe {S : List SortSlot} (B : ReflectBodyEnv) (e : Ty)
      (atK : Nat → Option (Option Term)) (hk : ∀ k t, atK k = some t → ReflectValue.Safe S (t, e.erase)) :
      (k : Nat) → (qs : List Pattern) → (r : Pred × List (Option Term × Ty)) →
      Pattern.reflectMatchElems? B e atK k qs = some r → Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2
    | _, [], r, h => by
        rw [Pattern.reflectMatchElems?] at h
        cases h; exact ⟨True.intro, ReflectBindsSafe.nil⟩
    | k, q :: qs, r, h => by
        unfold Pattern.reflectMatchElems? at h
        dsimp only at h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        have ihq : ∀ t r, ReflectValue.Safe S (t, e.erase) → Pattern.reflectMatch? B t e q = some r →
            Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2 :=
          fun t r ht h => Pattern.reflectMatch?_safe B q t e r ht h
        have r2 := Pattern.reflectMatchElems?_safe B e atK hk (k + 1) qs _ h2
        have r1 : Pred.TypeArgsSafe S p1 ∧ ReflectBindsSafe S b1 := by
          cases q <;> first
            | (cases h1; exact ⟨True.intro, ReflectBindsSafe.nil⟩)
            | (obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
               exact ihq t _ (hk k t ht) h1)
        exact ⟨reflectAnd_typeArgsSafe r1.1 r2.1, ReflectBindsSafe.append r1.2 r2.2⟩
end

/-- 並べ直した束縛の列の値は、元の列の値である。 -/
theorem selectSlots_mem {α : Type} {xs : List α} : (is : List Nat) → {ys : List α} →
    selectSlots xs is = some ys → ∀ y ∈ ys, y ∈ xs
  | [], ys, h => by
      simp only [selectSlots] at h
      cases h; intro y hy; cases hy
  | i :: is, ys, h => by
      cases hx : xs[i]? with
      | none => simp [selectSlots, hx] at h
      | some x =>
        cases hys : selectSlots xs is with
        | none => simp [selectSlots, hx, hys] at h
        | some ys' =>
          simp [selectSlots, hx, hys] at h
          subst h
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact List.mem_iff_getElem?.mpr ⟨i, hx⟩
          · exact selectSlots_mem is hys y hy

/-- 腕の選択肢の照合は、照合する値が安全なら、安全な条件と束縛を作る。 -/
theorem reflectAlternatives?_safe {S : List SortSlot} {B : ReflectBodyEnv} {s : Option Term} {a : Ty}
    (hs : ReflectValue.Safe S (s, a.erase)) {alts : List Alternative} {r : Pred × List (Option Term × Ty)}
    (h : reflectAlternatives? B s a alts = some r) : Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2 := by
  unfold reflectAlternatives? at h
  split at h
  · next alt => exact Pattern.reflectMatch?_safe B alt.pat s a r hs h
  · obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      refine ⟨reflectOrList_typeArgsSafe _ ?_, ReflectBindsSafe.nil⟩
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨alt, _, halt⟩ := reflectMapM_mem hrs x hx
      exact (Pattern.reflectMatch?_safe B alt.pat s a x hs halt).1
    · cases h

/-- 選択肢を選ぶ条件の列は、照合の条件と前の除外が条件を満たすなら条件を満たし、各組の残りの値は元の組の値である。 -/
theorem reflectSelectConds_safe {S : List SortSlot} {β : Type} (P : β → Prop) :
    (notPrev : Pred) → (xs : List (Pred × β)) → Pred.TypeArgsSafe S notPrev →
    (∀ x ∈ xs, Pred.TypeArgsSafe S x.1 ∧ P x.2) → ∀ y ∈ reflectSelectConds notPrev xs, Pred.TypeArgsSafe S y.1 ∧ P y.2
  | _, [], _, _ => by intro y hy; simp [reflectSelectConds] at hy
  | notPrev, (m, b) :: rest, hn, h => by
      intro y hy
      simp only [reflectSelectConds] at hy
      have hm := h (m, b) (by simp)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨reflectAnd_typeArgsSafe hm.1 hn, hm.2⟩
      · exact reflectSelectConds_safe P _ rest (reflectAnd_typeArgsSafe hn (reflectNot_typeArgsSafe hm.1))
          (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy

/-- 変数を束縛する選択肢を複数持つ腕の、選ぶ条件と束縛は、照合する値が安全なら安全である。束縛は各選択肢の照合の束縛を
`selectSlots` で並べた列の値である。 -/
theorem reflectAltSelections?_safe {S : List SortSlot} {B : ReflectBodyEnv} {s : Option Term} {a : Ty}
    (hs : ReflectValue.Safe S (s, a.erase)) {alts : List Alternative} {sel : List (Pred × List (Option Term × Ty))}
    (h : reflectAltSelections? B s a alts = some sel) :
    ∀ x ∈ sel, Pred.TypeArgsSafe S x.1 ∧ ReflectBindsSafe S x.2 := by
  unfold reflectAltSelections? at h
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine reflectSelectConds_safe (S := S) (ReflectBindsSafe S) .truth xs True.intro ?_
  intro x hx
  obtain ⟨alt, _, halt⟩ := reflectMapM_mem hxs x hx
  obtain ⟨⟨m, bs⟩, hm, halt⟩ := Option.bind_eq_some_iff.mp halt
  obtain ⟨bs', hsel, rfl⟩ := Option.map_eq_some_iff.mp halt
  have r := Pattern.reflectMatch?_safe B alt.pat s a _ hs hm
  exact ⟨r.1, fun b hb => r.2 b (selectSlots_mem _ hsel b hb)⟩

/-! ## 引数の列の写しと引数の計画 -/

theorem ReflectArgPlan.Safe.nil {S : List SortSlot} : ReflectArgPlan.Safe S [] := by
  intro t a h; cases h

/-- 式の列の写し（`Exprs.reflectCasesList?`）は、環境と引数の計画が安全で、列の各式の写しが（どの案内でも）安全な結果を
作るなら、安全な結果の列を作る。値を飛ばす経路の `.translate` は値の生成（`reflectTermOut?`）、通常の経路の `.translate` は
各式の写しの仮定、両方の経路の `.fixed` は計画の先頭の安全（`ReflectArgPlan.Safe.headOf`）を使い、残りの列には計画の残り
（`ReflectArgPlan.Safe.tail`）を渡す。案内を読み進めるかどうかは値を飛ばす条件だけで決まり、計画の `.fixed` には依らない。
各式の写しの仮定は任意の案内についての安全であり、型付けに対応する案内だけについて安全を示す本体の写しの相互再帰では
満たせない（照合する値の型を型変数とする不正な案内では、整数の局所が型変数の値として扱われる）。この定理は一般の条件付きの
定理として残す。本体の相互再帰では、実際に使う式と案内の組だけに条件を求める `Exprs.reflectCasesList?_safe_used` を
使う。 -/
theorem Exprs.reflectCasesList?_safe_of {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    (hE : E.Safe S) {path : List Pred} {skipValues : Bool} :
    (es : Exprs) → (plans : List ReflectArgPlan) → ReflectArgPlan.Safe S plans → (g : Guide) →
    (∀ e ∈ es.reflectList, ∀ g o, e.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o) →
    ∀ os, es.reflectCasesList? B E path skipValues plans g = some os → ∀ o ∈ os, ReflectSlotOut.Safe S o
  | .nil, plans, _, g, _, os, h => by
      unfold Exprs.reflectCasesList? at h
      try dsimp only at h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      subst he
      intro o ho; cases ho
  | .cons e rest, plans, hp, g, ih, os, h => by
      unfold Exprs.reflectCasesList? at h
      dsimp only at h
      have ihe : ∀ g o, e.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o :=
        ih e (by simp [Exprs.reflectList])
      have ihr : ∀ e' ∈ rest.reflectList, ∀ g o, e'.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o :=
        fun e' he' => ih e' (by simp [Exprs.reflectList, he'])
      split at h
      · obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, he⟩ := Option.map_eq_some_iff.mp h
        subst he
        have hrest := Exprs.reflectCasesList?_safe_of hE rest plans.tail hp.tail g ihr os' hos
        have hO : ReflectSlotOut.Safe S o := by
          cases hh : ReflectArgPlan.headOf plans with
          | fixed t a =>
            rw [hh] at ho; cases ho
            exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
          | translate => rw [hh] at ho; exact reflectTermOut?_safe hE ho
        intro o' ho'
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact hO
        · exact hrest o' ho'
      · obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, he⟩ := Option.map_eq_some_iff.mp h
        subst he
        have hrest := Exprs.reflectCasesList?_safe_of hE rest plans.tail hp.tail _ ihr os' hos
        have hO : ReflectSlotOut.Safe S o := by
          cases hh : ReflectArgPlan.headOf plans with
          | fixed t a =>
            rw [hh] at ho; cases ho
            exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
          | translate => rw [hh] at ho; exact ihe _ o ho
        intro o' ho'
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact hO
        · exact hrest o' ho'

/-- 計画の無い列（構成子の欄・record・リストの要素）の写しの版。 -/
theorem Exprs.reflectCasesList?_safe_of_nil {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    (hE : E.Safe S) {path : List Pred} {skipValues : Bool} {es : Exprs} {g : Guide}
    (ih : ∀ e ∈ es.reflectList, ∀ g o, e.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o)
    {os : List ReflectSlotOut} (h : es.reflectCasesList? B E path skipValues [] g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_of hE es [] ReflectArgPlan.Safe.nil g ih os h

/-- 呼出しの引数の列の写しの版（計画は `reflectArgPlans` が作る列）。 -/
theorem Exprs.reflectCasesList?_safe_of_call {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    (hE : E.Safe S) {path : List Pred} {skipValues : Bool} {f : Expr} {positions : List Nat} {es : Exprs} {g : Guide}
    (ih : ∀ e ∈ es.reflectList, ∀ g o, e.reflectCases? B E path g = some o → ReflectSlotOut.Safe S o)
    {os : List ReflectSlotOut}
    (h : es.reflectCasesList? B E path skipValues (reflectArgPlans f positions es.reflectList) g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_of hE es _ (reflectArgPlans_safe S f positions es.reflectList) g ih os h

/-! ## 積み直す型と照合する値の型の位置

`Block.reflectCases?` の `bind`・`bindPat`・`lastPat` は構文の注釈の型を、`Expr.reflectCases?` の `matchE` は案内の照合する
値の型（`E_Match` の型の欄）を使い直し、生成した値の型を捨てる。次の二つは、生成した値の型と使い直す型の sort の位置
（`reflectSlot`）が一致するときに、積んだ環境とパターンの照合が安全であることを与える。位置の一致そのものは、生成からは
出ず、実際の型付けとの対応から得る必要がある（ここでは仮定に置き、導いていない）。 -/

/-- 生成した値が安全で、その型と積み直す型の sort の位置が一致するなら、局所を積んだ環境は安全である。 -/
theorem ReflectTermEnv.Safe.push_of_slot {S : List SortSlot} {E : ReflectTermEnv} (hE : E.Safe S) {t : Option Term}
    {a : ErasedTy} {b : Ty} (h : ReflectValue.Safe S (t, a)) (he : a.reflectSlot = b.erase.reflectSlot) :
    (E.push t b).Safe S :=
  hE.push (h.of_reflectSlot_eq he)

/-- 生成した値が安全で、その型と照合に使う型の sort の位置が一致するなら、パターンの照合の条件と束縛は安全である。 -/
theorem Pattern.reflectMatch?_safe_of_slot {S : List SortSlot} (B : ReflectBodyEnv) {pat : Pattern} {s : Option Term}
    {a : ErasedTy} {b : Ty} {r : Pred × List (Option Term × Ty)} (h : ReflectValue.Safe S (s, a))
    (he : a.reflectSlot = b.erase.reflectSlot) (hm : Pattern.reflectMatch? B s b pat = some r) :
    Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2 :=
  Pattern.reflectMatch?_safe B pat s b r (h.of_reflectSlot_eq he) hm

/-! ## 型付けの準備の後の定義

案内（`Program.reflectGuideFor?`）は準備（`CheckPreparation.prepare`）の後の定義から作り、本体の写し（`reflectDefRow?`）は
元の定義を読む。準備は、組込みの表が無効か、集めた内部行が空なら、入力とプログラムをそのまま返す。有効で内部行があれば、
入力の組込みの表を替え、定義と実装のメソッドの本体を解決する（`resolveProgram`。通常の定義の型パラメータ、引数の名前と型、
結果の型、効果はそのまま）。本体の書き換えの前後の対応（内部の述語の
呼出しへの置き換え）は、ここでは扱わない。 -/

theorem CheckPreparation.prepare_of_isEmpty {q : Check.Input} {p : Program}
    (h : PredicateRowCollection.collectAvoid p (CheckPreparation.sources q p)
      (PredicateGeneratedNames.forbidden q p) = []) : CheckPreparation.prepare q p = ⟨q, p⟩ := by
  unfold CheckPreparation.prepare
  split
  · simp only [h, List.isEmpty_nil, ite_true]
  · rfl

/-- 準備の後の定義は、本体のほかは元の定義と同じである。 -/
theorem CheckPreparation.prepare_defs {q : Check.Input} {p : Program} {f : FunName} {d' : Def}
    (h : (CheckPreparation.prepare q p).program.defs f = some d') :
    ∃ d, p.defs f = some d ∧ d' = { d with body := d'.body } := by
  unfold CheckPreparation.prepare at h
  split at h
  · dsimp only at h
    split at h
    · exact ⟨d', h, rfl⟩
    · simp only [CheckPreparation.resolveProgram, Option.map_eq_some_iff] at h
      obtain ⟨d, hd, rfl⟩ := h
      exact ⟨d, hd, rfl⟩
  · exact ⟨d', h, rfl⟩

end Surface

end Benitoite.Release.Refinement
