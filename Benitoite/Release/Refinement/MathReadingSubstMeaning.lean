import Benitoite.Release.Refinement.MathReadingConsFields

/-!
# 署名に型引数を当てて代入した型と、代入した型の数学の意味の同値

`Ty.substWithSigs ts a`（述語の署名に型引数を当ててから型を代入した型）を外の記号の意味 `ι` で読む意味と、
`a.subst ts []` を型引数の sort の列の割当（`ι.withTypeArgs (Ty.typeArgSorts ts)`）で読む意味が同値であることを、
最上位の型の形を限らずに示す（`MathMeaning.substWithSigs_iff`）。

二つの型を構文の等式でつながない。`Ty.subst` は正規化（`Ty.norm`）を通り、効果の `fails` の列の整列と重複の除去は
署名の写しと交換しないからである。代わりに、数学の意味が読む所（正規形の核の型の形と、篩の連言）だけを対応づける。

- `SubstRel` は二つの型の対応である。同じ型（`refl`）、正規形（`norm`）、同じ元の型 `a` の篩の述語を二つの写し
  `F₁`・`F₂` で写してから二つの代入の環境 `θ₁`・`θ₂` で生の代入をした組（`bind`）からなる。`bind` は、環境の型の
  像が互いに対応し、`a` の読む位置（篩・リストの要素・data の型引数）の述語の二つの写しの読みが、その位置の核の型の
  形を持つ観測で同じであることを求める。
- `SubstRel` で対応する二つの型は、核の型の形（sort、リストの要素、data の欄に型引数を代入した型）と篩の連言の読みが
  対応する（`SubstRel.sim`）。data の欄の型は、型引数を代入した型どうしがまた `SubstRel` で対応する。
- 対応する二つの型の数学の意味は、同じ記号の意味で読めば移る（`MathMeaning.of_substRel`）。`MathMeaning` の導出に
  沿った相互の再帰であり、data の欄とリストの要素で導出が小さくなる。
- `Ty.substWithSigs ts a` と `a.subst ts []` は、`F₁ = id`・`F₂ = Pred.substTypeAt 0 (ts.map Ty.erase)`・同じ環境
  `typeEnvAt 0 ts []` の `bind` の組の正規形である。当てた述語が署名の型変数を持たず、型変数の位置の引数がそろって
  いれば、二つの写しの読みは同じである。外の `ι` への移しは `MathMeaning.tvarIrrel`（族 `Ty.AllPredsNoTVar`）で行う。

読む位置に型変数の適用（`Ty.tapp`）がある型は扱わない（`Ty.ReadPredsAt` が偽になる）。構成子の欄にも同じ条件を置く
（`ConsFieldsReadable`）。どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 読む位置の述語 -/

mutual
  /-- 型の読む位置（篩・リストの要素・data の型引数）の篩の連言が `P` を満たす。`P` は連言の基の型と連言を受ける。
  読む位置の型変数の適用（`tapp`）は偽とする。 -/
  def Ty.ReadPredsAt (P : Ty → Pred → Prop) : Ty → Prop
    | .refined a p => a.ReadPredsAt P ∧ ∀ q ∈ p.conjuncts, P a q
    | .list a => a.ReadPredsAt P
    | .data _ as => Ty.ReadPredsAtList P as
    | .tapp _ _ => False
    | _ => True
  def Ty.ReadPredsAtList (P : Ty → Pred → Prop) : List Ty → Prop
    | [] => True
    | a :: as => a.ReadPredsAt P ∧ Ty.ReadPredsAtList P as
end

theorem Ty.readPredsAtList_iff {P : Ty → Pred → Prop} :
    (as : List Ty) → (Ty.ReadPredsAtList P as ↔ ∀ a ∈ as, a.ReadPredsAt P)
  | [] => by simp [Ty.ReadPredsAtList]
  | a :: as => by simp [Ty.ReadPredsAtList, Ty.readPredsAtList_iff as]

mutual
  theorem Ty.ReadPredsAt.mono {P Q : Ty → Pred → Prop} (hPQ : ∀ b q, P b q → Q b q) :
      (a : Ty) → a.ReadPredsAt P → a.ReadPredsAt Q
    | .refined a _, h => ⟨Ty.ReadPredsAt.mono hPQ a h.1, fun q hq => hPQ a q (h.2 q hq)⟩
    | .list a, h => Ty.ReadPredsAt.mono hPQ a h
    | .data _ as, h => Ty.ReadPredsAtList.mono hPQ as h
    | .tapp _ _, h => h
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.ReadPredsAtList.mono {P Q : Ty → Pred → Prop} (hPQ : ∀ b q, P b q → Q b q) :
      (as : List Ty) → Ty.ReadPredsAtList P as → Ty.ReadPredsAtList Q as
    | [], _ => trivial
    | a :: as, h => ⟨Ty.ReadPredsAt.mono hPQ a h.1, Ty.ReadPredsAtList.mono hPQ as h.2⟩
end

/-- 構成子の表の欄の型の読む位置に、型変数の適用が無い。 -/
def ConsFieldsReadable (cons : ConName → Option ConDecl) : Prop :=
  ∀ c cd, cons c = some cd → ∀ f ∈ cd.args, f.ReadPredsAt (fun _ _ => True)

theorem ConsFieldsReadable.noCons : ConsFieldsReadable (fun _ => none) := by
  intro c cd hc; cases hc

/-! ## 述語の写しの補題 -/

mutual
  /-- 全ての述語を変えない写しは、型を変えない。 -/
  theorem Ty.mapPreds_of_id {F : Pred → Pred} (hF : ∀ p, F p = p) : (a : Ty) → a.mapPreds F = a
    | .base _ | .opaque _ _ | .tvar _ | .bytes | .ctor _ | .scoped _ _ _ | .pathBases | .scopePattern _ => rfl
    | .data d as => by simp only [Ty.mapPreds, Ty.mapPredsTys_of_id hF as]
    | .list a => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a]
    | .fn ns ps r e => by
      simp only [Ty.mapPreds, Ty.mapPredsTys_of_id hF ps, Ty.mapPreds_of_id hF r, Eff.mapPreds_of_id hF e]
    | .reference a => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a]
    | .lazy a => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a]
    | .cont b t e => by
      simp only [Ty.mapPreds, Ty.mapPreds_of_id hF b, Ty.mapPreds_of_id hF t, Eff.mapPreds_of_id hF e]
    | .map a b => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a, Ty.mapPreds_of_id hF b]
    | .set a => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a]
    | .dict cl a => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a]
    | .tapp i as => by simp only [Ty.mapPreds, Ty.mapPredsTys_of_id hF as]
    | .refined a p => by simp only [Ty.mapPreds, Ty.mapPreds_of_id hF a, hF p]
    | .dependentFn t => by simp only [Ty.mapPreds, Tel.mapPreds_of_id hF t]
    | .external id as => by simp only [Ty.mapPreds, Ty.mapPredsTys_of_id hF as]
  theorem Tel.mapPreds_of_id {F : Pred → Pred} (hF : ∀ p, F p = p) : (t : Tel) → Tel.mapPreds F t = t
    | .done r e => by simp only [Tel.mapPreds, Ty.mapPreds_of_id hF r, Eff.mapPreds_of_id hF e]
    | .param n a t => by simp only [Tel.mapPreds, Ty.mapPreds_of_id hF a, Tel.mapPreds_of_id hF t]
  theorem Ty.mapPredsTys_of_id {F : Pred → Pred} (hF : ∀ p, F p = p) : (as : List Ty) → Ty.mapPredsTys F as = as
    | [] => rfl
    | a :: as => by simp only [Ty.mapPredsTys, Ty.mapPreds_of_id hF a, Ty.mapPredsTys_of_id hF as]
  theorem Eff.mapPreds_of_id {F : Pred → Pred} (hF : ∀ p, F p = p) : (e : Eff) → Eff.mapPreds F e = e
    | .mk a fs => by simp only [Eff.mapPreds, Ty.mapPredsTys_of_id hF fs]
end

theorem Ty.mapPredsTys_eq_map (F : Pred → Pred) : (as : List Ty) → Ty.mapPredsTys F as = as.map (Ty.mapPreds F)
  | [] => rfl
  | a :: as => by simp only [Ty.mapPredsTys, List.map_cons, Ty.mapPredsTys_eq_map F as]

theorem Ty.sort?_norm_core (a : Ty) : a.norm.core.sort? = a.sort? := by
  rw [Ty.sort?_core]
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact (Ty.sort?_core _).symm.trans (Ty.sort?_norm_core a)
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-! ## 二つの型の対応 -/

/-- 連言を写す写し（連言の分け方を変えない）。 -/
def Pred.MapsConjuncts (F : Pred → Pred) : Prop := ∀ p, (F p).conjuncts = p.conjuncts.map F

theorem Pred.mapsConjuncts_id : Pred.MapsConjuncts id := fun p => by simp

theorem Pred.mapsConjuncts_substTypeAt (c : Nat) (es : List ErasedTy) : Pred.MapsConjuncts (Pred.substTypeAt c es) :=
  fun p => by simp only [Pred.substTypeAt]; exact Pred.conjuncts_mapSigs _ p

/-- `bind` の組の、読む位置の述語の条件: 基の型 `b` の二つの代入の核の型のどちらかの形を持つ観測を自己に置くと、
連言 `q` の二つの写しの読みが同じである。 -/
def BindPredsAgree (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (F₁ F₂ : Pred → Pred) (θ₁ θ₂ : SubstEnv) (b : Ty) (q : Pred) : Prop :=
  ∀ o, (MathShape cons ι η ((b.mapPreds F₁).rawBind θ₁).norm.core o ∨
      MathShape cons ι η ((b.mapPreds F₂).rawBind θ₂).norm.core o) →
    ((F₁ q).interpret ι (η.withSelf o) = true ↔ (F₂ q).interpret ι (η.withSelf o) = true)

/-- 二つの型の対応。 -/
inductive SubstRel (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) : Ty → Ty → Prop where
  | refl {X} : SubstRel cons ι η X X
  | norm {X Y} : SubstRel cons ι η X Y → SubstRel cons ι η X.norm Y.norm
  | bind {a : Ty} {F₁ F₂ : Pred → Pred} {θ₁ θ₂ : SubstEnv} :
      Pred.MapsConjuncts F₁ → Pred.MapsConjuncts F₂ →
      θ₁.values = (fun i => some (.var i)) → θ₂.values = (fun i => some (.var i)) → θ₁.ranges = θ₂.ranges →
      (∀ i, SubstRel cons ι η (θ₁.types i) (θ₂.types i)) →
      a.ReadPredsAt (BindPredsAgree cons ι η F₁ F₂ θ₁ θ₂) →
      SubstRel cons ι η ((a.mapPreds F₁).rawBind θ₁) ((a.mapPreds F₂).rawBind θ₂)

/-- 核の型の形の対応: sort が等しく、リストの要素の型と、data の欄に型引数を代入した型が対応する。 -/
def ShapeSim (cons : ConName → Option ConDecl) (R : Ty → Ty → Prop) (T U : Ty) : Prop :=
  T.sort? = U.sort? ∧
  (∀ A, T = .list A → ∃ B, U = .list B ∧ R A B) ∧
  (∀ d As, T = .data d As → ∃ Bs, U = .data d Bs ∧ As.length = Bs.length ∧
    ∀ c cd, cons c = some cd → ∀ f ∈ cd.args, R (f.subst As []) (f.subst Bs []))

/-- 篩の連言の対応: 左の核の型の形を持つ観測で、左の連言が全て真なら右の連言も全て真である。 -/
def PredSim (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (X Y : Ty) : Prop :=
  ∀ o, MathShape cons ι η X.norm.core o → (∀ p ∈ X.refinementPredicates, p.interpret ι (η.withSelf o) = true) →
    ∀ p ∈ Y.refinementPredicates, p.interpret ι (η.withSelf o) = true

/-- 対応の一段: 正規形の核の型の形と篩の連言の対応。 -/
def SubstSim (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (X Y : Ty) : Prop :=
  ShapeSim cons (SubstRel cons ι η) X.norm.core Y.norm.core ∧ PredSim cons ι η X Y

theorem ShapeSim.of_sort {cons R T U} (h : T.sort? = U.sort?) (hl : T.sort? ≠ some .list)
    (hd : T.sort? ≠ some .data) : ShapeSim cons R T U :=
  ⟨h, fun A hA => absurd (by rw [hA]; rfl) hl, fun d As hA => absurd (by rw [hA]; rfl) hd⟩

theorem SubstSim.refl {cons ι η} (X : Ty) : SubstSim cons ι η X X :=
  ⟨⟨rfl, fun A hA => ⟨A, hA, .refl⟩, fun _ As hA => ⟨As, hA, rfl, fun _ _ _ _ _ => .refl⟩⟩,
    fun _ _ hp => hp⟩

theorem SubstSim.norm {cons ι η X Y} (h : SubstSim cons ι η X Y) : SubstSim cons ι η X.norm Y.norm := by
  refine ⟨by simpa only [Ty.norm_idem] using h.1, fun o hs hp => ?_⟩
  rw [Ty.norm_idem] at hs
  rw [Ty.predicates_norm] at hp ⊢
  exact h.2 o hs hp

/-- 二つの代入の環境の型の像の位置: 型引数の列の長さが同じなら、像は位置ごとに対応する。 -/
theorem typeEnvAt_types_substRel {cons ι η} {As Bs : List Ty} (hlen : As.length = Bs.length)
    (hab : ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B → SubstRel cons ι η A B) (i : Nat) :
    SubstRel cons ι η ((typeEnvAt 0 As []).types i) ((typeEnvAt 0 Bs []).types i) := by
  simp only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero, ← hlen]
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    exact hab i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))
  · exact .refl

/-- 型を代入した欄の型は、生の代入の正規形である。 -/
theorem Ty.subst_eq_rawBind_norm (f : Ty) (As : List Ty) : f.subst As [] = (f.rawBind (typeEnvAt 0 As [])).norm := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]

/-- `bind` の組の一段の対応（元の型 `a` の構造の帰納法）。 -/
theorem SubstSim.ofBind {cons ι η} (hread : ConsFieldsReadable cons) {F₁ F₂ : Pred → Pred} {θ₁ θ₂ : SubstEnv}
    (hF₁ : Pred.MapsConjuncts F₁) (hF₂ : Pred.MapsConjuncts F₂)
    (hv₁ : θ₁.values = (fun i => some (.var i))) (hv₂ : θ₂.values = (fun i => some (.var i)))
    (hr : θ₁.ranges = θ₂.ranges) (hθ : ∀ i, SubstRel cons ι η (θ₁.types i) (θ₂.types i))
    (ih : ∀ i, SubstSim cons ι η (θ₁.types i) (θ₂.types i)) :
    (a : Ty) → a.ReadPredsAt (BindPredsAgree cons ι η F₁ F₂ θ₁ θ₂) →
      SubstSim cons ι η ((a.mapPreds F₁).rawBind θ₁) ((a.mapPreds F₂).rawBind θ₂)
  | .tvar i, _ => by simpa only [Ty.mapPreds, Ty.rawBind] using ih i
  | .tapp _ _, h => h.elim
  | .refined b p, h => by
    have ihb := SubstSim.ofBind hread hF₁ hF₂ hv₁ hv₂ hr hθ ih b h.1
    simp only [Ty.mapPreds, Ty.rawBind, hv₁, hv₂, upValues_id, predBind_id]
    have hc : ∀ (X : Ty) (q : Pred), (Ty.refined X q).norm.core = X.norm.core := fun X q => by
      simp only [Ty.norm, Ty.core_refineNorm]
    refine ⟨by rw [hc, hc]; exact ihb.1, fun o hs hp => ?_⟩
    rw [hc] at hs
    simp only [Ty.refinementPredicates, List.mem_append] at hp ⊢
    intro r hr'
    rcases hr' with hr' | hr'
    · exact ihb.2 o hs (fun q hq => hp q (.inl hq)) r hr'
    · rw [hF₂ p, List.mem_map] at hr'
      obtain ⟨q, hq, rfl⟩ := hr'
      exact (h.2 q hq o (.inl hs)).mp (hp (F₁ q) (.inr (by rw [hF₁ p]; exact List.mem_map_of_mem hq)))
  | .list b, h => by
    simp only [Ty.mapPreds, Ty.rawBind]
    refine ⟨⟨rfl, fun A hA => ?_, fun d As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core, Ty.list.injEq] at hA
      subst hA
      exact ⟨_, by simp only [Ty.norm, Ty.core], .norm (.bind hF₁ hF₂ hv₁ hv₂ hr hθ h)⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp [Ty.refinementPredicates] at hp
  | .data d as, h => by
    simp only [Ty.mapPreds, Ty.rawBind]
    refine ⟨⟨rfl, fun A hA => ?_, fun d' As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp only [Ty.norm, Ty.core, Ty.data.injEq] at hA
      obtain ⟨rfl, rfl⟩ := hA
      refine ⟨Ty.normTys (rawBindTys θ₂ (Ty.mapPredsTys F₂ as)), by simp only [Ty.norm, Ty.core], ?_,
        fun c cd _ f _ => ?_⟩
      · simp [Ty.mapPredsTys_eq_map]
      · rw [Ty.subst_eq_rawBind_norm, Ty.subst_eq_rawBind_norm]
        rw [← Ty.mapPreds_of_id (F := id) (fun _ => rfl) f]
        refine .norm (.bind Pred.mapsConjuncts_id Pred.mapsConjuncts_id rfl rfl rfl ?_ ?_)
        · apply typeEnvAt_types_substRel (by simp [Ty.mapPredsTys_eq_map])
          intro i A B hA hB
          simp only [Ty.normTys_eq_map, rawBindTys_eq_map, Ty.mapPredsTys_eq_map, List.map_map,
            List.getElem?_map, Option.map_eq_some_iff] at hA hB
          obtain ⟨a, ha, rfl⟩ := hA
          obtain ⟨a', ha', rfl⟩ := hB
          rw [ha] at ha'
          cases ha'
          have hra := (Ty.readPredsAtList_iff as).mp h a (List.mem_of_getElem? ha)
          exact .norm (.bind hF₁ hF₂ hv₁ hv₂ hr hθ hra)
        · exact Ty.ReadPredsAt.mono (fun _ _ _ _ _ => Iff.rfl) f (hread c cd (by assumption) f (by assumption))
    · simp [Ty.refinementPredicates] at hp
  | .base b, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
  | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
  | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => by
    refine ⟨ShapeSim.of_sort ?_ ?_ ?_, fun o _ _ p hp => ?_⟩ <;>
      first
      | (rw [Ty.sort?_norm_core, Ty.sort?_norm_core]; simp [Ty.mapPreds, Ty.rawBind, Ty.sort?, hr])
      | (rw [Ty.sort?_norm_core]; (try cases b) <;> simp [Ty.mapPreds, Ty.rawBind, Ty.sort?])
      | (simp [Ty.mapPreds, Ty.rawBind, Ty.refinementPredicates] at hp)

/-- 対応する二つの型は、一段の対応を持つ。 -/
theorem SubstRel.sim {cons ι η} (hread : ConsFieldsReadable cons) {X Y : Ty} (h : SubstRel cons ι η X Y) :
    SubstSim cons ι η X Y := by
  induction h with
  | refl => exact SubstSim.refl _
  | norm _ ih => exact ih.norm
  | bind hF₁ hF₂ hv₁ hv₂ hr hθ hP ih => exact SubstSim.ofBind hread hF₁ hF₂ hv₁ hv₂ hr hθ ih _ hP

/-- 対応は向きを替えられる。 -/
theorem SubstRel.symm {cons ι η} {X Y : Ty} (h : SubstRel cons ι η X Y) : SubstRel cons ι η Y X := by
  induction h with
  | refl => exact .refl
  | norm _ ih => exact .norm ih
  | bind hF₁ hF₂ hv₁ hv₂ hr _ hP ih =>
    exact .bind hF₂ hF₁ hv₂ hv₁ hr.symm ih
      (Ty.ReadPredsAt.mono (fun _ _ hq o hs => (hq o hs.symm).symm) _ hP)

/-! ## 対応する型の意味の移し -/

mutual
  /-- 対応する二つの型の数学の意味は、同じ記号の意味で読めば移る。 -/
  theorem MathMeaning.of_substRel {cons ι η} (hread : ConsFieldsReadable cons) {X Y : Ty} {o : Option Observation}
      (h : MathMeaning cons ι η X o) (hR : SubstRel cons ι η X Y) : MathMeaning cons ι η Y o :=
    match h with
    | .mk hs hp =>
      .mk (MathShape.of_shapeSim hread hs (hR.sim hread).1) (fun p hp' => by
        rw [Ty.predicates_norm] at hp'
        exact (hR.sim hread).2 o hs (fun q hq => hp q (by rw [Ty.predicates_norm]; exact hq)) p hp')
  theorem MathShape.of_shapeSim {cons ι η} (hread : ConsFieldsReadable cons) {T U : Ty} {o : Option Observation}
      (h : MathShape cons ι η T o) (hs : ShapeSim cons (SubstRel cons ι η) T U) : MathShape cons ι η U o :=
    match h with
    | .unobserved h0 => .unobserved (hs.1 ▸ h0)
    | .sorted h0 hd hl hob => .sorted (hs.1 ▸ h0) hd hl hob
    | @MathShape.data _ _ _ d ts c fs cd hc hd hn hw hf => by
      obtain ⟨Bs, rfl, hlen, hfs⟩ := hs.2.2 d ts rfl
      exact .data hc hd (hn.trans hlen) hw (MathMeanings.of_substRel hread hf (by simp)
        (fun i A B hA hB => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hA hB
          obtain ⟨f, hf1, rfl⟩ := hA
          obtain ⟨f', hf2, rfl⟩ := hB
          rw [hf1] at hf2
          cases hf2
          exact hfs c cd hc f (List.mem_of_getElem? hf1)))
    | .list hx => by
      obtain ⟨B, rfl, hR⟩ := hs.2.1 _ rfl
      exact .list (MathMeaningEach.of_substRel hread hx hR)
  theorem MathMeanings.of_substRel {cons ι η} (hread : ConsFieldsReadable cons) {As Bs : List Ty}
      {os : List (Option Observation)} (h : MathMeanings cons ι η As os) (hlen : As.length = Bs.length)
      (hab : ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B → SubstRel cons ι η A B) :
      MathMeanings cons ι η Bs os :=
    match h, Bs, hlen, hab with
    | .nil, [], _, _ => .nil
    | .cons h hs, _ :: Bs, hlen, hab =>
      .cons (MathMeaning.of_substRel hread h (hab 0 _ _ rfl rfl))
        (MathMeanings.of_substRel hread hs (by simpa using hlen) (fun i A B hA hB => hab (i + 1) A B hA hB))
  theorem MathMeaningEach.of_substRel {cons ι η} (hread : ConsFieldsReadable cons) {A B : Ty}
      {xs : List (Option Observation)} (h : MathMeaningEach cons ι η A xs) (hR : SubstRel cons ι η A B) :
      MathMeaningEach cons ι η B xs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.of_substRel hread h hR) (MathMeaningEach.of_substRel hread hs hR)
end

theorem MathMeaning.substRel_iff {cons ι η} (hread : ConsFieldsReadable cons) {X Y : Ty} {o : Option Observation}
    (hR : SubstRel cons ι η X Y) : MathMeaning cons ι η X o ↔ MathMeaning cons ι η Y o :=
  ⟨fun h => h.of_substRel hread hR, fun h => h.of_substRel hread hR.symm⟩

/-! ## 署名に型引数を当てて代入した型の意味 -/

/-- 代入の読む位置の条件: 当てた連言が署名の型変数を持たず、連言の基の型を代入した型（または当てて代入した型）の
核の型の形を持つ観測を自己に置くと、型変数の位置の引数がそろっている。 -/
def SubstWithSigsAligned (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (ts : List Ty) (b : Ty) (q : Pred) : Prop :=
  (q.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar ∧
    ∀ o, (MathShape cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (b.subst ts []).norm.core o ∨
        MathShape cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (b.substWithSigs ts).norm.core o) →
      q.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts)) (η.withSelf o)

/-- 当てた連言の読みは、そろっていれば、型引数の sort の列の割当で読む元の連言の読みである。 -/
theorem Pred.interpret_substTypeAt_withTypeArgs {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {q : Pred}
    (hc : (q.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar)
    (ha : q.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts)) η) :
    (q.substTypeAt 0 (ts.map Ty.erase)).interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) η =
      q.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) η := by
  have hap : (ι.withTypeArgs (Ty.typeArgSorts ts)).apply = (ι.withTypeArgs []).apply := rfl
  rw [Pred.interpret_tvarIrrel hap hc η]
  rw [← SymbolModel.withTypeArgs_nil_substTypeAt] at ha ⊢
  exact Pred.interpret_substTypeAt_aligned _ η q ha

/-- 代入した型と、署名に型引数を当てて代入した型は、型引数の sort の列の割当で対応する。 -/
theorem SubstRel.substWithSigs {cons} {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty}
    (ha : a.ReadPredsAt (SubstWithSigsAligned cons ι η ts)) :
    SubstRel cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) (a.substWithSigs ts) := by
  have h1 : a.subst ts [] = ((a.mapPreds id).rawBind (typeEnvAt 0 ts [])).norm := by
    rw [Ty.mapPreds_of_id (F := id) (fun _ => rfl), Ty.subst_eq_rawBind_norm]
  have h2 : a.substWithSigs ts =
      ((a.mapPreds (Pred.substTypeAt 0 (ts.map Ty.erase))).rawBind (typeEnvAt 0 ts [])).norm := by
    rw [Ty.substWithSigs, Ty.subst_eq_rawBind_norm]; rfl
  rw [h1, h2]
  refine .norm (.bind Pred.mapsConjuncts_id (Pred.mapsConjuncts_substTypeAt 0 _) rfl rfl rfl (fun _ => .refl) ?_)
  refine Ty.ReadPredsAt.mono (fun b q hq o hs => ?_) a ha
  obtain ⟨hc, hal⟩ := hq
  have hb1 : (b.subst ts []).norm.core = ((b.mapPreds id).rawBind (typeEnvAt 0 ts [])).norm.core := by
    rw [Ty.mapPreds_of_id (F := id) (fun _ => rfl), Ty.subst_eq_rawBind_norm, Ty.norm_idem]
  have hb2 : (b.substWithSigs ts).norm.core =
      ((b.mapPreds (Pred.substTypeAt 0 (ts.map Ty.erase))).rawBind (typeEnvAt 0 ts [])).norm.core := by
    rw [Ty.substWithSigs, Ty.subst_eq_rawBind_norm, Ty.norm_idem]; rfl
  have hal' := hal o (by rw [hb1, hb2]; exact hs)
  show q.interpret _ _ = true ↔ (q.substTypeAt 0 (ts.map Ty.erase)).interpret _ _ = true
  rw [Pred.interpret_substTypeAt_withTypeArgs hc hal']

/-- 署名に型引数を当てて代入した型の意味（最上位の型の形を限らない形）。型引数の sort の列の割当で読む代入した型の
意味は、外の記号の意味で読む当てて代入した型の意味と同値である。当てて代入した型が族 `Ty.AllPredsNoTVar` に入り、
構成子の表が `ConsFieldsNoTVar` と `ConsFieldsReadable` を満たし、`a` の読む位置の連言が
`SubstWithSigsAligned` を満たすことを求める。 -/
theorem MathMeaning.substWithSigs_iff {cons} (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty} {o : Option Observation}
    (hGa : (a.substWithSigs ts).AllPredsNoTVar) (ha : a.ReadPredsAt (SubstWithSigsAligned cons ι η ts)) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning cons ι η (a.substWithSigs ts) o := by
  have hG := Ty.allPredsNoTVar_family hcons
  have hap : (ι.withTypeArgs (Ty.typeArgSorts ts)).apply = ι.apply := rfl
  rw [MathMeaning.substRel_iff hread (SubstRel.substWithSigs ha)]
  exact ⟨MathMeaning.tvarIrrel hG hap hGa, MathMeaning.tvarIrrel hG hap.symm hGa⟩

/-! ## 入れ子の呼出しの結果（最上位の型の形を限らない形） -/

/-- `ScopeHoldsAt.nested_substWithSigs` の、結果の型の形の限り（`hret`・`hret'`・`hb`・`hq`）を外した形。結果の型の
読む位置の連言が `SubstWithSigsAligned` を満たせばよい。 -/
theorem ScopeHoldsAt.nested_substWithSigs_gen {cons L ι η A g d ts os} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (ha : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  (MathMeaning.substWithSigs_iff hcons hread hGr hret).mp (ScopeHoldsAt.nested hA hg hd hl hw ho ha hr)

/-- `ScopeHoldsAt.nested_substWithSigs_outer` の、結果と仮引数の型の形の限り（`hret`・`hret'`・`hb`・`hq`・`hps`）を
外した形。引数の前提は外の `ι` で読む当てて代入した仮引数の型の意味から受け、仮引数ごとに当てて代入した型が族に入り、
読む位置の連言が `SubstWithSigsAligned` を満たせばよい。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen {cons L ι η A g d ts os} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hrc : ∀ p ∈ d.argumentRefinements, (p.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) := by
  refine ScopeHoldsAt.nested_substWithSigs_gen hcons hread hA hg hd hl hw ho hGr hret ?_
    (fun p hp => Pred.inner_of_substTypeAt (hrc p hp) (hra p hp) (hr p hp))
  refine ⟨by simpa using ha.1, fun i a o hai hoi => ?_⟩
  rw [List.getElem?_map] at hai
  cases hpi : d.params[i]? with
  | none => rw [hpi] at hai; cases hai
  | some p =>
    rw [hpi] at hai
    simp only [Option.map_some, Option.some.injEq] at hai
    subst hai
    obtain ⟨h1, h2⟩ := hps i p hpi
    have hm := ha.2 i (p.substWithSigs ts) o (by rw [List.getElem?_map, hpi]; rfl) hoi
    exact (MathMeaning.substWithSigs_iff hcons hread h1 h2).mpr hm

/-! ## 例: 最上位がリストの結果の型 -/

namespace TVarExample

/-- 要素の篩が多相の関数の適用を持つリストの型 `List[Integer{v | v = g[T]()}]`（最上位が篩の型でない）。 -/
def retList : Ty := .list retTy

theorem retList_substWithSigs :
    retList.substWithSigs [.base .integer] =
      .list (.refined (.base .integer) (.eq (.var 0) (.app (.defined "g") closedSig []))) := by
  rw [Ty.substWithSigs, List.map_singleton]
  simp [retList, retTy, closedSig, Ty.substSigs, Ty.mapPreds, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs,
    Term.mapSigsSlots, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, typeEnvAt, upValues_id, predBind_id,
    Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts]

theorem retList_substWithSigs_allPredsNoTVar : Ty.AllPredsNoTVar (retList.substWithSigs [.base .integer]) := by
  rw [retList_substWithSigs]
  unfold Ty.AllPredsNoTVar
  simp only [Ty.norm, Ty.refineNorm, Ty.core, Ty.refinementPredicates, Pred.conjuncts, List.nil_append,
    Ty.packRefinements, Pred.ofConjuncts, Ty.PredsNoTVar, Pred.AllSigs, Term.AllSigs, Term.AllSigsSlots]
  exact ⟨trivial, trivial, closedSig_noTVar, trivial⟩

/-- `retList` の読む位置の連言は、型引数 `Integer` で条件を満たす（署名の引数の位置が無いので位置の条件は空）。 -/
theorem retList_aligned (ι : SymbolModel) (η : ObservationEnvModel) :
    retList.ReadPredsAt (SubstWithSigsAligned (fun _ => none) ι η [.base .integer]) := by
  simp only [retList, retTy, Ty.ReadPredsAt, Pred.conjuncts, List.mem_singleton, forall_eq, true_and]
  refine ⟨?_, fun o _ => ?_⟩
  · rw [List.map_singleton, retPred_substTypeAt]
    exact ⟨trivial, closedSig_noTVar, trivial⟩
  · simp only [Pred.TVarArgsAligned, Term.TVarArgsAligned, Term.TVarArgsAlignedSlots]
    refine ⟨trivial, fun k i x hk _ => ?_, trivial⟩
    simp [polySig] at hk

/-- 具体の例: 結果の型が `retList` で引数の無い多相の関数 `g` を型引数 `Integer` で呼んだ結果は、範囲が成り立つなら、
外のどの記号の意味でも、署名ごと具体化した型 `List[Integer{v | v = g[Integer]()}]` の意味を持つ（最上位が篩の型でない
結果の型には `ScopeHoldsAt.nested_substWithSigs` を当てられない）。 -/
theorem nested_retList {L : LogicDefs} {ι : SymbolModel} {η : ObservationEnvModel} {A : ResultScope} {d : LogicDef}
    (hA : ScopeHoldsAt (fun _ => none) L ι η A) (hg : "g" ∈ A.allowed) (hd : L.lookup "g" = some d)
    (htp : d.tparams = 1) (hps : d.params = []) (hrs : d.argumentRefinements = []) (hret : d.ret = retList) :
    MathMeaning (fun _ => none) ι (ObservationEnvModel.ofArgs []) (retList.substWithSigs [.base .integer])
      (ι.apply (.defined "g") (Ty.typeArgSorts [.base .integer]) []) := by
  have h := ScopeHoldsAt.nested_substWithSigs_gen (ts := [.base .integer]) (os := []) ConsFieldsNoTVar.noCons
    ConsFieldsReadable.noCons hA hg hd (by simp [htp])
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; trivial)
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp [Ty.Ordinary, Ty.core])
    (by rw [hret]; exact retList_substWithSigs_allPredsNoTVar)
    (by rw [hret]; exact retList_aligned ι _)
    (by rw [hps]; exact ⟨rfl, fun i a o ha _ => by simp at ha⟩)
    (by rw [hrs]; intro p hp; cases hp)
  rwa [hret] at h

end TVarExample

end Benitoite.Release.Refinement
