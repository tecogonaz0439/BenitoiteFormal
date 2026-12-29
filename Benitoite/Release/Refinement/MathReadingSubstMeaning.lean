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
（`ConsFieldsReadable`）。構成子の欄の条件は、宣言の検査（構成子の判定は欄の型に値の kind だけの文脈で値の kind を
求める）から導ける（`ConsFieldsReadable.of_check`）。どれも型付けの規則・論理の導出・主な定理にはつないでいない。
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

/-! ## 構成子の表の読む位置の条件と、宣言の検査

構成子の欄の型は、宣言の検査（`Surface.CheckVariance.check` の構成子の判定 `Surface.CheckVariance.constructor`）が値の
kind だけの文脈（`List.replicate cd.ntys .value`）で kind を検査する（`Surface.CheckFormation.kindTy`）。その文脈では
型変数の kind が値なので、型変数の適用（`tapp`、型変数に型構成子の kind を求める）は判定を通らず、欄の型の読む位置に
`tapp` は無い。したがって `ConsFieldsReadable` は宣言の検査から導け、検査器に条件を足さない。 -/

mutual
  /-- 型変数の適用を持たない型（`Ty.NoTapp`）は、読む位置に型変数の適用を持たない。 -/
  theorem Ty.readPredsAt_of_noTapp : (a : Ty) → a.NoTapp → a.ReadPredsAt (fun _ _ => True)
    | .refined a _, h => ⟨Ty.readPredsAt_of_noTapp a h, fun _ _ => trivial⟩
    | .list a, h => Ty.readPredsAt_of_noTapp a h
    | .data _ as, h => Ty.readPredsAtList_of_noTapp as h
    | .tapp _ _, h => h
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.readPredsAtList_of_noTapp : (as : List Ty) → noTappTys as → Ty.ReadPredsAtList (fun _ _ => True) as
    | [], _ => trivial
    | a :: as, h => ⟨Ty.readPredsAt_of_noTapp a h.1, Ty.readPredsAtList_of_noTapp as h.2⟩
end

/-- 値の kind だけの文脈で値の kind を持つ型は、読む位置に型変数の適用を持たない。 -/
theorem Ty.readPredsAt_of_hasKind {P : Program} {n : Nat} {a : Ty}
    (h : a.HasKind P (List.replicate n .value) .value) : a.ReadPredsAt (fun _ _ => True) :=
  Ty.readPredsAt_of_noTapp a (Ty.HasKind.noTapp h)

mutual
  /-- 宣言の検査の kind の判定（値の kind だけの文脈）を通る型は、読む位置に型変数の適用を持たない。 -/
  theorem Ty.readPredsAt_of_kindTy {q : Surface.CheckFormation.Input} {P : Program} {n : Nat} :
      (a : Ty) → Surface.CheckFormation.kindTy q P (List.replicate n .value) a .value = true →
        a.ReadPredsAt (fun _ _ => True)
    | .refined a _, h => by
        simp only [Surface.CheckFormation.kindTy, Bool.and_eq_true] at h
        exact ⟨Ty.readPredsAt_of_kindTy a h.1, fun _ _ => trivial⟩
    | .list a, h => by
        simp only [Surface.CheckFormation.kindTy] at h
        exact Ty.readPredsAt_of_kindTy a h
    | .data _ as, h => by
        simp only [Surface.CheckFormation.kindTy, Bool.and_eq_true] at h
        exact Ty.readPredsAtList_of_kindTys as h.2
    | .tapp i as, h => by
        simp only [Surface.CheckFormation.kindTy, Bool.and_eq_true, decide_eq_true_eq] at h
        have h1 := h.1
        rw [List.getElem?_replicate] at h1
        split at h1 <;> cases h1
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.readPredsAtList_of_kindTys {q : Surface.CheckFormation.Input} {P : Program} {n : Nat} :
      (as : List Ty) → Surface.CheckFormation.kindTys q P (List.replicate n .value) as = true →
        Ty.ReadPredsAtList (fun _ _ => True) as
    | [], _ => trivial
    | a :: as, h => by
        simp only [Surface.CheckFormation.kindTys, Bool.and_eq_true] at h
        exact ⟨Ty.readPredsAt_of_kindTy a h.1, Ty.readPredsAtList_of_kindTys as h.2⟩
end

/-- 宣言の検査が通ったプログラムの構成子の表は `ConsFieldsReadable` を満たす（`ConsFieldsNoTVar.of_check` と同じ前提）。 -/
theorem ConsFieldsReadable.of_check {q : Surface.CheckFormation.Input} {P : Program} {dataNames : List DataName}
    {ctorNames : List ConName} (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (h : Surface.CheckVariance.check q P dataNames ctorNames = true) : ConsFieldsReadable P.cons := by
  intro c cd hcd f hf
  have hh := Bool.and_eq_true_iff.mp h
  obtain ⟨path, ht⟩ :=
    Surface.CheckVariance.constructors_sound (Bool.and_eq_true_iff.mp hh.2).1 c cd (hc c cd hcd) hcd
  have h2 := Bool.and_eq_true_iff.mp ht
  have h3 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h2.2 f hf)
  exact Ty.readPredsAt_of_kindTy f (Bool.and_eq_true_iff.mp h3.2).1

/-- 変性の妥当性（`Program.VarianceValid`、宣言の検査の健全性 `Surface.CheckVariance.check_sound` の結論）を持つ
プログラムの構成子の表は `ConsFieldsReadable` を満たす。 -/
theorem ConsFieldsReadable.of_varianceValid {P : Program} (hv : P.VarianceValid) : ConsFieldsReadable P.cons :=
  fun c cd hc f hf => Ty.readPredsAt_of_hasKind ((hv.2 c cd hc).2 f hf).2.1

/-- 署名に型引数を当てて代入した型の意味の同値を、宣言の検査から構成子の表の条件を得て当てる形。 -/
theorem MathMeaning.substWithSigs_iff_of_check {q : Surface.CheckFormation.Input} {P : Program}
    {dataNames : List DataName} {ctorNames : List ConName} (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (hv : Surface.CheckVariance.check q P dataNames ctorNames = true)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty} {o : Option Observation}
    (hGa : (a.substWithSigs ts).AllPredsNoTVar) (ha : a.ReadPredsAt (SubstWithSigsAligned P.cons ι η ts)) :
    MathMeaning P.cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning P.cons ι η (a.substWithSigs ts) o :=
  MathMeaning.substWithSigs_iff (ConsFieldsNoTVar.of_check hc hv) (ConsFieldsReadable.of_check hc hv) hGa ha

/-- `ScopeHoldsAt.nested_substWithSigs_gen` の、構成子の表の条件（`hcons`・`hread`）を宣言の検査から得る形。 -/
theorem ScopeHoldsAt.nested_substWithSigs_gen_of_check {q : Surface.CheckFormation.Input} {P : Program}
    {dataNames : List DataName} {ctorNames : List ConName} {L ι η A g d ts os}
    (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (hv : Surface.CheckVariance.check q P dataNames ctorNames = true)
    (hA : ScopeHoldsAt P.cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned P.cons ι (ObservationEnvModel.ofArgs os) ts))
    (ha : MathArgs P.cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning P.cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_gen (ConsFieldsNoTVar.of_check hc hv) (ConsFieldsReadable.of_check hc hv)
    hA hg hd hl hw ho hGr hret ha hr

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen` の、構成子の表の条件（`hcons`・`hread`）を宣言の検査から得る形。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_of_check {q : Surface.CheckFormation.Input} {P : Program}
    {dataNames : List DataName} {ctorNames : List ConName} {L ι η A g d ts os}
    (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (hv : Surface.CheckVariance.check q P dataNames ctorNames = true)
    (hA : ScopeHoldsAt P.cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned P.cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAt (SubstWithSigsAligned P.cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs P.cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hrc : ∀ p ∈ d.argumentRefinements, (p.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning P.cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_outer_gen (ConsFieldsNoTVar.of_check hc hv) (ConsFieldsReadable.of_check hc hv)
    hA hg hd hl hw ho hGr hret hps ha hrc hra hr

/-! ## 位置の条件の重なりを除いた形

`SubstWithSigsAligned` の前半（当てた連言が署名の型変数を持たないこと）は、当てる前の型（`a.substSigs 0 …`）の篩が
署名の型変数を持たなければ、読む位置の全ての連言で成り立つ。その条件と型引数の族の条件からは、当てて代入した型が族に
入ること（`hGa`）も出る。呼び手は当てる前の型の条件を一度だけ示し、位置の条件は後半だけを示せばよい。 -/

/-- 位置の条件の後半: 連言の基の型を代入した型（または当てて代入した型）の核の型の形を持つ観測を自己に置くと、型変数の
位置の引数がそろっている。 -/
def SubstWithSigsArgsAligned (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (ts : List Ty) (b : Ty) (q : Pred) : Prop :=
  ∀ o, (MathShape cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (b.subst ts []).norm.core o ∨
      MathShape cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (b.substWithSigs ts).norm.core o) →
    q.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts)) (η.withSelf o)

mutual
  /-- 署名を当てた型の篩が署名の型変数を持たなければ、読む位置の全ての連言に当てた連言も持たない。 -/
  theorem Ty.readPredsAt_substSigs {c : Nat} {es : List ErasedTy} {Q : Ty → Pred → Prop} :
      (a : Ty) → (a.substSigs c es).PredsNoTVar → a.ReadPredsAt Q →
        a.ReadPredsAt (fun b q => (q.substTypeAt c es).AllSigs SymbolSig.NoTVar ∧ Q b q)
    | .refined a p, hp, h => by
        rw [Ty.substSigs_refined] at hp
        refine ⟨Ty.readPredsAt_substSigs a hp.1 h.1, fun q hq => ⟨?_, h.2 q hq⟩⟩
        refine Pred.allSigs_conjuncts _ hp.2 _ ?_
        rw [Pred.mapsConjuncts_substTypeAt c es p]
        exact List.mem_map_of_mem hq
    | .list a, hp, h => Ty.readPredsAt_substSigs (c := c) (es := es) a hp h
    | .data _ as, hp, h => Ty.readPredsAtList_substSigs (c := c) (es := es) as hp h
    | .tapp _ _, _, h => h.elim
    | .base _, _, _ | .opaque _ _, _, _ | .fn _ _ _ _, _, _ | .tvar _, _, _ | .reference _, _, _ | .lazy _, _, _
    | .cont _ _ _, _, _ | .map _ _, _, _ | .set _, _, _ | .bytes, _, _ | .dict _ _, _, _ | .ctor _, _, _
    | .dependentFn _, _, _ | .external _ _, _, _ | .scoped _ _ _, _, _ | .pathBases, _, _ | .scopePattern _, _, _ =>
        trivial
  theorem Ty.readPredsAtList_substSigs {c : Nat} {es : List ErasedTy} {Q : Ty → Pred → Prop} :
      (as : List Ty) → Ty.PredsNoTVarList (Ty.mapPredsTys (Pred.substTypeAt c es) as) → Ty.ReadPredsAtList Q as →
        Ty.ReadPredsAtList (fun b q => (q.substTypeAt c es).AllSigs SymbolSig.NoTVar ∧ Q b q) as
    | [], _, _ => trivial
    | a :: as, hp, h => ⟨Ty.readPredsAt_substSigs a hp.1 h.1, Ty.readPredsAtList_substSigs as hp.2 h.2⟩
end

/-- `MathMeaning.substWithSigs_iff` の、族の条件と位置の条件の前半を、当てる前の型の篩の条件と型引数の族の条件から
得る形。 -/
theorem MathMeaning.substWithSigs_iff_of_preds {cons} (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty} {o : Option Observation}
    (hpa : (a.substSigs 0 (ts.map Ty.erase)).PredsNoTVar) (hts : ∀ t ∈ ts, t.AllPredsNoTVar)
    (ha : a.ReadPredsAt (SubstWithSigsArgsAligned cons ι η ts)) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning cons ι η (a.substWithSigs ts) o :=
  MathMeaning.substWithSigs_iff hcons hread
    (Ty.allPredsNoTVar_subst (Ty.allPredsNoTVar_of_predsNoTVar hpa) hts)
    (Ty.ReadPredsAt.mono (fun _ _ h => h) a (Ty.readPredsAt_substSigs a hpa ha))

/-- `ScopeHoldsAt.nested_substWithSigs_gen` の、構成子の表の条件を宣言の検査から得て、結果の型の族の条件と位置の条件の
前半を当てる前の結果の型の篩の条件から得る形。 -/
theorem ScopeHoldsAt.nested_substWithSigs_gen_of_preds {q : Surface.CheckFormation.Input} {P : Program}
    {dataNames : List DataName} {ctorNames : List ConName} {L ι η A g d ts os}
    (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (hv : Surface.CheckVariance.check q P dataNames ctorNames = true)
    (hA : ScopeHoldsAt P.cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) (hts : ∀ t ∈ ts, t.AllPredsNoTVar)
    (hpr : (d.ret.substSigs 0 (ts.map Ty.erase)).PredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsArgsAligned P.cons ι (ObservationEnvModel.ofArgs os) ts))
    (ha : MathArgs P.cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements,
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning P.cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  (MathMeaning.substWithSigs_iff_of_preds (ConsFieldsNoTVar.of_check hc hv) (ConsFieldsReadable.of_check hc hv)
    hpr hts hret).mp (ScopeHoldsAt.nested hA hg hd hl hw ho ha hr)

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

/-! ## 前提の要る例

`MathMeaning.substWithSigs_iff` と入れ子の呼出しの新しい形の前提のうち、位置の条件、当てて代入した型が族に入る条件、
構成子の表の条件 `ConsFieldsNoTVar` は、どれも外すと結論が偽になる。 -/

namespace AlignedExample

/-- 結果の型が `Integer{v | v = g[T](x)}`（`x` は値の無い位置）で引数の無い多相の関数 `g` の行。 -/
def noneRow : LogicDef :=
  { sig := { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }, tparams := 1,
    params := [], ret := .refined (.base .integer) nonePred, argumentRefinements := [], evalGuard := .truth,
    resultRefinement := nonePred, clauses := [], component := 0, measure := .metric (.integer 0), obligations := [] }

def noneTable : LogicDefs := [("g", noneRow)]

theorem noneRow_ret_subst (ts : List Ty) : noneRow.ret.subst ts [] = .refined (.base .integer) nonePred := by
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _ (by
    simp [noneRow, nonePred, argSig, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, varsInSlots, varsInSlot, Ty.NotContCore])]
  rfl

/-- 内の割当では、値の無い位置の引数は値を持たないので、`g` の適用はいつも 0 で、篩が成り立つ。 -/
theorem nonePred_inner (τs : List (Option «Sort»)) :
    nonePred.interpret (emptyStringModel.withTypeArgs τs)
      ((ObservationEnvModel.ofArgs []).withSelf (some (.integer 0))) = true := by
  simp [nonePred, argSig, emptyStringModel, SymbolModel.withTypeArgs, Pred.interpret, Term.interpret, symArgs,
    SortSlot.viewSort, ObservationEnvModel.withSelf, Pred.atomValue, integerAs, observeAs, SortSlot.resolve, Observation.alignTo, Observation.sort, SymbolModel.applyRef]

theorem noneTable_lookup : noneTable.lookup "g" = some noneRow := rfl

/-- 範囲 `g` は、記号の意味 `emptyStringModel` で成り立つ（`g` の値はいつも 0 で、内の割当の篩の読みも 0）。 -/
theorem noneTable_scope (η : ObservationEnvModel) :
    ScopeHoldsAt (fun _ => none) noneTable emptyStringModel η ⟨["g"], none, []⟩ := by
  refine ⟨fun f hf ts os d hd _ _ _ ha _ => ?_, fun fs m h => by cases h⟩
  simp only [List.mem_singleton] at hf
  subst hf
  rw [noneTable_lookup] at hd
  cases hd
  have hos : os = [] := by
    have h1 := ha.1
    simp only [noneRow, List.map_nil, List.length_nil] at h1
    exact List.eq_nil_of_length_eq_zero h1.symm
  subst hos
  rw [noneRow_ret_subst]
  change MathMeaning _ _ _ _ (some (.integer 0))
  refine .mk ?_ ?_
  · simp only [Ty.core_norm, Ty.core]
    exact .sorted rfl (by decide) (by decide) rfl
  · intro p hp
    simp [Ty.predicates_norm, Ty.refinementPredicates, nonePred, Pred.conjuncts] at hp
    subst hp
    exact nonePred_inner _

theorem noneRow_ret_substWithSigs :
    noneRow.ret.substWithSigs [.base .string] =
      .refined (.base .integer) (nonePred.substTypeAt 0 [Ty.erase (.base .string)]) := by
  rw [Ty.substWithSigs, List.map_singleton]
  simp only [noneRow, Ty.substSigs_refined]
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) _ _ (by
    simp [nonePred, argSig, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, varsInSlots, varsInSlot, Ty.NotContCore,
      Pred.substTypeAt, Pred.mapSigs, Term.mapSigs, Term.mapSigsSlots, Ty.substSigs, Ty.mapPreds])]
  simp [Ty.substSigs, Ty.mapPreds, Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates,
    Pred.conjuncts, Pred.ofConjuncts, nonePred, Pred.substTypeAt, Pred.mapSigs]

/-- 外の記号の意味 `emptyStringModel` では、`g` を型引数 `String` で呼んだ値 0 は、署名ごと具体化した結果の型
`Integer{v | v = g[String](x)}` の意味を持たない（値の無い位置を空の文字列で読むので、右辺は 1 になる）。 -/
theorem not_nested_outer :
    ¬ MathMeaning (fun _ => none) emptyStringModel (ObservationEnvModel.ofArgs []) (noneRow.ret.substWithSigs [.base .string])
      (emptyStringModel.apply (.defined "g") (Ty.typeArgSorts [.base .string]) []) := by
  rw [noneRow_ret_substWithSigs]
  intro h
  cases h with
  | mk _ hp =>
    have hv := hp (nonePred.substTypeAt 0 [Ty.erase (.base .string)])
      (by simp [Ty.predicates_norm, Ty.refinementPredicates, nonePred, Pred.substTypeAt, Pred.mapSigs, Pred.conjuncts])
    have he : Ty.erase (.base .string) = ErasedTy.sort .string := by simp [Ty.erase]
    have h0 : emptyStringModel.apply (.defined "g") (Ty.typeArgSorts [.base .string]) [] = some (.integer 0) := rfl
    rw [he, h0] at hv
    revert hv
    decide

/-- 当てて代入した結果の型は族に入る（当てた署名の結果と型引数の位置は固定の sort）。 -/
theorem noneRow_family : (noneRow.ret.substWithSigs [.base .string]).AllPredsNoTVar := by
  rw [noneRow_ret_substWithSigs]
  unfold Ty.AllPredsNoTVar
  have he : Ty.erase (.base .string) = ErasedTy.sort .string := by simp [Ty.erase]
  rw [he]
  simp only [Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Ty.core, Pred.conjuncts,
    List.nil_append, nonePred, Pred.substTypeAt, Pred.mapSigs, Pred.ofConjuncts, Term.mapSigs, Term.mapSigsSlots,
    Ty.PredsNoTVar, Pred.AllSigs, Term.AllSigs, Term.AllSigsSlots]
  refine ⟨trivial, trivial, ⟨fun i h => ?_, fun i h => ?_⟩, trivial⟩
  · simp [argSig, SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar] at h
  · simp [argSig, SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt,
      ErasedTy.reflectSlot, ErasedTy.shiftTypes] at h

/-- 位置の条件（`ScopeHoldsAt.nested_substWithSigs` の `hq`、`ScopeHoldsAt.nested_substWithSigs_gen` の
`SubstWithSigsAligned` の位置の条件）が無ければ、入れ子の呼出しの結論が偽になる。範囲は成り立ち、当てて代入した結果の
型は族に入るが、`g` を型引数 `String` で呼んだ値は、署名ごと具体化した結果の型の意味を持たない。 -/
theorem nested_fails_without_aligned :
    ScopeHoldsAt (fun _ => none) noneTable emptyStringModel (ObservationEnvModel.ofArgs []) ⟨["g"], none, []⟩ ∧
      (noneRow.ret.substWithSigs [.base .string]).AllPredsNoTVar ∧
      ¬ MathMeaning (fun _ => none) emptyStringModel (ObservationEnvModel.ofArgs [])
        (noneRow.ret.substWithSigs [.base .string])
        (emptyStringModel.apply (.defined "g") (Ty.typeArgSorts [.base .string]) []) :=
  ⟨noneTable_scope _, noneRow_family, not_nested_outer⟩

end AlignedExample

namespace TVarExample

/-- 欄 `retTy` を持つ構成子 `Wrap` の値 `Wrap(5)`。 -/
def wrapFive : Option Observation := some (.dataValue "Wrap" [some (.integer 5)])

theorem dataW_subst : (Ty.data "W" []).subst [.base .integer] [] = .data "W" [] := by
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) _ _ (by simp [Ty.WF, Ty.WFList])]
  simp [Ty.norm]

theorem dataW_substWithSigs : (Ty.data "W" []).substWithSigs [.base .integer] = .data "W" [] := by
  rw [Ty.substWithSigs]
  simp only [Ty.substSigs, Ty.mapPreds, Ty.mapPredsTys]
  exact dataW_subst

theorem retTy_subst_nil : retTy.subst [] [] = retTy := by
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) _ _ (by
    simp [retTy, polySig, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, varsInSlots, Ty.NotContCore])]
  simp [retTy, Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts]

theorem retCons_wrap : retCons "Wrap" = some ⟨"W", 0, [retTy]⟩ := rfl

/-- 欄の篩の読みを分ける: 型引数の sort の列の割当（整数）では `Wrap(5)` の欄 5 は `retTy` の篩を満たし、真偽値の割当では
満たさない。 -/
theorem retTy_meaning_integer (cons : ConName → Option ConDecl) (η : ObservationEnvModel) :
    MathMeaning cons ((model .boolean).withTypeArgs (Ty.typeArgSorts [.base .integer])) η retTy
      (some (.integer 5)) := by
  refine .mk ?_ ?_
  · simp only [retTy, Ty.core_norm, Ty.core]
    exact .sorted rfl (by decide) (by decide) rfl
  · intro p hp
    simp [retTy, Ty.predicates_norm, Ty.refinementPredicates, Pred.conjuncts] at hp
    subst hp
    simp [polySig, model, SymbolModel.withTypeArgs, Ty.typeArgSorts, Pred.interpret, Pred.atomValue, integerAs,
      observeAs, Term.interpret, SortSlot.resolve, Observation.alignTo, Observation.sort, SymbolModel.applyRef,
      ObservationEnvModel.withSelf, Ty.sort?]

theorem not_retTy_meaning_boolean (cons : ConName → Option ConDecl) (η : ObservationEnvModel) :
    ¬ MathMeaning cons (model .boolean) η retTy (some (.integer 5)) := by
  intro h
  cases h with
  | mk _ hp =>
    have hv := hp (.eq (.var 0) (.app (.defined "g") polySig []))
      (by simp [retTy, Ty.predicates_norm, Ty.refinementPredicates, Pred.conjuncts])
    simp [polySig, model, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, SortSlot.resolve,
      Observation.alignTo, Observation.sort, SymbolModel.applyRef, ObservationEnvModel.withSelf,
      Observation.default] at hv

/-- 構成子の表の条件 `ConsFieldsNoTVar` が無ければ、`MathMeaning.substWithSigs_iff` の同値が崩れる。欄の篩に署名の
型変数を残す表 `retCons` で、`data W` を型引数 `Integer` で具体化した型の値 `Wrap(5)` は、型引数の sort の列の割当では
意味を持ち、真偽値の割当を持つ外の記号の意味では持たない。ほかの前提（`ConsFieldsReadable`、当てて代入した型が族に
入ること、読む位置の条件）は満たす。 -/
theorem substWithSigs_iff_fails_without_consFields (η : ObservationEnvModel) :
    ConsFieldsReadable retCons ∧ ((Ty.data "W" []).substWithSigs [.base .integer]).AllPredsNoTVar ∧
      (Ty.data "W" []).ReadPredsAt (SubstWithSigsAligned retCons (model .boolean) η [.base .integer]) ∧
      ¬ (MathMeaning retCons ((model .boolean).withTypeArgs (Ty.typeArgSorts [.base .integer])) η
            ((Ty.data "W" []).subst [.base .integer] []) wrapFive ↔
          MathMeaning retCons (model .boolean) η ((Ty.data "W" []).substWithSigs [.base .integer]) wrapFive) := by
  refine ⟨?_, ?_, trivial, fun hiff => ?_⟩
  · intro c cd hc f hf
    simp only [retCons] at hc
    split at hc
    · cases hc
      simp only [List.mem_singleton] at hf
      subst hf
      exact ⟨trivial, fun _ _ => trivial⟩
    · cases hc
  · rw [dataW_substWithSigs]
    unfold Ty.AllPredsNoTVar
    simp [Ty.norm, Ty.PredsNoTVar, Ty.PredsNoTVarList]
  · rw [dataW_subst, dataW_substWithSigs] at hiff
    have hl : MathMeaning retCons ((model .boolean).withTypeArgs (Ty.typeArgSorts [.base .integer])) η
        (.data "W" []) wrapFive := by
      refine .mk ?_ (by simp [Ty.predicates_norm, Ty.refinementPredicates])
      simp only [Ty.core, Ty.norm, Ty.normTys, wrapFive]
      refine .data retCons_wrap rfl rfl (by
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        simp [retTy, polySig, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, varsInSlots, Ty.NotContCore]) ?_
      simp only [List.map_cons, List.map_nil, retTy_subst_nil]
      exact .cons (retTy_meaning_integer _ η) .nil
    have hr := hiff.mp hl
    cases hr with
    | mk hs _ =>
      simp only [Ty.core, Ty.norm, Ty.normTys, wrapFive] at hs
      cases hs with
      | unobserved h0 => simp [Ty.sort?] at h0
      | sorted h0 hd _ _ => simp [Ty.sort?] at h0; exact hd h0.symm
      | data hc _ _ _ hf =>
        rw [retCons_wrap] at hc
        cases hc
        simp only [List.map_cons, List.map_nil, retTy_subst_nil] at hf
        cases hf with
        | cons h _ => exact not_retTy_meaning_boolean _ η h

theorem tvar_subst_retTy : (Ty.tvar 0).subst [retTy] [] = retTy := by
  have h := retTy_subst_nil
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, typeEnvAt, Nat.not_lt_zero, ↓reduceIte,
    Nat.sub_zero, List.length_singleton, Nat.lt_one_iff, shiftTypes_zero] at h ⊢
  simp only [List.getElem?_cons_zero, Option.getD_some]
  rw [← h, Ty.norm_idem]

theorem tvar_substWithSigs_retTy : (Ty.tvar 0).substWithSigs [retTy] = retTy := by
  rw [Ty.substWithSigs]
  exact tvar_subst_retTy

/-- 当てて代入した型が族 `Ty.AllPredsNoTVar` に入る前提が無ければ、`MathMeaning.substWithSigs_iff` の同値が崩れる。
型変数 `T` を、篩に署名の型変数を持つ型 `retTy` で具体化すると、型引数の sort の列の割当（整数）では値 5 が意味を持ち、
真偽値の割当を持つ外の記号の意味では持たない。構成子の表の条件と読む位置の条件は満たす。 -/
theorem substWithSigs_iff_fails_without_family (η : ObservationEnvModel) :
    ¬ ((Ty.tvar 0).substWithSigs [retTy]).AllPredsNoTVar ∧
      (Ty.tvar 0).ReadPredsAt (SubstWithSigsAligned (fun _ => none) (model .boolean) η [retTy]) ∧
      ¬ (MathMeaning (fun _ => none) ((model .boolean).withTypeArgs (Ty.typeArgSorts [retTy])) η
            ((Ty.tvar 0).subst [retTy] []) (some (.integer 5)) ↔
          MathMeaning (fun _ => none) (model .boolean) η ((Ty.tvar 0).substWithSigs [retTy]) (some (.integer 5))) := by
  refine ⟨by rw [tvar_substWithSigs_retTy]; exact retTy_not_allPredsNoTVar, trivial, fun hiff => ?_⟩
  rw [tvar_subst_retTy, tvar_substWithSigs_retTy] at hiff
  have hs : Ty.typeArgSorts [retTy] = Ty.typeArgSorts [.base .integer] := rfl
  rw [hs] at hiff
  exact not_retTy_meaning_boolean _ η (hiff.mp (retTy_meaning_integer _ η))

end TVarExample

/-! ## 値の kind だけの型引数を持つ関数の署名の読む位置

定義の検査（`Surface.checkDefWith`）は、関数の依存列 `.dependentFn d.tel` に、型引数の kind の文脈
`TypeCtx.kinds d.tparams` で値の kind を求める（`Surface.CheckFormation.kindTy`）。型引数が全て値の kind なら、その
文脈は値の kind だけの文脈であり、仮引数と結果の型の読む位置に型変数の適用は無い。`@reflect` の関数は辞書の引数を
持たない（`FunDecl.reflectSignatureOk`）ので、依存列の仮引数は宣言の仮引数そのものである。 -/

/-- 値の kind だけの文脈で kind の判定を通る依存列（`signatureTel`）の仮引数と結果の型は、読む位置に型変数の適用を
持たない。 -/
theorem Ty.readPredsAt_of_signatureTel {q : Surface.CheckFormation.Input} {P : Program} {n : Nat} :
    (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) → ns.length = ps.length →
    Surface.CheckFormation.kindTy q P (List.replicate n .value) (.dependentFn (signatureTel ns ps r e)) .value = true →
      (∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True)) ∧ r.ReadPredsAt (fun _ _ => True)
  | _ :: ns, a :: ps, r, e, hl, h => by
      simp only [signatureTel, Surface.CheckFormation.kindTy, Surface.CheckFormation.kindTel, Bool.and_eq_true] at h
      have ih := Ty.readPredsAt_of_signatureTel ns ps r e (by simpa using hl)
        (by simp only [Surface.CheckFormation.kindTy]; exact h.2)
      refine ⟨fun b hb => ?_, ih.2⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Ty.readPredsAt_of_kindTy _ h.1
      · exact ih.1 b hb
  | [], [], r, e, _, h => by
      simp only [signatureTel, Surface.CheckFormation.kindTy, Surface.CheckFormation.kindTel, Bool.and_eq_true] at h
      exact ⟨fun b hb => (by cases hb), Ty.readPredsAt_of_kindTy r h.1⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-- 型引数が全て値の kind で辞書の引数を持たない表層の関数の宣言は、定義の検査の kind の判定を通るなら、仮引数と
結果の型の読む位置に型変数の適用を持たない。 -/
theorem funDecl_readPredsAt_of_kindTy {q : Surface.CheckFormation.Input} {P : Program} {d : Surface.FunDecl}
    (hd : d.dictParams = []) (hn : d.names.length = d.params.length)
    (hv : TypeCtx.kinds d.tparams = List.replicate d.tparams.length .value)
    (hk : Surface.CheckFormation.kindTy q P (TypeCtx.kinds d.tparams) (.dependentFn d.tel) .value = true) :
    (∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) ∧ d.ret.ReadPredsAt (fun _ _ => True) := by
  have htel : d.tel = signatureTel d.names d.params d.ret d.eff := by
    simp [Surface.FunDecl.tel, Surface.FunDecl.coreNames, Surface.FunDecl.coreParams, Surface.FunDecl.dictTys,
      Surface.internalNames, hd]
  rw [htel, hv] at hk
  exact Ty.readPredsAt_of_signatureTel d.names d.params d.ret d.eff hn hk

/-! ## 引数の篩の署名の番号と、引数の篩の前提の要る例

`ScopeHoldsAt.nested_substWithSigs_outer_gen` の引数の篩の前提 `hrc`（当てた引数の篩が署名の型変数を持たない）は、
引数の篩の署名の型変数の番号が行の型引数の数より小さければ、閉じた型引数で自ずと成り立つ（`hl`・`hw` から）。
番号が型引数の数以上の型変数を参照する署名を置くと、当てた後も型変数が残り、外の割当で読む引数の篩と内の割当で読む
引数の篩が違う値になる。そのとき `hrc` を外すと結論が偽になる。`hra`（型変数の位置の引数がそろう）も、値の無い位置で
同じく要る。 -/

mutual
  theorem Term.allSigs_mono {P Q : SymbolSig → Prop} (hPQ : ∀ s, P s → Q s) :
      (t : Term) → t.AllSigs P → t.AllSigs Q
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
    | .listValue xs, h => Term.allSigsSlots_mono hPQ xs h
    | .mapValue ks vs, h => ⟨Term.allSigsSlots_mono hPQ ks h.1, Term.allSigsSlots_mono hPQ vs h.2⟩
    | .setValue xs, h => Term.allSigsSlots_mono hPQ xs h
    | .dataValue _ xs, h => Term.allSigsSlots_mono hPQ xs h
    | .field _ a, h => Term.allSigs_mono hPQ a h
    | .measure _ a, h => Term.allSigs_mono hPQ a h
    | .add a b, h => ⟨Term.allSigs_mono hPQ a h.1, Term.allSigs_mono hPQ b h.2⟩
    | .neg a, h => Term.allSigs_mono hPQ a h
    | .scale _ a, h => Term.allSigs_mono hPQ a h
    | .app _ _ xs, h => ⟨hPQ _ h.1, Term.allSigsSlots_mono hPQ xs h.2⟩
  theorem Term.allSigsSlots_mono {P Q : SymbolSig → Prop} (hPQ : ∀ s, P s → Q s) :
      (xs : List (Option Term)) → Term.AllSigsSlots P xs → Term.AllSigsSlots Q xs
    | [], _ => trivial
    | none :: xs, h => Term.allSigsSlots_mono hPQ xs h
    | some t :: xs, h => ⟨Term.allSigs_mono hPQ t h.1, Term.allSigsSlots_mono hPQ xs h.2⟩
end

theorem Pred.allSigs_mono {P Q : SymbolSig → Prop} (hPQ : ∀ s, P s → Q s) : (p : Pred) → p.AllSigs P → p.AllSigs Q
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h =>
      ⟨Term.allSigs_mono hPQ a h.1, Term.allSigs_mono hPQ b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => Term.allSigs_mono hPQ a h
  | .and p q, h | .or p q, h => ⟨Pred.allSigs_mono hPQ p h.1, Pred.allSigs_mono hPQ q h.2⟩
  | .not p, h => Pred.allSigs_mono hPQ p h

/-- 型変数を持たない文脈で整形式の型を消した型の sort の位置は、型変数でない。 -/
theorem Ty.erase_reflectSlot_ne_tvar {nr nv : Nat} : (t : Ty) → t.WF nr 0 nv → ∀ j, t.erase.reflectSlot ≠ .tvar j
  | .refined a _, h, j => by
      simp only [Ty.erase]
      exact Ty.erase_reflectSlot_ne_tvar a h.1 j
  | .tvar i, h, _ => absurd h (Nat.not_lt_zero i)
  | .base b, _, j => by cases b <;> simp [Ty.erase, ErasedTy.reflectSlot]
  | .opaque _ _, _, j | .data _ _, _, j | .list _, _, j | .fn _ _ _ _, _, j | .reference _, _, j | .lazy _, _, j
  | .cont _ _ _, _, j | .map _ _, _, j | .set _, _, j | .bytes, _, j | .dict _ _, _, j | .tapp _ _, _, j
  | .ctor _, _, j | .dependentFn _, _, j | .external _ _, _, j | .scoped _ _ _, _, j | .pathBases, _, j
  | .scopePattern _, _, j => by simp [Ty.erase, ErasedTy.reflectSlot]

/-- 署名の型変数の番号が型引数の数より小さい述語に、閉じた型引数を当てると、署名の型変数が残らない。 -/
theorem Pred.allSigs_noTVar_substTypeAt {ts : List Ty} (hw : ∀ t ∈ ts, t.WF 0 0 0) {p : Pred}
    (h : p.AllSigs (SymbolSig.TVarsBelow ts.length)) :
    (p.substTypeAt 0 (ts.map Ty.erase)).AllSigs SymbolSig.NoTVar := by
  have hts : ∀ e ∈ ts.map Ty.erase, ∀ j, e.reflectSlot ≠ .tvar j := by
    intro e he j
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact Ty.erase_reflectSlot_ne_tvar t (hw t ht) j
  simp only [Pred.substTypeAt]
  apply Pred.allSigs_mapSigs
  exact Pred.allSigs_mono (fun s hs => SymbolSig.noTVar_substTypeAt hts (by rw [List.length_map]; exact hs)) p h

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen` の `hrc` を、引数の篩の署名の型変数の番号が行の型引数の数より小さい
ことから得る形。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_of_below {cons L ι η A g d ts os} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hb : ∀ p ∈ d.argumentRefinements, p.AllSigs (SymbolSig.TVarsBelow d.tparams))
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_outer_gen hcons hread hA hg hd hl hw ho hGr hret hps ha
    (fun p hp => Pred.allSigs_noTVar_substTypeAt hw (by rw [hl]; exact hb p hp)) hra hr

namespace ArgRefinementExample

/-- 結果の篩 `v = 1`（署名を持たない）。 -/
def onePred : Pred := .eq (.var 0) (.integer 1)

/-- 型引数が一つ、仮引数が無く、結果の型が `Integer{v | v = 1}` で、引数の篩が `p` の行。 -/
def rowWith (p : Pred) : LogicDef :=
  { sig := { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }, tparams := 1,
    params := [], ret := .refined (.base .integer) onePred, argumentRefinements := [p], evalGuard := .truth,
    resultRefinement := onePred, clauses := [], component := 0, measure := .metric (.integer 0), obligations := [] }

def tableWith (p : Pred) : LogicDefs := [("g", rowWith p)]

theorem ret_subst {p : Pred} (ts : List Ty) : (rowWith p).ret.subst ts [] = .refined (.base .integer) onePred := by
  rw [Ty.subst, Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _ (by
    simp [rowWith, onePred, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, Ty.NotContCore])]
  rfl

theorem ret_substWithSigs {p : Pred} (ts : List Ty) : (rowWith p).ret.substWithSigs ts = .refined (.base .integer) onePred := by
  rw [Ty.substWithSigs]
  simp only [rowWith, Ty.substSigs_refined]
  have h1 : onePred.substTypeAt 0 (ts.map Ty.erase) = onePred := rfl
  have h2 : (Ty.base .integer).substSigs 0 (ts.map Ty.erase) = .base .integer := rfl
  rw [h1, h2]
  exact ret_subst (p := p) ts

theorem ret_family {p : Pred} (ts : List Ty) : ((rowWith p).ret.substWithSigs ts).AllPredsNoTVar := by
  rw [ret_substWithSigs]
  unfold Ty.AllPredsNoTVar
  simp [Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Ty.core, Pred.conjuncts,
    Pred.ofConjuncts, onePred, Ty.PredsNoTVar, Pred.AllSigs, Term.AllSigs]

theorem ret_aligned {p : Pred} (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (ts : List Ty) :
    (rowWith p).ret.ReadPredsAt (SubstWithSigsAligned cons ι η ts) := by
  simp only [rowWith, Ty.ReadPredsAt, onePred, Pred.conjuncts, List.mem_singleton, forall_eq, true_and]
  exact ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩

/-- 引数の篩が内の割当でいつも偽なら、`g` の範囲は、どの値を返す記号の意味でも成り立つ。 -/
theorem scope_of_inner_false {ι : SymbolModel} {p : Pred}
    (hp : ∀ ts : List Ty, ts.length = 1 →
      p.interpret (ι.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs []) = false)
    (η : ObservationEnvModel) : ScopeHoldsAt (fun _ => none) (tableWith p) ι η ⟨["g"], none, []⟩ := by
  refine ⟨fun f hf ts os d hd hl _ _ ha hr => ?_, fun fs m h => by cases h⟩
  simp only [List.mem_singleton] at hf
  subst hf
  have hd' : (tableWith p).lookup "g" = some (rowWith p) := rfl
  rw [hd'] at hd
  cases hd
  have hos : os = [] := by
    have h1 := ha.1
    simp only [rowWith, List.map_nil, List.length_nil] at h1
    exact List.eq_nil_of_length_eq_zero h1.symm
  subst hos
  have h := hr p (by simp [rowWith])
  rw [hp ts hl] at h
  cases h

/-- 結果の型 `Integer{v | v = 1}` は、値 0 を意味に持たない。 -/
theorem not_meaning_zero {p : Pred} (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (ts : List Ty) :
    ¬ MathMeaning cons ι η ((rowWith p).ret.substWithSigs ts) (some (.integer 0)) := by
  rw [ret_substWithSigs]
  intro h
  cases h with
  | mk _ hp =>
    have hv := hp onePred (by simp [Ty.predicates_norm, Ty.refinementPredicates, onePred, Pred.conjuncts])
    revert hv
    simp [onePred, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
      Observation.sort]

/-! ### `hrc`: 番号が型引数の数以上の型変数を参照する署名 -/

/-- 型引数の位置が型変数 1（行の型引数の数 1 以上の番号）で、引数の無い適用の署名。 -/
def highSig : SymbolSig := { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [.tvar 1] }

/-- 引数の篩 `h[T₁]() = 1`。 -/
def highPred : Pred := .eq (.app (.defined "h") highSig []) (.integer 1)

/-- 型引数の列が `[Boolean]` の適用だけが 1 で、ほかは 0 の記号の意味。型変数の割当は全て `Boolean`。 -/
def boolModel : SymbolModel :=
  ⟨fun _ τs _ => if τs = [some .boolean] then some (.integer 1) else some (.integer 0), fun _ => some .boolean⟩

/-- 内の割当（型引数の列の長さが 1）では、型変数 1 の割当が無いので、引数の篩は偽になる。 -/
theorem highPred_inner (ts : List Ty) (hl : ts.length = 1) :
    highPred.interpret (boolModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs []) = false := by
  match ts, hl with
  | [t], _ =>
    simp [highPred, highSig, boolModel, SymbolModel.withTypeArgs, Ty.typeArgSorts, Pred.interpret, Pred.atomValue,
      integerAs, observeAs, Term.interpret, SymbolModel.applyRef, SymbolSig.resolvedTypeArgs, SortSlot.resolve,
      Observation.alignTo, Observation.sort]

/-- 外の記号の意味で読む当てた引数の篩は真（当てた署名の型引数の位置は型変数 0 になり、割当は `Boolean`）。 -/
theorem highPred_outer :
    (highPred.substTypeAt 0 ([Ty.base .integer].map Ty.erase)).interpret boolModel (ObservationEnvModel.ofArgs []) =
      true := by
  simp [highPred, highSig, boolModel, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs, Term.mapSigsSlots,
    SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt, ErasedTy.reflectSlot,
    SymbolSig.substResultDataAt, Ty.erase, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
    SymbolModel.applyRef, SymbolSig.resolvedTypeArgs, SortSlot.resolve, Observation.alignTo, Observation.sort]

/-- 当てた引数の篩の署名には型変数が残る（`hrc` が偽）。 -/
theorem highPred_not_closed :
    ¬ (highPred.substTypeAt 0 ([Ty.base .integer].map Ty.erase)).AllSigs SymbolSig.NoTVar := by
  intro h
  simp only [highPred, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs, Term.mapSigsSlots, Pred.AllSigs,
    Term.AllSigs] at h
  exact h.1.1.2 0 (by
    simp [highSig, SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt, Ty.erase,
      ErasedTy.reflectSlot])

/-- 引数の篩の型変数の位置の引数の条件（`hra`）は成り立つ（署名に引数の位置が無い）。 -/
theorem highPred_aligned (ι : SymbolModel) (η : ObservationEnvModel) (ts : List Ty) :
    highPred.TVarArgsAligned 0 (ts.map Ty.erase) ι η := by
  simp only [highPred, Pred.TVarArgsAligned, Term.TVarArgsAligned, Term.TVarArgsAlignedSlots]
  refine ⟨⟨fun k i x hk _ => ?_, trivial⟩, trivial⟩
  simp [highSig] at hk

/-- `g` を型引数 `Integer` で呼んだ値は 0。 -/
theorem boolModel_g : boolModel.apply (.defined "g") (Ty.typeArgSorts [.base .integer]) [] = some (.integer 0) := by
  simp [boolModel, Ty.typeArgSorts, Ty.sort?]

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen` の `hrc` が無ければ結論が偽になる。範囲は成り立ち、`hrc` のほかの
前提（結果の型の族と位置の条件、仮引数の前提（仮引数は無い）、`hra`、外の記号の意味で読む当てた引数の篩）は満たし、
`hrc` だけが偽で、`g` を型引数 `Integer` で呼んだ値 0 は結果の型 `Integer{v | v = 1}` の意味を持たない。 -/
theorem outer_fails_without_closed :
    ScopeHoldsAt (fun _ => none) (tableWith highPred) boolModel (ObservationEnvModel.ofArgs []) ⟨["g"], none, []⟩ ∧
      ((rowWith highPred).ret.substWithSigs [.base .integer]).AllPredsNoTVar ∧
      (rowWith highPred).ret.ReadPredsAt
        (SubstWithSigsAligned (fun _ => none) boolModel (ObservationEnvModel.ofArgs []) [.base .integer]) ∧
      MathArgs (fun _ => none) boolModel ((rowWith highPred).params.map (Ty.substWithSigs [.base .integer])) [] ∧
      (∀ p ∈ (rowWith highPred).argumentRefinements, p.TVarArgsAligned 0 ([Ty.base .integer].map Ty.erase)
        (boolModel.withTypeArgs (Ty.typeArgSorts [.base .integer])) (ObservationEnvModel.ofArgs [])) ∧
      (∀ p ∈ (rowWith highPred).argumentRefinements,
        (p.substTypeAt 0 ([Ty.base .integer].map Ty.erase)).interpret boolModel (ObservationEnvModel.ofArgs []) = true) ∧
      ¬ (∀ p ∈ (rowWith highPred).argumentRefinements,
        (p.substTypeAt 0 ([Ty.base .integer].map Ty.erase)).AllSigs SymbolSig.NoTVar) ∧
      ¬ MathMeaning (fun _ => none) boolModel (ObservationEnvModel.ofArgs [])
        ((rowWith highPred).ret.substWithSigs [.base .integer])
        (boolModel.apply (.defined "g") (Ty.typeArgSorts [.base .integer]) []) := by
  refine ⟨scope_of_inner_false highPred_inner _, ret_family _, ret_aligned _ _ _ _,
    ⟨rfl, fun i a o ha _ => by simp [rowWith] at ha⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [rowWith, List.mem_singleton] at hp; subst hp; exact highPred_aligned _ _ _
  · intro p hp; simp only [rowWith, List.mem_singleton] at hp; subst hp; exact highPred_outer
  · intro h; exact highPred_not_closed (h highPred (by simp [rowWith]))
  · rw [boolModel_g]; exact not_meaning_zero _ _ _ _

/-- 反例の行は、引数の篩の署名が行の型引数の数（1）以上の番号の型変数を参照する（`ScopeHoldsAt.nested_substWithSigs_outer_gen_of_below`
の前提 `hb` を満たさない）。 -/
theorem highPred_not_below : ¬ highPred.AllSigs (SymbolSig.TVarsBelow (rowWith highPred).tparams) := by
  intro h
  simp only [highPred, Pred.AllSigs, Term.AllSigs] at h
  have := h.1.1.2 (.tvar 1) (by simp [highSig]) 1 rfl
  simp [rowWith] at this

/-! ### `hra`: 値の無い型変数の位置 -/

/-- 引数の篩 `h[T](x) = 1`（`x` は値の無い位置、引数の位置は型変数 0）。 -/
def nonePred : Pred := .eq (.app (.defined "h") AlignedExample.argSig [none]) (.integer 1)

/-- 内の割当では値の無い位置は値を持たないので、`h` の値は 0 で、引数の篩は偽になる。 -/
theorem nonePred_inner (ts : List Ty) (_ : ts.length = 1) :
    nonePred.interpret (AlignedExample.emptyStringModel.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs []) = false := by
  simp [nonePred, AlignedExample.argSig, AlignedExample.emptyStringModel, SymbolModel.withTypeArgs, Pred.interpret, Pred.atomValue,
    integerAs, observeAs, Term.interpret, SymbolModel.applyRef, symArgs, SortSlot.viewSort, Observation.alignTo,
    Observation.sort, SortSlot.resolve]

/-- 外の記号の意味で読む当てた引数の篩は真（当てた署名の引数の位置は `String` で、値の無い位置を空の文字列で読む）。 -/
theorem nonePred_outer :
    (nonePred.substTypeAt 0 ([Ty.base .string].map Ty.erase)).interpret AlignedExample.emptyStringModel
      (ObservationEnvModel.ofArgs []) = true := by
  simp [nonePred, AlignedExample.argSig, AlignedExample.emptyStringModel, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs,
    Term.mapSigsSlots, SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt,
    ErasedTy.reflectSlot, SymbolSig.substResultDataAt, Ty.erase, ErasedTy.shiftTypes, Pred.interpret,
    Pred.atomValue, integerAs, observeAs, Term.interpret, SymbolModel.applyRef, symArgs, SortSlot.viewSort,
    Observation.alignTo, Observation.sort, SortSlot.resolve]

/-- 当てた引数の篩の署名は型変数を持たない（`hrc` は成り立つ）。 -/
theorem nonePred_closed :
    (nonePred.substTypeAt 0 ([Ty.base .string].map Ty.erase)).AllSigs SymbolSig.NoTVar := by
  simp only [nonePred, Pred.substTypeAt, Pred.mapSigs, Term.mapSigs, Term.mapSigsSlots, Pred.AllSigs, Term.AllSigs,
    Term.AllSigsSlots]
  refine ⟨⟨⟨fun i h => ?_, fun i h => ?_⟩, trivial⟩, trivial⟩
  · simp [AlignedExample.argSig, SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar] at h
  · simp [AlignedExample.argSig, SymbolSig.substTypeAt, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt,
      ErasedTy.reflectSlot, ErasedTy.shiftTypes, Ty.erase] at h

theorem emptyStringModel_g :
    AlignedExample.emptyStringModel.apply (.defined "g") (Ty.typeArgSorts [.base .string]) [] = some (.integer 0) :=
  rfl

/-- `ScopeHoldsAt.nested_substWithSigs_outer_gen` の `hra` が無ければ結論が偽になる。範囲は成り立ち、`hra` のほかの
前提（`hrc` を含む）は満たし、`g` を型引数 `String` で呼んだ値 0 は結果の型 `Integer{v | v = 1}` の意味を持たない。 -/
theorem outer_fails_without_aligned :
    ScopeHoldsAt (fun _ => none) (tableWith nonePred) AlignedExample.emptyStringModel (ObservationEnvModel.ofArgs [])
        ⟨["g"], none, []⟩ ∧
      ((rowWith nonePred).ret.substWithSigs [.base .string]).AllPredsNoTVar ∧
      (rowWith nonePred).ret.ReadPredsAt (SubstWithSigsAligned (fun _ => none) AlignedExample.emptyStringModel
        (ObservationEnvModel.ofArgs []) [.base .string]) ∧
      MathArgs (fun _ => none) AlignedExample.emptyStringModel
        ((rowWith nonePred).params.map (Ty.substWithSigs [.base .string])) [] ∧
      (∀ p ∈ (rowWith nonePred).argumentRefinements,
        (p.substTypeAt 0 ([Ty.base .string].map Ty.erase)).AllSigs SymbolSig.NoTVar) ∧
      (∀ p ∈ (rowWith nonePred).argumentRefinements,
        (p.substTypeAt 0 ([Ty.base .string].map Ty.erase)).interpret AlignedExample.emptyStringModel
          (ObservationEnvModel.ofArgs []) = true) ∧
      ¬ MathMeaning (fun _ => none) AlignedExample.emptyStringModel (ObservationEnvModel.ofArgs [])
        ((rowWith nonePred).ret.substWithSigs [.base .string])
        (AlignedExample.emptyStringModel.apply (.defined "g") (Ty.typeArgSorts [.base .string]) []) := by
  refine ⟨scope_of_inner_false nonePred_inner _, ret_family _, ret_aligned _ _ _ _,
    ⟨rfl, fun i a o ha _ => by simp [rowWith] at ha⟩, ?_, ?_, ?_⟩
  · intro p hp; simp only [rowWith, List.mem_singleton] at hp; subst hp; exact nonePred_closed
  · intro p hp; simp only [rowWith, List.mem_singleton] at hp; subst hp; exact nonePred_outer
  · rw [emptyStringModel_g]; exact not_meaning_zero _ _ _ _

end ArgRefinementExample


end Benitoite.Release.Refinement
