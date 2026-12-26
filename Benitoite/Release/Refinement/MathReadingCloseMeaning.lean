import Benitoite.Release.Refinement.MathReadingCallWitness

/-!
# 型引数の篩を深く消すと数学の意味は弱まる

読む位置の呼出しの前提 `LogicDefs.CallArgsPre` の型引数の列の候補は、呼出しの型引数の篩を深く消した列
（`Ty.closeRefinements`）である。ここでは、型引数を代入した型の数学の意味が、篩を深く消した型引数を代入した型の
意味を与えることを示す（`MathMeaning.closeTypeArgs`、引数の列の版 `MathArgs.closeTypeArgs`）。

`MathReadingSubstMeaning.lean` の `SubstRel` と同じ形の対応 `WeakRel` を置く。`SubstRel` は二つの型の意味の同値を
与えるが、篩を消すと意味は一方向にしか移らないので、篩の連言の対応を一方向（`PredSim`）だけにした一段の対応
`WeakSim` を使う。

- `WeakRel` は、同じ型（`refl`）、正規形（`norm`）、篩を深く消した型（`close`）、同じ元の型 `a` を像の対応する二つの
  代入の環境で生の代入をした組（`bind`）からなる。
- `WeakRel` の二つの型は一段の対応を持つ（`WeakRel.sim`）。篩を深く消した型の核の型の形は元の型と同じ sort を持ち、
  data の型引数とリストの要素はまた篩を深く消した型である（`WeakSim.close`）。
- 数学の意味は `WeakRel` の右の型へ移る（`MathMeaning.of_weakRel`）。`MathMeaning` の導出に沿った相互の再帰である。

読む位置に型変数の適用（`Ty.tapp`）がある型は扱わない（`Ty.ReadPredsAt`）。構成子の欄にも同じ条件を置く
（`ConsFieldsReadable`）。
-/

namespace Benitoite.Release.Refinement

/-- 型を弱める対応: 同じ型、正規形、篩を深く消した型、元の型 `a` を像の対応する二つの代入の環境で生の代入をした組。 -/
inductive WeakRel (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) : Ty → Ty → Prop where
  | refl {X} : WeakRel cons ι η X X
  | norm {X Y} : WeakRel cons ι η X Y → WeakRel cons ι η X.norm Y.norm
  | close {X} : WeakRel cons ι η X (Ty.closeRefinements X)
  | bind {a : Ty} {θ₁ θ₂ : SubstEnv} :
      θ₁.values = (fun i => some (.var i)) → θ₂.values = (fun i => some (.var i)) → θ₁.ranges = θ₂.ranges →
      (∀ i, WeakRel cons ι η (θ₁.types i) (θ₂.types i)) → a.ReadPredsAt (fun _ _ => True) →
      WeakRel cons ι η (a.rawBind θ₁) (a.rawBind θ₂)
  /-- 型変数へは、どの型からも弱められる（型変数の核の型は観測を持たず、篩も持たない）。 -/
  | tvar {X i} : WeakRel cons ι η X (.tvar i)

/-- 弱める対応の一段: 正規形の核の型の形の対応（右の核の型が観測を持たなければ形を問わない）と、篩の連言の一方向の
対応。 -/
def WeakSim (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (X Y : Ty) : Prop :=
  (ShapeSim cons (WeakRel cons ι η) X.norm.core Y.norm.core ∨ Y.norm.core.sort? = none) ∧ PredSim cons ι η X Y

theorem WeakSim.refl {cons ι η} (X : Ty) : WeakSim cons ι η X X :=
  ⟨.inl ⟨rfl, fun A hA => ⟨A, hA, .refl⟩, fun _ As hA => ⟨As, hA, rfl, fun _ _ _ _ _ => .refl⟩⟩,
    fun _ _ hp => hp⟩

theorem WeakSim.norm {cons ι η X Y} (h : WeakSim cons ι η X Y) : WeakSim cons ι η X.norm Y.norm := by
  refine ⟨by simpa only [Ty.norm_idem] using h.1, fun o hs hp => ?_⟩
  rw [Ty.norm_idem] at hs
  rw [Ty.predicates_norm] at hp ⊢
  exact h.2 o hs hp

theorem typeEnvAt_types_weakRel {cons ι η} {As Bs : List Ty} (hlen : As.length = Bs.length)
    (hab : ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B → WeakRel cons ι η A B) (i : Nat) :
    WeakRel cons ι η ((typeEnvAt 0 As []).types i) ((typeEnvAt 0 Bs []).types i) := by
  simp only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero, ← hlen]
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    exact hab i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))
  · exact .refl

theorem Ty.norm_core_refined' (X : Ty) (q : Pred) : (Ty.refined X q).norm.core = X.norm.core := by
  simp only [Ty.norm, Ty.core_refineNorm]

/-- `bind` の組の一段の対応（元の型 `a` の構造の帰納法）。 -/
theorem WeakSim.ofBind {cons ι η} (hread : ConsFieldsReadable cons) {θ₁ θ₂ : SubstEnv}
    (hv₁ : θ₁.values = (fun i => some (.var i))) (hv₂ : θ₂.values = (fun i => some (.var i)))
    (hr : θ₁.ranges = θ₂.ranges) (hθ : ∀ i, WeakRel cons ι η (θ₁.types i) (θ₂.types i))
    (ih : ∀ i, WeakSim cons ι η (θ₁.types i) (θ₂.types i)) :
    (a : Ty) → a.ReadPredsAt (fun _ _ => True) → WeakSim cons ι η (a.rawBind θ₁) (a.rawBind θ₂)
  | .tvar i, _ => by simpa only [Ty.rawBind] using ih i
  | .tapp _ _, h => h.elim
  | .refined b p, h => by
    have ihb := WeakSim.ofBind hread hv₁ hv₂ hr hθ ih b h.1
    simp only [Ty.rawBind, hv₁, hv₂, upValues_id, predBind_id]
    refine ⟨by rw [Ty.norm_core_refined', Ty.norm_core_refined']; exact ihb.1, fun o hs hp => ?_⟩
    rw [Ty.norm_core_refined'] at hs
    simp only [Ty.refinementPredicates, List.mem_append] at hp ⊢
    intro r hr'
    rcases hr' with hr' | hr'
    · exact ihb.2 o hs (fun q hq => hp q (.inl hq)) r hr'
    · exact hp r (.inr hr')
  | .list b, h => by
    simp only [Ty.rawBind]
    refine ⟨.inl ⟨rfl, fun A hA => ?_, fun d As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core, Ty.list.injEq] at hA
      subst hA
      exact ⟨_, by simp only [Ty.norm, Ty.core], .norm (.bind hv₁ hv₂ hr hθ h)⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp [Ty.refinementPredicates] at hp
  | .data d as, h => by
    simp only [Ty.rawBind]
    refine ⟨.inl ⟨rfl, fun A hA => ?_, fun d' As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp only [Ty.norm, Ty.core, Ty.data.injEq] at hA
      obtain ⟨rfl, rfl⟩ := hA
      refine ⟨Ty.normTys (rawBindTys θ₂ as), by simp only [Ty.norm, Ty.core], ?_, fun c cd hc f hf => ?_⟩
      · simp [Ty.normTys_eq_map, rawBindTys_eq_map]
      · rw [Ty.subst_eq_rawBind_norm, Ty.subst_eq_rawBind_norm]
        refine .norm (.bind rfl rfl rfl ?_ (hread c cd hc f hf))
        apply typeEnvAt_types_weakRel (by simp [Ty.normTys_eq_map, rawBindTys_eq_map])
        intro i A B hA hB
        simp only [Ty.normTys_eq_map, rawBindTys_eq_map, List.map_map, List.getElem?_map,
          Option.map_eq_some_iff] at hA hB
        obtain ⟨a, ha, rfl⟩ := hA
        obtain ⟨a', ha', rfl⟩ := hB
        rw [ha] at ha'
        cases ha'
        have hra := (Ty.readPredsAtList_iff as).mp h a (List.mem_of_getElem? ha)
        exact .norm (.bind hv₁ hv₂ hr hθ hra)
    · simp [Ty.refinementPredicates] at hp
  | .base b, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
  | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
  | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => by
    refine ⟨.inl (ShapeSim.of_sort ?_ ?_ ?_), fun o _ _ p hp => ?_⟩ <;>
      first
      | (rw [Ty.sort?_norm_core, Ty.sort?_norm_core]; simp [Ty.rawBind, Ty.sort?, hr])
      | (rw [Ty.sort?_norm_core]; (try cases b) <;> simp [Ty.rawBind, Ty.sort?])
      | (simp [Ty.rawBind, Ty.refinementPredicates] at hp)

/-- 篩を深く消した型への一段の対応（元の型の構造の帰納法）。 -/
theorem WeakSim.close {cons ι η} (hread : ConsFieldsReadable cons) :
    (X : Ty) → WeakSim cons ι η X (Ty.closeRefinements X)
  | .refined a p => by
    have iha := WeakSim.close (ι := ι) (η := η) hread a
    simp only [Ty.closeRefinements]
    refine ⟨by rw [Ty.norm_core_refined']; exact iha.1, fun o hs hp => ?_⟩
    rw [Ty.norm_core_refined'] at hs
    simp only [Ty.refinementPredicates, List.mem_append] at hp
    exact iha.2 o hs (fun q hq => hp q (.inl hq))
  | .list A => by
    simp only [Ty.closeRefinements]
    refine ⟨.inl ⟨rfl, fun B hB => ?_, fun d As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core, Ty.list.injEq] at hB
      subst hB
      exact ⟨_, by simp only [Ty.norm, Ty.core], .norm .close⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp [Ty.refinementPredicates] at hp
  | .data d as => by
    simp only [Ty.closeRefinements, Ty.closeRefinementsList_eq_map]
    refine ⟨.inl ⟨rfl, fun A hA => ?_, fun d' As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp only [Ty.norm, Ty.core, Ty.data.injEq] at hA
      obtain ⟨rfl, rfl⟩ := hA
      refine ⟨Ty.normTys (as.map Ty.closeRefinements), by simp only [Ty.norm, Ty.core], ?_, fun c cd hc f hf => ?_⟩
      · simp [Ty.normTys_eq_map]
      · rw [Ty.subst_eq_rawBind_norm, Ty.subst_eq_rawBind_norm]
        refine .norm (.bind rfl rfl rfl ?_ (hread c cd hc f hf))
        apply typeEnvAt_types_weakRel (by simp [Ty.normTys_eq_map])
        intro i A B hA hB
        simp only [Ty.normTys_eq_map, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hA hB
        obtain ⟨a, ha, rfl⟩ := hA
        obtain ⟨a', ha', rfl⟩ := hB
        rw [ha] at ha'
        cases ha'
        exact .norm .close
    · simp [Ty.refinementPredicates] at hp
  | .base b | .opaque _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _ | .bytes
  | .dict _ _ | .ctor _ | .dependentFn _ | .external _ _ | .scoped _ _ _ | .pathBases | .scopePattern _
  | .tvar _ | .tapp _ _ => by
    refine ⟨.inl (ShapeSim.of_sort ?_ ?_ ?_), fun o _ _ p hp => ?_⟩ <;>
      first
      | (rw [Ty.sort?_norm_core, Ty.sort?_norm_core, Ty.sort?_closeRefinements])
      | (rw [Ty.sort?_norm_core]; (try cases b) <;> simp [Ty.sort?])
      | (simp [Ty.closeRefinements, Ty.closedStandIn, Ty.refinementPredicates] at hp)

/-- 弱める対応の二つの型は、一段の対応を持つ。 -/
theorem WeakRel.sim {cons ι η} (hread : ConsFieldsReadable cons) {X Y : Ty} (h : WeakRel cons ι η X Y) :
    WeakSim cons ι η X Y := by
  induction h with
  | refl => exact WeakSim.refl _
  | norm _ ih => exact ih.norm
  | close => exact WeakSim.close hread _
  | bind hv₁ hv₂ hr hθ hP ih => exact WeakSim.ofBind hread hv₁ hv₂ hr hθ ih _ hP
  | tvar => exact ⟨.inr (by simp [Ty.norm, Ty.core, Ty.sort?]), fun _ _ _ p hp => by simp [Ty.refinementPredicates] at hp⟩

mutual
  /-- 数学の意味は、弱める対応の右の型へ移る。 -/
  theorem MathMeaning.of_weakRel {cons ι η} (hread : ConsFieldsReadable cons) {X Y : Ty} {o : Option Observation}
      (h : MathMeaning cons ι η X o) (hR : WeakRel cons ι η X Y) : MathMeaning cons ι η Y o :=
    match h with
    | .mk hs hp =>
      .mk (match (hR.sim hread).1 with
        | .inl hs' => MathShape.of_weakSim hread hs hs'
        | .inr h0 => .unobserved h0) (fun p hp' => by
        rw [Ty.predicates_norm] at hp'
        exact (hR.sim hread).2 o hs (fun q hq => hp q (by rw [Ty.predicates_norm]; exact hq)) p hp')
  theorem MathShape.of_weakSim {cons ι η} (hread : ConsFieldsReadable cons) {T U : Ty} {o : Option Observation}
      (h : MathShape cons ι η T o) (hs : ShapeSim cons (WeakRel cons ι η) T U) : MathShape cons ι η U o :=
    match h with
    | .unobserved h0 => .unobserved (hs.1 ▸ h0)
    | .sorted h0 hd hl hob => .sorted (hs.1 ▸ h0) hd hl hob
    | @MathShape.data _ _ _ d ts c fs cd hc hd hn hw hf => by
      obtain ⟨Bs, rfl, hlen, hfs⟩ := hs.2.2 d ts rfl
      exact .data hc hd (hn.trans hlen) hw (MathMeanings.of_weakRel hread hf (by simp)
        (fun i A B hA hB => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hA hB
          obtain ⟨f, hf1, rfl⟩ := hA
          obtain ⟨f', hf2, rfl⟩ := hB
          rw [hf1] at hf2
          cases hf2
          exact hfs c cd hc f (List.mem_of_getElem? hf1)))
    | .list hx => by
      obtain ⟨B, rfl, hR⟩ := hs.2.1 _ rfl
      exact .list (MathMeaningEach.of_weakRel hread hx hR)
  theorem MathMeanings.of_weakRel {cons ι η} (hread : ConsFieldsReadable cons) {As Bs : List Ty}
      {os : List (Option Observation)} (h : MathMeanings cons ι η As os) (hlen : As.length = Bs.length)
      (hab : ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B → WeakRel cons ι η A B) :
      MathMeanings cons ι η Bs os :=
    match h, Bs, hlen, hab with
    | .nil, [], _, _ => .nil
    | .cons h hs, _ :: Bs, hlen, hab =>
      .cons (MathMeaning.of_weakRel hread h (hab 0 _ _ rfl rfl))
        (MathMeanings.of_weakRel hread hs (by simpa using hlen) (fun i A B hA hB => hab (i + 1) A B hA hB))
  theorem MathMeaningEach.of_weakRel {cons ι η} (hread : ConsFieldsReadable cons) {A B : Ty}
      {xs : List (Option Observation)} (h : MathMeaningEach cons ι η A xs) (hR : WeakRel cons ι η A B) :
      MathMeaningEach cons ι η B xs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.of_weakRel hread h hR) (MathMeaningEach.of_weakRel hread hs hR)
end

/-- 型引数の篩を深く消すと数学の意味は弱まる: 読む位置に型変数の適用を持たない型 `X` に型引数 `ts` を代入した型の
意味は、篩を深く消した型引数を代入した型の意味を与える。 -/
theorem MathMeaning.closeTypeArgs {cons ι η} (hread : ConsFieldsReadable cons) {X : Ty} {ts : List Ty}
    {o : Option Observation} (hX : X.ReadPredsAt (fun _ _ => True)) (h : MathMeaning cons ι η (X.subst ts []) o) :
    MathMeaning cons ι η (X.subst (ts.map Ty.closeRefinements) []) o := by
  rw [Ty.subst_eq_rawBind_norm] at h ⊢
  refine h.of_weakRel hread (.norm (.bind rfl rfl rfl ?_ hX))
  apply typeEnvAt_types_weakRel (by simp)
  intro i A B hA hB
  rw [List.getElem?_map, hA] at hB
  cases hB
  exact .close

/-- 閉じた型から開いた型への弱め: 読む位置に型変数の適用を持たない型 `X` に型引数 `ts` を代入した型の意味は、`X` の
意味を与える。型変数の位置の核の型は観測を持たないので、代入した型の観測の形を問わない。篩の述語は代入で変わらない。 -/
theorem MathMeaning.openTypeArgs {cons ι η} (hread : ConsFieldsReadable cons) {X : Ty} {ts : List Ty}
    {o : Option Observation} (hX : X.ReadPredsAt (fun _ _ => True)) (h : MathMeaning cons ι η (X.subst ts []) o) :
    MathMeaning cons ι η X o := by
  rw [Ty.subst_eq_rawBind_norm] at h
  have h' := h.of_weakRel hread (Y := (X.rawBind (renEnv id)).norm)
    (.norm (.bind rfl (by simp) (by simp [typeEnvAt]) (fun i => by rw [renEnv_types]; exact .tvar) hX))
  rw [Ty.rawBind_id] at h'
  exact (MathMeaning.norm_iff X o).mp h'

/-- 引数の列の版): 仮引数の型が読む位置に型変数の適用を持たなければ、型引数を代入した仮引数の型での引数の意味は、
篩を深く消した型引数を代入した型での意味を与える（型引数の sort は変わらない）。 -/
theorem MathArgs.closeTypeArgs {cons} {ι : SymbolModel} (hread : ConsFieldsReadable cons) {ps ts : List Ty}
    {os : List (Option Observation)} (hps : ∀ p ∈ ps, p.ReadPredsAt (fun _ _ => True))
    (h : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts)) (ps.map (·.subst ts [])) os) :
    MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts (ts.map Ty.closeRefinements)))
      (ps.map (·.subst (ts.map Ty.closeRefinements) [])) os := by
  rw [Ty.typeArgSorts_closeRefinements]
  refine ⟨by simpa using h.1, fun i a o ha ho => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  exact MathMeaning.closeTypeArgs hread (hps p (List.mem_of_getElem? hp))
    (h.2 i _ o (by simp [List.getElem?_map, hp]) ho)

end Benitoite.Release.Refinement
