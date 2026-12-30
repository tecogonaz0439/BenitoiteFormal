import Benitoite.Release.Refinement.ReflectLeafResultEnv

/-!
# 二つの環境の間の、一方向の意味の移し

結果の篩の葉は、呼ぶ側の範囲の主張の型の意味（呼ぶ側の像の環境）から、呼ばれる側の仮引数の型の意味（前の引数の環境）
へ一方向に移す。data の値の欄の型は、型引数の列を代入した型で読むので、型引数の列の二つの対応を欄の型へ写す補題を
置く。欄の型の篩は自己だけを読む（`Ty.WF _ _ 0`）ので、二つの環境の差を受けない。

- `MathMeaning.ImpUpTo cons ι η₁ η₂ n A B`: 大きさが `n` 以下の全ての観測で、環境 `η₁` での `A` の意味が、環境 `η₂` での
  `B` の意味を含む。
- `MathMeaning.subst_mono`: 位置ごとに一方向に対応する型の列を代入した欄の型は、一方向に対応する。観測の大きさの強い
  帰納法による（`MathMeaning.subst_congr` の一方向・二つの環境の版）。
- `MathMeaning.data_mono`: data の型の版。
- `Pred.interpret_substTypeAt_of_sigsClosed`: 記号の適用の署名が型変数を持たない述語は、型の代入で読みが変わらない。
-/
namespace Benitoite.Release.Refinement

/-! ## 大きさを限った一方向の移し -/

/-- 大きさが `n` 以下の全ての観測で、環境 `η₁` での `A` の意味が環境 `η₂` での `B` の意味を含む。 -/
def MathMeaning.ImpUpTo (cons : ConName → Option ConDecl) (ι : SymbolModel) (η₁ η₂ : ObservationEnvModel) (n : Nat)
    (A B : Ty) : Prop :=
  ∀ o, Observation.optSizeOpt o ≤ n → MathMeaning cons ι η₁ A o → MathMeaning cons ι η₂ B o

/-- 位置ごとに `MathMeaning.ImpUpTo` で対応する型の列。 -/
def MathMeaning.ListImpUpTo (cons : ConName → Option ConDecl) (ι : SymbolModel) (η₁ η₂ : ObservationEnvModel)
    (n : Nat) (As Bs : List Ty) : Prop :=
  As.length = Bs.length ∧
    ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B → MathMeaning.ImpUpTo cons ι η₁ η₂ n A B

theorem MathMeaning.ImpUpTo.mono {cons ι η₁ η₂ n m A B} (h : MathMeaning.ImpUpTo cons ι η₁ η₂ n A B) (hm : m ≤ n) :
    MathMeaning.ImpUpTo cons ι η₁ η₂ m A B :=
  fun o ho => h o (Nat.le_trans ho hm)

theorem MathMeaning.ImpUpTo.norm {cons ι η₁ η₂ n A B} (h : MathMeaning.ImpUpTo cons ι η₁ η₂ n A B) :
    MathMeaning.ImpUpTo cons ι η₁ η₂ n A.norm B.norm := fun o ho hm => by
  rw [MathMeaning.norm_iff] at hm ⊢; exact h o ho hm

theorem MathMeaning.ListImpUpTo.mono {cons ι η₁ η₂ n m As Bs} (h : MathMeaning.ListImpUpTo cons ι η₁ η₂ n As Bs)
    (hm : m ≤ n) : MathMeaning.ListImpUpTo cons ι η₁ η₂ m As Bs :=
  ⟨h.1, fun i A B hA hB => (h.2 i A B hA hB).mono hm⟩

theorem MathMeaning.ListImpUpTo.norm {cons ι η₁ η₂ n As Bs} (h : MathMeaning.ListImpUpTo cons ι η₁ η₂ n As Bs) :
    MathMeaning.ListImpUpTo cons ι η₁ η₂ n (Ty.normTys As) (Ty.normTys Bs) := by
  refine ⟨by simp [Ty.normTys_eq_map, h.1], fun i A B hA hB => ?_⟩
  simp only [Ty.normTys_eq_map, List.getElem?_map, Option.map_eq_some_iff] at hA hB
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  exact (h.2 i a b ha hb).norm

theorem MathMeaning.ListImpUpTo.cons {cons ι η₁ η₂ n A B As Bs} (h : MathMeaning.ImpUpTo cons ι η₁ η₂ n A B)
    (hs : MathMeaning.ListImpUpTo cons ι η₁ η₂ n As Bs) :
    MathMeaning.ListImpUpTo cons ι η₁ η₂ n (A :: As) (B :: Bs) := by
  refine ⟨by simp [hs.1], fun i A' B' hA hB => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hB
    subst hA; subst hB; exact h
  | succ i => exact hs.2 i A' B' hA hB

/-- 篩の無い、data でもリストでもない同じ sort を持つ型へ、環境を替えて意味を移す。 -/
theorem MathMeaning.of_sort_eq₂ {cons ι η₁ η₂ a b o} (hs : a.sort? = b.sort?) (hd : a.sort? ≠ some .data)
    (hl : a.sort? ≠ some .list) (hp : b.refinementPredicates = []) (h : MathMeaning cons ι η₁ a o) :
    MathMeaning cons ι η₂ b o := by
  cases ha : a.sort? with
  | none => exact MathMeaning.of_unobserved (hs.symm.trans ha) hp
  | some s =>
    obtain ⟨ob, rfl, hob⟩ := h.observed ha
    exact MathMeaning.of_scalar (hs.symm.trans ha) (fun e => hd (by rw [ha, e])) (fun e => hl (by rw [ha, e])) hob
      (by simp [hp])

theorem MathMeaning.ImpUpTo.of_sort {cons ι η₁ η₂ n A B} (hs : A.sort? = B.sort?) (hd : A.sort? ≠ some .data)
    (hl : A.sort? ≠ some .list) (hpB : B.refinementPredicates = []) : MathMeaning.ImpUpTo cons ι η₁ η₂ n A B :=
  fun _ _ => MathMeaning.of_sort_eq₂ hs hd hl hpB

/-- 連言の項は、もとの述語の読む変数の条件を受け継ぐ。 -/
theorem Pred.varsIn_of_mem_conjuncts {P : Nat → Prop} : (p : Pred) → p.VarsIn P → ∀ q ∈ p.conjuncts, q.VarsIn P
  | .truth, _, q, hq => by simp [Pred.conjuncts] at hq
  | .and p₁ p₂, h, q, hq => by
    simp only [Pred.VarsIn] at h
    simp only [Pred.conjuncts, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Pred.varsIn_of_mem_conjuncts p₁ h.1 q hq
    · exact Pred.varsIn_of_mem_conjuncts p₂ h.2 q hq
  | .falsity, h, q, hq | .eq _ _, h, q, hq | .le _ _, h, q, hq | .lt _ _, h, q, hq | .compare _ _ _ _, h, q, hq
  | .obsEq _ _ _, h, q, hq | .floatClass _ _ _, h, q, hq | .decimalRepresented _, h, q, hq
  | .charactersIn _ _ _, h, q, hq | .member _ _ _, h, q, hq | .constructorIs _ _, h, q, hq | .or _ _, h, q, hq
  | .not _, h, q, hq => by
    simp only [Pred.conjuncts, List.mem_singleton] at hq
    subst hq; exact h

/-- 自己だけを読む篩の型は、基の型の移しから移る。 -/
theorem MathMeaning.ImpUpTo.refined {cons ι η₁ η₂ n A B} (h : MathMeaning.ImpUpTo cons ι η₁ η₂ n A B) {p : Pred}
    (hp : p.WF 1) : MathMeaning.ImpUpTo cons ι η₁ η₂ n (.refined A p) (.refined B p) := fun o ho hm => by
  rw [MathMeaning.refined_iff] at hm ⊢
  refine ⟨h o ho hm.1, fun q hq => ?_⟩
  have hq' : q.WF 1 := Pred.varsIn_of_mem_conjuncts p hp q hq
  rw [← hm.2 q hq]
  exact Pred.interpret_congr (Pred.varsIn_mono hq' fun i hi => by
    have : i = 0 := by omega
    subst this; rfl)

/-- 要素ごとの移し。 -/
theorem MathMeaningEach.map_mono {cons ι η₁ η₂} {a b : Ty} : ∀ xs : List (Option Observation),
    (∀ o ∈ xs, MathMeaning cons ι η₁ a o → MathMeaning cons ι η₂ b o) →
    MathMeaningEach cons ι η₁ a xs → MathMeaningEach cons ι η₂ b xs
  | [], _, _ => .nil
  | o :: os, f, h => by
    cases h with
    | cons h hs =>
      exact .cons (f o List.mem_cons_self h)
        (MathMeaningEach.map_mono os (fun o' ho' => f o' (List.mem_cons_of_mem _ ho')) hs)

/-- 要素の型の移しから、リストの型の移し。 -/
theorem MathMeaning.list_mono {cons ι η₁ η₂ n A B} (h : MathMeaning.ImpUpTo cons ι η₁ η₂ n A B) :
    MathMeaning.ImpUpTo cons ι η₁ η₂ n (.list A) (.list B) := fun o ho hm => by
  cases hm with
  | mk hs _ =>
    simp only [Ty.norm, Ty.core] at hs
    generalize he : Ty.list A.norm = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | data => cases he
    | @list _ xs hx =>
      cases he
      refine .mk ?_ (by simp [Ty.predicates_norm, Ty.refinementPredicates])
      simp only [Ty.norm, Ty.core]
      exact .list (MathMeaningEach.map_mono _ (fun x hx hm =>
        h.norm x (Nat.le_trans (Nat.le_of_lt (Observation.optSizeOpt_lt_list hx)) ho) hm) hx)

theorem MathMeanings.map_mono {cons ι η₁ η₂} {F G : Ty → Ty} :
    (gs : List Ty) → (os : List (Option Observation)) →
      (∀ g ∈ gs, ∀ o ∈ os, MathMeaning cons ι η₁ (F g) o → MathMeaning cons ι η₂ (G g) o) →
      MathMeanings cons ι η₁ (gs.map F) os → MathMeanings cons ι η₂ (gs.map G) os
  | [], [], _, _ => .nil
  | g :: gs, o :: os, f, h => by
    cases h with
    | cons h hs =>
      exact .cons (f g List.mem_cons_self o List.mem_cons_self h)
        (MathMeanings.map_mono gs os (fun g' hg o' ho => f g' (List.mem_cons_of_mem _ hg) o' (List.mem_cons_of_mem _ ho))
          hs)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

/-- data の型の移し: 型引数を代入した欄の型の移し（大きさの小さい観測で、欄の型は自己だけを読む）から。 -/
theorem MathMeaning.data_mono {cons ι η₁ η₂ n d A₁ A₂} (hlen : A₁.length = A₂.length)
    (hf : ∀ c cd, cons c = some cd → (∀ g ∈ cd.args, g.WF 0 cd.ntys 0) → ∀ g ∈ cd.args, ∀ o,
      Observation.optSizeOpt o < n →
      MathMeaning cons ι η₁ (g.subst (Ty.normTys A₁) []) o → MathMeaning cons ι η₂ (g.subst (Ty.normTys A₂) []) o)
    {o : Option Observation} (ho : Observation.optSizeOpt o ≤ n) (hm : MathMeaning cons ι η₁ (.data d A₁) o) :
    MathMeaning cons ι η₂ (.data d A₂) o := by
  cases hm with
  | mk hs _ =>
    simp only [Ty.norm, Ty.core] at hs
    generalize he : Ty.data d (Ty.normTys A₁) = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hd
    | list => cases he
    | @data _ _ c fs cd hc hd hn hw hfs =>
      cases he
      refine .mk ?_ (by simp [Ty.predicates_norm, Ty.refinementPredicates])
      simp only [Ty.norm, Ty.core]
      refine .data hc hd (by simpa [Ty.normTys_eq_map, hlen] using hn) hw ?_
      exact MathMeanings.map_mono _ _ (fun g hg x hx hm =>
        hf c cd hc hw g hg x (Nat.lt_of_lt_of_le (Observation.optSizeOpt_lt_data hx) ho) hm) hfs

/-! ## 欄の型の代入の一方向の移し -/

/-- `MathMeaning.subst_mono` の言明（大きさ `m` の段）。 -/
def MathMeaning.SubstMonoAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (η₁ η₂ : ObservationEnvModel)
    (m : Nat) : Prop :=
  ∀ {As Bs : List Ty}, MathMeaning.ListImpUpTo cons ι η₁ η₂ m As Bs → ∀ (f : Ty) (nt : Nat),
    f.ReadPredsAt (fun _ _ => True) → f.WF 0 nt 0 →
    MathMeaning.ImpUpTo cons ι η₁ η₂ m (f.subst As []) (f.subst Bs [])

/-- data の型の移しを、小さい段の代入の移しから得る。 -/
theorem MathMeaning.ImpUpTo.data_of_mono {cons ι η₁ η₂ n d A₁ A₂} (hread : ConsFieldsReadable cons)
    (ih : ∀ m < n, MathMeaning.SubstMonoAt cons ι η₁ η₂ m) (h : MathMeaning.ListImpUpTo cons ι η₁ η₂ n A₁ A₂) :
    MathMeaning.ImpUpTo cons ι η₁ η₂ n (.data d A₁) (.data d A₂) := fun _ ho =>
  MathMeaning.data_mono h.1 (fun c cd hc hw g hg o ho' =>
    ih (Observation.optSizeOpt o) ho' (h.norm.mono (Nat.le_of_lt ho')) g cd.ntys (hread c cd hc g hg) (hw g hg) o
      (Nat.le_refl _)) ho

mutual
  /-- 位置ごとに一方向に対応する型を像に持つ二つの代入の環境で、読む位置に `tapp` を持たず自己だけを読む型を生で代入した
  二つの型は、一方向に対応する（大きさ `n` の段。data の欄は小さい段の `ih` で扱う）。 -/
  theorem MathMeaning.rawBind_mono {cons ι η₁ η₂ n} (hread : ConsFieldsReadable cons)
      (ih : ∀ m < n, MathMeaning.SubstMonoAt cons ι η₁ η₂ m) {θ₁ θ₂ : SubstEnv}
      (hv₁ : θ₁.values = (fun i => some (.var i))) (hv₂ : θ₂.values = (fun i => some (.var i)))
      (hr : θ₁.ranges = θ₂.ranges) (hθ : ∀ i, MathMeaning.ImpUpTo cons ι η₁ η₂ n (θ₁.types i) (θ₂.types i))
      {nr nt : Nat} :
      (f : Ty) → f.ReadPredsAt (fun _ _ => True) → f.WF nr nt 0 →
        MathMeaning.ImpUpTo cons ι η₁ η₂ n (f.rawBind θ₁) (f.rawBind θ₂)
    | .tvar i, _, _ => by simpa only [Ty.rawBind] using hθ i
    | .tapp _ _, h, _ => h.elim
    | .refined b p, h, hw => by
      simp only [Ty.rawBind, hv₁, hv₂, upValues_id, predBind_id]
      exact (MathMeaning.rawBind_mono hread ih hv₁ hv₂ hr hθ b h.1 hw.1).refined hw.2.1
    | .list b, h, hw => by
      simp only [Ty.rawBind]
      exact MathMeaning.list_mono (MathMeaning.rawBind_mono hread ih hv₁ hv₂ hr hθ b h hw)
    | .data d as, h, hw => by
      simp only [Ty.rawBind]
      exact MathMeaning.ImpUpTo.data_of_mono hread ih
        (MathMeaning.rawBindTys_mono hread ih hv₁ hv₂ hr hθ as h hw)
    | .base b, _, _ => by
      simp only [Ty.rawBind]
      exact MathMeaning.ImpUpTo.of_sort rfl (by cases b <;> simp [Ty.sort?]) (by cases b <;> simp [Ty.sort?])
        (by simp [Ty.refinementPredicates])
    | .bytes, _, _ | .ctor _, _, _ | .pathBases, _, _ | .scopePattern _, _, _ => by
      simp only [Ty.rawBind]
      exact MathMeaning.ImpUpTo.of_sort rfl (by simp [Ty.sort?]) (by simp [Ty.sort?])
        (by simp [Ty.refinementPredicates])
    | .opaque _ _, _, _ | .scoped _ _ _, _, _ => by
      simp only [Ty.rawBind, hr]
      exact MathMeaning.ImpUpTo.of_sort rfl (by simp [Ty.sort?]) (by simp [Ty.sort?])
        (by simp [Ty.refinementPredicates])
    | .fn _ _ _ _, _, _ | .reference _, _, _ | .lazy _, _, _ | .cont _ _ _, _, _ | .map _ _, _, _ | .set _, _, _
    | .dict _ _, _, _ | .dependentFn _, _, _ | .external _ _, _, _ => by
      exact MathMeaning.ImpUpTo.of_sort (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_mono {cons ι η₁ η₂ n} (hread : ConsFieldsReadable cons)
      (ih : ∀ m < n, MathMeaning.SubstMonoAt cons ι η₁ η₂ m) {θ₁ θ₂ : SubstEnv}
      (hv₁ : θ₁.values = (fun i => some (.var i))) (hv₂ : θ₂.values = (fun i => some (.var i)))
      (hr : θ₁.ranges = θ₂.ranges) (hθ : ∀ i, MathMeaning.ImpUpTo cons ι η₁ η₂ n (θ₁.types i) (θ₂.types i))
      {nr nt : Nat} :
      (as : List Ty) → Ty.ReadPredsAtList (fun _ _ => True) as → Ty.WFList nr nt 0 as →
        MathMeaning.ListImpUpTo cons ι η₁ η₂ n (rawBindTys θ₁ as) (rawBindTys θ₂ as)
    | [], _, _ => ⟨rfl, fun i A B hA _ => by simp [rawBindTys] at hA⟩
    | a :: as, h, hw => by
      simp only [rawBindTys]
      exact MathMeaning.ListImpUpTo.cons (MathMeaning.rawBind_mono hread ih hv₁ hv₂ hr hθ a h.1 hw.1)
        (MathMeaning.rawBindTys_mono hread ih hv₁ hv₂ hr hθ as h.2 hw.2)
end

/-- 型引数の列の代入の環境の像は、列が位置ごとに対応すれば位置ごとに対応する（列の外の型変数は型変数のまま）。 -/
theorem MathMeaning.typeEnvAt_types_impUpTo {cons ι η₁ η₂ n} {As Bs : List Ty}
    (h : MathMeaning.ListImpUpTo cons ι η₁ η₂ n As Bs) (i : Nat) :
    MathMeaning.ImpUpTo cons ι η₁ η₂ n ((typeEnvAt 0 As []).types i) ((typeEnvAt 0 Bs []).types i) := by
  simp only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero, ← h.1]
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h.1 ▸ hi)]
    exact h.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (h.1 ▸ hi))
  · exact MathMeaning.ImpUpTo.of_sort rfl (by simp [Ty.sort?]) (by simp [Ty.sort?])
      (by simp [Ty.refinementPredicates])

/-- 構成子の欄が読む位置に `tapp` を持たないなら、位置ごとに一方向に対応する型の列を代入した、自己だけを読む型は、
一方向に対応する。観測の大きさの強い帰納法による。 -/
theorem MathMeaning.subst_mono {cons ι η₁ η₂} (hread : ConsFieldsReadable cons) :
    (n : Nat) → MathMeaning.SubstMonoAt cons ι η₁ η₂ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  unfold MathMeaning.SubstMonoAt
  intro As Bs h f nt hf hw
  rw [Ty.subst_eq_rawBind_norm, Ty.subst_eq_rawBind_norm]
  exact (MathMeaning.rawBind_mono (θ₁ := typeEnvAt 0 As []) (θ₂ := typeEnvAt 0 Bs []) hread ih rfl rfl rfl
    (MathMeaning.typeEnvAt_types_impUpTo h) f hf hw).norm

/-- data の型の、全ての大きさの版: 型引数の列が位置ごとに一方向に対応すれば、data の型も対応する。 -/
theorem MathMeaning.data_of_args {cons ι η₁ η₂} (hread : ConsFieldsReadable cons) {d : DataName} {A₁ A₂ : List Ty}
    (hlen : A₁.length = A₂.length)
    (h : ∀ (i : Nat) (A B : Ty), A₁[i]? = some A → A₂[i]? = some B →
      ∀ o, MathMeaning cons ι η₁ A o → MathMeaning cons ι η₂ B o) (o : Option Observation)
    (hm : MathMeaning cons ι η₁ (.data d A₁) o) : MathMeaning cons ι η₂ (.data d A₂) o :=
  MathMeaning.ImpUpTo.data_of_mono hread (fun m _ => MathMeaning.subst_mono hread m)
    (n := Observation.optSizeOpt o) ⟨hlen, fun i A B hA hB o' _ => h i A B hA hB o'⟩ o (Nat.le_refl _) hm

/-! ## 署名の閉じた述語の型の代入 -/

mutual
  /-- 署名の全ての位置が型変数でない項は、型変数の位置の引数のそろいを空虚に満たす。 -/
  theorem Term.tvarArgsAligned_of_sigsClosed {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
      {η : ObservationEnvModel} : (t : Term) → Surface.CheckVariance.termSigsClosed t = true →
        t.TVarArgsAligned c ts ι η
    | .listValue xs, h | .setValue xs, h | .dataValue _ xs, h => by
      simp only [Surface.CheckVariance.termSigsClosed] at h
      exact Term.tvarArgsAlignedSlots_of_sigsClosed xs h
    | .mapValue ks vs, h => by
      simp only [Surface.CheckVariance.termSigsClosed, Bool.and_eq_true] at h
      exact ⟨Term.tvarArgsAlignedSlots_of_sigsClosed ks h.1, Term.tvarArgsAlignedSlots_of_sigsClosed vs h.2⟩
    | .field _ a, h | .measure _ a, h | .neg a, h | .scale _ a, h => by
      simp only [Surface.CheckVariance.termSigsClosed] at h
      exact Term.tvarArgsAligned_of_sigsClosed a h
    | .add a b, h => by
      simp only [Surface.CheckVariance.termSigsClosed, Bool.and_eq_true] at h
      exact ⟨Term.tvarArgsAligned_of_sigsClosed a h.1, Term.tvarArgsAligned_of_sigsClosed b h.2⟩
    | .app _ sig xs, h => by
      simp only [Surface.CheckVariance.termSigsClosed, Surface.CheckVariance.sigClosed, Bool.and_eq_true,
        List.all_eq_true] at h
      refine ⟨fun k i x hk _ => ?_, Term.tvarArgsAlignedSlots_of_sigsClosed xs h.2⟩
      have := h.1.1 _ (List.mem_of_getElem? hk)
      simp [Surface.CheckVariance.slotClosed] at this
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _
    | .boolean _, _ | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
  theorem Term.tvarArgsAlignedSlots_of_sigsClosed {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
      {η : ObservationEnvModel} : (xs : List (Option Term)) → Surface.CheckVariance.slotsSigsClosed xs = true →
        Term.TVarArgsAlignedSlots c ts ι η xs
    | [], _ => trivial
    | none :: xs, h => by
      simp only [Surface.CheckVariance.slotsSigsClosed] at h
      exact Term.tvarArgsAlignedSlots_of_sigsClosed (c := c) (ts := ts) (ι := ι) (η := η) xs h
    | some t :: xs, h => by
      simp only [Surface.CheckVariance.slotsSigsClosed, Bool.and_eq_true] at h
      exact ⟨Term.tvarArgsAligned_of_sigsClosed t h.1, Term.tvarArgsAlignedSlots_of_sigsClosed xs h.2⟩
end

theorem Pred.tvarArgsAligned_of_sigsClosed {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
    {η : ObservationEnvModel} : (p : Pred) → Surface.CheckVariance.predSigsClosed p = true →
      p.TVarArgsAligned c ts ι η
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
    simp only [Surface.CheckVariance.predSigsClosed, Bool.and_eq_true] at h
    exact ⟨Term.tvarArgsAligned_of_sigsClosed a h.1, Term.tvarArgsAligned_of_sigsClosed b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by
    simp only [Surface.CheckVariance.predSigsClosed] at h
    exact Term.tvarArgsAligned_of_sigsClosed a h
  | .and p q, h | .or p q, h => by
    simp only [Surface.CheckVariance.predSigsClosed, Bool.and_eq_true] at h
    exact ⟨Pred.tvarArgsAligned_of_sigsClosed p h.1, Pred.tvarArgsAligned_of_sigsClosed q h.2⟩
  | .not p, h => by
    simp only [Surface.CheckVariance.predSigsClosed] at h
    exact Pred.tvarArgsAligned_of_sigsClosed p h

/-- 記号の適用の署名が型変数を持たない述語は、型の代入で読みが変わらない。 -/
theorem Pred.interpret_substTypeAt_of_sigsClosed {p : Pred} (hp : Surface.CheckVariance.predSigsClosed p = true)
    (ι : SymbolModel) (η : ObservationEnvModel) (c : Nat) (ts : List ErasedTy) :
    (p.substTypeAt c ts).interpret ι η = p.interpret ι η := by
  rw [Pred.interpret_substTypeAt_aligned ι η p (Pred.tvarArgsAligned_of_sigsClosed p hp)]
  exact Pred.interpret_tvarIrrel (ι := ι.substTypeAt c ts) (ι' := ι) rfl
    (Surface.CheckVariance.predSigsClosed_sound p hp) η

end Benitoite.Release.Refinement
