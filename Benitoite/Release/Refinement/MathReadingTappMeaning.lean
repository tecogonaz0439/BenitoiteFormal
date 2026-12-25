import Benitoite.Release.Refinement.MathReadingRowReadPreds

/-!
# 読む位置の型変数の適用を許す、代入した型の意味の同値

`MathMeaning.substWithSigs_iff` の位置の条件 `Ty.ReadPredsAt` は、読む位置の型変数の適用（`Ty.tapp`）を偽とする。
ここでは `tapp` の枝を引数の列の条件にした `Ty.ReadPredsAtT` を置き、その条件の下で同じ同値を示す
（`MathMeaning.substWithSigs_iff_T`）。`P = fun _ _ => True` の `Ty.ReadPredsAtT` はどの型でも真なので、表層の宣言から
読む位置の条件を得るのに、型引数の kind の条件は要らない（`funDecl_readPredsAtT`）。

`SubstRel` の対応を経ずに、意味の同値を観測の大きさで直接示す。

- `Observation.optSize` は、全ての data の値とリストの値で 1 を足す観測の大きさである（`Observation.dataSize` は
  名前の空な data の値で 0 になるので使わない）。data の欄とリストの要素は、もとの観測より真に小さい。
- `MathMeaning.EqUpTo n A B` は、大きさが `n` 以下の全ての観測で、二つの型の意味が同値であることを表す。
- `MathMeaning.subst_congr`: 構成子の欄が読む位置に `tapp` を持たない（`ConsFieldsReadable`）なら、位置ごとに意味の
  同値な型の列を代入した欄の型の意味は同値である。大きさの強い帰納法で示す（data の欄で大きさが減る）。
- `MathMeaning.rawApply_congr`: 同じ頭の型に、位置ごとに意味の同値な型引数の列を当てた二つの型の意味は同値である。
- `MathMeaning.rawBind_same_iff`: 同じ代入の環境で、篩の述語を二つの写しで写した型の意味は、読む位置の述語の二つの
  写しの読みがそろえば同値である。`tapp` の枝は `rawApply_congr` で扱う。

どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 読む位置の述語（型変数の適用の枝を引数の列の条件にした形） -/

mutual
  /-- 型の読む位置（篩・リストの要素・data の型引数・型変数の適用の引数）の篩の連言が `P` を満たす。 -/
  def Ty.ReadPredsAtT (P : Ty → Pred → Prop) : Ty → Prop
    | .refined a p => a.ReadPredsAtT P ∧ ∀ q ∈ p.conjuncts, P a q
    | .list a => a.ReadPredsAtT P
    | .data _ as => Ty.ReadPredsAtListT P as
    | .tapp _ as => Ty.ReadPredsAtListT P as
    | _ => True
  def Ty.ReadPredsAtListT (P : Ty → Pred → Prop) : List Ty → Prop
    | [] => True
    | a :: as => a.ReadPredsAtT P ∧ Ty.ReadPredsAtListT P as
end

theorem Ty.readPredsAtListT_iff {P : Ty → Pred → Prop} :
    (as : List Ty) → (Ty.ReadPredsAtListT P as ↔ ∀ a ∈ as, a.ReadPredsAtT P)
  | [] => by simp [Ty.ReadPredsAtListT]
  | a :: as => by simp [Ty.ReadPredsAtListT, Ty.readPredsAtListT_iff as]

mutual
  theorem Ty.ReadPredsAtT.mono {P Q : Ty → Pred → Prop} (hPQ : ∀ b q, P b q → Q b q) :
      (a : Ty) → a.ReadPredsAtT P → a.ReadPredsAtT Q
    | .refined a _, h => ⟨Ty.ReadPredsAtT.mono hPQ a h.1, fun q hq => hPQ a q (h.2 q hq)⟩
    | .list a, h => Ty.ReadPredsAtT.mono hPQ a h
    | .data _ as, h => Ty.ReadPredsAtListT.mono hPQ as h
    | .tapp _ as, h => Ty.ReadPredsAtListT.mono hPQ as h
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.ReadPredsAtListT.mono {P Q : Ty → Pred → Prop} (hPQ : ∀ b q, P b q → Q b q) :
      (as : List Ty) → Ty.ReadPredsAtListT P as → Ty.ReadPredsAtListT Q as
    | [], _ => trivial
    | a :: as, h => ⟨Ty.ReadPredsAtT.mono hPQ a h.1, Ty.ReadPredsAtListT.mono hPQ as h.2⟩
end

mutual
  /-- `P = fun _ _ => True` の条件は、どの型でも成り立つ。 -/
  theorem Ty.readPredsAtT_true : (a : Ty) → a.ReadPredsAtT (fun _ _ => True)
    | .refined a _ => ⟨Ty.readPredsAtT_true a, fun _ _ => trivial⟩
    | .list a => Ty.readPredsAtT_true a
    | .data _ as => Ty.readPredsAtListT_true as
    | .tapp _ as => Ty.readPredsAtListT_true as
    | .base _ | .opaque _ _ | .fn _ _ _ _ | .tvar _ | .reference _ | .lazy _ | .cont _ _ _
    | .map _ _ | .set _ | .bytes | .dict _ _ | .ctor _ | .dependentFn _ | .external _ _
    | .scoped _ _ _ | .pathBases | .scopePattern _ => trivial
  theorem Ty.readPredsAtListT_true : (as : List Ty) → Ty.ReadPredsAtListT (fun _ _ => True) as
    | [] => trivial
    | a :: as => ⟨Ty.readPredsAtT_true a, Ty.readPredsAtListT_true as⟩
end

mutual
  /-- 前の条件（`tapp` を偽とする）は、新しい条件を与える。 -/
  theorem Ty.ReadPredsAt.toT {P : Ty → Pred → Prop} : (a : Ty) → a.ReadPredsAt P → a.ReadPredsAtT P
    | .refined a _, h => ⟨Ty.ReadPredsAt.toT a h.1, h.2⟩
    | .list a, h => Ty.ReadPredsAt.toT a h
    | .data _ as, h => Ty.ReadPredsAtList.toT as h
    | .tapp _ _, h => h.elim
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.ReadPredsAtList.toT {P : Ty → Pred → Prop} :
      (as : List Ty) → Ty.ReadPredsAtList P as → Ty.ReadPredsAtListT P as
    | [], _ => trivial
    | a :: as, h => ⟨Ty.ReadPredsAt.toT a h.1, Ty.ReadPredsAtList.toT as h.2⟩
end

/-- 表層の関数の宣言の仮引数と結果の型は、新しい条件（`P = fun _ _ => True`）を満たす。`funDecl_readPredsAt_of_kindTy`
の前提（型引数が値の kind だけであること `hv` と、kind の判定 `hk` ほか）は要らない。 -/
theorem funDecl_readPredsAtT (d : Surface.FunDecl) :
    (∀ a ∈ d.params, a.ReadPredsAtT (fun _ _ => True)) ∧ d.ret.ReadPredsAtT (fun _ _ => True) :=
  ⟨fun a _ => Ty.readPredsAtT_true a, Ty.readPredsAtT_true _⟩

/-! ## 観測の大きさ -/

mutual
  /-- 観測の大きさ: data の値とリストの値は 1 と値を持つ欄（要素）の大きさの和、ほかの観測は 0。 -/
  def Observation.optSize : Observation → Nat
    | .dataValue _ xs => Observation.optSizeList xs + 1
    | .listValue xs => Observation.optSizeList xs + 1
    | _ => 0
  /-- 欄の列の大きさの和（値の無い欄は 0）。 -/
  def Observation.optSizeList : List (Option Observation) → Nat
    | [] => 0
    | none :: xs => Observation.optSizeList xs
    | some o :: xs => o.optSize + Observation.optSizeList xs
end

/-- 値の無い観測を含む観測の大きさ。 -/
def Observation.optSizeOpt : Option Observation → Nat
  | none => 0
  | some o => o.optSize

theorem Observation.optSizeOpt_le_list : (xs : List (Option Observation)) → ∀ x ∈ xs,
    Observation.optSizeOpt x ≤ Observation.optSizeList xs
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · cases x <;> simp [Observation.optSizeOpt, Observation.optSizeList]
    · have := Observation.optSizeOpt_le_list ys x h
      cases y <;> simp only [Observation.optSizeList] <;> omega

theorem Observation.optSizeOpt_lt_data {c : ConName} {xs : List (Option Observation)} {x : Option Observation}
    (h : x ∈ xs) : Observation.optSizeOpt x < Observation.optSizeOpt (some (.dataValue c xs)) := by
  have := Observation.optSizeOpt_le_list xs x h
  show Observation.optSizeOpt x < Observation.optSizeList xs + 1
  omega

theorem Observation.optSizeOpt_lt_list {xs : List (Option Observation)} {x : Option Observation}
    (h : x ∈ xs) : Observation.optSizeOpt x < Observation.optSizeOpt (some (.listValue xs)) := by
  have := Observation.optSizeOpt_le_list xs x h
  show Observation.optSizeOpt x < Observation.optSizeList xs + 1
  omega

/-! ## 大きさを限った意味の同値 -/

/-- 大きさが `n` 以下の全ての観測で、二つの型の数学の意味が同値である。 -/
def MathMeaning.EqUpTo (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (n : Nat)
    (A B : Ty) : Prop :=
  ∀ o, Observation.optSizeOpt o ≤ n → (MathMeaning cons ι η A o ↔ MathMeaning cons ι η B o)

/-- 位置ごとに `MathMeaning.EqUpTo` で対応する型の列。 -/
def MathMeaning.ListEqUpTo (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (n : Nat)
    (As Bs : List Ty) : Prop :=
  As.length = Bs.length ∧
    ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B → MathMeaning.EqUpTo cons ι η n A B

theorem MathMeaning.EqUpTo.mono {cons ι η n m A B} (h : MathMeaning.EqUpTo cons ι η n A B) (hm : m ≤ n) :
    MathMeaning.EqUpTo cons ι η m A B :=
  fun o ho => h o (Nat.le_trans ho hm)

theorem MathMeaning.EqUpTo.norm {cons ι η n A B} (h : MathMeaning.EqUpTo cons ι η n A B) :
    MathMeaning.EqUpTo cons ι η n A.norm B.norm := fun o ho => by
  rw [MathMeaning.norm_iff, MathMeaning.norm_iff]; exact h o ho

theorem MathMeaning.ListEqUpTo.mono {cons ι η n m As Bs} (h : MathMeaning.ListEqUpTo cons ι η n As Bs) (hm : m ≤ n) :
    MathMeaning.ListEqUpTo cons ι η m As Bs :=
  ⟨h.1, fun i A B hA hB => (h.2 i A B hA hB).mono hm⟩

theorem MathMeaning.ListEqUpTo.norm {cons ι η n As Bs} (h : MathMeaning.ListEqUpTo cons ι η n As Bs) :
    MathMeaning.ListEqUpTo cons ι η n (Ty.normTys As) (Ty.normTys Bs) := by
  refine ⟨by simp [Ty.normTys_eq_map, h.1], fun i A B hA hB => ?_⟩
  simp only [Ty.normTys_eq_map, List.getElem?_map, Option.map_eq_some_iff] at hA hB
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  exact (h.2 i a b ha hb).norm

theorem MathMeaning.ListEqUpTo.cons {cons ι η n A B As Bs} (h : MathMeaning.EqUpTo cons ι η n A B)
    (hs : MathMeaning.ListEqUpTo cons ι η n As Bs) : MathMeaning.ListEqUpTo cons ι η n (A :: As) (B :: Bs) := by
  refine ⟨by simp [hs.1], fun i A' B' hA hB => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hB
    subst hA; subst hB; exact h
  | succ i => exact hs.2 i A' B' hA hB

/-- 篩の無い、data でもリストでもない同じ sort を持つ二つの型の意味は同値である。 -/
theorem MathMeaning.of_sort_eq {cons ι η a b o} (hs : a.sort? = b.sort?) (hd : a.sort? ≠ some .data)
    (hl : a.sort? ≠ some .list) (hp : b.refinementPredicates = []) (h : MathMeaning cons ι η a o) :
    MathMeaning cons ι η b o := by
  cases ha : a.sort? with
  | none => exact MathMeaning.of_unobserved (hs.symm.trans ha) hp
  | some s =>
    exact MathMeaning.sorted_transfer ha (hs.symm.trans ha) (fun e => hd (by rw [ha, e]))
      (fun e => hl (by rw [ha, e])) hp h

theorem MathMeaning.EqUpTo.of_sort {cons ι η n A B} (hs : A.sort? = B.sort?) (hd : A.sort? ≠ some .data)
    (hl : A.sort? ≠ some .list) (hpA : A.refinementPredicates = []) (hpB : B.refinementPredicates = []) :
    MathMeaning.EqUpTo cons ι η n A B := fun _ _ =>
  ⟨MathMeaning.of_sort_eq hs hd hl hpB, MathMeaning.of_sort_eq hs.symm (hs ▸ hd) (hs ▸ hl) hpA⟩

/-- 篩の型の意味の同値は、基の型の意味の同値から移る。 -/
theorem MathMeaning.EqUpTo.refined {cons ι η n A B} (h : MathMeaning.EqUpTo cons ι η n A B) (p : Pred) :
    MathMeaning.EqUpTo cons ι η n (.refined A p) (.refined B p) := fun o ho => by
  rw [MathMeaning.refined_iff, MathMeaning.refined_iff]
  exact and_congr (h o ho) Iff.rfl

theorem MathMeaningEach.map_of_mem {cons ι η a b} :
    ∀ xs : List (Option Observation), (∀ o ∈ xs, MathMeaning cons ι η a o → MathMeaning cons ι η b o) →
      MathMeaningEach cons ι η a xs → MathMeaningEach cons ι η b xs
  | [], _, _ => .nil
  | o :: os, f, h => by
    cases h with
    | cons h hs =>
      exact .cons (f o (List.mem_cons_self) h)
        (MathMeaningEach.map_of_mem os (fun o' ho' => f o' (List.mem_cons_of_mem _ ho')) hs)

theorem MathMeaning.list_imp {cons ι η n A B} (h : MathMeaning.EqUpTo cons ι η n A B) {o : Option Observation}
    (ho : Observation.optSizeOpt o ≤ n) (hm : MathMeaning cons ι η (.list A) o) : MathMeaning cons ι η (.list B) o := by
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
      exact .list (MathMeaningEach.map_of_mem _ (fun x hx hm =>
        (h.norm x (Nat.le_trans (Nat.le_of_lt (Observation.optSizeOpt_lt_list hx)) ho)).mp hm) hx)

/-- リストの型の意味の同値は、要素の型の意味の同値から移る。 -/
theorem MathMeaning.EqUpTo.list {cons ι η n A B} (h : MathMeaning.EqUpTo cons ι η n A B) :
    MathMeaning.EqUpTo cons ι η n (.list A) (.list B) := fun _ ho =>
  ⟨MathMeaning.list_imp h ho, MathMeaning.list_imp (fun o ho => (h o ho).symm) ho⟩

theorem MathMeanings.map_imp {cons ι η} {F G : Ty → Ty} :
    (gs : List Ty) → (os : List (Option Observation)) →
      (∀ g ∈ gs, ∀ o ∈ os, MathMeaning cons ι η (F g) o → MathMeaning cons ι η (G g) o) →
      MathMeanings cons ι η (gs.map F) os → MathMeanings cons ι η (gs.map G) os
  | [], [], _, _ => .nil
  | g :: gs, o :: os, f, h => by
    cases h with
    | cons h hs =>
      exact .cons (f g List.mem_cons_self o List.mem_cons_self h)
        (MathMeanings.map_imp gs os (fun g' hg o' ho => f g' (List.mem_cons_of_mem _ hg) o' (List.mem_cons_of_mem _ ho))
          hs)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem MathMeaning.data_imp {cons ι η n d A₁ A₂} (hlen : A₁.length = A₂.length)
    (hf : ∀ c cd, cons c = some cd → ∀ g ∈ cd.args, ∀ o, Observation.optSizeOpt o < n →
      MathMeaning cons ι η (g.subst (Ty.normTys A₁) []) o → MathMeaning cons ι η (g.subst (Ty.normTys A₂) []) o)
    {o : Option Observation} (ho : Observation.optSizeOpt o ≤ n) (hm : MathMeaning cons ι η (.data d A₁) o) :
    MathMeaning cons ι η (.data d A₂) o := by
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
      exact MathMeanings.map_imp _ _ (fun g hg x hx hm =>
        hf c cd hc g hg x (Nat.lt_of_lt_of_le (Observation.optSizeOpt_lt_data hx) ho) hm) hfs

/-- data の型の意味の同値は、型引数を代入した欄の型の意味の同値（大きさの小さい観測で）から移る。 -/
theorem MathMeaning.EqUpTo.data {cons ι η n d A₁ A₂} (hlen : A₁.length = A₂.length)
    (hf : ∀ c cd, cons c = some cd → ∀ g ∈ cd.args, ∀ o, Observation.optSizeOpt o < n →
      (MathMeaning cons ι η (g.subst (Ty.normTys A₁) []) o ↔ MathMeaning cons ι η (g.subst (Ty.normTys A₂) []) o)) :
    MathMeaning.EqUpTo cons ι η n (.data d A₁) (.data d A₂) := fun _ ho =>
  ⟨MathMeaning.data_imp hlen (fun c cd hc g hg o h => (hf c cd hc g hg o h).mp) ho,
    MathMeaning.data_imp hlen.symm (fun c cd hc g hg o h => (hf c cd hc g hg o h).mpr) ho⟩

/-! ## 欄の型の代入の合同 -/

/-- `MathMeaning.subst_congr` の言明（大きさ `m` の段）。 -/
def MathMeaning.SubstCongrAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (m : Nat) :
    Prop :=
  ∀ {As Bs : List Ty}, MathMeaning.ListEqUpTo cons ι η m As Bs → ∀ f : Ty, f.ReadPredsAt (fun _ _ => True) →
    MathMeaning.EqUpTo cons ι η m (f.subst As []) (f.subst Bs [])

/-- data の型の意味の同値を、小さい段の代入の合同から得る。 -/
theorem MathMeaning.EqUpTo.data_of_congr {cons ι η n d A₁ A₂} (hread : ConsFieldsReadable cons)
    (ih : ∀ m < n, MathMeaning.SubstCongrAt cons ι η m) (h : MathMeaning.ListEqUpTo cons ι η n A₁ A₂) :
    MathMeaning.EqUpTo cons ι η n (.data d A₁) (.data d A₂) :=
  MathMeaning.EqUpTo.data h.1 (fun c cd hc g hg o ho =>
    ih (Observation.optSizeOpt o) ho (h.norm.mono (Nat.le_of_lt ho)) g (hread c cd hc g hg) o (Nat.le_refl _))

mutual
  /-- 位置ごとに意味の同値な型を像に持つ二つの代入の環境で、読む位置に `tapp` を持たない型を生で代入した二つの型の
  意味は同値である（大きさ `n` の段。data の欄は小さい段の代入の合同 `ih` で扱う）。 -/
  theorem MathMeaning.rawBind_congr {cons ι η n} (hread : ConsFieldsReadable cons)
      (ih : ∀ m < n, MathMeaning.SubstCongrAt cons ι η m) {θ₁ θ₂ : SubstEnv}
      (hv₁ : θ₁.values = (fun i => some (.var i))) (hv₂ : θ₂.values = (fun i => some (.var i)))
      (hr : θ₁.ranges = θ₂.ranges) (hθ : ∀ i, MathMeaning.EqUpTo cons ι η n (θ₁.types i) (θ₂.types i)) :
      (f : Ty) → f.ReadPredsAt (fun _ _ => True) → MathMeaning.EqUpTo cons ι η n (f.rawBind θ₁) (f.rawBind θ₂)
    | .tvar i, _ => by simpa only [Ty.rawBind] using hθ i
    | .tapp _ _, h => h.elim
    | .refined b p, h => by
      simp only [Ty.rawBind, hv₁, hv₂, upValues_id, predBind_id]
      exact (MathMeaning.rawBind_congr hread ih hv₁ hv₂ hr hθ b h.1).refined p
    | .list b, h => by
      simp only [Ty.rawBind]
      exact (MathMeaning.rawBind_congr hread ih hv₁ hv₂ hr hθ b h).list
    | .data d as, h => by
      simp only [Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr hread ih (MathMeaning.rawBindTys_congr hread ih hv₁ hv₂ hr hθ as h)
    | .base _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ => by
      simp only [Ty.rawBind]; exact fun _ _ => Iff.rfl
    | .opaque _ _, _ | .scoped _ _ _, _ => by
      simp only [Ty.rawBind, hr]; exact fun _ _ => Iff.rfl
    | .fn _ _ _ _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _ | .map _ _, _ | .set _, _ | .dict _ _, _
    | .dependentFn _, _ | .external _ _, _ => by
      exact MathMeaning.EqUpTo.of_sort (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_congr {cons ι η n} (hread : ConsFieldsReadable cons)
      (ih : ∀ m < n, MathMeaning.SubstCongrAt cons ι η m) {θ₁ θ₂ : SubstEnv}
      (hv₁ : θ₁.values = (fun i => some (.var i))) (hv₂ : θ₂.values = (fun i => some (.var i)))
      (hr : θ₁.ranges = θ₂.ranges) (hθ : ∀ i, MathMeaning.EqUpTo cons ι η n (θ₁.types i) (θ₂.types i)) :
      (as : List Ty) → Ty.ReadPredsAtList (fun _ _ => True) as →
        MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ₁ as) (rawBindTys θ₂ as)
    | [], _ => ⟨rfl, fun i A B hA _ => by simp [rawBindTys] at hA⟩
    | a :: as, h => by
      simp only [rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.rawBind_congr hread ih hv₁ hv₂ hr hθ a h.1)
        (MathMeaning.rawBindTys_congr hread ih hv₁ hv₂ hr hθ as h.2)
end

/-- 型引数の列の代入の環境の像は、列が位置ごとに対応すれば位置ごとに対応する。 -/
theorem MathMeaning.typeEnvAt_types_eqUpTo {cons ι η n} {As Bs : List Ty}
    (h : MathMeaning.ListEqUpTo cons ι η n As Bs) (i : Nat) :
    MathMeaning.EqUpTo cons ι η n ((typeEnvAt 0 As []).types i) ((typeEnvAt 0 Bs []).types i) := by
  simp only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero, ← h.1]
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h.1 ▸ hi)]
    exact h.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (h.1 ▸ hi))
  · exact fun _ _ => Iff.rfl

/-- 構成子の欄が読む位置に `tapp` を持たないなら、位置ごとに意味の同値な型の列を代入した型の意味は同値である。
観測の大きさの強い帰納法による。 -/
theorem MathMeaning.subst_congr {cons ι η} (hread : ConsFieldsReadable cons) :
    (n : Nat) → MathMeaning.SubstCongrAt cons ι η n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  unfold MathMeaning.SubstCongrAt
  intro As Bs h f hf
  rw [Ty.subst_eq_rawBind_norm, Ty.subst_eq_rawBind_norm]
  exact (MathMeaning.rawBind_congr (θ₁ := typeEnvAt 0 As []) (θ₂ := typeEnvAt 0 Bs []) hread ih rfl rfl rfl
    (MathMeaning.typeEnvAt_types_eqUpTo h) f hf).norm

/-! ## 同じ頭の型への適用 -/

theorem MathMeaning.ListEqUpTo.headD {cons ι η n A₁ A₂} (h : MathMeaning.ListEqUpTo cons ι η n A₁ A₂) (u : Ty) :
    MathMeaning.EqUpTo cons ι η n (A₁.headD u) (A₂.headD u) := by
  cases A₁ with
  | nil =>
    cases A₂ with
    | nil => exact fun _ _ => Iff.rfl
    | cons _ _ => have := h.1; simp at this
  | cons a as =>
    cases A₂ with
    | nil => have := h.1; simp at this
    | cons b bs => exact h.2 0 a b rfl rfl

/-- 同じ頭の型に、位置ごとに意味の同値な型引数の列を当てた二つの型（`rawApply`）の意味は同値である。 -/
theorem MathMeaning.rawApply_congr {cons ι η n} (hread : ConsFieldsReadable cons) {A₁ A₂ : List Ty}
    (h : MathMeaning.ListEqUpTo cons ι η n A₁ A₂) :
    (X : Ty) → MathMeaning.EqUpTo cons ι η n (rawApply X A₁) (rawApply X A₂)
  | .ctor (.data d) => by
    simp only [rawApply]
    exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m) h
  | .ctor .list => by
    simp only [rawApply]
    exact (h.headD _).list
  | .refined a q => by
    simp only [rawApply]
    exact (MathMeaning.rawApply_congr hread h a).refined q
  | .tvar _ | .ctor .set | .ctor .map | .ctor .reference | .ctor .lazy =>
    MathMeaning.EqUpTo.of_sort (by simp [rawApply, Ty.sort?]) (by simp [rawApply, Ty.sort?])
      (by simp [rawApply, Ty.sort?]) (by simp [rawApply, Ty.refinementPredicates])
      (by simp [rawApply, Ty.refinementPredicates])
  | .base _ | .opaque _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _
  | .map _ _ | .set _ | .bytes | .dict _ _ | .dependentFn _ | .external _ _ | .data _ _ | .list _
  | .tapp _ _ | .scoped _ _ _ | .pathBases | .scopePattern _ => by
    simp only [rawApply]; exact fun _ _ => Iff.rfl

/-! ## 同じ代入の環境での、二つの述語の写し -/

theorem MathMeaning.EqUpTo.of_iff {cons ι η n A B} (h : ∀ o, MathMeaning cons ι η A o ↔ MathMeaning cons ι η B o) :
    MathMeaning.EqUpTo cons ι η n A B := fun o _ => h o

mutual
  /-- 同じ代入の環境 `θ` で、篩の述語を二つの写し `F₁`・`F₂` で写してから生で代入した二つの型の意味は、読む位置
  （型変数の適用の引数を含む）の述語の二つの写しの読みがそろえば同値である。 -/
  theorem MathMeaning.rawBind_same_iff {cons ι η} (hread : ConsFieldsReadable cons) {F₁ F₂ : Pred → Pred}
      (hF₁ : Pred.MapsConjuncts F₁) (hF₂ : Pred.MapsConjuncts F₂) {θ : SubstEnv}
      (hv : θ.values = (fun i => some (.var i))) :
      (a : Ty) → a.ReadPredsAtT (BindPredsAgree cons ι η F₁ F₂ θ θ) → ∀ o,
        (MathMeaning cons ι η ((a.mapPreds F₁).rawBind θ) o ↔ MathMeaning cons ι η ((a.mapPreds F₂).rawBind θ) o)
    | .tvar _, _, _ => by simp only [Ty.mapPreds, Ty.rawBind]
    | .tapp i as, h, o => by
      simp only [Ty.mapPreds, Ty.rawBind]
      exact MathMeaning.rawApply_congr (n := Observation.optSizeOpt o) hread
        (MathMeaning.rawBindTys_same hread hF₁ hF₂ hv as h _) (θ.types i) o (Nat.le_refl _)
    | .data d as, h, o => by
      simp only [Ty.mapPreds, Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr (n := Observation.optSizeOpt o) hread
        (fun m _ => MathMeaning.subst_congr hread m) (MathMeaning.rawBindTys_same hread hF₁ hF₂ hv as h _) o
        (Nat.le_refl _)
    | .list b, h, o => by
      simp only [Ty.mapPreds, Ty.rawBind]
      exact MathMeaning.EqUpTo.list (n := Observation.optSizeOpt o)
        (MathMeaning.EqUpTo.of_iff (MathMeaning.rawBind_same_iff hread hF₁ hF₂ hv b h)) o (Nat.le_refl _)
    | .refined b p, h, o => by
      have ihb := MathMeaning.rawBind_same_iff hread hF₁ hF₂ hv b h.1 o
      simp only [Ty.mapPreds, Ty.rawBind, hv, upValues_id, predBind_id]
      rw [MathMeaning.refined_iff, MathMeaning.refined_iff, hF₁ p, hF₂ p]
      constructor
      · rintro ⟨h1, hq⟩
        refine ⟨ihb.mp h1, fun r hr => ?_⟩
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hr
        have hs : MathShape cons ι η ((b.mapPreds F₁).rawBind θ).norm.core o := by
          cases h1 with | mk hs _ => exact hs
        exact (h.2 q hq' o (.inl hs)).mp (hq (F₁ q) (List.mem_map_of_mem hq'))
      · rintro ⟨h2, hq⟩
        refine ⟨ihb.mpr h2, fun r hr => ?_⟩
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hr
        have hs : MathShape cons ι η ((b.mapPreds F₂).rawBind θ).norm.core o := by
          cases h2 with | mk hs _ => exact hs
        exact (h.2 q hq' o (.inr hs)).mpr (hq (F₂ q) (List.mem_map_of_mem hq'))
    | .base _, _, _ | .opaque _ _, _, _ | .bytes, _, _ | .ctor _, _, _ | .scoped _ _ _, _, _ | .pathBases, _, _
    | .scopePattern _, _, _ => by simp only [Ty.mapPreds]
    | .fn _ _ _ _, _, o | .reference _, _, o | .lazy _, _, o | .cont _ _ _, _, o | .map _ _, _, o | .set _, _, o
    | .dict _ _, _, o | .dependentFn _, _, o | .external _ _, _, o =>
      MathMeaning.EqUpTo.of_sort (n := Observation.optSizeOpt o) (by simp [Ty.mapPreds, Ty.rawBind, Ty.sort?])
        (by simp [Ty.mapPreds, Ty.rawBind, Ty.sort?]) (by simp [Ty.mapPreds, Ty.rawBind, Ty.sort?])
        (by simp [Ty.mapPreds, Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.mapPreds, Ty.rawBind, Ty.refinementPredicates]) o (Nat.le_refl _)
  theorem MathMeaning.rawBindTys_same {cons ι η} (hread : ConsFieldsReadable cons) {F₁ F₂ : Pred → Pred}
      (hF₁ : Pred.MapsConjuncts F₁) (hF₂ : Pred.MapsConjuncts F₂) {θ : SubstEnv}
      (hv : θ.values = (fun i => some (.var i))) :
      (as : List Ty) → Ty.ReadPredsAtListT (BindPredsAgree cons ι η F₁ F₂ θ θ) as → ∀ n,
        MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ (Ty.mapPredsTys F₁ as)) (rawBindTys θ (Ty.mapPredsTys F₂ as))
    | [], _, _ => ⟨rfl, fun i A B hA _ => by simp [Ty.mapPredsTys] at hA⟩
    | a :: as, h, n => by
      simp only [Ty.mapPredsTys, rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.EqUpTo.of_iff (MathMeaning.rawBind_same_iff hread hF₁ hF₂ hv a h.1))
        (MathMeaning.rawBindTys_same hread hF₁ hF₂ hv as h.2 n)
end

/-! ## 署名に型引数を当てて代入した型の意味（読む位置の型変数の適用を許す形） -/

/-- `MathMeaning.substWithSigs_iff` の、位置の条件を `Ty.ReadPredsAtT` にした形。読む位置に型変数の適用があってよい。
二つの読みはどちらも同じ環境 `typeEnvAt 0 ts []` で代入するので、型変数の適用の頭の型は同じである。 -/
theorem MathMeaning.substWithSigs_iff_T {cons} (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty} {o : Option Observation}
    (hGa : (a.substWithSigs ts).AllPredsNoTVar) (ha : a.ReadPredsAtT (SubstWithSigsAligned cons ι η ts)) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning cons ι η (a.substWithSigs ts) o := by
  have hG := Ty.allPredsNoTVar_family hcons
  have hap : (ι.withTypeArgs (Ty.typeArgSorts ts)).apply = ι.apply := rfl
  have h1 : a.subst ts [] = ((a.mapPreds id).rawBind (typeEnvAt 0 ts [])).norm := by
    rw [Ty.mapPreds_of_id (F := id) (fun _ => rfl), Ty.subst_eq_rawBind_norm]
  have h2 : a.substWithSigs ts =
      ((a.mapPreds (Pred.substTypeAt 0 (ts.map Ty.erase))).rawBind (typeEnvAt 0 ts [])).norm := by
    rw [Ty.substWithSigs, Ty.subst_eq_rawBind_norm]; rfl
  have hA : a.ReadPredsAtT (BindPredsAgree cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η id
      (Pred.substTypeAt 0 (ts.map Ty.erase)) (typeEnvAt 0 ts []) (typeEnvAt 0 ts [])) := by
    refine Ty.ReadPredsAtT.mono (fun b q hq o hs => ?_) a ha
    obtain ⟨hc, hal⟩ := hq
    have hb1 : (b.subst ts []).norm.core = ((b.mapPreds id).rawBind (typeEnvAt 0 ts [])).norm.core := by
      rw [Ty.mapPreds_of_id (F := id) (fun _ => rfl), Ty.subst_eq_rawBind_norm, Ty.norm_idem]
    have hb2 : (b.substWithSigs ts).norm.core =
        ((b.mapPreds (Pred.substTypeAt 0 (ts.map Ty.erase))).rawBind (typeEnvAt 0 ts [])).norm.core := by
      rw [Ty.substWithSigs, Ty.subst_eq_rawBind_norm, Ty.norm_idem]; rfl
    have hal' := hal o (by rw [hb1, hb2]; exact hs)
    show q.interpret _ _ = true ↔ (q.substTypeAt 0 (ts.map Ty.erase)).interpret _ _ = true
    rw [Pred.interpret_substTypeAt_withTypeArgs hc hal']
  have hmid : MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.substWithSigs ts) o := by
    rw [h1, h2, MathMeaning.norm_iff, MathMeaning.norm_iff]
    exact MathMeaning.rawBind_same_iff hread Pred.mapsConjuncts_id (Pred.mapsConjuncts_substTypeAt 0 _) rfl a hA o
  rw [hmid]
  exact ⟨MathMeaning.tvarIrrel hG hap hGa, MathMeaning.tvarIrrel hG hap.symm hGa⟩

/-- 前の形 `MathMeaning.substWithSigs_iff` は新しい形の系である（位置の条件を `Ty.ReadPredsAt.toT` で移す）。 -/
theorem MathMeaning.substWithSigs_iff_of_T {cons} (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {a : Ty} {o : Option Observation}
    (hGa : (a.substWithSigs ts).AllPredsNoTVar) (ha : a.ReadPredsAt (SubstWithSigsAligned cons ι η ts)) :
    MathMeaning cons (ι.withTypeArgs (Ty.typeArgSorts ts)) η (a.subst ts []) o ↔
      MathMeaning cons ι η (a.substWithSigs ts) o :=
  MathMeaning.substWithSigs_iff_T hcons hread hGa (Ty.ReadPredsAt.toT a ha)

/-! ## 例: 読む位置に型変数の適用を持つ型 -/

namespace TappMeaningExample

/-- 型変数 0 に `Integer{v | 0 <= v}` を当てた型（`F[Integer{v | 0 <= v}]`）。 -/
def appTy : Ty := .tapp 0 [.refined (.base .integer) (.le (.integer 0) (.var 0))]

/-- 前の条件は型変数の適用で偽であり、新しい条件は `P = fun _ _ => True` で真である。 -/
theorem appTy_readPreds : ¬ appTy.ReadPredsAt (fun _ _ => True) ∧ appTy.ReadPredsAtT (fun _ _ => True) :=
  ⟨fun h => h, Ty.readPredsAtT_true _⟩

/-- 引数の篩が署名を持たないので、新しい位置の条件はどの型引数でも成り立つ（前の条件は成り立たない）。 -/
theorem appTy_aligned (ι : SymbolModel) (η : ObservationEnvModel) (ts : List Ty) :
    appTy.ReadPredsAtT (SubstWithSigsAligned (fun _ => none) ι η ts) := by
  simp only [appTy, Ty.ReadPredsAtT, Ty.ReadPredsAtListT, Pred.conjuncts, List.mem_singleton, forall_eq, and_true,
    true_and]
  refine ⟨?_, fun o _ => ?_⟩
  · simp [Pred.substTypeAt, Pred.mapSigs, Term.mapSigs, Pred.AllSigs, Term.AllSigs]
  · simp [Pred.TVarArgsAligned, Term.TVarArgsAligned]

/-- 型変数 0 を `List` の構成子で具体化した型の意味の同値（構成子の無い表）。 -/
theorem appTy_list_iff (ι : SymbolModel) (η : ObservationEnvModel) (o : Option Observation)
    (hGa : (appTy.substWithSigs [.ctor .list]).AllPredsNoTVar) :
    MathMeaning (fun _ => none) (ι.withTypeArgs (Ty.typeArgSorts [.ctor .list])) η (appTy.subst [.ctor .list] []) o ↔
      MathMeaning (fun _ => none) ι η (appTy.substWithSigs [.ctor .list]) o :=
  MathMeaning.substWithSigs_iff_T ConsFieldsNoTVar.noCons ConsFieldsReadable.noCons hGa (appTy_aligned ι η _)

end TappMeaningExample

end Benitoite.Release.Refinement
