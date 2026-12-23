import Benitoite.Release.Refinement.Surface.ReflectGuideAgree
import Benitoite.Release.Refinement.Surface.CheckMaterials

/-!
# 本体の写しと型付けの、一方向の位置の対応と相互再帰の言明

本体の写し（`Expr.reflectCases?`）の結果と、型付けの検査器（`Check.checkExprAt`）が式に与える型の対応を、次の形で扱う。

- 一方向の位置の対応 `SlotCompatible actual expected`: 移し先 `expected` が観測を持つ位置（`.fixed`・`.tvar`）なら、
  型変数の番号まで含めて同じ位置である。移し先が `.unobserved` なら条件を置かない。部分型の導出は、下の型と上の型の
  位置をこの関係で結ぶ（`Ty.LeQ.reflectSlot_compatible`。`scoped o k ix ≤ opaque o ix` では、上の型の位置が
  `.unobserved` で、位置の完全な一致は成り立たない）。値の安全（`ReflectValue.Safe`）は、この関係で移し先の型へ移る。
- 見える局所の対応 `ReflectVisibleLocalsAgree`: 長さが等しく、文脈に型がある位置ごとに、写しの環境の同じ位置の型と
  sort の位置が等しい。定数の式（`E_Const`）の検査は文脈の局所を全て隠す（`Γ.map fun _ => none`）ので、全ての位置に
  型を求める対応（`ReflectLocalsAgree`）は渡せないが、見える位置だけの対応は隠しても保たれる。
- 相互再帰の言明: 式・ブロック・腕・式の列について、宣言の対応、見える局所の対応、環境の安全、断片の条件
  （`reflectOk`。末尾の位置は検査の位置 `.tail` と合わせる）、検査の支持、経路の安全、検査の成功、写しの成功から、
  写しの結果の安全と、検査の型への一方向の位置の対応（`ReflectTypedResult`）を得る。
- 案内の層: 写しは包摂と篩の導入の層（`E_Sub`・`E_Refine`・`B_Sub`）を外した案内を読む。層を外した案内について
  言明が成り立てば、層を持つ案内についても成り立つ（`Expr.ReflectTypedAt.of_peeled`・`Block.ReflectTypedAt.of_peeled`）。
- 基本の場合: 括弧、式のブロック、ブロックの最後の式、末尾の `return`、局所の参照（見える局所の対応と `E_Local` の検査
  から）。子の言明は、子の写しの成功を取り出したその場で、実際の子の案内・文脈・環境に当てる。
-/

namespace Benitoite.Release.Refinement

/-- 型の sort の位置は、正規化で変わらない。 -/
theorem Ty.reflectSlot_norm : (a : Ty) → a.norm.reflectSlot = a.reflectSlot
  | .refined a p => by
      show (Ty.refineNorm a.norm p).reflectSlot = a.reflectSlot
      rw [Ty.reflectSlot_refineNorm, Ty.reflectSlot_norm a]
  | .dependentFn t => by
      show (Ty.foldFn (Tel.norm t)).reflectSlot = _
      unfold Ty.foldFn
      split <;> rfl
  | .tvar _ => rfl
  | .base _ => rfl
  | .opaque _ _ => rfl
  | .data _ _ => rfl
  | .list _ => rfl
  | .fn _ _ _ _ => rfl
  | .reference _ => rfl
  | .lazy _ => rfl
  | .cont _ _ _ => rfl
  | .map _ _ => rfl
  | .set _ => rfl
  | .bytes => rfl
  | .dict _ _ => rfl
  | .tapp _ _ => rfl
  | .ctor _ => rfl
  | .external _ _ => rfl
  | .scoped _ _ _ => rfl
  | .pathBases => rfl
  | .scopePattern _ => rfl

/-- `Ty.sortSlot` は型変数の位置を返さない。 -/
theorem Ty.sortSlot_ne_tvar (a : Ty) (i : Nat) : a.sortSlot ≠ .tvar i := by
  unfold Ty.sortSlot
  split <;> (intro h; cases h)

/-- 部分型の上の型の位置が型変数 `i` なら、下の型も同じ型変数 `i` の位置を持つ。導出を辿る（篩の層は位置を変えず、
構造の規則と `scoped_forget` の上の型は型変数の位置を持たない）。 -/
theorem Ty.LeQ.reflectSlot_tvar {P : Program} {Γ : Ctx} {Φ : List Pred} {a b : Ty} {i : Nat}
    (h : Ty.LeQ P Γ Φ a b) (hb : b.reflectSlot = .tvar i) : a.reflectSlot = .tvar i := by
  match h with
  | .refl => exact hb
  | .convert he => rw [← Ty.reflectSlot_norm a, he, Ty.reflectSlot_norm]; exact hb
  | .trans h g => exact h.reflectSlot_tvar (g.reflectSlot_tvar hb)
  | .forget => exact hb
  | .introduce _ _ => exact hb
  | .refine h .. => exact h.reflectSlot_tvar hb
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ | .dependentFn _ | .scoped _ | .scoped_forget =>
      exact (Ty.sortSlot_ne_tvar _ i hb).elim

/-! ## 一方向の位置の対応 -/

/-- 一方向の位置の対応: 移し先 `expected` が観測を持つ位置なら、`actual` は同じ位置である（型変数は番号まで同じ）。 -/
def SlotCompatible (actual expected : SortSlot) : Prop := expected ≠ .unobserved → actual = expected

theorem SlotCompatible.refl (σ : SortSlot) : SlotCompatible σ σ := fun _ => rfl

theorem SlotCompatible.of_eq {σ τ : SortSlot} (h : σ = τ) : SlotCompatible σ τ := fun _ => h

theorem SlotCompatible.trans {σ τ υ : SortSlot} (h1 : SlotCompatible σ τ) (h2 : SlotCompatible τ υ) :
    SlotCompatible σ υ := by
  intro hu
  have h := h2 hu
  subst h
  exact h1 hu

/-- 移し先が観測を持たない位置なら、どの位置からも移せる。 -/
theorem SlotCompatible.to_unobserved (σ : SortSlot) : SlotCompatible σ .unobserved := fun h => (h rfl).elim

/-- 部分型の下の型と上の型の位置は、一方向の対応を持つ（固定の sort は `Ty.LeQ.reflectSlot_fixed`、型変数は
`Ty.LeQ.reflectSlot_tvar`）。 -/
theorem Ty.LeQ.reflectSlot_compatible {P : Program} {Γ : Ctx} {Φ : List Pred} {a b : Ty}
    (h : Ty.LeQ P Γ Φ a b) : SlotCompatible a.reflectSlot b.reflectSlot := by
  intro hb
  cases hs : b.reflectSlot with
  | fixed s => exact h.reflectSlot_fixed hs
  | tvar i => exact h.reflectSlot_tvar hs
  | unobserved => exact absurd hs hb

namespace Surface
open Check CheckAdmissible

/-- 値の安全は、一方向の位置の対応で移し先の型へ移る。移し先が観測を持たない位置なら、項を持つ値は項の
`TypeArgsSafe` を保ち（`SlotIn` は真）、項を持たない値は位置が `.unobserved` である。 -/
theorem ReflectValue.Safe.of_compatible {S : List SortSlot} {t : Option Term} {a b : ErasedTy}
    (h : ReflectValue.Safe S (t, a)) (hc : SlotCompatible a.reflectSlot b.reflectSlot) : ReflectValue.Safe S (t, b) := by
  by_cases hu : b.reflectSlot = .unobserved
  · cases t with
    | none => exact hu
    | some t =>
      refine ⟨h.1, ?_⟩
      show t.SlotIn S b.reflectSlot
      rw [hu]
      trivial
  · exact h.of_reflectSlot_eq (hc hu)

/-- 写しの結果の全ての場合の値の型が、位置 `σ` へ一方向の対応を持つ。 -/
def ReflectSlotOut.AtExpectedSlot (o : ReflectSlotOut) (σ : SortSlot) : Prop :=
  ∀ c ∈ o.cases, SlotCompatible c.2.2.reflectSlot σ

/-- 一方向の対応は、移し先が観測を持つときの完全な一致と同じである。 -/
theorem ReflectSlotOut.atExpectedSlot_iff {o : ReflectSlotOut} {σ : SortSlot} :
    o.AtExpectedSlot σ ↔ (σ ≠ .unobserved → o.AtSlot σ) :=
  ⟨fun h hu c hc => h c hc hu, fun h c hc hu => h hu c hc⟩

theorem ReflectSlotOut.AtSlot.atExpected {o : ReflectSlotOut} {σ : SortSlot} (h : o.AtSlot σ) : o.AtExpectedSlot σ :=
  fun c hc _ => h c hc

/-- 結果の一方向の対応を、検査の型から部分型の上の型へ移す。 -/
theorem ReflectSlotOut.AtExpectedSlot.weaken {o : ReflectSlotOut} {a b : Ty}
    (h : o.AtExpectedSlot a.erase.reflectSlot) (hc : SlotCompatible a.reflectSlot b.reflectSlot) :
    o.AtExpectedSlot b.erase.reflectSlot := by
  intro c hc'
  have h1 := h c hc'
  rw [ErasedTy.reflectSlot_erase] at h1 ⊢
  exact h1.trans hc

/-- 束縛する式の写しの結果が安全で、注釈の型 `t` へ一方向の位置の対応を持てば、各場合の項を `t` で積んだ環境は安全で
ある（`bind` の続き、`match` の腕の前に積む環境。`scoped` の値を `opaque` の注釈で束縛する場合を含む）。 -/
theorem ReflectTermEnv.Safe.push_cases_compatible {S : List SortSlot} {E : ReflectTermEnv} {o : ReflectSlotOut} {t : Ty}
    (hE : E.Safe S) (ho : ReflectSlotOut.Safe S o) (hat : o.AtExpectedSlot t.erase.reflectSlot) :
    ∀ c ∈ o.cases, (E.push c.2.1 t).Safe S :=
  fun c hc => hE.push ((ho.1 c hc).2.of_compatible (hat c hc))

/-- 照合する値が安全で、照合に使う型へ一方向の位置の対応を持てば、パターンの照合の条件と束縛は安全である。 -/
theorem Pattern.reflectMatch?_safe_of_compatible {S : List SortSlot} (B : ReflectBodyEnv) {pat : Pattern}
    {s : Option Term} {a : ErasedTy} {b : Ty} {r : Pred × List (Option Term × Ty)} (h : ReflectValue.Safe S (s, a))
    (hc : SlotCompatible a.reflectSlot b.erase.reflectSlot) (hm : Pattern.reflectMatch? B s b pat = some r) :
    Pred.TypeArgsSafe S r.1 ∧ ReflectBindsSafe S r.2 :=
  Pattern.reflectMatch?_safe B pat s b r (h.of_compatible hc) hm

/-! ## 包摂と篩の導入の層の検査 -/

/-- 包摂の層（`E_Sub`）の検査の成功: 子は案内の型 `h.ty 0` で検査され、子の型の位置は検査の型の位置へ一方向の対応を
持つ（型と案内の有限の支持の下で、`subtype` の成功は部分型である）。 -/
theorem Check.checkExprAt_sub_compatible {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true) :
    Check.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧
      SlotCompatible (h.ty 0).reflectSlot a.reflectSlot := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, (Check.subtype_sound (hh.ty 0) ha hh hc.2.2.1).reflectSlot_compatible⟩

/-- 篩の導入の層（`E_Refine`）の検査の成功: 子は基の型 `h.ty 0` で検査され、検査の型は篩を付けた基の型なので、位置は
等しい（型と案内の有限の支持の下で、`rawTyEq` の成功は型の等しさである）。 -/
theorem Check.checkExprAt_refine_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true) :
    Check.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧
      (h.ty 0).reflectSlot = a.reflectSlot := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · split at hc
    · simp only [Bool.and_eq_true] at hc
      have heq := (CheckCompare.rawTyEq_spec
        (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
      refine ⟨hc.2.1, ?_⟩
      rw [← heq]
      rfl
    · simp at hc
  · simp at hc

/-- ブロックの包摂の層（`B_Sub`）の検査の成功。 -/
theorem Check.checkBlockAt_sub_compatible {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true) :
    Check.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧
      SlotCompatible (h.ty 0).reflectSlot a.reflectSlot := by
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true] at hc
  exact ⟨hc.1, (Check.subtype_sound (hh.ty 0) ha hh hc.2.1).reflectSlot_compatible⟩

/-! ## 案内の層を外すこと -/

theorem Check.Guide.reflectPeel_idem (g : Guide) : g.reflectPeel.reflectPeel = g.reflectPeel := by
  rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr, hg, he⟩
  · rw [he, he]
  · rw [he]
    exact Check.Guide.reflectPeel_idem g'
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

theorem Check.Guide.reflectChildren_peel (g : Guide) (rules : List Rule) (n : Nat) :
    g.reflectPeel.reflectChildren rules n = g.reflectChildren rules n := by
  unfold Check.Guide.reflectChildren
  rw [Check.Guide.reflectPeel_idem]

/-! ## 見える局所の対応 -/

/-- 型付けの文脈 `Γ` と写しの環境の局所の列 `L` の、見える位置だけの対応: 長さが等しく、文脈に型がある位置ごとに、
同じ位置の局所の型と sort の位置が等しい。隠した位置（`none`）には条件を置かない。 -/
def ReflectVisibleLocalsAgree (Γ : Ctx) (L : List (Option Term × Ty)) : Prop :=
  Γ.length = L.length ∧
    ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → ∃ x : Option Term × Ty, L[i]? = some x ∧ x.2.reflectSlot = a.reflectSlot

theorem ReflectLocalsAgree.visible {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectLocalsAgree Γ L) :
    ReflectVisibleLocalsAgree Γ L :=
  ⟨h.length.symm, fun _ a ha => h.of_ctx (b := a) (by rw [ha]; rfl)⟩

/-- 定数の式の検査の文脈（局所を全て隠す）でも、見える位置だけの対応は保たれる。 -/
theorem ReflectVisibleLocalsAgree.hide {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectVisibleLocalsAgree Γ L) :
    ReflectVisibleLocalsAgree (Γ.map fun _ => (none : Option Ty)) L := by
  refine ⟨by rw [List.length_map]; exact h.1, fun i a ha => ?_⟩
  rw [List.getElem?_map] at ha
  cases hg : Γ[i]? with
  | none => simp [hg] at ha
  | some o => simp [hg] at ha

/-- 値の名前空間のずらしで、見える位置の対応は保たれる。 -/
theorem ReflectVisibleLocalsAgree.shift {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectVisibleLocalsAgree Γ L)
    (k c : Nat) : ReflectVisibleLocalsAgree (Γ.map (Option.map (Ty.shiftV k c))) L := by
  refine ⟨by rw [List.length_map]; exact h.1, fun i a ha => ?_⟩
  rw [List.getElem?_map] at ha
  cases hg : Γ[i]? with
  | none => simp [hg] at ha
  | some o =>
    rw [hg] at ha
    cases o with
    | none => simp at ha
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at ha
      subst ha
      obtain ⟨x, hx, hs⟩ := h.2 i b hg
      exact ⟨x, hx, by rw [hs, Ty.reflectSlot_shiftV]⟩

/-- 全ての位置が対応する列を前に足す。 -/
theorem ReflectVisibleLocalsAgree.append {A Γ : Ctx} {B L : List (Option Term × Ty)} (hA : ReflectLocalsAgree A B)
    (h : ReflectVisibleLocalsAgree Γ L) : ReflectVisibleLocalsAgree (A ++ Γ) (B ++ L) := by
  have hl := hA.length
  refine ⟨by rw [List.length_append, List.length_append, h.1, hl], fun i a ha => ?_⟩
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left hi] at ha
    obtain ⟨x, hx, hs⟩ := hA.of_ctx (b := a) (by rw [ha]; rfl)
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hx, hs⟩
  · rw [List.getElem?_append_right (by omega)] at ha
    obtain ⟨x, hx, hs⟩ := h.2 _ a ha
    refine ⟨x, ?_, hs⟩
    rw [List.getElem?_append_right (by omega), hl]
    exact hx

/-- 局所を一つ積む（`bind` は注釈の型、`matchE` は案内の照合する値の型を、型付けと写しの両方で積む）。 -/
theorem ReflectVisibleLocalsAgree.extend {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectVisibleLocalsAgree Γ L)
    (t : Option Term) (a : Ty) : ReflectVisibleLocalsAgree (Γ.extend a) ((t, a) :: L) := by
  have h1 : ReflectLocalsAgree [some (a.shiftV 1 0)] [(t, a)] := by
    unfold ReflectLocalsAgree
    simp [Ty.reflectSlot_shiftV]
  show ReflectVisibleLocalsAgree ([some (a.shiftV 1 0)] ++ Γ.map (Option.map (Ty.shiftV 1 0))) ([(t, a)] ++ L)
  exact ReflectVisibleLocalsAgree.append h1 (h.shift 1 0)

theorem ReflectVisibleLocalsAgree.push {Γ : Ctx} {E : ReflectTermEnv} (h : ReflectVisibleLocalsAgree Γ E.locals)
    (t : Option Term) (a : Ty) : ReflectVisibleLocalsAgree (Γ.extend a) (E.push t a).locals :=
  h.extend t a

/-- パターンの束縛を積む: 文脈は `bindParams Γ δ`、写しの環境は `E.pushAll bs`。束縛の型の列 `δ` と束縛の列 `bs` の
型が位置ごとに同じ sort の位置を持つことを仮定に置く（構成子・record・リストのパターンの対応は導いていない）。 -/
theorem ReflectVisibleLocalsAgree.pushAll {Γ : Ctx} {E : ReflectTermEnv} (h : ReflectVisibleLocalsAgree Γ E.locals)
    {δ : List Ty} {bs : List (Option Term × Ty)} (hδ : δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot) :
    ReflectVisibleLocalsAgree (bindParams Γ δ) (E.pushAll bs).locals := by
  have hA : ReflectLocalsAgree (δ.reverse.map fun a => some (a.shiftV δ.length 0)) bs.reverse := by
    unfold ReflectLocalsAgree
    have e1 : (δ.reverse.map (fun a => some (a.shiftV δ.length 0))).map (Option.map Ty.reflectSlot) =
        ((δ.map Ty.reflectSlot).map some).reverse := by
      rw [List.map_map, List.map_reverse, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      simp [Ty.reflectSlot_shiftV]
    have e2 : bs.reverse.map (fun x => some x.2.reflectSlot) = ((bs.map fun x => x.2.reflectSlot).map some).reverse := by
      rw [List.map_reverse, List.map_map]
      rfl
    rw [e1, e2, hδ]
  unfold bindParams
  rw [ReflectTermEnv.pushAll_locals]
  exact ReflectVisibleLocalsAgree.append hA (h.shift _ _)

/-- `.local i` の写しの結果の位置（見える局所の対応の版）: 文脈の位置 `i` に型 `b` があれば、写しの全ての場合の値の
型は `b` の sort の位置を持つ。 -/
theorem Expr.reflectCases?_local_atSlot_visible {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {i : Nat}
    {g : Guide} {o : ReflectSlotOut} {Γ : Ctx} {b : Ty} (hA : ReflectVisibleLocalsAgree Γ E.locals)
    (hb : Γ[i]? = some (some b)) (h : (Expr.local i).reflectCases? B E path g = some o) :
    o.AtSlot b.erase.reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨⟨t, a⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    obtain ⟨x, hx', hs⟩ := hA.2 i b hb
    rw [hx] at hx'
    cases hx'
    intro c hc
    rw [reflectTermCases_type c hc]
    simp only [ErasedTy.reflectSlot_erase]
    exact hs
  · cases h

/-! ## 相互再帰の言明 -/

/-- 写しの結果が、型付けの型 `a` について満たす性質: 結果は安全で、全ての場合の値の型は `a` の位置へ一方向の対応を
持つ。 -/
def ReflectTypedResult (S : List SortSlot) (a : Ty) (o : ReflectSlotOut) : Prop :=
  ReflectSlotOut.Safe S o ∧ o.AtExpectedSlot a.erase.reflectSlot

/-- 写しの環境の宣言と、型付けの入力の宣言の対応: 写しが読む `@reflect` の関数の型（`sigOf`）と構成子の data と型
パラメータの数（`conOf`）は、型付けの入力の宣言の表（`q.D.funs`・`q.D.cons`）にある同じ名前の宣言のものであり、本体の
写しが読む構成子の宣言（`B.cons`）は型付けの入力と同じである。実入口では、入力を材料から作る（`Materials.input` は
`D` をプログラムの宣言 `Program.declarations` に信頼する宣言を補って作る）ことから得る見込みである。型付けの検査
（`CheckTables.checkProgram`）だけからは得られない（検査は入力の `D` とプログラムの表の一致を確かめない）。 -/
structure ReflectDeclsAgree (q : Check.Input) (B : ReflectBodyEnv) (E : ReflectTermEnv) : Prop where
  sigs : ∀ f sig, E.sigOf f = some sig → ∃ d : FunDecl, q.D.funs f = some d ∧
    d.tparams.length = sig.ntys ∧ d.params = sig.params ∧ d.ret = sig.ret
  cons : ∀ c dn n tys, E.conOf c = some (dn, n, tys) → ∃ cd : ConDecl, q.D.cons c = some cd ∧ cd.data = dn ∧ cd.ntys = n
  bodyCons : B.cons = q.D.cons

/-- 検査の支持: 文脈・関数の結果の型・検査の型・案内が、型付けの入力の原子の有限の集まりの上にある（検査の比較
`rawTyEq` と部分型の証明書の検査を型の等しさと部分型として読むための条件）。 -/
structure CheckSupportForReflection (q : Check.Input) (Γ : Ctx) (R : Option Ty) (a : Ty) (g : Guide) : Prop where
  ctx : CheckFormation.CtxSupport q.formation.atoms Γ
  ret : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms)
  ty : a.Support (· ∈ q.formation.atoms)
  guide : g.Support q.formation.atoms

/-- 式の言明の、一つの入力・文脈・型・案内についての形。断片の条件の末尾は、検査の位置が `.tail` であることと合わせる
（`E_ReturnTail` は `.tail` の位置でだけ通り、`E_ReturnOther` を写しの対象から除く）。 -/
def Expr.ReflectTypedAt (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (e : Expr) (q : Check.Input)
    (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path' : List Nat) (a : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (g : Guide) : Prop :=
  ∀ o, ReflectDeclsAgree q B E → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    e.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R a g → Check.ExprSupport q e →
    (∀ x ∈ path, Pred.TypeArgsSafe S x) → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → ReflectTypedResult S a o

/-- 本体の写しの相互再帰の、式の言明: 全ての入力・文脈・位置・型・環境・経路・案内について、`Expr.ReflectTypedAt`。入力を
量化するのは、定数の式の検査が証明の上限を替えた入力（`q.forConstant`）で子を検査するためである。 -/
def Expr.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (e : Expr) : Prop :=
  ∀ q rows Δ C Γ Φ R p path' a ε E path g, Expr.ReflectTypedAt S B Renv e q rows Δ C Γ Φ R p path' a ε E path g

/-- ブロックの言明の、一つの入力・文脈・型・案内についての形。 -/
def Block.ReflectTypedAt (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (b : Block) (q : Check.Input)
    (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path' : List Nat) (a : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (g : Guide) : Prop :=
  ∀ o, ReflectDeclsAgree q B E → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    b.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R a g → Check.BlockSupport q b →
    (∀ x ∈ path, Pred.TypeArgsSafe S x) → Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → ReflectTypedResult S a o

/-- 本体の写しの相互再帰の、ブロックの言明。 -/
def Block.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (b : Block) : Prop :=
  ∀ q rows Δ C Γ Φ R p path' a ε E path g, Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g

/-- 本体の写しの相互再帰の、腕の列の言明: 型付けは照合する値の型 `sa`・結果の型 `b` で腕の列を検査し、写しは照合する
値の項 `st` と型 `sr` で腕の列を写す。照合する値は安全で、`sr` の位置は `sa` の位置へ一方向の対応を持つ（`matchE` では、
型付けは `(h.ty 0).shiftV 1 0`、写しは `h.ty 0` を使う）。腕を除く条件 `excl` の項も安全とする。 -/
def Arms.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (arms : Arms) : Prop :=
  ∀ (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
    (p : Position) (path' : List Nat) (sa b : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (st : Option Term)
    (sr : Ty) (excl : Pred) (g : Guide) (o : ReflectSlotOut),
    ReflectDeclsAgree q B E → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    arms.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R b g →
    CheckSource.ArmsSupport q.formation q.B arms → (∀ x ∈ path, Pred.TypeArgsSafe S x) → Pred.TypeArgsSafe S excl →
    ReflectValue.Safe S (st, sr.erase) → SlotCompatible sr.reflectSlot sa.reflectSlot →
    Check.checkArmsAt q rows Δ C Γ Φ R p path' arms sa b ε g = true →
    arms.reflectCases? B E path st sr excl g = some o → ReflectTypedResult S b o

/-- 本体の写しの相互再帰の、式の列の言明: 列の各式が式の言明を持つ（各式の言明は、その式の断片の条件と検査の成功を
前提に持つので、`String.matches` のパターンの位置のように通常の断片の判定を省いた式にも条件を課さない）。 -/
def Exprs.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (es : Exprs) : Prop :=
  ∀ e ∈ es.reflectList, e.ReflectTyped S B Renv

/-! ### 案内の層 -/

/-- 写しが、案内の層を外した案内だけを読む（`reflectChildren` と `reflectPeel` だけで案内を読む式）。 -/
def Expr.ReflectReadsPeeled (B : ReflectBodyEnv) (e : Expr) : Prop :=
  ∀ E path g, e.reflectCases? B E path g = e.reflectCases? B E path g.reflectPeel

def Block.ReflectReadsPeeled (B : ReflectBodyEnv) (b : Block) : Prop :=
  ∀ E path g, b.reflectCases? B E path g = b.reflectCases? B E path g.reflectPeel

private theorem guideSupport_single {s : List Atom} {r : Rule} {h : Hints} {g' : Guide}
    (hs : (Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 式の言明は、層を外した案内（`g.reflectPeel = g`）について成り立てば、全ての案内について成り立つ。`E_Sub` の層は
子の型の位置を検査の型の位置へ一方向に移し（`Check.checkExprAt_sub_compatible`）、`E_Refine` の層は位置を変えない。
`B_Sub` の層では式の検査は通らない。 -/
theorem Expr.ReflectTypedAt.of_peeled {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (hread : Expr.ReflectReadsPeeled B e) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {E : ReflectTermEnv}
    {path : List Pred}
    (hnode : ∀ a ε g, g.reflectPeel = g → Expr.ReflectTypedAt S B Renv e q rows Δ C Γ Φ R p path' a ε E path g)
    (g : Guide) (a : Ty) (ε : Eff) : Expr.ReflectTypedAt S B Renv e q rows Δ C Γ Φ R p path' a ε E path g := by
  rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr, hg, he⟩
  · exact hnode a ε g he
  · intro o hD hV hE hok hsup hes hpath hc ho
    have ho' : e.reflectCases? B E path g' = some o := by
      rw [hread, he, ← hread] at ho
      exact ho
    have hgs : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
      have hs := hsup.guide
      rw [hg] at hs
      exact guideSupport_single hs
    rw [hg] at hc
    rcases hr with rfl | rfl | rfl
    · obtain ⟨hc', hs⟩ := Check.checkExprAt_refine_slot hsup.ty hgs.1 hc
      have ih := Expr.ReflectTypedAt.of_peeled hread hnode g' (h.ty 0) ε o hD hV hE hok
        ⟨hsup.ctx, hsup.ret, hgs.1.ty 0, hgs.2⟩ hes hpath hc' ho'
      exact ⟨ih.1, ih.2.weaken (SlotCompatible.of_eq hs)⟩
    · obtain ⟨hc', hs⟩ := Check.checkExprAt_sub_compatible hsup.ty hgs.1 hc
      have ih := Expr.ReflectTypedAt.of_peeled hread hnode g' (h.ty 0) (h.eff 0) o hD hV hE hok
        ⟨hsup.ctx, hsup.ret, hgs.1.ty 0, hgs.2⟩ hes hpath hc' ho'
      exact ⟨ih.1, ih.2.weaken hs⟩
    · rw [Check.checkExprAt.eq_def] at hc
      simp at hc
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

/-- ブロックの言明の、案内の層の版（`B_Sub` の層は子のブロックの型の位置を一方向に移す。`E_Sub`・`E_Refine` の層では
ブロックの検査は通らない）。 -/
theorem Block.ReflectTypedAt.of_peeled {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (hread : Block.ReflectReadsPeeled B b) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {E : ReflectTermEnv}
    {path : List Pred}
    (hnode : ∀ a ε g, g.reflectPeel = g → Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g)
    (g : Guide) (a : Ty) (ε : Eff) : Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g := by
  rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr, hg, he⟩
  · exact hnode a ε g he
  · intro o hD hV hE hok hsup hes hpath hc ho
    have ho' : b.reflectCases? B E path g' = some o := by
      rw [hread, he, ← hread] at ho
      exact ho
    have hgs : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
      have hs := hsup.guide
      rw [hg] at hs
      exact guideSupport_single hs
    rw [hg] at hc
    rcases hr with rfl | rfl | rfl
    · rw [Check.checkBlockAt.eq_def] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hc⟩ := hc
      simp at hc
    · rw [Check.checkBlockAt.eq_def] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hc⟩ := hc
      simp at hc
    · obtain ⟨hc', hs⟩ := Check.checkBlockAt_sub_compatible hsup.ty hgs.1 hc
      have ih := Block.ReflectTypedAt.of_peeled hread hnode g' (h.ty 0) (h.eff 0) o hD hV hE hok
        ⟨hsup.ctx, hsup.ret, hgs.1.ty 0, hgs.2⟩ hes hpath hc' ho'
      exact ⟨ih.1, ih.2.weaken hs⟩
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

/-- 層を外した案内の子の取り出しの形: 層を外した案内が無い（`.unknown`）か、`rules` のどれかの規則の節点で子の列が
`gs`（長さ `n`）である。 -/
theorem Check.Guide.reflectChildren_eq_some {g : Guide} {rules : List Rule} {n : Nat} {gs : List Guide}
    (h : g.reflectChildren rules n = some gs) :
    g.reflectPeel = .unknown ∨ ∃ r hh, r ∈ rules ∧ g.reflectPeel = .node r hh gs ∧ gs.length = n := by
  unfold Check.Guide.reflectChildren at h
  cases hp : g.reflectPeel with
  | unknown => exact Or.inl rfl
  | failure _ => rw [hp] at h; cases h
  | node r hh cs =>
    rw [hp] at h
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact Or.inr ⟨r, hh, by simpa using hc.1, rfl, hc.2⟩
    · cases h

/-! ### 基本の場合 -/

theorem Expr.reflectReadsPeeled_paren (B : ReflectBodyEnv) (x : Expr) : Expr.ReflectReadsPeeled B (.paren x) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_block (B : ReflectBodyEnv) (b : Block) : Expr.ReflectReadsPeeled B (.block b) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_returnE (B : ReflectBodyEnv) (t : Ty) (x : Expr) :
    Expr.ReflectReadsPeeled B (.returnE t x) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Block.reflectReadsPeeled_last (B : ReflectBodyEnv) (e : Expr) : Block.ReflectReadsPeeled B (.last e) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 括弧: 子の言明を、写しが読む子の案内（`E_Paren` の節点の子）と同じ文脈・位置・型で当てる。 -/
theorem Expr.ReflectTyped.paren {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.paren x).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_paren B x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_paren ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true] at hc
      have hs := guideSupport_single hsup.guide
      exact ih q rows Δ C Γ Φ R p (child path' 0) a ε E path ge o hD hV hE (by simpa only [Expr.reflectOk] using hok)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2⟩ hes hpath hc.2 hx

/-- 式のブロック: 子のブロックの言明を、`E_Block` の節点の子の案内と同じ文脈・位置・型で当てる。 -/
theorem Expr.ReflectTyped.block {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (ih : b.ReflectTyped S B Renv) : (Expr.block b).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_block B b) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_block ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gb], _ =>
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true] at hc
      have hs := guideSupport_single hsup.guide
      exact ih q rows Δ C Γ Φ R p (child path' 0) a ε E path gb o hD hV hE (by simpa only [Expr.reflectOk] using hok)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2⟩ hes hpath hc.2 hx

/-- ブロックの最後の式: 子の式の言明を、`B_Last` の節点の子の案内と同じ文脈・位置・型で当てる。 -/
theorem Block.ReflectTyped.last {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (ih : e.ReflectTyped S B Renv) : (Block.last e).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAt.of_peeled (Block.reflectReadsPeeled_last B e) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨gs, hgs, hx⟩ := Block.reflectCases?_last ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      rw [Check.checkBlockAt.eq_def] at hc
      simp only [Bool.and_eq_true] at hc
      have hs := guideSupport_single hsup.guide
      exact ih q rows Δ C Γ Φ R p (child path' 0) a ε E path ge o hD hV hE (by simpa only [Block.reflectOk] using hok)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2⟩ hes hpath hc.2 hx

/-- 末尾の `return`: 断片の条件は末尾の位置でだけ `return` を許すので、検査の位置は `.tail` であり、案内は
`E_ReturnTail`（`E_ReturnOther` は `.other` の位置を求めるので通らない）。子は関数の結果の型 `r` で末尾の位置で検査
され、検査の型 `a` は `r` と等しい（支持の下で `rawTyEq` は型の等しさ）。 -/
theorem Expr.ReflectTyped.returnE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.returnE t x).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_returnE B t x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : p = .tail ∧ x.reflectOk Renv true = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true, decide_eq_true_eq] using hok
  obtain ⟨rfl, hokx⟩ := hok'
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_returnE ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [ge], _ =>
      have hs := guideSupport_single hsup.guide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨_, hc⟩ := hc
        cases R with
        | none => simp at hc
        | some r =>
          simp only [Bool.and_eq_true] at hc
          have hra := (CheckCompare.rawTyEq_spec (hsup.ret r rfl) hsup.ty).mp hc.1
          subst hra
          exact ih q rows Δ C Γ Φ (some r) .tail (child path' 0) r ε E path ge o hD hV hE (by simpa using hokx)
            ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2⟩ hes.2 hpath hc.2 hx
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨_, hc⟩ := hc
        cases R with
        | none => simp at hc
        | some r => simp at hc

theorem Expr.reflectReadsPeeled_constE (B : ReflectBodyEnv) (t : Ty) (body : Expr) :
    Expr.ReflectReadsPeeled B (.constE t body) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_local (B : ReflectBodyEnv) (i : Nat) : Expr.ReflectReadsPeeled B (.local i) := by
  intro E path g
  simp only [Expr.reflectCases?]

/-- 局所を全て隠した文脈の支持。 -/
theorem CheckFormation.ctxSupport_hide (s : List Atom) (Γ : Ctx) :
    CheckFormation.CtxSupport s (Γ.map fun _ => (none : Option Ty)) := by
  intro i a ha
  rw [List.getElem?_map] at ha
  cases hg : Γ[i]? with
  | none => simp [hg] at ha
  | some o => simp [hg] at ha

/-- 定数の式: 検査は局所を全て隠した文脈と証明の上限を替えた入力（`q.forConstant`）で本体を注釈の型 `t` で検査し、
写しは同じ環境で本体を写す。見える局所の対応は隠しても保たれ（`ReflectVisibleLocalsAgree.hide`）、宣言の対応と支持は
入力の宣言・有限化が同じなので保たれる。検査の型 `a` は `t` と等しい（支持の下で `rawTyEq` は型の等しさ）。 -/
theorem Expr.ReflectTyped.constE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {body : Expr}
    (ih : body.ReflectTyped S B Renv) : (Expr.constE t body).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_constE B t body) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨o', ho', ho⟩ := Option.bind_eq_some_iff.mp ho
  have hoo : o' = o := by
    split at ho
    · exact Option.some.inj ho
    · cases ho
  subst hoo
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gb], _ =>
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.resultEq] at hc
      obtain ⟨_, ⟨hta, _⟩, hcb⟩ := hc
      have hta' := (CheckCompare.rawTyEq_spec hes.1 hsup.ty).mp hta
      subst hta'
      have hs := guideSupport_single hsup.guide
      exact ih (q.forConstant path') rows [] C (Γ.map fun _ => none) [] R .other (child path' 0) t Eff.empty E path gb o'
        ⟨hD.sigs, hD.cons, hD.bodyCons⟩ hV.hide hE (by simpa [Expr.reflectOk] using hok)
        ⟨CheckFormation.ctxSupport_hide _ Γ, hsup.ret, hsup.ty, hs.2⟩ hes.2 hpath hcb ho'

theorem Check.Guide.reflectPeel_sizeOf (g : Guide) : sizeOf g.reflectPeel ≤ sizeOf g := by
  rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr, hg, he⟩
  · rw [he]
    exact Nat.le_refl _
  · rw [he]
    have h1 := Check.Guide.reflectPeel_sizeOf g'
    subst hg
    have h2 : sizeOf g' < sizeOf (Guide.node r h [g']) := by
      simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
      omega
    omega
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

/-- 局所の参照: 写しの結果は環境の局所の組の項の場合分けで安全であり、検査（`E_Local` の節点）は文脈の位置 `i` の型が
検査の型と等しいことを確かめる（支持の下で `rawTyEq` は型の等しさ）。見える局所の対応から、結果の位置はその型の位置で
ある。案内の層を外した案内が `E_Local` のほかの規則の節点なら、検査は通らない（`E_Sub`・`E_Refine` の一つの子の節点は
層を外すと別の案内になる）。 -/
theorem Expr.ReflectTyped.local {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (i : Nat) :
    (Expr.local i).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_local B i) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hsafe : ReflectSlotOut.Safe S o := by
    have ho2 := ho
    unfold Expr.reflectCases? at ho2
    obtain ⟨⟨t, b⟩, hx, ho2⟩ := Option.bind_eq_some_iff.mp ho2
    dsimp only at ho2
    split at ho2
    · cases ho2
      have hv : ReflectValue.Safe S (t, b.erase) := hE _ (List.mem_of_getElem? hx)
      exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro hv, fun _ hb => by cases hb⟩
    · cases ho2
  have hty : ∃ t, Γ[i]? = some (some t) ∧ t = a := by
    cases g with
    | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
    | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
    | node r hh cs =>
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hc⟩ := hc
      cases r
      all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
      case E_Local =>
        match cs with
        | [] =>
          simp only at hc
          split at hc
          · rename_i t ht
            simp only [Bool.and_eq_true, Check.resultEq] at hc
            exact ⟨t, ht, (CheckCompare.rawTyEq_spec (hsup.ctx i t ht) hsup.ty).mp hc.2.1⟩
          · simp at hc
        | _ :: _ => simp at hc
      all_goals
        match cs with
        | [g'] =>
          exfalso
          simp only [Check.Guide.reflectPeel] at hp
          have h1 := Check.Guide.reflectPeel_sizeOf g'
          rw [hp] at h1
          simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
          omega
        | [] => simp at hc
        | _ :: _ :: _ => simp at hc
  obtain ⟨t, ht, rfl⟩ := hty
  exact ⟨hsafe, (Expr.reflectCases?_local_atSlot_visible hV ht ho).atExpected⟩

theorem Block.reflectReadsPeeled_bind (B : ReflectBodyEnv) (k : BindKind) (t : Ty) (e : Expr) (rest : Block) :
    Block.ReflectReadsPeeled B (.bind k t e rest) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 結果の型の支持は、値の名前空間のずらしで保たれる。 -/
theorem CheckSupportForReflection.ret_shift {s : List Atom} {R : Option Ty}
    (h : ∀ r, R = some r → r.Support (· ∈ s)) (k c : Nat) :
    ∀ r, R.map (Ty.shiftV k c) = some r → r.Support (· ∈ s) := by
  intro r hr
  cases R with
  | none => cases hr
  | some r0 =>
    simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    exact (Ty.support_shiftV_iff _ _ _ _).mpr (h r0 rfl)

/-- 束縛: 束縛する式の言明を `B_Bind` の節点の子の案内と注釈の型 `t` で当て、その結果の各場合の項を `t` で積んだ環境
（一方向の位置の対応で安全。`scoped` の値を `opaque` の注釈で束縛する場合を含む）と、検査の続きの文脈 `Γ.extend t` で、
続きの言明を当てる。続きの経路は、束縛する式の場合の guard を足した経路である。 -/
theorem Block.ReflectTyped.bind {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind} {t : Ty}
    {e : Expr} {rest : Block} (ihe : e.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Block.bind k t e rest).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAt.of_peeled (Block.reflectReadsPeeled_bind B k t e rest) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : e.reflectOk Renv false = true ∧ rest.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Block.reflectOk, Bool.and_eq_true] using hok
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨hce, hcr⟩ := Check.checkBlockAt_bind hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hte : ReflectTypedResult S t oe :=
        ihe q rows Δ C Γ Φ R .other (child path' 0) t ε E path ge oe hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hes.1, hs.2.1⟩ hes.2.1 hpath hce hoe
      have hrest : ∀ c ∈ oe.cases, ∀ o', rest.reflectCases? B (E.push c.2.1 t) (reflectPathWith path c.1) gr = some o' →
          ReflectTypedResult S (a.shiftV 1 0) o' := by
        intro c hc' o' ho'
        exact ihr q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p (child path' 1)
          (a.shiftV 1 0) (ε.shiftV 1 0) (E.push c.2.1 t) (reflectPathWith path c.1) gr o'
          ⟨hD.sigs, hD.cons, hD.bodyCons⟩ (hV.push c.2.1 t) (hE.push_cases_compatible hte.1 hte.2 c hc') hok'.2
          ⟨CheckFormation.CtxSupport.extend hsup.ctx hes.1, CheckSupportForReflection.ret_shift hsup.ret 1 0,
            (Ty.support_shiftV_iff _ _ _ _).mpr hsup.ty, hs.2.2⟩ hes.2.2
          (reflectPathWith_safe hpath (hte.1.1 c hc').1) hcr ho'
      have hmem : ∀ x ∈ rs, ∃ c ∈ oe.cases, ∃ o', rest.reflectCases? B (E.push c.2.1 t) (reflectPathWith path c.1) gr = some o' ∧
          x = (reflectLive (o'.cases.map (ReflectSlotCase.guarded c.1)), o'.obligations) := by
        intro x hx
        obtain ⟨⟨gc, te, ty⟩, hc', hx'⟩ := reflectMapM_mem hrs x hx
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hx'
        exact ⟨(gc, te, ty), hc', o', ho', rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro c hc'
        obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
        obtain ⟨c0, hc0, o', ho', rfl⟩ := hmem x hx
        have hc'' := reflectLive_mem hcx
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
        exact ReflectSlotCase.guarded_safe (hte.1.1 c0 hc0).1 ((hrest c0 hc0 o' ho').1.1 c1 hc1)
      · intro ob hob
        rcases List.mem_append.mp hob with hob | hob
        · exact hte.1.2 ob hob
        · obtain ⟨x, hx, hobx⟩ := List.mem_flatMap.mp hob
          obtain ⟨c0, hc0, o', ho', rfl⟩ := hmem x hx
          exact (hrest c0 hc0 o' ho').1.2 ob hobx
      · intro c hc'
        obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc'
        obtain ⟨c0, hc0, o', ho', rfl⟩ := hmem x hx
        have hc'' := reflectLive_mem hcx
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
        have h1 := (hrest c0 hc0 o' ho').2 c1 hc1
        rw [ErasedTy.reflectSlot_erase, Ty.reflectSlot_shiftV] at h1
        rw [ErasedTy.reflectSlot_erase]
        exact h1

theorem Expr.reflectReadsPeeled_ite (B : ReflectBodyEnv) (c : Expr) (yes no : Block) :
    Expr.ReflectReadsPeeled B (.ite c yes no) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 条件分岐: 条件の言明を `E_If` の節点の子の案内と案内の型 `h.ty 0` で当て、その結果の述語 `p` を足した経路で、二つの
枝の言明を、型付けが枝を検査する事実（`h.factsAt 0`・`h.factsAt 1`）・位置・型で当てる。結果の場合は、二つの枝の場合に
guard を付けたものであり、二つの枝の結果の位置の対応から、検査の型への対応を持つ。 -/
theorem Expr.ReflectTyped.ite {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr} {yes no : Block}
    (ihc : c.ReflectTyped S B Renv) (ihy : yes.ReflectTyped S B Renv) (ihn : no.ReflectTyped S B Renv) :
    (Expr.ite c yes no).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_ite B c yes no) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : c.reflectOk Renv false = true ∧ yes.reflectOk Renv (decide (p = .tail)) = true ∧
      no.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true, and_assoc] using hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gc, gy, gn], _ =>
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      have hcc := hc.2.1
      have hcy := hc.2.2.2.2.2.2.1
      have hcn := hc.2.2.2.2.2.2.2.1
      have hs : hh.Support q.formation.atoms ∧ gc.Support q.formation.atoms ∧ gy.Support q.formation.atoms ∧
          gn.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
      have htc : ReflectTypedResult S (hh.ty 0) oc :=
        ihc q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gc oc hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2.1⟩ hes.1 hpath hcc hoc
      have hpcs : Pred.TypeArgsSafe S pc := reflectCasesPred?_safe htc.1.1 hpc
      have hty : ReflectTypedResult S a oy :=
        ihy q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) a ε E (reflectPathWith path pc) gy oy hD hV hE hok'.2.1
          ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2.1⟩ hes.2.1 (reflectPathWith_safe hpath hpcs) hcy hoy
      have htn : ReflectTypedResult S a on :=
        ihn q rows Δ C Γ (hh.factsAt 1) R p (child path' 2) a ε E (reflectPathWith path (reflectNot pc)) gn on hD hV hE
          hok'.2.2 ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2.2⟩ hes.2.2
          (reflectPathWith_safe hpath (reflectNot_typeArgsSafe hpcs)) hcn hon
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro c' hc'
        have hc'' := reflectLive_mem hc'
        rcases List.mem_append.mp hc'' with hc'' | hc''
        · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
          exact ReflectSlotCase.guarded_safe hpcs (hty.1.1 c1 hc1)
        · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
          exact ReflectSlotCase.guarded_safe (reflectNot_typeArgsSafe hpcs) (htn.1.1 c1 hc1)
      · intro ob hob
        simp only [List.mem_append] at hob
        rcases hob with (hob | hob) | hob
        · exact htc.1.2 ob hob
        · exact hty.1.2 ob hob
        · exact htn.1.2 ob hob
      · intro c' hc'
        have hc'' := reflectLive_mem hc'
        rcases List.mem_append.mp hc'' with hc'' | hc''
        · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
          exact hty.2 c1 hc1
        · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc''
          exact htn.2 c1 hc1

/-! ## 準備が恒等な場合の案内と再検査 -/

/-- 準備が恒等で、プログラムの検査が成功すれば、閉じた経路の定義 `f` について、`reflectGuideFor?` は案内を作り、その案内で
元の定義（本体の写しが読む定義 `p.defs f`）の本体の再検査が、関数の view と証明の上限を入れた入力と位置 `[0, i, 1]` で
通る。範囲の引数が無いことと本体が範囲の節を持たないことは、ここでは仮定に置く（断片の判定から得られるかは調べて
いない）。 -/
theorem Program.reflectGuideFor?_rechecked_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) :
    ∃ g, p.reflectGuideFor? q f = some g ∧
      d.ReflectRechecked { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f }
        ([0] ++ [i]) g := by
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by rw [hid]; exact hi
  have hd' : (CheckPreparation.prepare q p).program.defs f = some d := by rw [hid]; exact hd
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_of_checkProgram hc hi' hd' hk hb
  have hq : p.reflectFunInput q f = { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  rw [hq] at hr
  exact ⟨g, hg, hr⟩

/-! ## 宣言の対応の出所（基本の場合） -/

/-- 型付けの入力の宣言の表が、プログラムの定義の宣言と構成子の表を持てば、本体の写しの環境（`p.reflectBodyEnv`・
`p.reflectTermEnv d`）の宣言は、入力の宣言と対応する。 -/
theorem ReflectDeclsAgree.of_declarations {q : Check.Input} {p : Program} {formation : CheckFormation.Input}
    {U : ReflectUniverse} {f : FunName} {d : Def} (hcons : q.D.cons = p.cons)
    (hfuns : ∀ g d', p.defs g = some d' → q.D.funs g = some d'.toFunDecl) :
    ReflectDeclsAgree q (Program.reflectBodyEnv formation p U f) (p.reflectTermEnv d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g sig hs
    change p.reflectCallSig g = some sig at hs
    unfold Program.reflectCallSig at hs
    cases hd : p.defs g with
    | none => rw [hd] at hs; cases hs
    | some d' =>
      rw [hd] at hs
      dsimp only at hs
      split at hs
      · cases hs
        exact ⟨d'.toFunDecl, hfuns g d' hd, rfl, rfl, rfl⟩
      · cases hs
  · intro c dn n tys hc
    change ((p.cons c).map fun cd => (cd.data, cd.ntys, p.conFieldTys c)) = some (dn, n, tys) at hc
    obtain ⟨cd, hcd, he⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at he
    exact ⟨cd, by rw [hcons]; exact hcd, he.1, he.2.1⟩
  · exact hcons.symm

/-- 材料から作る入力（`Materials.input`）の宣言の表は、材料のプログラムの定義の宣言と構成子の表を持つ。 -/
theorem CheckTables.Materials.input_decls (m : CheckTables.Materials) (base : Check.Input) :
    (m.input base).D.cons = m.program.cons ∧
      ∀ g d', m.program.defs g = some d' → (m.input base).D.funs g = some d'.toFunDecl := by
  refine ⟨rfl, fun g d' hd => ?_⟩
  show ((m.program.declarations.funs g).or _) = _
  have h1 : m.program.declarations.funs g = some d'.toFunDecl := by
    show m.program.lookupFun Def.toFunDecl _ _ g = _
    unfold Program.lookupFun
    rw [hd]
  rw [h1]
  rfl

/-- 本体の検査の入力（準備、関数の view と証明の上限、定義の証明の上限）は、宣言の表の関数と構成子を変えない。 -/
theorem Program.reflectFunInput_decls (q : Check.Input) (p : Program) (f : FunName) (d : Def) :
    (CheckDeclarations.definitionInput (p.reflectFunInput q f) d).D.funs = q.D.funs ∧
      (CheckDeclarations.definitionInput (p.reflectFunInput q f) d).D.cons = q.D.cons := by
  rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
  · simp only [CheckDeclarations.definitionInput, Program.reflectFunInput, he, Declarations.withView]
    constructor <;> first | rfl | trivial
  · simp only [CheckDeclarations.definitionInput, Program.reflectFunInput, he, Declarations.withView,
      CheckPreparation.input]
    constructor <;> first | rfl | trivial

theorem Block.reflectReadsPeeled_empty (B : ReflectBodyEnv) : Block.ReflectReadsPeeled B .empty := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Block.reflectReadsPeeled_discard (B : ReflectBodyEnv) (e : Expr) (rest : Block) :
    Block.ReflectReadsPeeled B (.discard e rest) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_not (B : ReflectBodyEnv) (x : Expr) : Expr.ReflectReadsPeeled B (.not x) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 空のブロック: 写しの結果は unit の値の一つの場合であり、検査（`B_Empty`）は検査の型が unit であることを確かめる。 -/
theorem Block.ReflectTyped.empty {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    Block.empty.ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAt.of_peeled (Block.reflectReadsPeeled_empty B) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Block.reflectCases?_empty_atSlot ho
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [], _ =>
      rw [Check.checkBlockAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.resultEq] at hc
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp hc.2.1
      subst hta
      refine ⟨⟨?_, fun _ hb => by cases hb⟩, by simpa only [Ty.erase] using hslot.atExpected⟩
      intro c hc'
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact ⟨True.intro, True.intro, rfl⟩

/-- 値を捨てる文: 捨てる式の言明を `B_Discard` の節点の案内の型 `h.ty 0` で当て、続きの言明を同じ文脈・経路・型で当てる。
結果の場合は続きの場合であり、義務は二つを並べたものである。 -/
theorem Block.ReflectTyped.discard {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {rest : Block} (ihe : e.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Block.discard e rest).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAt.of_peeled (Block.reflectReadsPeeled_discard B e rest) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : e.reflectOk Renv false = true ∧ rest.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Block.reflectOk, Bool.and_eq_true] using hok
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨or, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge, gr], _ =>
      rw [Check.checkBlockAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hte : ReflectTypedResult S (hh.ty 0) oe :=
        ihe q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path ge oe hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2.1⟩ hes.1 hpath hc.2.1 hoe
      have htr : ReflectTypedResult S a or :=
        ihr q rows Δ C Γ Φ R p (child path' 1) a ε E path gr or hD hV hE hok'.2
          ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2⟩ hes.2 hpath hc.2.2.1 hor
      refine ⟨⟨htr.1.1, ?_⟩, htr.2⟩
      intro ob hob
      rcases List.mem_append.mp hob with hob | hob
      · exact hte.1.2 ob hob
      · exact htr.1.2 ob hob

/-- 否定: 子の言明を `E_Not` の節点の案内の型 `h.ty 0` で当てる。結果は子の述語の否定の真偽値の場合であり、検査は
検査の型が真偽値であることを確かめる。 -/
theorem Expr.ReflectTyped.not {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.not x).ReflectTyped S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAt.of_peeled (Expr.reflectReadsPeeled_not B x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Expr.reflectCases?_not_atSlot ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gx], _ =>
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      have hs := guideSupport_single hsup.guide
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp hc.2.1
      subst hta
      have htx : ReflectTypedResult S (hh.ty 0) ox :=
        ih q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gx ox hD hV hE (by simpa [Expr.reflectOk] using hok)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2⟩ hes hpath hc.2.2.1 hox
      exact ⟨⟨reflectPredCases_safe True.intro (reflectNot_typeArgsSafe (reflectCasesPred?_safe htx.1.1 hpx)),
        htx.1.2⟩, by simpa only [Ty.erase] using hslot.atExpected⟩

end Surface

end Benitoite.Release.Refinement
