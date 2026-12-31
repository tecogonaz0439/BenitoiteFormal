import Benitoite.Release.Refinement.Surface.ReflectGuideAgree
import Benitoite.Release.Refinement.Surface.CheckMaterials
import Benitoite.Release.Refinement.Surface.ReflectPrimSignatures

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
- 宣言の対応: 相互再帰の言明は、宣言の対応（`ReflectDeclsAgree`）に、パターンの束縛の宣言の対応、構成子の判定の関数と
  欄の参照の関数の出所を足した `ReflectInputsAgree` を前提に取る。プログラムから作る写しの環境についての出所は
  `ReflectInputsAgree.of_program`。
- 腕の照合する型: 腕の言明は、写しの照合する型 `sr` と、型付けの照合する型 `sr.shiftV 1 0` を同じ型から作る。
- パイプ: 右辺の呼出しの引数の列の言明（`Expr.ReflectPipeChildrenFor`）を、式の帰納法の結論に組で持つ。
- 支持: 検査の支持は、案内の有限化と、既存の健全性の定理が前提とする定義の支持（`CheckDeclarations.DefSupport`）から
  得る。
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
    (h : Ty.LeQ P L A Γ Φ a b) (hb : b.reflectSlot = .tvar i) : a.reflectSlot = .tvar i := by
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
    (h : Ty.LeQ P L A Γ Φ a b) : SlotCompatible a.reflectSlot b.reflectSlot := by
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

/-! ## 本体の写しの言明が読む検査器の組と、核の分解の事実

本体の写しの言明（`Expr.ReflectTypedAtFor` など）は、検査器の成功から、規則ごとに子の検査の成功と型の位置の対応を
取り出して使う。範囲の引数を持つ関数や本体に範囲の節を持つ関数は、開いた経路の検査器（`CheckOpen.checkExprAt` など）で
型付けされる。二つの検査器で同じ言明を示せるよう、言明が使う事実を、検査器の組 `ReflectChecker` についての規則ごとの
命題に切り出す。命題は機能ごとの小さな組に束ね、各証明は自分が使う組だけを受け取る。ここでは核の組（`CoreSpec`。案内の
無い場合、包摂の層（`E_Sub`・`B_Sub`）と篩の導入の層（`E_Refine`）と層の規則の取り違え、括弧（`E_Paren`）、式のブロック
（`E_Block`）、ブロックの最後の式（`B_Last`））を置き、閉じた経路の検査器（`Check.reflectChecker`）について示す。演算子の
組は `ReflectTypedOperators.lean`、開いた経路の検査器は `ReflectCheckerOpen.lean`。 -/

/-- 本体の写しの言明が読む検査器の組（式・ブロック・腕・式の列）。 -/
structure ReflectChecker where
  checkExprAt : Check.Input → List Bool → BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Position →
    List Nat → Expr → Ty → Eff → Guide → Bool
  checkBlockAt : Check.Input → List Bool → BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Position →
    List Nat → Block → Ty → Eff → Guide → Bool
  checkArmsAt : Check.Input → List Bool → BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Position →
    List Nat → Arms → Ty → Ty → Eff → Guide → Bool
  checkTypesAt : Check.Input → List Bool → BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty →
    List Nat → Exprs → List Ty → Eff → Guide → Bool

/-- 閉じた経路の検査器の組。 -/
def Check.reflectChecker : ReflectChecker where
  checkExprAt := Check.checkExprAt
  checkBlockAt := Check.checkBlockAt
  checkArmsAt := Check.checkArmsAt
  checkTypesAt := Check.checkTypesAt

namespace ReflectChecker

/-- 包摂の層（`E_Sub`）: 子は案内の型と効果で検査され、子の型の位置は検査の型の位置へ一方向に対応する。 -/
def SubSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Hints} {g' : Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true →
    K.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧
      SlotCompatible (h.ty 0).reflectSlot a.reflectSlot

/-- 篩の導入の層（`E_Refine`）: 子は基の型で検査され、基の型の位置は検査の型の位置に等しい。 -/
def RefineSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Hints} {g' : Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true →
    K.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧ (h.ty 0).reflectSlot = a.reflectSlot

/-- ブロックの包摂の層（`B_Sub`）。 -/
def BlockSubSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff} {h : Hints} {g' : Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true →
    K.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧
      SlotCompatible (h.ty 0).reflectSlot a.reflectSlot

/-- 案内が無い（`.unknown`）とき、式とブロックの検査は通らない。 -/
def UnknownSpec (K : ReflectChecker) : Prop :=
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff},
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε .unknown = false) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff},
    K.checkBlockAt q rows Δ C Γ Φ R p path b a ε .unknown = false)

/-- 層の規則の取り違え: 式の検査は `B_Sub` の層で、ブロックの検査は `E_Sub`・`E_Refine` の層で通らない。 -/
def LayerMismatchSpec (K : ReflectChecker) : Prop :=
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Hints} {g' : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .B_Sub h [g']) = false) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff} {h : Hints} {g' : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .E_Sub h [g']) = false) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff} {h : Hints} {g' : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .E_Refine h [g']) = false)

/-- 括弧（`E_Paren`）: 子は同じ位置・型・効果で検査される。 -/
def ParenSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {x : Expr} {a : Ty} {ε : Eff} {h : Hints} {ge : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε (.node .E_Paren h [ge]) = true →
    K.checkExprAt q rows Δ C Γ Φ R p (child path 0) x a ε ge = true

/-- 式のブロック（`E_Block`）: 子のブロックは同じ位置・型・効果で検査される。 -/
def BlockExprSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff} {h : Hints} {gb : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.block b) a ε (.node .E_Block h [gb]) = true →
    K.checkBlockAt q rows Δ C Γ Φ R p (child path 0) b a ε gb = true

/-- ブロックの最後の式（`B_Last`）: 子の式は同じ位置・型・効果で検査される。 -/
def LastSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Hints} {ge : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.last e) a ε (.node .B_Last h [ge]) = true →
    K.checkExprAt q rows Δ C Γ Φ R p (child path 0) e a ε ge = true

/-- 核の組: 案内の層と、括弧・式のブロック・ブロックの最後の式の分解の事実。 -/
structure CoreSpec (K : ReflectChecker) : Prop where
  expr_sub : K.SubSpec
  expr_refine : K.RefineSpec
  block_sub : K.BlockSubSpec
  unknown : K.UnknownSpec
  layer_mismatch : K.LayerMismatchSpec
  paren_inv : K.ParenSpec
  blockE_inv : K.BlockExprSpec
  last_inv : K.LastSpec

end ReflectChecker

theorem Check.reflectChecker_sub : Check.reflectChecker.SubSpec :=
  fun ha hh hc => Check.checkExprAt_sub_compatible ha hh hc

theorem Check.reflectChecker_refine : Check.reflectChecker.RefineSpec :=
  fun ha hh hc => Check.checkExprAt_refine_slot ha hh hc

theorem Check.reflectChecker_blockSub : Check.reflectChecker.BlockSubSpec :=
  fun ha hh hc => Check.checkBlockAt_sub_compatible ha hh hc

theorem Check.reflectChecker_unknown : Check.reflectChecker.UnknownSpec := by
  refine ⟨fun {q rows Δ C Γ Φ R p path e a ε} => ?_, fun {q rows Δ C Γ Φ R p path b a ε} => ?_⟩
  · show Check.checkExprAt q rows Δ C Γ Φ R p path e a ε .unknown = false
    rw [Check.checkExprAt.eq_def]; simp
  · show Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε .unknown = false
    rw [Check.checkBlockAt.eq_def]; simp

theorem Check.reflectChecker_layerMismatch : Check.reflectChecker.LayerMismatchSpec := by
  refine ⟨fun {q rows Δ C Γ Φ R p path e a ε h g'} => ?_, fun {q rows Δ C Γ Φ R p path b a ε h g'} => ?_,
    fun {q rows Δ C Γ Φ R p path b a ε h g'} => ?_⟩
  · show Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .B_Sub h [g']) = false
    rw [Check.checkExprAt.eq_def]; simp
  · show Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .E_Sub h [g']) = false
    rw [Check.checkBlockAt.eq_def]; simp
  · show Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .E_Refine h [g']) = false
    rw [Check.checkBlockAt.eq_def]; simp

theorem Check.reflectChecker_paren : Check.reflectChecker.ParenSpec := by
  intro q rows Δ C Γ Φ R p path x a ε h ge hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε (.node .E_Paren h [ge]) = true at hc
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.2

theorem Check.reflectChecker_blockE : Check.reflectChecker.BlockExprSpec := by
  intro q rows Δ C Γ Φ R p path b a ε h gb hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.block b) a ε (.node .E_Block h [gb]) = true at hc
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.2

theorem Check.reflectChecker_last : Check.reflectChecker.LastSpec := by
  intro q rows Δ C Γ Φ R p path e a ε h ge hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path (.last e) a ε (.node .B_Last h [ge]) = true at hc
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.2

/-- 閉じた経路の検査器は、核の組の事実を満たす。 -/
theorem Check.reflectChecker_coreSpec : Check.reflectChecker.CoreSpec where
  expr_sub := Check.reflectChecker_sub
  expr_refine := Check.reflectChecker_refine
  block_sub := Check.reflectChecker_blockSub
  unknown := Check.reflectChecker_unknown
  layer_mismatch := Check.reflectChecker_layerMismatch
  paren_inv := Check.reflectChecker_paren
  blockE_inv := Check.reflectChecker_blockE
  last_inv := Check.reflectChecker_last

/-! ### 制御の組とブロックの組

制御の組（`ControlSpec`）は末尾の `return`（`E_ReturnTail`。`.tail` の位置で `E_ReturnOther` は通らない）、定数の式
（`E_Const`）、否定（`E_Not`）、条件分岐（`E_If`）の分解の事実、ブロックの組（`BlockSpec`）は空のブロック（`B_Empty`）、
束縛（`B_Bind`）、値を捨てる文（`B_Discard`）、束縛と値を捨てる最後の文（`B_LastBind`・`B_LastDiscard`）の分解の事実で
ある。どれも子の検査の成功と、検査の型との比較（`rawTyEq`）の成功を返す。 -/

namespace ReflectChecker

/-- 末尾の `return`: `.tail` の位置で `E_ReturnTail`・`E_ReturnOther` の節点の検査が通れば、関数の結果の型 `r` があり、
`r` は検査の型と比べて等しく、子は `r` で末尾の位置で検査される。 -/
def ReturnSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {rule : Rule} {hh : Hints} {ge : Guide},
    (rule = .E_ReturnTail ∨ rule = .E_ReturnOther) →
    K.checkExprAt q rows Δ C Γ Φ R .tail path (.returnE t x) a ε (.node rule hh [ge]) = true →
    ∃ r, R = some r ∧ CheckCompare.rawTyEq q.formation.atoms r a = true ∧
      K.checkExprAt q rows Δ C Γ Φ (some r) .tail (child path 0) x r ε ge = true

/-- 定数の式（`E_Const`）: 注釈の型は検査の型と比べて等しく、本体は局所を全て隠した文脈と証明の上限を替えた入力で
注釈の型で検査される。 -/
def ConstSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {body : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gb : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.constE t body) a ε (.node .E_Const hh [gb]) = true →
    CheckCompare.rawTyEq q.formation.atoms t a = true ∧
      K.checkExprAt (q.forConstant path) rows [] C (Γ.map fun _ => none) [] R .other (child path 0) body t Eff.empty gb
        = true

/-- 否定（`E_Not`）: 検査の型は真偽値と比べて等しく、子は案内の型で検査される。 -/
def NotSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {x : Expr} {a : Ty} {ε : Eff} {hh : Hints} {ge : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.not x) a ε (.node .E_Not hh [ge]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .boolean) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) x (hh.ty 0) ε ge = true

/-- 条件分岐（`E_If`）: 条件は案内の型で、二つの枝は案内の事実（`h.factsAt 0`・`h.factsAt 1`）を足した文脈で、検査の
型と効果で検査される。 -/
def IteSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : Expr} {yes no : Block} {a : Ty} {ε : Eff} {hh : Hints} {gc gy gn : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) c (hh.ty 0) ε gc = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) yes a ε gy = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 1) R p (child path 2) no a ε gn = true

/-- 制御の組。 -/
structure ControlSpec (K : ReflectChecker) : Prop where
  return_inv : K.ReturnSpec
  const_inv : K.ConstSpec
  not_inv : K.NotSpec
  ite_inv : K.IteSpec

/-- 空のブロック（`B_Empty`）: 検査の型は unit と比べて等しい。 -/
def EmptySpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {a : Ty} {ε : Eff} {hh : Hints},
    K.checkBlockAt q rows Δ C Γ Φ R p path .empty a ε (.node .B_Empty hh []) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true

/-- 束縛（`B_Bind`）: 束縛する式は注釈の型で、続きは注釈の型を積んだ文脈で検査される。 -/
def BindSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {n : BindKind} {t : Ty} {e : Expr} {rest : Block} {a : Ty} {ε : Eff}
    {hh : Hints} {ge gr : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.bind n t e rest) a ε (.node .B_Bind hh [ge, gr]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true ∧
      K.checkBlockAt q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
        (child path 1) rest (a.shiftV 1 0) (ε.shiftV 1 0) gr = true

/-- 値を捨てる文（`B_Discard`）: 捨てる式は案内の型で、続きは同じ文脈・型・効果で検査される。 -/
def DiscardSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Hints} {ge gr : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.discard e rest) a ε (.node .B_Discard hh [ge, gr]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (hh.ty 0) ε ge = true ∧
      K.checkBlockAt q rows Δ C Γ Φ R p (child path 1) rest a ε gr = true

/-- 束縛で終わるブロック（`B_LastBind`）: 検査の型は unit と比べて等しく、束縛する式は注釈の型で検査される。 -/
def LastBindSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {n : BindKind} {t : Ty} {e : Expr} {a : Ty} {ε : Eff} {hh : Hints} {ge : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.lastBind n t e) a ε (.node .B_LastBind hh [ge]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true

/-- 値を捨てて終わるブロック（`B_LastDiscard`）: 検査の型は unit と比べて等しく、捨てる式は案内の型で検査される。 -/
def LastDiscardSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {hh : Hints} {ge : Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.lastDiscard e) a ε (.node .B_LastDiscard hh [ge]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (hh.ty 0) ε ge = true

/-- ブロックの組。 -/
structure BlockSpec (K : ReflectChecker) : Prop where
  empty_inv : K.EmptySpec
  bind_inv : K.BindSpec
  discard_inv : K.DiscardSpec
  lastBind_inv : K.LastBindSpec
  lastDiscard_inv : K.LastDiscardSpec

end ReflectChecker

theorem Check.reflectChecker_return : Check.reflectChecker.ReturnSpec := by
  intro q rows Δ C Γ Φ R path t x a ε rule hh ge hr hc
  change Check.checkExprAt q rows Δ C Γ Φ R .tail path (.returnE t x) a ε (.node rule hh [ge]) = true at hc
  rcases hr with rfl | rfl
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases R with
    | none => simp at hc
    | some r =>
      simp only [Bool.and_eq_true] at hc
      exact ⟨r, rfl, hc.1, hc.2⟩
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases R with
    | none => simp at hc
    | some r => simp at hc

theorem Check.reflectChecker_const : Check.reflectChecker.ConstSpec := by
  intro q rows Δ C Γ Φ R p path t body a ε hh gb hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.constE t body) a ε (.node .E_Const hh [gb]) = true at hc
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.resultEq] at hc
  obtain ⟨_, ⟨hta, _⟩, hcb⟩ := hc
  exact ⟨hta, hcb⟩

theorem Check.reflectChecker_not : Check.reflectChecker.NotSpec := by
  intro q rows Δ C Γ Φ R p path x a ε hh ge hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.not x) a ε (.node .E_Not hh [ge]) = true at hc
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

theorem Check.reflectChecker_ite : Check.reflectChecker.IteSpec := by
  intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true at hc
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩

/-- 閉じた経路の検査器は、制御の組の事実を満たす。 -/
theorem Check.reflectChecker_controlSpec : Check.reflectChecker.ControlSpec where
  return_inv := Check.reflectChecker_return
  const_inv := Check.reflectChecker_const
  not_inv := Check.reflectChecker_not
  ite_inv := Check.reflectChecker_ite

theorem Check.reflectChecker_empty : Check.reflectChecker.EmptySpec := by
  intro q rows Δ C Γ Φ R p path a ε hh hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path .empty a ε (.node .B_Empty hh []) = true at hc
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.resultEq] at hc
  exact hc.2.1

theorem Check.reflectChecker_bind : Check.reflectChecker.BindSpec := by
  intro q rows Δ C Γ Φ R p path n t e rest a ε hh ge gr hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path (.bind n t e rest) a ε (.node .B_Bind hh [ge, gr]) = true at hc
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

theorem Check.reflectChecker_discard : Check.reflectChecker.DiscardSpec := by
  intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path (.discard e rest) a ε (.node .B_Discard hh [ge, gr]) = true at hc
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

theorem Check.reflectChecker_lastBind : Check.reflectChecker.LastBindSpec := by
  intro q rows Δ C Γ Φ R p path n t e a ε hh ge hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path (.lastBind n t e) a ε (.node .B_LastBind hh [ge]) = true at hc
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.2.1, hc.2.2⟩

theorem Check.reflectChecker_lastDiscard : Check.reflectChecker.LastDiscardSpec := by
  intro q rows Δ C Γ Φ R p path e a ε hh ge hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path (.lastDiscard e) a ε (.node .B_LastDiscard hh [ge]) = true at hc
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.2.1, hc.2.2⟩

/-- 閉じた経路の検査器は、ブロックの組の事実を満たす。 -/
theorem Check.reflectChecker_blockSpec : Check.reflectChecker.BlockSpec where
  empty_inv := Check.reflectChecker_empty
  bind_inv := Check.reflectChecker_bind
  discard_inv := Check.reflectChecker_discard
  lastBind_inv := Check.reflectChecker_lastBind
  lastDiscard_inv := Check.reflectChecker_lastDiscard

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
`D` をプログラムの宣言 `Program.declarations` に信頼する宣言を補って作る）ことから導く（下の
`ReflectDeclsAgree.of_declarations`・`CheckTables.Materials.input_decls`・`Program.reflectFunInput_decls`）。型付けの検査
（`CheckTables.checkProgram`）だけからは得られない（検査は入力の `D` とプログラムの表の一致を確かめない）。 -/
structure ReflectDeclsAgree (q : Check.Input) (B : ReflectBodyEnv) (E : ReflectTermEnv) : Prop where
  sigs : ∀ f sig, E.sigOf f = some sig → ∃ d : FunDecl, q.D.funs f = some d ∧
    d.tparams.length = sig.ntys ∧ d.params = sig.params ∧ d.ret = sig.ret
  cons : ∀ c dn n tys, E.conOf c = some (dn, n, tys) → ∃ cd : ConDecl, q.D.cons c = some cd ∧ cd.data = dn ∧ cd.ntys = n
  bodyCons : B.cons = q.D.cons

/-- パターンの束縛に要る、本体の写しの宣言と型付けの入力の対応: 構成子の宣言（`B.cons`）は型付けの入力と同じであり、
欄の型を具体化する有限化の入力（`B.formation`）は、型付けの入力の形成の入力と原子の一覧（`atoms`）と data の構成子の
一覧（`ctors`）が同じである。写しが `B.formation` を読むのは欄の型の具体化（`ReflectBodyEnv.conFields?` の
`CheckFormation.substTy`）だけで、具体化は原子の一覧だけを読む（`CheckFormation.substTy_of_atoms_eq`）。範囲の kind の
列（`rangeKinds`）は読まないので、開いた経路の入力（範囲の kind の列を定義の範囲の引数に替える）とも対応する。写しが読む欄の型（`B.fieldTys`）は、型付けが読む同じ構成子の宣言の
欄（`cd.args`）そのものである。具体化の前の二つの型の列が等しいので、具体化した後の欄の型も、照合する型の型引数の
対応から結べる（篩を消した型の一致だけでは、型引数の具体化で初めてリストや data になる欄を結べない）。

実入口の写しの環境（`Program.reflectBodyEnv`）は欄の型を構成子の宣言から読む（`Program.reflectValueFieldTys`）ので、
`fields` は入力の構成子の表がプログラムの構成子の表であることから導く（`ReflectInputsAgree.of_program`）。 -/
structure ReflectPatternDeclsAgree (q : Check.Input) (B : ReflectBodyEnv) : Prop where
  cons : B.cons = q.D.cons
  atoms : B.formation.atoms = q.formation.atoms
  ctors : B.formation.ctors = q.formation.ctors
  fields : ∀ c cd, q.D.cons c = some cd → B.fieldTys c = cd.args

/-- 欄の型の具体化（`CheckFormation.substTy`）は、形成の入力の原子の一覧だけを読む。 -/
theorem CheckFormation.substTy_of_atoms_eq {q₁ q₂ : CheckFormation.Input} (h : q₁.atoms = q₂.atoms) :
    CheckFormation.substTy q₁ = CheckFormation.substTy q₂ := by
  funext ts es a
  simp only [CheckFormation.substTy, h]

/-- パターンの宣言の対応の下で、写しの欄の型の具体化は型付けの入力の形成の入力による具体化である。 -/
theorem ReflectPatternDeclsAgree.substTy {q : Check.Input} {B : ReflectBodyEnv} (h : ReflectPatternDeclsAgree q B) :
    CheckFormation.substTy B.formation = CheckFormation.substTy q.formation :=
  CheckFormation.substTy_of_atoms_eq h.atoms

/-! ## 最上位が型構成子の適用でない型

写しは最上位の篩を外した型が型変数の型構成子への適用（`tapp i as`）なら `.other`（位置 `unobserved`）に読むが、型付けの
型引数の具体化（`Ty.rawBind` の `rawApply`）は、型引数の型構成子で data・リストなどの固定の sort を持つ型を作る。二つの
位置を結ぶには、`@reflect` の関数の結果の型と欄の参照の欄の型の最上位が `tapp` でないことを要する。data の宣言の欄の
型は、型付けの全体の検査（`CheckTables.checkPreparedProgram`）の変性の検査（`CheckVariance.constructor`）が、値の kind
だけの文脈（`List.replicate cd.ntys .value`）で kind を検査する（`CheckFormation.kindTy`）ので、`tapp` を持たない。
`@reflect` の関数の結果の型は、署名の条件（`FunDecl.reflectSignatureOk`）が位置 `unobserved` を断るので、`tapp` でない。 -/

/-- 最上位の篩を外した型が、型変数の型構成子への適用（`tapp`）でない。 -/
def _root_.Benitoite.Release.Refinement.Ty.NoTopApp (a : Ty) : Prop := ∀ i as, a.core ≠ .tapp i as

/-- 値の kind だけの文脈で値の kind を持つ型は、最上位が `tapp` でない。 -/
theorem Ty.noTopApp_of_hasKind {P : Refinement.Program} {n : Nat} :
    (a : Ty) → a.HasKind P (List.replicate n .value) .value → a.NoTopApp
  | .refined a _, h => by
      simp only [Ty.HasKind] at h
      intro i as hs
      exact Ty.noTopApp_of_hasKind a h.1 i as (by simpa only [Ty.core] using hs)
  | .tapp i as, h => by
      simp only [Ty.HasKind] at h
      have h1 := h.1
      rw [List.getElem?_replicate] at h1
      split at h1 <;> cases h1
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [Ty.core] at hs

/-- 変性の検査の kind の判定（値の kind だけの文脈）に通る型は、最上位が `tapp` でない。 -/
theorem Ty.noTopApp_of_kindTy {q : CheckFormation.Input} {P : Refinement.Program} {n : Nat} :
    (a : Ty) → CheckFormation.kindTy q P (List.replicate n .value) a .value = true → a.NoTopApp
  | .refined a _, h => by
      simp only [CheckFormation.kindTy, Bool.and_eq_true] at h
      intro i as hs
      exact Ty.noTopApp_of_kindTy a h.1 i as (by simpa only [Ty.core] using hs)
  | .tapp i as, h => by
      simp only [CheckFormation.kindTy, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := h.1
      rw [List.getElem?_replicate] at h1
      split at h1 <;> cases h1
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [Ty.core] at hs

/-- 変性の検査の構成子の判定に通る構成子の宣言の欄の型は、最上位が `tapp` でない（型付けの全体の検査は、型構成子を
型引数に取る data の宣言の欄 `F[Integer]` をここで断る）。 -/
theorem CheckVariance.constructor_noTopApp {q : CheckFormation.Input} {P : Refinement.Program} {path : List Nat}
    {cd : ConDecl} (h : CheckVariance.constructor q P path cd = true) : ∀ a ∈ cd.args, a.NoTopApp := by
  intro a ha
  have hh := Bool.and_eq_true_iff.mp h
  have hc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2 a ha)
  exact Ty.noTopApp_of_kindTy a (Bool.and_eq_true_iff.mp hc.2).1

/-- 変性の妥当性を持つプログラムの構成子の宣言の欄の型は、最上位が `tapp` でない。 -/
theorem varianceValid_cons_noTopApp {P : Refinement.Program} (hv : P.VarianceValid) {c : ConName} {cd : ConDecl}
    (hc : P.cons c = some cd) : ∀ a ∈ cd.args, a.NoTopApp :=
  fun a ha => Ty.noTopApp_of_hasKind a ((hv.2 c cd hc).2 a ha).2.1

/-- sort の位置が `unobserved` でない型は、最上位が `tapp` でない（`@reflect` の関数の結果の型）。 -/
theorem Ty.noTopApp_of_reflectSlot : (a : Ty) → a.reflectSlot ≠ .unobserved → a.NoTopApp
  | .refined a _, h => fun i as hs => Ty.noTopApp_of_reflectSlot a h i as (by simpa only [Ty.core] using hs)
  | .tapp _ _, h => (h rfl).elim
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [Ty.core] at hs

/-- 本体の写しの環境と型付けの入力の対応の全体: 宣言の対応（`ReflectDeclsAgree`）、パターンの宣言の対応、構成子の判定の
関数と欄の参照の関数の出所、幅を広げる変換と組込みの結果の sort。判定の関数は、写しが判定の関数として写す分岐の条件
（`B.testerOf f = some c`）から、型付けの宣言がその構成子の判定の関数の宣言であることを得る。欄の参照は、写しが欄の
参照とする名前の型付けの宣言が、同じ構成子の欄の参照の関数の宣言であり、写しが読む欄の型はその構成子の宣言の欄である。
幅を広げる変換は、写しがそう扱う名前が `@reflect` の関数・欄の参照・判定の関数のどれでもなく、その名前の型付けの宣言
（標準の宣言の補完を含む）の結果の型が整数の sort を持つことである。組込みは、写しが扱う名前の型付けの署名の結果の
sort が写しの結果の sort と同じであることである（`ReflectPrimInputsAgree`）。演算子は、写しが扱う演算子と被演算子の型に
型付けの演算子の表が選ぶ組込みの署名の結果の sort が、写しの結果の sort と同じであることである（`ReflectOpInputsAgree`）。
写しが読む `@reflect` の関数の結果の型と
欄の参照の欄の型は、最上位が `tapp` でない（`noTopApp`。署名の条件と変性の検査から得る）。 -/
structure ReflectInputsAgree (q : Check.Input) (B : ReflectBodyEnv) (E : ReflectTermEnv) (Renv : ReflectEnv) : Prop where
  decls : ReflectDeclsAgree q B E
  patterns : ReflectPatternDeclsAgree q B
  testers : ∀ f c, B.testerOf f = some c → E.sigOf f = none ∧
    ∃ cd : ConDecl, q.D.cons c = some cd ∧ q.D.funs f = some (testerDecl c cd)
  accessors : ∀ f r dn n a, E.accessorOf f = some (r, dn, n, a) → E.sigOf f = none ∧ B.testerOf f = none ∧
    ∃ c cd k cs, q.D.cons c = some cd ∧ q.D.funs f = some (accessorDecl c cd k cs) ∧ cd.args[k]? = some a ∧
      r = accessorRef c cd k ∧ dn = cd.data ∧ n = cd.ntys
  widenings : ∀ f, E.widening f = true →
    E.sigOf f = none ∧ E.accessorOf f = none ∧ B.testerOf f = none ∧
      ∀ d : FunDecl, q.D.funs f = some d → d.ret.reflectSlot = .fixed .integer
  prims : ReflectPrimInputsAgree q
  ops : ReflectOpInputsAgree q
  noTopApp : (∀ f sig, E.sigOf f = some sig → sig.ret.NoTopApp) ∧
    ∀ f r dn n a, E.accessorOf f = some (r, dn, n, a) → a.NoTopApp

/-- 定数の式の入力（証明の上限だけを替える）でも、対応は保たれる。 -/
theorem ReflectInputsAgree.forConstant {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (h : ReflectInputsAgree q B E Renv) (path : List Nat) : ReflectInputsAgree (q.forConstant path) B E Renv :=
  ⟨⟨h.decls.sigs, h.decls.cons, h.decls.bodyCons⟩, ⟨h.patterns.cons, h.patterns.atoms, h.patterns.ctors,
      h.patterns.fields⟩,
    h.testers, h.accessors, h.widenings, h.prims.forConstant path, h.ops.forConstant path, h.noTopApp⟩

/-- 閉じた経路の本体の再検査の入力（`CheckDeclarations.definitionInput`）で対応が成り立てば、開いた経路の入力
（`CheckOpenDeclarations.definitionInput`）でも成り立つ。開いた経路の入力は形成の入力の範囲の kind の列だけを替え、対応は
宣言の表・形成の入力の原子の一覧と data の構成子の一覧・組込みの表・演算子の表だけを読む。 -/
theorem ReflectInputsAgree.definitionInput_open {q : Check.Input} {d : Def} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} (h : ReflectInputsAgree (CheckDeclarations.definitionInput q d) B E Renv) :
    ReflectInputsAgree (CheckOpenDeclarations.definitionInput q d) B E Renv :=
  ⟨⟨h.decls.sigs, h.decls.cons, h.decls.bodyCons⟩, ⟨h.patterns.cons, h.patterns.atoms, h.patterns.ctors,
      h.patterns.fields⟩,
    h.testers, h.accessors, h.widenings, h.prims, h.ops, h.noTopApp⟩

/-- 局所を積んでも、対応は保たれる（宣言の部分は局所の列によらない）。 -/
theorem ReflectInputsAgree.push {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (h : ReflectInputsAgree q B E Renv) (t : Option Term) (a : Ty) : ReflectInputsAgree q B (E.push t a) Renv :=
  ⟨⟨h.decls.sigs, h.decls.cons, h.decls.bodyCons⟩, h.patterns, h.testers, h.accessors, h.widenings, h.prims,
    h.ops, h.noTopApp⟩

theorem ReflectTermEnv.pushAll_decls (E : ReflectTermEnv) (bs : List (Option Term × Ty)) :
    (E.pushAll bs).sigOf = E.sigOf ∧ (E.pushAll bs).conOf = E.conOf ∧ (E.pushAll bs).accessorOf = E.accessorOf ∧
      (E.pushAll bs).widening = E.widening := by
  induction bs generalizing E with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨t, a⟩ := b
    exact ih (E.push t a)

theorem ReflectInputsAgree.pushAll {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (h : ReflectInputsAgree q B E Renv) (bs : List (Option Term × Ty)) : ReflectInputsAgree q B (E.pushAll bs) Renv := by
  obtain ⟨h1, h2, h3, h4⟩ := ReflectTermEnv.pushAll_decls E bs
  refine ⟨⟨?_, ?_, h.decls.bodyCons⟩, h.patterns, ?_, ?_, ?_, h.prims, h.ops, ?_⟩
  · rw [h1]; exact h.decls.sigs
  · rw [h2]; exact h.decls.cons
  · rw [h1]; exact h.testers
  · rw [h1, h3]; exact h.accessors
  · rw [h1, h3, h4]; exact h.widenings
  · rw [h1, h3]; exact h.noTopApp

/-- 検査の支持: 文脈・関数の結果の型・検査の型・案内が、型付けの入力の原子の有限の集まりの上にある（検査の比較
`rawTyEq` と部分型の証明書の検査を型の等しさと部分型として読むための条件）。`input` は形成の入力の健全性で、パターンの
束縛の型の支持（`CheckPatterns.surfacePatTy_support`・`altsTy_support`）に要る。 -/
structure CheckSupportForReflection (q : Check.Input) (Γ : Ctx) (R : Option Ty) (a : Ty) (g : Guide) : Prop where
  ctx : CheckFormation.CtxSupport q.formation.atoms Γ
  ret : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms)
  ty : a.Support (· ∈ q.formation.atoms)
  guide : g.Support q.formation.atoms
  input : q.formation.Sound q.D.core

/-- 式の言明の、一つの入力・文脈・型・案内についての形。断片の条件の末尾は、検査の位置が `.tail` であることと合わせる
（`E_ReturnTail` は `.tail` の位置でだけ通り、`E_ReturnOther` を写しの対象から除く）。 -/
def Expr.ReflectTypedAt (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (e : Expr) (q : Check.Input)
    (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path' : List Nat) (a : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (g : Guide) : Prop :=
  ∀ o, ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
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
  ∀ o, ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    b.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R a g → Check.BlockSupport q b →
    (∀ x ∈ path, Pred.TypeArgsSafe S x) → Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → ReflectTypedResult S a o

/-- 本体の写しの相互再帰の、ブロックの言明。 -/
def Block.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (b : Block) : Prop :=
  ∀ q rows Δ C Γ Φ R p path' a ε E path g, Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g

/-- 本体の写しの相互再帰の、腕の列の言明: 写しは照合する値の項 `st` と型 `sr` で腕の列を写し、型付けは同じ型を値の
名前空間で一つずらした型 `sr.shiftV 1 0` と結果の型 `b` で腕の列を検査する（`matchE` では、写しは案内の型 `h.ty 0` を
使い、型付けは照合する値を文脈に積んだ後の `(h.ty 0).shiftV 1 0` を使う。腕の再帰はこの型を変えない）。照合する型を
写しと型付けで別に量化しないのは、外側の sort の位置が一致しても、パターンで取り出す要素・欄の型は対応しないからである
（例えば `List[Integer]` と `List[Boolean]`）。照合する値は安全で、照合する型は有限の原子の上にある（パターンの束縛の型の
支持に要る）。腕を除く条件 `excl` の項も安全とする。 -/
def Arms.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (arms : Arms) : Prop :=
  ∀ (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
    (p : Position) (path' : List Nat) (b : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (st : Option Term)
    (sr : Ty) (excl : Pred) (g : Guide) (o : ReflectSlotOut),
    ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    arms.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R b g →
    sr.Support (· ∈ q.formation.atoms) →
    CheckSource.ArmsSupport q.formation q.B arms → (∀ x ∈ path, Pred.TypeArgsSafe S x) → Pred.TypeArgsSafe S excl →
    ReflectValue.Safe S (st, sr.erase) →
    Check.checkArmsAt q rows Δ C Γ Φ R p path' arms (sr.shiftV 1 0) b ε g = true →
    arms.reflectCases? B E path st sr excl g = some o → ReflectTypedResult S b o

/-- 本体の写しの相互再帰の、式の列の言明: 列の各式が式の言明を持つ（各式の言明は、その式の断片の条件と検査の成功を
前提に持つので、`String.matches` のパターンの位置のように通常の断片の判定を省いた式にも条件を課さない）。 -/
def Exprs.ReflectTyped (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (es : Exprs) : Prop :=
  ∀ e ∈ es.reflectList, e.ReflectTyped S B Renv

/-! ### 検査器の組についての言明

上の言明（`Expr.ReflectTypedAt` など）は、閉じた経路の検査器（`Check.checkExprAt` など）の成功を前提に持つ。同じ形で、
検査器の組 `K` の成功を前提に持つ言明を置く。閉じた経路の言明は `K := Check.reflectChecker` の言明と定義から等しい
（`Expr.reflectTypedAt_iff_for` など）。開いた経路の検査器の組（`CheckOpen.reflectChecker`）に当てると、範囲の引数を
持つ関数の本体の言明になる。 -/

/-- 式の言明の、検査器の組 `K` についての形。 -/
def Expr.ReflectTypedAtFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (e : Expr)
    (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
    (p : Position) (path' : List Nat) (a : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (g : Guide) : Prop :=
  ∀ o, ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    e.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R a g → Check.ExprSupport q e →
    (∀ x ∈ path, Pred.TypeArgsSafe S x) → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → ReflectTypedResult S a o

/-- 式の言明の、検査器の組 `K` についての全ての入力・文脈・位置・型・環境・経路・案内の形。 -/
def Expr.ReflectTypedFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (e : Expr) :
    Prop :=
  ∀ q rows Δ C Γ Φ R p path' a ε E path g, Expr.ReflectTypedAtFor K S B Renv e q rows Δ C Γ Φ R p path' a ε E path g

/-- ブロックの言明の、検査器の組 `K` についての形。 -/
def Block.ReflectTypedAtFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv)
    (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (R : Option Ty) (p : Position) (path' : List Nat) (a : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred)
    (g : Guide) : Prop :=
  ∀ o, ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    b.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R a g → Check.BlockSupport q b →
    (∀ x ∈ path, Pred.TypeArgsSafe S x) → K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → ReflectTypedResult S a o

/-- ブロックの言明の、検査器の組 `K` についての全ての入力などの形。 -/
def Block.ReflectTypedFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv)
    (b : Block) : Prop :=
  ∀ q rows Δ C Γ Φ R p path' a ε E path g, Block.ReflectTypedAtFor K S B Renv b q rows Δ C Γ Φ R p path' a ε E path g

/-- 腕の列の言明の、検査器の組 `K` についての形（前提と結論は `Arms.ReflectTyped` と同じ）。 -/
def Arms.ReflectTypedFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv)
    (arms : Arms) : Prop :=
  ∀ (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
    (p : Position) (path' : List Nat) (b : Ty) (ε : Eff) (E : ReflectTermEnv) (path : List Pred) (st : Option Term)
    (sr : Ty) (excl : Pred) (g : Guide) (o : ReflectSlotOut),
    ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals → E.Safe S →
    arms.reflectOk Renv (decide (p = .tail)) = true → CheckSupportForReflection q Γ R b g →
    sr.Support (· ∈ q.formation.atoms) →
    CheckSource.ArmsSupport q.formation q.B arms → (∀ x ∈ path, Pred.TypeArgsSafe S x) → Pred.TypeArgsSafe S excl →
    ReflectValue.Safe S (st, sr.erase) →
    K.checkArmsAt q rows Δ C Γ Φ R p path' arms (sr.shiftV 1 0) b ε g = true →
    arms.reflectCases? B E path st sr excl g = some o → ReflectTypedResult S b o

/-- 式の列の言明の、検査器の組 `K` についての形。 -/
def Exprs.ReflectTypedFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv)
    (es : Exprs) : Prop :=
  ∀ e ∈ es.reflectList, e.ReflectTypedFor K S B Renv

theorem Expr.reflectTypedAt_iff_for {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide} :
    Expr.ReflectTypedAt S B Renv e q rows Δ C Γ Φ R p path' a ε E path g ↔
      Expr.ReflectTypedAtFor Check.reflectChecker S B Renv e q rows Δ C Γ Φ R p path' a ε E path g := Iff.rfl

theorem Expr.reflectTyped_iff_for {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr} :
    e.ReflectTyped S B Renv ↔ e.ReflectTypedFor Check.reflectChecker S B Renv := Iff.rfl

theorem Block.reflectTypedAt_iff_for {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide} :
    Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g ↔
      Block.ReflectTypedAtFor Check.reflectChecker S B Renv b q rows Δ C Γ Φ R p path' a ε E path g := Iff.rfl

theorem Block.reflectTyped_iff_for {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block} :
    b.ReflectTyped S B Renv ↔ b.ReflectTypedFor Check.reflectChecker S B Renv := Iff.rfl

theorem Arms.reflectTyped_iff_for {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {arms : Arms} :
    arms.ReflectTyped S B Renv ↔ arms.ReflectTypedFor Check.reflectChecker S B Renv := Iff.rfl

theorem Exprs.reflectTyped_iff_for {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {es : Exprs} :
    es.ReflectTyped S B Renv ↔ es.ReflectTypedFor Check.reflectChecker S B Renv := Iff.rfl

/-- パイプの右辺の子の言明（検査器の組 `K` の版）: 右辺が呼出し・構成子の呼出しなら、その引数の列の言明。パイプの検査
（`E_PipeCallDirect`・`E_PipeConCall`）と写しは右辺を一つの呼出しの式として扱わず、左辺と右辺の引数の列を直に検査し
写すので、右辺の式の言明からは引数の列の言明を取り出せない。相互再帰の組み上げでは、式の帰納法の結論を
`Expr.ReflectTypedWithPipeFor`（式の言明とこの言明の組）にする。呼出し・構成子の呼出しの場合は、引数の列の帰納法の仮定が
そのままこの言明になる。 -/
def Expr.ReflectPipeChildrenFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) :
    Expr → Prop
  | .call _ _ _ es => es.ReflectTypedFor K S B Renv
  | .conCall _ _ es => es.ReflectTypedFor K S B Renv
  | _ => True

/-- パイプの右辺の子の言明（閉じた経路の検査器の組）。 -/
def Expr.ReflectPipeChildren (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) : Expr → Prop :=
  Expr.ReflectPipeChildrenFor Check.reflectChecker S B Renv

/-- 式の帰納法の結論（検査器の組 `K` の版）: 式の言明と、パイプの右辺の子の言明。 -/
def Expr.ReflectTypedWithPipeFor (K : ReflectChecker) (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv)
    (e : Expr) : Prop :=
  e.ReflectTypedFor K S B Renv ∧ e.ReflectPipeChildrenFor K S B Renv

/-- 式の帰納法の結論: 式の言明と、パイプの右辺の子の言明。 -/
def Expr.ReflectTypedWithPipe (S : List SortSlot) (B : ReflectBodyEnv) (Renv : ReflectEnv) (e : Expr) : Prop :=
  e.ReflectTyped S B Renv ∧ e.ReflectPipeChildren S B Renv

theorem Expr.ReflectTypedWithPipeFor.call {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {f : Expr} {labels : List (Option String)} {positions : List Nat} {es : Exprs}
    (h : (Expr.call f labels positions es).ReflectTypedFor K S B Renv) (hs : es.ReflectTypedFor K S B Renv) :
    (Expr.call f labels positions es).ReflectTypedWithPipeFor K S B Renv := ⟨h, hs⟩

theorem Expr.ReflectTypedWithPipe.call {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {es : Exprs}
    (h : (Expr.call f labels positions es).ReflectTyped S B Renv) (hs : es.ReflectTyped S B Renv) :
    (Expr.call f labels positions es).ReflectTypedWithPipe S B Renv := Expr.ReflectTypedWithPipeFor.call (K := Check.reflectChecker) h hs

theorem Expr.ReflectTypedWithPipeFor.conCall {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {c : ConName} {ts : List Ty} {es : Exprs} (h : (Expr.conCall c ts es).ReflectTypedFor K S B Renv)
    (hs : es.ReflectTypedFor K S B Renv) : (Expr.conCall c ts es).ReflectTypedWithPipeFor K S B Renv := ⟨h, hs⟩

theorem Expr.ReflectTypedWithPipe.conCall {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {es : Exprs} (h : (Expr.conCall c ts es).ReflectTyped S B Renv) (hs : es.ReflectTyped S B Renv) :
    (Expr.conCall c ts es).ReflectTypedWithPipe S B Renv := Expr.ReflectTypedWithPipeFor.conCall (K := Check.reflectChecker) h hs

/-- 呼出し・構成子の呼出しでない式では、式の言明だけで帰納法の結論になる（検査器の組 `K` の版）。 -/
theorem Expr.ReflectTypedWithPipeFor.of_typed {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {e : Expr} (h : e.ReflectTypedFor K S B Renv)
    (hc : ∀ f labels positions es, e ≠ .call f labels positions es)
    (hk : ∀ c ts es, e ≠ .conCall c ts es) : e.ReflectTypedWithPipeFor K S B Renv := by
  refine ⟨h, ?_⟩
  cases e
  all_goals first
    | trivial
    | (exact absurd rfl (hc _ _ _ _))
    | (exact absurd rfl (hk _ _ _))

/-- 呼出し・構成子の呼出しでない式では、式の言明だけで帰納法の結論になる。 -/
theorem Expr.ReflectTypedWithPipe.of_typed {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (h : e.ReflectTyped S B Renv) (hc : ∀ f labels positions es, e ≠ .call f labels positions es)
    (hk : ∀ c ts es, e ≠ .conCall c ts es) : e.ReflectTypedWithPipe S B Renv :=
  Expr.ReflectTypedWithPipeFor.of_typed (K := Check.reflectChecker) h hc hk

/-- パターンの束縛の型の位置の対応の言明: 写しが照合する型 `reflected` で束縛の列 `bs` を作り、型付けが同じ型を値の
名前空間で `k` だけずらした型（`matchE` の腕では `k = 1`、`bindPat`・`lastPat` では `k = 0`）で束縛の型の列 `δ` を作れば、
二つは位置ごとに同じ sort の位置を持つ。同じ欄の位置を二度書いた record のパターンは、`Pattern.Valid` が断り
（`Pattern.Valid.record_nodup`）、写しも作らない（`Pattern.reflectMatch?` の位置の判定）。 -/
def Pattern.ReflectBindSlots (q : Check.Input) (B : ReflectBodyEnv) (pat : Pattern) : Prop :=
  ∀ (k : Nat) (reflected : Ty) (st : Option Term) (δ : List Ty) (pr : Pred) (bs : List (Option Term × Ty)),
    ReflectPatternDeclsAgree q B → q.formation.Sound q.D.core → reflected.Support (· ∈ q.formation.atoms) →
    CheckPatterns.surfacePatTy q.formation q.D pat (reflected.shiftV k 0) = some δ →
    pat.reflectMatch? B st reflected = some (pr, bs) →
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot

theorem Pattern.reflectBindSlots_wild (q : Check.Input) (B : ReflectBodyEnv) : Pattern.ReflectBindSlots q B .wild := by
  intro k reflected st δ pr bs _ _ _ hδ hr
  rw [CheckPatterns.surfacePatTy_wild] at hδ
  cases hδ
  simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr
  rfl

theorem Pattern.reflectBindSlots_var (q : Check.Input) (B : ReflectBodyEnv) : Pattern.ReflectBindSlots q B .var := by
  intro k reflected st δ pr bs _ _ _ hδ hr
  rw [CheckPatterns.surfacePatTy_var] at hδ
  cases hδ
  simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr
  simp [Ty.reflectSlot_normWith, Ty.reflectSlot_shiftV]

/-- パターンの言明から、束縛を積んだ後の見える局所の対応を得る。 -/
theorem ReflectVisibleLocalsAgree.pushAll_of_bindSlots {q : Check.Input} {B : ReflectBodyEnv} {pat : Pattern}
    {Γ : Ctx} {E : ReflectTermEnv} (h : ReflectVisibleLocalsAgree Γ E.locals) (hp : Pattern.ReflectBindSlots q B pat)
    {k : Nat} {reflected : Ty} {st : Option Term} {δ : List Ty} {pr : Pred} {bs : List (Option Term × Ty)}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core)
    (hs : reflected.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.surfacePatTy q.formation q.D pat (reflected.shiftV k 0) = some δ)
    (hr : pat.reflectMatch? B st reflected = some (pr, bs)) :
    ReflectVisibleLocalsAgree (bindParams Γ δ) (E.pushAll bs).locals :=
  h.pushAll (hp k reflected st δ pr bs hD hq hs hδ hr)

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
theorem Expr.ReflectTypedAtFor.of_peeled {K : ReflectChecker} (hK : K.CoreSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (hread : Expr.ReflectReadsPeeled B e) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {E : ReflectTermEnv}
    {path : List Pred}
    (hnode : ∀ a ε g, g.reflectPeel = g → Expr.ReflectTypedAtFor K S B Renv e q rows Δ C Γ Φ R p path' a ε E path g)
    (g : Guide) (a : Ty) (ε : Eff) : Expr.ReflectTypedAtFor K S B Renv e q rows Δ C Γ Φ R p path' a ε E path g := by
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
    · obtain ⟨hc', hs⟩ := hK.expr_refine hsup.ty hgs.1 hc
      have ih := Expr.ReflectTypedAtFor.of_peeled hK hread hnode g' (h.ty 0) ε o hD hV hE hok
        ⟨hsup.ctx, hsup.ret, hgs.1.ty 0, hgs.2, hsup.input⟩ hes hpath hc' ho'
      exact ⟨ih.1, ih.2.weaken (SlotCompatible.of_eq hs)⟩
    · obtain ⟨hc', hs⟩ := hK.expr_sub hsup.ty hgs.1 hc
      have ih := Expr.ReflectTypedAtFor.of_peeled hK hread hnode g' (h.ty 0) (h.eff 0) o hD hV hE hok
        ⟨hsup.ctx, hsup.ret, hgs.1.ty 0, hgs.2, hsup.input⟩ hes hpath hc' ho'
      exact ⟨ih.1, ih.2.weaken hs⟩
    · rw [hK.layer_mismatch.1] at hc
      cases hc
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

theorem Expr.ReflectTypedAt.of_peeled {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (hread : Expr.ReflectReadsPeeled B e) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {E : ReflectTermEnv}
    {path : List Pred}
    (hnode : ∀ a ε g, g.reflectPeel = g → Expr.ReflectTypedAt S B Renv e q rows Δ C Γ Φ R p path' a ε E path g)
    (g : Guide) (a : Ty) (ε : Eff) : Expr.ReflectTypedAt S B Renv e q rows Δ C Γ Φ R p path' a ε E path g :=
  Expr.ReflectTypedAtFor.of_peeled Check.reflectChecker_coreSpec hread hnode g a ε

/-- ブロックの言明の、案内の層の版（`B_Sub` の層は子のブロックの型の位置を一方向に移す。`E_Sub`・`E_Refine` の層では
ブロックの検査は通らない）。 -/
theorem Block.ReflectTypedAtFor.of_peeled {K : ReflectChecker} (hK : K.CoreSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (hread : Block.ReflectReadsPeeled B b) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {E : ReflectTermEnv}
    {path : List Pred}
    (hnode : ∀ a ε g, g.reflectPeel = g → Block.ReflectTypedAtFor K S B Renv b q rows Δ C Γ Φ R p path' a ε E path g)
    (g : Guide) (a : Ty) (ε : Eff) : Block.ReflectTypedAtFor K S B Renv b q rows Δ C Γ Φ R p path' a ε E path g := by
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
    · rw [hK.layer_mismatch.2.2] at hc
      cases hc
    · rw [hK.layer_mismatch.2.1] at hc
      cases hc
    · obtain ⟨hc', hs⟩ := hK.block_sub hsup.ty hgs.1 hc
      have ih := Block.ReflectTypedAtFor.of_peeled hK hread hnode g' (h.ty 0) (h.eff 0) o hD hV hE hok
        ⟨hsup.ctx, hsup.ret, hgs.1.ty 0, hgs.2, hsup.input⟩ hes hpath hc' ho'
      exact ⟨ih.1, ih.2.weaken hs⟩
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

theorem Block.ReflectTypedAt.of_peeled {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (hread : Block.ReflectReadsPeeled B b) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {E : ReflectTermEnv}
    {path : List Pred}
    (hnode : ∀ a ε g, g.reflectPeel = g → Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g)
    (g : Guide) (a : Ty) (ε : Eff) : Block.ReflectTypedAt S B Renv b q rows Δ C Γ Φ R p path' a ε E path g :=
  Block.ReflectTypedAtFor.of_peeled Check.reflectChecker_coreSpec hread hnode g a ε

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
theorem Expr.ReflectTypedFor.paren {K : ReflectChecker} (hK : K.CoreSpec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTypedFor K S B Renv) : (Expr.paren x).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_paren B x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_paren ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      have hs := guideSupport_single hsup.guide
      exact ih q rows Δ C Γ Φ R p (child path' 0) a ε E path ge o hD hV hE (by simpa only [Expr.reflectOk] using hok)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2, hsup.input⟩ hes hpath (hK.paren_inv hc) hx

theorem Expr.ReflectTyped.paren {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.paren x).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.paren Check.reflectChecker_coreSpec ih

/-- 式のブロック: 子のブロックの言明を、`E_Block` の節点の子の案内と同じ文脈・位置・型で当てる。 -/
theorem Expr.ReflectTypedFor.block {K : ReflectChecker} (hK : K.CoreSpec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {b : Block}
    (ih : b.ReflectTypedFor K S B Renv) : (Expr.block b).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_block B b) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_block ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gb], _ =>
      have hs := guideSupport_single hsup.guide
      exact ih q rows Δ C Γ Φ R p (child path' 0) a ε E path gb o hD hV hE (by simpa only [Expr.reflectOk] using hok)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2, hsup.input⟩ hes hpath (hK.blockE_inv hc) hx

theorem Expr.ReflectTyped.block {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (ih : b.ReflectTyped S B Renv) : (Expr.block b).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.block Check.reflectChecker_coreSpec ih

/-- ブロックの最後の式: 子の式の言明を、`B_Last` の節点の子の案内と同じ文脈・位置・型で当てる。 -/
theorem Block.ReflectTypedFor.last {K : ReflectChecker} (hK : K.CoreSpec) {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {e : Expr}
    (ih : e.ReflectTypedFor K S B Renv) : (Block.last e).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_last B e) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨gs, hgs, hx⟩ := Block.reflectCases?_last ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      have hs := guideSupport_single hsup.guide
      exact ih q rows Δ C Γ Φ R p (child path' 0) a ε E path ge o hD hV hE (by simpa only [Block.reflectOk] using hok)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2, hsup.input⟩ hes hpath (hK.last_inv hc) hx

theorem Block.ReflectTyped.last {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (ih : e.ReflectTyped S B Renv) : (Block.last e).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.last Check.reflectChecker_coreSpec ih

/-- 末尾の `return`: 断片の条件は末尾の位置でだけ `return` を許すので、検査の位置は `.tail` であり、案内は
`E_ReturnTail`（`E_ReturnOther` は `.other` の位置を求めるので通らない）。子は関数の結果の型 `r` で末尾の位置で検査
され、検査の型 `a` は `r` と等しい（支持の下で `rawTyEq` は型の等しさ）。 -/
theorem Expr.ReflectTypedFor.returnE {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.ControlSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {x : Expr}
    (ih : x.ReflectTypedFor K S B Renv) : (Expr.returnE t x).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_returnE B t x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : p = .tail ∧ x.reflectOk Renv true = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true, decide_eq_true_eq] using hok
  obtain ⟨rfl, hokx⟩ := hok'
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_returnE ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [ge], _ =>
      have hs := guideSupport_single hsup.guide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain ⟨r', rfl, hra, hcx⟩ := hC.return_inv hr hc
      have hra := (CheckCompare.rawTyEq_spec (hsup.ret r' rfl) hsup.ty).mp hra
      subst hra
      exact ih q rows Δ C Γ Φ (some r') .tail (child path' 0) r' ε E path ge o hD hV hE (by simpa using hokx)
        ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2, hsup.input⟩ hes.2 hpath hcx hx

theorem Expr.ReflectTyped.returnE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.returnE t x).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.returnE Check.reflectChecker_coreSpec Check.reflectChecker_controlSpec ih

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
theorem Expr.ReflectTypedFor.constE {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.ControlSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {body : Expr}
    (ih : body.ReflectTypedFor K S B Renv) : (Expr.constE t body).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_constE B t body) ?_ g a ε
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
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gb], _ =>
      obtain ⟨hta, hcb⟩ := hC.const_inv hc
      have hta' := (CheckCompare.rawTyEq_spec hes.1 hsup.ty).mp hta
      subst hta'
      have hs := guideSupport_single hsup.guide
      exact ih (q.forConstant path') rows [] C (Γ.map fun _ => none) [] R .other (child path' 0) t Eff.empty E path gb o'
        (hD.forConstant path') hV.hide hE (by simpa [Expr.reflectOk] using hok)
        ⟨CheckFormation.ctxSupport_hide _ Γ, hsup.ret, hsup.ty, hs.2, hsup.input⟩ hes.2 hpath hcb ho'

theorem Expr.ReflectTyped.constE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {body : Expr}
    (ih : body.ReflectTyped S B Renv) : (Expr.constE t body).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.constE Check.reflectChecker_coreSpec Check.reflectChecker_controlSpec ih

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

/-- 葉の組: 局所の参照の式は、層を外した案内では `E_Local` の規則だけで通り、文脈の位置の型が検査の型と等しい
（支持の下で `rawTyEq` は型の等しさ）。案内の層を外した案内が `E_Local` のほかの規則の節点なら、検査は通らない。 -/
def ReflectChecker.LocalSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {i : Nat} {a : Ty} {ε : Eff} {g : Guide},
    CheckFormation.CtxSupport q.formation.atoms Γ → a.Support (· ∈ q.formation.atoms) → g.reflectPeel = g →
    K.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true → ∃ t, Γ[i]? = some (some t) ∧ t = a

/-- 葉の組: 真偽値の文字の式は、層を外した案内では `E_Literal` の規則だけで通り、検査の型は真偽値の型である
（支持の下で `rawTyEq` は型の等しさ）。 -/
def ReflectChecker.BoolLitSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {b : Bool} {a : Ty} {ε : Eff} {g : Guide},
    a.Support (· ∈ q.formation.atoms) → g.reflectPeel = g →
    K.checkExprAt q rows Δ C Γ Φ R p path (.literal (.boolean b)) a ε g = true → a = .base .boolean

/-- 葉の組: 局所の参照と真偽値の文字の分解の事実。 -/
structure ReflectChecker.LeafSpec (K : ReflectChecker) : Prop where
  local_inv : K.LocalSpec
  boolLit_inv : K.BoolLitSpec

theorem Check.reflectChecker_local : Check.reflectChecker.LocalSpec := by
  intro q rows Δ C Γ Φ R p path i a ε g hctx hty hp hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true at hc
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
          exact ⟨t, ht, (CheckCompare.rawTyEq_spec (hctx i t ht) hty).mp hc.2.1⟩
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

theorem Check.reflectChecker_boolLit : Check.reflectChecker.BoolLitSpec := by
  intro q rows Δ C Γ Φ R p path b a ε g ha he hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.literal (.boolean b)) a ε g = true at hc
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    case E_Literal =>
      match cs with
      | [] =>
        simp only [Bool.and_eq_true, Check.resultEq] at hc
        have hta := (CheckCompare.rawTyEq_spec (show (Ty.base .boolean).Support (· ∈ q.formation.atoms) from trivial)
          ha).mp hc.2.1
        exact hta.symm
      | _ :: _ => simp at hc
    all_goals
      match cs with
      | [g'] =>
        exfalso
        simp only [Check.Guide.reflectPeel] at he
        have h1 := Check.Guide.reflectPeel_sizeOf g'
        rw [he] at h1
        simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
        omega
      | [] => simp at hc
      | _ :: _ :: _ => simp at hc

theorem Check.reflectChecker_leafSpec : Check.reflectChecker.LeafSpec where
  local_inv := Check.reflectChecker_local
  boolLit_inv := Check.reflectChecker_boolLit

/-- 局所の参照: 写しの結果は環境の局所の組の項の場合分けで安全であり、検査（`E_Local` の節点）は文脈の位置 `i` の型が
検査の型と等しいことを確かめる（支持の下で `rawTyEq` は型の等しさ）。見える局所の対応から、結果の位置はその型の位置で
ある。案内の層を外した案内が `E_Local` のほかの規則の節点なら、検査は通らない（`E_Sub`・`E_Refine` の一つの子の節点は
層を外すと別の案内になる）。 -/
theorem Expr.ReflectTypedFor.local {K : ReflectChecker} (hK : K.CoreSpec) (hL : K.LeafSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} (i : Nat) :
    (Expr.local i).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_local B i) ?_ g a ε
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
  obtain ⟨t, ht, rfl⟩ := hL.local_inv hsup.ctx hsup.ty hp hc
  exact ⟨hsafe, (Expr.reflectCases?_local_atSlot_visible hV ht ho).atExpected⟩

theorem Expr.ReflectTyped.local {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (i : Nat) :
    (Expr.local i).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.local Check.reflectChecker_coreSpec Check.reflectChecker_leafSpec i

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
theorem Block.ReflectTypedFor.bind {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BlockSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind} {t : Ty}
    {e : Expr} {rest : Block} (ihe : e.ReflectTypedFor K S B Renv) (ihr : rest.ReflectTypedFor K S B Renv) :
    (Block.bind k t e rest).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_bind B k t e rest) ?_ g a ε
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
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨hce, hcr⟩ := hB.bind_inv hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hte : ReflectTypedResult S t oe :=
        ihe q rows Δ C Γ Φ R .other (child path' 0) t ε E path ge oe hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hes.1, hs.2.1, hsup.input⟩ hes.2.1 hpath hce hoe
      have hrest : ∀ c ∈ oe.cases, ∀ o', rest.reflectCases? B (E.push c.2.1 t) (reflectPathWith path c.1) gr = some o' →
          ReflectTypedResult S (a.shiftV 1 0) o' := by
        intro c hc' o' ho'
        exact ihr q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p (child path' 1)
          (a.shiftV 1 0) (ε.shiftV 1 0) (E.push c.2.1 t) (reflectPathWith path c.1) gr o'
          (hD.push c.2.1 t) (hV.push c.2.1 t) (hE.push_cases_compatible hte.1 hte.2 c hc') hok'.2
          ⟨CheckFormation.CtxSupport.extend hsup.ctx hes.1, CheckSupportForReflection.ret_shift hsup.ret 1 0,
            (Ty.support_shiftV_iff _ _ _ _).mpr hsup.ty, hs.2.2, hsup.input⟩ hes.2.2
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

theorem Block.ReflectTyped.bind {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind} {t : Ty}
    {e : Expr} {rest : Block} (ihe : e.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Block.bind k t e rest).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.bind Check.reflectChecker_coreSpec Check.reflectChecker_blockSpec ihe ihr

theorem Expr.reflectReadsPeeled_ite (B : ReflectBodyEnv) (c : Expr) (yes no : Block) :
    Expr.ReflectReadsPeeled B (.ite c yes no) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 条件分岐: 条件の言明を `E_If` の節点の子の案内と案内の型 `h.ty 0` で当て、その結果の述語 `p` を足した経路で、二つの
枝の言明を、型付けが枝を検査する事実（`h.factsAt 0`・`h.factsAt 1`）・位置・型で当てる。結果の場合は、二つの枝の場合に
guard を付けたものであり、二つの枝の結果の位置の対応から、検査の型への対応を持つ。 -/
theorem Expr.ReflectTypedFor.ite {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.ControlSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr} {yes no : Block}
    (ihc : c.ReflectTypedFor K S B Renv) (ihy : yes.ReflectTypedFor K S B Renv) (ihn : no.ReflectTypedFor K S B Renv) :
    (Expr.ite c yes no).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_ite B c yes no) ?_ g a ε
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
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gc, gy, gn], _ =>
      obtain ⟨hcc, hcy, hcn⟩ := hC.ite_inv hc
      have hs : hh.Support q.formation.atoms ∧ gc.Support q.formation.atoms ∧ gy.Support q.formation.atoms ∧
          gn.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
      have htc : ReflectTypedResult S (hh.ty 0) oc :=
        ihc q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gc oc hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2.1, hsup.input⟩ hes.1 hpath hcc hoc
      have hpcs : Pred.TypeArgsSafe S pc := reflectCasesPred?_safe htc.1.1 hpc
      have hty : ReflectTypedResult S a oy :=
        ihy q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) a ε E (reflectPathWith path pc) gy oy hD hV hE hok'.2.1
          ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2.1, hsup.input⟩ hes.2.1 (reflectPathWith_safe hpath hpcs) hcy hoy
      have htn : ReflectTypedResult S a on :=
        ihn q rows Δ C Γ (hh.factsAt 1) R p (child path' 2) a ε E (reflectPathWith path (reflectNot pc)) gn on hD hV hE
          hok'.2.2 ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2.2, hsup.input⟩ hes.2.2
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

theorem Expr.ReflectTyped.ite {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr} {yes no : Block}
    (ihc : c.ReflectTyped S B Renv) (ihy : yes.ReflectTyped S B Renv) (ihn : no.ReflectTyped S B Renv) :
    (Expr.ite c yes no).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.ite Check.reflectChecker_coreSpec Check.reflectChecker_controlSpec ihc ihy ihn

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
    change ((p.cons c).map fun cd => (cd.data, cd.ntys, cd.args)) = some (dn, n, tys) at hc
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
theorem Block.ReflectTypedFor.empty {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BlockSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    Block.empty.ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_empty B) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Block.reflectCases?_empty_atSlot ho
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [], _ =>
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp (hB.empty_inv hc)
      subst hta
      refine ⟨⟨?_, fun _ hb => by cases hb⟩, by simpa only [Ty.erase] using hslot.atExpected⟩
      intro c hc'
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact ⟨True.intro, True.intro, rfl⟩

theorem Block.ReflectTyped.empty {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    Block.empty.ReflectTyped S B Renv :=
  Block.ReflectTypedFor.empty (S := S) (B := B) (Renv := Renv) Check.reflectChecker_coreSpec
    Check.reflectChecker_blockSpec

/-- 値を捨てる文: 捨てる式の言明を `B_Discard` の節点の案内の型 `h.ty 0` で当て、続きの言明を同じ文脈・経路・型で当てる。
結果の場合は続きの場合であり、義務は二つを並べたものである。 -/
theorem Block.ReflectTypedFor.discard {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BlockSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {rest : Block} (ihe : e.ReflectTypedFor K S B Renv) (ihr : rest.ReflectTypedFor K S B Renv) :
    (Block.discard e rest).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_discard B e rest) ?_ g a ε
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
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge, gr], _ =>
      have hc := hB.discard_inv hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hte : ReflectTypedResult S (hh.ty 0) oe :=
        ihe q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path ge oe hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2.1, hsup.input⟩ hes.1 hpath hc.1 hoe
      have htr : ReflectTypedResult S a or :=
        ihr q rows Δ C Γ Φ R p (child path' 1) a ε E path gr or hD hV hE hok'.2
          ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2, hsup.input⟩ hes.2 hpath hc.2 hor
      refine ⟨⟨htr.1.1, ?_⟩, htr.2⟩
      intro ob hob
      rcases List.mem_append.mp hob with hob | hob
      · exact hte.1.2 ob hob
      · exact htr.1.2 ob hob

theorem Block.ReflectTyped.discard {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {rest : Block} (ihe : e.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Block.discard e rest).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.discard Check.reflectChecker_coreSpec Check.reflectChecker_blockSpec ihe ihr

/-- 否定: 子の言明を `E_Not` の節点の案内の型 `h.ty 0` で当てる。結果は子の述語の否定の真偽値の場合であり、検査は
検査の型が真偽値であることを確かめる。 -/
theorem Expr.ReflectTypedFor.not {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.ControlSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTypedFor K S B Renv) : (Expr.not x).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_not B x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Expr.reflectCases?_not_atSlot ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [gx], _ =>
      have hc := hC.not_inv hc
      have hs := guideSupport_single hsup.guide
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp hc.1
      subst hta
      have htx : ReflectTypedResult S (hh.ty 0) ox :=
        ih q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gx ox hD hV hE (by simpa [Expr.reflectOk] using hok)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2, hsup.input⟩ hes hpath hc.2 hox
      exact ⟨⟨reflectPredCases_safe True.intro (reflectNot_typeArgsSafe (reflectCasesPred?_safe htx.1.1 hpx)),
        htx.1.2⟩, by simpa only [Ty.erase] using hslot.atExpected⟩

theorem Expr.ReflectTyped.not {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.not x).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.not Check.reflectChecker_coreSpec Check.reflectChecker_controlSpec ih

/-! ### 真偽値の文字、短絡の演算、値を捨てる最後の文 -/

/-- 真偽値の文字の検査の位置: 文字を型 `a` で検査に通せば、真偽値の位置から `a` の位置へ一方向の対応がある（`E_Literal`
の節点は文字の型と検査の型の等しさを確かめ、包摂の層は一方向に、篩の導入の層は位置を変えずに移す）。短絡の演算の三つの
子の形で、結果の型 `a` で検査する `false`・`true` の文字から結果の位置を得るのに使う。 -/
theorem ReflectChecker.checkExprAt_boolLit_slot {K : ReflectChecker} (hK : K.CoreSpec) (hL : K.LeafSpec)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Bool} (g : Guide) (a : Ty)
    (ε : Eff) (ha : a.Support (· ∈ q.formation.atoms)) (hg : g.Support q.formation.atoms)
    (hc : K.checkExprAt q rows Δ C Γ Φ R p path (.literal (.boolean b)) a ε g = true) :
    SlotCompatible (ErasedTy.sort .boolean).reflectSlot a.reflectSlot := by
  rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr, hgeq, he⟩
  · have hta := hL.boolLit_inv ha he hc
    subst hta
    exact SlotCompatible.of_eq (by simp [Ty.reflectSlot, Ty.sortSlot, Ty.sort?, ErasedTy.reflectSlot])
  · have hgs : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
      rw [hgeq] at hg
      exact guideSupport_single hg
    rw [hgeq] at hc
    rcases hr with rfl | rfl | rfl
    · obtain ⟨hc', hs⟩ := hK.expr_refine ha hgs.1 hc
      have ih := ReflectChecker.checkExprAt_boolLit_slot hK hL g' (h.ty 0) ε (hgs.1.ty 0) hgs.2 hc'
      rw [← hs]
      exact ih
    · obtain ⟨hc', hs⟩ := hK.expr_sub ha hgs.1 hc
      have ih := ReflectChecker.checkExprAt_boolLit_slot hK hL g' (h.ty 0) (h.eff 0) (hgs.1.ty 0) hgs.2 hc'
      exact ih.trans hs
    · rw [hK.layer_mismatch.1] at hc
      cases hc
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

theorem Check.checkExprAt_boolLit_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Bool} (g : Guide) (a : Ty)
    (ε : Eff) (ha : a.Support (· ∈ q.formation.atoms)) (hg : g.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.literal (.boolean b)) a ε g = true) :
    SlotCompatible (ErasedTy.sort .boolean).reflectSlot a.reflectSlot :=
  ReflectChecker.checkExprAt_boolLit_slot Check.reflectChecker_coreSpec Check.reflectChecker_leafSpec g a ε ha hg hc

theorem Expr.reflectReadsPeeled_and (B : ReflectBodyEnv) (l r : Expr) : Expr.ReflectReadsPeeled B (.and l r) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_or (B : ReflectBodyEnv) (l r : Expr) : Expr.ReflectReadsPeeled B (.or l r) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

private theorem orElse_children {g : Guide} {rule : Rule} {gs : List Guide}
    (h : ((g.reflectChildren [rule] 2).orElse fun _ => g.reflectChildren [rule] 3) = some gs) :
    g.reflectChildren [rule] 2 = some gs ∨ g.reflectChildren [rule] 3 = some gs := by
  cases h2 : g.reflectChildren [rule] 2 with
  | some gs2 => left; rw [h2] at h; exact h
  | none => right; rw [h2] at h; exact h

/-- 短絡の演算の結果の安全と位置: 二つの子の写しの結果が安全で、その述語から作った真偽値の場合が結果なら、結果は安全で、
真偽値の位置から検査の型の位置へ一方向の対応があれば、検査の型への位置の対応を持つ。 -/
private theorem shortCircuit_result {S : List SortSlot} {a : Ty} {ol or' : ReflectSlotOut} {P : Pred}
    (hl : ReflectSlotOut.Safe S ol) (hr : ReflectSlotOut.Safe S or') (hP : Pred.TypeArgsSafe S P)
    (hslot : SlotCompatible (ErasedTy.sort .boolean).reflectSlot a.reflectSlot) :
    ReflectTypedResult S a { cases := reflectPredCases .truth P, obligations := ol.obligations ++ or'.obligations } := by
  refine ⟨⟨reflectPredCases_safe True.intro hP, ?_⟩, ?_⟩
  · intro ob hob
    rcases List.mem_append.mp hob with hob | hob
    · exact hl.2 ob hob
    · exact hr.2 ob hob
  · intro c hc
    rw [reflectPredCases_type c hc, ErasedTy.reflectSlot_erase]
    exact hslot

/-- 短絡の演算の組: `and`・`or` の二つの子の案内では検査の型は真偽値で、左辺は案内の型、右辺は真偽値の型で検査され、
三つの子の案内では右辺と、偽（`and`）・真（`or`）の文字が検査の型で検査される。 -/
def ReflectChecker.ShortSpec (K : ReflectChecker) : Prop :=
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gl gr : Guide},
    a.Support (· ∈ q.formation.atoms) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true →
    a = .base .boolean ∧ K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (hh.ty 0) ε gl = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) r (.base .boolean) ε gr = true) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gl gr gf : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (hh.ty 0) ε gl = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) r a ε gr = true ∧
      K.checkExprAt q rows Δ C Γ Φ R p (child path 2) (.literal (.boolean false)) a ε gf = true) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gl gr : Guide},
    a.Support (· ∈ q.formation.atoms) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true →
    a = .base .boolean ∧ K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (hh.ty 0) ε gl = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) r (.base .boolean) ε gr = true) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gl gr gt : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (hh.ty 0) ε gl = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) r a ε gr = true ∧
      K.checkExprAt q rows Δ C Γ Φ R p (child path 2) (.literal (.boolean true)) a ε gt = true)

theorem Check.reflectChecker_shortSpec : Check.reflectChecker.ShortSpec := by
  refine ⟨fun ha hc => ?_, fun hc => ?_, fun ha hc => ?_, fun hc => ?_⟩
  all_goals
    simp only [Check.reflectChecker] at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
  · exact ⟨((CheckCompare.rawTyEq_spec (by trivial) ha).mp hc.2.1).symm, hc.2.2.1, hc.2.2.2.2.2.2.1⟩
  · exact ⟨hc.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
  · exact ⟨((CheckCompare.rawTyEq_spec (by trivial) ha).mp hc.2.1).symm, hc.2.2.1, hc.2.2.2.2.2.2.1⟩
  · exact ⟨hc.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩

/-- 短絡の `and`: 左辺を案内の型 `h.ty 0` で当て、右辺を左辺の述語を足した経路と、型付けが右辺を検査する事実・位置で
当てる。二つの子の案内では検査の型は真偽値であり、三つの子の案内（条件の位置の篩付き）では右辺を検査の型 `a` で当て、
結果の位置は、検査の型 `a` で検査する `false` の文字から得る（`Check.checkExprAt_boolLit_slot`）。 -/
theorem Expr.ReflectTypedFor.and {K : ReflectChecker} (hK : K.CoreSpec) (hL : K.LeafSpec) (hS : K.ShortSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l r : Expr}
    (ihl : l.ReflectTypedFor K S B Renv) (ihr : r.ReflectTypedFor K S B Renv) :
    (Expr.and l r).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_and B l r) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : l.reflectOk Renv false = true ∧ r.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true] using hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨or', hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs2 := orElse_children hgs
  have hnode : g = .unknown ∨ ∃ hh, g = .node .E_And hh gs ∧ (gs.length = 2 ∨ gs.length = 3) := by
    rcases hgs2 with hgs2 | hgs2
    · rcases Check.Guide.reflectChildren_eq_some hgs2 with hu | ⟨r', hh, hr, hn, hl⟩
      · exact Or.inl (hp ▸ hu)
      · simp only [List.mem_singleton] at hr
        subst hr
        exact Or.inr ⟨hh, hp ▸ hn, Or.inl hl⟩
    · rcases Check.Guide.reflectChildren_eq_some hgs2 with hu | ⟨r', hh, hr, hn, hl⟩
      · exact Or.inl (hp ▸ hu)
      · simp only [List.mem_singleton] at hr
        subst hr
        exact Or.inr ⟨hh, hp ▸ hn, Or.inr hl⟩
  rcases hnode with rfl | ⟨hh, rfl, hl⟩
  · rw [hK.unknown.1] at hc
    cases hc
  · have hsg := hsup.guide
    simp only [Check.Guide.Support] at hsg
    rcases hl with hl | hl
    · match gs, hl with
      | [gl, gr], _ =>
        simp only [Check.GuidesSupport] at hsg
        obtain ⟨hta, hcl, hcr⟩ := hS.1 hsup.ty hc
        subst hta
        have htl : ReflectTypedResult S (hh.ty 0) ol :=
          ihl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hok'.1)
            ⟨hsup.ctx, hsup.ret, hsg.1.ty 0, hsg.2.1, hsup.input⟩ hes.1 hpath hcl hol
        have hpls : Pred.TypeArgsSafe S pl := reflectCasesPred?_safe htl.1.1 hpl
        have htr : ReflectTypedResult S (.base .boolean) or' :=
          ihr q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) (.base .boolean) ε E (reflectPathWith path pl) gr or'
            hD hV hE hok'.2 ⟨hsup.ctx, hsup.ret, trivial, hsg.2.2.1, hsup.input⟩ hes.2 (reflectPathWith_safe hpath hpls)
            hcr hor
        have hprs : Pred.TypeArgsSafe S pr := reflectCasesPred?_safe htr.1.1 hpr
        exact shortCircuit_result htl.1 htr.1 ⟨hpls, hprs⟩ (SlotCompatible.of_eq (by simp [Ty.reflectSlot, Ty.sortSlot, Ty.sort?, ErasedTy.reflectSlot]))
    · match gs, hl with
      | [gl, gr, gf], _ =>
        simp only [Check.GuidesSupport] at hsg
        obtain ⟨hcl, hcr, hcf⟩ := hS.2.1 hc
        have htl : ReflectTypedResult S (hh.ty 0) ol :=
          ihl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hok'.1)
            ⟨hsup.ctx, hsup.ret, hsg.1.ty 0, hsg.2.1, hsup.input⟩ hes.1 hpath hcl hol
        have hpls : Pred.TypeArgsSafe S pl := reflectCasesPred?_safe htl.1.1 hpl
        have htr : ReflectTypedResult S a or' :=
          ihr q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) a ε E (reflectPathWith path pl) gr or'
            hD hV hE hok'.2 ⟨hsup.ctx, hsup.ret, hsup.ty, hsg.2.2.1, hsup.input⟩ hes.2 (reflectPathWith_safe hpath hpls)
            hcr hor
        have hprs : Pred.TypeArgsSafe S pr := reflectCasesPred?_safe htr.1.1 hpr
        exact shortCircuit_result htl.1 htr.1 ⟨hpls, hprs⟩
          (ReflectChecker.checkExprAt_boolLit_slot hK hL gf a ε hsup.ty hsg.2.2.2.1 hcf)

theorem Expr.ReflectTyped.and {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l r : Expr}
    (ihl : l.ReflectTyped S B Renv) (ihr : r.ReflectTyped S B Renv) : (Expr.and l r).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.and Check.reflectChecker_coreSpec Check.reflectChecker_leafSpec Check.reflectChecker_shortSpec
    ihl ihr

/-- 短絡の `or`: `and` と同じ形で、右辺は左辺の述語の否定を足した経路で当て、三つの子の案内の結果の位置は `true` の
文字から得る。 -/
theorem Expr.ReflectTypedFor.or {K : ReflectChecker} (hK : K.CoreSpec) (hL : K.LeafSpec) (hS : K.ShortSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l r : Expr}
    (ihl : l.ReflectTypedFor K S B Renv) (ihr : r.ReflectTypedFor K S B Renv) :
    (Expr.or l r).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_or B l r) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : l.reflectOk Renv false = true ∧ r.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true] using hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨or', hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs2 := orElse_children hgs
  have hnode : g = .unknown ∨ ∃ hh, g = .node .E_Or hh gs ∧ (gs.length = 2 ∨ gs.length = 3) := by
    rcases hgs2 with hgs2 | hgs2
    · rcases Check.Guide.reflectChildren_eq_some hgs2 with hu | ⟨r', hh, hr, hn, hl⟩
      · exact Or.inl (hp ▸ hu)
      · simp only [List.mem_singleton] at hr
        subst hr
        exact Or.inr ⟨hh, hp ▸ hn, Or.inl hl⟩
    · rcases Check.Guide.reflectChildren_eq_some hgs2 with hu | ⟨r', hh, hr, hn, hl⟩
      · exact Or.inl (hp ▸ hu)
      · simp only [List.mem_singleton] at hr
        subst hr
        exact Or.inr ⟨hh, hp ▸ hn, Or.inr hl⟩
  rcases hnode with rfl | ⟨hh, rfl, hl⟩
  · rw [hK.unknown.1] at hc
    cases hc
  · have hsg := hsup.guide
    simp only [Check.Guide.Support] at hsg
    rcases hl with hl | hl
    · match gs, hl with
      | [gl, gr], _ =>
        simp only [Check.GuidesSupport] at hsg
        obtain ⟨hta, hcl, hcr⟩ := hS.2.2.1 hsup.ty hc
        subst hta
        have htl : ReflectTypedResult S (hh.ty 0) ol :=
          ihl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hok'.1)
            ⟨hsup.ctx, hsup.ret, hsg.1.ty 0, hsg.2.1, hsup.input⟩ hes.1 hpath hcl hol
        have hpls : Pred.TypeArgsSafe S pl := reflectCasesPred?_safe htl.1.1 hpl
        have htr : ReflectTypedResult S (.base .boolean) or' :=
          ihr q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) (.base .boolean) ε E (reflectPathWith path (reflectNot pl))
            gr or' hD hV hE hok'.2 ⟨hsup.ctx, hsup.ret, trivial, hsg.2.2.1, hsup.input⟩ hes.2
            (reflectPathWith_safe hpath (reflectNot_typeArgsSafe hpls)) hcr hor
        have hprs : Pred.TypeArgsSafe S pr := reflectCasesPred?_safe htr.1.1 hpr
        exact shortCircuit_result htl.1 htr.1 ⟨hpls, hprs⟩ (SlotCompatible.of_eq (by simp [Ty.reflectSlot, Ty.sortSlot, Ty.sort?, ErasedTy.reflectSlot]))
    · match gs, hl with
      | [gl, gr, gt], _ =>
        simp only [Check.GuidesSupport] at hsg
        obtain ⟨hcl, hcr, hcf⟩ := hS.2.2.2 hc
        have htl : ReflectTypedResult S (hh.ty 0) ol :=
          ihl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hok'.1)
            ⟨hsup.ctx, hsup.ret, hsg.1.ty 0, hsg.2.1, hsup.input⟩ hes.1 hpath hcl hol
        have hpls : Pred.TypeArgsSafe S pl := reflectCasesPred?_safe htl.1.1 hpl
        have htr : ReflectTypedResult S a or' :=
          ihr q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) a ε E (reflectPathWith path (reflectNot pl)) gr or'
            hD hV hE hok'.2 ⟨hsup.ctx, hsup.ret, hsup.ty, hsg.2.2.1, hsup.input⟩ hes.2
            (reflectPathWith_safe hpath (reflectNot_typeArgsSafe hpls)) hcr hor
        have hprs : Pred.TypeArgsSafe S pr := reflectCasesPred?_safe htr.1.1 hpr
        exact shortCircuit_result htl.1 htr.1 ⟨hpls, hprs⟩
          (ReflectChecker.checkExprAt_boolLit_slot hK hL gt a ε hsup.ty hsg.2.2.2.1 hcf)

theorem Expr.ReflectTyped.or {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l r : Expr}
    (ihl : l.ReflectTyped S B Renv) (ihr : r.ReflectTyped S B Renv) : (Expr.or l r).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.or Check.reflectChecker_coreSpec Check.reflectChecker_leafSpec Check.reflectChecker_shortSpec
    ihl ihr

theorem Block.reflectReadsPeeled_lastBind (B : ReflectBodyEnv) (k : BindKind) (t : Ty) (e : Expr) :
    Block.ReflectReadsPeeled B (.lastBind k t e) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Block.reflectReadsPeeled_lastDiscard (B : ReflectBodyEnv) (e : Expr) :
    Block.ReflectReadsPeeled B (.lastDiscard e) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 束縛で終わるブロック: 束縛する式を注釈の型 `t` で当てる。結果は unit の値の場合で、guard は束縛する式の場合の guard、
検査（`B_LastBind`）は検査の型が unit であることを確かめる。 -/
theorem Block.ReflectTypedFor.lastBind {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BlockSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {t : Ty} {e : Expr} (ih : e.ReflectTypedFor K S B Renv) : (Block.lastBind k t e).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_lastBind B k t e) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Block.reflectCases?_lastBind_atSlot ho
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      have hc := hB.lastBind_inv hc
      have hs := guideSupport_single hsup.guide
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp hc.1
      subst hta
      have hte : ReflectTypedResult S t oe :=
        ih q rows Δ C Γ Φ R .other (child path' 0) t ε E path ge oe hD hV hE (by simpa [Block.reflectOk] using hok)
          ⟨hsup.ctx, hsup.ret, hes.1, hs.2, hsup.input⟩ hes.2 hpath hc.2 hoe
      refine ⟨⟨?_, hte.1.2⟩, by simpa only [Ty.erase] using hslot.atExpected⟩
      intro c hc'
      obtain ⟨⟨g0, t0, a0⟩, hc0, rfl⟩ := List.mem_map.mp hc'
      exact ⟨(hte.1.1 _ hc0).1, True.intro, rfl⟩

theorem Block.ReflectTyped.lastBind {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {t : Ty} {e : Expr} (ih : e.ReflectTyped S B Renv) : (Block.lastBind k t e).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.lastBind Check.reflectChecker_coreSpec Check.reflectChecker_blockSpec ih

/-- 値を捨てて終わるブロック: 捨てる式を案内の型 `h.ty 0` で当てる。結果は unit の値の場合である。 -/
theorem Block.ReflectTypedFor.lastDiscard {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BlockSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (ih : e.ReflectTypedFor K S B Renv) : (Block.lastDiscard e).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_lastDiscard B e) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Block.reflectCases?_lastDiscard_atSlot ho
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.2] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl with
    | [ge], _ =>
      have hc := hB.lastDiscard_inv hc
      have hs := guideSupport_single hsup.guide
      have hta := (CheckCompare.rawTyEq_spec (by trivial) hsup.ty).mp hc.1
      subst hta
      have hte : ReflectTypedResult S (hh.ty 0) oe :=
        ih q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path ge oe hD hV hE (by simpa [Block.reflectOk] using hok)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2, hsup.input⟩ hes hpath hc.2 hoe
      refine ⟨⟨?_, hte.1.2⟩, by simpa only [Ty.erase] using hslot.atExpected⟩
      intro c hc'
      obtain ⟨⟨g0, t0, a0⟩, hc0, rfl⟩ := List.mem_map.mp hc'
      exact ⟨(hte.1.1 _ hc0).1, True.intro, rfl⟩

theorem Block.ReflectTyped.lastDiscard {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (ih : e.ReflectTyped S B Renv) : (Block.lastDiscard e).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.lastDiscard Check.reflectChecker_coreSpec Check.reflectChecker_blockSpec ih

/-! ## 判定の関数と欄の参照の出所 -/

/-- 材料から作る入力（`Materials.input`）の関数の宣言は、材料のプログラムの関数の検索（`Program.lookupFun`。通常の
定義、欄の参照、構成子の判定の順）が見つけた宣言である（信頼する宣言は空欄だけを補う）。 -/
theorem CheckTables.Materials.input_lookup (m : CheckTables.Materials) (base : Check.Input) :
    ∀ g x, m.program.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → (m.input base).D.funs g = some x := by
  intro g x h
  show ((m.program.declarations.funs g).or _) = _
  have h1 : m.program.declarations.funs g = some x := h
  rw [h1]
  rfl

/-- プログラムの関数の検索（`Program.reflectFunKind`）が何も見つけない名前は、写しの環境で `@reflect` の関数・欄の参照・
判定の関数のどれでもない。 -/
theorem Program.reflectFunKind_none {p : Program} {g : FunName} (h : p.reflectFunKind g = none) :
    p.reflectCallSig g = none ∧ p.reflectAccessorOf g = none ∧
      ∀ formation U f, (p.reflectBodyEnv formation U f).testerOf g = none := by
  unfold Program.reflectFunKind Program.lookupFun at h
  cases hd : p.defs g with
  | some _ => rw [hd] at h; cases h
  | none =>
    have hsig : p.reflectCallSig g = none := by unfold Program.reflectCallSig; rw [hd]
    cases ha : p.accessors g with
    | some ck =>
      obtain ⟨c, k⟩ := ck
      rw [hd, ha] at h
      have hc : p.cons c = none := Option.map_eq_none_iff.mp h
      refine ⟨hsig, ?_, ?_⟩
      · unfold Program.reflectAccessorOf
        simp [hd, ha, hc]
      · intro formation U f
        simp [Program.reflectBodyEnv, hd, ha]
    | none =>
      refine ⟨hsig, ?_, ?_⟩
      · unfold Program.reflectAccessorOf
        simp [hd, ha]
      · intro formation U f
        rw [hd, ha] at h
        cases ht : p.testers g with
        | none => simp [Program.reflectBodyEnv, hd, ha, ht]
        | some c =>
          rw [ht] at h
          have hc : p.cons c = none := Option.map_eq_none_iff.mp h
          simp [Program.reflectBodyEnv, hd, ha, ht, hc]

/-- 型付けの入力の宣言の表が、プログラムの構成子の表と関数の検索の結果を持てば、本体の写しの環境
（`p.reflectBodyEnv q.formation`・`p.reflectTermEnv d`）と断片の判定の環境（`ReflectEnv.ofProgramWithWidening p`）は、
入力と対応する。写しの環境の欄の型は構成子の宣言の欄（`Program.reflectValueFieldTys`）なので、パターンの宣言の対応の
欄の型は構成子の表の一致から得る。判定の関数と欄の参照の出所は、写しの環境が関数の検索と同じ優先順（通常の定義、
欄の参照、構成子の判定）で引くことから得る。幅を広げる変換の名前の型付けの宣言（標準の宣言の補完）の結果の sort
（`hwiden`）と、写しが扱う組込みの署名の結果の sort（`hprim`）と、写しが扱う演算子の組込みの結果の sort（`hops`）と、
`@reflect` の関数の結果の型と構成子の宣言の欄の型の最上位が `tapp` でないこと（`hkinds`。署名の条件と変性の検査から
得る）は前提に取る。 -/
theorem ReflectInputsAgree.of_program {q : Check.Input} {p : Program} {U : ReflectUniverse} {f : FunName} {d : Def}
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp) :
    ReflectInputsAgree q (Program.reflectBodyEnv q.formation p U f) (p.reflectTermEnv d)
      (ReflectEnv.ofProgramWithWidening p) := by
  have hfuns : ∀ g d', p.defs g = some d' → q.D.funs g = some d'.toFunDecl := by
    intro g d' hd
    exact hlook g _ (by unfold Program.lookupFun; rw [hd])
  refine ⟨ReflectDeclsAgree.of_declarations hcons hfuns, ⟨hcons.symm, rfl, rfl, ?_⟩, ?_, ?_, ?_, hprim, hops, ?_, ?_⟩
  · intro c cd hc
    rw [hcons] at hc
    show p.reflectValueFieldTys c = cd.args
    simp only [Program.reflectValueFieldTys, hc]
  · intro g c hb
    have hb' : (match p.defs g with
        | some _ => none
        | none => match p.accessors g with
          | some _ => none
          | none => (p.testers g).bind fun c => (p.cons c).map fun _ => c) = some c := hb
    cases hd : p.defs g with
    | some _ => rw [hd] at hb'; cases hb'
    | none =>
      cases ha : p.accessors g with
      | some _ => rw [hd, ha] at hb'; cases hb'
      | none =>
        rw [hd, ha] at hb'
        simp only at hb'
        obtain ⟨c', ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
        obtain ⟨cd, hc, rfl⟩ := Option.map_eq_some_iff.mp hb'
        refine ⟨?_, cd, by rw [hcons]; exact hc, hlook g _ ?_⟩
        · show p.reflectCallSig g = none
          unfold Program.reflectCallSig
          rw [hd]
        · unfold Program.lookupFun
          simp [hd, ha, ht, hc]
  · intro g r dn n a hacc
    have h' : p.reflectAccessorOf g = some (r, dn, n, a) := hacc
    unfold Program.reflectAccessorOf at h'
    cases hd : p.defs g with
    | some _ => rw [hd] at h'; cases h'
    | none =>
      cases ha : p.accessors g with
      | none => rw [hd, ha] at h'; cases h'
      | some ck =>
        obtain ⟨c, k⟩ := ck
        rw [hd, ha] at h'
        simp only at h'
        obtain ⟨cd, hc, h'⟩ := Option.bind_eq_some_iff.mp h'
        obtain ⟨a', ha', he⟩ := Option.map_eq_some_iff.mp h'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine ⟨?_, ?_, c, cd, k, accessorConstructors p.dataConstructors cd k, by rw [hcons]; exact hc,
          hlook g _ ?_, ha', rfl, rfl, rfl⟩
        · show p.reflectCallSig g = none
          unfold Program.reflectCallSig
          rw [hd]
        · simp only [Program.reflectBodyEnv, hd, ha]
        · unfold Program.lookupFun
          simp [hd, ha, hc]
  · intro g hw
    have hw' : (reflectWideningNames.contains g && (p.reflectFunKind g).isNone) = true := hw
    obtain ⟨hmem, hnone⟩ := Bool.and_eq_true_iff.mp hw'
    have hk : p.reflectFunKind g = none := Option.isNone_iff_eq_none.mp hnone
    obtain ⟨hsig, hacc, htest⟩ := Program.reflectFunKind_none hk
    exact ⟨hsig, hacc, htest q.formation U f, hwiden g (List.contains_iff_mem.mp hmem) hk⟩
  · intro g sig hs
    have h' : p.reflectCallSig g = some sig := hs
    unfold Program.reflectCallSig at h'
    cases hd : p.defs g with
    | none => rw [hd] at h'; cases h'
    | some d' =>
      rw [hd] at h'
      by_cases hr : p.isReflectFun g = true
      · simp only [hr, ite_true, Option.some.injEq] at h'
        subst h'
        exact hkinds.1 g d' hd hr
      · simp [hr] at h'
  · intro g r dn n a hacc
    have h' : p.reflectAccessorOf g = some (r, dn, n, a) := hacc
    unfold Program.reflectAccessorOf at h'
    cases hd : p.defs g with
    | some _ => rw [hd] at h'; cases h'
    | none =>
      cases ha : p.accessors g with
      | none => rw [hd, ha] at h'; cases h'
      | some ck =>
        obtain ⟨c, k⟩ := ck
        rw [hd, ha] at h'
        simp only at h'
        obtain ⟨cd, hc, h'⟩ := Option.bind_eq_some_iff.mp h'
        obtain ⟨a', ha', he⟩ := Option.map_eq_some_iff.mp h'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact hkinds.2 c cd hc _ (List.mem_iff_getElem?.mpr ⟨k, ha'⟩)

/-! ## 支持の出所

検査の支持（`CheckSupportForReflection`）の文脈・結果の型・検査の型は、既存の健全性の定理が前提とする定義の支持
（`CheckDeclarations.DefSupport` の `signature`）から依存列の末尾まで進めて得る。注釈の支持（`Check.BlockSupport`）は
同じ `DefSupport` の `body` である（型付けの検査の成功からは得ない。末尾の `return` の注釈は検査に使われない）。
案内の支持は、案内の有限化（`CheckFinite.guide`）から得る。 -/

theorem reflectClosedGuide_support {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {body : Block} {a : Ty} {ε : Eff} {g : Guide}
    (h : reflectClosedGuide q rows C Γ Φ path body a ε = some g) : g.Support q.formation.atoms := by
  unfold reflectClosedGuide at h
  split at h
  · cases h
    exact CheckFinite.guide_support _ _
  · cases h

theorem reflectOpenGuide_support {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {path : List Nat} {body : Block} {a : Ty} {ε : Eff} {g : Guide}
    (h : reflectOpenGuide q rows C Γ Φ path body a ε = some g) : g.Support q.formation.atoms := by
  unfold reflectOpenGuide at h
  split at h
  · cases h
    exact CheckFinite.guide_support _ _
  · cases h

theorem reflectGuideTel_support
    {guide : Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Option Guide}
    {q : Check.Input} {rows : List Bool} {C : TypeCtx} {path : List Nat} {body : Block}
    (hg : ∀ Γ Φ a ε g, guide q rows C Γ Φ path body a ε = some g → g.Support q.formation.atoms)
    (t : Tel) (Γ : Ctx) (Φ : List Pred) {g : Guide}
    (h : reflectGuideTel guide q rows C Γ Φ path t body = some g) : g.Support q.formation.atoms := by
  rw [reflectGuideTel_end] at h
  exact hg _ _ _ _ _ h

/-- 定義の本体の案内は、閉じた経路と開いた経路のどちらでも、入力の原子の有限の集まりの上にある（開いた経路の入力は
範囲の種類だけを替え、原子は同じ）。 -/
theorem Def.reflectGuide?_support {q : Check.Input} {path : List Nat} {d : Def} {g : Guide}
    (h : d.reflectGuide? q path = some g) : g.Support q.formation.atoms := by
  unfold Def.reflectGuide? at h
  split at h
  · have h1 := reflectGuideTel_support (fun _ _ _ _ _ hg => reflectClosedGuide_support hg) _ _ _ h
    exact h1
  · have h1 := reflectGuideTel_support (fun _ _ _ _ _ hg => reflectOpenGuide_support hg) _ _ _ h
    exact h1

/-- 実入口の案内は、準備の後の入力の原子の有限の集まりの上にある。 -/
theorem Program.reflectGuideFor?_support {q : Check.Input} {p : Program} {f : FunName} {g : Guide}
    (h : p.reflectGuideFor? q f = some g) : g.Support (CheckPreparation.prepare q p).input.formation.atoms := by
  obtain ⟨_, _, _, _, hg⟩ := Program.reflectGuideFor?_eq h
  have h1 := Def.reflectGuide?_support hg
  exact h1

/-- 依存列の末尾の文脈と結果の型の支持: 始めの文脈と依存列が有限の原子の上にあれば、末尾まで進めた文脈と結果の型も
同じ原子の上にある。 -/
theorem telBodyEnd_support {s : List Atom} : (t : Tel) → (Γ : Ctx) → (Φ : List Pred) →
    CheckFormation.CtxSupport s Γ → t.Support (· ∈ s) →
    CheckFormation.CtxSupport s (telBodyEnd Γ Φ t).1 ∧ (telBodyEnd Γ Φ t).2.2.1.Support (· ∈ s)
  | .done _ _, _, _, hΓ, ht => ⟨hΓ, ht.1⟩
  | .param _ a rest, Γ, Φ, hΓ, ht =>
    telBodyEnd_support rest (Γ.extend a) (Φ.map Pred.lift) (CheckFormation.CtxSupport.extend hΓ ht.1) ht.2

/-- 腕の guard の検査の文脈（継続の型の局所を隠す `hideConts`）でも、見える位置の対応は保たれる。 -/
theorem ReflectVisibleLocalsAgree.hideConts {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectVisibleLocalsAgree Γ L) :
    ReflectVisibleLocalsAgree (Refinement.hideConts Γ) L := by
  refine ⟨by simp only [Refinement.hideConts, List.length_map]; exact h.1, fun i a ha => ?_⟩
  simp only [Refinement.hideConts, List.getElem?_map] at ha
  cases hg : Γ[i]? with
  | none => simp [hg] at ha
  | some o =>
    rw [hg] at ha
    cases o with
    | none => simp at ha
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at ha
      split at ha
      · cases ha
      · cases ha
        exact h.2 i _ hg

/-- 定義の支持と形成の入力の健全性と案内の支持から、本体の検査の位置（依存列の末尾の文脈、関数の結果の型、検査の型も
同じ）での検査の支持を得る。 -/
theorem CheckSupportForReflection.of_defSupport {q : Check.Input} {d : Def} {g : Guide}
    (hd : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core) (hg : g.Support q.formation.atoms) :
    CheckSupportForReflection q (telBodyEnd [] [] d.toFunDecl.tel).1 (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1)
      (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 g := by
  obtain ⟨hc, ht⟩ := telBodyEnd_support d.toFunDecl.tel [] [] (Check.CtxSupport.empty _) hd.signature
  exact ⟨hc, fun r hr => by cases hr; exact ht, ht, hg, hq⟩

/-- 準備が恒等なとき、閉じた経路で検査する定義について、プログラムの検査の成功と、型付けの入力での定義の支持と形成の
入力の健全性から、`reflectGuideFor?` の案内で本体の再検査が通り、その案内と再検査の入力・位置で検査の支持の四つの欄
（文脈・結果の型・検査の型・案内）と入力の健全性が揃い、本体の注釈の支持も得られる。 -/
theorem Program.reflectGuideFor?_support_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core) :
    ∃ g, p.reflectGuideFor? q f = some g ∧
      d.ReflectRechecked { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } ([0] ++ [i]) g ∧
      CheckSupportForReflection
        (CheckDeclarations.definitionInput { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
        (telBodyEnd [] [] d.toFunDecl.tel).1 (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1)
        (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 g ∧
      Check.BlockSupport
        (CheckDeclarations.definitionInput { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
        d.body := by
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_rechecked_of_identity hid hc hi hd hk hb
  have hgs : g.Support q.formation.atoms := by
    have h1 := Program.reflectGuideFor?_support hg
    rw [hid] at h1
    exact h1
  exact ⟨g, hg, hr, CheckSupportForReflection.of_defSupport ⟨hs.signature, CheckDeclarations.definitionInput_blockSupport.mpr hs.body⟩ ⟨hq.ctors, hq.fields⟩ hgs,
    CheckDeclarations.definitionInput_blockSupport.mpr hs.body⟩

/-- 開いた経路の版: 準備が恒等で、プログラムの検査が成功すれば、範囲の引数を持つか本体が範囲の節を持つ定義 `f` について、
`reflectGuideFor?` は案内を作り、その案内で元の定義の本体の開いた経路の再検査が、関数の view と証明の上限を入れた入力と
位置 `[0, i, 1]` で通る。 -/
theorem Program.reflectGuideFor?_rechecked_of_identity_open {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false)) :
    ∃ g, p.reflectGuideFor? q f = some g ∧
      d.ReflectRecheckedOpen { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f }
        ([0] ++ [i]) g := by
  have hi' : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i := by rw [hid]; exact hi
  have hd' : (CheckPreparation.prepare q p).program.defs f = some d := by rw [hid]; exact hd
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_of_checkProgram_open hc hi' hd' hopen
  have hq : p.reflectFunInput q f = { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  rw [hq] at hr
  exact ⟨g, hg, hr⟩

/-- 開いた経路の版: 準備が恒等なとき、範囲の引数を持つか本体が範囲の節を持つ定義について、プログラムの検査の成功と、
型付けの入力での定義の支持と形成の入力の健全性から、`reflectGuideFor?` の案内で本体の開いた経路の再検査が通り、開いた
経路の入力（`CheckOpenDeclarations.definitionInput`）で検査の支持と本体の注釈の支持が得られる。開いた経路の入力は形成の
入力の範囲の kind の列だけを替えるので、原子の一覧と形成の入力の健全性はそのまま使え、本体の注釈の支持は
`CheckSource.blockSupport_rangeKinds` で移す。 -/
theorem Program.reflectGuideFor?_support_of_identity_open {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false))
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core) :
    ∃ g, p.reflectGuideFor? q f = some g ∧
      d.ReflectRecheckedOpen { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f }
        ([0] ++ [i]) g ∧
      CheckSupportForReflection
        (CheckOpenDeclarations.definitionInput
          { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
        (telBodyEnd [] [] d.toFunDecl.tel).1 (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1)
        (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 g ∧
      Check.BlockSupport
        (CheckOpenDeclarations.definitionInput
          { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
        d.body := by
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_rechecked_of_identity_open hid hc hi hd hopen
  have hgs : g.Support q.formation.atoms := by
    have h1 := Program.reflectGuideFor?_support hg
    rw [hid] at h1
    exact h1
  have hbody : Check.BlockSupport
      (CheckOpenDeclarations.definitionInput
        { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d) d.body :=
    CheckOpenDeclarations.definitionInput_blockSupport.mpr hs.body
  exact ⟨g, hg, hr, CheckSupportForReflection.of_defSupport ⟨hs.signature, hbody⟩ ⟨hq.ctors, hq.fields⟩ hgs, hbody⟩

end Surface

end Benitoite.Release.Refinement
