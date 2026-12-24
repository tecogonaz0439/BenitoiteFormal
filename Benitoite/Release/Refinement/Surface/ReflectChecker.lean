import Benitoite.Release.Refinement.Surface.ReflectTypedOperators

/-! # 本体の写しの言明が読む検査器の組と、規則ごとの分解の事実

本体の写しの言明（`Expr.ReflectTypedAt` など）は、検査器の成功から、規則ごとに子の検査の成功と型の位置の対応を
取り出して使う。範囲の引数を持つ関数や本体に範囲の節を持つ関数は、開いた経路の検査器（`CheckOpen.checkExprAt` など）で
型付けされる。二つの検査器で同じ言明を示せるよう、言明が使う事実を、検査器の組 `ReflectChecker` についての規則ごとの
命題（`ReflectChecker.SubSpec` など）に切り出し、組 `ReflectChecker.Spec` に束ねる。ここでは閉じた経路の検査器
（`Check.reflectChecker`）について示す（`Check.reflectChecker_spec`）。開いた経路の検査器は `ReflectCheckerOpen.lean`。

`Spec` の欄は、既存の閉じた経路の証明が `Check.checkExprAt` などを展開して使う事実を、規則ごとに抜き出したものである。
今の欄は、案内の無い場合、包摂の層（`E_Sub`・`B_Sub`）と篩の導入の層（`E_Refine`）と層の規則の取り違え、括弧（`E_Paren`）、
式のブロック（`E_Block`）、ブロックの最後の式（`B_Last`）、符号の反転（`E_Neg`）と二項演算（`E_Binary`）である。
演算子の欄は、頭の探索と依存列の具体化を露出させず、演算子の表の組込み、被演算子の型、子の検査と、組込みの署名の結果の
固定の sort から検査の型の位置への一方向の対応を返す。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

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

/-- 符号の反転（`E_Neg`）: 演算子の表の組込みと被演算子の型、子の検査、組込みの署名の結果の（範囲の対象でない）固定の
sort から検査の型の位置への一方向の対応。 -/
def NegSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gx : Guide},
    a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true →
    ∃ b ts lt, q.opPrim .neg t = some (b, ts) ∧ hh.operatorTypes [t] = [lt] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) x lt ε gx = true ∧
      ∀ s : «Sort», (∀ k, s ≠ .target k) → (∀ psig : PrimSig, q.B.sig b = some psig → psig.ret.sort? = some s) →
        SlotCompatible (.fixed s) a.reflectSlot

/-- 二項演算（`E_Binary`）。 -/
def BinarySpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Hints}
    {gl gr : Guide},
    a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true →
    ∃ b ts lt ut, q.opPrim (.binary op) t = some (b, ts) ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l lt ε gl = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 1) r ut ε gr = true ∧
      ∀ s : «Sort», (∀ k, s ≠ .target k) → (∀ psig : PrimSig, q.B.sig b = some psig → psig.ret.sort? = some s) →
        SlotCompatible (.fixed s) a.reflectSlot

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

/-- 本体の写しの言明が使う、規則ごとの分解の事実の組。 -/
structure Spec (K : ReflectChecker) : Prop where
  expr_sub : K.SubSpec
  expr_refine : K.RefineSpec
  block_sub : K.BlockSubSpec
  neg_inv : K.NegSpec
  binary_inv : K.BinarySpec
  unknown : K.UnknownSpec
  layer_mismatch : K.LayerMismatchSpec
  paren_inv : K.ParenSpec
  blockE_inv : K.BlockExprSpec
  last_inv : K.LastSpec

end ReflectChecker

/-- 閉じた経路の検査器の組。 -/
def Check.reflectChecker : ReflectChecker where
  checkExprAt := Check.checkExprAt
  checkBlockAt := Check.checkBlockAt
  checkArmsAt := Check.checkArmsAt
  checkTypesAt := Check.checkTypesAt

theorem Check.reflectChecker_sub : Check.reflectChecker.SubSpec :=
  fun ha hh hc => Check.checkExprAt_sub_compatible ha hh hc

theorem Check.reflectChecker_refine : Check.reflectChecker.RefineSpec :=
  fun ha hh hc => Check.checkExprAt_refine_slot ha hh hc

theorem Check.reflectChecker_blockSub : Check.reflectChecker.BlockSubSpec :=
  fun ha hh hc => Check.checkBlockAt_sub_compatible ha hh hc

theorem Check.reflectChecker_neg : Check.reflectChecker.NegSpec := by
  intro q rows Δ C Γ Φ R p path t x a ε hh gx ha hhs hc
  obtain ⟨b, ts, sg, ds, lt, hop, hhd, hl, hx, hv, hsub⟩ := Check.checkExprAt_neg (p := p) hc
  exact ⟨b, ts, lt, hop, hl, hx, fun s hs hsig => Check.operator_fixed_slot ha hhs hs hsig hhd hv hsub⟩

theorem Check.reflectChecker_binary : Check.reflectChecker.BinarySpec := by
  intro q rows Δ C Γ Φ R p path op t l r a ε hh gl gr ha hhs hc
  obtain ⟨b, ts, sg, ds, lt, ut, hop, hhd, hlu, hl, hr, hv, hsub⟩ := Check.checkExprAt_binary (p := p) hc
  exact ⟨b, ts, lt, ut, hop, hlu, hl, hr, fun s hs hsig => Check.operator_fixed_slot ha hhs hs hsig hhd hv hsub⟩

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

/-- 閉じた経路の検査器は、規則ごとの分解の事実を満たす。 -/
theorem Check.reflectChecker_spec : Check.reflectChecker.Spec where
  expr_sub := Check.reflectChecker_sub
  expr_refine := Check.reflectChecker_refine
  block_sub := Check.reflectChecker_blockSub
  neg_inv := Check.reflectChecker_neg
  binary_inv := Check.reflectChecker_binary
  unknown := Check.reflectChecker_unknown
  layer_mismatch := Check.reflectChecker_layerMismatch
  paren_inv := Check.reflectChecker_paren
  blockE_inv := Check.reflectChecker_blockE
  last_inv := Check.reflectChecker_last

end Benitoite.Release.Refinement.Surface
