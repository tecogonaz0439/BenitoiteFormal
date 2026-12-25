import Benitoite.Release.Refinement.Surface.ReflectCall

/-! # 本体の写しの言明の残りの形

式・式の列・ブロックの言明（`Expr.ReflectTyped`・`Exprs.ReflectTyped`・`Block.ReflectTyped`）のうち、前の文書で示して
いない形を示す。

- 写しが `none` を返す形（断片の外の形と `Block.builderBind`）は、言明の前提の写しの成功が偽なので一度に閉じる。
- 子を持たない定数の式（`Expr.reflectLeaf`）と引数の無い構成子（`.nullCon`）: 写しは案内を読まず、検査の型の位置は
  リテラルの型・data の型の位置で、写しの値の型の位置と同じである。
- `else if` の連鎖（`.elseIf`）は条件分岐と同じ形で、`else` の無い条件分岐（`.ifOnly`）は偽の枝の値を `()` にする。
- 値を捨てる文（`.seq`）は、捨てる式を `Unit`（または篩の付いた `Unit`）で検査し、続きの場合をそのまま返す。

符号の反転（`.neg`）と二項演算（`.binary`）の言明は、ここでは示さない。検査（`E_Neg`・`E_Binary`）は結果の型を
演算子の組込み（`q.opPrim`）の署名（`q.B.sig`）から読むが、`ReflectInputsAgree` はその署名の結果の sort を整数・
真偽値に限らない。写しは結果を整数の項・真偽値の述語にするので、演算子の組込みの署名の結果の sort が写しと違う入力では、
言明は成り立たない。

プログラムの検査（`CheckTables.checkProgram`）の変性の検査から、構成子の欄の型の最上位が型の構成子の適用でないことを
得る補題（`Program.cons_noTopApp_of_checkProgram`）も置く。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-! ## プログラムの検査の変性の検査 -/

private theorem require_ok'' {path : List Nat} {reason : String} {ok : Bool}
    (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

private theorem bind_ok_left {r s : Check.Result Unit} (h : (r >>= fun _ => s) = .ok ()) : r = .ok () := by
  cases r with
  | error e => cases h
  | ok v => rfl

/-- プログラムの検査が通れば、入力の変性の検査が通る（型付けと同じ準備は、宣言の表・名前の一覧・有限化の入力を
変えない）。 -/
theorem CheckTables.checkProgram_variance {q : Check.Input} {p : Program}
    (h : CheckTables.checkProgram q p = .ok ()) :
    CheckVariance.check q.formation q.D.core q.dataNames q.ctorNames = true := by
  have hq : (CheckPreparation.prepare q p).input.formation = q.formation ∧
      (CheckPreparation.prepare q p).input.D = q.D ∧
      (CheckPreparation.prepare q p).input.dataNames = q.dataNames ∧
      (CheckPreparation.prepare q p).input.ctorNames = q.ctorNames := by
    rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
    · rw [he]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [he]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hp : CheckTables.checkPreparedProgram (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program = .ok () := h
  unfold CheckTables.checkPreparedProgram at hp
  have hv := require_ok'' (bind_ok_left hp)
  rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2] at hv
  exact hv

/-- 表層の入口: プログラムの検査が通り、構成子の名前の一覧が入力の構成子の表を覆い、入力の構成子の表がプログラムの
構成子の表なら、プログラムの構成子の宣言の欄の型の最上位は `tapp` でない（変性の検査が欄を値の kind だけの文脈で
形成する）。 -/
theorem Program.cons_noTopApp_of_checkProgram {q : Check.Input} {p : Program}
    (hc : CheckTables.checkProgram q p = .ok ()) (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (hcons : q.D.cons = p.cons) : ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp := by
  intro c cd hcd
  have hv := CheckTables.checkProgram_variance hc
  have hctors := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).2).1
  have hcd' : q.D.core.cons c = some cd := by
    show q.D.cons c = some cd
    rw [hcons]
    exact hcd
  obtain ⟨path, hpath⟩ := CheckVariance.constructors_sound hctors c cd (hcomplete c cd hcd') hcd'
  exact CheckVariance.constructor_noTopApp hpath

/-- 表層の入口の `hkinds`（`ReflectInputsAgree.of_program` の前提）: `@reflect` の実入口の検査と、プログラムの検査の
変性の検査から。 -/
theorem Program.reflectKinds_of_checkProgram {q q' : Check.Input} {p : Program}
    (hc : CheckTables.checkProgram q p = .ok ()) (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (hcons : q.D.cons = p.cons) (hentry : p.reflectEntryOk q' = true) :
    (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp :=
  ⟨Program.reflectEntryOk_ret_noTopApp hentry, Program.cons_noTopApp_of_checkProgram hc hcomplete hcons⟩

/-! ## 写しが `none` を返す形 -/

/-- 写しが全ての環境・経路・案内で `none` を返す式（断片の外の形）の言明（検査器の組 `K` の版）。 -/
theorem Expr.ReflectTypedFor.of_none {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {e : Expr} (h : ∀ E path g, e.reflectCases? B E path g = none) : e.ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g o _ _ _ _ _ _ _ _ ho
  rw [h] at ho
  cases ho

/-- 写しが全ての環境・経路・案内で `none` を返す式（断片の外の形）の言明。 -/
theorem Expr.ReflectTyped.of_none {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (h : ∀ E path g, e.reflectCases? B E path g = none) : e.ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.of_none (K := Check.reflectChecker) h

/-- 写しが全ての環境・経路・案内で `none` を返すブロック（`Block.builderBind`）の言明（検査器の組 `K` の版）。 -/
theorem Block.ReflectTypedFor.of_none {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {b : Block} (h : ∀ E path g, b.reflectCases? B E path g = none) :
    b.ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g o _ _ _ _ _ _ _ _ ho
  rw [h] at ho
  cases ho

/-- 写しが全ての環境・経路・案内で `none` を返すブロック（`Block.builderBind`）の言明。 -/
theorem Block.ReflectTyped.of_none {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (h : ∀ E path g, b.reflectCases? B E path g = none) : b.ReflectTyped S B Renv :=
  Block.ReflectTypedFor.of_none (K := Check.reflectChecker) h

theorem Expr.ReflectTypedWithPipeFor.of_none {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {e : Expr} (h : ∀ E path g, e.reflectCases? B E path g = none)
    (hc : ∀ f labels positions es, e ≠ .call f labels positions es) (hk : ∀ c ts es, e ≠ .conCall c ts es) :
    e.ReflectTypedWithPipeFor K S B Renv :=
  Expr.ReflectTypedWithPipeFor.of_typed (Expr.ReflectTypedFor.of_none h) hc hk

theorem Expr.ReflectTypedWithPipe.of_none {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (h : ∀ E path g, e.reflectCases? B E path g = none)
    (hc : ∀ f labels positions es, e ≠ .call f labels positions es) (hk : ∀ c ts es, e ≠ .conCall c ts es) :
    e.ReflectTypedWithPipe S B Renv :=
  Expr.ReflectTypedWithPipeFor.of_none (K := Check.reflectChecker) h hc hk

theorem Block.ReflectTypedFor.builderBind {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {k : BuilderKind} {rest : Block} : (Block.builderBind k rest).ReflectTypedFor K S B Renv :=
  Block.ReflectTypedFor.of_none fun _ _ _ => rfl

theorem Block.ReflectTyped.builderBind {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {k : BuilderKind} {rest : Block} : (Block.builderBind k rest).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.builderBind (K := Check.reflectChecker)

/-! ## 定数の葉 -/

/-- 子を持たない定数の式の型（`E_Literal`・`E_NegInt`〜`E_NegFloat32`・`E_Unit` の検査の型）。ほかの式は `Unit`。 -/
def Expr.reflectLeafTy : Expr → Ty
  | .literal l => l.toConst.type
  | .negInt _ => .base .integer
  | .negFloat _ => .base .float
  | .negDecimal _ _ => .base .decimal
  | .negInteger8 _ => .base .integer8
  | .negInteger16 _ => .base .integer16
  | .negInteger32 _ => .base .integer32
  | .negFloat32 _ => .base .float32
  | _ => .base .unit

/-- 定数の葉の写しの値の型の位置は、葉の型の位置である。 -/
theorem Expr.reflectValue?_leaf_slot {E : ReflectTermEnv} {e : Expr} {x : ReflectValue} (he : e.reflectLeaf = true)
    (hx : e.reflectValue? E = some x) : x.2.reflectSlot = (Expr.reflectLeafTy e).reflectSlot := by
  have key : (e.reflectValue? E).map (fun v => v.2.reflectSlot) = some (Expr.reflectLeafTy e).reflectSlot ∨
      e.reflectValue? E = none := by
    cases e
    all_goals first | (simp [Expr.reflectLeaf] at he; done) | skip
    all_goals first
      | (left; rfl)
      | (right; rfl)
      | (rename_i l; cases l <;> first | (left; rfl) | (right; rfl))
  rcases key with h | h
  · rw [hx] at h
    exact Option.some.inj h
  · rw [hx] at h
    cases h

/- 定数の葉の検査の型の位置の証明の本体: 案内の節点の規則で場合を分け、葉の規則では葉の型と検査の型の等しさから、
包摂と篩の導入の層は層を外した案内であることに反する。 -/
set_option hygiene false in
macro "leaf_slot_tac_with" eqdef:ident hp:ident hc:ident : tactic => `(tactic| (
  cases g with
  | unknown => rw [$eqdef:ident] at $hc:ident; simp at $hc:ident
  | failure _ => rw [$eqdef:ident] at $hc:ident; simp at $hc:ident
  | node r hh cs =>
    rw [$eqdef:ident] at $hc:ident
    simp only [Bool.and_eq_true] at $hc:ident
    obtain ⟨_, hc'⟩ := $hc:ident
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only [Bool.and_eq_true, Check.resultEq] at hc'
            first
              | exact tyEqWith_reflectSlot _ _ _ hc'.1
              | exact tyEqWith_reflectSlot _ _ _ hc'.2.1
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at $hp:ident
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [$hp:ident] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')))

set_option hygiene false in
local macro "leaf_slot_tac" hp:ident hc:ident : tactic =>
  `(tactic| leaf_slot_tac_with Check.checkExprAt.eq_def $hp:ident $hc:ident)

theorem Check.checkExprAt_literal_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Literal} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.literal l) a ε g = true) :
    a.reflectSlot = (l.toConst.type : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negInt_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInt n) a ε g = true) :
    a.reflectSlot = (.base .integer : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negFloat_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negFloat n) a ε g = true) :
    a.reflectSlot = (.base .float : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negDecimal_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n m : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negDecimal n m) a ε g = true) :
    a.reflectSlot = (.base .decimal : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negInteger8_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger8 n) a ε g = true) :
    a.reflectSlot = (.base .integer8 : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negInteger16_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger16 n) a ε g = true) :
    a.reflectSlot = (.base .integer16 : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negInteger32_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negInteger32 n) a ε g = true) :
    a.reflectSlot = (.base .integer32 : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_negFloat32_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.negFloat32 n) a ε g = true) :
    a.reflectSlot = (.base .float32 : Ty).reflectSlot := by
  leaf_slot_tac hp hc

theorem Check.checkExprAt_unit_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}  {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path .unit a ε g = true) :
    a.reflectSlot = (.base .unit : Ty).reflectSlot := by
  leaf_slot_tac hp hc

/-- 定数の葉の検査の型の位置: 層を外した案内で定数の葉を型 `a` で検査に通せば、`a` の位置は葉の型の位置である（葉の
規則の節点は葉の型と検査の型の等しさを確かめる）。 -/
theorem Check.checkExprAt_leaf_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {g : Guide} (hleaf : e.reflectLeaf = true) (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true) :
    a.reflectSlot = (Expr.reflectLeafTy e).reflectSlot := by
  cases e
  all_goals first | (simp [Expr.reflectLeaf] at hleaf; done) | skip
  · exact Check.checkExprAt_literal_peeled hp hc
  · exact Check.checkExprAt_negInt_peeled hp hc
  · exact Check.checkExprAt_negFloat_peeled hp hc
  · exact Check.checkExprAt_negDecimal_peeled hp hc
  · exact Check.checkExprAt_negInteger8_peeled hp hc
  · exact Check.checkExprAt_negInteger16_peeled hp hc
  · exact Check.checkExprAt_negInteger32_peeled hp hc
  · exact Check.checkExprAt_negFloat32_peeled hp hc
  · exact Check.checkExprAt_unit_peeled hp hc

theorem Expr.reflectReadsPeeled_leaf (B : ReflectBodyEnv) {e : Expr} (he : e.reflectLeaf = true) :
    Expr.ReflectReadsPeeled B e := by
  intro E path g
  cases e
  all_goals first | (simp [Expr.reflectLeaf] at he; done) | rfl

theorem Expr.reflectCases?_leaf {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {g : Guide}
    (he : e.reflectLeaf = true) : e.reflectCases? B E path g = reflectTermOut? E e := by
  cases e
  all_goals first | (simp [Expr.reflectLeaf] at he; done) | rfl

/-- 定数の葉の組: 層を外した案内で定数の葉を型 `a` で検査に通せば、`a` の位置は葉の型の位置である。 -/
def ReflectChecker.ConstLeafSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {g : Guide},
    e.reflectLeaf = true → g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true →
    a.reflectSlot = (Expr.reflectLeafTy e).reflectSlot

theorem Check.reflectChecker_constLeaf : Check.reflectChecker.ConstLeafSpec :=
  fun hleaf hp hc => Check.checkExprAt_leaf_peeled hleaf hp hc

/-- 定数の葉の言明（検査器の組 `K` の版）: 写しは葉の値の一つの場合で、値の型の位置は葉の型の位置であり、検査の型の
位置と同じである。 -/
theorem Expr.ReflectTypedFor.leaf {K : ReflectChecker} (hK : K.CoreSpec) (hL : K.ConstLeafSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (he : e.reflectLeaf = true) : e.ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_leaf B he) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  rw [Expr.reflectCases?_leaf he] at ho
  refine ⟨reflectTermOut?_safe hE ho, ?_⟩
  have hslot := hL he hp hc
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  intro c hc' _
  rw [reflectTermCases_type c hc', ErasedTy.reflectSlot_erase, hslot, Expr.reflectValue?_leaf_slot he hx]

/-- 定数の葉の言明: 写しは葉の値の一つの場合で、値の型の位置は葉の型の位置であり、検査の型の位置と同じである。 -/
theorem Expr.ReflectTyped.leaf {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (he : e.reflectLeaf = true) : e.ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.leaf Check.reflectChecker_coreSpec Check.reflectChecker_constLeaf he

/-! ## 引数の無い構成子 -/

/-- 引数の無い構成子の検査の型の位置: 層を外した案内で検査に通せば、検査の型の位置は data である。 -/
theorem Check.checkExprAt_nullCon_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {ts : List Ty}
    {a : Ty} {ε : Eff} {g : Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c ts) a ε g = true) :
    a.reflectSlot = .fixed .data := by
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    case E_NullCon =>
      match cs with
      | [] =>
        simp only at hc
        split at hc
        · simp only [Check.allChecks, Bool.and_eq_true, Check.resultEq] at hc
          rw [tyEqWith_reflectSlot _ _ _ hc.1.1]
          rfl
        · cases hc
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

theorem Expr.reflectReadsPeeled_nullCon (B : ReflectBodyEnv) (c : ConName) (ts : List Ty) :
    Expr.ReflectReadsPeeled B (.nullCon c ts) := by
  intro E path g
  rfl

/-- 引数の無い構成子の組: 層を外した案内で検査に通せば、検査の型の位置は data である。 -/
def ReflectChecker.NullConSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {ts : List Ty} {a : Ty} {ε : Eff} {g : Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c ts) a ε g = true →
    a.reflectSlot = .fixed .data

/-- 定数の葉と引数の無い構成子の組。 -/
structure ReflectChecker.LiteralSpec (K : ReflectChecker) : Prop where
  leaf_inv : K.ConstLeafSpec
  nullCon_inv : K.NullConSpec

theorem Check.reflectChecker_nullCon : Check.reflectChecker.NullConSpec :=
  fun hp hc => Check.checkExprAt_nullCon_peeled hp hc

theorem Check.reflectChecker_literalSpec : Check.reflectChecker.LiteralSpec where
  leaf_inv := Check.reflectChecker_constLeaf
  nullCon_inv := Check.reflectChecker_nullCon

/-- 引数の無い構成子の言明（検査器の組 `K` の版）。 -/
theorem Expr.ReflectTypedFor.nullCon {K : ReflectChecker} (hK : K.CoreSpec) (hN : K.NullConSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} : (Expr.nullCon c ts).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_nullCon B c ts) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := hN hp hc
  have ho' : ((E.con? c ts []).map fun x => ({ cases := reflectTermCases .truth x } : ReflectSlotOut)) = some o := ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho'
  refine ⟨⟨reflectTermCases_safe True.intro (ReflectTermEnv.con?_safe (fun _ h => by cases h) hx),
    fun _ hb => by cases hb⟩, ?_⟩
  intro c' hc' _
  rw [reflectTermCases_type c' hc', ErasedTy.reflectSlot_erase, hslot, ReflectTermEnv.con?_type hx]

/-- 引数の無い構成子の言明: 写しは構成子の値の一つの場合で、値の型の位置は data である（`ReflectTermEnv.con?_type`）。 -/
theorem Expr.ReflectTyped.nullCon {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} : (Expr.nullCon c ts).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.nullCon Check.reflectChecker_coreSpec Check.reflectChecker_nullCon

/-! ## `else if` の連鎖と `else` の無い条件分岐 -/

/-- `else if` の連鎖（`E_ElseIf`）: 条件は案内の型で、二つの枝は案内の事実と検査の型で検査される。 -/
def ReflectChecker.ElseIfSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : Expr} {yes : Block} {no : Expr} {a : Ty} {ε : Eff} {hh : Hints}
    {gc gy gn : Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) c (hh.ty 0) ε gc = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) yes a ε gy = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 1) R p (child path 2) no a ε gn = true

/-- `else` の無い条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）: 条件は案内の型で、真の枝は `Unit`（または篩の付いた `Unit`）の
型 `t0` で検査され、検査の型の位置は `t0` の位置である。 -/
def ReflectChecker.IfOnlySpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : Expr} {yes : Block} {a : Ty} {ε : Eff} {r : Rule} {hh : Hints}
    {gc gy : Guide},
    (r = .E_IfOnly ∨ r = .E_IfOnlyFacts) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node r hh [gc, gy]) = true →
    ∃ t0 : Ty,
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) c (hh.ty 0) ε gc = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (child path 1) yes t0 ε gy = true ∧
      t0.Support (· ∈ q.formation.atoms) ∧ t0.reflectSlot = .fixed .unit ∧ a.reflectSlot = t0.reflectSlot

/-- 値を捨てる文（`B_Seq`・`B_SeqFacts`）: 捨てる式はある型 `te` で、続きはある事実と検査の型で検査される。 -/
def ReflectChecker.SeqSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {r : Rule} {hh : Hints}
    {ge gr : Guide},
    (r = .B_Seq ∨ r = .B_SeqFacts) →
    K.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node r hh [ge, gr]) = true →
    ∃ (te : Ty) (Φ' : List Pred),
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e te ε ge = true ∧
      te.Support (· ∈ q.formation.atoms) ∧
      K.checkBlockAt q rows Δ C Γ Φ' R p (child path 1) rest a ε gr = true

/-- 分岐と値を捨てる文の組。 -/
structure ReflectChecker.BranchSpec (K : ReflectChecker) : Prop where
  elseIf_inv : K.ElseIfSpec
  ifOnly_inv : K.IfOnlySpec
  seq_inv : K.SeqSpec

theorem Check.reflectChecker_elseIf : Check.reflectChecker.ElseIfSpec := by
  intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true
    at hc
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩

theorem Check.reflectChecker_ifOnly : Check.reflectChecker.IfOnlySpec := by
  intro q rows Δ C Γ Φ R p path c yes a ε r hh gc gy hr hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node r hh [gc, gy]) = true at hc
  rcases hr with rfl | rfl
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨.base .unit, hc.2.2.1, hc.2.2.2.2.2.2.1, trivial, rfl, tyEqWith_reflectSlot _ _ _ hc.2.1⟩
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, hc.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, trivial, rfl, tyEqWith_reflectSlot _ _ _ hc.2.1⟩

theorem Check.reflectChecker_seq : Check.reflectChecker.SeqSpec := by
  intro q rows Δ C Γ Φ R p path e rest a ε r hh ge gr hr hc
  change Check.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node r hh [ge, gr]) = true at hc
  rcases hr with rfl | rfl
  · rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1, trivial, hc.2.2.2.1⟩
  · rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1, trivial, hc.2.2.2.1⟩

theorem Check.reflectChecker_branchSpec : Check.reflectChecker.BranchSpec where
  elseIf_inv := Check.reflectChecker_elseIf
  ifOnly_inv := Check.reflectChecker_ifOnly
  seq_inv := Check.reflectChecker_seq


theorem Expr.reflectReadsPeeled_elseIf (B : ReflectBodyEnv) (c : Expr) (yes : Block) (no : Expr) :
    Expr.ReflectReadsPeeled B (.elseIf c yes no) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- `else if` の連鎖: 条件分岐（`Expr.ReflectTyped.ite`）と同じく、条件の言明を `E_ElseIf` の節点の子の案内と案内の型
`h.ty 0` で当て、二つの枝（ブロックと、`else if` 以下を閉じた式）の言明を、型付けが枝を検査する事実・位置・型で当てる。 -/
theorem Expr.ReflectTypedFor.elseIf {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BranchSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes : Block} {no : Expr} (ihc : c.ReflectTypedFor K S B Renv) (ihy : yes.ReflectTypedFor K S B Renv)
    (ihn : no.ReflectTypedFor K S B Renv) : (Expr.elseIf c yes no).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_elseIf B c yes no) ?_ g a ε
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
      obtain ⟨hcc, hcy, hcn⟩ := hB.elseIf_inv hc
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

theorem Expr.ReflectTyped.elseIf {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes : Block} {no : Expr} (ihc : c.ReflectTyped S B Renv) (ihy : yes.ReflectTyped S B Renv)
    (ihn : no.ReflectTyped S B Renv) : (Expr.elseIf c yes no).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.elseIf Check.reflectChecker_coreSpec Check.reflectChecker_branchSpec ihc ihy ihn

theorem Expr.reflectReadsPeeled_ifOnly (B : ReflectBodyEnv) (c : Expr) (yes : Block) :
    Expr.ReflectReadsPeeled B (.ifOnly c yes) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- `else` の無い条件分岐: 条件の言明を案内の型 `h.ty 0` で当て、真の枝の言明を、型付けが枝を検査する型（`E_IfOnly` では
`Unit`、`E_IfOnlyFacts` では篩の付いた `Unit`。どちらも検査の型と構造等号で等しい）で当てる。結果の場合は真の枝の場合に
条件を付けたものと、条件の否定の下の `()` である。 -/
theorem Expr.ReflectTypedFor.ifOnly {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BranchSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes : Block} (ihc : c.ReflectTypedFor K S B Renv) (ihy : yes.ReflectTypedFor K S B Renv) :
    (Expr.ifOnly c yes).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_ifOnly B c yes) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hok' : c.reflectOk Renv false = true ∧ yes.reflectOk Renv (decide (p = .tail)) = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true] using hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [gc, gy], _ =>
      have hs : hh.Support q.formation.atoms ∧ gc.Support q.formation.atoms ∧ gy.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hparts := hB.ifOnly_inv (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr) hc
      obtain ⟨t0, hcc, hcy, ht0, ht0u, hat⟩ := hparts
      have htc : ReflectTypedResult S (hh.ty 0) oc :=
        ihc q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gc oc hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hs.1.ty 0, hs.2.1, hsup.input⟩ hes.1 hpath hcc hoc
      have hpcs : Pred.TypeArgsSafe S pc := reflectCasesPred?_safe htc.1.1 hpc
      have hty : ReflectTypedResult S t0 oy :=
        ihy q rows Δ C Γ (hh.factsAt 0) R p (child path' 1) t0 ε E (reflectPathWith path pc) gy oy hD hV hE hok'.2
          ⟨hsup.ctx, hsup.ret, ht0, hs.2.2, hsup.input⟩ hes.2 (reflectPathWith_safe hpath hpcs) hcy hoy
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro c' hc'
        rcases List.mem_append.mp hc' with hc'' | hc''
        · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc'')
          exact ReflectSlotCase.guarded_safe hpcs (hty.1.1 c1 hc1)
        · have h1 := reflectLive_mem hc''
          simp only [List.mem_singleton] at h1
          subst h1
          exact ⟨reflectNot_typeArgsSafe hpcs, True.intro, rfl⟩
      · intro ob hob
        rcases List.mem_append.mp hob with hob | hob
        · exact htc.1.2 ob hob
        · exact hty.1.2 ob hob
      · intro c' hc'
        rw [ErasedTy.reflectSlot_erase, hat]
        rcases List.mem_append.mp hc' with hc'' | hc''
        · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp (reflectLive_mem hc'')
          have h1 := hty.2 c1 hc1
          rw [ErasedTy.reflectSlot_erase] at h1
          exact h1
        · have h1 := reflectLive_mem hc''
          simp only [List.mem_singleton] at h1
          subst h1
          rw [ht0u]
          exact SlotCompatible.refl _

theorem Expr.ReflectTyped.ifOnly {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes : Block} (ihc : c.ReflectTyped S B Renv) (ihy : yes.ReflectTyped S B Renv) :
    (Expr.ifOnly c yes).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.ifOnly Check.reflectChecker_coreSpec Check.reflectChecker_branchSpec ihc ihy

/-! ## 値を捨てる文 -/

theorem Block.reflectReadsPeeled_seq (B : ReflectBodyEnv) (e : Expr) (rest : Block) :
    Block.ReflectReadsPeeled B (.seq e rest) := by
  intro E path g
  simp only [Block.reflectCases?, Check.Guide.reflectChildren_peel]

/-- `Unit` の値を捨てる文: 捨てる式の言明を、型付けが式を検査する型（`B_Seq` では `Unit`、`B_SeqFacts` では篩の付いた
`Unit`）で当て、続きの言明を、型付けが続きを検査する事実（`B_SeqFacts` では篩の述語を足した事実）・型で当てる。結果の
場合は続きの場合であり、義務は二つを並べたものである。 -/
theorem Block.ReflectTypedFor.seq {K : ReflectChecker} (hK : K.CoreSpec) (hB : K.BranchSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {rest : Block} (ihe : e.ReflectTypedFor K S B Renv) (ihr : rest.ReflectTypedFor K S B Renv) :
    (Block.seq e rest).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Block.ReflectTypedAtFor.of_peeled hK (Block.reflectReadsPeeled_seq B e rest) ?_ g a ε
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
    match gs, hl with
    | [ge, gr], _ =>
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      have hparts := hB.seq_inv (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr) hc
      obtain ⟨te, Φ', hce, hte, hcr⟩ := hparts
      have hte' : ReflectTypedResult S te oe :=
        ihe q rows Δ C Γ Φ R .other (child path' 0) te ε E path ge oe hD hV hE (by simpa using hok'.1)
          ⟨hsup.ctx, hsup.ret, hte, hs.2.1, hsup.input⟩ hes.1 hpath hce hoe
      have htr : ReflectTypedResult S a or :=
        ihr q rows Δ C Γ Φ' R p (child path' 1) a ε E path gr or hD hV hE hok'.2
          ⟨hsup.ctx, hsup.ret, hsup.ty, hs.2.2, hsup.input⟩ hes.2 hpath hcr hor
      refine ⟨⟨htr.1.1, ?_⟩, htr.2⟩
      intro ob hob
      rcases List.mem_append.mp hob with hob | hob
      · exact hte'.1.2 ob hob
      · exact htr.1.2 ob hob

theorem Block.ReflectTyped.seq {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {rest : Block} (ihe : e.ReflectTyped S B Renv) (ihr : rest.ReflectTyped S B Renv) :
    (Block.seq e rest).ReflectTyped S B Renv :=
  Block.ReflectTypedFor.seq Check.reflectChecker_coreSpec Check.reflectChecker_branchSpec ihe ihr

/-! ## 式の列 -/

theorem Exprs.ReflectTypedFor.nil {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} : Exprs.nil.ReflectTypedFor K S B Renv := by
  intro e he
  simp [Exprs.reflectList] at he

theorem Exprs.ReflectTypedFor.cons {K : ReflectChecker} {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {e : Expr} {es : Exprs} (he : e.ReflectTypedFor K S B Renv)
    (hes : es.ReflectTypedFor K S B Renv) : (Exprs.cons e es).ReflectTypedFor K S B Renv := by
  intro x hx
  simp only [Exprs.reflectList, List.mem_cons] at hx
  rcases hx with hx | hx
  · rw [hx]
    exact he
  · exact hes x hx

theorem Exprs.ReflectTyped.nil {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    Exprs.nil.ReflectTyped S B Renv :=
  Exprs.ReflectTypedFor.nil (K := Check.reflectChecker)

theorem Exprs.ReflectTyped.cons {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {es : Exprs} (he : e.ReflectTyped S B Renv) (hes : es.ReflectTyped S B Renv) :
    (Exprs.cons e es).ReflectTyped S B Renv :=
  Exprs.ReflectTypedFor.cons (K := Check.reflectChecker) he hes

end Benitoite.Release.Refinement.Surface
