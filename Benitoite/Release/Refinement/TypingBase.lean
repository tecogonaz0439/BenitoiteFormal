import Benitoite.Release.Refinement.Subst
import Benitoite.Release.Refinement.RangeCode
import Benitoite.Release.Refinement.FieldFacts
import Benitoite.Release.Refinement.LocalResolve
import Benitoite.Release.Refinement.Le
import Benitoite.Release.Refinement.StoreTransport
import Benitoite.Release.Refinement.TelArguments
import Benitoite.Release.Refinement.External
import Benitoite.Release.Refinement.AtContracts
import Benitoite.Release.Refinement.AtInput
import Benitoite.Release.Refinement.HandlerContracts
import Benitoite.Release.Refinement.Capture
import Benitoite.Release.Refinement.Ground
import Benitoite.Release.Refinement.AtPrepare

/-! # 核の型付けの判断の補助の定義

継続と組み立ての位置を隠す文脈と格納の型、実装の対象型の具体化、型引数の束縛、組み立ての操作の型、局所の文脈と
局所の代入、捕捉の整形式、条件の補題を置く。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

def hideConts (Γ : Ctx) : Ctx := Γ.map fun a => match a with
  | some t => match t.core with
    | .cont _ _ _ => none
    | _ => some t
  | none => none

def hideBuilders (Ψ : StoreTy) : StoreTy := fun l => match Ψ l with
  | some (.builder _) => none
  | a => a

theorem StoreTy.WF.hide {Ψ : StoreTy} (h : Ψ.WF) : (hideBuilders Ψ).WF := by
  intro l t ht
  unfold hideBuilders at ht
  cases hl : Ψ l with
  | none => simp [hl] at ht
  | some x => cases x <;> simp only [hl] at ht <;> try cases ht
              all_goals exact h _ _ hl

theorem StoreTy.PreservesNormals.hide {Ψ Ψ' : StoreTy} (h : Ψ.PreservesNormals Ψ') :
    (hideBuilders Ψ).Extends (hideBuilders Ψ') := by
  intro l t ht
  unfold hideBuilders at ht ⊢
  cases hl : Ψ l with
  | none => simp [hl] at ht
  | some x => cases x <;> simp only [hl] at ht <;> try cases ht
              all_goals rw [h _ _ hl trivial]

theorem StoreTy.preserves_hide (Ψ : StoreTy) : Ψ.PreservesNormals (hideBuilders Ψ) := by
  intro l t ht hn
  cases t <;> try cases hn
  all_goals simp [hideBuilders, ht]

/-- 実装の対象型を、実装の範囲パラメータへ渡す閉じた範囲の列で具体化する（01-12 の V-Dict）。空の列では対象型
そのものである。 -/
noncomputable def ImplDecl.targetAt (id : ImplDecl) (rs : List RangeExpr) : Ty :=
  match rs with | [] => id.target | _ => id.target.instR rs

@[simp] theorem ImplDecl.targetAt_nil (id : ImplDecl) : id.targetAt [] = id.target := rfl

def bindParams (Γ : Ctx) (ps : List Ty) : Ctx :=
  (ps.reverse.map (fun a => some (a.shiftV ps.length 0))) ++
    Γ.map (Option.map (Ty.shiftV ps.length 0))

def liftMany (n : Nat) (Φ : List Pred) : List Pred :=
  Nat.rec Φ (fun _ Ξ => Ξ.map Pred.lift) n

def BuilderKind.contents : BuilderKind → Ty
  | .string => .base .string
  | .list a => .list a
  | .bytes => .bytes

def BuilderKind.item : BuilderKind → Ty
  | .string => .base .string
  | .list a => a
  | .bytes => .base .byte

def BuilderOp.parameters (op : BuilderOp) (kind : BuilderKind) : List Ty := match op with
  | .append => [kind.item]
  | .appendAll => [match kind with | .string => .list (.base .string) | _ => kind.contents]
  | .copy | .length => []

def BuilderOp.resultType (op : BuilderOp) (kind : BuilderKind) : Ty := match op with
  | .copy => kind.contents
  | .length => .base .integer
  | .append | .appendAll => .base .unit

def LocalCtx.extend (x : Option BuilderKind) (L : LocalCtx) : LocalCtx :=
  x :: L.map (Option.map (renameKind (shiftIndex 1 0)))

def localExtend : Nat → LocalCtx → LocalCtx
  | 0, L => L
  | n+1, L => LocalCtx.extend none (localExtend n L)

inductive LocalRef.HasKind (Ψ : StoreTy) (L : LocalCtx) : LocalRef → BuilderKind → Prop where
  | bound {i b} : L[i]? = some (some b) → LocalRef.HasKind Ψ L (.bound i) b
  | loc {l b} : Ψ l = some (.builder b) → LocalRef.HasKind Ψ L (.loc l) b
  | normal {r b} : LocalRef.HasKind Ψ L r b → LocalRef.HasKind Ψ L r b.norm

def LocalCtx.Shift (k c : Nat) (L L' : LocalCtx) : Prop :=
  ∀ i b, L[i]? = some (some b) →
    L'[shiftIndex k c i]? = some (some (renameKind (shiftIndex k c) b))

noncomputable def LocalSubstOk (Ψ : StoreTy) (L : LocalCtx) (ν : Nat → Val)
    (ρ : Nat → LocalRef) (L' : LocalCtx) : Prop :=
  ∀ i b, L[i]? = some (some b) → LocalRef.HasKind Ψ L' (ρ i) (substKind ν b)

/-- 局所の構築器の参照を、捕捉によるkindの像を持つ場所へ対応させる。 -/
def CaptureLocals (Ψ : StoreTy) (ν : Nat → Val) (L : LocalCtx) (ρ : Nat → LocalRef) : Prop :=
  ∀ i kind, L[i]? = some (some kind) →
    ∃ l, ρ i = .loc l ∧ Ψ l = some (.builder (substKind ν kind))

/-- 捕捉した継続のソースの行は読まず、入力と結果の型を検査する。 -/
def Ty.CaptureWF (nr nt nv : Nat) : Ty → Prop
  | .cont b t _ => b.WF nr nt nv ∧ t.WF nr nt nv
  | a => a.WF nr nt nv

def Ty.CaptureSorted (Γ : Ctx) : Ty → Prop
  | .cont b t _ => b.Sorted Γ ∧ t.Sorted Γ
  | a => a.Sorted Γ

def Ty.CaptureDeclared (P : Program) (C : TypeCtx) (Γ : Ctx) : Ty → Prop
  | .cont b t _ => b.Declared P C Γ ∧ t.Declared P C Γ
  | a => a.Declared P C Γ

def Ctx.CaptureWF (nr nt : Nat) (Γ : Ctx) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.CaptureWF nr nt Γ.length

/-- 条件値の真偽を表す、通常の文脈の述語。 -/
def boolCond (t : Term) (b : Bool) : Pred :=
  .compare .boolean .eq t (.boolean b)

/-- 既存の条件の移しを、新しい一条件の下へ延長する。 -/
theorem Entails.conditions_cons {Γ : Ctx} {Φ Ξ : List Pred} {p q : Pred}
    (hf : ∀ r ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) r)
    (hq : Entails [] .empty Γ.sortTable (Γ.facts ++ q :: Ξ) p) :
    ∀ r ∈ p :: Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ q :: Ξ) r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hq
  · exact (hf r hr).weaken (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact List.mem_append_left _ hs
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hs))

end Benitoite.Release.Refinement
