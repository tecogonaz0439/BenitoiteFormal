import Benitoite.Release.Refinement.Surface.Desugar
import Benitoite.Release.Refinement.ValueBindingRelation
import Benitoite.Release.Refinement.Transport

/-! # 注釈由来に従う通常名の束縛型の補完

未検査の型付き入力を作る側の記述である。由来から事実や型付けの証拠を作らない。
-/
namespace Benitoite.Release.Refinement.Surface.LetBindingSource

inductive LetOrigin where
  | inferred | written | legacy
  deriving DecidableEq, BEq
inductive LetSite where
  | named | discard | pattern | builder | constant
  deriving DecidableEq, BEq
structure LetSourceInfo where
  origin : LetOrigin := .legacy
  site : LetSite := .named
  deriving DecidableEq, BEq
abbrev LetSourceTable := List (List Nat × LetSourceInfo)

def sourceAt (table : LetSourceTable) (path : List Nat) : LetSourceInfo :=
  ((table.find? fun entry => entry.1 == path).map Prod.snd).getD {}

def eligibleLet (info : LetSourceInfo) (e : Expr) : Bool :=
  info.origin == .inferred && info.site == .named && (e.valueOf?.bind Val.toTerm?).isSome

def relation? (constructors : DataName → List ConName) (a : Ty) (e : Expr) : Option Pred :=
  match e.valueOf?, a.sort? with
  | some v, some s => match v.toTerm? with
    | some u =>
      let cs := match a.core with | .data d _ => constructors d | _ => []
      if bindingRelationEnabled s cs then
        some (fieldRelation s cs none (.var 0) (termBind (fun i => some (.var (i+1))) u))
      else none
    | none => none
  | _, _ => none

/-- 同じ関係の各連言が既にある場合だけ、二度目の補完を省く。 -/
def containsRelation (a : Ty) (p : Pred) : Bool :=
  p.conjuncts.all fun q => a.refinementPredicates.any fun r => predEq q r

def completeLetType (constructors : DataName → List ConName) (info : LetSourceInfo)
    (a : Ty) (e : Expr) : Ty :=
  if eligibleLet info e then
    match relation? constructors a e with
    | none => a
    | some p => if containsRelation a p then a else Ty.refineNorm a p
  else a

def completeLet (cs : DataName → List ConName) (info : LetSourceInfo) (k : BindKind)
    (a : Ty) (e : Expr) (rest : Block) : Block :=
  .bind k (completeLetType cs info a e) e rest

def completeLastLet (cs : DataName → List ConName) (info : LetSourceInfo) (k : BindKind)
    (a : Ty) (e : Expr) : Block :=
  .lastBind k (completeLetType cs info a e) e

theorem completeLetType_unchanged (cs info a e) (h : eligibleLet info e = false) :
    completeLetType cs info a e = a := by simp [completeLetType, h]

theorem completeLetType_core (cs info a e) : (completeLetType cs info a e).core = a.core := by
  unfold completeLetType
  split <;> try rfl
  split <;> try rfl
  split <;> simp

theorem completeLetType_sort (cs info a e) : (completeLetType cs info a e).sort? = a.sort? := by
  unfold completeLetType
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact Ty.sort?_refineNorm _ _

theorem relation_refineNorm (cs a p e) : relation? cs (Ty.refineNorm a p) e = relation? cs a e := by
  simp [relation?, Ty.sort?_refineNorm]

theorem containsRelation_refineNorm (a : Ty) (p : Pred) : containsRelation (Ty.refineNorm a p) p = true := by
  simp only [containsRelation, Ty.predicates_refineNorm, List.all_eq_true]
  intro q hq
  apply List.any_eq_true.mpr
  exact ⟨q, List.mem_append_right _ hq, (predEq_spec q q).mpr rfl⟩

theorem completeLetType_idempotent (cs info a e) :
    completeLetType cs info (completeLetType cs info a e) e = completeLetType cs info a e := by
  by_cases he : eligibleLet info e = true
  · cases hp : relation? cs a e with
    | none => simp [completeLetType, he, hp]
    | some p =>
      by_cases hc : containsRelation a p = true
      · simp [completeLetType, he, hp, hc]
      · have hnew : completeLetType cs info a e = Ty.refineNorm a p := by
          simp [completeLetType, he, hp, hc]
        simp only [hnew]
        simp [completeLetType, he, relation_refineNorm, hp, containsRelation_refineNorm]
  · simp [completeLetType, he]

theorem completeLet_desugar_eq (op p cs info k a e rest) :
    desugarBlock op p (completeLet cs info k a e rest) = desugarBlock op p (.bind k a e rest) := rfl

theorem completeLastLet_desugar_eq (op p cs info k a e) :
    desugarBlock op p (completeLastLet cs info k a e) = desugarBlock op p (.lastBind k a e) := rfl

end Benitoite.Release.Refinement.Surface.LetBindingSource
