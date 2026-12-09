import Benitoite.Release.Refinement.RefutationSyntax
import Benitoite.Release.Refinement.EqProofSyntax
import Benitoite.Release.Refinement.CertificateIntegerProjection
import Benitoite.Release.Refinement.Conjunction

/-! # 有限な証明書と実際の式から再計算する鍵 -/
namespace Benitoite.Release.Refinement

inductive Certificate where
  | use (index : Nat)
  | leaf (value : PreparedLeaf)
  | substitute (predicate : Pred) (left right : Term) (eq : EqProof)
      (proof : Certificate) (mode : EqualityMode)
  | consume (next : Certificate)
  | cases (left right : Certificate)
  | discard (next : Certificate)
  | refute (proof : Refutation)
  | private conjunction (p q : Pred) (left right : Certificate)
  | private projected (allow : Term → Bool) (premises : List Pred) (goal : Pred) (proof : Certificate)

/-- 内部探索で得た左右の証明を同じ前提で再検査する。交換の構成子には含めない。 -/
@[match_pattern] def Certificate.andGoal (p q : Pred) (left right : Certificate) : Certificate :=
  .conjunction p q left right

/-- 宣言を照合した内側の検査で使う。交換の文書が表せる証明書は従来の七つの構成子である。 -/
@[match_pattern] def Certificate.withProjection (allow : Term → Bool) (premises : List Pred)
    (goal : Pred) (proof : Certificate) : Certificate := .projected allow premises goal proof

/-- 元の連言の順序を保ち、簡約した項があるときだけ再生用の証明書を用意する。 -/
def Certificate.prepareProjection (allow : Term → Bool) (premises : List Pred)
    (goal : Pred) (proof : Certificate) : Certificate :=
  let actual := (Pred.ofConjuncts premises).conjuncts
  let project := IntegerProjection.predicate allow
  if List.isEqv actual (actual.map project) predEq && predEq goal (project goal) then proof
  else proof.withProjection allow actual goal

def Term.linearKeys : Term → KeyTable
  | .integer _ => []
  | .add a b => a.linearKeys ++ b.linearKeys
  | .neg a | .scale _ a => a.linearKeys
  | t => [t]

def Pred.linearKeys : Pred → KeyTable
  | .eq a b | .le a b | .lt a b => a.linearKeys ++ b.linearKeys
  | .and p q | .or p q => p.linearKeys ++ q.linearKeys
  | .not p => p.linearKeys
  | _ => []

def Refutation.keys : Refutation → KeyTable
  | .consume c | .derive _ c | .discardTodo c | .discardFact _ c => c.keys
  | .cases l r | .split _ _ l r => l.keys ++ r.keys
  | .builtin l c => l.predicate.linearKeys ++ c.keys
  | .closeLinear _ | .closeAtom _ _ => []

def Certificate.extraKeys : Certificate → KeyTable
  | .use _ => []
  | .leaf l => l.predicate.linearKeys
  | .substitute p t u _ c _ => (p.open t).linearKeys ++ (p.open u).linearKeys ++ c.extraKeys
  | .consume c | .discard c => c.extraKeys
  | .cases l r => l.extraKeys ++ r.extraKeys
  | .conjunction p q l r => p.linearKeys ++ q.linearKeys ++ l.extraKeys ++ r.extraKeys
  | .refute c => c.keys
  | .projected allow premises goal proof =>
      premises.flatMap Pred.linearKeys ++ goal.linearKeys ++
        (premises.map (IntegerProjection.predicate allow)).flatMap Pred.linearKeys ++
        (IntegerProjection.predicate allow goal).linearKeys ++ proof.extraKeys

def Certificate.keys (premise goal : Pred) (c : Certificate) : KeyTable :=
  premise.linearKeys ++ goal.linearKeys ++ c.extraKeys

end Benitoite.Release.Refinement
