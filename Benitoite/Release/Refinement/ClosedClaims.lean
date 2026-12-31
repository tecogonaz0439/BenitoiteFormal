import Benitoite.Release.Refinement.LogicReflectRowCheck
import Benitoite.Release.Refinement.Syntax
import Benitoite.Release.Refinement.Subst
import Benitoite.Release.Refinement.Logic

/-!
# 閉じた主張

結果の篩の範囲に積んでよい主張の型 `Ty.claimable` と、範囲をその主張だけに限る `ResultScope.closedPart` を定める。
主張に積める型は、型変数・型変数の適用・効果を持つ形を持たず、`.refined a p` では述語の中の記号の適用の署名にも
型変数を持たず（`p.allSigs? (SymbolSig.tvarsBelow? 0)`、すなわち `ReflectLeafScope.lean` の `p.sigsBelow 0`）、
観測を持つ。

`predBind` は述語の中の署名を書き換えないが、変数の像の項に記号の適用があれば、像の述語は新しい署名を持つ。そのため
`(predBind ν p).sigsBelow n = p.sigsBelow n` は一般には成り立たず（`ClosedClaimsExamples.lean` の
`predBind_brings_sig`）、像の項の署名についての前提 `ObservationEnv.AllSigs` が要る。値の代入の像の項
（`Val.toTerm?`）は記号の適用を持たない（`valEnv_allSigs`）。

署名の条件（`Bool` の `allSigs?`）の代入での保存の補題は `allSigs?_` の名前にし、`MathReadingConsFields.lean` の
命題の版（`Term.allSigs_termBind`・`Pred.allSigs_predBind`）と分ける。
-/
namespace Benitoite.Release.Refinement

/-- 変数の像の項の全ての記号の適用の署名が `P` を満たす。 -/
def ObservationEnv.AllSigs (P : SymbolSig → Bool) (ν : ObservationEnv) : Prop :=
  ∀ i t, ν i = some t → t.allSigs? P = true

/-! ## 署名の条件の代入での保存 -/

mutual
  theorem termBind_allSigs_pair {P : SymbolSig → Bool} {ν : ObservationEnv} (hν : ν.AllSigs P) (t : Term)
      (ht : t.allSigs? P = true) :
      (∀ u, termBind? ν t = some u → u.allSigs? P = true) ∧ (termBind ν t).allSigs? P = true := by
    have h₁ : ∀ u, termBind? ν t = some u → u.allSigs? P = true := by
      intro u hu
      cases t with
      | var i => exact hν i u hu
      | integer _ | character _ | float64 _ | float32 _ | decimal _ _
      | boolean _ | unitValue | string _ | bytesValue _ | targetValue _ _ =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu; exact ht
      | field r a =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact (termBind_allSigs_pair hν a ht).2
      | measure m a =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact (termBind_allSigs_pair hν a ht).2
      | neg a =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact (termBind_allSigs_pair hν a ht).2
      | scale c a =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact (termBind_allSigs_pair hν a ht).2
      | add a b =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?, Bool.and_eq_true] at ht ⊢
        exact ⟨(termBind_allSigs_pair hν a ht.1).2, (termBind_allSigs_pair hν b ht.2).2⟩
      | listValue xs =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact bindSlots_allSigs hν xs ht
      | setValue xs =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact bindSlots_allSigs hν xs ht
      | dataValue c xs =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?] at ht ⊢; exact bindSlots_allSigs hν xs ht
      | app f sig xs =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, bindSlots_allSigs hν xs ht.2⟩
      | mapValue ks vs =>
        simp only [termBind?, Option.some.injEq] at hu; subst hu
        simp only [Term.allSigs?, Bool.and_eq_true] at ht ⊢
        exact ⟨bindSlots_allSigs hν ks ht.1, bindSlots_allSigs hν vs ht.2⟩
    refine ⟨h₁, ?_⟩
    unfold termBind
    cases hb : termBind? ν t with
    | none => rfl
    | some u => exact h₁ u hb
  theorem bindSlots_allSigs {P : SymbolSig → Bool} {ν : ObservationEnv} (hν : ν.AllSigs P) :
      (xs : List (Option Term)) → Term.allSigsSlots? P xs = true → Term.allSigsSlots? P (bindSlots ν xs) = true
    | [], _ => rfl
    | none :: xs, h => by
      simp only [Term.allSigsSlots?] at h
      simp only [bindSlots, slotBind, Term.allSigsSlots?]; exact bindSlots_allSigs hν xs h
    | some t :: xs, h => by
      simp only [Term.allSigsSlots?, Bool.and_eq_true] at h
      simp only [bindSlots, slotBind]
      cases hb : termBind? ν t with
      | none => simp only [Term.allSigsSlots?]; exact bindSlots_allSigs hν xs h.2
      | some u =>
        simp only [Term.allSigsSlots?, Bool.and_eq_true]
        exact ⟨(termBind_allSigs_pair hν t h.1).1 u hb, bindSlots_allSigs hν xs h.2⟩
end

theorem Term.allSigs?_termBind {P : SymbolSig → Bool} {ν : ObservationEnv} (hν : ν.AllSigs P) {t : Term}
    (ht : t.allSigs? P = true) : (termBind ν t).allSigs? P = true :=
  (termBind_allSigs_pair hν t ht).2

/-- `predBind` は述語の中の署名を変えず、像の項の署名が条件を満たせば、像の述語も満たす。 -/
theorem Pred.allSigs?_predBind {P : SymbolSig → Bool} {ν : ObservationEnv} (hν : ν.AllSigs P) :
    (p : Pred) → p.allSigs? P = true → (predBind ν p).allSigs? P = true
  | .truth, _ | .falsity, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
    simp only [Pred.allSigs?, Bool.and_eq_true] at h
    simp only [predBind, Pred.allSigs?, Bool.and_eq_true]
    exact ⟨Term.allSigs?_termBind hν h.1, Term.allSigs?_termBind hν h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by
    simp only [Pred.allSigs?] at h
    simp only [predBind, Pred.allSigs?]; exact Term.allSigs?_termBind hν h
  | .and p q, h | .or p q, h => by
    simp only [Pred.allSigs?, Bool.and_eq_true] at h
    simp only [predBind, Pred.allSigs?, Bool.and_eq_true]
    exact ⟨Pred.allSigs?_predBind hν p h.1, Pred.allSigs?_predBind hν q h.2⟩
  | .not p, h => by
    simp only [Pred.allSigs?] at h
    simp only [predBind, Pred.allSigs?]; exact Pred.allSigs?_predBind hν p h

theorem ObservationEnv.AllSigs.renaming (P : SymbolSig → Bool) (ξ : Nat → Nat) :
    ObservationEnv.AllSigs P (fun i => some (.var (ξ i))) := by
  intro i t h
  simp only [Option.some.injEq] at h; subst h; rfl

theorem ObservationEnv.AllSigs.up {P : SymbolSig → Bool} {ν : ObservationEnv} (hν : ν.AllSigs P) :
    (upValues ν).AllSigs P := by
  intro i t h
  cases i with
  | zero => simp only [upValues, Option.some.injEq] at h; subst h; rfl
  | succ i =>
    simp only [upValues, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact Term.allSigs?_termBind (ObservationEnv.AllSigs.renaming P _) (hν i u hu)

/-! ## 値の代入の像の項は記号の適用を持たない -/

mutual
  theorem PublicTree.toTerm_allSigs (P : SymbolSig → Bool) : (x : ScopePublic.PublicTree) → x.toTerm.allSigs? P = true
    | .text _ | .integer _ | .bytes _ | .none _ => rfl
    | .list _ xs => by simp only [ScopePublic.PublicTree.toTerm, Term.allSigs?]; exact PublicTree.toTermSlots_allSigs P xs
    | .some _ x => by
      simp only [ScopePublic.PublicTree.toTerm, Term.allSigs?, Term.allSigsSlots?, Bool.and_true]
      exact PublicTree.toTerm_allSigs P x
    | .con _ xs => by simp only [ScopePublic.PublicTree.toTerm, Term.allSigs?]; exact PublicTree.toTermSlots_allSigs P xs
  theorem PublicTree.toTermSlots_allSigs (P : SymbolSig → Bool) :
      (xs : List ScopePublic.PublicTree) → Term.allSigsSlots? P (ScopePublic.PublicTree.toTermSlots xs) = true
    | [] => rfl
    | x :: xs => by
      simp only [ScopePublic.PublicTree.toTermSlots, Term.allSigsSlots?, Bool.and_eq_true]
      exact ⟨PublicTree.toTerm_allSigs P x, PublicTree.toTermSlots_allSigs P xs⟩
end

mutual
  theorem Val.toTerm_allSigs (P : SymbolSig → Bool) : (v : Val) → ∀ t, v.toTerm? = some t → t.allSigs? P = true
    | .con _ _ vs, t, h => by
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      simp only [Term.allSigs?]; exact Val.toTermSlots_allSigs P vs
    | .list vs, t, h => by
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      simp only [Term.allSigs?]; exact Val.toTermSlots_allSigs P vs
    | .setV vs, t, h => by
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      simp only [Term.allSigs?]; exact Val.toTermSlots_allSigs P vs
    | .mapV ks vs, t, h => by
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      simp only [Term.allSigs?, Bool.and_eq_true]; exact ⟨Val.toTermSlots_allSigs P ks, Val.toTermSlots_allSigs P vs⟩
    | .atError d, t, h => by
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      simp only [Term.allSigs?, Term.allSigsSlots?, Bool.and_true]; exact PublicTree.toTerm_allSigs P _
    | .const c, t, h => by
      cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
    | .var _, t, h | .bytesV _, t, h | .checked _, t, h | .checkedRequest .., t, h | .checkedAt .., t, h => by
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h; rfl
    | .fnRef .., t, h | .prim .., t, h | .lam .., t, h | .dependentLam .., t, h | .closure .., t, h
    | .op .., t, h | .raise .., t, h | .loc _, t, h | .dict .., t, h | .super .., t, h | .externalRef .., t, h
    | .externalHandle .., t, h | .pathBases _, t, h | .scopePattern _, t, h => by
      simp only [Val.toTerm?, reduceCtorEq] at h
  theorem Val.toTermSlots_allSigs (P : SymbolSig → Bool) :
      (vs : List Val) → Term.allSigsSlots? P (Val.toTermSlots vs) = true
    | [] => rfl
    | v :: vs => by
      simp only [Val.toTermSlots]
      cases h : v.toTerm? with
      | none => simp only [Term.allSigsSlots?]; exact Val.toTermSlots_allSigs P vs
      | some t =>
        simp only [Term.allSigsSlots?, Bool.and_eq_true]
        exact ⟨Val.toTerm_allSigs P v t h, Val.toTermSlots_allSigs P vs⟩
end

theorem valEnv_allSigs (P : SymbolSig → Bool) (σ : Nat → Val) : (valEnv σ).values.AllSigs P :=
  fun i t h => Val.toTerm_allSigs P (σ i) t h

/-! ## 主張に積める型 -/

/-- 述語の中の記号の適用の署名に型変数が無い（`ReflectLeafScope.lean` の `Pred.sigsBelow 0` と定義で等しい）。 -/
abbrev Pred.sigsClosed (p : Pred) : Bool := p.allSigs? (SymbolSig.tvarsBelow? 0)

mutual
  /-- 型変数・型変数の適用と、効果を持つ形（関数・継続・依存の関数）を持たず、篩の述語の署名に型変数を持たない型。 -/
  def Ty.closedObs : Ty → Bool
    | .base _ | .opaque _ _ | .bytes | .ctor _ | .scoped .. | .pathBases | .scopePattern _ => true
    | .data _ as | .external _ as => closedObsTys as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => Ty.closedObs a
    | .map a b => Ty.closedObs a && Ty.closedObs b
    | .refined a p => Ty.closedObs a && p.sigsClosed
    | .fn .. | .tvar _ | .cont .. | .tapp .. | .dependentFn _ => false
  def closedObsTys : List Ty → Bool
    | [] => true
    | a :: as => Ty.closedObs a && closedObsTys as
end

/-- 範囲に積んでよい主張の型: 閉じていて（篩の署名も含む）、観測を持つ。 -/
def Ty.claimable (a : Ty) : Bool := a.closedObs && a.sort?.isSome

/-- 値と範囲だけを残した代入（型変数を動かさず、行を空にする）。 -/
def SubstEnv.valuesPart (θ : SubstEnv) : SubstEnv := ⟨Ty.tvar, [], θ.ranges, θ.values⟩

/-- 範囲の主張を、積んでよい型のものだけに限る。 -/
def ResultScope.closedPart (A : ResultScope) : ResultScope :=
  { A with typed := A.typed.filter (fun x => Ty.claimable x.2) }

def ResultScope.withSelf (A : ResultScope) (cs : List Ty) : ResultScope :=
  { A with typed := cs.map (fun c => (Term.var 0, c.shiftV 1 0)) ++ A.typed }

theorem closedPart_mono {A B : ResultScope} (h : ∀ x ∈ A.typed, x ∈ B.typed) :
    ∀ x ∈ A.closedPart.typed, x ∈ B.closedPart.typed := by
  intro x hx
  simp only [ResultScope.closedPart, List.mem_filter] at hx ⊢
  exact ⟨h x hx.1, hx.2⟩

end Benitoite.Release.Refinement
