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

/-! ## 範囲の包含 -/

/-- `Entails.mono_scope` の三つの条件をまとめた範囲の包含（型の主張は構文の `∈` のまま）。 -/
structure ScopeLe (A₁ A₂ : ResultScope) : Prop where
  allowed : ∀ f ∈ A₁.allowed, f ∈ A₂.allowed
  recursion : ∀ fs m, A₁.recursion = some (fs, m) → (∀ f ∈ fs, f ∈ A₂.allowed) ∨ A₂.recursion = some (fs, m)
  typed : ∀ x ∈ A₁.typed, x ∈ A₂.typed

theorem ScopeLe.refl (A : ResultScope) : ScopeLe A A :=
  ⟨fun _ hf => hf, fun _ _ hm => .inr hm, fun _ hx => hx⟩

theorem ScopeLe.trans {A B C : ResultScope} (h₁ : ScopeLe A B) (h₂ : ScopeLe B C) : ScopeLe A C := by
  refine ⟨fun f hf => h₂.allowed f (h₁.allowed f hf), ?_, fun x hx => h₂.typed x (h₁.typed x hx)⟩
  intro fs m hm
  rcases h₁.recursion fs m hm with ha | hr
  · exact .inl (fun f hf => h₂.allowed f (ha f hf))
  · exact h₂.recursion fs m hr

theorem ScopeLe.empty (A : ResultScope) : ScopeLe .empty A :=
  ⟨by simp [ResultScope.empty], by simp [ResultScope.empty], by simp [ResultScope.empty]⟩

theorem ScopeLe.closedPart {A B : ResultScope} (h : ScopeLe A B) : ScopeLe A.closedPart B.closedPart :=
  ⟨h.allowed, h.recursion, closedPart_mono h.typed⟩

theorem ScopeLe.shiftV {A B : ResultScope} (h : ScopeLe A B) (k c : Nat) : ScopeLe (A.shiftV k c) (B.shiftV k c) := by
  refine ⟨h.allowed, ?_, ?_⟩
  · intro fs m hm
    simp only [ResultScope.shiftV, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hm ⊢
    obtain ⟨fs₀, m₀, hr, rfl, rfl⟩ := hm
    rcases h.recursion fs₀ m₀ hr with ha | hr'
    · exact .inl ha
    · exact .inr ⟨fs₀, m₀, hr', rfl, rfl⟩
  · intro x hx
    simp only [ResultScope.shiftV, List.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, h.typed y hy, rfl⟩

/-- 一つずらした範囲は、自己の変数を束縛した範囲に含まれる。 -/
theorem ScopeLe.shiftV_extend (A : ResultScope) (a : Ty) : ScopeLe (A.shiftV 1 0) (A.extend a) :=
  ⟨fun _ hf => hf, fun _ _ hm => .inr hm, fun _ hx => List.mem_cons_of_mem _ hx⟩

/-- 自己の変数を同じ型で束縛した下へ、包含を移す。 -/
theorem ScopeLe.extend {A B : ResultScope} (h : ScopeLe A B) (a : Ty) : ScopeLe (A.extend a) (B.extend a) := by
  have hs := h.shiftV 1 0
  refine ⟨h.allowed, hs.recursion, ?_⟩
  intro x hx
  simp only [ResultScope.extend_typed, List.mem_cons] at hx ⊢
  rcases hx with rfl | hx
  · exact .inl rfl
  · exact .inr (hs.typed x hx)

theorem ScopeLe.withSelf {A B : ResultScope} (h : ScopeLe A B) (cs : List Ty) :
    ScopeLe (A.withSelf cs) (B.withSelf cs) := by
  refine ⟨h.allowed, h.recursion, ?_⟩
  intro x hx
  simp only [ResultScope.withSelf, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr (h.typed x hx)

/-- 同じ範囲の上で、自己の変数の型と自己の主張の列を替える（型の主張が構文で含まれるとき）。 -/
theorem ScopeLe.extend_withSelf {A : ResultScope} {a a' : Ty} {cs cs' : List Ty}
    (ha : a = a' ∨ a ∈ cs') (hcs : ∀ c ∈ cs, c = a' ∨ c ∈ cs') :
    ScopeLe ((A.extend a).withSelf cs) ((A.extend a').withSelf cs') := by
  refine ⟨fun _ hf => hf, fun _ _ hm => .inr hm, ?_⟩
  intro x hx
  simp only [ResultScope.withSelf, ResultScope.extend_typed, List.mem_append, List.mem_cons, List.mem_map] at hx ⊢
  rcases hx with ⟨c, hc, rfl⟩ | rfl | hx
  · rcases hcs c hc with rfl | hc'
    · exact .inr (.inl rfl)
    · exact .inl ⟨c, hc', rfl⟩
  · rcases ha with rfl | ha'
    · exact .inr (.inl rfl)
    · exact .inl ⟨a, ha', rfl⟩
  · exact .inr (.inr hx)

/-! ## 主張に積める型のずらしでの不変 -/

/-- 左の逆を持つ改名は、述語の中の署名の条件を変えない。 -/
theorem Pred.sigsClosed_rename (ξ η : Nat → Nat) (hη : ∀ i, η (ξ i) = i) (p : Pred) :
    (predBind (fun i => some (.var (ξ i))) p).sigsClosed = p.sigsClosed := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have h' := Pred.allSigs?_predBind (ObservationEnv.AllSigs.renaming _ η) _ h
    rw [predBind_comp] at h'
    have he : (fun i => (some (Term.var (ξ i))).bind (termBind? fun i => some (.var (η i)))) =
        fun i => some (Term.var i) := by
      funext i; simp [termBind?, hη]
    rwa [he, predBind_id] at h'
  · exact Pred.allSigs?_predBind (ObservationEnv.AllSigs.renaming _ ξ) p

mutual
  theorem Ty.closedObs_shiftV (k c : Nat) : (a : Ty) → (a.shiftV k c).closedObs = a.closedObs
    | .base _ | .opaque .. | .bytes | .ctor _ | .scoped .. | .pathBases | .scopePattern _ => rfl
    | .fn .. | .tvar _ | .cont .. | .tapp .. | .dependentFn _ => rfl
    | .data _ as | .external _ as => by simp only [Ty.shiftV, Ty.closedObs]; exact closedObsTys_shiftV k c as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => by
      simp only [Ty.shiftV, Ty.closedObs]; exact Ty.closedObs_shiftV k c a
    | .map a b => by simp only [Ty.shiftV, Ty.closedObs, Ty.closedObs_shiftV k c a, Ty.closedObs_shiftV k c b]
    | .refined a p => by
      simp only [Ty.shiftV, Ty.closedObs, Ty.closedObs_shiftV k c a]
      rw [Pred.sigsClosed_rename (fun i => if i < c + 1 then i else i + k)
        (fun i => if i < c + 1 then i else i - k) (fun i => by by_cases hi : i < c + 1 <;> simp [hi] <;> omega) p]
  theorem closedObsTys_shiftV (k c : Nat) : (as : List Ty) → closedObsTys (shiftVTys k c as) = closedObsTys as
    | [] => rfl
    | a :: as => by simp only [shiftVTys, closedObsTys, Ty.closedObs_shiftV k c a, closedObsTys_shiftV k c as]
end

theorem Ty.claimable_shiftV (a : Ty) (k c : Nat) : (a.shiftV k c).claimable = a.claimable := by
  simp only [Ty.claimable, Ty.closedObs_shiftV, Ty.sort?_shiftV]

/-- 閉じた部分の包含を、自己の変数を同じ型で束縛し同じ主張の列を足した範囲の閉じた部分へ移す。 -/
theorem ScopeLe.extend_withSelf_closed {A B : ResultScope} (h : ScopeLe A.closedPart B.closedPart) (x : Ty)
    (ys : List Ty) : ScopeLe ((A.extend x).withSelf ys).closedPart ((B.extend x).withSelf ys).closedPart := by
  have hs := h.shiftV 1 0
  refine ⟨hs.allowed, hs.recursion, ?_⟩
  intro z hz
  simp only [ResultScope.closedPart, ResultScope.withSelf, ResultScope.extend_typed, List.mem_filter,
    List.mem_append, List.mem_cons] at hz ⊢
  obtain ⟨hz, hc⟩ := hz
  refine ⟨?_, hc⟩
  rcases hz with hz | rfl | hz
  · exact .inl hz
  · exact .inr (.inl rfl)
  · right; right
    simp only [ResultScope.shiftV, List.mem_map] at hz ⊢
    obtain ⟨⟨t, y⟩, hy, rfl⟩ := hz
    have hy' : (t, y) ∈ A.closedPart.typed :=
      List.mem_filter.mpr ⟨hy, by simpa only [Ty.claimable_shiftV] using hc⟩
    exact ⟨(t, y), (List.mem_filter.mp (h.typed _ hy')).1, rfl⟩

theorem Entails.mono_scopeLe {L A₁ A₂ S Ξ p} (h : Entails L A₁ S Ξ p) (hs : ScopeLe A₁ A₂) : Entails L A₂ S Ξ p :=
  h.mono_scope hs.allowed hs.recursion hs.typed

end Benitoite.Release.Refinement
