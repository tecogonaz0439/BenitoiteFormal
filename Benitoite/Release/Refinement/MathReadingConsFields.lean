import Benitoite.Release.Refinement.MathReadingSigs
import Benitoite.Release.Refinement.Surface.CheckVariance
import Benitoite.Release.Refinement.Surface.ReflectSigSubst

/-!
# 構成子の欄の篩の署名の型変数と、宣言の検査から得る構成子の表の条件

多相の data の構成子の欄の篩が、署名に型変数を持つ記号の適用（多相の `@reflect` の関数を data の型引数で呼ぶもの）を
持つと、data の型引数を代入した欄の型の篩にも型変数が残り、その読みは記号の意味の型変数の割当に依る
（`TVarExample.retCons_not_consFieldsNoTVar`）。宣言の検査（`Surface.CheckVariance.check` の `fieldSigs`）はこの形を
断る。ここでは次を示す。

- 型の代入 `Ty.subst` は、篩の述語が署名の型変数を持たない型の族 `Ty.AllPredsNoTVar` を保つ
  （`Ty.allPredsNoTVar_subst`）。生の代入（`Ty.rawBind`）は篩の述語の署名を変えず（`predBind` は項の変数だけを
  置き換える）、正規化（`Ty.norm`）は篩の連言を並べ替えて束ね直すだけである（`Ty.predsNoTVar_norm`）。
- 宣言の検査が通ったプログラムの構成子の表は `ConsFieldsNoTVar` を満たす（`ConsFieldsNoTVar.of_check`）。
  これで `Ty.allPredsNoTVar_family` を実際のプログラムの表へつなぐ（`Ty.allPredsNoTVar_family_of_check`）。

宣言の検査は署名の引数・結果・型引数の全ての位置で型変数を断る（`Surface.CheckVariance.sigClosed`）。
`SymbolSig.NoTVar` は結果と型引数の位置だけを求めるので、検査の結果から導ける（`sigClosed_noTVar`）。
表層の `@reflect` の呼出しから作る具体化の署名（`Surface.reflectInstSig`）では、引数の位置が型変数なら同じ型変数が
型引数の位置にも現れる（`Surface.reflectInstSig_typeArgs_of_arguments`）ので、引数の位置を調べても、表層から書ける
宣言で断るものは増えない。
-/
namespace Benitoite.Release.Refinement

/-! ## 型の列の条件 -/

theorem Ty.predsNoTVarList_iff : (ts : List Ty) → (Ty.PredsNoTVarList ts ↔ ∀ t ∈ ts, t.PredsNoTVar)
  | [] => by simp [Ty.PredsNoTVarList]
  | t :: ts => by simp [Ty.PredsNoTVarList, Ty.predsNoTVarList_iff ts]

/-! ## 値の変数の置き換えは述語の署名を変えない -/

section
variable {P : SymbolSig → Prop}

private theorem Term.allSigs_getD {o : Option Term} (h : ∀ u, o = some u → u.AllSigs P) :
    (o.getD (.integer 0)).AllSigs P := by
  cases o with
  | none => simp [Term.AllSigs]
  | some u => exact h u rfl

mutual
  theorem Term.allSigs_termBind? {ν : ObservationEnv} (hν : ∀ i t, ν i = some t → t.AllSigs P) :
      (t : Term) → t.AllSigs P → ∀ u, termBind? ν t = some u → u.AllSigs P
    | .var i, _, u, h => hν i u h
    | .listValue xs, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_bindSlots hν xs ht
    | .mapValue ks vs, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact ⟨Term.allSigs_bindSlots hν ks ht.1, Term.allSigs_bindSlots hν vs ht.2⟩
    | .setValue xs, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_bindSlots hν xs ht
    | .dataValue _ xs, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_bindSlots hν xs ht
    | .field _ a, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_getD (Term.allSigs_termBind? hν a ht)
    | .measure _ a, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_getD (Term.allSigs_termBind? hν a ht)
    | .neg a, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_getD (Term.allSigs_termBind? hν a ht)
    | .scale _ a, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact Term.allSigs_getD (Term.allSigs_termBind? hν a ht)
    | .add a b, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact ⟨Term.allSigs_getD (Term.allSigs_termBind? hν a ht.1), Term.allSigs_getD (Term.allSigs_termBind? hν b ht.2)⟩
    | .app _ _ xs, ht, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp only [Term.AllSigs] at ht ⊢
      exact ⟨ht.1, Term.allSigs_bindSlots hν xs ht.2⟩
    | .integer _, _, u, h | .character _, _, u, h | .float64 _, _, u, h | .float32 _, _, u, h
    | .decimal _ _, _, u, h | .boolean _, _, u, h | .unitValue, _, u, h | .string _, _, u, h
    | .bytesValue _, _, u, h | .targetValue _ _, _, u, h => by
      simp only [termBind?, Option.some.injEq] at h; subst h
      simp [Term.AllSigs]
  theorem Term.allSigs_bindSlots {ν : ObservationEnv} (hν : ∀ i t, ν i = some t → t.AllSigs P) :
      (xs : List (Option Term)) → Term.AllSigsSlots P xs → Term.AllSigsSlots P (bindSlots ν xs)
    | [], _ => by simp [bindSlots, Term.AllSigsSlots]
    | none :: xs, h => by
      simp only [bindSlots, slotBind, Term.AllSigsSlots] at h ⊢
      exact Term.allSigs_bindSlots hν xs h
    | some t :: xs, h => by
      simp only [Term.AllSigsSlots] at h
      simp only [bindSlots, slotBind]
      cases hb : termBind? ν t with
      | none =>
        simp only [Term.AllSigsSlots]
        exact Term.allSigs_bindSlots hν xs h.2
      | some u =>
        simp only [Term.AllSigsSlots]
        exact ⟨Term.allSigs_termBind? hν t h.1 u hb, Term.allSigs_bindSlots hν xs h.2⟩
end

theorem Term.allSigs_termBind {ν : ObservationEnv} (hν : ∀ i t, ν i = some t → t.AllSigs P) (t : Term)
    (ht : t.AllSigs P) : (termBind ν t).AllSigs P :=
  Term.allSigs_getD (Term.allSigs_termBind? hν t ht)

theorem Pred.allSigs_predBind {ν : ObservationEnv} (hν : ∀ i t, ν i = some t → t.AllSigs P) :
    (p : Pred) → p.AllSigs P → (predBind ν p).AllSigs P
  | .truth, _ | .falsity, _ => by simp [predBind, Pred.AllSigs]
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
    simp only [predBind, Pred.AllSigs] at h ⊢
    exact ⟨Term.allSigs_termBind hν a h.1, Term.allSigs_termBind hν b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by
    simp only [predBind, Pred.AllSigs] at h ⊢
    exact Term.allSigs_termBind hν a h
  | .and p q, h | .or p q, h => by
    simp only [predBind, Pred.AllSigs] at h ⊢
    exact ⟨Pred.allSigs_predBind hν p h.1, Pred.allSigs_predBind hν q h.2⟩
  | .not p, h => by
    simp only [predBind, Pred.AllSigs] at h ⊢
    exact Pred.allSigs_predBind hν p h

/-- 変数を変数へ写す環境は、条件を満たす。 -/
theorem varEnv_allSigs (f : Nat → Nat) : ∀ i t, (fun i => some (Term.var (f i))) i = some t → t.AllSigs P := by
  intro i t h
  simp only [Option.some.injEq] at h
  subst h
  simp [Term.AllSigs]

end

/-! ## 値の変数の名前の付け替えとずらし -/

mutual
  theorem Ty.predsNoTVar_renameValues (ξ : Nat → Nat) : (a : Ty) → a.PredsNoTVar → (a.renameValues ξ).PredsNoTVar
    | .data _ as, h | .tapp _ as, h | .external _ as, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVarList_renameValues ξ as h
    | .list a, h | .reference a, h | .lazy a, h | .set a, h | .dict _ a, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVar_renameValues ξ a h
    | .refined a p, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_renameValues ξ a h.1, Pred.allSigs_predBind (varEnv_allSigs _) p h.2⟩
    | .fn _ ps r e, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVarList_renameValues ξ ps h.1, Ty.predsNoTVar_renameValues ξ r h.2.1,
        Eff.predsNoTVar_renameValues ξ e h.2.2⟩
    | .cont a b e, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_renameValues ξ a h.1, Ty.predsNoTVar_renameValues ξ b h.2.1,
        Eff.predsNoTVar_renameValues ξ e h.2.2⟩
    | .map a b, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_renameValues ξ a h.1, Ty.predsNoTVar_renameValues ξ b h.2⟩
    | .dependentFn t, h => by
      simp only [Ty.renameValues, Ty.PredsNoTVar] at h ⊢
      exact Tel.predsNoTVar_renameValues ξ t h
    | .base _, _ | .opaque _ _, _ | .tvar _, _ | .bytes, _ | .ctor _, _ | .scoped _ _ _, _ | .pathBases, _
    | .scopePattern _, _ => by simp [Ty.renameValues, Ty.PredsNoTVar]
  theorem Tel.predsNoTVar_renameValues (ξ : Nat → Nat) : (t : Tel) → Tel.PredsNoTVar t →
      Tel.PredsNoTVar (t.renameValues ξ)
    | .done r e, h => by
      simp only [Tel.renameValues, Tel.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_renameValues ξ r h.1, Eff.predsNoTVar_renameValues ξ e h.2⟩
    | .param _ a t, h => by
      simp only [Tel.renameValues, Tel.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_renameValues ξ a h.1, Tel.predsNoTVar_renameValues (valueUp ξ) t h.2⟩
  theorem Eff.predsNoTVar_renameValues (ξ : Nat → Nat) : (e : Eff) → Eff.PredsNoTVar e →
      Eff.PredsNoTVar (Eff.renameValues ξ e)
    | .mk _ fs, h => by
      simp only [Eff.renameValues, Eff.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVarList_renameValues ξ fs h
  theorem Ty.predsNoTVarList_renameValues (ξ : Nat → Nat) : (as : List Ty) → Ty.PredsNoTVarList as →
      Ty.PredsNoTVarList (renameValueTys ξ as)
    | [], _ => by simp [renameValueTys, Ty.PredsNoTVarList]
    | a :: as, h => by
      simp only [renameValueTys, Ty.PredsNoTVarList] at h ⊢
      exact ⟨Ty.predsNoTVar_renameValues ξ a h.1, Ty.predsNoTVarList_renameValues ξ as h.2⟩
end

theorem Ty.predsNoTVar_shiftV (k c : Nat) (a : Ty) (h : a.PredsNoTVar) : (a.shiftV k c).PredsNoTVar := by
  rw [Ty.shiftV_eq_renameValues]
  exact Ty.predsNoTVar_renameValues _ a h

theorem Ty.predsNoTVar_of_shiftV {k c : Nat} {a : Ty} (h : (a.shiftV k c).PredsNoTVar) : a.PredsNoTVar := by
  have hh := Ty.predsNoTVar_renameValues (unshiftValue k c) _ h
  rwa [Ty.unshift_shift] at hh

theorem Eff.predsNoTVar_of_shiftV {k c : Nat} {e : Eff} (h : Eff.PredsNoTVar (Eff.shiftV k c e)) :
    Eff.PredsNoTVar e := by
  have hh := Eff.predsNoTVar_renameValues (unshiftValue k c) _ h
  rwa [Eff.unshift_shift] at hh

theorem Ty.predsNoTVarList_of_shiftV {k c : Nat} {as : List Ty} (h : Ty.PredsNoTVarList (shiftVTys k c as)) :
    Ty.PredsNoTVarList as := by
  rw [Ty.predsNoTVarList_iff] at h ⊢
  intro t ht
  exact Ty.predsNoTVar_of_shiftV (h _ (by rw [shiftVTys_eq_map]; exact List.mem_map_of_mem ht))

/-- 関数の型の望遠鏡の条件から、仮引数・結果・効果の条件を得る。 -/
theorem Tel.predsNoTVar_toTel_inv : (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) →
    ns.length = ps.length → Tel.PredsNoTVar (Ty.toTel ns ps r e) →
      Ty.PredsNoTVarList ps ∧ r.PredsNoTVar ∧ Eff.PredsNoTVar e
  | [], [], r, e, _, h => by
    simp only [Ty.toTel, Tel.PredsNoTVar] at h
    exact ⟨trivial, h.1, h.2⟩
  | n :: ns, a :: ps, r, e, hl, h => by
    simp only [Ty.toTel, Tel.PredsNoTVar] at h
    obtain ⟨h1, h2, h3⟩ := Tel.predsNoTVar_toTel_inv ns (shiftVTys 1 0 ps) (r.shiftV 1 0) (Eff.shiftV 1 0 e)
      (by simpa using hl) h.2
    exact ⟨⟨h.1, Ty.predsNoTVarList_of_shiftV h1⟩, Ty.predsNoTVar_of_shiftV h2, Eff.predsNoTVar_of_shiftV h3⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-! ## 正規化 -/

theorem Pred.allSigs_ofConjuncts {P : SymbolSig → Prop} :
    (ps : List Pred) → (∀ q ∈ ps, q.AllSigs P) → (Pred.ofConjuncts ps).AllSigs P
  | [], _ => by simp [Pred.ofConjuncts, Pred.AllSigs]
  | [p], h => by simpa [Pred.ofConjuncts] using h p (by simp)
  | p :: q :: ps, h => by
    simp only [Pred.ofConjuncts, Pred.AllSigs]
    exact ⟨h p (by simp), Pred.allSigs_ofConjuncts (q :: ps) (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩

theorem Ty.predsNoTVar_packRefinements {b : Ty} (hb : b.PredsNoTVar) :
    (ps : List Pred) → (∀ q ∈ ps, q.AllSigs SymbolSig.NoTVar) → (Ty.packRefinements b ps).PredsNoTVar
  | [], _ => by simpa [Ty.packRefinements] using hb
  | q :: qs, h => by
    simp only [Ty.packRefinements, Ty.PredsNoTVar]
    exact ⟨hb, Pred.allSigs_ofConjuncts (q :: qs) h⟩

theorem Ty.predsNoTVar_refineNorm {a : Ty} {p : Pred} (ha : a.PredsNoTVar) (hp : p.AllSigs SymbolSig.NoTVar) :
    (Ty.refineNorm a p).PredsNoTVar := by
  unfold Ty.refineNorm
  apply Ty.predsNoTVar_packRefinements (Ty.PredsNoTVar.core a ha)
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact Ty.PredsNoTVar.preds a ha q hq
  · exact Pred.allSigs_conjuncts p hp q hq

theorem Ty.predsNoTVar_foldFn {t : Tel} (h : Tel.PredsNoTVar t) : (Ty.foldFn t).PredsNoTVar := by
  unfold Ty.foldFn
  cases hv : t.fnView? with
  | none => simpa only [Ty.PredsNoTVar] using h
  | some f =>
    have he := (Tel.fnView?_eq_some_iff t f).mp hv
    subst he
    obtain ⟨h1, h2, h3⟩ := Tel.predsNoTVar_toTel_inv f.names f.params f.result f.effect f.names_wf.1 h
    simp only [Ty.PredsNoTVar]
    exact ⟨h1, h2, h3⟩

mutual
  theorem Ty.predsNoTVar_norm : (a : Ty) → a.PredsNoTVar → a.norm.PredsNoTVar
    | .data _ as, h | .tapp _ as, h | .external _ as, h => by
      simp only [Ty.norm, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVar_normTys as h
    | .list a, h | .reference a, h | .lazy a, h | .set a, h | .dict _ a, h => by
      simp only [Ty.norm, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVar_norm a h
    | .refined a p, h => by
      simp only [Ty.norm]
      simp only [Ty.PredsNoTVar] at h
      exact Ty.predsNoTVar_refineNorm (Ty.predsNoTVar_norm a h.1) h.2
    | .fn _ ps r e, h => by
      simp only [Ty.norm, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_normTys ps h.1, Ty.predsNoTVar_norm r h.2.1, Eff.predsNoTVar_norm e h.2.2⟩
    | .cont a b e, h => by
      simp only [Ty.norm, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_norm a h.1, Ty.predsNoTVar_norm b h.2.1, Eff.predsNoTVar_norm e h.2.2⟩
    | .map a b, h => by
      simp only [Ty.norm, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_norm a h.1, Ty.predsNoTVar_norm b h.2⟩
    | .dependentFn t, h => by
      simp only [Ty.norm]
      simp only [Ty.PredsNoTVar] at h
      exact Ty.predsNoTVar_foldFn (Tel.predsNoTVar_norm t h)
    | .base _, _ | .opaque _ _, _ | .tvar _, _ | .bytes, _ | .ctor _, _ | .scoped _ _ _, _ | .pathBases, _
    | .scopePattern _, _ => by simp [Ty.norm, Ty.PredsNoTVar]
  theorem Tel.predsNoTVar_norm : (t : Tel) → Tel.PredsNoTVar t → Tel.PredsNoTVar (Tel.norm t)
    | .done r e, h => by
      simp only [Tel.norm, Tel.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_norm r h.1, Eff.predsNoTVar_norm e h.2⟩
    | .param _ a t, h => by
      simp only [Tel.norm, Tel.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_norm a h.1, Tel.predsNoTVar_norm t h.2⟩
  theorem Ty.predsNoTVar_normTys : (as : List Ty) → Ty.PredsNoTVarList as → Ty.PredsNoTVarList (Ty.normTys as)
    | [], _ => by simp [Ty.normTys, Ty.PredsNoTVarList]
    | a :: as, h => by
      simp only [Ty.normTys, Ty.PredsNoTVarList] at h ⊢
      exact ⟨Ty.predsNoTVar_norm a h.1, Ty.predsNoTVar_normTys as h.2⟩
  theorem Eff.predsNoTVar_norm : (e : Eff) → Eff.PredsNoTVar e → Eff.PredsNoTVar e.norm
    | .mk _ fs, h => by
      simp only [Eff.norm, Eff.PredsNoTVar] at h ⊢
      have hn := Ty.predsNoTVar_normTys fs h
      rw [Ty.predsNoTVarList_iff] at hn ⊢
      intro t ht
      exact hn t (Order.mem_sortUnique.mp ht)
end

/-- 正規化した型の条件は、型の条件から出る。 -/
theorem Ty.allPredsNoTVar_of_predsNoTVar {a : Ty} (h : a.PredsNoTVar) : a.AllPredsNoTVar :=
  Ty.predsNoTVar_norm a h

/-! ## 生の代入 -/

theorem Ty.predsNoTVar_headD {as : List Ty} (h : Ty.PredsNoTVarList as) : (as.headD (.base .unit)).PredsNoTVar := by
  cases as with
  | nil => simp [Ty.PredsNoTVar]
  | cons b bs => simp only [Ty.PredsNoTVarList] at h; simpa using h.1

theorem Ty.predsNoTVar_tail_headD {as : List Ty} (h : Ty.PredsNoTVarList as) :
    (as.tail.headD (.base .unit)).PredsNoTVar := by
  cases as with
  | nil => simp [Ty.PredsNoTVar]
  | cons b bs => simp only [Ty.PredsNoTVarList] at h; simpa using Ty.predsNoTVar_headD h.2

theorem Ty.predsNoTVar_rawApply {as : List Ty} (has : Ty.PredsNoTVarList as) :
    (a : Ty) → a.PredsNoTVar → (rawApply a as).PredsNoTVar
  | .refined a p, h => by
    simp only [rawApply, Ty.PredsNoTVar] at h ⊢
    exact ⟨Ty.predsNoTVar_rawApply has a h.1, h.2⟩
  | .ctor (.data _), _ => by simpa only [rawApply, Ty.PredsNoTVar] using has
  | .ctor .list, _ | .ctor .set, _ | .ctor .reference, _ | .ctor .lazy, _ => by
    simpa only [rawApply, Ty.PredsNoTVar] using Ty.predsNoTVar_headD has
  | .ctor .map, _ => by
    simp only [rawApply, Ty.PredsNoTVar]
    exact ⟨Ty.predsNoTVar_headD has, Ty.predsNoTVar_tail_headD has⟩
  | .tvar _, _ => by simpa only [rawApply, Ty.PredsNoTVar] using has
  | .base _, h | .opaque _ _, h | .data _ _, h | .list _, h | .fn _ _ _ _, h | .reference _, h | .lazy _, h
  | .cont _ _ _, h | .map _ _, h | .set _, h | .bytes, h | .dict _ _, h | .tapp _ _, h | .dependentFn _, h
  | .external _ _, h | .scoped _ _ _, h | .pathBases, h | .scopePattern _, h => by
    simpa only [rawApply] using h

/-- 型の像の全てが条件を満たし、行の像を持たず、値の像が変数そのものである代入の環境。 -/
structure SubstEnv.SigsClosed (θ : SubstEnv) : Prop where
  types : ∀ i, (θ.types i).PredsNoTVar
  rows : θ.rows = []
  values : θ.values = fun i => some (.var i)

theorem SubstEnv.SigsClosed.up {θ : SubstEnv} (h : θ.SigsClosed) : θ.up.SigsClosed where
  types i := by
    rw [SubstEnv.up_types]
    exact Ty.predsNoTVar_shiftV 1 0 _ (h.types i)
  rows := by rw [SubstEnv.up_rows, h.rows]; rfl
  values := by rw [SubstEnv.up_values, h.values, upValues_id]

mutual
  theorem Ty.predsNoTVar_rawBind {θ : SubstEnv} (hθ : θ.SigsClosed) :
      (a : Ty) → a.PredsNoTVar → (a.rawBind θ).PredsNoTVar
    | .data _ as, h | .external _ as, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVarList_rawBind hθ as h
    | .tapp i as, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVar_rawApply (Ty.predsNoTVarList_rawBind hθ as h) _ (hθ.types i)
    | .tvar i, _ => by
      simp only [Ty.rawBind]
      exact hθ.types i
    | .list a, h | .reference a, h | .lazy a, h | .set a, h | .dict _ a, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact Ty.predsNoTVar_rawBind hθ a h
    | .refined a p, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      refine ⟨Ty.predsNoTVar_rawBind hθ a h.1, ?_⟩
      rw [hθ.values, upValues_id, predBind_id]
      exact h.2
    | .fn _ ps r e, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVarList_rawBind hθ ps h.1, Ty.predsNoTVar_rawBind hθ r h.2.1,
        Eff.predsNoTVar_rawBind hθ e h.2.2⟩
    | .cont a b e, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_rawBind hθ a h.1, Ty.predsNoTVar_rawBind hθ b h.2.1,
        Eff.predsNoTVar_rawBind hθ e h.2.2⟩
    | .map a b, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_rawBind hθ a h.1, Ty.predsNoTVar_rawBind hθ b h.2⟩
    | .dependentFn t, h => by
      simp only [Ty.rawBind, Ty.PredsNoTVar] at h ⊢
      exact Tel.predsNoTVar_rawBind hθ t h
    | .base _, _ | .opaque _ _, _ | .bytes, _ | .ctor _, _ | .scoped _ _ _, _ | .pathBases, _
    | .scopePattern _, _ => by simp [Ty.rawBind, Ty.PredsNoTVar]
  theorem Tel.predsNoTVar_rawBind {θ : SubstEnv} (hθ : θ.SigsClosed) :
      (t : Tel) → Tel.PredsNoTVar t → Tel.PredsNoTVar (Tel.rawBind θ t)
    | .done r e, h => by
      simp only [Tel.rawBind, Tel.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_rawBind hθ r h.1, Eff.predsNoTVar_rawBind hθ e h.2⟩
    | .param _ a t, h => by
      simp only [Tel.rawBind, Tel.PredsNoTVar] at h ⊢
      exact ⟨Ty.predsNoTVar_rawBind hθ a h.1, Tel.predsNoTVar_rawBind hθ.up t h.2⟩
  theorem Ty.predsNoTVarList_rawBind {θ : SubstEnv} (hθ : θ.SigsClosed) :
      (as : List Ty) → Ty.PredsNoTVarList as → Ty.PredsNoTVarList (rawBindTys θ as)
    | [], _ => by simp [rawBindTys, Ty.PredsNoTVarList]
    | a :: as, h => by
      simp only [rawBindTys, Ty.PredsNoTVarList] at h ⊢
      exact ⟨Ty.predsNoTVar_rawBind hθ a h.1, Ty.predsNoTVarList_rawBind hθ as h.2⟩
  theorem Eff.predsNoTVar_rawBind {θ : SubstEnv} (hθ : θ.SigsClosed) :
      (e : Eff) → Eff.PredsNoTVar e → Eff.PredsNoTVar (Eff.rawBind θ e)
    | .mk _ fs, h => by
      simp only [Eff.rawBind, Eff.PredsNoTVar] at h ⊢
      rw [hθ.rows]
      have hn := Ty.predsNoTVarList_rawBind hθ fs h
      rw [Ty.predsNoTVarList_iff] at hn ⊢
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hn t ht
      · simp [rowFails] at ht
end

/-! ## 型の代入が族を保つこと -/

/-- 型の代入は、篩の述語が署名の型変数を持たない型の族を保つ。 -/
theorem Ty.allPredsNoTVar_subst {f : Ty} {ts : List Ty} (hf : f.AllPredsNoTVar)
    (hts : ∀ t ∈ ts, t.AllPredsNoTVar) : (f.subst ts []).AllPredsNoTVar := by
  unfold Ty.AllPredsNoTVar
  rw [← Ty.subst_norm_source, ← Ty.subst_norm_images]
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  rw [Ty.norm_idem]
  apply Ty.predsNoTVar_norm
  apply Ty.predsNoTVar_rawBind _ _ hf
  refine ⟨fun i => ?_, rfl, rfl⟩
  simp only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero]
  split
  · cases ht : (Ty.normTys ts)[i]? with
    | none => simp [Ty.PredsNoTVar]
    | some t =>
      simp only [Option.getD_some]
      have hm : t ∈ Ty.normTys ts := List.mem_of_getElem? ht
      rw [Ty.normTys_eq_map] at hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact hts u hu
  · simp [Ty.PredsNoTVar]

/-! ## 宣言の検査の判定の意味 -/

namespace Surface.CheckVariance

theorem sigClosed_noTVar {sig : SymbolSig} (h : sigClosed sig = true) : sig.NoTVar := by
  simp only [sigClosed, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i he => ?_, fun i hi => ?_⟩
  · have hr := h.2.1
    rw [he] at hr
    simp [slotClosed] at hr
  · have hr := h.2.2 _ hi
    simp [slotClosed] at hr

/-- 判定が通る署名は、引数の位置にも型変数を持たない。 -/
theorem sigClosed_arguments {sig : SymbolSig} (h : sigClosed sig = true) : ∀ i, SortSlot.tvar i ∉ sig.arguments := by
  intro i hi
  simp only [sigClosed, Bool.and_eq_true, List.all_eq_true] at h
  have hr := h.1 _ hi
  simp [slotClosed] at hr

mutual
  theorem termSigsClosed_sound : (t : Term) → termSigsClosed t = true → t.AllSigs SymbolSig.NoTVar
    | .listValue xs, h | .setValue xs, h | .dataValue _ xs, h => by
      simp only [termSigsClosed] at h
      simp only [Term.AllSigs]
      exact slotsSigsClosed_sound xs h
    | .mapValue ks vs, h => by
      simp only [termSigsClosed, Bool.and_eq_true] at h
      simp only [Term.AllSigs]
      exact ⟨slotsSigsClosed_sound ks h.1, slotsSigsClosed_sound vs h.2⟩
    | .field _ a, h | .measure _ a, h | .neg a, h | .scale _ a, h => by
      simp only [termSigsClosed] at h
      simp only [Term.AllSigs]
      exact termSigsClosed_sound a h
    | .add a b, h => by
      simp only [termSigsClosed, Bool.and_eq_true] at h
      simp only [Term.AllSigs]
      exact ⟨termSigsClosed_sound a h.1, termSigsClosed_sound b h.2⟩
    | .app _ _ xs, h => by
      simp only [termSigsClosed, Bool.and_eq_true] at h
      simp only [Term.AllSigs]
      exact ⟨sigClosed_noTVar h.1, slotsSigsClosed_sound xs h.2⟩
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _
    | .boolean _, _ | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => by
      simp [Term.AllSigs]
  theorem slotsSigsClosed_sound : (xs : List (Option Term)) → slotsSigsClosed xs = true →
      Term.AllSigsSlots SymbolSig.NoTVar xs
    | [], _ => by simp [Term.AllSigsSlots]
    | none :: xs, h => by
      simp only [slotsSigsClosed] at h
      simp only [Term.AllSigsSlots]
      exact slotsSigsClosed_sound xs h
    | some t :: xs, h => by
      simp only [slotsSigsClosed, Bool.and_eq_true] at h
      simp only [Term.AllSigsSlots]
      exact ⟨termSigsClosed_sound t h.1, slotsSigsClosed_sound xs h.2⟩
end

theorem predSigsClosed_sound : (p : Pred) → predSigsClosed p = true → p.AllSigs SymbolSig.NoTVar
  | .truth, _ | .falsity, _ => by simp [Pred.AllSigs]
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
    simp only [predSigsClosed, Bool.and_eq_true] at h
    simp only [Pred.AllSigs]
    exact ⟨termSigsClosed_sound a h.1, termSigsClosed_sound b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by
    simp only [predSigsClosed] at h
    simp only [Pred.AllSigs]
    exact termSigsClosed_sound a h
  | .and p q, h | .or p q, h => by
    simp only [predSigsClosed, Bool.and_eq_true] at h
    simp only [Pred.AllSigs]
    exact ⟨predSigsClosed_sound p h.1, predSigsClosed_sound q h.2⟩
  | .not p, h => by
    simp only [predSigsClosed] at h
    simp only [Pred.AllSigs]
    exact predSigsClosed_sound p h

mutual
  theorem tySigsClosed_sound : (a : Ty) → tySigsClosed a = true → a.PredsNoTVar
    | .data _ as, h | .tapp _ as, h | .external _ as, h => by
      simp only [tySigsClosed] at h
      simp only [Ty.PredsNoTVar]
      exact tysSigsClosed_sound as h
    | .list a, h | .reference a, h | .lazy a, h | .set a, h | .dict _ a, h => by
      simp only [tySigsClosed] at h
      simp only [Ty.PredsNoTVar]
      exact tySigsClosed_sound a h
    | .refined a p, h => by
      simp only [tySigsClosed, Bool.and_eq_true] at h
      simp only [Ty.PredsNoTVar]
      exact ⟨tySigsClosed_sound a h.1, predSigsClosed_sound p h.2⟩
    | .fn _ ps r e, h => by
      simp only [tySigsClosed, Bool.and_eq_true] at h
      simp only [Ty.PredsNoTVar]
      exact ⟨tysSigsClosed_sound ps h.1, tySigsClosed_sound r h.2.1, effSigsClosed_sound e h.2.2⟩
    | .cont a b e, h => by
      simp only [tySigsClosed, Bool.and_eq_true] at h
      simp only [Ty.PredsNoTVar]
      exact ⟨tySigsClosed_sound a h.1, tySigsClosed_sound b h.2.1, effSigsClosed_sound e h.2.2⟩
    | .map a b, h => by
      simp only [tySigsClosed, Bool.and_eq_true] at h
      simp only [Ty.PredsNoTVar]
      exact ⟨tySigsClosed_sound a h.1, tySigsClosed_sound b h.2⟩
    | .dependentFn t, h => by
      simp only [tySigsClosed] at h
      simp only [Ty.PredsNoTVar]
      exact telSigsClosed_sound t h
    | .base _, _ | .opaque _ _, _ | .tvar _, _ | .bytes, _ | .ctor _, _ | .scoped _ _ _, _ | .pathBases, _
    | .scopePattern _, _ => by simp [Ty.PredsNoTVar]
  theorem tysSigsClosed_sound : (as : List Ty) → tysSigsClosed as = true → Ty.PredsNoTVarList as
    | [], _ => by simp [Ty.PredsNoTVarList]
    | a :: as, h => by
      simp only [tysSigsClosed, Bool.and_eq_true] at h
      simp only [Ty.PredsNoTVarList]
      exact ⟨tySigsClosed_sound a h.1, tysSigsClosed_sound as h.2⟩
  theorem effSigsClosed_sound : (e : Eff) → effSigsClosed e = true → Eff.PredsNoTVar e
    | .mk _ fs, h => by
      simp only [effSigsClosed] at h
      simp only [Eff.PredsNoTVar]
      exact tysSigsClosed_sound fs h
  theorem telSigsClosed_sound : (t : Tel) → telSigsClosed t = true → Tel.PredsNoTVar t
    | .done r e, h => by
      simp only [telSigsClosed, Bool.and_eq_true] at h
      simp only [Tel.PredsNoTVar]
      exact ⟨tySigsClosed_sound r h.1, effSigsClosed_sound e h.2⟩
    | .param _ a t, h => by
      simp only [telSigsClosed, Bool.and_eq_true] at h
      simp only [Tel.PredsNoTVar]
      exact ⟨tySigsClosed_sound a h.1, telSigsClosed_sound t h.2⟩
end

end Surface.CheckVariance

/-! ## 表層の具体化の署名の引数の位置 -/

/-- 具体化した型の sort の位置が型変数なら、その型変数は型引数の列の sort の位置に現れる。 -/
theorem ErasedTy.reflectSlot_tvar_of_inst {es : List ErasedTy} {a w : ErasedTy} {k : Nat}
    (h : a.inst es = some w) (hk : w.reflectSlot = .tvar k) : SortSlot.tvar k ∈ es.map ErasedTy.reflectSlot := by
  cases a with
  | tvar i =>
    simp only [ErasedTy.inst] at h
    exact List.mem_map.mpr ⟨w, List.mem_of_getElem? h, hk⟩
  | sort _ | data _ _ | list _ | map _ _ | set _ | other =>
    have hs := ErasedTy.reflectSlot_of_inst h
    rw [hk] at hs
    simp [ErasedTy.reflectSlot, SortSlot.substTypeAt, SortSlot.mapTVar] at hs

theorem mapM_inst_mem {es : List ErasedTy} :
    (as : List Ty) → {want : List ErasedTy} → as.mapM (fun (a : Ty) => a.erase.inst es) = some want →
      ∀ w ∈ want, ∃ a ∈ as, a.erase.inst es = some w
  | [], _, h, w, hw => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; cases hw
  | a :: as, _, h, w, hw => by
    simp only [List.mapM_cons] at h
    cases h1 : a.erase.inst es with
    | none => simp [h1] at h
    | some a' =>
      cases h2 : as.mapM (fun (a : Ty) => a.erase.inst es) with
      | none => simp [h1, h2] at h
      | some ws =>
        simp only [h1, h2, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨b, hb, he⟩ := mapM_inst_mem as h2 w hw
          exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

/-- 表層の `@reflect` の呼出しの具体化の署名（`ReflectTermEnv.call?` が作る形）では、引数の位置の型変数は、
型引数の位置にも現れる。 -/
theorem Surface.reflectInstSig_typeArgs_of_arguments {es want : List ErasedTy} {res : ErasedTy} {ps : List Ty}
    (hw : ps.mapM (fun (a : Ty) => a.erase.inst es) = some want) (k : Nat)
    (hk : SortSlot.tvar k ∈ (Surface.reflectInstSig es want res).arguments) :
    SortSlot.tvar k ∈ (Surface.reflectInstSig es want res).typeArgs := by
  simp only [Surface.reflectInstSig] at hk ⊢
  obtain ⟨w, hw', hwk⟩ := List.mem_map.mp hk
  obtain ⟨a, _, ha⟩ := mapM_inst_mem ps hw w hw'
  exact ErasedTy.reflectSlot_tvar_of_inst ha hwk

/-- 表層の具体化の署名では、宣言の検査の判定は、結果と型引数の位置だけで決まる。 -/
theorem Surface.sigClosed_reflectInstSig {es want : List ErasedTy} {res : ErasedTy} {ps : List Ty}
    (hw : ps.mapM (fun (a : Ty) => a.erase.inst es) = some want) :
    Surface.CheckVariance.sigClosed (Surface.reflectInstSig es want res) =
      (Surface.CheckVariance.slotClosed res.reflectSlot && (es.map ErasedTy.reflectSlot).all Surface.CheckVariance.slotClosed) := by
  have hargs : (want.map ErasedTy.reflectSlot).all Surface.CheckVariance.slotClosed =
      true ∨ ((es.map ErasedTy.reflectSlot).all Surface.CheckVariance.slotClosed) = false := by
    by_cases hall : (es.map ErasedTy.reflectSlot).all Surface.CheckVariance.slotClosed = true
    · left
      rw [List.all_eq_true] at hall ⊢
      intro s hs
      cases s with
      | tvar k =>
        have hm := Surface.reflectInstSig_typeArgs_of_arguments (res := res) hw k (by simpa [Surface.reflectInstSig] using hs)
        simp only [Surface.reflectInstSig] at hm
        exact hall _ hm
      | fixed _ | unobserved => rfl
    · right; simpa using hall
  simp only [Surface.CheckVariance.sigClosed, Surface.reflectInstSig]
  rcases hargs with h | h
  · rw [h, Bool.true_and]
  · rw [h]; simp

/-! ## 宣言の検査から構成子の表の条件へ -/

/-- 宣言の検査が通ったプログラムの構成子の表は、data の型引数が族に入れば欄の代入も族に入るという条件を満たす。 -/
theorem ConsFieldsNoTVar.of_check {q : Surface.CheckFormation.Input} {P : Program} {dataNames : List DataName}
    {ctorNames : List ConName} (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (h : Surface.CheckVariance.check q P dataNames ctorNames = true) : ConsFieldsNoTVar P.cons := by
  intro d ts c cd hd hcd _ f hf
  have hclosed := Surface.CheckVariance.check_fieldSigs hc h c cd hcd f hf
  apply Ty.allPredsNoTVar_subst (Ty.allPredsNoTVar_of_predsNoTVar (Surface.CheckVariance.tySigsClosed_sound f hclosed))
  intro t ht
  unfold Ty.AllPredsNoTVar at hd
  simp only [Ty.norm, Ty.PredsNoTVar] at hd
  exact (Ty.predsNoTVarList_iff _).mp hd t.norm (by rw [Ty.normTys_eq_map]; exact List.mem_map_of_mem ht)

/-- 宣言の検査が通ったプログラムの構成子の表で、篩の述語が署名の型変数を持たない型は `SigsClosedFamily` の族になる。 -/
theorem Ty.allPredsNoTVar_family_of_check {q : Surface.CheckFormation.Input} {P : Program}
    {dataNames : List DataName} {ctorNames : List ConName} (hc : Surface.CheckVariance.CtorsComplete P ctorNames)
    (h : Surface.CheckVariance.check q P dataNames ctorNames = true) : SigsClosedFamily P.cons Ty.AllPredsNoTVar :=
  Ty.allPredsNoTVar_family (ConsFieldsNoTVar.of_check hc h)

end Benitoite.Release.Refinement
