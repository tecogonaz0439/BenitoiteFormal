import Benitoite.Release.Refinement.Surface.TypeSubstSafe
import Benitoite.Release.Refinement.Surface.ReflectTypeArgsCheck
import Benitoite.Release.Refinement.Surface.ReflectBody

/-!
# 型変数の位置の条件の判定の同値と、型の代入・値の置換による保存

- 計算できる判定（`Term.tvarArgsSafe?`・`Pred.tvarArgsSafe?`）は、全ての項・述語と表について、命題の版
  （`Term.TypeArgsSafe`・`Pred.TypeArgsSafe`）と同値である（`Term.sortsAs?`・`Term.slotIn?`・`Term.tvarArgsIn?` の
  同値を含む）。判定に独自の個数の条件は無い。
- 型の代入による保存: 条件を満たす項に型を代入すると、位置を代入した表の下で条件を満たす。型変数の位置が固定の sort に
  なる位置は条件が無くなり、別の型変数になる位置は `Term.slotIn_substTypeAt` で合う。
- 値の置換による保存: sort を保つ置換（`ObservationEnv.SortPreserving`）で、像が全て条件を満たすなら、置換した項は
  条件を満たす。像の条件は `SortPreserving` から出ないので、前提に置く（表の外や `unobserved` の位置の像も含む）。
- 生成する値と環境の基本の補題: 局所を積む `push`・`pushAll`、`@reflect` の関数の呼出し `call?`、構成子の構成 `con?` は、
  実引数と局所の組が `ReflectValue.Safe` なら `Safe` な値と環境を作る。
- 宣言の篩の照合（`LogicDef.declTVarArgsSafe?`）の命題の版、表の構文の整形式に通る行が照合を満たすこと、照合を満たす行の
  具体化した篩の意味の保存。
-/

namespace Benitoite.Release.Refinement

/-! ## 判定の同値 -/

theorem Term.sortsAs?_iff (S : List SortSlot) : (t : Term) → (s : «Sort») → (t.sortsAs? S s = true ↔ t.SortsAs S s)
  | .field _ t, s => by
      simp only [Term.sortsAs?, Term.SortsAs, Bool.and_eq_true, beq_iff_eq]
      exact and_congr_left' (Term.sortsAs?_iff S t _)
  | .measure _ t, s => by
      simp only [Term.sortsAs?, Term.SortsAs, Bool.and_eq_true, beq_iff_eq]
      exact and_congr_left' (Term.sortsAs?_iff S t _)
  | .add a b, s => by
      simp only [Term.sortsAs?, Term.SortsAs, Bool.and_eq_true, beq_iff_eq, and_assoc]
      exact and_congr (Term.sortsAs?_iff S a _) (and_congr_left' (Term.sortsAs?_iff S b _))
  | .neg a, s => by
      simp only [Term.sortsAs?, Term.SortsAs, Bool.and_eq_true, beq_iff_eq]
      exact and_congr_left' (Term.sortsAs?_iff S a _)
  | .scale _ a, s => by
      simp only [Term.sortsAs?, Term.SortsAs, Bool.and_eq_true, beq_iff_eq]
      exact and_congr_left' (Term.sortsAs?_iff S a _)
  | .var _, _ | .app _ _ _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _
  | .boolean _, _ | .unitValue, _ | .string _, _ | .listValue _, _ | .bytesValue _, _ | .mapValue _ _, _
  | .setValue _, _ | .dataValue _ _, _ | .targetValue _ _, _ => by
      simp only [Term.sortsAs?, Term.SortsAs, beq_iff_eq]

theorem Term.slotIn?_iff (S : List SortSlot) (t : Term) : (σ : SortSlot) → (t.slotIn? S σ = true ↔ t.SlotIn S σ)
  | .fixed s => Term.sortsAs?_iff S t s
  | .unobserved => by simp [Term.slotIn?, Term.SlotIn]
  | .tvar k => by
      cases t with
      | app f sig xs =>
        simp only [Term.slotIn?, Term.SlotIn, beq_iff_eq, reduceCtorEq, false_and, exists_false, false_or]
        exact ⟨fun h => ⟨f, sig, xs, rfl, h⟩, fun ⟨_, _, _, he, h⟩ => by cases he; exact h⟩
      | _ => simp [Term.slotIn?, Term.SlotIn]

theorem Term.tvarArgsIn?_iff (S : List SortSlot) : (σs : List SortSlot) → (xs : List (Option Term)) →
    (Term.tvarArgsIn? S σs xs = true ↔ Term.TVarArgsIn S σs xs)
  | .tvar _ :: _, none :: _ => by simp [Term.tvarArgsIn?, Term.TVarArgsIn]
  | .tvar k :: σs, some t :: xs => by
      simp only [Term.tvarArgsIn?, Term.TVarArgsIn, Bool.and_eq_true, Option.some.injEq, exists_eq_left']
      exact and_congr (Term.slotIn?_iff S t (.tvar k)) (Term.tvarArgsIn?_iff S σs xs)
  | .fixed _ :: σs, _ :: xs => Term.tvarArgsIn?_iff S σs xs
  | .unobserved :: σs, _ :: xs => Term.tvarArgsIn?_iff S σs xs
  | [], _ => by simp [Term.tvarArgsIn?, Term.TVarArgsIn]
  | σ :: _, [] => by cases σ <;> simp [Term.tvarArgsIn?, Term.TVarArgsIn]

mutual
  theorem Term.tvarArgsSafe?_iff (S : List SortSlot) : (t : Term) → (t.tvarArgsSafe? S = true ↔ t.TypeArgsSafe S)
    | .listValue xs => Term.tvarArgsSafeSlots?_iff S xs
    | .setValue xs => Term.tvarArgsSafeSlots?_iff S xs
    | .dataValue _ xs => Term.tvarArgsSafeSlots?_iff S xs
    | .mapValue ks vs => by
        simp only [Term.tvarArgsSafe?, Term.TypeArgsSafe, Bool.and_eq_true]
        exact and_congr (Term.tvarArgsSafeSlots?_iff S ks) (Term.tvarArgsSafeSlots?_iff S vs)
    | .field _ a => Term.tvarArgsSafe?_iff S a
    | .measure _ a => Term.tvarArgsSafe?_iff S a
    | .neg a => Term.tvarArgsSafe?_iff S a
    | .scale _ a => Term.tvarArgsSafe?_iff S a
    | .add a b => by
        simp only [Term.tvarArgsSafe?, Term.TypeArgsSafe, Bool.and_eq_true]
        exact and_congr (Term.tvarArgsSafe?_iff S a) (Term.tvarArgsSafe?_iff S b)
    | .app _ sig xs => by
        simp only [Term.tvarArgsSafe?, Term.TypeArgsSafe, Bool.and_eq_true]
        exact and_congr (Term.tvarArgsIn?_iff S sig.arguments xs) (Term.tvarArgsSafeSlots?_iff S xs)
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => by simp [Term.tvarArgsSafe?, Term.TypeArgsSafe]
  theorem Term.tvarArgsSafeSlots?_iff (S : List SortSlot) : (xs : List (Option Term)) →
      (Term.tvarArgsSafeSlots? S xs = true ↔ Term.TypeArgsSafeSlots S xs)
    | [] => by simp [Term.tvarArgsSafeSlots?, Term.TypeArgsSafeSlots]
    | none :: xs => Term.tvarArgsSafeSlots?_iff S xs
    | some t :: xs => by
        simp only [Term.tvarArgsSafeSlots?, Term.TypeArgsSafeSlots, Bool.and_eq_true]
        exact and_congr (Term.tvarArgsSafe?_iff S t) (Term.tvarArgsSafeSlots?_iff S xs)
end

theorem Pred.tvarArgsSafe?_iff (S : List SortSlot) : (p : Pred) → (p.tvarArgsSafe? S = true ↔ p.TypeArgsSafe S)
  | .truth | .falsity => by simp [Pred.tvarArgsSafe?, Pred.TypeArgsSafe]
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => by
      simp only [Pred.tvarArgsSafe?, Pred.TypeArgsSafe, Bool.and_eq_true]
      exact and_congr (Term.tvarArgsSafe?_iff S a) (Term.tvarArgsSafe?_iff S b)
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      Term.tvarArgsSafe?_iff S a
  | .and p q | .or p q => by
      simp only [Pred.tvarArgsSafe?, Pred.TypeArgsSafe, Bool.and_eq_true]
      exact and_congr (Pred.tvarArgsSafe?_iff S p) (Pred.tvarArgsSafe?_iff S q)
  | .not p => Pred.tvarArgsSafe?_iff S p

/-! ## 型の代入による保存 -/

/-- 実引数の無い列は条件を満たす（個数の一致は形成の検査が調べる）。 -/
theorem Term.tvarArgsIn_nil {S : List SortSlot} : (σs : List SortSlot) → Term.TVarArgsIn S σs []
  | [] => trivial
  | σ :: _ => by cases σ <;> trivial

theorem Term.tvarArgsIn_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot} :
    (σs : List SortSlot) → (xs : List (Option Term)) → Term.TVarArgsIn S σs xs →
      Term.TVarArgsIn (S.map (SortSlot.substTypeAt c ts)) (σs.map (SortSlot.substTypeAt c ts))
        (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs)
  | .tvar k :: σs, x :: xs, h => by
      obtain ⟨⟨t, rfl, ht⟩, hr⟩ := h
      have ht' := Term.slotIn_substTypeAt c ts ht
      have ih := Term.tvarArgsIn_substTypeAt c ts σs xs hr
      show Term.TVarArgsIn _ ((SortSlot.tvar k).substTypeAt c ts :: σs.map _)
        (some (t.substTypeAt c ts) :: Term.mapSigsSlots _ xs)
      generalize (SortSlot.tvar k).substTypeAt c ts = τ at ht' ⊢
      cases τ with
      | fixed s => exact ih
      | tvar j => exact ⟨⟨_, rfl, ht'⟩, ih⟩
      | unobserved => exact ih
  | .fixed _ :: σs, none :: xs, h => Term.tvarArgsIn_substTypeAt c ts σs xs h
  | .fixed _ :: σs, some _ :: xs, h => Term.tvarArgsIn_substTypeAt c ts σs xs h
  | .unobserved :: σs, none :: xs, h => Term.tvarArgsIn_substTypeAt c ts σs xs h
  | .unobserved :: σs, some _ :: xs, h => Term.tvarArgsIn_substTypeAt c ts σs xs h
  | [], _, _ => trivial
  | _ :: _, [], _ => by simp only [Term.mapSigsSlots]; exact Term.tvarArgsIn_nil _

mutual
  /-- 型の代入で型変数の位置の条件は保たれる（位置を代入した表の下で）。 -/
  theorem Term.typeArgsSafe_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot} :
      (t : Term) → t.TypeArgsSafe S → (t.substTypeAt c ts).TypeArgsSafe (S.map (SortSlot.substTypeAt c ts))
    | .listValue xs, h => Term.typeArgsSafeSlots_substTypeAt c ts xs h
    | .setValue xs, h => Term.typeArgsSafeSlots_substTypeAt c ts xs h
    | .dataValue _ xs, h => Term.typeArgsSafeSlots_substTypeAt c ts xs h
    | .mapValue ks vs, h => ⟨Term.typeArgsSafeSlots_substTypeAt c ts ks h.1, Term.typeArgsSafeSlots_substTypeAt c ts vs h.2⟩
    | .field _ a, h => Term.typeArgsSafe_substTypeAt c ts a h
    | .measure _ a, h => Term.typeArgsSafe_substTypeAt c ts a h
    | .neg a, h => Term.typeArgsSafe_substTypeAt c ts a h
    | .scale _ a, h => Term.typeArgsSafe_substTypeAt c ts a h
    | .add a b, h => ⟨Term.typeArgsSafe_substTypeAt c ts a h.1, Term.typeArgsSafe_substTypeAt c ts b h.2⟩
    | .app _ sig xs, h => ⟨Term.tvarArgsIn_substTypeAt c ts sig.arguments xs h.1,
        Term.typeArgsSafeSlots_substTypeAt c ts xs h.2⟩
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
  theorem Term.typeArgsSafeSlots_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot} :
      (xs : List (Option Term)) → Term.TypeArgsSafeSlots S xs →
        Term.TypeArgsSafeSlots (S.map (SortSlot.substTypeAt c ts)) (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs)
    | [], _ => trivial
    | none :: xs, h => Term.typeArgsSafeSlots_substTypeAt c ts xs h
    | some t :: xs, h => ⟨Term.typeArgsSafe_substTypeAt c ts t h.1, Term.typeArgsSafeSlots_substTypeAt c ts xs h.2⟩
end

theorem Pred.typeArgsSafe_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot} :
    (p : Pred) → p.TypeArgsSafe S → (p.substTypeAt c ts).TypeArgsSafe (S.map (SortSlot.substTypeAt c ts))
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h =>
      ⟨Term.typeArgsSafe_substTypeAt c ts a h.1, Term.typeArgsSafe_substTypeAt c ts b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => Term.typeArgsSafe_substTypeAt c ts a h
  | .and p q, h | .or p q, h => ⟨Pred.typeArgsSafe_substTypeAt c ts p h.1, Pred.typeArgsSafe_substTypeAt c ts q h.2⟩
  | .not p, h => Pred.typeArgsSafe_substTypeAt c ts p h

/-! ## 値の置換による保存 -/

section Bind
variable {ν : ObservationEnv} {S S' : List SortSlot}

theorem Term.tvarArgsIn_bind (hν : ν.SortPreserving S S') :
    (σs : List SortSlot) → (xs : List (Option Term)) → Term.TVarArgsIn S σs xs →
      Term.TVarArgsIn S' σs (bindSlots ν xs)
  | .tvar k :: σs, x :: xs, h => by
      obtain ⟨⟨t, rfl, ht⟩, hr⟩ := h
      obtain ⟨u, hu, hs⟩ := Term.slotIn_bind hν ht (by simp)
      have hb : slotBind ν (some t) = some u := hu
      show Term.TVarArgsIn S' (.tvar k :: σs) (slotBind ν (some t) :: bindSlots ν xs)
      rw [hb]
      exact ⟨⟨u, rfl, hs⟩, Term.tvarArgsIn_bind hν σs xs hr⟩
  | .fixed _ :: σs, _ :: xs, h => Term.tvarArgsIn_bind hν σs xs h
  | .unobserved :: σs, _ :: xs, h => Term.tvarArgsIn_bind hν σs xs h
  | [], _, _ => trivial
  | σ :: _, [], _ => by cases σ <;> trivial

mutual
  /-- sort を保つ置換で、像が全て条件を満たすなら、置換した項は条件を満たす。 -/
  theorem Term.typeArgsSafe_bind (hν : ν.SortPreserving S S') (himg : ∀ i u, ν i = some u → u.TypeArgsSafe S') :
      (t : Term) → t.TypeArgsSafe S → ∀ u, termBind? ν t = some u → u.TypeArgsSafe S'
    | .var i, _, u, hu => himg i u hu
    | .listValue xs, h, u, hu => by cases hu; exact Term.typeArgsSafeSlots_bind hν himg xs h
    | .setValue xs, h, u, hu => by cases hu; exact Term.typeArgsSafeSlots_bind hν himg xs h
    | .dataValue _ xs, h, u, hu => by cases hu; exact Term.typeArgsSafeSlots_bind hν himg xs h
    | .mapValue ks vs, h, u, hu => by
        cases hu; exact ⟨Term.typeArgsSafeSlots_bind hν himg ks h.1, Term.typeArgsSafeSlots_bind hν himg vs h.2⟩
    | .field _ a, h, u, hu => by
        cases hu
        show Term.TypeArgsSafe S' ((termBind? ν a).getD (.integer 0))
        cases hb : termBind? ν a with
        | none => trivial
        | some v => exact Term.typeArgsSafe_bind hν himg a h v hb
    | .measure _ a, h, u, hu => by
        cases hu
        show Term.TypeArgsSafe S' ((termBind? ν a).getD (.integer 0))
        cases hb : termBind? ν a with
        | none => trivial
        | some v => exact Term.typeArgsSafe_bind hν himg a h v hb
    | .neg a, h, u, hu => by
        cases hu
        show Term.TypeArgsSafe S' ((termBind? ν a).getD (.integer 0))
        cases hb : termBind? ν a with
        | none => trivial
        | some v => exact Term.typeArgsSafe_bind hν himg a h v hb
    | .scale _ a, h, u, hu => by
        cases hu
        show Term.TypeArgsSafe S' ((termBind? ν a).getD (.integer 0))
        cases hb : termBind? ν a with
        | none => trivial
        | some v => exact Term.typeArgsSafe_bind hν himg a h v hb
    | .add a b, h, u, hu => by
        cases hu
        refine ⟨?_, ?_⟩
        · show Term.TypeArgsSafe S' ((termBind? ν a).getD (.integer 0))
          cases hb : termBind? ν a with
          | none => trivial
          | some v => exact Term.typeArgsSafe_bind hν himg a h.1 v hb
        · show Term.TypeArgsSafe S' ((termBind? ν b).getD (.integer 0))
          cases hb : termBind? ν b with
          | none => trivial
          | some v => exact Term.typeArgsSafe_bind hν himg b h.2 v hb
    | .app _ sig xs, h, u, hu => by
        cases hu
        exact ⟨Term.tvarArgsIn_bind hν sig.arguments xs h.1, Term.typeArgsSafeSlots_bind hν himg xs h.2⟩
    | .integer _, _, u, hu | .character _, _, u, hu | .float64 _, _, u, hu | .float32 _, _, u, hu
    | .decimal _ _, _, u, hu | .boolean _, _, u, hu | .unitValue, _, u, hu | .string _, _, u, hu
    | .bytesValue _, _, u, hu | .targetValue _ _, _, u, hu => by cases hu; trivial
  theorem Term.typeArgsSafeSlots_bind (hν : ν.SortPreserving S S') (himg : ∀ i u, ν i = some u → u.TypeArgsSafe S') :
      (xs : List (Option Term)) → Term.TypeArgsSafeSlots S xs → Term.TypeArgsSafeSlots S' (bindSlots ν xs)
    | [], _ => trivial
    | none :: xs, h => Term.typeArgsSafeSlots_bind hν himg xs h
    | some t :: xs, h => by
        show Term.TypeArgsSafeSlots S' (termBind? ν t :: bindSlots ν xs)
        cases hb : termBind? ν t with
        | none => exact Term.typeArgsSafeSlots_bind hν himg xs h.2
        | some u => exact ⟨Term.typeArgsSafe_bind hν himg t h.1 u hb, Term.typeArgsSafeSlots_bind hν himg xs h.2⟩
end

theorem Term.typeArgsSafe_termBind (hν : ν.SortPreserving S S') (himg : ∀ i u, ν i = some u → u.TypeArgsSafe S')
    {t : Term} (h : t.TypeArgsSafe S) : (termBind ν t).TypeArgsSafe S' := by
  show Term.TypeArgsSafe S' ((termBind? ν t).getD (.integer 0))
  cases hb : termBind? ν t with
  | none => trivial
  | some u => exact Term.typeArgsSafe_bind hν himg t h u hb

theorem Pred.typeArgsSafe_bind (hν : ν.SortPreserving S S') (himg : ∀ i u, ν i = some u → u.TypeArgsSafe S') :
    (p : Pred) → p.TypeArgsSafe S → (predBind ν p).TypeArgsSafe S'
  | .truth, _ | .falsity, _ => trivial
  | .eq _ _, h | .le _ _, h | .lt _ _, h | .compare _ _ _ _, h | .obsEq _ _ _, h =>
      ⟨Term.typeArgsSafe_termBind hν himg h.1, Term.typeArgsSafe_termBind hν himg h.2⟩
  | .floatClass _ _ _, h | .decimalRepresented _, h | .charactersIn _ _ _, h | .member _ _ _, h
  | .constructorIs _ _, h => Term.typeArgsSafe_termBind hν himg h
  | .and p q, h | .or p q, h => ⟨Pred.typeArgsSafe_bind hν himg p h.1, Pred.typeArgsSafe_bind hν himg q h.2⟩
  | .not p, h => Pred.typeArgsSafe_bind hν himg p h

end Bind

/-! ## 宣言の篩の照合 -/

/-- 宣言の篩の型変数の位置の条件（`LogicDef.declTVarArgsSafe?` の命題の版）。 -/
def LogicDef.DeclTypeArgsSafe (r : LogicDef) : Prop :=
  (∀ p ∈ r.argumentRefinements, p.TypeArgsSafe r.argTable) ∧ r.evalGuard.TypeArgsSafe r.argTable ∧
    r.resultRefinement.TypeArgsSafe r.resultTable

theorem LogicDef.declTVarArgsSafe?_iff (r : LogicDef) : r.declTVarArgsSafe? = true ↔ r.DeclTypeArgsSafe := by
  simp only [LogicDef.declTVarArgsSafe?, LogicDef.DeclTypeArgsSafe, Bool.and_eq_true, List.all_eq_true,
    Pred.tvarArgsSafe?_iff, and_assoc]

namespace Surface

/-- 構文の整形式（`LogicDefs.reflectWellFormedOk`）に通る表の全ての行は、宣言の篩の照合を満たす。 -/
theorem LogicDefs.declTypeArgsSafe_of_wellFormed {L : LogicDefs} (h : LogicDefs.reflectWellFormedOk L = true) :
    ∀ f r, (f, r) ∈ L → r.DeclTypeArgsSafe := by
  intro f r hm
  simp only [LogicDefs.reflectWellFormedOk, Bool.and_eq_true, List.all_eq_true] at h
  have hx := h.2 (f, r) hm
  exact (LogicDef.declTVarArgsSafe?_iff r).mp hx.1.1.1.1

/-- 実入口の表の検査（`Program.reflectTableOk`）に通るプログラムの定義の表の全ての行は、宣言の篩の照合を満たす。 -/
theorem Program.declTypeArgsSafe_of_tableOk {q : Check.Input} {p : Program}
    (h : p.reflectTableOk q = true) : ∀ f r, (f, r) ∈ p.reflectDefs q → r.DeclTypeArgsSafe :=
  LogicDefs.declTypeArgsSafe_of_wellFormed (Bool.and_eq_true_iff.mp h).2


/-! ## 生成する値と環境の安全の基本の補題

写しが積む局所と、`@reflect` の関数の呼出し（`call?`）・構成子の構成（`con?`）が作る値が `ReflectValue.Safe` であること。
前提は、実引数の値と局所の組が `Safe` であること（`call?` の成功や `ReflectValue.Fits` だけからは仮定しない）。
`call?` は各実引数の型が仮引数の型の具体化に等しいことを確かめるので、署名の引数の位置（具体化した仮引数の型の
`reflectSlot`）と実引数の `Safe` の位置が一致する。 -/

/-- `Safe` な値は写しの約束（`ReflectValue.Fits`）に合う。 -/
theorem ReflectValue.Safe.fits {S : List SortSlot} {x : ReflectValue} (h : ReflectValue.Safe S x) :
    ReflectValue.Fits x = true := by
  obtain ⟨t, a⟩ := x
  cases t with
  | none =>
    have ha : a.reflectSlot = .unobserved := h
    simp [ReflectValue.Fits, ha]
  | some t => simp [ReflectValue.Fits]

/-- 記号の適用は、署名の結果の位置に合う。 -/
theorem Term.slotIn_app_result {S : List SortSlot} {f : SymbolRef} {sig : SymbolSig} {xs : List (Option Term)} :
    (Term.app f sig xs).SlotIn S sig.result := by
  cases h : sig.result with
  | fixed s => exact h
  | tvar k => exact .inr ⟨f, sig, xs, rfl, h⟩
  | unobserved => trivial

/-- `Safe` な値の列の項の列は、値の型の位置の列について型変数の位置の条件を満たす。 -/
theorem ReflectValue.tvarArgsIn_of_safe {S : List SortSlot} :
    (ys : List ReflectValue) → (∀ y ∈ ys, ReflectValue.Safe S y) →
      Term.TVarArgsIn S (ys.map fun y => y.2.reflectSlot) (ys.map Prod.fst)
  | [], _ => trivial
  | (t, a) :: ys, h => by
      have ih := ReflectValue.tvarArgsIn_of_safe ys (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hy := h (t, a) (by simp)
      show Term.TVarArgsIn S (a.reflectSlot :: _) (t :: _)
      cases t with
      | none =>
        have ha : a.reflectSlot = .unobserved := hy
        rw [ha]; exact ih
      | some t =>
        have hs : t.SlotIn S a.reflectSlot := hy.2
        revert hs
        cases a.reflectSlot with
        | tvar k => intro hs; exact ⟨⟨t, rfl, hs⟩, ih⟩
        | fixed _ => intro _; exact ih
        | unobserved => intro _; exact ih

/-- `Safe` な値の列の項の列は、全ての子の適用で条件を満たす。 -/
theorem ReflectValue.typeArgsSafeSlots_of_safe {S : List SortSlot} :
    (ys : List ReflectValue) → (∀ y ∈ ys, ReflectValue.Safe S y) → Term.TypeArgsSafeSlots S (ys.map Prod.fst)
  | [], _ => trivial
  | (none, _) :: ys, h => ReflectValue.typeArgsSafeSlots_of_safe ys (fun y hy => h y (List.mem_cons_of_mem _ hy))
  | (some _, a) :: ys, h =>
      ⟨(h (some _, a) (by simp)).1, ReflectValue.typeArgsSafeSlots_of_safe ys (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- 引数を仮引数の順に並べた列の値は、元の列の値である。 -/
theorem reflectArgsInOrder_mem {α : Type} {n : Nat} {positions : List Nat} {args ys : List α}
    (h : reflectArgsInOrder n positions args = some ys) : ∀ y ∈ ys, y ∈ args := by
  unfold reflectArgsInOrder at h
  split at h
  · generalize List.range n = js at h
    induction js generalizing ys with
    | nil => simp at h; subst h; simp
    | cons j js ih =>
      simp only [List.mapM_cons] at h
      cases hj : (positions.idxOf? j).bind (args[·]?) with
      | none => simp [hj] at h
      | some b =>
        cases hjs : js.mapM (fun j => (positions.idxOf? j).bind (args[·]?)) with
        | none => simp [hj, hjs] at h
        | some bs =>
          simp [hj, hjs] at h
          subst h
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨i, _, hi⟩ := Option.bind_eq_some_iff.mp hj
            exact List.mem_iff_getElem?.mpr ⟨i, hi⟩
          · exact ih hjs y hy
  · cases h

/-- 局所を積むとき、積む組が `Safe` なら環境は `Safe` のままである（表は延ばさない。局所は既に写した項である）。 -/
theorem ReflectTermEnv.Safe.push {S : List SortSlot} {E : ReflectTermEnv} (hE : E.Safe S) {t : Option Term} {a : Ty}
    (h : ReflectValue.Safe S (t, a.erase)) : (E.push t a).Safe S := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hE x hx

theorem ReflectTermEnv.Safe.pushAll {S : List SortSlot} :
    (bs : List (Option Term × Ty)) → {E : ReflectTermEnv} → E.Safe S →
      (∀ b ∈ bs, ReflectValue.Safe S (b.1, b.2.erase)) → (E.pushAll bs).Safe S
  | [], _, hE, _ => hE
  | (t, a) :: bs, E, hE, h =>
      ReflectTermEnv.Safe.pushAll bs (E := E.push t a) (hE.push (h (t, a) (by simp)))
        (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- `@reflect` の関数の呼出しの値は、実引数の値が全て `Safe` なら `Safe` である。 -/
theorem ReflectTermEnv.call?_safe {S : List SortSlot} {E : ReflectTermEnv} {f : FunName} {ts : List Ty}
    {positions : List Nat} {xs : List ReflectValue} {v : ReflectValue}
    (hxs : ∀ x ∈ xs, ReflectValue.Safe S x) (h : E.call? f ts positions xs = some v) : ReflectValue.Safe S v := by
  unfold ReflectTermEnv.call? at h
  cases hs : E.sigOf f with
  | none => simp [hs] at h
  | some sig =>
    simp only [hs, Option.bind_some] at h
    split at h
    · cases ho : reflectArgsInOrder sig.params.length positions xs with
      | none => simp [ho] at h
      | some ordered =>
        cases hw : sig.params.mapM fun (a : Ty) => a.erase.inst (ts.map Ty.erase) with
        | none => simp [ho, hw] at h
        | some want =>
          cases hr : (sig.ret.erase.inst (ts.map Ty.erase)) with
          | none => simp [ho, hw, hr] at h
          | some res =>
            simp only [ho, hw, hr, Option.bind_some] at h
            split at h
            · next hc =>
              cases h
              have hsafe : ∀ y ∈ ordered, ReflectValue.Safe S y := fun y hy => hxs y (reflectArgsInOrder_mem ho y hy)
              have heq : ordered.map Prod.snd = want := by
                have := (Bool.and_eq_true_iff.mp hc).1
                simpa using this
              have hargs : want.map ErasedTy.reflectSlot = ordered.map fun y => y.2.reflectSlot := by
                rw [← heq, List.map_map]; rfl
              refine ⟨⟨?_, ReflectValue.typeArgsSafeSlots_of_safe ordered hsafe⟩, Term.slotIn_app_result⟩
              show Term.TVarArgsIn S (want.map ErasedTy.reflectSlot) (ordered.map Prod.fst)
              rw [hargs]
              exact ReflectValue.tvarArgsIn_of_safe ordered hsafe
            · cases h
    · cases h


/-- 構成子の構成の値は、欄の値が全て `Safe` なら `Safe` である。 -/
theorem ReflectTermEnv.con?_safe {S : List SortSlot} {E : ReflectTermEnv} {c : ConName} {ts : List Ty}
    {xs : List ReflectValue} {v : ReflectValue}
    (hxs : ∀ x ∈ xs, ReflectValue.Safe S x) (h : E.con? c ts xs = some v) : ReflectValue.Safe S v := by
  unfold ReflectTermEnv.con? at h
  cases hc : E.conOf c with
  | none => simp [hc] at h
  | some dnf =>
    obtain ⟨d, n, fields⟩ := dnf
    simp only [hc, Option.bind_some] at h
    split at h
    · cases hw : fields.mapM fun (a : Ty) => a.erase.inst (ts.map Ty.erase) with
      | none => simp [hw] at h
      | some want =>
        simp only [hw, Option.bind_some] at h
        split at h
        · cases h
          exact ⟨ReflectValue.typeArgsSafeSlots_of_safe xs hxs, rfl⟩
        · cases h
    · cases h

end Surface

/-- 行の引数の表は、写しの環境の引数の表（`ReflectTermEnv.paramTable`）と同じである。 -/
theorem LogicDef.argTable_eq_paramTable (r : LogicDef) : r.argTable = Surface.ReflectTermEnv.paramTable r.params := rfl

/-- 照合を満たす行の具体化した篩は、具体化した表に合う環境で、代入から作った割当の下の元の篩と同じ意味を持つ。 -/
theorem LogicDef.instDecl_interpret {r : LogicDef} (h : r.DeclTypeArgsSafe) {c : Nat} {ts : List ErasedTy}
    {ι : SymbolModel} {η : ObservationEnvModel} :
    ((hη : η.WellSorted ι (r.instArgTable c ts)) →
      (∀ p ∈ r.argumentRefinements, (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η) ∧
      (r.instEvalGuard c ts).interpret ι η = r.evalGuard.interpret (ι.substTypeAt c ts) η) ∧
    ((hη : η.WellSorted ι (r.instResultTable c ts)) →
      (r.instResultRefinement c ts).interpret ι η = r.resultRefinement.interpret (ι.substTypeAt c ts) η) :=
  ⟨fun hη => ⟨fun p hp => Pred.interpret_substTypeAt_of_safe hη (h.1 p hp), Pred.interpret_substTypeAt_of_safe hη h.2.1⟩,
   fun hη => Pred.interpret_substTypeAt_of_safe hη h.2.2⟩

/-- 照合を満たす行の具体化した篩は、具体化した表の下で照合を満たす（具体化を重ねられる）。 -/
theorem LogicDef.instDecl_typeArgsSafe {r : LogicDef} (h : r.DeclTypeArgsSafe) (c : Nat) (ts : List ErasedTy) :
    (∀ p ∈ r.instArgumentRefinements c ts, p.TypeArgsSafe (r.instArgTable c ts)) ∧
      (r.instEvalGuard c ts).TypeArgsSafe (r.instArgTable c ts) ∧
      (r.instResultRefinement c ts).TypeArgsSafe (r.instResultTable c ts) := by
  refine ⟨?_, Pred.typeArgsSafe_substTypeAt c ts _ h.2.1, Pred.typeArgsSafe_substTypeAt c ts _ h.2.2⟩
  intro p hp
  simp only [LogicDef.instArgumentRefinements, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact Pred.typeArgsSafe_substTypeAt c ts q (h.1 q hq)

end Benitoite.Release.Refinement
