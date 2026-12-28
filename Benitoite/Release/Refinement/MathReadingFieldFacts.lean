import Benitoite.Release.Refinement.MathReadingPatternFacts

/-!
# 欄の事実

`match` の腕の検査（`Check.checkArmsAt`）は、選択肢が一つの腕の本体に、束縛した変数と照合する値の経路の値を結ぶ
欄の事実（`fieldFacts`）を足す。ここでは、写しの照合の条件が真で、束縛を置いた環境の変数の値が検査の文脈の型の
sort を持てば、欄の事実が真であることを示す（`fieldFacts_true`）。

- `Pattern.reflectMatch?_length`: 写しの束縛の数は、核のパターンの束縛の数である。
- `Pattern.routeOK_all`: 構成子と記録の経路（`BinderPath`）の束縛の値は、照合する値を経路で射影した値である。
- `Pattern.listLink`: リストの要素と残りの束縛の値は、要素と残りを取り出す項の解釈である。
- `fieldRelation_interpret_of_eq`: 欄の関係（`fieldRelation`）は、解釈の等しい二つの項について真である。
-/

namespace Benitoite.Release.Refinement.Surface

/-- 子の束縛の列を連結した列の長さは、子のパターンの束縛の数の和である。 -/
theorem flatten_length_bindersList {α : Type} : (Ls : List (List α)) → (pc : List Pat) →
    Ls.length = pc.length → (∀ (k : Nat) (l : List α) (p : Pat), Ls[k]? = some l → pc[k]? = some p → l.length = p.binders) →
    Ls.flatten.length = Pat.bindersList pc
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | l :: Ls, p :: pc, h, hk => by
      simp only [List.flatten_cons, List.length_append, Pat.bindersList]
      rw [hk 0 l p rfl rfl, flatten_length_bindersList Ls pc (by simpa using h)
        (fun k l' p' h1 h2 => hk (k + 1) l' p' (by simpa using h1) (by simpa using h2))]

/-- 構成子の欄の列の写しの分解: 束縛は欄ごとの束縛の列の連結で、欄ごとに `_` なら空、ほかは欄の項での子の写しである。 -/
theorem Pattern.reflectMatchFields?_decomp {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv}
    {st : Term} {d : DataName} {c : ConName} :
    (start : Nat) → (fs : List Ty) → (ps : List Pattern) → {pr : Pred} → {bs : List (Option Term × Ty)} →
    Pattern.reflectMatchFields? B st d c start fs ps = some (pr, bs) →
    ∃ Ls : List (List (Option Term × Ty)), bs = Ls.flatten ∧ Ls.length = ps.length ∧
      ∀ k q, ps[k]? = some q → ∃ F b, fs[k]? = some F ∧ Ls[k]? = some b ∧
        ((q = .wild ∧ b = []) ∨ ∃ t pk, reflectFieldTerm? d c (start + k) F (some st) = some t ∧
          q.reflectMatch? B t F = some (pk, b) ∧ (pr.interpret ι η = true → pk.interpret ι η = true))
  | _, [], [], pr, bs, h => by
      rw [Pattern.reflectMatchFields?] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨[], rfl, rfl, fun k q hq => by simp at hq⟩
  | _, [], _ :: _, _, _, h => by simp [Pattern.reflectMatchFields?] at h
  | _, _ :: _, [], _, _, h => by simp [Pattern.reflectMatchFields?] at h
  | k, F :: fs, q :: qs, pr, bs, h => by
      unfold Pattern.reflectMatchFields? at h
      obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨Ls, rfl, hlen, hLs⟩ := Pattern.reflectMatchFields?_decomp (k + 1) fs qs h2
      refine ⟨b1 :: Ls, rfl, by simp [hlen], ?_⟩
      intro j q' hq'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq' ⊢
        subst hq'
        refine ⟨F, b1, rfl, rfl, ?_⟩
        first
          | (split at h1
             · simp only [Option.some.injEq, Prod.mk.injEq] at h1
               exact .inl ⟨rfl, h1.2.symm⟩
             · obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.mp h1
               exact .inr ⟨t, p1, by simpa using ht, hq, fun hp => (reflectAnd_interpret hp).1⟩)
          | (obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.mp h1
             exact .inr ⟨t, p1, by simpa using ht, hq, fun hp => (reflectAnd_interpret hp).1⟩)
      | succ j =>
        simp only [List.getElem?_cons_succ] at hq' ⊢
        obtain ⟨F', b', hF', hb', hcase⟩ := hLs j q' hq'
        refine ⟨F', b', hF', hb', ?_⟩
        rcases hcase with h | ⟨t, pk, ht, hq, hpk⟩
        · exact .inl h
        · exact .inr ⟨t, pk, by rw [show k + (j + 1) = k + 1 + j by omega]; exact ht, hq,
            fun hp => hpk (reflectAnd_interpret hp).2⟩

/-- リストの要素の列の写しの分解（`Pattern.reflectMatchFields?_decomp` のリストの要素の版）。 -/
theorem Pattern.reflectMatchElems?_decomp {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv}
    {e : Ty} {atK : Nat → Option (Option Term)} :
    (start : Nat) → (ps : List Pattern) → {pr : Pred} → {bs : List (Option Term × Ty)} →
    Pattern.reflectMatchElems? B e atK start ps = some (pr, bs) →
    ∃ Ls : List (List (Option Term × Ty)), bs = Ls.flatten ∧ Ls.length = ps.length ∧
      ∀ k q, ps[k]? = some q → ∃ b, Ls[k]? = some b ∧
        ((q = .wild ∧ b = []) ∨ ∃ t pk, atK (start + k) = some t ∧
          q.reflectMatch? B t e = some (pk, b) ∧ (pr.interpret ι η = true → pk.interpret ι η = true))
  | _, [], pr, bs, h => by
      rw [Pattern.reflectMatchElems?] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨[], rfl, rfl, fun k q hq => by simp at hq⟩
  | k, q :: qs, pr, bs, h => by
      unfold Pattern.reflectMatchElems? at h
      obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨Ls, rfl, hlen, hLs⟩ := Pattern.reflectMatchElems?_decomp (k + 1) qs h2
      refine ⟨b1 :: Ls, rfl, by simp [hlen], ?_⟩
      intro j q' hq'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq' ⊢
        subst hq'
        refine ⟨b1, rfl, ?_⟩
        first
          | (split at h1
             · simp only [Option.some.injEq, Prod.mk.injEq] at h1
               exact .inl ⟨rfl, h1.2.symm⟩
             · obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.mp h1
               exact .inr ⟨t, p1, by simpa using ht, hq, fun hp => (reflectAnd_interpret hp).1⟩)
          | (obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.mp h1
             exact .inr ⟨t, p1, by simpa using ht, hq, fun hp => (reflectAnd_interpret hp).1⟩)
      | succ j =>
        simp only [List.getElem?_cons_succ] at hq' ⊢
        obtain ⟨b', hb', hcase⟩ := hLs j q' hq'
        refine ⟨b', hb', ?_⟩
        rcases hcase with h | ⟨t, pk, ht, hq, hpk⟩
        · exact .inl h
        · exact .inr ⟨t, pk, by rw [show k + (j + 1) = k + 1 + j by omega]; exact ht, hq,
            fun hp => hpk (reflectAnd_interpret hp).2⟩

/-- 整列した組の列から位置で引いた束縛: 書いた欄の位置 `i` では、その組の束縛である。 -/
theorem record_find_written {β : Type} {rbs L : List (Nat × List β)} {positions : List Nat}
    (hkeys : rbs.map Prod.fst = positions) (hnd : positions.Nodup) (hperm : L.Perm rbs)
    {k i : Nat} {b : List β} (hk : rbs[k]? = some (i, b)) :
    (((L.find? fun y => y.1 == i).map (·.2)).getD []) = b := by
  have hndL : (L.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr (hkeys ▸ hnd)
  have hmemL : (i, b) ∈ L := hperm.mem_iff.mpr (List.mem_of_getElem? hk)
  rw [find?_key_of_mem hndL hmemL]
  rfl

/-- 書かなかった欄の位置では、整列した組の列から引いた束縛は空である。 -/
theorem record_find_unwritten {β : Type} {rbs L : List (Nat × List β)} {positions : List Nat}
    (hkeys : rbs.map Prod.fst = positions) (hperm : L.Perm rbs) {i : Nat} (hi : i ∉ positions) :
    (((L.find? fun y => y.1 == i).map (·.2)).getD []) = [] := by
  have hnone : (L.find? fun y => y.1 == i) = none := by
    apply find?_key_none
    intro y hy he
    have hy' : y ∈ rbs := hperm.mem_iff.mp hy
    exact hi (he ▸ hkeys ▸ List.mem_map_of_mem hy')
  rw [hnone]
  rfl

/-- 書いた欄の位置 `positions[k]` の組は `rbs[k]` である。 -/
theorem record_key_at {β : Type} {rbs : List (Nat × β)} {positions : List Nat}
    (hkeys : rbs.map Prod.fst = positions) {k : Nat} (hk : k < positions.length) :
    rbs[k]? = some (positions[k], (rbs[k]'(by have := congrArg List.length hkeys; simp at this; omega)).2) := by
  have hkr : k < rbs.length := by have := congrArg List.length hkeys; simp at this; omega
  have hfst : rbs[k].1 = positions[k] := by
    have := congrArg (·[k]?) hkeys
    simp [hkr, hk] at this
    exact this
  simp [hkr, ← hfst]

/-- パターンの写しの束縛の数は、パターンの核の束縛の数に等しい。 -/
theorem Pattern.reflectMatch?_length {B : ReflectBodyEnv} :
    (pat : Pattern) → ∀ (s : Option Term) (a : Ty) (m : Pred) (bs : List (Option Term × Ty)),
    pat.reflectMatch? B s a = some (m, bs) → bs.length = pat.toCore.binders
  | .wild, s, a, m, bs, h => by
      simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; rfl
  | .var, s, a, m, bs, h => by
      simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; rfl
  | .unit, s, a, m, bs, h | .integer _, s, a, m, bs, h | .negInt _, s, a, m, bs, h
  | .boolean _, s, a, m, bs, h | .character _, s, a, m, bs, h | .string _, s, a, m, bs, h => by
      simp only [Pattern.reflectMatch?] at h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; rfl
  | .range lo hi, s, a, m, bs, h => by
      simp only [Pattern.reflectMatch?] at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> (try simp only [Option.some.injEq, Prod.mk.injEq] at h) <;>
        (try (obtain ⟨_, rfl⟩ := h; rfl)) <;> cases h
  | .con x c ps, s, a, m, bs, h => by
      rw [Pattern.reflectMatch?] at h
      obtain ⟨st, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨d, fs⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p0, bs0⟩, hrf, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      obtain ⟨Ls, rfl, hlen, hLs⟩ := Pattern.reflectMatchFields?_decomp (ι := SymbolModel.empty) (η := fun _ => none) 0 fs ps hrf
      rw [Pattern.toCore_con]
      refine flatten_length_bindersList Ls (ps.map Pattern.toCore) (by simp [hlen]) ?_
      intro k l p hl hp
      rw [List.getElem?_map] at hp
      cases hq : ps[k]? with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        subst hp
        obtain ⟨F, b, _, hb, hcase⟩ := hLs k q hq
        rw [hl] at hb; cases hb
        rcases hcase with ⟨rfl, rfl⟩ | ⟨t, pk, _, hqm, _⟩
        · rfl
        · exact Pattern.reflectMatch?_length q t F pk l hqm
  | .record c n positions ps, s, a, m, bs, h => by
      obtain ⟨st, d, fs, p, rbs, _, _, _, hpos, hrec, hbs⟩ := Pattern.reflectMatch?_record_bindings h
      obtain ⟨hkeys, _, hspec⟩ := Pattern.reflectMatchRecord?_spec positions ps hrec
      have hperm := List.mergeSort_perm rbs (fun x y => decide (x.1 ≤ y.1))
      generalize rbs.mergeSort (fun x y => decide (x.1 ≤ y.1)) = L at hbs hperm
      rw [hbs, Pattern.toCore_record, List.flatMap_def]
      simp only [Pat.binders]
      have hrl : (recordFields n positions (ps.map Pattern.toCore) .wild).length = n := by
        simp [recordFields_length]
      refine flatten_length_bindersList _ _ (by simp [hrl]) ?_
      intro i l pc hl hpc
      have hi : i < n := by have := (List.getElem?_eq_some_iff.mp hpc).1; omega
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hl
      subst hl
      by_cases hmem : i ∈ positions
      · obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hmem
        have hw := hpos.toCore_written hk
        have hrk := record_key_at hkeys hk
        rw [hki] at hw hrk
        rw [record_find_written hkeys hpos.2.2.1 hperm hrk]
        obtain ⟨q, F, t, pk, hq, _, hqm⟩ := hspec k i _ hrk
        rw [hq, hpc] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        exact Pattern.reflectMatch?_length q t F pk _ hqm
      · rw [record_find_unwritten hkeys hperm hmem]
        have hw := RecordPatPositionsOk.toCore_unwritten (ps := ps) hi hmem
        rw [hpc] at hw
        cases hw
        rfl
  | .list before rest after, s, a, m, bs, h => by
      rw [Pattern.reflectMatch?] at h
      obtain ⟨s0, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        obtain ⟨L1, rfl, hl1, hL1⟩ := Pattern.reflectMatchElems?_decomp (ι := SymbolModel.empty) (η := fun _ => none) 0 before h1
        obtain ⟨L2, rfl, hl2, hL2⟩ := Pattern.reflectMatchElems?_decomp (ι := SymbolModel.empty) (η := fun _ => none) 0 after h2
        rw [Pattern.toCore_list]
        simp only [Pat.binders, List.length_append]
        have hb : L1.flatten.length = Pat.bindersList (before.map Pattern.toCore) := by
          refine flatten_length_bindersList L1 _ (by simp [hl1]) ?_
          intro k l p hl hp
          rw [List.getElem?_map] at hp
          cases hq : before[k]? with
          | none => rw [hq] at hp; cases hp
          | some q =>
            rw [hq] at hp
            simp only [Option.map_some, Option.some.injEq] at hp
            subst hp
            obtain ⟨b, hb, hcase⟩ := hL1 k q hq
            rw [hl] at hb; cases hb
            rcases hcase with ⟨rfl, rfl⟩ | ⟨t, pk, _, hqm, _⟩
            · rfl
            · exact Pattern.reflectMatch?_length q t _ pk l hqm
        have ha : L2.flatten.length = Pat.bindersList (after.map Pattern.toCore) := by
          refine flatten_length_bindersList L2 _ (by simp [hl2]) ?_
          intro k l p hl hp
          rw [List.getElem?_map] at hp
          cases hq : after[k]? with
          | none => rw [hq] at hp; cases hp
          | some q =>
            rw [hq] at hp
            simp only [Option.map_some, Option.some.injEq] at hp
            subst hp
            obtain ⟨b, hb, hcase⟩ := hL2 k q hq
            rw [hl] at hb; cases hb
            rcases hcase with ⟨rfl, rfl⟩ | ⟨t, pk, _, hqm, _⟩
            · rfl
            · exact Pattern.reflectMatch?_length q t _ pk l hqm
        rw [hb, ha]
        congr 1
        rcases rest with _ | _ | _ <;> rfl
      · cases h
termination_by pat => sizeOf pat
decreasing_by
  all_goals
    simp_wf
    first
      | (have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹ps[_]? = some _›); omega)
      | (have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹before[_]? = some _›); omega)
      | (have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹after[_]? = some _›); omega)
      | omega

/-! ## 欄の経路の値 -/

/-- 経路の欄の結果の sort: 最後の欄の結果が `s`、途中の欄の結果は data。 -/
def RouteSorts : List FieldRef → «Sort» → Prop
  | [], _ => True
  | [r], s => r.result = s
  | r :: r' :: rs, s => r.result = .data ∧ RouteSorts (r' :: rs) s

/-- 経路の項が sort を持てば、途中の欄の結果は data、最後の欄の結果はその sort で、受け手は data の sort を持つ。 -/
theorem routeSorts_of_shape {Γ : Ctx} (s : «Sort») : (rs : List FieldRef) → (r : FieldRef) → (u : Term) →
    (routeTerm u (r :: rs)).Shape Γ s → RouteSorts (r :: rs) s ∧ u.Shape Γ .data
  | [], r, u, h => by
      simp only [routeTerm, Term.Shape] at h
      exact ⟨h.2.symm, h.1⟩
  | r' :: rs, r, u, h => by
      have ih := routeSorts_of_shape s rs r' (.field r u) h
      simp only [Term.Shape] at ih
      exact ⟨⟨ih.2.2.symm, ih.1⟩, ih.2.1⟩

theorem Ty.sort?_of_strip_data {d : DataName} {us : List Ty} : (t : Ty) →
    t.stripTopRefinements = .data d us → t.sort? = some .data := by
  intro t h
  cases t <;> try (simp [Ty.stripTopRefinements] at h; done)
  · rfl
  · rename_i a p
    simp only [Ty.stripTopRefinements] at h
    simpa only [Ty.sort?] using Ty.sort?_of_strip_data a h

theorem Observation.projectField_congr {r r' : FieldRef} (hc : r.constructor = r'.constructor)
    (hp : r.position = r'.position) (hr : r.result = r'.result) (o : Observation) :
    o.projectField r = o.projectField r' := by
  cases o <;> simp [Observation.projectField, hc, hp, hr]

theorem Observation.projectField_sort (r : FieldRef) (o : Observation) : (o.projectField r).sort = r.result := by
  cases o <;> simp only [Observation.projectField, Observation.default_sort]
  rename_i c xs
  split
  · split
    · rename_i x _
      split <;> simp_all [Observation.default_sort]
    · simp [Observation.default_sort]
  · simp [Observation.default_sort]

/-- data の sort の値で構成子の判定が真なら、その構成子の値である。 -/
theorem constructorIs_data_value {ι : SymbolModel} {η : ObservationEnvModel} {st : Term} {c : ConName}
    {o : Observation} (hst : st.interpret ι η = some o) (hs : o.sort = .data)
    (hc : (Pred.constructorIs st c).interpret ι η = true) : ∃ xs, o = .dataValue c xs := by
  cases o <;> simp only [Observation.sort, reduceCtorEq] at hs
  rename_i c' xs
  simp only [Pred.interpret, Pred.atomValue, observeAs, hst, Observation.sort, ↓reduceIte,
    decide_eq_true_eq] at hc
  subst hc
  exact ⟨xs, rfl⟩

theorem bindersList_take_add_le : (ps : List Pat) → (j : Nat) → (p : Pat) → ps[j]? = some p →
    Pat.bindersList (ps.take j) + p.binders ≤ Pat.bindersList ps
  | [], _, _, h => by simp at h
  | q :: ps, 0, p, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [Pat.bindersList]
  | q :: ps, j + 1, p, h => by
      have := bindersList_take_add_le ps j p (by simpa using h)
      simp only [List.take_succ_cons, Pat.bindersList]
      omega

theorem BinderPath.lt_binders {p : Pat} {i : Nat} {rs : List FieldRef} (h : BinderPath p i rs) : i < p.binders := by
  induction h with
  | var => simp [Pat.binders]
  | con hj _ _ _ ih =>
      have := bindersList_take_add_le _ _ _ hj
      simp only [Pat.binders]
      omega

/-- 連結した列の位置: 前の子の束縛の数の和だけ進んだ位置は、その子の束縛の列の位置である。 -/
theorem flatten_getElem?_offset {α : Type} : (Ls : List (List α)) → (pc : List Pat) →
    (∀ (k : Nat) (l : List α) (p : Pat), Ls[k]? = some l → pc[k]? = some p → l.length = p.binders) →
    (j : Nat) → (l : List α) → (p : Pat) → Ls[j]? = some l → pc[j]? = some p → (i : Nat) →
    Ls.flatten[Pat.bindersList (pc.take j) + i]? = l[i]? ∨ l.length ≤ i
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp at h
  | l0 :: Ls, p0 :: pc, hk, 0, l, p, h1, h2, i => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      by_cases hi : i < l0.length
      · left
        simp only [List.take_zero, Pat.bindersList, Nat.zero_add, List.flatten_cons]
        rw [List.getElem?_append_left hi]
      · right; omega
  | l0 :: Ls, p0 :: pc, hk, j + 1, l, p, h1, h2, i => by
      have hl0 := hk 0 l0 p0 rfl rfl
      rcases flatten_getElem?_offset Ls pc (fun k l' p' e1 e2 => hk (k + 1) l' p' (by simpa using e1)
          (by simpa using e2)) j l p (by simpa using h1) (by simpa using h2) i with h | h
      · left
        simp only [List.take_succ_cons, Pat.bindersList, List.flatten_cons]
        rw [List.getElem?_append_right (by omega), ← h]
        congr 1
        omega
      · exact .inr h

theorem Pattern.toCore_eq_var {q : Pattern} (h : q.toCore = .var) : q = .var := by
  cases q <;> simp_all [Pattern.toCore]
  all_goals (rename_i lo hi; cases lo <;> cases hi <;> simp_all [Pattern.toCore])

/-- 最後の欄: 束縛の値が経路の最後の欄の結果の sort を持てば、構成子の値の欄の射影は束縛の値である。 -/
theorem fieldTerm_last {ι : SymbolModel} {η : ObservationEnvModel} {d : DataName} {c : ConName} {j : Nat}
    {F : Ty} {st : Term} {t : Option Term} {xs : List (Option Observation)} {r : FieldRef}
    (hst : st.interpret ι η = some (.dataValue c xs)) (hc : r.constructor = c) (hp : r.position = j)
    (ht : reflectFieldTerm? d c j F (some st) = some t) {y : Observation}
    (hy : t.bind (Term.interpret ι η) = some y) (hys : y.sort = r.result) :
    some ((Observation.dataValue c xs).projectField r) = t.bind (Term.interpret ι η) := by
  simp only [reflectFieldTerm?, Option.bind_some] at ht
  unfold reflectFieldValue? at ht
  revert ht
  cases hsl : F.erase.reflectSlot with
  | fixed so =>
    intro ht; cases ht
    simp only [Option.bind_some, Term.interpret, interpretPath_eq_projectPath, hst, projectPath,
      Option.some.injEq] at hy ⊢
    have hso : so = r.result := by
      rw [← hys, ← hy, Observation.projectField_sort]
    rw [Observation.projectField_congr (r' := ⟨d, c, j, so⟩) hc hp hso.symm]
  | unobserved =>
    intro ht; cases ht
    simp only [Option.bind_some, fieldProjTerm_interpret hst] at hy ⊢
    rw [hy]
    cases hx : xs[j]? with
    | none => rw [hx] at hy; cases hy
    | some x =>
      rw [hx] at hy
      simp only [Option.join_some] at hy
      subst hy
      simp [Observation.projectField, hc, hp, hx, hys]
  | tvar _ => intro ht; cases ht

/-- 途中の欄: 欄の型が data なら、欄の項の解釈は構成子の値の欄の射影である。 -/
theorem fieldTerm_data {ι : SymbolModel} {η : ObservationEnvModel} {d : DataName} {c : ConName} {j : Nat}
    {F : Ty} {st : Term} {t : Option Term} {xs : List (Option Observation)} {r : FieldRef} {d' : DataName}
    {us : List Ty} (hst : st.interpret ι η = some (.dataValue c xs)) (hc : r.constructor = c)
    (hp : r.position = j) (hr : r.result = .data) (ht : reflectFieldTerm? d c j F (some st) = some t)
    (hF : F.stripTopRefinements = .data d' us) :
    ∃ t', t = some t' ∧ t'.interpret ι η = some ((Observation.dataValue c xs).projectField r) := by
  have hsl : F.erase.reflectSlot = .fixed .data := by
    rw [ErasedTy.reflectSlot_erase, Ty.reflectSlot_fixed_iff]
    exact Ty.sort?_of_strip_data F hF
  simp only [reflectFieldTerm?, Option.bind_some, reflectFieldValue?, hsl, Option.some.injEq] at ht
  subst ht
  refine ⟨_, rfl, ?_⟩
  simp only [Term.interpret, interpretPath_eq_projectPath, hst, projectPath]
  rw [Observation.projectField_congr (r := r) (r' := ⟨d, c, j, .data⟩) hc hp hr]

/-- 核が構成子のパターンの写しが成り立てば、照合する値の項があり、型は篩を外すと data の型である。 -/
theorem Pattern.reflectMatch?_con_data {B : ReflectBodyEnv} {q : Pattern} {c : ConName} {ps : List Pat}
    {t : Option Term} {F : Ty} {r : Pred × List (Option Term × Ty)} (hq : q.toCore = .con c ps)
    (h : q.reflectMatch? B t F = some r) :
    ∃ t' d us, t = some t' ∧ F.stripTopRefinements = .data d us := by
  cases q <;> simp [Pattern.toCore] at hq
  · rename_i x c' ps'
    rw [Pattern.reflectMatch?] at h
    obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨d, fs⟩, hfs, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us, _, hstrip, _⟩ := ReflectBodyEnv.conFields?_some hfs
    exact ⟨st, d, us, hst, hstrip⟩
  · rename_i c' n positions ps'
    rw [Pattern.reflectMatch?] at h
    obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨d, fs⟩, hfs, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us, _, hstrip, _⟩ := ReflectBodyEnv.conFields?_some hfs
    exact ⟨st, d, us, hst, hstrip⟩

/-- 経路の言明: 照合の条件が真で、照合する値が data の観測で、核のパターンの束縛位置 `i` への欄の経路が
`r :: rs` で、途中の欄の結果が data で最後の欄の結果 `s` が束縛の値の sort なら、照合する値に経路を当てた値は、
写しの束縛 `i` の値である。 -/
def Pattern.RouteOK (B : ReflectBodyEnv) (ι : SymbolModel) (η : ObservationEnvModel) (p : Pattern) : Prop :=
  ∀ (a : Ty) (st : Term) (m : Pred) (bs : List (Option Term × Ty)) (i : Nat) (r : FieldRef)
    (rs : List FieldRef) (s : «Sort»),
    p.reflectMatch? B (some st) a = some (m, bs) → m.interpret ι η = true →
    (∃ o, st.interpret ι η = some o ∧ o.sort = .data) →
    BinderPath p.toCore i (r :: rs) → RouteSorts (r :: rs) s →
    (∀ b, bs[i]? = some b → ∃ y, b.1.bind (Term.interpret ι η) = some y ∧ y.sort = s) →
    ∃ b, bs[i]? = some b ∧ projectPath (r :: rs) (st.interpret ι η) = b.1.bind (Term.interpret ι η)

/-- 一つの欄を通る経路: 欄の子のパターンの言明から、その欄から始まる経路の値を得る。 -/
theorem Pattern.routeField {B : ReflectBodyEnv} {ι : SymbolModel} {η : ObservationEnvModel} {q : Pattern}
    {d : DataName} {c : ConName} {j : Nat} {F : Ty} {st : Term} {t : Option Term} {pk : Pred}
    {b : List (Option Term × Ty)} {xs : List (Option Observation)} {i' : Nat} {r : FieldRef}
    {rs : List FieldRef} {s : «Sort»}
    (ih : q.RouteOK B ι η) (hst : st.interpret ι η = some (.dataValue c xs)) (hc : r.constructor = c)
    (hp : r.position = j) (ht : reflectFieldTerm? d c j F (some st) = some t)
    (hq : q.reflectMatch? B t F = some (pk, b)) (hpk : pk.interpret ι η = true)
    (hbp : BinderPath q.toCore i' rs) (hrs : RouteSorts (r :: rs) s)
    (hval : ∀ x, b[i']? = some x → ∃ y, x.1.bind (Term.interpret ι η) = some y ∧ y.sort = s) :
    ∃ x, b[i']? = some x ∧ projectPath (r :: rs) (some (.dataValue c xs)) = x.1.bind (Term.interpret ι η) := by
  cases rs with
  | nil =>
    generalize hP : q.toCore = P at hbp
    cases hbp
    have hqv := Pattern.toCore_eq_var hP
    subst hqv
    simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨_, rfl⟩ := hq
    obtain ⟨y, hy, hys⟩ := hval (t, F) rfl
    refine ⟨(t, F), rfl, ?_⟩
    simp only [RouteSorts] at hrs
    simp only [projectPath]
    exact fieldTerm_last hst hc hp ht hy (hys.trans hrs.symm)
  | cons r' rs =>
    have hcon : ∃ c' ps', q.toCore = .con c' ps' := by
      generalize hP : q.toCore = P at hbp
      cases hbp
      exact ⟨_, _, rfl⟩
    obtain ⟨c', ps', hP⟩ := hcon
    obtain ⟨t', d', us, rfl, hF⟩ := Pattern.reflectMatch?_con_data hP hq
    obtain ⟨hrd, hrs'⟩ := hrs
    obtain ⟨t'', ht'', hti⟩ := fieldTerm_data hst hc hp hrd ht hF
    simp only [Option.some.injEq] at ht''
    subst ht''
    obtain ⟨x, hx, he⟩ := ih F t' pk b i' r' rs s hq hpk
      ⟨_, hti, by rw [Observation.projectField_sort, hrd]⟩ hbp hrs' hval
    exact ⟨x, hx, by rw [← he, hti]; rfl⟩

/-- 構成子の欄の列の写しの、欄ごとの束縛の数。 -/
theorem fields_lengths {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term}
    {d : DataName} {c : ConName} {fs : List Ty} {ps : List Pattern} {pr : Pred}
    {Ls : List (List (Option Term × Ty))}
    (hLs : ∀ k q, ps[k]? = some q → ∃ F b, fs[k]? = some F ∧ Ls[k]? = some b ∧
        ((q = .wild ∧ b = []) ∨ ∃ t pk, reflectFieldTerm? d c (0 + k) F (some st) = some t ∧
          q.reflectMatch? B t F = some (pk, b) ∧ (pr.interpret ι η = true → pk.interpret ι η = true))) :
    ∀ (k : Nat) (l : List (Option Term × Ty)) (p : Pat), Ls[k]? = some l →
      (ps.map Pattern.toCore)[k]? = some p → l.length = p.binders := by
  intro k l p hl hp
  rw [List.getElem?_map] at hp
  cases hq : ps[k]? with
  | none => rw [hq] at hp; cases hp
  | some q =>
    rw [hq] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    obtain ⟨F, b, _, hb, hcase⟩ := hLs k q hq
    rw [hl] at hb; cases hb
    rcases hcase with ⟨rfl, rfl⟩ | ⟨t, pk, _, hqm, _⟩
    · rfl
    · exact Pattern.reflectMatch?_length q t F pk l hqm

/-- record のパターンの写しの、宣言の欄ごとの束縛の数。 -/
theorem record_lengths {B : ReflectBodyEnv} {n : Nat} {positions : List Nat} {ps : List Pattern}
    {fs : List Ty} {rbs L : List (Nat × List (Option Term × Ty))}
    (hpos : RecordPatPositionsOk n positions ps.length) (hkeys : rbs.map Prod.fst = positions)
    (hperm : L.Perm rbs)
    (hspec : ∀ (k i : Nat) (b : List (Option Term × Ty)), rbs[k]? = some (i, b) →
      ∃ q F t pk, ps[k]? = some q ∧ fs[i]? = some F ∧ q.reflectMatch? B t F = some (pk, b)) :
    ∀ (i : Nat) (l : List (Option Term × Ty)) (pc : Pat),
      ((List.range n).map fun i => (((L.find? fun y => y.1 == i).map (·.2)).getD []))[i]? = some l →
      (recordFields n positions (ps.map Pattern.toCore) .wild)[i]? = some pc → l.length = pc.binders := by
  intro i l pc hl hpc
  have hi : i < n := by
    have := (List.getElem?_eq_some_iff.mp hpc).1
    simpa [recordFields_length] using this
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hl
  subst hl
  by_cases hmem : i ∈ positions
  · obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hmem
    have hw := hpos.toCore_written hk
    have hrk := record_key_at hkeys hk
    rw [hki] at hw hrk
    rw [record_find_written hkeys hpos.2.2.1 hperm hrk]
    obtain ⟨q, F, t, pk, hq, _, hqm⟩ := hspec k i _ hrk
    rw [hq, hpc] at hw
    simp only [Option.map_some, Option.some.injEq] at hw
    subst hw
    exact Pattern.reflectMatch?_length q t F pk _ hqm
  · rw [record_find_unwritten hkeys hperm hmem]
    have hw := RecordPatPositionsOk.toCore_unwritten (ps := ps) hi hmem
    rw [hpc] at hw
    cases hw
    rfl

/-- 構成子のパターンの経路の言明（子の言明を帰納法の仮定に取る形）。 -/
theorem Pattern.routeOK_con {B : ReflectBodyEnv} {ι : SymbolModel} {η : ObservationEnvModel}
    (x : Option DataName) (c : ConName) (ps : List Pattern) (ih : ∀ p ∈ ps, p.RouteOK B ι η) :
    (Pattern.con x c ps).RouteOK B ι η := by
  intro a st m bs i r rs s hr hm hdata hbp hrs hval
  rw [Pattern.reflectMatch?, Option.bind_some] at hr
  obtain ⟨⟨d, fs⟩, _, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨p0, bs0⟩, hrf, hr⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hci, hp0⟩ := reflectAnd_interpret hm
  obtain ⟨o, ho, hos⟩ := hdata
  obtain ⟨xs, rfl⟩ := constructorIs_data_value ho hos hci
  obtain ⟨Ls, rfl, _, hLs⟩ := Pattern.reflectMatchFields?_decomp (ι := ι) (η := η) 0 fs ps hrf
  rw [Pattern.toCore_con] at hbp
  cases hbp with
  | @con _ _ j p0' i' _ _ hj hcr hpr hsub =>
    have hj' := hj
    rw [List.getElem?_map] at hj
    cases hq : ps[j]? with
    | none => rw [hq] at hj; cases hj
    | some q =>
      rw [hq] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      subst hj
      obtain ⟨F, b, _, hb, hcase⟩ := hLs j q hq
      rcases hcase with ⟨rfl, _⟩ | ⟨t, pk, ht, hqm, hpk⟩
      · cases hsub
      · rw [Nat.zero_add] at ht
        have hoff : Ls.flatten[Pat.bindersList ((ps.map Pattern.toCore).take j) + i']? = b[i']? := by
          rcases flatten_getElem?_offset Ls (ps.map Pattern.toCore) (fields_lengths hLs) j b q.toCore hb hj' i'
            with h | h
          · exact h
          · have := Pattern.reflectMatch?_length q t F pk b hqm
            have := BinderPath.lt_binders hsub
            omega
        obtain ⟨y, hy, he⟩ := Pattern.routeField (ih q (List.mem_of_getElem? hq)) ho hcr hpr ht hqm (hpk hp0)
          hsub hrs (fun x hx => hval x (by rw [hoff]; exact hx))
        exact ⟨y, by rw [hoff]; exact hy, by rw [ho]; exact he⟩

/-- record のパターンの経路の言明（子の言明を帰納法の仮定に取る形）。 -/
theorem Pattern.routeOK_record {B : ReflectBodyEnv} {ι : SymbolModel} {η : ObservationEnvModel}
    (c : ConName) (n : Nat) (positions : List Nat) (ps : List Pattern) (ih : ∀ p ∈ ps, p.RouteOK B ι η) :
    (Pattern.record c n positions ps).RouteOK B ι η := by
  intro a st m bs i r rs s hr hm hdata hbp hrs hval
  have hr0 := hr
  rw [Pattern.reflectMatch?, Option.bind_some] at hr
  obtain ⟨⟨d', fs⟩, hfs, hr2⟩ := Option.bind_eq_some_iff.mp hr
  try dsimp only at hr2
  split at hr2
  · obtain ⟨⟨p, rbs⟩, hrec, he⟩ := Option.map_eq_some_iff.mp hr2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨st', d'', fs', p', rbs', hst', hfs', _, hpos, hrec', hbs⟩ := Pattern.reflectMatch?_record_bindings hr0
    cases hst'
    rw [hfs] at hfs'
    simp only [Option.some.injEq, Prod.mk.injEq] at hfs'
    obtain ⟨rfl, rfl⟩ := hfs'
    rw [hrec] at hrec'
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec'
    obtain ⟨rfl, rfl⟩ := hrec'
    obtain ⟨hci, hp⟩ := reflectAnd_interpret hm
    obtain ⟨o, ho, hos⟩ := hdata
    obtain ⟨xs, rfl⟩ := constructorIs_data_value ho hos hci
    obtain ⟨hkeys, _, hspec⟩ := Pattern.reflectMatchRecord?_spec positions ps hrec
    have hkids := Pattern.reflectMatchRecord?_meaningSpec (ι := ι) (η := η) positions ps hrec hp
    have hperm := List.mergeSort_perm rbs (fun x y => decide (x.1 ≤ y.1))
    generalize rbs.mergeSort (fun x y => decide (x.1 ≤ y.1)) = L at hbs hperm
    rw [Pattern.toCore_record] at hbp
    cases hbp with
    | @con _ _ j p0 i' _ _ hj hcr hpr hsub =>
      have hjn : j < n := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simpa [recordFields_length] using this
      by_cases hmem : j ∈ positions
      · obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hmem
        have hw := hpos.toCore_written hk
        have hrk := record_key_at hkeys hk
        rw [hkj] at hw hrk
        obtain ⟨b, hrk⟩ : ∃ b, rbs[k]? = some (j, b) := ⟨_, hrk⟩
        obtain ⟨q, F, hq, hF, hcase⟩ := hkids k j _ hrk
        rw [hq, hj] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        rcases hcase with ⟨rfl, _⟩ | ⟨t, pk, ht, hqm, hpk⟩
        · cases hsub
        · have hG : ((List.range n).map fun i => (((L.find? fun y => y.1 == i).map (·.2)).getD []))[j]? =
              some b := by
            simp only [List.getElem?_map, List.getElem?_range hjn, Option.map_some]
            rw [record_find_written hkeys hpos.2.2.1 hperm hrk]
          have hoff : bs[Pat.bindersList ((recordFields n positions (ps.map Pattern.toCore) .wild).take j) + i']? =
              b[i']? := by
            rw [hbs, List.flatMap_def]
            rcases flatten_getElem?_offset _ _ (record_lengths hpos hkeys hperm hspec) j _ q.toCore hG hj i'
              with h | h
            · exact h
            · have := Pattern.reflectMatch?_length q t F pk _ hqm
              have := BinderPath.lt_binders hsub
              omega
          obtain ⟨y, hy, he⟩ := Pattern.routeField (ih q (List.mem_of_getElem? hq)) ho hcr hpr ht hqm hpk
            hsub hrs (fun x hx => hval x (by rw [hoff]; exact hx))
          exact ⟨y, by rw [hoff]; exact hy, by rw [ho]; exact he⟩
      · have hw := RecordPatPositionsOk.toCore_unwritten (ps := ps) hjn hmem
        rw [hj] at hw
        cases hw
        cases hsub
  · cases hr2

/-- 経路の言明は、全てのパターンで成り立つ（核が構成子でないパターンは欄の経路を持たない）。 -/
theorem Pattern.routeOK_all {B : ReflectBodyEnv} {ι : SymbolModel} {η : ObservationEnvModel} :
    (pat : Pattern) → pat.RouteOK B ι η
  | .con x c ps => Pattern.routeOK_con x c ps fun p _ => Pattern.routeOK_all p
  | .record c n positions ps => Pattern.routeOK_record c n positions ps fun p _ => Pattern.routeOK_all p
  | .wild | .var | .unit | .integer _ | .negInt _ | .boolean _ | .character _ | .string _ | .range _ _
  | .list _ _ _ => by
      intro a st m bs i r rs s _ _ _ hbp
      revert hbp
      generalize hP : Pattern.toCore _ = P
      intro hbp
      cases hbp with
      | con => simp [Pattern.toCore] at hP
termination_by pat => sizeOf pat
decreasing_by
  all_goals
    simp_wf
    have := List.sizeOf_lt_of_mem ‹_ ∈ ps›
    omega

/-! ## リストの要素と残りの経路 -/

theorem Observation.alignTo_sort_of {s : «Sort»} {x : Option Observation} {y : Observation}
    (h : Observation.alignTo (some s) x = some y) : y.sort = s := by
  obtain ⟨o, ho, hs⟩ := Observation.alignTo_some_exists s x
  rw [h] at ho
  cases ho
  exact hs

theorem Observation.alignTo_of_sort {s : «Sort»} {y : Observation} (h : y.sort = s) :
    Observation.alignTo (some s) (some y) = some y := by
  simp [Observation.alignTo, h]

theorem Term.interpret_listAtUnobservedTerm (ι : SymbolModel) (η : ObservationEnvModel) (l i : Term) :
    (listAtUnobservedTerm l i).interpret ι η =
      LogicBuiltin.evalListAt
        [Observation.alignTo (some .list) (l.interpret ι η), Observation.alignTo (some .integer) (i.interpret ι η)] := by
  simp [listAtUnobservedTerm, listAtUnobservedSig, Term.interpret, symArgs, SymbolModel.applyRef, SortSlot.resolve,
    SortSlot.viewSort, Observation.alignTo]

/-- 要素の値の項: 束縛の値が `s` の sort を持てば、同じ受け手と同じ位置の値で読む `listAt` の項（結果の sort `s`）の
解釈は、束縛の値である。 -/
theorem elemValue_eq {ι : SymbolModel} {η ηB : ObservationEnvModel} {e : Ty} {st k k' : Term}
    {rd ed : Option (DataName × ErasedTyList)} {t : Option Term} {s : «Sort»} {n0 : Nat}
    (hn0 : ηB n0 = st.interpret ι η) (hk : k'.interpret ι ηB = k.interpret ι η)
    (ht : reflectElemValue? e st k rd = some t) {y : Observation}
    (hy : t.bind (Term.interpret ι η) = some y) (hys : y.sort = s) :
    (listAtTerm s (.var n0) k' ed).interpret ι ηB = t.bind (Term.interpret ι η) := by
  unfold reflectElemValue? at ht
  revert ht
  cases hsl : e.erase.reflectSlot with
  | fixed so =>
    intro ht; cases ht
    simp only [Option.bind_some] at hy ⊢
    rw [Term.interpret_listAtTerm] at hy ⊢
    have hso : so = s := by rw [← hys]; exact (Observation.alignTo_sort_of hy).symm
    subst hso
    rw [Term.interpret_listAtTerm]
    simp only [Term.interpret, hn0, hk]
  | unobserved =>
    intro ht; cases ht
    simp only [Option.bind_some] at hy ⊢
    rw [Term.interpret_listAtUnobservedTerm] at hy ⊢
    rw [Term.interpret_listAtTerm]
    simp only [Term.interpret, hn0, hk]
    rw [hy, Observation.alignTo_of_sort hys]
  | tvar _ => intro ht; cases ht

theorem Pattern.toCore_eq_list {p : Pattern} {before : List Pat} {rest : Option ListRest} {after : List Pat}
    (h : p.toCore = .list before rest after) :
    ∃ before' after', p = .list before' rest after' ∧ before = before'.map Pattern.toCore ∧
      after = after'.map Pattern.toCore := by
  cases p <;> simp [Pattern.toCore] at h
  · rename_i b r a
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨b, a, rfl, Pattern.toCoreList_eq_map b, Pattern.toCoreList_eq_map a⟩

/-- リストの要素の列の写しの、要素ごとの束縛の数。 -/
theorem elems_lengths {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {e : Ty}
    {atK : Nat → Option (Option Term)} {ps : List Pattern} {pr : Pred} {Ls : List (List (Option Term × Ty))}
    (hLs : ∀ k q, ps[k]? = some q → ∃ b, Ls[k]? = some b ∧
        ((q = .wild ∧ b = []) ∨ ∃ t pk, atK (0 + k) = some t ∧
          q.reflectMatch? B t e = some (pk, b) ∧ (pr.interpret ι η = true → pk.interpret ι η = true))) :
    ∀ (k : Nat) (l : List (Option Term × Ty)) (p : Pat), Ls[k]? = some l →
      (ps.map Pattern.toCore)[k]? = some p → l.length = p.binders := by
  intro k l p hl hp
  rw [List.getElem?_map] at hp
  cases hq : ps[k]? with
  | none => rw [hq] at hp; cases hp
  | some q =>
    rw [hq] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    obtain ⟨b, hb, hcase⟩ := hLs k q hq
    rw [hl] at hb; cases hb
    rcases hcase with ⟨rfl, rfl⟩ | ⟨t, pk, _, hqm, _⟩
    · rfl
    · exact Pattern.reflectMatch?_length q t e pk l hqm

/-- 変数の要素の束縛: 要素の列の写しで、位置 `i` の子が変数なら、連結した束縛の列の、前の子の束縛の数の和の位置は、
その要素の項の束縛である。 -/
theorem elems_var_at {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {e : Ty}
    {atK : Nat → Option (Option Term)} {ps : List Pattern} {pr : Pred} {Ls : List (List (Option Term × Ty))}
    (hLs : ∀ k q, ps[k]? = some q → ∃ b, Ls[k]? = some b ∧
        ((q = .wild ∧ b = []) ∨ ∃ t pk, atK (0 + k) = some t ∧
          q.reflectMatch? B t e = some (pk, b) ∧ (pr.interpret ι η = true → pk.interpret ι η = true)))
    {i : Nat} (hi : (ps.map Pattern.toCore)[i]? = some .var) :
    ∃ t, atK i = some t ∧ Ls.flatten[Pat.bindersList ((ps.map Pattern.toCore).take i)]? = some (t, e) := by
  have hi' := hi
  rw [List.getElem?_map] at hi
  cases hq : ps[i]? with
  | none => rw [hq] at hi; cases hi
  | some q =>
    rw [hq] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    have hqv := Pattern.toCore_eq_var hi
    subst hqv
    obtain ⟨b, hb, hcase⟩ := hLs i .var hq
    rcases hcase with ⟨h, _⟩ | ⟨t, pk, ht, hqm, _⟩
    · cases h
    · simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at hqm
      obtain ⟨_, rfl⟩ := hqm
      refine ⟨t, by simpa using ht, ?_⟩
      rcases flatten_getElem?_offset Ls _ (elems_lengths hLs) i _ _ hb hi' 0 with h | h
      · simpa using h
      · simp at h

theorem getElem?_append3_left {α : Type} {A R C : List α} {i : Nat} (h : i < A.length) :
    (A ++ R ++ C)[i]? = A[i]? := by
  rw [List.append_assoc, List.getElem?_append_left h]

theorem getElem?_append3_right {α : Type} {A R C : List α} {i k : Nat} (h : i = A.length + R.length + k) :
    (A ++ R ++ C)[i]? = C[k]? := by
  rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
  congr 1
  simp only [List.length_append]
  omega

theorem getElem?_append3_mid {α : Type} {A R C : List α} {i k : Nat} (hk : k < R.length) (h : i = A.length + k) :
    (A ++ R ++ C)[i]? = R[k]? := by
  subst h
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- リストのパターンの束縛と、要素・残りの経路: リストの核のパターンで、束縛位置 `raw` が要素か残りのつながり
（`ListLinkKind.Valid`）を持てば、その位置の写しの束縛の値は、照合する値（環境の位置 `n0` に置く）の要素か残りを
取り出す項の解釈である（要素は束縛の値が `s` の sort を持つとき）。 -/
theorem Pattern.listLink {B : ReflectBodyEnv} {ι : SymbolModel} {η ηB : ObservationEnvModel} {n0 : Nat}
    {p : Pattern} {a : Ty} {st : Term} {m : Pred} {bs : List (Option Term × Ty)} {before : List Pat}
    {rest : Option ListRest} {after : List Pat} {kind : ListLinkKind} {raw : Nat} {s : «Sort»}
    {ed : Option (DataName × ErasedTyList)}
    (hp : p.toCore = .list before rest after) (hr : p.reflectMatch? B (some st) a = some (m, bs))
    (hk : kind.Valid before rest after raw) (hn0 : ηB n0 = st.interpret ι η)
    (hval : ∀ b, bs[raw]? = some b → ∃ y, b.1.bind (Term.interpret ι η) = some y ∧ y.sort = s) :
    ∃ b, bs[raw]? = some b ∧ (match kind with
      | .element idx => (listAtTerm s (.var n0) (listIndexTerm (.var n0) idx) ed).interpret ι ηB
      | .rest bf af => (listSliceTerm (.var n0) (.integer (Int.ofNat bf))
          (.add (.measure .listLength (.var n0)) (.neg (.integer (Int.ofNat af))))).interpret ι ηB) =
      b.1.bind (Term.interpret ι η) := by
  obtain ⟨before', after', rfl, rfl, rfl⟩ := Pattern.toCore_eq_list hp
  have htot := Pattern.reflectMatch?_length _ _ _ _ _ hr
  rw [Pattern.reflectMatch?, Option.bind_some] at hr
  split at hr
  · next e hstrip =>
    obtain ⟨⟨p1, b1⟩, h1, hr2⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨p2, b2⟩, h2, hr3⟩ := Option.map_eq_some_iff.mp hr2
    simp only [Prod.mk.injEq] at hr3
    obtain ⟨-, hbs⟩ := hr3
    obtain ⟨L1, rfl, hl1, hL1⟩ := Pattern.reflectMatchElems?_decomp (ι := ι) (η := η) 0 before' h1
    obtain ⟨L2, rfl, hl2, hL2⟩ := Pattern.reflectMatchElems?_decomp (ι := ι) (η := η) 0 after' h2
    have hlen1 : L1.flatten.length = Pat.bindersList (before'.map Pattern.toCore) :=
      flatten_length_bindersList L1 _ (by simp [hl1])
        (elems_lengths (atK := fun k => reflectElemValue? e st (.integer k) _) hL1)
    have hlen2 : L2.flatten.length = Pat.bindersList (after'.map Pattern.toCore) :=
      flatten_length_bindersList L2 _ (by simp [hl2])
        (elems_lengths (atK := fun j => reflectElemValue? e st
          (.add (.measure .listLength st) (.integer ((j : Int) - after'.length))) _) hL2)
    rw [← hbs, List.length_append, List.length_append, hlen1, hlen2, Pattern.toCore_list] at htot
    simp only [Pat.binders] at htot
    cases kind with
    | element idx =>
      cases idx with
      | front i =>
        obtain ⟨hvar, rfl⟩ := hk
        obtain ⟨t, ht, hat⟩ := elems_var_at (atK := fun k => reflectElemValue? e st (.integer k) _) hL1 hvar
        have hb : bs[Pat.bindersList ((before'.map Pattern.toCore).take i)]? = some (t, e) := by
          rw [← hbs, getElem?_append3_left (List.getElem?_eq_some_iff.mp hat).1, hat]
        refine ⟨(t, e), hb, ?_⟩
        obtain ⟨y, hy, hys⟩ := hval _ hb
        exact elemValue_eq hn0 rfl ht hy hys
      | back k =>
        obtain ⟨j, rfl, hvar, rfl⟩ := hk
        obtain ⟨t, ht, hat⟩ := elems_var_at
          (atK := fun j => reflectElemValue? e st (.add (.measure .listLength st) (.integer ((j : Int) - after'.length))) _)
          hL2 hvar
        have hjm : j < after'.length := by
          have := (List.getElem?_eq_some_iff.mp hvar).1
          simpa using this
        have hb : bs[Pat.bindersList (before'.map Pattern.toCore) + (rest.map ListRest.binders).getD 0 +
            Pat.bindersList ((after'.map Pattern.toCore).take j)]? = some (t, e) := by
          rw [← hbs, getElem?_append3_right (k := Pat.bindersList ((after'.map Pattern.toCore).take j)) (by rw [hlen1]; omega), hat]
        refine ⟨(t, e), hb, ?_⟩
        obtain ⟨y, hy, hys⟩ := hval _ hb
        refine elemValue_eq hn0 ?_ ht hy hys
        simp only [listIndexTerm, Term.interpret, hn0, Observation.integerD, List.length_map]
        congr 2
        simp only [Int.ofNat_eq_natCast]
        omega
    | rest bf af =>
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hk
      simp only at hbs
      have hb : bs[Pat.bindersList (before'.map Pattern.toCore)]? =
          some (some (listSliceTerm st (.integer ↑before'.length)
            (.add (.measure .listLength st) (.integer (-(after'.length : Int))))), Ty.list e) := by
        rw [← hbs, getElem?_append3_mid (k := 0) (by simp) (by rw [hlen1]; rfl)]
        rfl
      refine ⟨_, hb, ?_⟩
      simp only [Option.bind_some, List.length_map]
      rw [Term.interpret_listSliceTerm, Term.interpret_listSliceTerm]
      simp only [Term.interpret, hn0, Observation.integerD]
      congr 4
  · cases hr

theorem observeAs_congr' {ι : SymbolModel} {η : ObservationEnvModel} {s : «Sort»} {a b : Term}
    (h : a.interpret ι η = b.interpret ι η) : observeAs ι η s a = observeAs ι η s b := by
  simp only [observeAs, h]

theorem predicateIff_interpret_of_eq {ι : SymbolModel} {η : ObservationEnvModel} {p q : Pred}
    (h : p.interpret ι η = q.interpret ι η) : (predicateIff p q).interpret ι η = true := by
  cases hp : p.interpret ι η <;> simp [predicateIff, Pred.interpret, hp, ← h]

theorem fieldRelation_interpret_of_eq {ι : SymbolModel} {η : ObservationEnvModel} {s : «Sort»}
    {cs : List ConName} {m : Option Measure} {a b : Term} (h : a.interpret ι η = b.interpret ι η) :
    (fieldRelation s cs m a b).interpret ι η = true := by
  have ho := fun s => observeAs_congr' (s := s) h
  have hsort := fun s => observeAs_sort (ι := ι) η s b
  have hmz : ∀ s m, observeAs ι η s (.measure m a) = observeAs ι η s (.measure m b) :=
    fun s m => observeAs_congr' (by simp only [Term.interpret, h])
  cases m with
  | some m => simp [fieldRelation, Pred.interpret, Pred.atomValue, integerAs, hmz]
  | none =>
    cases s with
    | integer => simp [fieldRelation, Pred.interpret, Pred.atomValue, integerAs, ho]
    | float64 =>
      simp only [fieldRelation, floatFieldRelation, List.foldr_cons, List.foldr_nil, Pred.interpret,
        Bool.and_eq_true]
      refine ⟨?_, predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_,
        predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_, rfl⟩
      all_goals simp only [Pred.interpret, Pred.atomValue, ho]
      have hf := hsort .float64
      generalize observeAs ι η .float64 b = o at hf ⊢
      cases o <;> simp only [Observation.sort, reduceCtorEq] at hf
      simp only [Observation.compare, ieeeClass, Bool.and_self]
      simpa using ieee_eq_or_nan _ _ _
    | float32 =>
      simp only [fieldRelation, floatFieldRelation, List.foldr_cons, List.foldr_nil, Pred.interpret,
        Bool.and_eq_true]
      refine ⟨?_, predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_,
        predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_, predicateIff_interpret_of_eq ?_, rfl⟩
      all_goals simp only [Pred.interpret, Pred.atomValue, ho]
      have hf := hsort .float32
      generalize observeAs ι η .float32 b = o at hf ⊢
      cases o <;> simp only [Observation.sort, reduceCtorEq] at hf
      simp only [Observation.compare, ieeeClass, Bool.and_self]
      simpa using ieee_eq_or_nan _ _ _
    | character | string | decimal | boolean | unit =>
      simp [fieldRelation, Pred.interpret, Pred.atomValue, integerAs, ho, hmz,
        Observation.scalar_eq_refl, hsort]
    | list => simp [fieldRelation, Pred.interpret, Pred.atomValue, integerAs, ho, hmz,
        Observation.structEq_refl]
    | bytes | map | set => simp [fieldRelation, Pred.interpret, Pred.atomValue, integerAs, hmz]
    | data =>
      simp only [fieldRelation, Pred.interpret, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · induction cs with
        | nil => rfl
        | cons c cs ih =>
          simp only [constructorFieldRelation, List.foldr_cons, Pred.interpret, Bool.and_eq_true] at ih ⊢
          refine ⟨predicateIff_interpret_of_eq ?_, ih⟩
          simp [Pred.interpret, Pred.atomValue, ho]
      · simp [Pred.atomValue, dataSeeG, dataViewG_eq_interpret, h, Observation.structEq_refl]
    | target k => rfl

/-! ## 欄の事実 -/

theorem receiverTerm_var_zero (n : Nat) : receiverTerm n (.var 0) = .var n := by
  simp [receiverTerm, termBind, termBind?]

theorem routeTerm_interpret {ι : SymbolModel} {η : ObservationEnvModel} :
    (rs : List FieldRef) → (t : Term) → (routeTerm t rs).interpret ι η = projectPath rs (t.interpret ι η)
  | [], t => rfl
  | r :: rs, t => by
      rw [routeTerm, routeTerm_interpret rs (.field r t)]
      simp only [Term.interpret, interpretPath_eq_projectPath, projectPath]

theorem bindArgs_slot (η : ObservationEnvModel) (os : List (Option Observation)) {i : Nat}
    (hi : i < os.length) : η.bindArgs os (os.length - 1 - i) = (os[i]?).join := by
  simp only [ObservationEnvModel.bindArgs, show os.length - 1 - i < os.length by omega, ↓reduceIte]
  rw [List.getElem?_reverse (by omega)]
  congr 2
  omega

theorem bindArgs_outer (η : ObservationEnvModel) (os : List (Option Observation)) (i : Nat) :
    η.bindArgs os (os.length + i) = η i := by
  simp [ObservationEnvModel.bindArgs, show ¬ (os.length + i < os.length) by omega]

/-- 欄の事実（`fieldFacts`）は、腕の束縛を置いた環境で真である: 選択肢の照合の写しが成り立ち条件が真で、環境の
位置 0 が照合する値の項の解釈で、束縛を置いた環境の変数の値が、検査の文脈でのその変数の型の sort を持てば、
欄の事実の各述語は真である。束縛の値は、照合する値の経路（構成子の欄、リストの要素と残り）の値と等しい。 -/
theorem fieldFacts_true {B : ReflectBodyEnv} {ι : SymbolModel} {η ηA : ObservationEnvModel} {Γ' : Ctx}
    {alts : List Alternative} {a : Ty} {st : Term} {c : Pred} {bs : List (Option Term × Ty)}
    {links : List FieldLink}
    (hvalid : LinksValid (Alternative.toCoreList alts) bs.length links)
    (hslots : ∀ alt ∈ alts, alt.slots = List.range alt.pat.binders)
    (hsorted : ∀ p ∈ fieldFacts bs.length (some (.var 0)) links, p.Sorted Γ' none)
    (h : reflectAlternatives? B (some st) a alts = some (c, bs)) (hc : c.interpret ι η = true)
    (hroot : ηA 0 = st.interpret ι η)
    (hsort : ∀ i s, (Term.var i).Shape Γ' s →
      ∃ y, ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)) i = some y ∧ y.sort = s) :
    ∀ p ∈ fieldFacts bs.length (some (.var 0)) links,
      p.interpret ι (ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η))) = true := by
  intro p hp
  have hsl := hsorted p hp
  simp only [fieldFacts] at hp
  obtain ⟨link, hl, rfl⟩ := List.mem_map.mp hp
  have hv := hvalid link hl
  have hlen : (bs.map fun b => b.1.bind (Term.interpret ι η)).length = bs.length := List.length_map _
  have hn : ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)) bs.length = st.interpret ι η := by
    have := bindArgs_outer ηA (bs.map fun b => b.1.bind (Term.interpret ι η)) 0
    rw [hlen, Nat.add_zero] at this
    rw [this, hroot]
  have hslotv : ∀ (i : Nat) (b : Option Term × Ty), bs[i]? = some b →
      ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)) (bs.length - 1 - i) =
        b.1.bind (Term.interpret ι η) := by
    intro i b hb
    have hi : i < bs.length := (List.getElem?_eq_some_iff.mp hb).1
    have := bindArgs_slot ηA (bs.map fun b => b.1.bind (Term.interpret ι η)) (i := i) (by rw [hlen]; exact hi)
    rw [hlen] at this
    rw [this, List.getElem?_map, hb]
    rfl
  -- 選択肢は一つで、位置の列は恒等である。
  have hone : ∀ alt', Alternative.toCoreList alts = [alt'] →
      ∃ salt, alts = [salt] ∧ salt.toCore = alt' ∧ salt.slots = List.range salt.pat.binders := by
    intro alt' ha
    simp only [Alternative.toCoreList, List.map_eq_singleton_iff] at ha
    obtain ⟨salt, rfl, hs⟩ := ha
    exact ⟨salt, rfl, hs, hslots salt (by simp)⟩
  unfold FieldLink.Valid at hv
  cases hk : link.listKind with
  | none =>
    rw [hk] at hv
    obtain ⟨alt', halts, _, _, hraw, hbp, hne, hrel⟩ := hv
    obtain ⟨salt, rfl, rfl, hsl'⟩ := hone alt' halts
    simp only [Alternative.toCore] at hraw hbp
    rw [hsl', List.getElem?_range (by have := (List.getElem?_eq_some_iff.mp hraw).1; simpa using this),
      Option.some.injEq] at hraw
    rw [← hraw] at hbp
    simp only [reflectAlternatives?] at h
    simp only [FieldLink.predicate, hk, receiverTerm_var_zero] at hsl ⊢
    obtain ⟨ha, hb⟩ := fieldRelation_sorted hrel hsl
    cases hroute : link.route with
    | nil => exact absurd hroute hne
    | cons r rs =>
      rw [hroute] at hb hbp
      obtain ⟨hrs, hd⟩ := routeSorts_of_shape _ rs r _ hb.2
      obtain ⟨yd, hyd, hyds⟩ := hsort _ _ hd
      rw [hn] at hyd
      obtain ⟨b, hbi, he⟩ := Pattern.routeOK_all salt.pat a st c bs link.slot r rs link.sort h hc
        ⟨yd, hyd, hyds⟩ hbp hrs (fun b hb => by
          obtain ⟨y, hy, hys⟩ := hsort _ _ ha.2
          exact ⟨y, by rw [← hslotv _ _ hb]; exact hy, hys⟩)
      apply fieldRelation_interpret_of_eq
      rw [routeTerm_interpret]
      simp only [Term.interpret, hn, hslotv _ _ hbi, he]
  | some kind =>
    rw [hk] at hv
    obtain ⟨alt', before, rest, after, halts, hpat, _, hraw, hkind, hrel⟩ := hv
    obtain ⟨salt, rfl, rfl, hsl'⟩ := hone alt' halts
    simp only [Alternative.toCore] at hraw hpat
    rw [hsl', List.getElem?_range (by have := (List.getElem?_eq_some_iff.mp hraw).1; simpa using this),
      Option.some.injEq] at hraw
    rw [← hraw] at hkind
    simp only [reflectAlternatives?] at h
    cases kind with
    | element idx =>
      simp only [FieldLink.predicate, hk, receiverTerm_var_zero] at hsl ⊢
      obtain ⟨ha, _⟩ := fieldRelation_sorted hrel.1 hsl
      obtain ⟨b, hbi, he⟩ := Pattern.listLink (ηB := ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (s := link.sort) (ed := link.elementData) hpat h hkind hn (fun b hb => by
          obtain ⟨y, hy, hys⟩ := hsort _ _ ha.2
          exact ⟨y, by rw [← hslotv _ _ hb]; exact hy, hys⟩)
      apply fieldRelation_interpret_of_eq
      simp only [Term.interpret] at he ⊢
      rw [he, hslotv _ _ hbi]
    | rest bf af =>
      simp only [FieldLink.predicate, hk, receiverTerm_var_zero] at hsl ⊢
      obtain ⟨_, ha, _⟩ := hsl
      obtain ⟨b, hbi, he⟩ := Pattern.listLink (ηB := ηA.bindArgs (bs.map fun b => b.1.bind (Term.interpret ι η)))
        (s := .list) (ed := none) hpat h hkind hn (fun b hb => by
          obtain ⟨y, hy, hys⟩ := hsort _ _ ha.2
          exact ⟨y, by rw [← hslotv _ _ hb]; exact hy, hys⟩)
      simp only at he
      simp only [Pred.interpret, Pred.atomValue, reduceCtorEq, ↓reduceIte, observeAs, he]
      simp only [Term.interpret, hslotv _ _ hbi, Observation.structEq_refl]

end Benitoite.Release.Refinement.Surface
