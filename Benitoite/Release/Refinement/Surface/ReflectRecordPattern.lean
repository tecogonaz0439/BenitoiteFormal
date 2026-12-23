import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.FieldPlacement

/-! # record のパターンの写しと型付けの束縛の対応

record のパターン `.record c n positions ps` を、型付けは核の構成子のパターン `.con c (recordFields n positions …)`
（宣言の順に並べ、書かなかった欄を `_` で補う）として検査し、子の束縛型を宣言の順に連結する。本体の写し
（`Pattern.reflectMatch?`）は書いた欄を書いた順に写し、位置と束縛の組の列を位置で整列して連結する。

ここでは、写しの成功から得る位置の条件（`Pattern.reflectMatch?_record_positions`。重複しない、子と同じ数、範囲の中）
の下で、次を示す。

- 写しが返す組の位置の列は、入力の位置の列に等しい（`Pattern.reflectMatchRecord?_spec`）。
- 位置で整列して束縛を連結した列は、宣言の順に欄の位置を引いて連結した列に等しい（`Pattern.reflectMatch?_record_bindings`）。
- 子のパターンごとに型付けと写しの束縛の sort の位置が一致すれば、record のパターンでも一致する
  （`Pattern.reflectBindSlots_record`）。書かなかった欄は `_` で、どちらの側でも束縛を作らない。

子の対応は、子の型付けの欄の型（宣言の欄を型付けの型引数で具体化した型）と、写しの欄の型（写しの環境の欄を写しの
型引数で具体化した型）で前提に取る。二つの欄の型の関係（同じ構成子の宣言の同じ欄であること）は、ここでは扱わない。
-/

namespace Benitoite.Release.Refinement.Surface

/-! ## 鍵の列の補題 -/

/-- 鍵が重複しない列で、要素の鍵を引けばその要素が返る。 -/
theorem find?_key_of_mem {β : Type} :
    {L : List (Nat × β)} → (L.map Prod.fst).Nodup → {x : Nat × β} → x ∈ L →
      L.find? (fun y => y.1 == x.1) = some x
  | [], _, _, hx => by simp at hx
  | y :: L, hn, x, hx => by
      obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have hne : (y.1 == x.1) = false := by
          have : y.1 ≠ x.1 := fun e => hy (e ▸ List.mem_map_of_mem hx)
          simp [this]
        rw [List.find?_cons, hne]
        exact find?_key_of_mem hn hx

/-- どの要素の鍵とも違う鍵を引けば none。 -/
theorem find?_key_none {β : Type} {L : List (Nat × β)} {i : Nat} (h : ∀ y ∈ L, y.1 ≠ i) :
    L.find? (fun y => y.1 == i) = none := by
  rw [List.find?_eq_none]
  intro y hy
  simpa using h y hy

/-- 列の要素ごとに等しい関数の `flatMap` は等しい。 -/
theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    (l : List α) → (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
        flatMap_congr_mem l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- 鍵が狭義に増える列で、どの鍵も `m` 以上 `m + len` 未満なら、束縛を連結した列は、`m` から順に鍵を引いて連結した列に
等しい（引けない鍵は空）。 -/
theorem flatMap_sorted_eq_range' {β : Type} :
    (len m : Nat) → {L : List (Nat × List β)} → L.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ L, m ≤ x.1 ∧ x.1 < m + len) →
      L.flatMap (·.2) = (List.range' m len).flatMap fun i => ((L.find? fun y => y.1 == i).map (·.2)).getD []
  | 0, m, L, _, hr => by
      cases L with
      | nil => simp
      | cons x L => have := hr x (List.mem_cons_self ..); omega
  | len + 1, m, L, hs, hr => by
      rw [List.range'_succ, List.flatMap_cons]
      cases L with
      | nil => simp
      | cons x L =>
          obtain ⟨hx, hs'⟩ := List.pairwise_cons.mp hs
          by_cases hm : x.1 = m
          · -- 先頭の鍵が `m`: 残りの鍵は `m + 1` 以上。
            have hrest : ∀ y ∈ L, m + 1 ≤ y.1 ∧ y.1 < m + 1 + len := fun y hy => by
              have h1 := hx y hy
              have h2 := hr y (List.mem_cons_of_mem _ hy)
              omega
            have ih := flatMap_sorted_eq_range' len (m + 1) hs' hrest
            have hfind : ∀ i ∈ List.range' (m + 1) len,
                ((x :: L).find? fun y => y.1 == i) = (L.find? fun y => y.1 == i) := by
              intro i hi
              have : x.1 ≠ i := by
                have := (List.mem_range'_1.mp hi).1
                omega
              simp [this]
            have hcong : (List.range' (m + 1) len).flatMap
                  (fun i => (((x :: L).find? fun y => y.1 == i).map (·.2)).getD []) =
                (List.range' (m + 1) len).flatMap (fun i => ((L.find? fun y => y.1 == i).map (·.2)).getD []) :=
              flatMap_congr_mem _ fun i hi => by rw [hfind i hi]
            rw [hcong, ← ih]
            simp [hm]
          · -- 先頭の鍵が `m` より大きい: 鍵 `m` は無い。
            have hrest : ∀ y ∈ x :: L, m + 1 ≤ y.1 ∧ y.1 < m + 1 + len := by
              intro y hy
              have h2 := hr y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · omega
              · have := hx y hy
                have := hr x (List.mem_cons_self ..)
                omega
            have ih := flatMap_sorted_eq_range' len (m + 1) (List.pairwise_cons.mpr ⟨hx, hs'⟩) hrest
            have hnone : ((x :: L).find? fun y => y.1 == m) = none :=
              find?_key_none fun y hy => by have := hrest y hy; omega
            rw [hnone, ← ih]
            simp

/-- 鍵が重複しない列を鍵で整列した列は、鍵が狭義に増える。 -/
theorem mergeSort_key_strict {β : Type} {L : List (Nat × β)} (hn : (L.map Prod.fst).Nodup) :
    (L.mergeSort fun x y => x.1 ≤ y.1).Pairwise (fun x y => x.1 < y.1) := by
  have hp := List.mergeSort_perm L (fun x y => decide (x.1 ≤ y.1))
  have hsorted := List.pairwise_mergeSort (le := fun x y : Nat × β => decide (x.1 ≤ y.1))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  have hn' : ((L.mergeSort fun x y => x.1 ≤ y.1).map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mpr hn
  have hpair := List.Pairwise.and (List.nodup_iff_pairwise_ne.mp hn' |> List.pairwise_map.mp) hsorted
  refine hpair.imp ?_
  intro x y ⟨hne, hle⟩
  simp only [decide_eq_true_eq] at hle
  omega

/-! ## 写しの書いた欄の列 -/

/-- record のパターンの書いた欄の写しが成り立てば、返す組の位置の列は入力の位置の列に等しく、組の数は子の数に等しい。
`k` 番目の組の束縛は、`k` 番目の子を、その位置の欄の型（写しの欄の型の列 `fs` のその位置）で写した束縛である
（`_` の子は束縛を作らない。どの値の項でも写しは同じ）。 -/
theorem Pattern.reflectMatchRecord?_spec {B : ReflectBodyEnv} {s : Term} {d : DataName} {c : ConName} {fs : List Ty} :
    (positions : List Nat) → (args : List Pattern) → {p : Pred} → {rbs : List (Nat × List (Option Term × Ty))} →
    Pattern.reflectMatchRecord? B s d c fs positions args = some (p, rbs) →
    rbs.map Prod.fst = positions ∧ rbs.length = args.length ∧
      ∀ (k i : Nat) (b : List (Option Term × Ty)), rbs[k]? = some (i, b) →
        ∃ (q : Pattern) (F : Ty) (t : Option Term) (pk : Pred), args[k]? = some q ∧ fs[i]? = some F ∧
          q.reflectMatch? B t F = some (pk, b)
  | [], [], p, rbs, h => by
      rw [Pattern.reflectMatchRecord?] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp
  | [], _ :: _, _, _, h => by simp [Pattern.reflectMatchRecord?] at h
  | _ :: _, [], _, _, h => by simp [Pattern.reflectMatchRecord?] at h
  | j :: js, q :: qs, p, rbs, h => by
      rw [Pattern.reflectMatchRecord?] at h
      obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have hc : ∃ t, q.reflectMatch? B t F = some (p1, b1) := by
        split at h1
        · exact ⟨none, by rw [Pattern.reflectMatch?]; exact h1⟩
        · obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
          exact ⟨t, ht⟩
      obtain ⟨ih1, ih2, ih3⟩ := Pattern.reflectMatchRecord?_spec js qs h2
      refine ⟨by simp [ih1], by simp [ih2], ?_⟩
      intro k i b hk
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          obtain ⟨t, ht⟩ := hc
          exact ⟨q, F, t, p1, rfl, hF, ht⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk ⊢
          exact ih3 k i b hk

/-- record のパターンの写しの分解: 照合する値に項があり、構成子の欄の型が引け、欄の数が `n` に等しく、位置の条件が
成り立ち、書いた欄の写しが成り立つ。束縛は、組を位置で整列して連結した列である。 -/
theorem Pattern.reflectMatch?_record_inv {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {c : ConName}
    {n : Nat} {positions : List Nat} {args : List Pattern} {pr : Pred} {bs : List (Option Term × Ty)}
    (h : Pattern.reflectMatch? B s a (.record c n positions args) = some (pr, bs)) :
    ∃ st d fs p rbs, s = some st ∧ B.conFields? c a = some (d, fs) ∧ fs.length = n ∧
      RecordPatPositionsOk n positions args.length ∧
      Pattern.reflectMatchRecord? B st d c fs positions args = some (p, rbs) ∧
      bs = (rbs.mergeSort fun x y => x.1 ≤ y.1).flatMap (·.2) := by
  rw [Pattern.reflectMatch?] at h
  obtain ⟨st, hst, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, fs⟩, hfs, hb⟩ := Option.bind_eq_some_iff.mp hb
  try dsimp only at hb
  split at hb
  · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨p, rbs⟩, hrec, he⟩ := Option.map_eq_some_iff.mp hb
      simp only [Prod.mk.injEq] at he
      exact ⟨st, d, fs, p, rbs, hst, hfs, hc.1, recordPatPositionsOkB_iff.mp hc.2, hrec, he.2.symm⟩
  · cases hb

/-- 写しの束縛の順: record のパターンの写しの束縛は、宣言の順に欄の位置 `0, …, n - 1` を引き、書いた欄ではその組の束縛、
書かなかった欄では空を連結した列に等しい（整列した組の列から引く）。 -/
theorem Pattern.reflectMatch?_record_bindings {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {c : ConName}
    {n : Nat} {positions : List Nat} {args : List Pattern} {pr : Pred} {bs : List (Option Term × Ty)}
    (h : Pattern.reflectMatch? B s a (.record c n positions args) = some (pr, bs)) :
    ∃ st d fs p rbs, s = some st ∧ B.conFields? c a = some (d, fs) ∧ fs.length = n ∧
      RecordPatPositionsOk n positions args.length ∧
      Pattern.reflectMatchRecord? B st d c fs positions args = some (p, rbs) ∧
      bs = (List.range n).flatMap fun i =>
        (((rbs.mergeSort fun x y => x.1 ≤ y.1).find? fun y => y.1 == i).map (·.2)).getD [] := by
  obtain ⟨st, d, fs, p, rbs, hst, hfs, hn, hpos, hrec, rfl⟩ := Pattern.reflectMatch?_record_inv h
  refine ⟨st, d, fs, p, rbs, hst, hfs, hn, hpos, hrec, ?_⟩
  obtain ⟨hkeys, _, _⟩ := Pattern.reflectMatchRecord?_spec positions args hrec
  have hnd : (rbs.map Prod.fst).Nodup := hkeys ▸ hpos.2.2.1
  have hperm := List.mergeSort_perm rbs (fun x y => decide (x.1 ≤ y.1))
  rw [List.range_eq_range']
  apply flatMap_sorted_eq_range' n 0 (mergeSort_key_strict hnd)
  intro x hx
  have hx' : x ∈ rbs := hperm.mem_iff.mp hx
  have : x.1 ∈ positions := hkeys ▸ List.mem_map_of_mem hx'
  exact ⟨Nat.zero_le _, by have := hpos.2.2.2 _ this; omega⟩

/-! ## 型付けの側 -/

/-- 子のパターンの列の型付けの束縛型の sort の位置: 子ごとの束縛型の位置が `R i` なら、連結した列の位置は `R` を
順に連結した列。 -/
theorem CheckPatterns.patTys_slots {q : CheckFormation.Input} {P : Refinement.Program} {β : Type} :
    (qs : List Pat) → (Ts : List Ty) → {δ : List Ty} → (R : Nat → List β) → (slot : Ty → β) →
    CheckPatterns.patTys q P qs Ts = some δ →
    (∀ i qi Ti δi, qs[i]? = some qi → Ts[i]? = some Ti → CheckPatterns.patTy q P qi Ti = some δi →
      δi.map slot = R i) →
    qs.length = Ts.length ∧ δ.map slot = (List.range qs.length).flatMap R
  | [], [], δ, R, slot, h, _ => by
      simp only [CheckPatterns.patTys, Option.some.injEq] at h
      subst δ
      simp
  | [], _ :: _, _, _, _, h, _ => by simp [CheckPatterns.patTys] at h
  | _ :: _, [], _, _, _, h, _ => by simp [CheckPatterns.patTys] at h
  | p :: ps, T :: Ts, δ, R, slot, h, hR => by
      simp only [CheckPatterns.patTys] at h
      obtain ⟨δp, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨δs, hs, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq] at h
      subst δ
      obtain ⟨hl, ih⟩ := CheckPatterns.patTys_slots ps Ts (fun i => R (i + 1)) slot hs
        (fun i qi Ti δi h1 h2 h3 => hR (i + 1) qi Ti δi (by simpa using h1) (by simpa using h2) h3)
      refine ⟨by simp [hl], ?_⟩
      rw [List.map_append, ih, hR 0 p T δp rfl rfl hp, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]

/-! ## record のパターンの束縛の対応 -/

/-- record のパターンの束縛の対応: 型付け（`surfacePatTy`、照合する型 `a'`）と写し（照合する型 `a`）がどちらも成り立ち、
書いた子ごとに、型付けの欄の型 `T` と写しの欄の型 `F` で二つの束縛の sort の位置が一致するなら、record のパターンの
二つの束縛の列も位置ごとに同じ sort の位置を持つ（個数・宣言の順・sort が一致する）。位置の条件は写しの成功から得る
（`Pattern.Valid` を仮定しない）。書かなかった欄は `_` で、どちらの側でも束縛を作らない。 -/
theorem Pattern.reflectBindSlots_record {qf : CheckFormation.Input} {D : Declarations} {B : ReflectBodyEnv}
    {c : ConName} {n : Nat} {positions : List Nat} {ps : List Pattern}
    {a' a : Ty} {δ : List Ty} {st : Option Term} {pr : Pred} {bs : List (Option Term × Ty)}
    (hδ : CheckPatterns.surfacePatTy qf D (.record c n positions ps) a' = some δ)
    (hr : (Pattern.record c n positions ps).reflectMatch? B st a = some (pr, bs))
    (hchild : ∀ (d : DataName) (ts : List Ty) (cd : ConDecl) (d' : DataName) (fs : List Ty),
      a'.core = .data d ts → D.core.cons c = some cd → B.conFields? c a = some (d', fs) →
      ∀ (k i : Nat) (q : Pattern) (T F : Ty) (t : Option Term) (pk : Pred) (bk : List (Option Term × Ty))
        (δk : List Ty), positions[k]? = some i → ps[k]? = some q →
        (cd.args.map (CheckFormation.substTy qf ts []))[i]? = some T → fs[i]? = some F →
        CheckPatterns.surfacePatTy qf D q T = some δk → q.reflectMatch? B t F = some (pk, bk) →
        δk.map Ty.reflectSlot = bk.map fun x => x.2.reflectSlot) :
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot := by
  obtain ⟨st0, d', fs, p, rbs, _, hfs, hfn, hpos, hrec, hbs⟩ := Pattern.reflectMatch?_record_bindings hr
  obtain ⟨hkeys, hlen, hkids⟩ := Pattern.reflectMatchRecord?_spec positions ps hrec
  have hnd : (rbs.map Prod.fst).Nodup := hkeys ▸ hpos.2.2.1
  have hperm := List.mergeSort_perm rbs (fun x y => decide (x.1 ≤ y.1))
  generalize rbs.mergeSort (fun x y => decide (x.1 ≤ y.1)) = L at hbs hperm
  have hndL : (L.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hnd
  -- 型付けの側の分解。
  unfold CheckPatterns.surfacePatTy at hδ
  rw [Pattern.toCore_record] at hδ
  obtain ⟨d, ts, cd, hcore, hcd, _, _, hpts⟩ := CheckPatterns.patTy_con_some hδ
  let R : Nat → List SortSlot := fun i => ((((L.find? fun y => y.1 == i).map (·.2)).getD []).map fun x => x.2.reflectSlot)
  have hfield : ∀ i qi Ti δi,
      (recordFields n positions (ps.map Pattern.toCore) .wild)[i]? = some qi →
      (cd.args.map (CheckFormation.substTy qf ts []))[i]? = some Ti →
      CheckPatterns.patTy qf D.core qi Ti = some δi → δi.map Ty.reflectSlot = R i := by
    intro i qi Ti δi hqi hTi hδi
    have hi : i < n := by
      have := (List.getElem?_eq_some_iff.mp hqi).1
      simpa [recordFields_length] using this
    by_cases hm : i ∈ positions
    · obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hm
      have hk' : positions[k]? = some i := by simp [hk, hki]
      have hw := hpos.toCore_written hk
      rw [hki, hqi] at hw
      have hkr : k < rbs.length := by have := congrArg List.length hkeys; simp at this; omega
      have hrk : rbs[k]? = some (i, rbs[k].2) := by
        have hfst : rbs[k].1 = i := by
          have := congrArg (·[k]?) hkeys
          simp [hkr, hk, hki] at this
          exact this
        simp [hkr, ← hfst]
      obtain ⟨q, F, t, pk, hq, hF, ht⟩ := hkids k i rbs[k].2 hrk
      have hqi' : qi = q.toCore := by
        rw [hq] at hw
        simpa using hw
      subst hqi'
      have hmem : (i, rbs[k].2) ∈ L := hperm.mem_iff.mpr (List.mem_of_getElem? hrk)
      have hfind := find?_key_of_mem hndL hmem
      have hR : R i = rbs[k].2.map fun x => x.2.reflectSlot := by
        simp only [R]
        rw [hfind]
        rfl
      rw [hR]
      exact hchild d ts cd d' fs hcore hcd hfs k i q Ti F t pk rbs[k].2 δi hk' hq hTi hF hδi ht
    · have hw := RecordPatPositionsOk.toCore_unwritten (ps := ps) hi hm
      rw [hqi] at hw
      cases hw
      rw [CheckPatterns.patTy_wild] at hδi
      cases hδi
      have hnone : (L.find? fun y => y.1 == i) = none := by
        apply find?_key_none
        intro y hy he
        have hy' : y ∈ rbs := hperm.mem_iff.mp hy
        exact hm (he ▸ hkeys ▸ List.mem_map_of_mem hy')
      simp only [R, hnone]
      rfl
  obtain ⟨hlenT, hslots⟩ := CheckPatterns.patTys_slots _ _ R Ty.reflectSlot hpts hfield
  rw [hslots, recordFields_length, hbs, List.map_flatMap]

end Benitoite.Release.Refinement.Surface
