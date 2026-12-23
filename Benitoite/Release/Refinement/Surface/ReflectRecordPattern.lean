import Benitoite.Release.Refinement.Surface.ReflectTypedSafe
import Benitoite.Release.Refinement.Surface.FieldPlacement

/-! # パターンの写しと型付けの束縛の対応（record・構成子・リスト）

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
型引数で具体化した型）で前提に取る（`Pattern.reflectBindSlots_record`）。

二つの欄の型は、パターンの宣言の対応（`ReflectPatternDeclsAgree`。写しの欄は同じ構成子の宣言の欄）の下で結べる。型付けが
照合する型は写しが照合する型を値の名前空間で `k` だけずらした型なので、型付けの型引数は写しの型引数をずらした列であり
（`Ty.core_eq_stripTopRefinements`・`reflect_parent_args`）、宣言の欄は値変数を持たない（型付けが確かめる整形式性）ので、
型付けの欄の型は写しの欄の型をずらした型に等しい（`reflect_field_shift`・`Pattern.reflect_con_field`）。これで、子の言明
（`Pattern.ReflectBindSlots`）だけを帰納法の仮定に取る record の段を示す（`Pattern.reflectBindSlots_record_of_children`）。

同じ欄の型の対応で構成子のパターン（`Pattern.reflectBindSlots_con_of_children`）を、要素の型の対応でリストのパターン
（`Pattern.reflectBindSlots_list_of_children`）を示し、全てのパターンについての対応（`Pattern.reflectBindSlots_all`）を
得る。腕の選択肢（`selectSlots`）の対応は、ここでは扱わない。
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

/-! ## 欄の型の対応 -/

/-- 型付けの篩の外し方（`Ty.core`）と写しの篩の外し方（`Ty.stripTopRefinements`）は同じ型を返す。 -/
theorem Ty.core_eq_stripTopRefinements (a : Ty) : a.core = a.stripTopRefinements := by
  cases a with
  | refined a _ => simp only [Ty.core, Ty.stripTopRefinements]; exact Ty.core_eq_stripTopRefinements a
  | _ => rfl

/-- 親の型引数の対応: 型付けが照合する型（写しが照合する型を値の名前空間で `k` だけずらした型）の核と、写しが照合する
型の篩を外した型がどちらも data なら、名前は同じで、型付けの型引数は写しの型引数をずらした列である。 -/
theorem reflect_parent_args {reflected : Ty} {k : Nat} {d d' : DataName} {ts₁ ts₂ : List Ty}
    (h1 : (reflected.shiftV k 0).core = .data d ts₁) (h2 : reflected.stripTopRefinements = .data d' ts₂) :
    d = d' ∧ ts₁ = ts₂.map (Ty.shiftV k 0) := by
  rw [Ty.core_shiftV, Ty.core_eq_stripTopRefinements, h2] at h1
  simp only [Ty.shiftV, shiftVTys_eq_map, Ty.data.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- 同じ宣言の欄の具体化とずらしの交換: 欄の型が値変数を持たず（`A.WF 0 nt 0`）、欄の型と型引数が有限化の原子の上に
あれば、ずらした型引数で具体化した型は、具体化した型をずらした型に等しい。 -/
theorem reflect_field_shift {q : CheckFormation.Input} {A : Ty} {nt : Nat} {ts : List Ty} (k : Nat)
    (hw : A.WF 0 nt 0) (hA : A.Support (· ∈ q.atoms)) (hts : Ty.SupportList (· ∈ q.atoms) ts) :
    CheckFormation.substTy q (ts.map (Ty.shiftV k 0)) [] A = (CheckFormation.substTy q ts [] A).shiftV k 0 := by
  have hts' : Ty.SupportList (· ∈ q.atoms) (ts.map (Ty.shiftV k 0)) := by
    have := (Ty.supportList_shiftV_iff (· ∈ q.atoms) ts k 0).mpr hts
    rwa [shiftVTys_eq_map] at this
  rw [CheckFormation.substTy_eq hA hts' (by simp), CheckFormation.substTy_eq hA hts (by simp),
    Ty.subst_shiftV_closed hw ts k 0]

/-- 写しの構成子の欄の分解: `conFields?` が欄の列を返せば、照合する型の篩を外した型は同じ名前の data で、欄の列は
写しの環境の欄の型を、その型引数で具体化した列である。 -/
theorem ReflectBodyEnv.conFields?_some {B : ReflectBodyEnv} {c : ConName} {a : Ty} {d : DataName} {fs : List Ty}
    (h : B.conFields? c a = some (d, fs)) :
    ∃ ts cd, a.stripTopRefinements = .data d ts ∧ B.cons c = some cd ∧ cd.data = d ∧ ts.length = cd.ntys ∧
      fs = (B.fieldTys c).map (CheckFormation.substTy B.formation ts []) := by
  unfold ReflectBodyEnv.conFields? at h
  split at h
  · next d0 ts hs =>
      obtain ⟨cd, hcd, hb⟩ := Option.bind_eq_some_iff.mp h
      split at hb
      · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨ts, cd, hs, hcd, hc.1, hc.2, rfl⟩
      · cases hb
  · cases h

/-- 構成子と record に共通の欄ごとの対応: パターンの宣言の対応の下で、型付けが照合する型を写しが照合する型の `k` だけ
ずらした型とし、型付けの欄の型の列（宣言の欄 `cd.args` を型付けの型引数で具体化）と写しの欄の型の列
（`conFields?`）の同じ位置の型を `T`・`F` とすれば、`T` は `F` をずらした型であり、`F` は有限化の原子の上にある。
宣言の欄の整形式性は、型付けの構成子のパターンの検査が確かめる（`CheckPatterns.patTy_con_some_wf`）。 -/
theorem Pattern.reflect_con_field {q : Check.Input} {B : ReflectBodyEnv} {c : ConName} {k : Nat} {reflected : Ty}
    {d d' : DataName} {ts : List Ty} {cd : ConDecl} {fs : List Ty} {i : Nat} {T F : Ty}
    (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core)
    (hs : reflected.Support (· ∈ q.formation.atoms))
    (hcore : (reflected.shiftV k 0).core = .data d ts) (hcd : q.D.core.cons c = some cd)
    (hwf : CheckFormation.wfTys q.formation 0 cd.ntys 0 cd.args = true)
    (hfs : B.conFields? c reflected = some (d', fs))
    (hT : (cd.args.map (CheckFormation.substTy q.formation ts []))[i]? = some T) (hF : fs[i]? = some F) :
    T = F.shiftV k 0 ∧ F.Support (· ∈ q.formation.atoms) := by
  obtain ⟨ts₂, _, hstrip, _, _, _, rfl⟩ := ReflectBodyEnv.conFields?_some hfs
  have hcdc : q.D.cons c = some cd := hcd
  obtain ⟨_, hts⟩ := reflect_parent_args hcore hstrip
  subst hts
  rw [hD.fields c cd hcdc, hD.formation] at hF
  rw [List.getElem?_map] at hT hF
  cases hA : cd.args[i]? with
  | none => rw [hA] at hT; cases hT
  | some A =>
    rw [hA] at hT hF
    simp only [Option.map_some, Option.some.injEq] at hT hF
    subst hT hF
    have hfields := hq.fields c cd hcd
    have hAs : A.Support (· ∈ q.formation.atoms) :=
      Ty.SupportList.iff.mp hfields A (List.mem_of_getElem? hA)
    have hws : ∀ t ∈ cd.args, t.WF 0 cd.ntys 0 := Ty.wfList_iff.mp (CheckFormation.wfTys_sound hfields hwf)
    have hw : A.WF 0 cd.ntys 0 := hws A (List.mem_of_getElem? hA)
    have hts₂ : Ty.SupportList (· ∈ q.formation.atoms) ts₂ := by
      have := (Ty.support_core_iff _ reflected).mpr hs
      rw [Ty.core_eq_stripTopRefinements, hstrip] at this
      simpa only [Ty.Support] using this
    exact ⟨reflect_field_shift k hw hAs hts₂, CheckFormation.substTy_support hAs hts₂ (by simp)⟩

/-- record のパターンの束縛の対応（子の言明を帰納法の仮定に取る形）: 書いた子のパターンごとに
`Pattern.ReflectBindSlots` が成り立てば、record のパターンでも成り立つ。子の欄の型の対応は
`Pattern.reflect_con_field` から得る。 -/
theorem Pattern.reflectBindSlots_record_of_children (q : Check.Input) (B : ReflectBodyEnv)
    (c : ConName) (n : Nat) (positions : List Nat) (ps : List Pattern)
    (ih : ∀ p ∈ ps, Pattern.ReflectBindSlots q B p) :
    Pattern.ReflectBindSlots q B (.record c n positions ps) := by
  intro k reflected st δ pr bs hD hq hs hδ hr
  have hδ' := hδ
  unfold CheckPatterns.surfacePatTy at hδ'
  rw [Pattern.toCore_record] at hδ'
  obtain ⟨_, ts0, cd0, hcore0, hcd0, _, _, hwf, _⟩ := CheckPatterns.patTy_con_some_wf hδ'
  refine Pattern.reflectBindSlots_record hδ hr ?_
  intro d ts cd d' fs hcore hcd hfs j i p T F t pk bk δk _ hp hT hF hδk hrk
  have hcc : cd0 = cd := Option.some.inj (hcd0.symm.trans hcd)
  subst hcc
  obtain ⟨hTF, hsF⟩ := Pattern.reflect_con_field hD hq hs hcore hcd hwf hfs hT hF
  rw [hTF] at hδk
  exact ih p (List.mem_of_getElem? hp) k F t δk pk bk hD hq hsF hδk hrk

/-! ## 構成子のパターン

構成子のパターン `.con _ c ps` では、型付けも写しも子を宣言の順に検査して束縛を連結する（並べ替えは無い）。子の欄の
型の対応は record と同じ `Pattern.reflect_con_field` から得る。 -/

/-- 構成子のパターンの核への写し。 -/
theorem Pattern.toCore_con (x : Option DataName) (c : ConName) (ps : List Pattern) :
    (Pattern.con x c ps).toCore = .con c (ps.map Pattern.toCore) := by
  simp [Pattern.toCore, Pattern.toCoreList_eq_map]

/-- 構成子の欄の列の束縛の対応: 写しの欄の列（`reflectMatchFields?`、欄の型の列 `fs`）と型付けの子の列（`patTys`、欄の
型の列 `Ts`）がどちらも成り立ち、子ごとに同じ位置の欄の型で二つの束縛の sort の位置が一致すれば、連結した列も一致する。
`_` の子は、どちらの側でも束縛を作らない。 -/
theorem Pattern.reflectMatchFields?_slots {qf : CheckFormation.Input} {D : Declarations} {B : ReflectBodyEnv}
    {s : Term} {d : DataName} {c : ConName} :
    (start : Nat) → (fs : List Ty) → (ps : List Pattern) → (Ts : List Ty) → {pr : Pred} →
    {bs : List (Option Term × Ty)} → {δ : List Ty} →
    Pattern.reflectMatchFields? B s d c start fs ps = some (pr, bs) →
    CheckPatterns.patTys qf D.core (ps.map Pattern.toCore) Ts = some δ →
    (∀ (i : Nat) (p : Pattern) (T F : Ty) (t : Option Term) (pk : Pred) (bk : List (Option Term × Ty))
      (δk : List Ty), ps[i]? = some p → Ts[i]? = some T → fs[i]? = some F →
      CheckPatterns.surfacePatTy qf D p T = some δk → p.reflectMatch? B t F = some (pk, bk) →
      δk.map Ty.reflectSlot = bk.map fun x => x.2.reflectSlot) →
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot
  | _, [], [], Ts, _, _, _, hr, hδ, _ => by
      rw [Pattern.reflectMatchFields?] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      cases Ts with
      | nil =>
        simp only [List.map_nil, CheckPatterns.patTys, Option.some.injEq] at hδ
        subst hδ
        rfl
      | cons _ _ => simp [CheckPatterns.patTys] at hδ
  | _, [], _ :: _, _, _, _, _, hr, _, _ => by simp [Pattern.reflectMatchFields?] at hr
  | _, _ :: _, [], _, _, _, _, hr, _, _ => by simp [Pattern.reflectMatchFields?] at hr
  | start, F :: fs, p :: ps, Ts, _, _, _, hr, hδ, hch => by
      cases Ts with
      | nil => simp [CheckPatterns.patTys] at hδ
      | cons T Ts =>
        simp only [List.map_cons, CheckPatterns.patTys] at hδ
        obtain ⟨δp, hp, hδ⟩ := Option.bind_eq_some_iff.mp hδ
        obtain ⟨δs, hs, hδ⟩ := Option.bind_eq_some_iff.mp hδ
        simp only [pure, Option.some.injEq] at hδ
        subst hδ
        unfold Pattern.reflectMatchFields? at hr
        obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨_, rfl⟩ := hr
        have ih := Pattern.reflectMatchFields?_slots (start + 1) fs ps Ts h2 hs
          (fun i p' T' F' t pk bk δk e1 e2 e3 => hch (i + 1) p' T' F' t pk bk δk
            (by simpa using e1) (by simpa using e2) (by simpa using e3))
        rw [List.map_append, List.map_append, ih]
        congr 1
        have hc : ∃ t, p.reflectMatch? B t F = some (p1, b1) := by
          first
            | (split at h1
               · exact ⟨none, by rw [Pattern.reflectMatch?]; exact h1⟩
               · obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
                 exact ⟨t, ht⟩)
            | (obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
               exact ⟨t, ht⟩)
        obtain ⟨t, ht⟩ := hc
        exact hch 0 _ T F t p1 b1 δp rfl rfl rfl hp ht

/-- 構成子のパターンの束縛の対応（子の言明を帰納法の仮定に取る形）: 子のパターンごとに `Pattern.ReflectBindSlots` が
成り立てば、構成子のパターンでも成り立つ。 -/
theorem Pattern.reflectBindSlots_con_of_children (q : Check.Input) (B : ReflectBodyEnv)
    (x : Option DataName) (c : ConName) (ps : List Pattern)
    (ih : ∀ p ∈ ps, Pattern.ReflectBindSlots q B p) :
    Pattern.ReflectBindSlots q B (.con x c ps) := by
  intro k reflected st δ pr bs hD hq hs hδ hr
  unfold CheckPatterns.surfacePatTy at hδ
  rw [Pattern.toCore_con] at hδ
  obtain ⟨_, ts, cd, hcore, hcd, _, _, hwf, hpts⟩ := CheckPatterns.patTy_con_some_wf hδ
  rw [Pattern.reflectMatch?] at hr
  obtain ⟨st0, _, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨d', fs⟩, hfs, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨p0, bs0⟩, hrf, hr⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr
  refine Pattern.reflectMatchFields?_slots (D := q.D) 0 fs ps _ hrf hpts ?_
  intro i p T F t pk bk δk hp hT hF hδk hrk
  obtain ⟨hTF, hsF⟩ := Pattern.reflect_con_field hD hq hs hcore hcd hwf hfs hT hF
  rw [hTF] at hδk
  exact ih p (List.mem_of_getElem? hp) k F t δk pk bk hD hq hsF hδk hrk

/-! ## リストのパターン

リストのパターン `.list before rest after` では、型付けは前の要素と後の要素を要素の型で検査し、間に残りの束縛型を挟む。
写しも前の要素、残りの束縛、後の要素の順に連結する。型付けの要素の型は、写しの要素の型をずらした型である。 -/

/-- リストのパターンの核への写し。 -/
theorem Pattern.toCore_list (before : List Pattern) (rest : Option ListRest) (after : List Pattern) :
    (Pattern.list before rest after).toCore = .list (before.map Pattern.toCore) rest (after.map Pattern.toCore) := by
  simp [Pattern.toCore, Pattern.toCoreList_eq_map]

/-- リストの要素の列の束縛の対応: 写しの要素の列（`reflectMatchElems?`、要素の型 `e`）と型付けの子の列（`patTys`、
同じ要素の型 `T` の列）がどちらも成り立ち、子ごとに二つの束縛の sort の位置が一致すれば、連結した列も一致する。 -/
theorem Pattern.reflectMatchElems?_slots {qf : CheckFormation.Input} {D : Declarations} {B : ReflectBodyEnv}
    {e T : Ty} {atK : Nat → Option (Option Term)} :
    (start : Nat) → (ps : List Pattern) → {pr : Pred} → {bs : List (Option Term × Ty)} → {δ : List Ty} →
    Pattern.reflectMatchElems? B e atK start ps = some (pr, bs) →
    CheckPatterns.patTys qf D.core (ps.map Pattern.toCore) (List.replicate ps.length T) = some δ →
    (∀ (p : Pattern) (t : Option Term) (pk : Pred) (bk : List (Option Term × Ty)) (δk : List Ty), p ∈ ps →
      CheckPatterns.surfacePatTy qf D p T = some δk → p.reflectMatch? B t e = some (pk, bk) →
      δk.map Ty.reflectSlot = bk.map fun x => x.2.reflectSlot) →
    δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot
  | _, [], _, _, _, hr, hδ, _ => by
      rw [Pattern.reflectMatchElems?] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      simp only [List.map_nil, List.length_nil, List.replicate_zero, CheckPatterns.patTys,
        Option.some.injEq] at hδ
      subst hδ
      rfl
  | start, p :: ps, _, _, _, hr, hδ, hch => by
      simp only [List.map_cons, List.length_cons, List.replicate_succ, CheckPatterns.patTys] at hδ
      obtain ⟨δp, hp, hδ⟩ := Option.bind_eq_some_iff.mp hδ
      obtain ⟨δs, hs, hδ⟩ := Option.bind_eq_some_iff.mp hδ
      simp only [pure, Option.some.injEq] at hδ
      subst hδ
      unfold Pattern.reflectMatchElems? at hr
      obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      have ih := Pattern.reflectMatchElems?_slots (start + 1) ps h2 hs
        (fun p' t pk bk δk hm => hch p' t pk bk δk (List.mem_cons_of_mem _ hm))
      rw [List.map_append, List.map_append, ih]
      congr 1
      have hc : ∃ t, p.reflectMatch? B t e = some (p1, b1) := by
        first
          | (split at h1
             · exact ⟨none, by rw [Pattern.reflectMatch?]; exact h1⟩
             · obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
               exact ⟨t, ht⟩)
          | (obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
             exact ⟨t, ht⟩)
      obtain ⟨t, ht⟩ := hc
      exact hch _ t p1 b1 δp (List.mem_cons_self ..) hp ht

/-- リストのパターンの束縛の対応（子の言明を帰納法の仮定に取る形）: 前の要素と後の要素のパターンごとに
`Pattern.ReflectBindSlots` が成り立てば、リストのパターンでも成り立つ。残りを束縛する形では、型付けの束縛型
（要素の型をずらしたリストの型を正規化した型）と写しの束縛型（要素の型のリストの型）は同じ sort の位置を持つ。 -/
theorem Pattern.reflectBindSlots_list_of_children (q : Check.Input) (B : ReflectBodyEnv)
    (before : List Pattern) (rest : Option ListRest) (after : List Pattern)
    (ihb : ∀ p ∈ before, Pattern.ReflectBindSlots q B p) (iha : ∀ p ∈ after, Pattern.ReflectBindSlots q B p) :
    Pattern.ReflectBindSlots q B (.list before rest after) := by
  intro k reflected st δ pr bs hD hq hs hδ hr
  unfold CheckPatterns.surfacePatTy at hδ
  rw [Pattern.toCore_list] at hδ
  obtain ⟨t, δb, δa, hcore, hb, ha, rfl⟩ := CheckPatterns.patTy_list_some hδ
  simp only [List.length_map] at hb ha
  rw [Pattern.reflectMatch?] at hr
  obtain ⟨s0, _, hr⟩ := Option.bind_eq_some_iff.mp hr
  split at hr
  · next e hstrip =>
    obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    have ht : t = e.shiftV k 0 := by
      rw [Ty.core_shiftV, Ty.core_eq_stripTopRefinements, hstrip] at hcore
      simp only [Ty.shiftV, Ty.list.injEq] at hcore
      exact hcore.symm
    have hse : e.Support (· ∈ q.formation.atoms) := by
      have := (Ty.support_core_iff _ reflected).mpr hs
      rw [Ty.core_eq_stripTopRefinements, hstrip] at this
      simpa only [Ty.Support] using this
    subst ht
    have hbefore := Pattern.reflectMatchElems?_slots (D := q.D) 0 before h1 hb
      (fun p t pk bk δk hm hδk hrk => ihb p hm k e t δk pk bk hD hq hse hδk hrk)
    have hafter := Pattern.reflectMatchElems?_slots (D := q.D) 0 after h2 ha
      (fun p t pk bk δk hm hδk hrk => iha p hm k e t δk pk bk hD hq hse hδk hrk)
    simp only [List.map_append]
    rw [hbefore, hafter]
    congr 2
    cases rest with
    | none => rfl
    | some r =>
      cases r with
      | skip => rfl
      | bind =>
        simp only [restTys, List.map_cons, List.map_nil, Ty.reflectSlot_normWith]
        exact congrArg (fun x => [x]) (Ty.reflectSlot_shiftV (Ty.list e) k 0)
  · cases hr

/-! ## 全てのパターン -/

/-- パターンの束縛の対応は、全てのパターンについて成り立つ: `_`・変数・定数・範囲は直接に、構成子・record・リストは
子の言明から示す。 -/
theorem Pattern.reflectBindSlots_all (q : Check.Input) (B : ReflectBodyEnv) :
    (pat : Pattern) → Pattern.ReflectBindSlots q B pat
  | .wild => Pattern.reflectBindSlots_wild q B
  | .var => Pattern.reflectBindSlots_var q B
  | .con x c ps => Pattern.reflectBindSlots_con_of_children q B x c ps fun p _ => Pattern.reflectBindSlots_all q B p
  | .record c n positions ps =>
      Pattern.reflectBindSlots_record_of_children q B c n positions ps fun p _ => Pattern.reflectBindSlots_all q B p
  | .list before rest after =>
      Pattern.reflectBindSlots_list_of_children q B before rest after
        (fun p _ => Pattern.reflectBindSlots_all q B p) (fun p _ => Pattern.reflectBindSlots_all q B p)
  | .unit | .integer _ | .negInt _ | .boolean _ | .character _ | .string _ | .range _ _ => by
      intro k reflected st δ pr bs _ _ _ hδ hr
      have hδ0 : δ = [] := by
        first
          | exact CheckPatterns.patTy_const_some hδ
          | exact CheckPatterns.patTy_range_some hδ
      subst hδ0
      rw [Pattern.reflectMatch?] at hr
      first
        | (obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hr
           cases he
           rfl)
        | (obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hr
           split at hr <;> first | (cases hr; rfl) | cases hr)
termination_by pat => sizeOf pat
decreasing_by
  all_goals
    simp_wf
    first
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ ps›; omega)
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ before›; omega)
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ after›; omega)

end Benitoite.Release.Refinement.Surface
