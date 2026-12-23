import Benitoite.Release.Refinement.Surface.ReflectArms

/-! # 呼出しの写しの分岐ごとの結果

呼出しの写し（`reflectCallOut?`）は、呼ぶ値の名前で六つに分かれる。

- 構成子の判定の関数（`B.testerOf fn = some c`。`@reflect` の関数でない）: 述語 `constructorIs`。値は真偽値。
- `@reflect` の関数（`E.sigOf fn = some sig`）: 記号の適用（`ReflectTermEnv.call?`）。値の型は、宣言の結果の型の篩を
  消して型引数で具体化した型。同じ成分の呼出しは停止の義務を作る。
- 欄の参照（`E.accessorOf fn = some _`）: 欄の参照の項（`ReflectTermEnv.accessor?`）。値の型は、欄の型の篩を消して
  型引数で具体化した型。
- 幅を広げる変換（`E.widening fn = true`）: 引数の項そのもの（`reflectWidenTerm?`）。値は整数。
- `String.charactersIn`: 述語 `charactersIn`（`reflectCharactersIn?`）。値は真偽値。
- ほかの組込み（`ReflectTermEnv.primCall?`）: 値の sort は、写しが扱う組込みの結果の sort（`reflectPrimResultSlot`）。

ここでは、分岐ごとに、引数の写しの結果が安全なら呼出しの写しの結果が安全であることと、全ての場合の値の型の sort の
位置を示す。値の位置と型付けの結果の型の対応は、写しの環境と型付けの入力の対応（`ReflectInputsAgree`）の判定の関数・
欄の参照・幅を広げる変換・組込みの欄から得る（下の「型付けの宣言の結果の位置」）。 -/

namespace Benitoite.Release.Refinement.Surface

open Check

/-! ## 場合の値の型 -/

/-- 項を作る組合せの全ての場合の値の型は、作った項の型である。 -/
theorem reflectCombineProd_type {prod : List (Pred × List ReflectValue)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase} {T : ErasedTy → Prop}
    (hb : ∀ xs v, build xs = some v → T v.2) (h : reflectCombineProd prod build = some cs) :
    ∀ c ∈ cs, T c.2.2 := by
  unfold reflectCombineProd at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, _, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
  rw [reflectTermCases_type c hc]
  exact hb xs v hv

theorem reflectCombine_type {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase} {T : ErasedTy → Prop}
    (hb : ∀ xs v, build xs = some v → T v.2) (h : reflectCombine children build = some cs) :
    ∀ c ∈ cs, T c.2.2 :=
  reflectCombineProd_type hb h

/-! ## 項と述語の値の型 -/

/-- `@reflect` の関数の呼出しの値の型は、宣言の結果の型の篩を消して型引数で具体化した型である。 -/
theorem ReflectTermEnv.call?_type {E : ReflectTermEnv} {f : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} {sig : ReflectCallSig} (hs : E.sigOf f = some sig)
    (h : E.call? f ts positions xs = some v) : sig.ret.erase.inst (ts.map Ty.erase) = some v.2 := by
  unfold ReflectTermEnv.call? at h
  rw [hs] at h
  simp only [Option.bind_some] at h
  split at h
  · obtain ⟨ordered, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨want, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨res, hres, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; exact hres
    · cases h
  · cases h

/-- 欄の参照の値の型は、欄の型の篩を消して型引数で具体化した型である。 -/
theorem ReflectTermEnv.accessor?_type {E : ReflectTermEnv} {f : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} {r : FieldRef} {dn : DataName} {n : Nat} {fty : Ty}
    (ha : E.accessorOf f = some (r, dn, n, fty)) (h : E.accessor? f ts positions xs = some v) :
    fty.erase.inst (ts.map Ty.erase) = some v.2 := by
  unfold ReflectTermEnv.accessor? at h
  rw [ha] at h
  split at h
  · rename_i r' d' n' fty' b bty heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, -, -, rfl⟩ := heq
    split at h
    · dsimp only at h
      split at h
      · obtain ⟨res, hres, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact hres
      · cases h
    · cases h
  · cases h

/-- 幅を広げる変換の値は整数である。 -/
theorem reflectWidenTerm?_type {positions : List Nat} {ys : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (h : reflectWidenTerm? positions ys = some (t, a)) : a.reflectSlot = .fixed .integer := by
  unfold reflectWidenTerm? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- 長さ・大きさの measure の値は整数である。 -/
theorem reflectMeasureTerm?_type {b : PrimName} {ts : List Ty} {positions : List Nat} {ys : List (Term × ErasedTy)}
    {t : Term} {a : ErasedTy} (h : reflectMeasureTerm? b ts positions ys = some (t, a)) :
    (reflectMeasurePrim b).isSome = true ∧ a.reflectSlot = .fixed .integer := by
  unfold reflectMeasureTerm? at h
  split at h
  · rename_i m x hm
    dsimp only at h
    have hite : ∀ (c : Bool) (p q : Term × ErasedTy), (if c = true then some p else none) = some q → q = p := by
      intro c p q hq
      split at hq
      · exact (Option.some.inj hq).symm
      · cases hq
    have he := hite _ _ _ h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by rw [hm]; rfl, rfl⟩
  · cases h

/-- 写しが扱う組込みの名前の、写しの結果の sort。 -/
private theorem reflectPrimResultSlot_widening {b : PrimName} (h : reflectWideningPrims.contains b = true) :
    reflectPrimResultSlot b = some (.fixed .integer) := by
  have hm := List.contains_iff_mem.mp h
  simp only [reflectWideningPrims, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem reflectPrimResultSlot_measure {b : PrimName} (h : (reflectMeasurePrim b).isSome = true) :
    reflectPrimResultSlot b = some (.fixed .integer) := by
  unfold reflectMeasurePrim at h
  split at h <;> first | rfl | cases h

/-- 組込みの呼出しの項の値の sort は、写しが扱う組込みの結果の sort である。 -/
theorem ReflectTermEnv.primCallObserved?_type {E : ReflectTermEnv} {b : PrimName} {ts : List Ty}
    {positions : List Nat} {srcs : List Expr} {ys : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (h : E.primCallObserved? b ts positions srcs ys = some (t, a)) :
    reflectPrimResultSlot b = some a.reflectSlot := by
  unfold ReflectTermEnv.primCallObserved? at h
  split at h
  · cases h
  · split at h
    · rename_i _ hw
      split at h
      · rw [reflectWidenTerm?_type h]; exact reflectPrimResultSlot_widening hw
      · cases h
    · split at h
      · rename_i _ _ hm
        have hb : b = "String.matches" := by simpa using hm
        subst hb
        split at h
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
        · cases h
      · split at h
        · rename_i _ _ _ hp
          have hb : b = "String.isPattern" := by simpa using hp
          subst hb
          split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
        · obtain ⟨hk, ha⟩ := reflectMeasureTerm?_type h
          rw [ha]; exact reflectPrimResultSlot_measure hk

theorem ReflectTermEnv.primCall?_type {E : ReflectTermEnv} {b : PrimName} {ts : List Ty} {positions : List Nat}
    {srcs : List Expr} {xs : List ReflectValue} {v : ReflectValue}
    (h : E.primCall? b ts positions srcs xs = some v) : reflectPrimResultSlot b = some v.2.reflectSlot := by
  unfold ReflectTermEnv.primCall? at h
  obtain ⟨ys, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t, a⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ReflectTermEnv.primCallObserved?_type ht

/-- `String.charactersIn` の述語は、対象の項について安全である。 -/
theorem reflectCharactersIn?_safe {S : List SortSlot} {ts : List Ty} {positions : List Nat} {srcs : List Expr}
    {xs : List ReflectValue} {P : Pred} (hxs : ∀ x ∈ xs, ReflectValue.Safe S x)
    (h : reflectCharactersIn? ts positions srcs xs = some P) : Pred.TypeArgsSafe S P := by
  unfold reflectCharactersIn? at h
  split at h
  · cases h
  · split at h
    · rename_i hx _
      have hmem := reflectArgsInOrder_mem hx _ (List.mem_cons_self ..)
      split at h
      · split at h
        · cases h; exact (hxs _ hmem).1
        · cases h
      · cases h
    · cases h

/-! ## 分岐ごとの結果 -/

/-- 構成子の判定の関数の分岐: 結果は安全で、全ての場合の値は真偽値である。 -/
theorem reflectCallOut?_tester {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut} {c : ConName}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (ht : B.testerOf fn = some c) (hs : E.sigOf fn = none)
    (h : reflectCallOut? B E path (.funName fn ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ o.AtSlot (.fixed .boolean) := by
  have hob := reflectCallOut?_obligations_safe hpath hos h
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  rw [ht, hs] at h
  dsimp only at h
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨⟨reflectCombinePred_safe hsafe.1 ?_ hcs, hob⟩, ?_⟩
  · intro xs P hxs hb
    match xs, hb with
    | [(some t, _)], hb =>
      dsimp only at hb
      split at hb
      · cases hb; exact (hxs _ (List.mem_singleton_self _)).1
      · cases hb
  · intro c' hc'
    rw [reflectCombinePred_type hcs c' hc']
    rfl

/-- `@reflect` の関数の分岐: 結果は安全で、全ての場合の値の型は、宣言の結果の型の篩を消して型引数で具体化した型である。 -/
theorem reflectCallOut?_reflect {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut} {sig : ReflectCallSig}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (hs : E.sigOf fn = some sig)
    (h : reflectCallOut? B E path (.funName fn ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ ∀ c ∈ o.cases, sig.ret.erase.inst (ts.map Ty.erase) = some c.2.2 := by
  have hob := reflectCallOut?_obligations_safe hpath hos h
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  have hcase : ∀ out, reflectCombineProd (reflectProduct cs) (E.call? fn ts positions) = some out →
      (∀ c ∈ out, ReflectSlotCase.Safe S c) ∧ ∀ c ∈ out, sig.ret.erase.inst (ts.map Ty.erase) = some c.2.2 :=
    fun out hout => ⟨reflectCombineProd_safe (reflectProduct_safe cs hsafe.1)
      (fun _ _ hxs hv => ReflectTermEnv.call?_safe hxs hv) hout,
      reflectCombineProd_type (T := fun a => sig.ret.erase.inst (ts.map Ty.erase) = some a)
        (fun _ _ hv => ReflectTermEnv.call?_type hs hv) hout⟩
  split at h
  · rename_i hsn
    rw [hs] at hsn
    cases hsn
  · rename_i sig' heq
    simp only [hs, Option.some.injEq] at heq
    obtain ⟨out, hout, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hh, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨⟨(hcase out hout).1, hob⟩, (hcase out hout).2⟩
  · rename_i hsn
    rw [hs] at hsn
    cases hsn

/-- 欄の参照の分岐（`@reflect` の関数でも判定の関数でもなく、幅を広げる変換の名前でもない）: 結果は安全で、全ての場合の
値の型は、欄の型の篩を消して型引数で具体化した型である。 -/
theorem reflectCallOut?_accessor {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut} {r : FieldRef} {dn : DataName} {n : Nat} {fty : Ty}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (ht : B.testerOf fn = none) (hs : E.sigOf fn = none) (ha : E.accessorOf fn = some (r, dn, n, fty))
    (hw : E.widening fn = false)
    (h : reflectCallOut? B E path (.funName fn ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ ∀ c ∈ o.cases, fty.erase.inst (ts.map Ty.erase) = some c.2.2 := by
  have hob := reflectCallOut?_obligations_safe hpath hos h
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  rw [ht, hs] at h
  dsimp only at h
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hcall : E.call? fn ts positions = fun _ => none := by
    funext xs
    unfold ReflectTermEnv.call?
    rw [hs]; rfl
  have hacc : ∀ xs v, E.funCall? fn ts positions xs = some v → E.accessor? fn ts positions xs = some v := by
    intro xs v hv
    unfold ReflectTermEnv.funCall? at hv
    rw [hcall] at hv
    dsimp only at hv
    split at hv
    · rename_i x hx
      cases hv
      exact hx
    · rw [hw] at hv; cases hv
  refine ⟨⟨reflectCombine_safe hsafe.1 (fun _ _ hxs hv => ReflectTermEnv.funCall?_safe hxs hv) hcs, hob⟩, ?_⟩
  exact reflectCombine_type (T := fun a => fty.erase.inst (ts.map Ty.erase) = some a)
    (fun xs v hv => ReflectTermEnv.accessor?_type ha (hacc xs v hv)) hcs

/-- 幅を広げる変換の分岐（`@reflect` の関数・判定の関数・欄の参照のどれでもない）: 結果は安全で、全ての場合の値は
整数である。 -/
theorem reflectCallOut?_widening {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (ht : B.testerOf fn = none) (hs : E.sigOf fn = none) (ha : E.accessorOf fn = none)
    (h : reflectCallOut? B E path (.funName fn ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ o.AtSlot (.fixed .integer) := by
  have hob := reflectCallOut?_obligations_safe hpath hos h
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  rw [ht, hs] at h
  dsimp only at h
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hint : ∀ xs v, E.funCall? fn ts positions xs = some v → v.2.reflectSlot = .fixed .integer := by
    intro xs v hv
    unfold ReflectTermEnv.funCall? at hv
    have hcall : E.call? fn ts positions xs = none := by
      unfold ReflectTermEnv.call?
      rw [hs]; rfl
    have hacc : E.accessor? fn ts positions xs = none := by
      unfold ReflectTermEnv.accessor?
      rw [ha]
    rw [hcall, hacc] at hv
    dsimp only at hv
    split at hv
    · obtain ⟨ys, _, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨⟨t, a⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact reflectWidenTerm?_type hy
    · cases hv
  refine ⟨⟨reflectCombine_safe hsafe.1 (fun _ _ hxs hv => ReflectTermEnv.funCall?_safe hxs hv) hcs, hob⟩, ?_⟩
  exact reflectCombine_type (T := fun a => a.reflectSlot = .fixed .integer) hint hcs

/-- `String.charactersIn` の分岐: 結果は安全で、全ての場合の値は真偽値である。 -/
theorem reflectCallOut?_charactersIn {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (h : reflectCallOut? B E path (.primName "String.charactersIn" ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ o.AtSlot (.fixed .boolean) := by
  have hob := reflectCallOut?_obligations_safe hpath hos h
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  simp only [beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨⟨reflectCombinePred_safe hsafe.1 (fun _ _ hxs hP => reflectCharactersIn?_safe hxs hP) hcs, hob⟩, ?_⟩
  intro c' hc'
  rw [reflectCombinePred_type hcs c' hc']
  rfl

/-- ほかの組込みの分岐: 結果は安全で、全ての場合の値の sort は、写しが扱う組込みの結果の sort である。 -/
theorem reflectCallOut?_prim {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {b : PrimName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (hb : b ≠ "String.charactersIn")
    (h : reflectCallOut? B E path (.primName b ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ ∀ c ∈ o.cases, reflectPrimResultSlot b = some c.2.2.reflectSlot := by
  have hob := reflectCallOut?_obligations_safe hpath hos h
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  have hne : (b == "String.charactersIn") = false := by simpa using hb
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨⟨reflectCombine_safe hsafe.1 (fun _ _ hxs hv => ReflectTermEnv.primCall?_safe hxs hv) hcs, hob⟩, ?_⟩
  exact reflectCombine_type (T := fun a => reflectPrimResultSlot b = some a.reflectSlot)
    (fun _ _ hv => ReflectTermEnv.primCall?_type hv) hcs

/-! ## 引数の列

呼出しの引数の列の写し（`Exprs.reflectCasesList?`）は、値を飛ばす経路（`skipValues`。値の引数は案内を持たず
`reflectTermOut?` で写す）と、引数の計画（`reflectArgPlans`。`String.matches` の定数のパターンは確かめた文字列の項を
置く）の両方を扱う。列の各式の本体の写しの言明（`Exprs.ReflectTyped`）と、型の列の検査に通る式と案内の組についての
断片の条件と検査の支持から、列の写しの結果の安全を得る。 -/

/-- 引数の列の写しの安全: 各式の言明と、型の列の検査に通る式と案内の組の断片の条件と支持から。 -/
theorem Exprs.reflectCasesList?_safe_of_reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {E : ReflectTermEnv} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {ε : Eff} {path : List Pred} {skipValues : Bool} {es : Exprs} {as : List Ty}
    {path' : List Nat} {plans : List ReflectArgPlan} {g : Guide} {os : List ReflectSlotOut}
    (hES : es.ReflectTyped S B Renv) (hD : ReflectInputsAgree q B E Renv) (hV : ReflectVisibleLocalsAgree Γ E.locals)
    (hE : E.Safe S) (hpath : ∀ x ∈ path, Pred.TypeArgsSafe S x) (hp : ReflectArgPlan.Safe S plans)
    (hc : Check.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true)
    (hpre : ∀ e ∈ es.reflectList, ∀ p a ge, Check.checkExprAt q rows Δ C Γ Φ R .other p e a ε ge = true →
      e.reflectOk Renv false = true ∧ CheckSupportForReflection q Γ R a ge ∧ Check.ExprSupport q e)
    (h : es.reflectCasesList? B E path skipValues plans g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o := by
  refine Exprs.reflectCasesList?_safe_typed hE hp hc ?_ h
  intro e he p a ge hca o ho
  obtain ⟨hok, hsup, hes⟩ := hpre e he p a ge hca
  have hok' : e.reflectOk Renv (decide (Position.other = Position.tail)) = true := by
    have hd : decide (Position.other = Position.tail) = false := by decide
    rw [hd]; exact hok
  exact (hES e he q rows Δ C Γ Φ R .other p a ε E path ge o hD hV hE hok' hsup hes hpath hca ho).1

/-- 呼出しの引数の列の写し（計画は `reflectArgPlans` が作る列）の版。 -/
theorem Exprs.reflectCasesList?_safe_of_reflectTyped_call {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {E : ReflectTermEnv} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ε : Eff} {path : List Pred} {skipValues : Bool} {f : Expr}
    {positions : List Nat} {es : Exprs} {as : List Ty} {path' : List Nat} {g : Guide} {os : List ReflectSlotOut}
    (hES : es.ReflectTyped S B Renv) (hD : ReflectInputsAgree q B E Renv) (hV : ReflectVisibleLocalsAgree Γ E.locals)
    (hE : E.Safe S) (hpath : ∀ x ∈ path, Pred.TypeArgsSafe S x)
    (hc : Check.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true)
    (hpre : ∀ e ∈ es.reflectList, ∀ p a ge, Check.checkExprAt q rows Δ C Γ Φ R .other p e a ε ge = true →
      e.reflectOk Renv false = true ∧ CheckSupportForReflection q Γ R a ge ∧ Check.ExprSupport q e)
    (h : es.reflectCasesList? B E path skipValues (reflectArgPlans f positions es.reflectList) g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_of_reflectTyped hES hD hV hE hpath
    (reflectArgPlans_safe S f positions es.reflectList) hc hpre h

/-- 引数の列の写しは、書いた引数ごとに一つの結果を作る（`reflectCallOut?` は、結果の列を書いた順の位置の列と並べる）。 -/
theorem Exprs.reflectCasesList?_length {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {skipValues : Bool} : (es : Exprs) → (plans : List ReflectArgPlan) → (g : Guide) → (os : List ReflectSlotOut) →
    es.reflectCasesList? B E path skipValues plans g = some os → os.length = es.reflectList.length
  | .nil, plans, g, os, h => by
      unfold Exprs.reflectCasesList? at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  | .cons e rest, plans, g, os, h => by
      unfold Exprs.reflectCasesList? at h
      dsimp only at h
      split at h
      · obtain ⟨o, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.length_cons, Exprs.reflectList]
        rw [Exprs.reflectCasesList?_length rest plans.tail g os' hos]
      · obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨o, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.length_cons, Exprs.reflectList]
        rw [Exprs.reflectCasesList?_length rest plans.tail _ os' hos]

/-! ## 呼出しの案内の読み替え -/

/-- 呼出しの案内の読み替え（`reflectCallGuide?`）の形: 直接の呼出しの規則の子一つ、値だけの直接の呼出しの規則（引数の
列の案内は空の列の節点）、`String.charactersIn` の内部の述語の二つの規則（対象が値の `E_PredicateCall`、欄の経路の
`E_PredicateProject`）のどれかである。内部の述語の規則は `String.charactersIn` に限り、元の引数の列の案内に読み替える。 -/
theorem reflectCallGuide?_cases {f : Expr} {positions : List Nat} {args : Exprs} {g : Guide} {gs : List Guide}
    (h : reflectCallGuide? f positions args g = some gs) :
    g.reflectChildren [.E_CallDirect, .E_CallExternal] 1 = some gs ∨
    (g.reflectChildren [.E_CallDirect, .E_CallExternal] 1 = none ∧
      (g.reflectChildren [.E_CallDirectValues, .E_CallExternalValues] 0).isSome = true ∧
      gs = [.node .Types_nil {} []]) ∨
    (∃ ts effs rs hh, f = .primName "String.charactersIn" ts effs rs ∧ g.reflectPeel = .node .E_PredicateCall hh [] ∧
      gs = [args.reflectPredicateArgsGuide .unknown positions]) ∨
    (∃ ts effs rs hh gt, f = .primName "String.charactersIn" ts effs rs ∧
      g.reflectPeel = .node .E_PredicateProject hh [gt] ∧ gs = [args.reflectPredicateArgsGuide gt positions]) := by
  have hdirect : ((g.reflectChildren [.E_CallDirect, .E_CallExternal] 1).orElse fun _ =>
      (g.reflectChildren [.E_CallDirectValues, .E_CallExternalValues] 0).map fun _ => [.node .Types_nil {} []]) =
        some gs →
      g.reflectChildren [.E_CallDirect, .E_CallExternal] 1 = some gs ∨
      (g.reflectChildren [.E_CallDirect, .E_CallExternal] 1 = none ∧
        (g.reflectChildren [.E_CallDirectValues, .E_CallExternalValues] 0).isSome = true ∧
        gs = [.node .Types_nil {} []]) := by
    intro hd
    cases hc : g.reflectChildren [.E_CallDirect, .E_CallExternal] 1 with
    | some cs =>
      rw [hc] at hd
      exact .inl hd
    | none =>
      rw [hc] at hd
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact .inr ⟨rfl, by rw [hx]; rfl, rfl⟩
  unfold reflectCallGuide? at h
  split at h
  · rename_i b ts effs rs hh hpeel
    split at h
    · rename_i hb
      have hb' : b = "String.charactersIn" := by simpa using hb
      subst hb'
      split at h
      · split at h
        · cases h
          exact .inr (.inr (.inl ⟨ts, effs, rs, hh, rfl, hpeel, rfl⟩))
        · cases h
      · cases h
    · cases h
  · rename_i b ts effs rs hh gt hpeel
    split at h
    · rename_i hb
      have hb' : b = "String.charactersIn" := by simpa using hb
      subst hb'
      cases h
      exact .inr (.inr (.inr ⟨ts, effs, rs, hh, gt, rfl, hpeel, rfl⟩))
    · cases h
  · rcases hdirect h with hd | hd
    · exact .inl hd
    · exact .inr (.inl hd)

/-! ## 型付けの宣言の結果の位置

写しの環境と型付けの入力の対応から、判定の関数・幅を広げる変換・組込みの分岐の値の sort の位置が、型付けが読む宣言
（`q.D.funs`）と署名（`q.B.sig`）の結果の型の sort の位置であることを得る。 -/

/-- 判定の関数の宣言の結果の型は真偽値である。 -/
theorem testerDecl_ret_slot (c : ConName) (cd : ConDecl) : (testerDecl c cd).ret.reflectSlot = .fixed .boolean := rfl

/-- 判定の関数の分岐の値の位置は、型付けの宣言の結果の型の位置である。 -/
theorem ReflectInputsAgree.tester_ret {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (hD : ReflectInputsAgree q B E Renv) {fn : FunName} {c : ConName} (ht : B.testerOf fn = some c) :
    ∃ d : FunDecl, q.D.funs fn = some d ∧ d.ret.reflectSlot = .fixed .boolean := by
  obtain ⟨_, cd, _, hf⟩ := hD.testers fn c ht
  exact ⟨_, hf, testerDecl_ret_slot c cd⟩

/-- 幅を広げる変換の分岐の値の位置は、型付けの宣言（標準の宣言の補完を含む）の結果の型の位置である。 -/
theorem ReflectInputsAgree.widening_ret {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} (hD : ReflectInputsAgree q B E Renv) {fn : FunName} (hw : E.widening fn = true)
    {d : FunDecl} (hf : q.D.funs fn = some d) : d.ret.reflectSlot = .fixed .integer :=
  (hD.widenings fn hw).2.2.2 d hf

/-- 組込みの分岐の値の位置は、型付けの署名の結果の型の位置である。 -/
theorem ReflectInputsAgree.prim_ret {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (hD : ReflectInputsAgree q B E Renv) {b : PrimName} {slot : SortSlot} {s : PrimSig}
    (hb : reflectPrimResultSlot b = some slot) (hs : q.B.sig b = some s) : s.ret.reflectSlot = slot :=
  hD.prims b slot s hb hs

/-- 写しが判定の関数・欄の参照・幅を広げる変換として扱う名前は、`@reflect` の関数の分岐に入らない。幅を広げる変換の
名前は、判定の関数と欄の参照の分岐にも入らない（四つの分類の排他）。 -/
theorem ReflectInputsAgree.widening_excl {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} (hD : ReflectInputsAgree q B E Renv) {fn : FunName} (hw : E.widening fn = true) :
    E.sigOf fn = none ∧ E.accessorOf fn = none ∧ B.testerOf fn = none :=
  ⟨(hD.widenings fn hw).1, (hD.widenings fn hw).2.1, (hD.widenings fn hw).2.2.1⟩

/-- 欄の参照の名前は、幅を広げる変換として扱われない。 -/
theorem ReflectInputsAgree.accessor_not_widening {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} (hD : ReflectInputsAgree q B E Renv) {fn : FunName} {A : FieldRef × DataName × Nat × Ty}
    (ha : E.accessorOf fn = some A) : E.widening fn = false := by
  cases hw : E.widening fn with
  | false => rfl
  | true =>
    have := (hD.widenings fn hw).2.1
    rw [ha] at this
    cases this

end Benitoite.Release.Refinement.Surface
