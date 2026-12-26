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
欄の参照・幅を広げる変換・組込みの欄から得る（下の「型付けの宣言の結果の位置」）。

`@reflect` の関数と欄の参照の分岐では、場合の値の型の位置は、宣言の結果の型の位置を型引数の位置で具体化した位置
（`SortSlot.instTypes`）であり、型付けの結果の型の位置も同じになる（`Tel.reflectResult_slot_instTel`・
`CheckArguments.valsTel_result_slot`）。この一致は、結果の型の最上位が型の構成子の適用（`tapp`）でないことを要する。
`@reflect` の宣言の検査と、data の構成子の欄の変性の検査が、それを保証する（下の「最上位が `tapp` でないことの出所」）。

パイプの右辺が構成子の形と、構成子の呼出し・record の構成と更新・リストの構成の式の値の型の位置は data か list に
固定で、検査の型の位置と構造等号で一致する（下の各節）。 -/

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

/-- 幅を広げる変換の分岐（`@reflect` の関数・判定の関数・欄の参照のどれでもない）: 結果は安全で、場合があれば、名前は
幅を広げる変換で、型引数は無く、全ての場合の値は整数である（引数の場合の直積が空なら、場合は無い）。 -/
theorem reflectCallOut?_widening {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (ht : B.testerOf fn = none) (hs : E.sigOf fn = none) (ha : E.accessorOf fn = none)
    (h : reflectCallOut? B E path (.funName fn ts effs rs) positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧
      ∀ c ∈ o.cases, E.widening fn = true ∧ ts = [] ∧ c.2.2.reflectSlot = .fixed .integer := by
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
  have hint : ∀ xs v, E.funCall? fn ts positions xs = some v →
      E.widening fn = true ∧ ts = [] ∧ v.2.reflectSlot = .fixed .integer := by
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
    · rename_i hwt
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hwt
      obtain ⟨ys, _, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨⟨t, a⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact ⟨hwt.1, hwt.2, reflectWidenTerm?_type hy⟩
    · cases hv
  refine ⟨⟨reflectCombine_safe hsafe.1 (fun _ _ hxs hv => ReflectTermEnv.funCall?_safe hxs hv) hcs, hob⟩, ?_⟩
  exact reflectCombine_type (T := fun a => E.widening fn = true ∧ ts = [] ∧ a.reflectSlot = .fixed .integer) hint hcs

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

/-- 扱いの列の `i` 番目（列が尽きれば写す）の、先頭と残りの列への分解。 -/
theorem ReflectArgPlan.getD_zero (plans : List ReflectArgPlan) :
    plans[0]?.getD .translate = ReflectArgPlan.headOf plans := by
  cases plans <;> rfl

theorem ReflectArgPlan.getD_tail (plans : List ReflectArgPlan) (i : Nat) :
    plans.tail[i]?.getD .translate = plans[i + 1]?.getD .translate := by
  cases plans <;> simp

/-- 式の列の検査（`Types_cons`）の分解: 先頭の式は `.other` の位置で先頭の型で、残りの列は残りの型の列で検査される。 -/
def ReflectChecker.TypesConsSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {path : List Nat} {e : Expr} {es : Exprs} {as : List Ty} {ε : Eff} {g : Guide},
    K.checkTypesAt q rows Δ C Γ Φ R path (.cons e es) as ε g = true →
    ∃ a as' hh ge gs, as = a :: as' ∧ g = .node .Types_cons hh [ge, gs] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 1) es as' ε gs = true

theorem Check.reflectChecker_typesCons : Check.reflectChecker.TypesConsSpec :=
  fun hc => Check.checkTypesAt_cons hc

/-- 引数の列の写しの安全: 列の各式の言明、型の列の検査が切り出す要素の型と案内の支持、計画が写す位置（`.translate`）の
式の断片の条件から。計画が置く位置（`.fixed`。`String.matches` の定数のパターン）と、値を飛ばす経路の値の引数には、
断片の条件・型・案内を求めない。 -/
theorem Exprs.reflectCasesList?_safe_of_reflectTypedFor {K : ReflectChecker} (hT : K.TypesConsSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {E : ReflectTermEnv} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {ε : Eff} {path : List Pred} {skipValues : Bool} :
    (es : Exprs) → (as : List Ty) → (path' : List Nat) → (plans : List ReflectArgPlan) → (g : Guide) →
    (os : List ReflectSlotOut) →
    es.ReflectTypedFor K S B Renv → ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals →
    E.Safe S → (∀ x ∈ path, Pred.TypeArgsSafe S x) → ReflectArgPlan.Safe S plans →
    CheckFormation.CtxSupport q.formation.atoms Γ →
    (∀ r, R = some r → r.Support (· ∈ q.formation.atoms)) →
    q.formation.Sound q.D.core →
    (∀ a ∈ as, a.Support (· ∈ q.formation.atoms)) →
    g.Support q.formation.atoms →
    CheckSource.ExprsSupport q.formation q.B es →
    (∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e →
      plans[i]?.getD .translate = .translate → e.reflectOk Renv false = true) →
    K.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true →
    es.reflectCasesList? B E path skipValues plans g = some os →
    ∀ o ∈ os, ReflectSlotOut.Safe S o
  | .nil, _, _, _, g, os, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
      unfold Exprs.reflectCasesList? at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      intro o ho; cases ho
  | .cons e rest, as, path', plans, g, os, hES, hD, hV, hE, hpath, hp, hΓ, hR, hq, has, hg, hes, hok, hc, h => by
      have hESr : rest.ReflectTypedFor K S B Renv := fun e' he' => hES e' (List.mem_cons_of_mem _ he')
      have hokr : ∀ (i : Nat) (e' : Expr), rest.reflectList[i]? = some e' →
          plans.tail[i]?.getD .translate = .translate → e'.reflectOk Renv false = true := by
        intro i e' he' hpl
        rw [ReflectArgPlan.getD_tail] at hpl
        exact hok (i + 1) e' (by simpa [Exprs.reflectList] using he') hpl
      have hok0 : ReflectArgPlan.headOf plans = .translate → e.reflectOk Renv false = true := by
        intro hh
        exact hok 0 e (by simp [Exprs.reflectList]) (by rw [ReflectArgPlan.getD_zero]; exact hh)
      have hfix : ∀ t a, ReflectArgPlan.headOf plans = .fixed t a →
          ReflectSlotOut.Safe S { cases := reflectTermCases .truth (some t, a) } := fun t a hh =>
        ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
      unfold Exprs.reflectCasesList? at h
      dsimp only at h
      by_cases hsk : (skipValues && e.argValueOf?.isSome) = true
      · simp only [hsk, ↓reduceIte] at h
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
        have hc' : K.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then rest.evaluated else rest) as ε g =
            true := by
          simp only [Bool.and_eq_true] at hsk
          obtain ⟨rfl, hs2⟩ := hsk
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs2
          simpa only [↓reduceIte, Exprs.evaluated_cons, hv] using hc
        have hrest := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT rest as path' plans.tail g os' hESr hD hV hE hpath
          hp.tail hΓ hR hq has hg hes.2 hokr hc' hos
        have hO : ReflectSlotOut.Safe S o := by
          cases hh : ReflectArgPlan.headOf plans with
          | fixed t a => rw [hh] at ho; cases ho; exact hfix t a hh
          | translate => rw [hh] at ho; exact reflectTermOut?_safe hE ho
        intro o' ho'
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact hO
        · exact hrest o' ho'
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
        have hc' : K.checkTypesAt q rows Δ C Γ Φ R path'
            (.cons e (if skipValues then rest.evaluated else rest)) as ε g = true := by
          cases skipValues
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hc
          · have hv : e.argValueOf? = none := by simpa using hsk
            simpa only [↓reduceIte, Exprs.evaluated_cons, hv] using hc
        obtain ⟨a, as', hh, ge, gs', rfl, rfl, hce, hcr⟩ := hT hc'
        obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
        have hgs' : gs = [ge, gs'] := by
          have hc2 : Check.Guide.reflectChildren (.node .Types_cons hh [ge, gs']) [.Types_cons, .Each_cons] 2 =
              some [ge, gs'] := rfl
          rw [hc2] at hgs
          exact (Option.some.inj hgs).symm
        subst hgs'
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
        have hgsup : ge.Support q.formation.atoms ∧ gs'.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact ⟨hg.2.1, hg.2.2.1⟩
        have hrest := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT rest as' (child path' 1) plans.tail gs' os' hESr hD
          hV hE hpath hp.tail hΓ hR hq (fun a' ha' => has a' (List.mem_cons_of_mem _ ha')) hgsup.2 hes.2 hokr hcr hos
        have hO : ReflectSlotOut.Safe S o := by
          cases hh' : ReflectArgPlan.headOf plans with
          | fixed t a' => rw [hh'] at ho; cases ho; exact hfix t a' hh'
          | translate =>
            rw [hh'] at ho
            have hok' : e.reflectOk Renv (decide (Position.other = Position.tail)) = true := by
              have hd : decide (Position.other = Position.tail) = false := by decide
              rw [hd]; exact hok0 hh'
            exact (hES e (List.mem_cons_self ..) q rows Δ C Γ Φ R .other (child path' 0) a ε E path ge o hD hV hE
              hok' ⟨hΓ, hR, has a (List.mem_cons_self ..), hgsup.1, hq⟩ hes.1 hpath hce ho).1
        intro o' ho'
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact hO
        · exact hrest o' ho'

/-- 引数の列の写しの安全（閉じた経路の検査器の版）。 -/
theorem Exprs.reflectCasesList?_safe_of_reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {E : ReflectTermEnv} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {ε : Eff} {path : List Pred} {skipValues : Bool} :
    (es : Exprs) → (as : List Ty) → (path' : List Nat) → (plans : List ReflectArgPlan) → (g : Guide) →
    (os : List ReflectSlotOut) →
    es.ReflectTyped S B Renv → ReflectInputsAgree q B E Renv → ReflectVisibleLocalsAgree Γ E.locals →
    E.Safe S → (∀ x ∈ path, Pred.TypeArgsSafe S x) → ReflectArgPlan.Safe S plans →
    CheckFormation.CtxSupport q.formation.atoms Γ →
    (∀ r, R = some r → r.Support (· ∈ q.formation.atoms)) →
    q.formation.Sound q.D.core →
    (∀ a ∈ as, a.Support (· ∈ q.formation.atoms)) →
    g.Support q.formation.atoms →
    CheckSource.ExprsSupport q.formation q.B es →
    (∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e →
      plans[i]?.getD .translate = .translate → e.reflectOk Renv false = true) →
    Check.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true →
    es.reflectCasesList? B E path skipValues plans g = some os →
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_of_reflectTypedFor Check.reflectChecker_typesCons

/-- 呼出しの引数の列の写し（計画は `reflectArgPlans` が作る列）の版。 -/
theorem Exprs.reflectCasesList?_safe_of_reflectTypedFor_call {K : ReflectChecker} (hT : K.TypesConsSpec)
    {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {E : ReflectTermEnv} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ε : Eff} {path : List Pred} {skipValues : Bool} {f : Expr}
    {positions : List Nat} {es : Exprs} {as : List Ty} {path' : List Nat} {g : Guide} {os : List ReflectSlotOut}
    (hES : es.ReflectTypedFor K S B Renv) (hD : ReflectInputsAgree q B E Renv) (hV : ReflectVisibleLocalsAgree Γ E.locals)
    (hE : E.Safe S) (hpath : ∀ x ∈ path, Pred.TypeArgsSafe S x)
    (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ) (hR : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (hq : q.formation.Sound q.D.core) (has : ∀ a ∈ as, a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hes : CheckSource.ExprsSupport q.formation q.B es)
    (hok : ∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e →
      (reflectArgPlans f positions es.reflectList)[i]?.getD .translate = .translate → e.reflectOk Renv false = true)
    (hc : K.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true)
    (h : es.reflectCasesList? B E path skipValues (reflectArgPlans f positions es.reflectList) g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_of_reflectTypedFor hT es as path' _ g os hES hD hV hE hpath
    (reflectArgPlans_safe S f positions es.reflectList) hΓ hR hq has hg hes hok hc h

/-- 呼出しの引数の列の写しの版（閉じた経路の検査器）。 -/
theorem Exprs.reflectCasesList?_safe_of_reflectTyped_call {S : List SortSlot} {B : ReflectBodyEnv}
    {Renv : ReflectEnv} {E : ReflectTermEnv} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ε : Eff} {path : List Pred} {skipValues : Bool} {f : Expr}
    {positions : List Nat} {es : Exprs} {as : List Ty} {path' : List Nat} {g : Guide} {os : List ReflectSlotOut}
    (hES : es.ReflectTyped S B Renv) (hD : ReflectInputsAgree q B E Renv) (hV : ReflectVisibleLocalsAgree Γ E.locals)
    (hE : E.Safe S) (hpath : ∀ x ∈ path, Pred.TypeArgsSafe S x)
    (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ) (hR : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (hq : q.formation.Sound q.D.core) (has : ∀ a ∈ as, a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hes : CheckSource.ExprsSupport q.formation q.B es)
    (hok : ∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e →
      (reflectArgPlans f positions es.reflectList)[i]?.getD .translate = .translate → e.reflectOk Renv false = true)
    (hc : Check.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true)
    (h : es.reflectCasesList? B E path skipValues (reflectArgPlans f positions es.reflectList) g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_of_reflectTypedFor_call Check.reflectChecker_typesCons hES hD hV hE hpath hΓ hR hq has hg
    hes hok hc h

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

/-! ## 呼出しの引数の断片の条件

呼出しとパイプの断片の条件（`Expr.reflectOk`）から、引数の列の計画（`reflectArgPlans`）が写す位置（`.translate`）の式の
断片の条件を得る。`String.matches` の断片の条件はパターンの位置（仮引数の位置 `1`）の判定を省き、その位置の式が定数の
パターン（`reflectPatternConstant?`）であることを求める（`reflectPrimArgsOk`）。計画はその位置に定数の文字列を置く
（`.fixed`）ので、二つの条件は同じ位置を省く。 -/

/-- 式の列の断片の条件は、列の全ての式の断片の条件である。 -/
theorem Exprs.reflectOk_get {Renv : ReflectEnv} : (es : Exprs) → es.reflectOk Renv = true →
    ∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e → e.reflectOk Renv false = true
  | .nil, _, i, e, he => by simp [Exprs.reflectList] at he
  | .cons e' rest, h, i, e, he => by
      simp only [Exprs.reflectOk, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [Exprs.reflectList, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he; exact h.1
      | succ i =>
        exact Exprs.reflectOk_get rest h.2 i e (by simpa [Exprs.reflectList] using he)

/-- 位置 `skip` を省く式の列の断片の条件は、位置が `skip` でない式の断片の条件である。 -/
theorem Exprs.reflectOkExcept_get {Renv : ReflectEnv} {skip : Nat} : (es : Exprs) → (ks : List Nat) →
    Exprs.reflectOkExcept Renv skip es ks = true →
    ∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e → ks[i]? ≠ some skip → e.reflectOk Renv false = true
  | .nil, _, _, i, e, he, _ => by simp [Exprs.reflectList] at he
  | .cons e' rest, k :: ks, h, i, e, he, hk => by
      simp only [Exprs.reflectOkExcept, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      cases i with
      | zero =>
        simp only [Exprs.reflectList, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        rcases h.1 with hks | hok
        · exact absurd (by rw [hks]; rfl) hk
        · exact hok
      | succ i =>
        exact Exprs.reflectOkExcept_get rest ks h.2 i e (by simpa [Exprs.reflectList] using he) (by simpa using hk)
  | .cons e' rest, [], h, i, e, he, _ => by
      simp only [Exprs.reflectOkExcept, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [Exprs.reflectList, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he; exact h.1
      | succ i =>
        exact Exprs.reflectOkExcept_get rest [] h.2 i e (by simpa [Exprs.reflectList] using he) (by simp)

/-- `String.matches` の断片の条件を満たす引数の列では、仮引数の位置 `1` に書いた式は定数のパターンである（位置の列は
`[0, 1]` か `[1, 0]` なので、位置 `1` の引数は一つ）。 -/
theorem reflectPrimArgsOk_matches_pattern {positions : List Nat} {srcs : List Expr}
    (h : reflectPrimArgsOk "String.matches" positions srcs = true) {i : Nat} {e : Expr}
    (hk : positions[i]? = some 1) (he : srcs[i]? = some e) : e.reflectPatternConstant?.isSome = true := by
  unfold reflectPrimArgsOk at h
  simp only [show ("String.matches" == "String.charactersIn") = false from rfl, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true] at h
  split at h
  · rename_i pat hord
    unfold reflectArgsInOrder at hord
    split at hord
    · rename_i hlen
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      obtain ⟨hl1, hl2⟩ := hlen
      match positions, srcs, hl1, hl2 with
      | [a, b], [s0, s1], _, _ =>
        simp only [List.range, List.range.loop, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind] at hord
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk he
          subst hk he
          by_cases hb0 : b = 0
          · subst hb0
            simp [List.idxOf?, List.findIdx?_cons] at hord
            obtain ⟨-, rfl⟩ := hord
            exact h
          · simp [List.idxOf?, List.findIdx?_cons, hb0] at hord
        | succ i =>
          cases i with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk he
            subst hk he
            by_cases ha1 : a = 1
            · subst ha1
              simp [List.idxOf?, List.findIdx?_cons] at hord
            · by_cases ha0 : a = 0
              · subst ha0
                simp [List.idxOf?, List.findIdx?_cons] at hord
                obtain ⟨-, rfl⟩ := hord
                exact h
              · simp [List.idxOf?, List.findIdx?_cons, ha0, ha1] at hord
          | succ i => simp at hk
    · cases hord
  · cases h

/-- 呼出しの断片の条件から、計画が写す位置の引数の断片の条件を得る。 -/
theorem Expr.reflectOk_call_args {Renv : ReflectEnv} {tail : Bool} {f : Expr} {labels : List (Option String)}
    {positions : List Nat} {es : Exprs} (h : (Expr.call f labels positions es).reflectOk Renv tail = true) :
    ∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e →
      (reflectArgPlans f positions es.reflectList)[i]?.getD .translate = .translate → e.reflectOk Renv false = true := by
  intro i e he hpl
  cases f with
  | funName fn ts effs rs =>
    simp only [Expr.reflectOk, Bool.and_eq_true] at h
    exact Exprs.reflectOk_get es h.2 i e he
  | primName b ts effs rs =>
    simp only [Expr.reflectOk, Bool.and_eq_true] at h
    obtain ⟨⟨_, hargs⟩, hrest⟩ := h
    by_cases hm : b = "String.matches"
    · subst hm
      simp only [beq_self_eq_true, ↓reduceIte] at hrest
      refine Exprs.reflectOkExcept_get es positions hrest i e he ?_
      intro hk
      have hc := reflectPrimArgsOk_matches_pattern hargs hk he
      obtain ⟨str, hstr⟩ := Option.isSome_iff_exists.mp hc
      have hz : (positions.zip es.reflectList)[i]? = some (1, e) := by
        rw [List.getElem?_zip_eq_some]; exact ⟨hk, he⟩
      simp only [reflectArgPlans, beq_self_eq_true, ↓reduceIte, List.getElem?_map, hz, Option.map_some,
        Option.getD_some, hstr] at hpl
      cases hpl
    · have hne : (b == "String.matches") = false := by simpa using hm
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrest
      exact Exprs.reflectOk_get es hrest i e he
  | _ => simp [Expr.reflectOk] at h

/-- パイプの右辺の呼出しの断片の条件から、左辺の断片の条件と、計画が写す位置の引数の断片の条件を得る。 -/
theorem Expr.reflectOk_pipe_call_args {Renv : ReflectEnv} {tail : Bool} {l f : Expr} {labels : List (Option String)}
    {positions : List Nat} {es : Exprs}
    (h : (Expr.pipe l (.call f labels positions es)).reflectOk Renv tail = true) :
    l.reflectOk Renv false = true ∧ ∀ (i : Nat) (e : Expr), es.reflectList[i]? = some e →
      (reflectArgPlans f positions es.reflectList)[i]?.getD .translate = .translate → e.reflectOk Renv false = true := by
  cases f with
  | funName fn ts effs rs =>
    simp only [Expr.reflectOk, Bool.and_eq_true] at h
    exact ⟨h.1.2, fun i e he _ => Exprs.reflectOk_get es h.2 i e he⟩
  | primName b ts effs rs =>
    simp only [Expr.reflectOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hargs⟩, hl⟩, hrest⟩ := h
    refine ⟨hl, fun i e he hpl => ?_⟩
    by_cases hm : b = "String.matches"
    · subst hm
      simp only [beq_self_eq_true, ↓reduceIte] at hrest
      refine Exprs.reflectOkExcept_get es positions hrest i e he ?_
      intro hk
      have hc := reflectPrimArgsOk_matches_pattern (i := i + 1) hargs (by simpa using hk) (by simpa using he)
      obtain ⟨str, hstr⟩ := Option.isSome_iff_exists.mp hc
      have hz : (positions.zip es.reflectList)[i]? = some (1, e) := by
        rw [List.getElem?_zip_eq_some]; exact ⟨hk, he⟩
      simp only [reflectArgPlans, beq_self_eq_true, ↓reduceIte, List.getElem?_map, hz, Option.map_some,
        Option.getD_some, hstr] at hpl
      cases hpl
    · have hne : (b == "String.matches") = false := by simpa using hm
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrest
      exact Exprs.reflectOk_get es hrest i e he
  | _ => simp [Expr.reflectOk] at h

/-- パイプの右辺が名前のとき、断片の条件は左辺の断片の条件を含む。 -/
theorem Expr.reflectOk_pipe_name {Renv : ReflectEnv} {tail : Bool} {l rhs : Expr}
    (hr : (∃ fn ts effs rs, rhs = .funName fn ts effs rs) ∨ (∃ b ts effs rs, rhs = .primName b ts effs rs))
    (h : (Expr.pipe l rhs).reflectOk Renv tail = true) : l.reflectOk Renv false = true := by
  rcases hr with ⟨fn, ts, effs, rs, rfl⟩ | ⟨b, ts, effs, rs, rfl⟩
  · simp only [Expr.reflectOk, Bool.and_eq_true] at h; exact h.2
  · simp only [Expr.reflectOk, Bool.and_eq_true] at h; exact h.2

/-- パイプの右辺が構成子の呼出しのとき、断片の条件は左辺と引数の列の断片の条件である。 -/
theorem Expr.reflectOk_pipe_conCall {Renv : ReflectEnv} {tail : Bool} {l : Expr} {c : ConName} {ts : List Ty}
    {es : Exprs} (h : (Expr.pipe l (.conCall c ts es)).reflectOk Renv tail = true) :
    l.reflectOk Renv false = true ∧ es.reflectOk Renv = true := by
  simp only [Expr.reflectOk, Bool.and_eq_true] at h; exact h

/-! ## 組込みの結果の sort -/

private theorem lookup_mem {α β : Type} [BEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) :
    ∃ k, (k, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self ..⟩
    · obtain ⟨k', hk⟩ := ih h; exact ⟨k', List.mem_cons_of_mem _ hk⟩

/-- 写しが扱う組込みの結果の sort は、整数か真偽値の固定の sort である。 -/
theorem reflectPrimResultSlot_fixed {b : PrimName} {slot : SortSlot} (h : reflectPrimResultSlot b = some slot) :
    slot = .fixed .integer ∨ slot = .fixed .boolean := by
  obtain ⟨k, hk⟩ := lookup_mem h
  have hall : ∀ e ∈ reflectPrimResultSlots, e.2 = .fixed .integer ∨ e.2 = .fixed .boolean := by decide
  exact hall _ hk

/-! ## 固定の sort と型の具体化

型付けの呼出しの規則は、宣言の依存列を型引数・範囲・値で具体化し、具体化した依存列の結果の型を、検査の型への部分型で
照らす。固定の sort（`Ty.sort? = some s`）は、これらの代入と正規化で変わらない。 -/

theorem Ty.sortSlot_fixed_iff {a : Ty} {s : «Sort»} : a.sortSlot = .fixed s ↔ a.sort? = some s := by
  unfold Ty.sortSlot
  cases a.sort? <;> simp

/-- 型変数を残す位置が固定の sort であることは、型の sort があることと同じである。 -/
theorem Ty.reflectSlot_fixed_iff : (a : Ty) → {s : «Sort»} → (a.reflectSlot = .fixed s ↔ a.sort? = some s)
  | .tvar i, s => by simp [Ty.reflectSlot, Ty.sort?]
  | .refined a p, s => by
      show a.reflectSlot = .fixed s ↔ a.sort? = some s
      exact Ty.reflectSlot_fixed_iff a
  | .base _, _ | .opaque .., _ | .data .., _ | .list .., _ | .fn .., _ | .reference .., _ | .lazy .., _
  | .cont .., _ | .map .., _ | .set .., _ | .bytes, _ | .dict .., _ | .tapp .., _ | .ctor .., _
  | .dependentFn .., _ | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern .., _ => Ty.sortSlot_fixed_iff

/-- 依存列の結果の型。 -/
def _root_.Benitoite.Release.Refinement.Tel.reflectResult : Tel → Ty
  | .done r _ => r
  | .param _ _ t => t.reflectResult

theorem Tel.reflectResult_signatureTel : (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) →
    (signatureTel ns ps r e).reflectResult = r
  | n :: ns, a :: ps, r, e => by
      simp only [signatureTel, Tel.reflectResult]; exact Tel.reflectResult_signatureTel ns ps r e
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

theorem Tel.reflectResult_sort_rawBind {s : «Sort»} : (t : Tel) → (θ : SubstEnv) →
    t.reflectResult.sort? = some s → (Tel.rawBind θ t).reflectResult.sort? = some s
  | .done r e, θ, h => by simp only [Tel.rawBind, Tel.reflectResult] at h ⊢; exact Ty.hasSort_rawBind h θ
  | .param n a t, θ, h => by
      simp only [Tel.rawBind, Tel.reflectResult] at h ⊢; exact Tel.reflectResult_sort_rawBind t θ.up h

theorem Tel.reflectResult_sort_norm {s : «Sort»} : (t : Tel) →
    t.reflectResult.sort? = some s → (Tel.norm t).reflectResult.sort? = some s
  | .done r e, h => by simp only [Tel.norm, Tel.reflectResult] at h ⊢; exact (Ty.hasSort_norm r s).mpr h
  | .param n a t, h => by simp only [Tel.norm, Tel.reflectResult] at h ⊢; exact Tel.reflectResult_sort_norm t h

theorem Tel.reflectResult_sort_normWith {s : «Sort»} (atoms : List Atom) : (t : Tel) →
    t.reflectResult.sort? = some s → (Tel.normWith atoms t).reflectResult.sort? = some s
  | .done r e, h => by
      simp only [Tel.normWith, Tel.reflectResult] at h ⊢
      rw [← Ty.reflectSlot_fixed_iff, Ty.reflectSlot_normWith, Ty.reflectSlot_fixed_iff]; exact h
  | .param n a t, h => by
      simp only [Tel.normWith, Tel.reflectResult] at h ⊢; exact Tel.reflectResult_sort_normWith atoms t h

theorem Tel.reflectResult_sort_rawMapRanges {s : «Sort»} (ρ : Nat → RangeIx) : (t : Tel) →
    t.reflectResult.sort? = some s → (Tel.rawMapRanges ρ t).reflectResult.sort? = some s
  | .done r e, h => by
      simp only [Tel.rawMapRanges, Tel.reflectResult] at h ⊢; rw [Ty.sort?_rawMapRanges]; exact h
  | .param n a t, h => by
      simp only [Tel.rawMapRanges, Tel.reflectResult] at h ⊢; exact Tel.reflectResult_sort_rawMapRanges ρ t h

theorem Tel.reflectResult_sort_shiftV {s : «Sort»} : (t : Tel) → (k c : Nat) →
    t.reflectResult.sort? = some s → (Tel.shiftV k c t).reflectResult.sort? = some s
  | .done r e, k, c, h => by
      simp only [Tel.shiftV, Tel.reflectResult] at h ⊢; rw [Ty.sort?_shiftV]; exact h
  | .param n a t, k, c, h => by
      simp only [Tel.shiftV, Tel.reflectResult] at h ⊢; exact Tel.reflectResult_sort_shiftV t k (c + 1) h

/-- 型引数の具体化（`CheckFormation.instTel`）と範囲の具体化（`CheckArguments.functionRangeTel`）は、依存列の結果の型の
固定の sort を変えない。 -/
theorem Tel.reflectResult_sort_instTel {s : «Sort»} (q : CheckFormation.Input) (t : Tel) (ts : List Ty)
    (es : List Eff) (h : t.reflectResult.sort? = some s) :
    (CheckFormation.instTel q t ts es).reflectResult.sort? = some s :=
  Tel.reflectResult_sort_normWith _ _ (Tel.reflectResult_sort_rawBind _ _ h)

theorem Tel.reflectResult_sort_functionRangeTel {s : «Sort»} (q : CheckFormation.Input) (rs : List RangeExpr)
    (t : Tel) (h : t.reflectResult.sort? = some s) :
    (CheckArguments.functionRangeTel q rs t).reflectResult.sort? = some s := by
  unfold CheckArguments.functionRangeTel
  split
  · exact h
  · exact Tel.reflectResult_sort_normWith _ _ (Tel.reflectResult_sort_rawBind _ _ h)

/-- 直接の頭の探索（`CheckArguments.head`）が関数の名前に返す依存列は、関数の宣言の依存列を範囲と型引数で具体化した
依存列である。 -/
theorem CheckArguments.head_funName_tel {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel} {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ∃ rs fd, D.funs f = some fd ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q rs fd.tel) ts es := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs] at h
    cases hf : D.funs f with
    | none => simp [hf] at h
    | some fd =>
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
      split at h2
      · cases h2; exact ⟨rs, fd, rfl, rfl⟩
      · cases h2

/-- 直接の頭の探索が組込みの名前に返す依存列は、組込みの署名の依存列を範囲と型引数で具体化した依存列である。 -/
theorem CheckArguments.head_primName_tel {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {b : PrimName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel} {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.primName b ts es xs) g = some (t, ds)) :
    ∃ rs sg, B.sig b = some sg ∧
      t = CheckFormation.instTel q (CheckFormation.instRangeTel q rs sg.tel) ts es := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs] at h
    cases hb : B.sig b with
    | none => simp [hb] at h
    | some sg =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
      split at h2
      · cases h2; exact ⟨rs, sg, rfl, rfl⟩
      · cases h2

/-! ## 呼出しの規則の検査の成功の形 -/

/-- 直接の呼出しの規則（`E_CallDirect`）の検査の成功の形: 頭の探索、値でない引数の列の型の検査、依存列の具体化、結果の
型から検査の型への部分型。 -/
theorem Check.checkExprAt_callDirect {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node .E_CallDirect h gs) =
      true) :
    ∃ ga t ds vs, gs = [ga] ∧ Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated (h.tys 0) ε ga = true ∧
      Check.valsTel q C Γ (h.tys 0).length (bindParams Γ (h.tys 0)) (liftMany (h.tys 0).length Φ) path vs
        (Tel.shiftV (h.tys 0).length 0 t) (h.ty 0) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ (h.tys 0)) (liftMany (h.tys 0).length Φ) h 0 (h.ty 0)
        (a.shiftV (h.tys 0).length 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨ga, t, ds, _, rfl, hh, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-! ## 型の構造等号と sort -/

/-- 構造等号（`tyEqWith`）は、範囲の対象でない型の sort を保つ（支持を求めない。等しい型は最上位の構成子が同じで、
基の型は同じ型）。 -/
theorem tyEqWith_sort (atoms : List Atom) {x : «Sort»} (hx : ∀ k, x ≠ .target k) :
    (a b : Ty) → tyEqWith atoms a b = true → a.sort? = some x → b.sort? = some x
  | .refined a p, b, h, hs => by
      cases b
      case refined b q =>
        simp only [tyEqWith, Bool.and_eq_true] at h
        exact tyEqWith_sort atoms hx a b h.1 hs
      all_goals nomatch h
  | .base u, b, h, hs => by
      cases b
      case base v =>
        simp only [tyEqWith, decide_eq_true_eq] at h
        have huv : u = v := BaseTy.rank_injective (Nat.compare_eq_eq.mp h)
        subst huv; exact hs
      all_goals nomatch h
  | .list _, b, h, hs | .bytes, b, h, hs | .map _ _, b, h, hs | .set _, b, h, hs | .data _ _, b, h, hs => by
      cases b
      all_goals first | exact hs | nomatch h
  | .scoped _ k _, _, _, hs => by
      simp only [Ty.sort?, Option.some.injEq] at hs
      exact absurd hs.symm (hx k)
  | .opaque .., _, _, hs | .fn .., _, _, hs | .tvar _, _, _, hs | .reference _, _, _, hs | .lazy _, _, _, hs
  | .cont .., _, _, hs | .dict .., _, _, hs | .tapp .., _, _, hs | .ctor _, _, _, hs | .dependentFn _, _, _, hs
  | .external .., _, _, hs | .pathBases, _, _, hs | .scopePattern _, _, _, hs => by
      simp [Ty.sort?] at hs

/-- 実引数で依存列を順に具体化する検査（`CheckArguments.valsTel`）が通れば、照らす結果の型 `r` は、依存列の結果の型の
（範囲の対象でない）固定の sort を持つ（値の代入と正規化は sort を変えず、最後の結果の型と `r` は構造等号で等しい）。 -/
theorem CheckArguments.valsTel_result_sort {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {s : «Sort»}
    (hx : ∀ k, s ≠ .target k) :
    (path : List Nat) → (vs : List Val) → (t : Tel) → (r : Ty) → (e : Eff) → (gs : List ElemGuide) →
    CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path vs t r e gs = true →
    t.reflectResult.sort? = some s → r.sort? = some s
  | path, [], .done a f, r, e, [], h, hs => by
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      exact tyEqWith_sort q.atoms hx a r h.1 hs
  | path, v :: vs, .param n a rest, r, e, .mk b g c :: gs, h, hs => by
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      exact CheckArguments.valsTel_result_sort hx (path ++ [2]) vs (CheckFormation.bindValueTel q v rest) r e gs
        h.2.2.2 (Tel.reflectResult_sort_normWith _ _ (Tel.reflectResult_sort_rawBind _ _ hs))
  | _, [], .param .., _, _, _, h, _ => by simp [CheckArguments.valsTel] at h
  | _, [], .done .., _, _, _ :: _, h, _ => by simp [CheckArguments.valsTel] at h
  | _, _ :: _, .done .., _, _, _, h, _ => by simp [CheckArguments.valsTel] at h
  | _, _ :: _, .param .., _, _, [], h, _ => by simp [CheckArguments.valsTel] at h

/-- 呼ぶ値の型付けの宣言の結果の型が固定の sort `s` を持つこと（関数は `q.D.funs`、組込みは `q.B.sig`）。 -/
def CalleeRetSort (q : Check.Input) (f : Expr) (s : «Sort») : Prop :=
  match f with
  | .funName fn _ _ _ => ∀ d : FunDecl, q.D.funs fn = some d → d.ret.sort? = some s
  | .primName b _ _ _ => ∀ sg : PrimSig, q.B.sig b = some sg → sg.ret.sort? = some s
  | _ => False

/-- 頭の探索が返す依存列の結果の型は、呼ぶ値の宣言の結果の型の固定の sort を持つ。 -/
theorem Check.head_result_sort {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {f : Expr} {h : Hints} {i : Nat} {t : Tel} {ds : List DictEv} {s : «Sort»}
    (hh : Check.head q rows C Γ path f h i = some (t, ds)) (hf : CalleeRetSort q f s) :
    t.reflectResult.sort? = some s := by
  unfold Check.head at hh
  cases f with
  | funName fn ts es xs =>
    obtain ⟨rs, fd, hfd, rfl⟩ := CheckArguments.head_funName_tel hh
    refine Tel.reflectResult_sort_instTel _ _ _ _ (Tel.reflectResult_sort_functionRangeTel _ _ _ ?_)
    rw [FunDecl.tel, Tel.reflectResult_signatureTel]
    exact hf fd hfd
  | primName b ts es xs =>
    obtain ⟨rs, sg, hsg, rfl⟩ := CheckArguments.head_primName_tel hh
    refine Tel.reflectResult_sort_instTel _ _ _ _
      (Tel.reflectResult_sort_normWith _ _ (Tel.reflectResult_sort_rawBind _ _ ?_))
    rw [PrimSig.tel, Tel.reflectResult_signatureTel]
    exact hf sg hsg
  | _ => exact hf.elim

/-- 直接の呼出しの規則で、呼ぶ値の宣言の結果の型が固定の sort `s` を持てば、検査の型の位置は `s` へ一方向に対応する
（観測を持つ位置なら `s`）。 -/
theorem Check.callDirect_fixed_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide} {s : «Sort»}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hf : CalleeRetSort q f s) (hx : ∀ k, s ≠ .target k)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node .E_CallDirect h gs) =
      true) :
    SlotCompatible (.fixed s) a.reflectSlot := by
  obtain ⟨ga, t, ds, vs, rfl, hhd, _, hv, hsub⟩ := Check.checkExprAt_callDirect hc
  have hr : (h.ty 0).sort? = some s :=
    CheckArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
      (Tel.reflectResult_sort_shiftV _ _ _ (Check.head_result_sort hhd hf))
  have ha' : (a.shiftV (h.tys 0).length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 0) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 0)).mpr hr] at hle
  exact hle

/-! ## 呼出しの写しの分岐の値の型（共通の形）

呼出しの写しの全ての場合の値の型は、次のどれかである。
- 固定の sort（整数か真偽値）で、呼ぶ値の型付けの宣言の結果の型も同じ sort を持つ（判定の関数・幅を広げる変換・
  `String.charactersIn`・ほかの組込み）。
- `@reflect` の関数の宣言の結果の型の篩を消して型引数で具体化した型。
- 欄の型の篩を消して型引数で具体化した型。 -/

theorem reflectCallOut?_typed {S : List SortSlot} {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} {path : List Pred} {f : Expr} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut} (hD : ReflectInputsAgree q B E Renv)
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (h : reflectCallOut? B E path f positions srcs os = some o) :
    ReflectSlotOut.Safe S o ∧ ∀ c ∈ o.cases,
      (∃ s, c.2.2.reflectSlot = .fixed s ∧ (s = .integer ∨ s = .boolean) ∧ CalleeRetSort q f s) ∨
      (∃ fn ts effs rs sig, f = .funName fn ts effs rs ∧ E.sigOf fn = some sig ∧
        sig.ret.erase.inst (ts.map Ty.erase) = some c.2.2) ∨
      (∃ fn ts effs rs r dn n fty, f = .funName fn ts effs rs ∧ E.accessorOf fn = some (r, dn, n, fty) ∧
        fty.erase.inst (ts.map Ty.erase) = some c.2.2) := by
  cases f with
  | funName fn ts effs rs =>
    cases hs : E.sigOf fn with
    | some sig =>
      obtain ⟨hsafe, hty⟩ := reflectCallOut?_reflect hpath hos hs h
      exact ⟨hsafe, fun c hc => .inr (.inl ⟨fn, ts, effs, rs, sig, rfl, hs, hty c hc⟩)⟩
    | none =>
      cases ht : B.testerOf fn with
      | some cn =>
        obtain ⟨hsafe, hty⟩ := reflectCallOut?_tester hpath hos ht hs h
        refine ⟨hsafe, fun c hc => .inl ⟨.boolean, hty c hc, .inr rfl, ?_⟩⟩
        intro d hd
        obtain ⟨_, cd, _, hf⟩ := hD.testers fn cn ht
        rw [hf] at hd; cases hd
        exact (Ty.reflectSlot_fixed_iff _).mp (testerDecl_ret_slot cn cd)
      | none =>
        cases ha : E.accessorOf fn with
        | some A =>
          obtain ⟨r, dn, n, fty⟩ := A
          obtain ⟨hsafe, hty⟩ := reflectCallOut?_accessor hpath hos ht hs ha (hD.accessor_not_widening ha) h
          exact ⟨hsafe, fun c hc => .inr (.inr ⟨fn, ts, effs, rs, r, dn, n, fty, rfl, ha, hty c hc⟩)⟩
        | none =>
          obtain ⟨hsafe, hty⟩ := reflectCallOut?_widening hpath hos ht hs ha h
          refine ⟨hsafe, fun c hc => .inl ⟨.integer, (hty c hc).2.2, .inl rfl, ?_⟩⟩
          intro d hd
          exact (Ty.reflectSlot_fixed_iff _).mp (hD.widening_ret (hty c hc).1 hd)
  | primName b ts effs rs =>
    by_cases hb : b = "String.charactersIn"
    · subst hb
      obtain ⟨hsafe, hty⟩ := reflectCallOut?_charactersIn hpath hos h
      refine ⟨hsafe, fun c hc => .inl ⟨.boolean, hty c hc, .inr rfl, ?_⟩⟩
      intro sg hsg
      exact (Ty.reflectSlot_fixed_iff _).mp (hD.prim_ret rfl hsg)
    · obtain ⟨hsafe, hty⟩ := reflectCallOut?_prim hpath hos hb h
      refine ⟨hsafe, fun c hc => ?_⟩
      have hslot := hty c hc
      rcases reflectPrimResultSlot_fixed hslot with he | he
      · refine .inl ⟨.integer, he, .inl rfl, ?_⟩
        intro sg hsg
        exact (Ty.reflectSlot_fixed_iff _).mp ((hD.prim_ret hslot hsg).trans he)
      · refine .inl ⟨.boolean, he, .inr rfl, ?_⟩
        intro sg hsg
        exact (Ty.reflectSlot_fixed_iff _).mp ((hD.prim_ret hslot hsg).trans he)
  | _ => simp [reflectCallOut?] at h

/-! ## 型の具体化と sort の位置

`@reflect` の関数と欄の参照の分岐の場合の値の型（宣言の型の篩を消して型引数で具体化した型）の sort の位置を、型付けの
頭の探索の依存列の具体化の位置と結ぶ。どちらも、宣言の型の位置の型変数 `tvar i` を型引数 `ts[i]` の位置に替えた位置
（`SortSlot.instTypes`）であり、宣言の型の最上位が `tapp` でないことを要する（`Ty.NoTopApp`）。 -/

/-- 型引数の列で、位置の型変数を具体化する（`typeEnvAt 0` と同じく、範囲の外の番号は列の長さだけ下げる）。 -/
def _root_.Benitoite.Release.Refinement.SortSlot.instTypes (ts : List Ty) (s : SortSlot) : SortSlot :=
  s.mapTVar fun i => match ts[i]? with
    | some t => t.reflectSlot
    | none => .tvar (i - ts.length)

/-- 写しの具体化（`ErasedTy.inst`）の位置は、宣言の型の位置の具体化である。 -/
theorem ErasedTy.reflectSlot_of_inst {ts : List Ty} {a : Ty} {c : ErasedTy}
    (h : a.erase.inst (ts.map Ty.erase) = some c) : c.reflectSlot = a.reflectSlot.instTypes ts := by
  rw [← ErasedTy.reflectSlot_erase a]
  generalize a.erase = x at h ⊢
  cases x with
  | tvar i =>
    simp only [ErasedTy.inst, List.getElem?_map] at h
    cases ht : ts[i]? with
    | none => rw [ht] at h; cases h
    | some t =>
      rw [ht] at h
      cases h
      show t.erase.reflectSlot = _
      simp only [SortSlot.instTypes, ErasedTy.reflectSlot, SortSlot.mapTVar, ht]
      exact ErasedTy.reflectSlot_erase t
  | sort s => simp only [ErasedTy.inst, Option.some.injEq] at h; subst h; rfl
  | data d args =>
    simp only [ErasedTy.inst] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | list a =>
    simp only [ErasedTy.inst] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | map k v =>
    simp only [ErasedTy.inst] at h
    obtain ⟨_, _, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h'; rfl
  | set a =>
    simp only [ErasedTy.inst] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | other => simp only [ErasedTy.inst, Option.some.injEq] at h; subst h; rfl

/-- 型の同時置換は、最上位が `tapp` でない型の位置の型変数を、像の型の位置に替える。 -/
theorem Ty.reflectSlot_rawBind (θ : SubstEnv) :
    (a : Ty) → a.NoTopApp → (a.rawBind θ).reflectSlot = a.reflectSlot.mapTVar fun i => (θ.types i).reflectSlot
  | .refined a _, h => by
      show (a.rawBind θ).reflectSlot = a.reflectSlot.mapTVar _
      exact Ty.reflectSlot_rawBind θ a (fun i as hs => h i as (by simpa only [Ty.core] using hs))
  | .tvar _, _ => rfl
  | .tapp i as, h => absurd rfl (h i as)
  | .base b, _ => by cases b <;> rfl
  | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .reference _, _ | .lazy _, _ | .cont .., _ | .map .., _
  | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _ | .external .., _ | .scoped .., _
  | .pathBases, _ | .scopePattern _, _ => rfl

/-- 型変数を替えない同時置換（値の代入・範囲の具体化）は、型の位置を変えない。 -/
theorem Ty.reflectSlot_rawBind_tvar {θ : SubstEnv} (hθ : ∀ i, θ.types i = .tvar i) :
    (a : Ty) → (a.rawBind θ).reflectSlot = a.reflectSlot
  | .refined a _ => Ty.reflectSlot_rawBind_tvar hθ a
  | .tvar i => by show (θ.types i).reflectSlot = _; rw [hθ]
  | .tapp i as => by show (rawApply (θ.types i) _).reflectSlot = _; rw [hθ]; rfl
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .list _ | .fn .. | .reference _ | .lazy _ | .cont .. | .map .. | .set _ | .bytes
  | .dict .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases | .scopePattern _ => rfl

theorem Ty.noTopApp_rawBind_tvar {θ : SubstEnv} (hθ : ∀ i, θ.types i = .tvar i) :
    (a : Ty) → a.NoTopApp → (a.rawBind θ).NoTopApp
  | .refined a _, h => fun i as hs =>
      Ty.noTopApp_rawBind_tvar hθ a (fun i as h' => h i as (by simpa only [Ty.core] using h')) i as
        (by simpa only [Ty.rawBind, Ty.core] using hs)
  | .tvar j, _ => by intro i as hs; simp only [Ty.rawBind, hθ] at hs; simp [Ty.core] at hs
  | .tapp i as, h => absurd rfl (h i as)
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [Ty.rawBind, Ty.core] at hs

theorem Ty.noTopApp_normWith (s : List Atom) : (a : Ty) → a.NoTopApp → (a.normWith s).NoTopApp
  | .refined a p, h => by
      intro i as hs
      have hs' : (a.normWith s).core = .tapp i as := by
        rw [← hs]
        show _ = (Ty.refineNorm (a.normWith s) p).core
        rw [Ty.core_refineNorm]
      exact Ty.noTopApp_normWith s a (fun i as h' => h i as (by simpa only [Ty.core] using h')) i as hs'
  | .dependentFn t, _ => by
      intro i as hs
      change (Ty.foldFnWith s (Tel.normWith s t)).core = _ at hs
      unfold Ty.foldFnWith at hs
      split at hs <;> simp [Ty.core] at hs
  | .tapp i as, h => absurd rfl (h i as)
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [Ty.normWith, Ty.core] at hs

theorem Ty.noTopApp_shiftV (k c : Nat) : (a : Ty) → a.NoTopApp → (a.shiftV k c).NoTopApp
  | .refined a _, h => fun i as hs =>
      Ty.noTopApp_shiftV k c a (fun i as h' => h i as (by simpa only [Ty.core] using h')) i as
        (by simpa only [Ty.shiftV, Ty.core] using hs)
  | .tapp i as, h => absurd rfl (h i as)
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [Ty.shiftV, Ty.core] at hs

theorem Tel.reflectResult_slot_rawBind_tvar : (t : Tel) → (θ : SubstEnv) → (∀ i, θ.types i = .tvar i) →
    (Tel.rawBind θ t).reflectResult.reflectSlot = t.reflectResult.reflectSlot ∧
      (t.reflectResult.NoTopApp → (Tel.rawBind θ t).reflectResult.NoTopApp)
  | .done r e, θ, hθ => by
      simp only [Tel.rawBind, Tel.reflectResult]
      exact ⟨Ty.reflectSlot_rawBind_tvar hθ r, Ty.noTopApp_rawBind_tvar hθ r⟩
  | .param n a t, θ, hθ => by
      simp only [Tel.rawBind, Tel.reflectResult]
      exact Tel.reflectResult_slot_rawBind_tvar t θ.up (fun i => by simp [SubstEnv.up_types, hθ, Ty.shiftV])

theorem Tel.reflectResult_slot_normWith (s : List Atom) : (t : Tel) →
    (Tel.normWith s t).reflectResult.reflectSlot = t.reflectResult.reflectSlot ∧
      (t.reflectResult.NoTopApp → (Tel.normWith s t).reflectResult.NoTopApp)
  | .done r e => by
      simp only [Tel.normWith, Tel.reflectResult]
      exact ⟨Ty.reflectSlot_normWith s r, Ty.noTopApp_normWith s r⟩
  | .param n a t => by
      simp only [Tel.normWith, Tel.reflectResult]
      exact Tel.reflectResult_slot_normWith s t

theorem Tel.reflectResult_slot_rawBind : (t : Tel) → (θ : SubstEnv) → t.reflectResult.NoTopApp →
    (Tel.rawBind θ t).reflectResult.reflectSlot =
      t.reflectResult.reflectSlot.mapTVar fun i => (θ.types i).reflectSlot
  | .done r e, θ, h => by
      simp only [Tel.rawBind, Tel.reflectResult] at h ⊢
      exact Ty.reflectSlot_rawBind θ r h
  | .param n a t, θ, h => by
      simp only [Tel.rawBind, Tel.reflectResult] at h ⊢
      rw [Tel.reflectResult_slot_rawBind t θ.up h]
      congr 1
      funext i
      simp only [SubstEnv.up_types, Ty.reflectSlot_shiftV]

theorem Tel.reflectResult_slot_shiftV : (t : Tel) → (k c : Nat) →
    (Tel.shiftV k c t).reflectResult.reflectSlot = t.reflectResult.reflectSlot
  | .done r e, k, c => by
      simp only [Tel.shiftV, Tel.reflectResult]; exact Ty.reflectSlot_shiftV r k c
  | .param n a t, k, c => by
      simp only [Tel.shiftV, Tel.reflectResult]; exact Tel.reflectResult_slot_shiftV t k (c + 1)

/-- 型引数の具体化（`CheckFormation.instTel`）は、依存列の結果の型（最上位が `tapp` でない）の位置を具体化する。 -/
theorem Tel.reflectResult_slot_instTel (q : CheckFormation.Input) (t : Tel) (ts : List Ty) (es : List Eff)
    (h : t.reflectResult.NoTopApp) :
    (CheckFormation.instTel q t ts es).reflectResult.reflectSlot = t.reflectResult.reflectSlot.instTypes ts := by
  unfold CheckFormation.instTel
  rw [(Tel.reflectResult_slot_normWith _ _).1, Tel.reflectResult_slot_rawBind _ _ h]
  unfold SortSlot.instTypes
  congr 1
  funext i
  by_cases hi : i < ts.length
  · simp [typeEnvAt, hi]
  · simp [typeEnvAt, hi, Ty.reflectSlot]

/-- 範囲の具体化（`CheckArguments.functionRangeTel`）は、依存列の結果の型の位置と、最上位が `tapp` でないことを保つ。 -/
theorem Tel.reflectResult_slot_functionRangeTel (q : CheckFormation.Input) (rs : List RangeExpr) (t : Tel) :
    (CheckArguments.functionRangeTel q rs t).reflectResult.reflectSlot = t.reflectResult.reflectSlot ∧
      (t.reflectResult.NoTopApp → (CheckArguments.functionRangeTel q rs t).reflectResult.NoTopApp) := by
  unfold CheckArguments.functionRangeTel
  split
  · exact ⟨rfl, id⟩
  · unfold CheckFormation.instRangeTel
    obtain ⟨h1, h2⟩ := Tel.reflectResult_slot_normWith q.atoms (Tel.rawBind (SubstEnv.rangesOnly rs) t)
    obtain ⟨h3, h4⟩ := Tel.reflectResult_slot_rawBind_tvar t (SubstEnv.rangesOnly rs) (fun _ => rfl)
    exact ⟨h1.trans h3, fun h => h2 (h4 h)⟩

/-- 構造等号（`tyEqWith`）で等しい型は、同じ sort の位置を持つ（範囲の対象の種類は番号の符号の単射で一致する）。 -/
theorem tyEqWith_reflectSlot (atoms : List Atom) :
    (a b : Ty) → tyEqWith atoms a b = true → b.reflectSlot = a.reflectSlot
  | .refined a p, b, h => by
      cases b
      case refined b q =>
        simp only [tyEqWith, Bool.and_eq_true] at h
        exact tyEqWith_reflectSlot atoms a b h.1
      all_goals nomatch h
  | .base u, b, h => by
      cases b
      case base v =>
        simp only [tyEqWith, decide_eq_true_eq] at h
        have huv : u = v := BaseTy.rank_injective (Nat.compare_eq_eq.mp h)
        subst huv; rfl
      all_goals nomatch h
  | .tvar i, b, h => by
      cases b
      case tvar j =>
        simp only [tyEqWith, decide_eq_true_eq] at h
        rw [Nat.compare_eq_eq.mp h]
      all_goals nomatch h
  | .scoped o k ix, b, h => by
      cases b
      case «scoped» p l jx =>
        simp only [tyEqWith, Bool.and_eq_true, decide_eq_true_eq] at h
        have hkl : k = l := code_injective (Nat.compare_eq_eq.mp h.2.1)
        subst hkl; rfl
      all_goals first | rfl | nomatch h
  | .opaque .., b, h | .data .., b, h | .list _, b, h | .fn .., b, h | .reference _, b, h | .lazy _, b, h
  | .cont .., b, h | .map .., b, h | .set _, b, h | .bytes, b, h | .dict .., b, h | .tapp .., b, h | .ctor _, b, h
  | .dependentFn _, b, h | .external .., b, h | .pathBases, b, h | .scopePattern _, b, h => by
      cases b
      all_goals first | rfl | nomatch h

/-- 実引数で依存列を順に具体化する検査が通れば、照らす結果の型 `r` の位置は、依存列の結果の型の位置である。 -/
theorem CheckArguments.valsTel_result_slot {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
    (path : List Nat) → (vs : List Val) → (t : Tel) → (r : Ty) → (e : Eff) → (gs : List ElemGuide) →
    CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path vs t r e gs = true →
    r.reflectSlot = t.reflectResult.reflectSlot
  | path, [], .done a f, r, e, [], h => by
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      exact tyEqWith_reflectSlot q.atoms a r h.1
  | path, v :: vs, .param n a rest, r, e, .mk b g c :: gs, h => by
      simp only [CheckArguments.valsTel, Bool.and_eq_true] at h
      have hs : (CheckFormation.bindValueTel q v rest).reflectResult.reflectSlot = rest.reflectResult.reflectSlot :=
        (Tel.reflectResult_slot_normWith q.atoms (Tel.rawBind (Tel.argumentsEnv v) rest)).1.trans
          (Tel.reflectResult_slot_rawBind_tvar rest (Tel.argumentsEnv v) (fun _ => rfl)).1
      show r.reflectSlot = rest.reflectResult.reflectSlot
      rw [← hs]
      exact CheckArguments.valsTel_result_slot (path ++ [2]) vs _ r e gs h.2.2.2
  | _, [], .param .., _, _, _, h => by simp [CheckArguments.valsTel] at h
  | _, [], .done .., _, _, _ :: _, h => by simp [CheckArguments.valsTel] at h
  | _, _ :: _, .done .., _, _, _, h => by simp [CheckArguments.valsTel] at h
  | _, _ :: _, .param .., _, _, [], h => by simp [CheckArguments.valsTel] at h

/-- 頭の探索が関数の名前に返す依存列の結果の型の位置は、宣言の結果の型（最上位が `tapp` でない）の位置を型引数で
具体化した位置である。 -/
theorem Check.head_funName_slot {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {h : Hints} {i : Nat} {t : Tel}
    {ds : List DictEv} {fd : FunDecl}
    (hh : Check.head q rows C Γ path (.funName fn ts effs rs) h i = some (t, ds)) (hfd : q.D.funs fn = some fd)
    (hn : fd.ret.NoTopApp) :
    t.reflectResult.reflectSlot = fd.ret.reflectSlot.instTypes ts := by
  unfold Check.head at hh
  obtain ⟨rs', fd', hfd', rfl⟩ := CheckArguments.head_funName_tel hh
  rw [hfd] at hfd'
  cases hfd'
  have hr : fd.tel.reflectResult = fd.ret := by rw [FunDecl.tel, Tel.reflectResult_signatureTel]
  obtain ⟨h1, h2⟩ := Tel.reflectResult_slot_functionRangeTel q.formation rs' fd.tel
  rw [Tel.reflectResult_slot_instTel _ _ _ _ (h2 (by rw [hr]; exact hn)), h1, hr]

/-- 欄の参照の関数の宣言の結果の型の位置は欄の型の位置であり、欄の型の最上位が `tapp` でなければ結果の型もそうである。 -/
theorem accessorRet_slot {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {a : Ty}
    (ha : cd.args[k]? = some a) :
    (accessorRet c cd k cs).reflectSlot = a.reflectSlot ∧ (a.NoTopApp → (accessorRet c cd k cs).NoTopApp) := by
  have hb : accessorBase cd k = a.shiftV 1 0 := by simp [accessorBase, ha]
  unfold accessorRet
  split
  · refine ⟨?_, fun h i as hs => ?_⟩
    · show (accessorBase cd k).reflectSlot = _
      rw [hb, Ty.reflectSlot_shiftV]
    · exact Ty.noTopApp_shiftV 1 0 a h i as (by rw [← hb]; simpa only [Ty.core] using hs)
  · exact ⟨by rw [hb, Ty.reflectSlot_shiftV], fun h => by rw [hb]; exact Ty.noTopApp_shiftV 1 0 a h⟩

/-- 呼ぶ値が関数の名前で、その型付けの宣言の結果の型の最上位が `tapp` でないとき、宣言の結果の型の位置を型引数で
具体化した位置が、検査の型の位置へ一方向に対応すること（直接の呼出しとパイプの規則の検査から得る）。 -/
def CalleeSlotAt (q : Check.Input) (f : Expr) (a : Ty) : Prop :=
  ∀ fn ts effs rs (fd : FunDecl), f = .funName fn ts effs rs → q.D.funs fn = some fd → fd.ret.NoTopApp →
    SlotCompatible (fd.ret.reflectSlot.instTypes ts) a.reflectSlot

/-- 呼出しの写しの結果から、式の言明の結論を得る共通の段（全ての分岐）。固定の sort の分岐は `hslot`、`@reflect` の
関数と欄の参照の分岐は `hfun` で、検査の型の位置へ結ぶ。 -/
theorem reflectCallOut?_typedResult {S : List SortSlot} {q : Check.Input} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : Expr} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut} {a : Ty} (hD : ReflectInputsAgree q B E Renv)
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hosS : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (hslot : ∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot)
    (hfun : CalleeSlotAt q f a)
    (hout : reflectCallOut? B E path f positions srcs os = some o) : ReflectTypedResult S a o := by
  obtain ⟨hsafe, hty⟩ := reflectCallOut?_typed (q := q) hD hpath hosS hout
  refine ⟨hsafe, fun c hc => ?_⟩
  rw [ErasedTy.reflectSlot_erase]
  rcases hty c hc with ⟨s, hs, hs2, hf⟩ | ⟨fn, ts, effs, rs, sig, rfl, hsig, hinst⟩ |
      ⟨fn, ts, effs, rs, r, dn, n, fty, rfl, hacc, hinst⟩
  · rw [hs]
    exact hslot s hf (by rcases hs2 with rfl | rfl <;> intro k hk <;> cases hk)
  · obtain ⟨fd, hfd, _, _, hret⟩ := hD.decls.sigs fn sig hsig
    rw [ErasedTy.reflectSlot_of_inst hinst, ← hret]
    exact hfun fn ts effs rs fd rfl hfd (by rw [hret]; exact hD.noTopApp.1 fn sig hsig)
  · obtain ⟨_, _, c', cd, k, cs, _, hfd, hk, _, _, _⟩ := hD.accessors fn r dn n fty hacc
    obtain ⟨hs1, hs2⟩ := accessorRet_slot (c := c') (cs := cs) hk
    rw [ErasedTy.reflectSlot_of_inst hinst, ← hs1]
    exact hfun fn ts effs rs _ rfl hfd (hs2 (hD.noTopApp.2 fn r dn n fty hacc))

/-- 直接の呼出しの規則で、呼ぶ値が関数の名前なら、宣言の結果の型の具体化した位置が検査の型の位置へ一方向に対応する。 -/
theorem Check.callDirect_slotAt {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node .E_CallDirect h gs) =
      true) :
    CalleeSlotAt q f a := by
  intro fn ts effs rs fd hf hfd hn
  subst hf
  obtain ⟨ga, t, ds, vs, rfl, hhd, _, hv, hsub⟩ := Check.checkExprAt_callDirect hc
  have hr : (h.ty 0).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
    rw [CheckArguments.valsTel_result_slot _ _ _ _ _ _ hv, Tel.reflectResult_slot_shiftV,
      Check.head_funName_slot hhd hfd hn]
  have ha' : (a.shiftV (h.tys 0).length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 0) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, hr] at hle
  exact hle


/-! ## 値だけの呼出しとパイプの規則 -/

/-- 値だけの直接の呼出しの規則（`E_CallDirectValues`）の検査の成功の形: 子の案内は無く、頭の探索、全ての引数の値、
依存列の具体化、結果の型から検査の型への部分型。 -/
theorem Check.checkExprAt_callDirectValues {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    gs = [] ∧ ∃ t ds vs ws, Check.head q rows C Γ path f h 0 = some (t, ds) ∧ callValues? f args = some vs ∧
      Check.valsTel q C Γ 0 Γ Φ path ws t (h.ty 0) (h.eff 0) h 0 = true ∧
      Check.subtype q Γ Φ h 0 (h.ty 0) a = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hh hv
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨rfl, t, ds, vs, _, hh, hv, hc.2.2.1, hc.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 値だけの直接の呼出しの規則の、固定の sort の版。 -/
theorem Check.callDirectValues_fixed_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide} {s : «Sort»}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hf : CalleeRetSort q f s) (hx : ∀ k, s ≠ .target k)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    SlotCompatible (.fixed s) a.reflectSlot := by
  obtain ⟨_, t, ds, vs, ws, hhd, _, hv, hsub⟩ := Check.checkExprAt_callDirectValues hc
  have hr : (h.ty 0).sort? = some s :=
    CheckArguments.valsTel_result_sort hx _ _ _ _ _ _ hv (Check.head_result_sort hhd hf)
  have hle := (Check.subtype_sound (hh.ty 0) ha hh hsub).reflectSlot_compatible
  rw [(Ty.reflectSlot_fixed_iff (h.ty 0)).mpr hr] at hle
  exact hle

/-- 値だけの直接の呼出しの規則の、関数の名前の版。 -/
theorem Check.callDirectValues_slotAt {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    CalleeSlotAt q f a := by
  intro fn ts effs rs fd hf hfd hn
  subst hf
  obtain ⟨_, t, ds, vs, ws, hhd, _, hv, hsub⟩ := Check.checkExprAt_callDirectValues hc
  have hr : (h.ty 0).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
    rw [CheckArguments.valsTel_result_slot _ _ _ _ _ _ hv, Check.head_funName_slot hhd hfd hn]
  have hle := (Check.subtype_sound (hh.ty 0) ha hh hsub).reflectSlot_compatible
  rw [hr] at hle
  exact hle

/-- 右辺が名前のパイプの規則（`E_PipeApplyDirect`）の検査の成功の形。左辺は型 `h.ty 0` で検査し、依存列の具体化の
結果の型 `h.ty 1` から検査の型へ部分型を求める。 -/
theorem Check.checkExprAt_pipeApplyDirect {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l rhs : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true) :
    ∃ gl t ds vs, gs = [gl] ∧ Check.head q rows C Γ path rhs h 0 = some (t, ds) ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      Check.valsTel q C Γ 1 (bindParams Γ [h.ty 0]) (liftMany 1 Φ) path vs (Tel.shiftV 1 0 t) (h.ty 1) (h.eff 0) h 0 =
        true ∧
      Check.subtype q (bindParams Γ [h.ty 0]) (liftMany 1 Φ) h 0 (h.ty 1) (a.shiftV 1 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' rhs' gl heq
    simp only [Expr.pipe.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨gl, t, ds, _, rfl, hh, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 右辺が名前のパイプの規則の、固定の sort の版。 -/
theorem Check.pipeApplyDirect_fixed_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l rhs : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {gs : List Guide} {s : «Sort»}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hf : CalleeRetSort q rhs s) (hx : ∀ k, s ≠ .target k)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true) :
    SlotCompatible (.fixed s) a.reflectSlot := by
  obtain ⟨gl, t, ds, vs, rfl, hhd, _, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect hc
  have hr : (h.ty 1).sort? = some s :=
    CheckArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
      (Tel.reflectResult_sort_shiftV _ _ _ (Check.head_result_sort hhd hf))
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 1) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 1)).mpr hr] at hle
  exact hle

/-- 右辺が名前のパイプの規則の、関数の名前の版。 -/
theorem Check.pipeApplyDirect_slotAt {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l rhs : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {gs : List Guide}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true) :
    CalleeSlotAt q rhs a := by
  intro fn ts effs rs fd hf hfd hn
  subst hf
  obtain ⟨gl, t, ds, vs, rfl, hhd, _, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect hc
  have hr : (h.ty 1).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
    rw [CheckArguments.valsTel_result_slot _ _ _ _ _ _ hv, Tel.reflectResult_slot_shiftV,
      Check.head_funName_slot hhd hfd hn]
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 1) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, hr] at hle
  exact hle

/-- 右辺が呼出しのパイプの規則（`E_PipeCallDirect`）の検査の成功の形。左辺は型 `h.ty 0`、右辺の引数の列は型の列
`h.tys 0` で検査し、依存列の具体化の結果の型 `h.ty 1` から検査の型へ部分型を求める。 -/
theorem Check.checkExprAt_pipeCallDirect {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    ∃ gl ga t ds vs, gs = [gl, ga] ∧ Check.head q rows C Γ path f h 0 = some (t, ds) ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true ∧
      Check.valsTel q C Γ ((h.tys 0).length + 1) (bindParams Γ (h.ty 0 :: h.tys 0)) (liftMany ((h.tys 0).length + 1) Φ)
        path vs (Tel.shiftV ((h.tys 0).length + 1) 0 t) (h.ty 1) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ (h.ty 0 :: h.tys 0)) (liftMany ((h.tys 0).length + 1) Φ) h 0 (h.ty 1)
        (a.shiftV ((h.tys 0).length + 1) 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' f' labels' positions' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨gl, ga, t, ds, _, rfl, hh, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 右辺が呼出しのパイプの規則の、固定の sort の版。 -/
theorem Check.pipeCallDirect_fixed_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide} {s : «Sort»}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hf : CalleeRetSort q f s) (hx : ∀ k, s ≠ .target k)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    SlotCompatible (.fixed s) a.reflectSlot := by
  obtain ⟨gl, ga, t, ds, vs, rfl, hhd, _, _, hv, hsub⟩ := Check.checkExprAt_pipeCallDirect hc
  have hr : (h.ty 1).sort? = some s :=
    CheckArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
      (Tel.reflectResult_sort_shiftV _ _ _ (Check.head_result_sort hhd hf))
  have ha' : (a.shiftV ((h.tys 0).length + 1) 0).Support (· ∈ q.formation.atoms) :=
    (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 1) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 1)).mpr hr] at hle
  exact hle

/-- 右辺が呼出しのパイプの規則の、関数の名前の版。 -/
theorem Check.pipeCallDirect_slotAt {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    CalleeSlotAt q f a := by
  intro fn ts effs rs fd hf hfd hn
  subst hf
  obtain ⟨gl, ga, t, ds, vs, rfl, hhd, _, _, hv, hsub⟩ := Check.checkExprAt_pipeCallDirect hc
  have hr : (h.ty 1).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
    rw [CheckArguments.valsTel_result_slot _ _ _ _ _ _ hv, Tel.reflectResult_slot_shiftV,
      Check.head_funName_slot hhd hfd hn]
  have ha' : (a.shiftV ((h.tys 0).length + 1) 0).Support (· ∈ q.formation.atoms) :=
    (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 1) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, hr] at hle
  exact hle

/-- 内部の述語の二つの規則（`E_PredicateCall`・`E_PredicateProject`）は、穴を持つ呼出しの式だけを受け、公開の呼出しの
式（`.call`）を断る。 -/
theorem Check.checkExprAt_call_predicate {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints}
    {gs : List Guide} (hr : r = .E_PredicateCall ∨ r = .E_PredicateProject) :
    Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node r h gs) = false := by
  rcases hr with rfl | rfl <;> rw [Check.checkExprAt.eq_def] <;> simp

/-- 外部の関数の呼出しの規則（`E_CallExternal`・`E_CallExternalValues`）は、呼ぶ値が外部の関数の名前の式だけを受ける。 -/
theorem Check.checkExprAt_call_external {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints}
    {gs : List Guide} (hr : r = .E_CallExternal ∨ r = .E_CallExternalValues)
    (hf : (∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs)) :
    Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node r h gs) = false := by
  rcases hf with ⟨fn, ts, effs, rs, rfl⟩ | ⟨b, ts, effs, rs, rfl⟩ <;>
    rcases hr with rfl | rfl <;> rw [Check.checkExprAt.eq_def] <;> simp

/-! ## 呼出しの組

呼出しの式の言明が使う、空の式の列の検査、直接の呼出しの規則（`E_CallDirect`）、値だけの直接の呼出しの規則
（`E_CallDirectValues`）、呼出しの式が通らない規則（内部の述語の二つの規則、外部の関数の二つの規則）の分解の事実を、
検査器の組についての命題に切り出す（`ReflectChecker.CallSpec`。式の列の分解 `TypesConsSpec` は引数の列の節）。閉じた
経路と開いた経路の呼出しの規則は、頭の探索と実引数で依存列を具体化する検査（範囲の具体化）だけが違うので、欄には
それらの中身を出さず、呼ぶ値の宣言の結果の型の位置と検査の型の位置の対応（`CalleeRetSort`・`CalleeSlotAt`）で述べる。 -/

namespace ReflectChecker

/-- 空の式の列は、空の型の列と `Types_nil` の案内で通る。 -/
def TypesNilSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {path : List Nat} {ε : Eff} {h : Hints},
    K.checkTypesAt q rows Δ C Γ Φ R path .nil [] ε (.node .Types_nil h []) = true

/-- 直接の呼出しの規則（`E_CallDirect`）: 子は一つで、値でない引数の列は案内の型の列で検査され、呼ぶ値の宣言の結果の
型の位置は検査の型の位置へ一方向に対応する。 -/
def CallDirectSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node .E_CallDirect h gs) = true →
    ∃ ga, gs = [ga] ∧ K.checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated (h.tys 0) ε ga = true ∧
      (∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) ∧
      CalleeSlotAt q f a

/-- 値だけの直接の呼出しの規則（`E_CallDirectValues`）: 子は無く、引数は全て値で、呼ぶ値の宣言の結果の型の位置は
検査の型の位置へ一方向に対応する。 -/
def CallValuesSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true →
    gs = [] ∧ (∃ vs, callValues? f args = some vs) ∧
      (∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) ∧
      CalleeSlotAt q f a

/-- 呼出しの式は、内部の述語の規則（`E_PredicateCall`・`E_PredicateProject`）で通らず、呼ぶ値が関数か組込みの名前なら
外部の関数の規則（`E_CallExternal`・`E_CallExternalValues`）でも通らない。 -/
def CallOtherSpec (K : ReflectChecker) : Prop :=
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_PredicateCall ∨ r = .E_PredicateProject) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node r h gs) = false) ∧
  (∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_CallExternal ∨ r = .E_CallExternalValues) →
    ((∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs)) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε (.node r h gs) = false)

/-- 呼出しの組: 式の列の分解と、呼出しの式の規則の分解の事実。 -/
structure CallSpec (K : ReflectChecker) : Prop where
  types_nil : K.TypesNilSpec
  types_cons : K.TypesConsSpec
  callDirect_inv : K.CallDirectSpec
  callValues_inv : K.CallValuesSpec
  call_other : K.CallOtherSpec

end ReflectChecker

theorem Check.reflectChecker_typesNil : Check.reflectChecker.TypesNilSpec := by
  intro q rows Δ C Γ Φ R path ε h
  show Check.checkTypesAt q rows Δ C Γ Φ R path .nil [] ε (.node .Types_nil h []) = true
  simp [Check.checkTypesAt]

theorem Check.reflectChecker_callDirect : Check.reflectChecker.CallDirectSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε h gs ha hh hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
    (.node .E_CallDirect h gs) = true at hc
  obtain ⟨ga, t, ds, vs, rfl, _, hta, _, _⟩ := Check.checkExprAt_callDirect hc
  exact ⟨ga, rfl, hta, fun s hf hx => Check.callDirect_fixed_slot ha hh hf hx hc, Check.callDirect_slotAt ha hh hc⟩

theorem Check.reflectChecker_callValues : Check.reflectChecker.CallValuesSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε h gs ha hh hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
    (.node .E_CallDirectValues h gs) = true at hc
  obtain ⟨hg, t, ds, vs, ws, _, hvals, _, _⟩ := Check.checkExprAt_callDirectValues hc
  exact ⟨hg, ⟨vs, hvals⟩, fun s hf hx => Check.callDirectValues_fixed_slot ha hh hf hx hc,
    Check.callDirectValues_slotAt ha hh hc⟩

theorem Check.reflectChecker_callOther : Check.reflectChecker.CallOtherSpec :=
  ⟨fun hr => Check.checkExprAt_call_predicate hr, fun hr hf => Check.checkExprAt_call_external hr hf⟩

theorem Check.reflectChecker_callSpec : Check.reflectChecker.CallSpec where
  types_nil := Check.reflectChecker_typesNil
  types_cons := Check.reflectChecker_typesCons
  callDirect_inv := Check.reflectChecker_callDirect
  callValues_inv := Check.reflectChecker_callValues
  call_other := Check.reflectChecker_callOther

/-! ## 案内の層 -/

theorem reflectCallGuide?_peel (f : Expr) (positions : List Nat) (args : Exprs) (g : Guide) :
    reflectCallGuide? f positions args g.reflectPeel = reflectCallGuide? f positions args g := by
  unfold reflectCallGuide?
  simp only [Check.Guide.reflectPeel_idem, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_call (B : ReflectBodyEnv) (f : Expr) (labels : List (Option String))
    (positions : List Nat) (args : Exprs) : Expr.ReflectReadsPeeled B (.call f labels positions args) := by
  intro E path g
  simp only [Expr.reflectCases?, reflectCallGuide?_peel]

theorem Expr.reflectReadsPeeled_pipe (B : ReflectBodyEnv) (l rhs : Expr) : Expr.ReflectReadsPeeled B (.pipe l rhs) := by
  intro E path g
  cases rhs <;> simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-! ## 呼出しの式の言明（結果が固定の sort の分岐） -/

/-- 全ての引数が値なら、評価する引数の列は空である。 -/
theorem Exprs.evaluated_of_values : (es : Exprs) → {vs : List Val} → es.values? = some vs → es.evaluated = .nil
  | .nil, _, _ => rfl
  | .cons e es, vs, h => by
      simp only [Exprs.values_cons] at h
      cases he : e.argValueOf? with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at h
        cases hes : es.values? with
        | none => simp [hes] at h
        | some ws =>
          rw [Exprs.evaluated_cons, he]
          exact Exprs.evaluated_of_values es hes

private theorem guideSupport_one {s : List Atom} {r : Rule} {h : Hints} {g1 : Guide}
    (hs : (Guide.node r h [g1]).Support s) : h.Support s ∧ g1.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem guideSupport_hints {s : List Atom} {r : Rule} {h : Hints} {gs : List Guide}
    (hs : (Guide.node r h gs).Support s) : h.Support s := by
  simp only [Check.Guide.Support] at hs
  exact hs.1

/-- 呼出しの式の、層を外した案内についての言明（結果が固定の sort の分岐）。呼ぶ値が `@reflect` の関数でも欄の参照でも
ない（判定の関数・幅を広げる変換・組込み）なら、写しの結果は安全で、全ての場合の値の型は検査の型の位置へ一方向に対応
する。引数の列の言明（`Exprs.ReflectTyped`）を前提とする。 -/
theorem Expr.reflectTypedAt_call_fixed {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} (hargs : args.ReflectTyped S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hplain : ∀ fn ts effs rs, f = .funName fn ts effs rs → E.sigOf fn = none ∧ E.accessorOf fn = none)
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.call f labels positions args) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hargsS : CheckSource.ExprsSupport q.formation q.B args := hes.2
  have hokArgs := Expr.reflectOk_call_args hok
  -- 写しの結果と、その場合の値の型
  have hfinish : (∀ o' ∈ os, ReflectSlotOut.Safe S o') →
      (∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) →
      ReflectTypedResult S a o := by
    intro hosS hslot
    obtain ⟨hsafe, hty⟩ := reflectCallOut?_typed (q := q) hD hpath hosS hout
    refine ⟨hsafe, fun c hc => ?_⟩
    rw [ErasedTy.reflectSlot_erase]
    rcases hty c hc with ⟨s, hs, hs2, hf⟩ | ⟨fn, ts, effs, rs, sig, rfl, hsig, _⟩ |
        ⟨fn, ts, effs, rs, r, dn, n, fty, rfl, hacc, _⟩
    · rw [hs]
      exact hslot s hf (by rcases hs2 with rfl | rfl <;> intro k hk <;> cases hk)
    · rw [(hplain fn ts effs rs rfl).1] at hsig; cases hsig
    · rw [(hplain fn ts effs rs rfl).2] at hacc; cases hacc
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts, effs, rs, hh, rfl, hpc, rfl⟩ |
      ⟨ts, effs, rs, hh, gt, rfl, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr, hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨ga, t, ds, vs, rfl, hhd, hta, hv, hsub⟩ := Check.checkExprAt_callDirect hc
        have hgS := guideSupport_one hsup.guide
        have hosS := Exprs.reflectCasesList?_safe_of_reflectTyped_call (skipValues := true) hargs hD hV hE hpath
          hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2 hargsS hokArgs
          (by simpa using hta) hos
        exact hfinish hosS fun s hf hx => Check.callDirect_fixed_slot hsup.ty hgS.1 hf hx hc
      · have hfx : (∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs) := by
          cases f <;> first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, rfl⟩ |
            (simp [reflectCallOut?] at hout)
        rw [Check.checkExprAt_call_external (.inl rfl) hfx] at hc
        cases hc
  · obtain ⟨gv, hgv⟩ := Option.isSome_iff_exists.mp hv
    rcases Check.Guide.reflectChildren_eq_some hgv with hu | ⟨r, hh, hr, hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨_, t, ds, vs, ws, hhd, hvals, hvt, hsub⟩ := Check.checkExprAt_callDirectValues hc
        obtain ⟨_, _, hvs⟩ := callValues_eq_some hvals
        have hev := Exprs.evaluated_of_values args hvs
        have hgS := guideSupport_hints hsup.guide
        have hemp : ({} : Hints).Support q.formation.atoms :=
          ⟨Ty.SupportList.iff.mpr (by simp), by simp, by simp, by simp, by simp, by simp, by simp⟩
        have hosS := Exprs.reflectCasesList?_safe_of_reflectTyped_call (skipValues := true) (as := [])
          (path' := child path' 0) (rows := rows) (Δ := Δ) (C := C) (Φ := Φ) (ε := ε) hargs hD hV hE hpath
          hsup.ctx hsup.ret hsup.input (by simp)
          (by simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, Check.Guide.Support,
            Check.GuidesSupport]; exact ⟨hemp, trivial⟩) hargsS hokArgs
          (by simp [hev, reflectChild, Check.checkTypesAt]) hos
        exact hfinish hosS fun s hf hx => Check.callDirectValues_fixed_slot hsup.ty hgS hf hx hc
      · have hfx : (∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs) := by
          cases f <;> first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, rfl⟩ |
            (simp [reflectCallOut?] at hout)
        rw [Check.checkExprAt_call_external (.inr rfl) hfx] at hc
        cases hc
  · rw [hp] at hpc
    subst hpc
    rw [Check.checkExprAt_call_predicate (.inl rfl)] at hc
    cases hc
  · rw [hp] at hpc
    subst hpc
    rw [Check.checkExprAt_call_predicate (.inr rfl)] at hc
    cases hc

/-- 呼出しの写しの結果から、式の言明の結論を得る共通の段（結果が固定の sort の分岐）。 -/
theorem reflectCallOut?_typedResult_fixed {S : List SortSlot} {q : Check.Input} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : Expr} {positions : List Nat} {srcs : List Expr}
    {os : List ReflectSlotOut} {o : ReflectSlotOut} {a : Ty} (hD : ReflectInputsAgree q B E Renv)
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p)
    (hplain : ∀ fn ts effs rs, f = .funName fn ts effs rs → E.sigOf fn = none ∧ E.accessorOf fn = none)
    (hosS : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (hslot : ∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot)
    (hout : reflectCallOut? B E path f positions srcs os = some o) : ReflectTypedResult S a o := by
  obtain ⟨hsafe, hty⟩ := reflectCallOut?_typed (q := q) hD hpath hosS hout
  refine ⟨hsafe, fun c hc => ?_⟩
  rw [ErasedTy.reflectSlot_erase]
  rcases hty c hc with ⟨s, hs, hs2, hf⟩ | ⟨fn, ts, effs, rs, sig, rfl, hsig, _⟩ |
      ⟨fn, ts, effs, rs, r, dn, n, fty, rfl, hacc, _⟩
  · rw [hs]
    exact hslot s hf (by rcases hs2 with rfl | rfl <;> intro k hk <;> cases hk)
  · rw [(hplain fn ts effs rs rfl).1] at hsig; cases hsig
  · rw [(hplain fn ts effs rs rfl).2] at hacc; cases hacc

/-- 呼出しの式の、層を外した案内についての言明（全ての分岐。検査器の組 `K` の版）。引数の列の言明を前提とする。 -/
theorem Expr.reflectTypedAtFor_call {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.CallSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} (hargs : args.ReflectTypedFor K S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAtFor K S B Renv (.call f labels positions args) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hargsS : CheckSource.ExprsSupport q.formation q.B args := hes.2
  have hokArgs := Expr.reflectOk_call_args hok
  -- 写しの結果と、その場合の値の型
  have hfinish : (∀ o' ∈ os, ReflectSlotOut.Safe S o') →
      (∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) →
      CalleeSlotAt q f a → ReflectTypedResult S a o :=
    fun hosS hslot hfun => reflectCallOut?_typedResult hD hpath hosS hslot hfun hout
  have hfx : (∃ fn ts effs rs, f = .funName fn ts effs rs) ∨ (∃ b ts effs rs, f = .primName b ts effs rs) := by
    cases f <;> first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, rfl⟩ |
      (simp [reflectCallOut?] at hout)
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts, effs, rs, hh, rfl, hpc, rfl⟩ |
      ⟨ts, effs, rs, hh, gt, rfl, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr, hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [hK.unknown.1] at hc
      cases hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨ga, rfl, hta, hslot, hfun⟩ := hC.callDirect_inv hsup.ty (guideSupport_hints hsup.guide) hc
        have hgS := guideSupport_one hsup.guide
        have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor_call hC.types_cons (skipValues := true) hargs hD
          hV hE hpath hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2 hargsS hokArgs
          (by simpa using hta) hos
        exact hfinish hosS hslot hfun
      · rw [hC.call_other.2 (.inl rfl) hfx] at hc
        cases hc
  · obtain ⟨gv, hgv⟩ := Option.isSome_iff_exists.mp hv
    rcases Check.Guide.reflectChildren_eq_some hgv with hu | ⟨r, hh, hr, hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [hK.unknown.1] at hc
      cases hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hgS := guideSupport_hints hsup.guide
        obtain ⟨_, ⟨vs, hvals⟩, hslot, hfun⟩ := hC.callValues_inv hsup.ty hgS hc
        obtain ⟨_, _, hvs⟩ := callValues_eq_some hvals
        have hev := Exprs.evaluated_of_values args hvs
        have hemp : ({} : Hints).Support q.formation.atoms :=
          ⟨Ty.SupportList.iff.mpr (by simp), by simp, by simp, by simp, by simp, by simp, by simp⟩
        have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor_call hC.types_cons (skipValues := true) (as := [])
          (path' := child path' 0) (rows := rows) (Δ := Δ) (C := C) (Φ := Φ) (ε := ε) hargs hD hV hE hpath
          hsup.ctx hsup.ret hsup.input (by simp)
          (by simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, Check.Guide.Support,
            Check.GuidesSupport]; exact ⟨hemp, trivial⟩) hargsS hokArgs
          (by simpa [hev, reflectChild] using (hC.types_nil (q := q) (rows := rows) (Δ := Δ) (C := C) (Γ := Γ)
            (Φ := Φ) (R := R) (path := child path' 0) (ε := ε) (h := {}))) hos
        exact hfinish hosS hslot hfun
      · rw [hC.call_other.2 (.inr rfl) hfx] at hc
        cases hc
  · rw [hp] at hpc
    subst hpc
    rw [hC.call_other.1 (.inl rfl)] at hc
    cases hc
  · rw [hp] at hpc
    subst hpc
    rw [hC.call_other.1 (.inr rfl)] at hc
    cases hc

/-- 呼出しの式の、層を外した案内についての言明（全ての分岐）。引数の列の言明を前提とする。 -/
theorem Expr.reflectTypedAt_call {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} (hargs : args.ReflectTyped S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.call f labels positions args) q rows Δ C Γ Φ R p path' a ε E path g :=
  Expr.reflectTypedAtFor_call Check.reflectChecker_coreSpec Check.reflectChecker_callSpec hargs hp

/-- 呼出しの式の言明（全ての環境と案内。検査器の組 `K` の版）。 -/
theorem Expr.ReflectTypedFor.call {K : ReflectChecker} (hK : K.CoreSpec) (hC : K.CallSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} (hargs : args.ReflectTypedFor K S B Renv) :
    (Expr.call f labels positions args).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  exact Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_call B f labels positions args)
    (fun a ε g hp => Expr.reflectTypedAtFor_call hK hC hargs hp) g a ε

/-- 呼出しの式の言明（全ての環境と案内）。 -/
theorem Expr.ReflectTyped.call {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} (hargs : args.ReflectTyped S B Renv) :
    Expr.ReflectTyped S B Renv (.call f labels positions args) :=
  Expr.ReflectTypedFor.call Check.reflectChecker_coreSpec Check.reflectChecker_callSpec hargs

/-- 右辺が名前のパイプの式の、層を外した案内についての言明（結果が固定の sort の分岐）。左辺の式の言明を前提とする。 -/
theorem Expr.reflectTypedAt_pipeName_fixed {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l rhs : Expr}
    (hl : l.ReflectTyped S B Renv)
    (hr : (∃ fn ts effs rs, rhs = .funName fn ts effs rs) ∨ (∃ b ts effs rs, rhs = .primName b ts effs rs))
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hplain : ∀ fn ts effs rs, rhs = .funName fn ts effs rs → E.sigOf fn = none ∧ E.accessorOf fn = none)
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.pipe l rhs) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  have hokl := Expr.reflectOk_pipe_name hr hok
  have hgs' : ∃ gs, g.reflectChildren [.E_PipeApplyDirect] 1 = some gs ∧ ∃ ol,
      l.reflectCases? B E path (reflectChild gs 0) = some ol ∧ reflectCallOut? B E path rhs [0] [l] [ol] = some o := by
    rcases hr with ⟨fn, ts, effs, rs, rfl⟩ | ⟨b, ts, effs, rs, rfl⟩ <;>
    · unfold Expr.reflectCases? at ho
      obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
      exact ⟨gs, hgs, ol, hol, hout⟩
  obtain ⟨gs, hgs, ol, hol, hout⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, t, ds, vs, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect hc
    have hgS := guideSupport_one hsup.guide
    have htl : ReflectTypedResult S (hh.ty 0) ol :=
      hl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hokl)
        ⟨hsup.ctx, hsup.ret, hgS.1.ty 0, hgS.2, hsup.input⟩ hes.1 hpath hcl hol
    refine reflectCallOut?_typedResult_fixed hD hpath hplain ?_ ?_ hout
    · intro o' ho'
      simp only [List.mem_singleton] at ho'
      subst ho'
      exact htl.1
    · exact fun s hf hx => Check.pipeApplyDirect_fixed_slot hsup.ty hgS.1 hf hx hc

/-- 右辺が呼出しのパイプの式の、層を外した案内についての言明（結果が固定の sort の分岐）。左辺の式の言明と、右辺の引数の
列の言明を前提とする。 -/
theorem Expr.reflectTypedAt_pipeCall_fixed {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (hl : l.ReflectTyped S B Renv) (hargs : args.ReflectTyped S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hplain : ∀ fn ts effs rs, f = .funName fn ts effs rs → E.sigOf fn = none ∧ E.accessorOf fn = none)
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.pipe l (.call f labels positions args)) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨hokl, hokArgs⟩ := Expr.reflectOk_pipe_call_args hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, ga, t, ds, vs, rfl, hhd, hcl, hta, hv, hsub⟩ := Check.checkExprAt_pipeCallDirect hc
    have hgS : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ ga.Support q.formation.atoms := by
      have hs := hsup.guide
      simp only [Check.Guide.Support, Check.GuidesSupport] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hesR : CheckSource.ExprSupport q.formation q.B (.call f labels positions args) := hes.2
    have htl : ReflectTypedResult S (hh.ty 0) ol :=
      hl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hokl)
        ⟨hsup.ctx, hsup.ret, hgS.1.ty 0, hgS.2.1, hsup.input⟩ hes.1 hpath hcl hol
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTyped_call (skipValues := false) hargs hD hV hE hpath
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2.2 hesR.2 hokArgs
      (by simpa using hta) hos
    refine reflectCallOut?_typedResult_fixed hD hpath hplain ?_ ?_ hout
    · intro o' ho'
      simp only [List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · exact htl.1
      · exact hosS o' ho'
    · exact fun s hf hx => Check.pipeCallDirect_fixed_slot hsup.ty hgS.1 hf hx hc

/-! ## パイプの組（右辺が名前と呼出しの規則）

パイプの式の言明が使う、右辺が名前のパイプの規則（`E_PipeApplyDirect`）と右辺が呼出しのパイプの規則
（`E_PipeCallDirect`）の分解の事実を、検査器の組についての命題に切り出す。呼出しの組（`CallSpec`）と同じく、頭の探索と
依存列の具体化の中身は欄に出さず、呼ぶ値の宣言の結果の型の位置と検査の型の位置の対応（`CalleeRetSort`・
`CalleeSlotAt`）で述べる。右辺が構成子のパイプの規則の事実は、右辺が構成子のパイプの節に置く。 -/

/-- 右辺が名前のパイプの規則（`E_PipeApplyDirect`）: 子は一つで、左辺は案内の型 `h.ty 0` で検査され、呼ぶ値の宣言の結果の
型の位置は検査の型の位置へ一方向に対応する。 -/
def ReflectChecker.PipeApplySpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l rhs : Expr} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true →
    ∃ gl, gs = [gl] ∧ K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      (∀ s, CalleeRetSort q rhs s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) ∧
      CalleeSlotAt q rhs a

/-- 右辺が呼出しのパイプの規則（`E_PipeCallDirect`）: 子は二つで、左辺は案内の型 `h.ty 0`、右辺の引数の列は案内の型の列
`h.tys 0` で検査され、呼ぶ値の宣言の結果の型の位置は検査の型の位置へ一方向に対応する。 -/
def ReflectChecker.PipeCallSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l f : Expr} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true →
    ∃ gl ga, gs = [gl, ga] ∧ K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true ∧
      (∀ s, CalleeRetSort q f s → (∀ k, s ≠ .target k) → SlotCompatible (.fixed s) a.reflectSlot) ∧
      CalleeSlotAt q f a

theorem Check.reflectChecker_pipeApply : Check.reflectChecker.PipeApplySpec := by
  intro q rows Δ C Γ Φ R p path l rhs a ε h gs ha hh hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true at hc
  obtain ⟨gl, t, ds, vs, rfl, _, hcl, _, _⟩ := Check.checkExprAt_pipeApplyDirect hc
  exact ⟨gl, rfl, hcl, fun s hf hx => Check.pipeApplyDirect_fixed_slot ha hh hf hx hc,
    Check.pipeApplyDirect_slotAt ha hh hc⟩

theorem Check.reflectChecker_pipeCall : Check.reflectChecker.PipeCallSpec := by
  intro q rows Δ C Γ Φ R p path l f labels positions args a ε h gs ha hh hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
    (.node .E_PipeCallDirect h gs) = true at hc
  obtain ⟨gl, ga, t, ds, vs, rfl, _, hcl, hta, _, _⟩ := Check.checkExprAt_pipeCallDirect hc
  exact ⟨gl, ga, rfl, hcl, hta, fun s hf hx => Check.pipeCallDirect_fixed_slot ha hh hf hx hc,
    Check.pipeCallDirect_slotAt ha hh hc⟩

/-- 右辺が名前のパイプの式の、層を外した案内についての言明（全ての分岐。検査器の組 `K` の版）。 -/
theorem Expr.reflectTypedAtFor_pipeName {K : ReflectChecker} (hK : K.CoreSpec) (hP : K.PipeApplySpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l rhs : Expr}
    (hl : l.ReflectTypedFor K S B Renv)
    (hr : (∃ fn ts effs rs, rhs = .funName fn ts effs rs) ∨ (∃ b ts effs rs, rhs = .primName b ts effs rs))
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAtFor K S B Renv (.pipe l rhs) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  have hokl := Expr.reflectOk_pipe_name hr hok
  have hgs' : ∃ gs, g.reflectChildren [.E_PipeApplyDirect] 1 = some gs ∧ ∃ ol,
      l.reflectCases? B E path (reflectChild gs 0) = some ol ∧ reflectCallOut? B E path rhs [0] [l] [ol] = some o := by
    rcases hr with ⟨fn, ts, effs, rs, rfl⟩ | ⟨b, ts, effs, rs, rfl⟩ <;>
    · unfold Expr.reflectCases? at ho
      obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
      exact ⟨gs, hgs, ol, hol, hout⟩
  obtain ⟨gs, hgs, ol, hol, hout⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, rfl, hcl, hslot, hfun⟩ := hP hsup.ty (guideSupport_hints hsup.guide) hc
    have hgS := guideSupport_one hsup.guide
    have htl : ReflectTypedResult S (hh.ty 0) ol :=
      hl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hokl)
        ⟨hsup.ctx, hsup.ret, hgS.1.ty 0, hgS.2, hsup.input⟩ hes.1 hpath hcl hol
    refine reflectCallOut?_typedResult hD hpath ?_ hslot hfun hout
    intro o' ho'
    simp only [List.mem_singleton] at ho'
    subst ho'
    exact htl.1

/-- 右辺が名前のパイプの式の、層を外した案内についての言明（全ての分岐）。 -/
theorem Expr.reflectTypedAt_pipeName {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l rhs : Expr}
    (hl : l.ReflectTyped S B Renv)
    (hr : (∃ fn ts effs rs, rhs = .funName fn ts effs rs) ∨ (∃ b ts effs rs, rhs = .primName b ts effs rs))
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.pipe l rhs) q rows Δ C Γ Φ R p path' a ε E path g :=
  Expr.reflectTypedAtFor_pipeName Check.reflectChecker_coreSpec Check.reflectChecker_pipeApply hl hr hp

/-- 右辺が呼出しのパイプの式の、層を外した案内についての言明（全ての分岐。検査器の組 `K` の版）。 -/
theorem Expr.reflectTypedAtFor_pipeCall {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec)
    (hP : K.PipeCallSpec) {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (hl : l.ReflectTypedFor K S B Renv) (hargs : args.ReflectTypedFor K S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAtFor K S B Renv (.pipe l (.call f labels positions args)) q rows Δ C Γ Φ R p path' a ε E path
      g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨hokl, hokArgs⟩ := Expr.reflectOk_pipe_call_args hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, ga, rfl, hcl, hta, hslot, hfun⟩ := hP hsup.ty (guideSupport_hints hsup.guide) hc
    have hgS : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ ga.Support q.formation.atoms := by
      have hs := hsup.guide
      simp only [Check.Guide.Support, Check.GuidesSupport] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hesR : CheckSource.ExprSupport q.formation q.B (.call f labels positions args) := hes.2
    have htl : ReflectTypedResult S (hh.ty 0) ol :=
      hl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hokl)
        ⟨hsup.ctx, hsup.ret, hgS.1.ty 0, hgS.2.1, hsup.input⟩ hes.1 hpath hcl hol
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor_call hT (skipValues := false) hargs hD hV hE hpath
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2.2 hesR.2 hokArgs
      (by simpa using hta) hos
    refine reflectCallOut?_typedResult hD hpath ?_ hslot hfun hout
    intro o' ho'
    simp only [List.mem_cons] at ho'
    rcases ho' with rfl | ho'
    · exact htl.1
    · exact hosS o' ho'

/-- 右辺が呼出しのパイプの式の、層を外した案内についての言明（全ての分岐）。 -/
theorem Expr.reflectTypedAt_pipeCall {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (hl : l.ReflectTyped S B Renv) (hargs : args.ReflectTyped S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.pipe l (.call f labels positions args)) q rows Δ C Γ Φ R p path' a ε E path g :=
  Expr.reflectTypedAtFor_pipeCall Check.reflectChecker_coreSpec Check.reflectChecker_typesCons
    Check.reflectChecker_pipeCall hl hargs hp

/-! ## 右辺が構成子のパイプ

構成子の構成の値（`ReflectTermEnv.con?`）の型は data で、型付けの二つの規則（`E_PipeConCall`・`E_PipeConValue`）の
検査の型は構造等号で data の型（`.data cd.data ts`）に等しい。型の具体化によらず、位置は `.fixed .data` で一致する。 -/

/-- 構成子の構成の値の型の位置は data である。 -/
theorem ReflectTermEnv.con?_type {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {xs : List ReflectValue}
    {v : ReflectValue} (h : E.con? c ts xs = some v) : v.2.reflectSlot = .fixed .data := by
  unfold ReflectTermEnv.con? at h
  cases hc : E.conOf c with
  | none => simp [hc] at h
  | some dnf =>
    obtain ⟨d, n, fields⟩ := dnf
    simp only [hc, Option.bind_some] at h
    split at h
    · obtain ⟨want, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h; rfl
      · cases h
    · cases h

/-- 右辺が構成子の呼出しのパイプの規則（`E_PipeConCall`）の検査の成功の形: 検査の型の位置は data で、左辺は型
`h.ty 0`、右辺の欄の列は型の列 `h.tys 0` で検査する。 -/
theorem Check.checkExprAt_pipeConCall {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Expr} {c : ConName}
    {ts : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c ts args)) a ε
      (.node .E_PipeConCall h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ gl ga, gs = [gl, ga] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' c' ts' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.conCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i cd hcd
      simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
      refine ⟨?_, gl, ga, rfl, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · cases hc

/-- 右辺が構成子の値のパイプの規則（`E_PipeConValue`）の検査の成功の形: 検査の型の位置は data で、左辺は型 `h.ty 0`
で検査する。 -/
theorem Check.checkExprAt_pipeConValue {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Expr} {c : ConName}
    {ts : List Ty} {names : List String} {ps : List Ty} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c ts names ps)) a ε
      (.node .E_PipeConValue h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ gl, gs = [gl] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' c' ts' names' ps' gl heq
    simp only [Expr.pipe.injEq, Expr.conValue.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i cd hcd
      simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
      refine ⟨?_, gl, rfl, hc.2.2.2.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · cases hc

/-- 右辺が構成子の呼出しのパイプの規則（`E_PipeConCall`）: 検査の型の位置は data で、子は二つで、左辺は案内の型 `h.ty 0`、
右辺の欄の列は案内の型の列 `h.tys 0` で検査される。 -/
def ReflectChecker.PipeConCallSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {ts : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {h : Hints} {gs : List Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c ts args)) a ε (.node .E_PipeConCall h gs) = true →
    a.reflectSlot = .fixed .data ∧ ∃ gl ga, gs = [gl, ga] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true

/-- 右辺が構成子の値のパイプの規則（`E_PipeConValue`）: 検査の型の位置は data で、子は一つで、左辺は案内の型 `h.ty 0` で
検査される。 -/
def ReflectChecker.PipeConValueSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {ts : List Ty} {names : List String} {ps : List Ty}
    {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c ts names ps)) a ε
      (.node .E_PipeConValue h gs) = true →
    a.reflectSlot = .fixed .data ∧ ∃ gl, gs = [gl] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true

/-- パイプの組: 右辺が名前・呼出し・構成子の呼出し・構成子の値のパイプの規則の分解の事実。 -/
structure ReflectChecker.PipeSpec (K : ReflectChecker) : Prop where
  pipeApply_inv : K.PipeApplySpec
  pipeCall_inv : K.PipeCallSpec
  pipeConCall_inv : K.PipeConCallSpec
  pipeConValue_inv : K.PipeConValueSpec

theorem Check.reflectChecker_pipeConCall : Check.reflectChecker.PipeConCallSpec := by
  intro q rows Δ C Γ Φ R p path l c ts args a ε h gs hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c ts args)) a ε
    (.node .E_PipeConCall h gs) = true at hc
  exact Check.checkExprAt_pipeConCall hc

theorem Check.reflectChecker_pipeConValue : Check.reflectChecker.PipeConValueSpec := by
  intro q rows Δ C Γ Φ R p path l c ts names ps a ε h gs hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c ts names ps)) a ε
    (.node .E_PipeConValue h gs) = true at hc
  exact Check.checkExprAt_pipeConValue hc

/-- 閉じた経路の検査器は、パイプの組の事実を満たす。 -/
theorem Check.reflectChecker_pipeSpec : Check.reflectChecker.PipeSpec where
  pipeApply_inv := Check.reflectChecker_pipeApply
  pipeCall_inv := Check.reflectChecker_pipeCall
  pipeConCall_inv := Check.reflectChecker_pipeConCall
  pipeConValue_inv := Check.reflectChecker_pipeConValue

/-- 右辺が構成子の呼出しのパイプの式の、層を外した案内についての言明（検査器の組 `K` の版）。左辺の式の言明と、右辺の
欄の列の言明を前提とする。 -/
theorem Expr.reflectTypedAtFor_pipeConCall {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec)
    (hP : K.PipeConCallSpec) {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l : Expr}
    {c : ConName} {ts : List Ty} {args : Exprs}
    (hl : l.ReflectTypedFor K S B Renv) (hargs : args.ReflectTypedFor K S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAtFor K S B Renv (.pipe l (.conCall c ts args)) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  obtain ⟨hokl, hokArgs⟩ := Expr.reflectOk_pipe_conCall hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
  generalize hro : reflectOuts (ol :: os) = ro at ho
  obtain ⟨cs0, obs⟩ := ro
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨hslot, gl, ga, rfl, hcl, hta⟩ := hP hc
    have hgS : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ ga.Support q.formation.atoms := by
      have hs := hsup.guide
      simp only [Check.Guide.Support, Check.GuidesSupport] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hesR : CheckSource.ExprSupport q.formation q.B (.conCall c ts args) := hes.2
    have htl : ReflectTypedResult S (hh.ty 0) ol :=
      hl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hokl)
        ⟨hsup.ctx, hsup.ret, hgS.1.ty 0, hgS.2.1, hsup.input⟩ hes.1 hpath hcl hol
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT (skipValues := false) args (hh.tys 0)
      (child path' 1) [] (reflectChild [gl, ga] 1) os hargs hD hV hE hpath (fun _ _ h => by cases h)
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2.2 hesR.2
      (fun i e hi _ => Exprs.reflectOk_get args hokArgs i e hi) (by simpa [reflectChild] using hta) hos
    have hall : ∀ o' ∈ ol :: os, ReflectSlotOut.Safe S o' := by
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact htl.1
      · exact hosS o' ho'
    obtain ⟨houtC, houtO⟩ := reflectOuts_safe hall
    rw [hro] at houtC houtO
    refine ⟨⟨reflectCombine_safe houtC (fun xs v hxs hv => ReflectTermEnv.con?_safe hxs hv) hcs, houtO⟩, ?_⟩
    intro c' hc' _
    rw [ErasedTy.reflectSlot_erase, hslot]
    exact reflectCombine_type (T := fun v => v.reflectSlot = .fixed .data)
      (fun xs v hv => ReflectTermEnv.con?_type hv) hcs c' hc'

/-- 右辺が構成子の呼出しのパイプの式の、層を外した案内についての言明。左辺の式の言明と、右辺の欄の列の言明を前提と
する。 -/
theorem Expr.reflectTypedAt_pipeConCall {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l : Expr}
    {c : ConName} {ts : List Ty} {args : Exprs}
    (hl : l.ReflectTyped S B Renv) (hargs : args.ReflectTyped S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.pipe l (.conCall c ts args)) q rows Δ C Γ Φ R p path' a ε E path g :=
  Expr.reflectTypedAtFor_pipeConCall Check.reflectChecker_coreSpec Check.reflectChecker_typesCons
    Check.reflectChecker_pipeConCall hl hargs hp

/-- 右辺が構成子の値のパイプの式の、層を外した案内についての言明（検査器の組 `K` の版）。左辺の式の言明を前提とする。 -/
theorem Expr.reflectTypedAtFor_pipeConValue {K : ReflectChecker} (hK : K.CoreSpec) (hP : K.PipeConValueSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l : Expr}
    {c : ConName} {ts : List Ty} {names : List String} {ps : List Ty}
    (hl : l.ReflectTypedFor K S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAtFor K S B Renv (.pipe l (.conValue c ts names ps)) q rows Δ C Γ Φ R p path' a ε E path g := by
  intro o hD hV hE hok hsup hes hpath hc ho
  have hokl : l.reflectOk Renv false = true := by
    simp only [Expr.reflectOk] at hok
    exact hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨hslot, gl, rfl, hcl⟩ := hP hc
    have hgS := guideSupport_one hsup.guide
    have htl : ReflectTypedResult S (hh.ty 0) ol :=
      hl q rows Δ C Γ Φ R .other (child path' 0) (hh.ty 0) ε E path gl ol hD hV hE (by simpa using hokl)
        ⟨hsup.ctx, hsup.ret, hgS.1.ty 0, hgS.2, hsup.input⟩ hes.1 hpath hcl hol
    refine ⟨⟨reflectCombine_safe (fun cs hcs' => by
        simp only [List.mem_singleton] at hcs'
        subst hcs'
        exact htl.1.1) (fun xs v hxs hv => ReflectTermEnv.con?_safe hxs hv) hcs, htl.1.2⟩, ?_⟩
    intro c' hc' _
    rw [ErasedTy.reflectSlot_erase, hslot]
    exact reflectCombine_type (T := fun v => v.reflectSlot = .fixed .data)
      (fun xs v hv => ReflectTermEnv.con?_type hv) hcs c' hc'

/-- 右辺が構成子の値のパイプの式の、層を外した案内についての言明。左辺の式の言明を前提とする。 -/
theorem Expr.reflectTypedAt_pipeConValue {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l : Expr}
    {c : ConName} {ts : List Ty} {names : List String} {ps : List Ty}
    (hl : l.ReflectTyped S B Renv)
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {E : ReflectTermEnv} {path : List Pred} {g : Guide}
    (hp : g.reflectPeel = g) :
    Expr.ReflectTypedAt S B Renv (.pipe l (.conValue c ts names ps)) q rows Δ C Γ Φ R p path' a ε E path g :=
  Expr.reflectTypedAtFor_pipeConValue Check.reflectChecker_coreSpec Check.reflectChecker_pipeConValue hl hp

/-- パイプの式の言明（全ての環境と案内。検査器の組 `K` の版）: 左辺の式の言明と、右辺の子の言明（右辺が呼出し・構成子
の呼出しならその引数の列の言明）から。右辺の四つの形（名前、呼出し、構成子の呼出し、構成子の値）のほかは写しが断る。 -/
theorem Expr.ReflectTypedFor.pipe {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec) (hP : K.PipeSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l rhs : Expr}
    (hl : l.ReflectTypedFor K S B Renv) (hr : rhs.ReflectPipeChildrenFor K S B Renv) :
    (Expr.pipe l rhs).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_pipe B l rhs) (fun a ε g hp => ?_) g a ε
  cases rhs with
  | funName fn ts effs rs =>
    exact Expr.reflectTypedAtFor_pipeName hK hP.pipeApply_inv hl (.inl ⟨fn, ts, effs, rs, rfl⟩) hp
  | primName b ts effs rs =>
    exact Expr.reflectTypedAtFor_pipeName hK hP.pipeApply_inv hl (.inr ⟨b, ts, effs, rs, rfl⟩) hp
  | call f labels positions args => exact Expr.reflectTypedAtFor_pipeCall hK hT hP.pipeCall_inv hl hr hp
  | conCall c ts args => exact Expr.reflectTypedAtFor_pipeConCall hK hT hP.pipeConCall_inv hl hr hp
  | conValue c ts names ps => exact Expr.reflectTypedAtFor_pipeConValue hK hP.pipeConValue_inv hl hp
  | _ =>
    intro o _ _ _ _ _ _ _ _ ho
    simp [Expr.reflectCases?] at ho

/-- パイプの式の言明（全ての環境と案内）: 左辺の式の言明と、右辺の子の言明（右辺が呼出し・構成子の呼出しならその
引数の列の言明）から。右辺の四つの形（名前、呼出し、構成子の呼出し、構成子の値）のほかは写しが断る。 -/
theorem Expr.ReflectTyped.pipe {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l rhs : Expr}
    (hl : l.ReflectTyped S B Renv) (hr : rhs.ReflectPipeChildren S B Renv) :
    Expr.ReflectTyped S B Renv (.pipe l rhs) :=
  Expr.ReflectTypedFor.pipe Check.reflectChecker_coreSpec Check.reflectChecker_typesCons Check.reflectChecker_pipeSpec
    hl hr

/-! ## 構成子の呼出し -/

/-- 構成子の呼出しの規則（`E_ConCall`）の検査の成功の形: 検査の型の位置は data で、欄の列は型の列 `h.tys 0` で検査する。 -/
theorem Check.checkExprAt_conCall {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {ts : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.conCall c ts args) a ε (.node .E_ConCall h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ ga, gs = [ga] ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 0) args (h.tys 0) ε ga = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i c' ts' args' ga heq
    simp only [Expr.conCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i cd hcd
      simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
      refine ⟨?_, ga, rfl, hc.2.2.2.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · cases hc

theorem Expr.reflectReadsPeeled_conCall (B : ReflectBodyEnv) (c : ConName) (ts : List Ty) (args : Exprs) :
    Expr.ReflectReadsPeeled B (.conCall c ts args) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 構成子の呼出しの規則（`E_ConCall`）: 検査の型の位置は data で、子は一つで、欄の列は案内の型の列 `h.tys 0` で検査される。 -/
def ReflectChecker.ConCallSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {ts : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.conCall c ts args) a ε (.node .E_ConCall h gs) = true →
    a.reflectSlot = .fixed .data ∧ ∃ ga, gs = [ga] ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 0) args (h.tys 0) ε ga = true

theorem Check.reflectChecker_conCall : Check.reflectChecker.ConCallSpec := by
  intro q rows Δ C Γ Φ R p path c ts args a ε h gs hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.conCall c ts args) a ε (.node .E_ConCall h gs) = true at hc
  exact Check.checkExprAt_conCall hc

/-- 構成子の呼出しの式の言明（全ての環境と案内。検査器の組 `K` の版）: 欄の列の言明から。 -/
theorem Expr.ReflectTypedFor.conCall {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec) (hX : K.ConCallSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {args : Exprs} (hargs : args.ReflectTypedFor K S B Renv) :
    (Expr.conCall c ts args).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_conCall B c ts args) (fun a ε g hp => ?_) g a ε
  intro o hD hV hE hok hsup hes hpath hc ho
  have hokArgs : args.reflectOk Renv = true := by
    simp only [Expr.reflectOk] at hok
    exact hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
  generalize hro : reflectOuts os = ro at ho
  obtain ⟨cs0, obs⟩ := ro
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨hslot, ga, rfl, hta⟩ := hX hc
    have hgS := guideSupport_one hsup.guide
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT (skipValues := false) args (hh.tys 0)
      (child path' 0) [] (reflectChild [ga] 0) os hargs hD hV hE hpath (fun _ _ h => by cases h)
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2 hes.2
      (fun i e hi _ => Exprs.reflectOk_get args hokArgs i e hi) (by simpa [reflectChild] using hta) hos
    obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
    rw [hro] at houtC houtO
    refine ⟨⟨reflectCombine_safe houtC (fun xs v hxs hv => ReflectTermEnv.con?_safe hxs hv) hcs, houtO⟩, ?_⟩
    intro c' hc' _
    rw [ErasedTy.reflectSlot_erase, hslot]
    exact reflectCombine_type (T := fun v => v.reflectSlot = .fixed .data)
      (fun xs v hv => ReflectTermEnv.con?_type hv) hcs c' hc'

/-- 構成子の呼出しの式の言明（全ての環境と案内）: 欄の列の言明から。 -/
theorem Expr.ReflectTyped.conCall {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {args : Exprs} (hargs : args.ReflectTyped S B Renv) :
    Expr.ReflectTyped S B Renv (.conCall c ts args) :=
  Expr.ReflectTypedFor.conCall Check.reflectChecker_coreSpec Check.reflectChecker_typesCons Check.reflectChecker_conCall
    hargs

/-! ## record の構成 -/

/-- record の構成の規則（`E_Record`・`E_RecordRefined`）の検査の成功の形: 検査の型の位置は data で、欄の列は型の列
`h.tys 0` で検査する。 -/
theorem Check.checkExprAt_record {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {ts : List Ty} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide}
    (hr : r = .E_Record ∨ r = .E_RecordRefined)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.record c ts positions args) a ε (.node r h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ ga, gs = [ga] ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 0) args (h.tys 0) ε ga = true := by
  rcases hr with rfl | rfl
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' positions' args' ga heq
      simp only [Expr.record.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i cd hcd
        simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
        refine ⟨?_, ga, rfl, hc.2.2.2.2.2.1⟩
        rw [tyEqWith_reflectSlot _ _ _ hc.1]
        rfl
      · cases hc
    · cases hc
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' positions' args' ga heq
      simp only [Expr.record.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i rd cd hrd hcd
        simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
        refine ⟨?_, ga, rfl, hc.2.2.2.2.2.1⟩
        rw [tyEqWith_reflectSlot _ _ _ hc.1]
        rfl
      · cases hc
    · cases hc

theorem Expr.reflectReadsPeeled_record (B : ReflectBodyEnv) (c : ConName) (ts : List Ty) (positions : List Nat)
    (args : Exprs) : Expr.ReflectReadsPeeled B (.record c ts positions args) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- record の構成の規則（`E_Record`・`E_RecordRefined`）: 検査の型の位置は data で、子は一つで、欄の列は案内の型の列
`h.tys 0` で検査される。 -/
def ReflectChecker.RecordSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {ts : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_Record ∨ r = .E_RecordRefined) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.record c ts positions args) a ε (.node r h gs) = true →
    a.reflectSlot = .fixed .data ∧ ∃ ga, gs = [ga] ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 0) args (h.tys 0) ε ga = true

theorem Check.reflectChecker_record : Check.reflectChecker.RecordSpec := by
  intro q rows Δ C Γ Φ R p path c ts positions args a ε r h gs hr hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.record c ts positions args) a ε (.node r h gs) = true at hc
  exact Check.checkExprAt_record hr hc

/-- record の構成の式の言明（全ての環境と案内。検査器の組 `K` の版）: 欄の列の言明から。 -/
theorem Expr.ReflectTypedFor.record {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec) (hX : K.RecordSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {positions : List Nat} {args : Exprs} (hargs : args.ReflectTypedFor K S B Renv) :
    (Expr.record c ts positions args).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_record B c ts positions args)
    (fun a ε g hp => ?_) g a ε
  intro o hD hV hE hok hsup hes hpath hc ho
  have hokArgs : args.reflectOk Renv = true := by
    simp only [Expr.reflectOk] at hok
    exact hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
  generalize hro : reflectOuts os = ro at ho
  obtain ⟨cs0, obs⟩ := ro
  obtain ⟨⟨d, n, fields⟩, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    have hr2 : r = .E_Record ∨ r = .E_RecordRefined := by simpa using hr'
    obtain ⟨hslot, ga, rfl, hta⟩ := hX hr2 hc
    have hgS := guideSupport_one hsup.guide
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT (skipValues := false) args (hh.tys 0)
      (child path' 0) [] (reflectChild [ga] 0) os hargs hD hV hE hpath (fun _ _ h => by cases h)
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2 hes.2
      (fun i e hi _ => Exprs.reflectOk_get args hokArgs i e hi) (by simpa [reflectChild] using hta) hos
    obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
    rw [hro] at houtC houtO
    refine ⟨⟨reflectCombine_safe houtC (fun xs v hxs hv => by
        obtain ⟨ys, hys, hv⟩ := Option.bind_eq_some_iff.mp hv
        exact ReflectTermEnv.con?_safe (fun y hy => hxs y (reflectArgsInOrder_mem hys y hy)) hv) hcs, houtO⟩, ?_⟩
    intro c' hc' _
    rw [ErasedTy.reflectSlot_erase, hslot]
    exact reflectCombine_type (T := fun v => v.reflectSlot = .fixed .data)
      (fun xs v hv => by
        obtain ⟨ys, _, hv⟩ := Option.bind_eq_some_iff.mp hv
        exact ReflectTermEnv.con?_type hv) hcs c' hc'

/-- record の構成の式の言明（全ての環境と案内）: 欄の列の言明から。 -/
theorem Expr.ReflectTyped.record {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {positions : List Nat} {args : Exprs} (hargs : args.ReflectTyped S B Renv) :
    Expr.ReflectTyped S B Renv (.record c ts positions args) :=
  Expr.ReflectTypedFor.record Check.reflectChecker_coreSpec Check.reflectChecker_typesCons Check.reflectChecker_record
    hargs

/-! ## record の更新 -/

/-- record の更新の値の型の位置は data である（値は構成子の構成 `ReflectTermEnv.con?` が作る）。 -/
theorem ReflectTermEnv.recordUpdate?_type {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {n : Nat}
    {positions : List Nat} {b : ReflectValue} {xs : List ReflectValue} {v : ReflectValue}
    (h : E.recordUpdate? c ts n positions b xs = some v) : v.2.reflectSlot = .fixed .data := by
  unfold ReflectTermEnv.recordUpdate? at h
  split at h
  · cases h
  · obtain ⟨bt, bty⟩ := b
    cases bt with
    | none => simp at h
    | some base =>
      simp only at h
      cases hc : E.conOf c with
      | none => simp [hc] at h
      | some dnf =>
        obtain ⟨d, m, fields⟩ := dnf
        simp only [hc, Option.bind_some] at h
        split at h
        · cases h
        · obtain ⟨ys, _, hcon⟩ := Option.bind_eq_some_iff.mp h
          exact ReflectTermEnv.con?_type hcon

/-- record の更新の規則（`E_RecordUpdate`・`E_RecordUpdateRefined`）の検査の成功の形: 検査の型の位置は data で、元の値は
data の型で、書いた欄の列は型の列 `h.tys 0` で検査する。 -/
theorem Check.checkExprAt_recordUpdate {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {ts : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {r : Rule}
    {h : Hints} {gs : List Guide}
    (hr : r = .E_RecordUpdate ∨ r = .E_RecordUpdateRefined)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c ts n positions base args) a ε
      (.node r h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ gb ga d, gs = [gb, ga] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) base (.data d ts) ε gb = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true := by
  rcases hr with rfl | rfl
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' n' positions' base' args' gb ga heq
      simp only [Expr.recordUpdate.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i cd hcd
        split at hc
        · simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
          refine ⟨?_, gb, ga, _, rfl, hc.2.2.2.1, hc.2.2.2.2.1⟩
          rw [tyEqWith_reflectSlot _ _ _ hc.1]
          rfl
        · cases hc
      · cases hc
    · cases hc
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' n' positions' base' args' gb ga heq
      simp only [Expr.recordUpdate.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i rd cd hrd hcd
        split at hc
        · simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
          refine ⟨?_, gb, ga, _, rfl, hc.2.2.2.1, hc.2.2.2.2.1⟩
          rw [tyEqWith_reflectSlot _ _ _ hc.1]
          rfl
        · cases hc
      · cases hc
    · cases hc

theorem Expr.reflectReadsPeeled_recordUpdate (B : ReflectBodyEnv) (c : ConName) (ts : List Ty) (n : Nat)
    (positions : List Nat) (base : Expr) (args : Exprs) :
    Expr.ReflectReadsPeeled B (.recordUpdate c ts n positions base args) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- record の更新の規則（`E_RecordUpdate`・`E_RecordUpdateRefined`）: 検査の型の位置は data で、子は二つで、元の値は data の
型で、書いた欄の列は案内の型の列 `h.tys 0` で検査される。 -/
def ReflectChecker.RecordUpdateSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {ts : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide},
    (r = .E_RecordUpdate ∨ r = .E_RecordUpdateRefined) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c ts n positions base args) a ε (.node r h gs) = true →
    a.reflectSlot = .fixed .data ∧ ∃ gb ga d, gs = [gb, ga] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) base (.data d ts) ε gb = true ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true

theorem Check.reflectChecker_recordUpdate : Check.reflectChecker.RecordUpdateSpec := by
  intro q rows Δ C Γ Φ R p path c ts n positions base args a ε r h gs hr hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c ts n positions base args) a ε
    (.node r h gs) = true at hc
  exact Check.checkExprAt_recordUpdate hr hc

/-- record の更新の式の言明（全ての環境と案内。検査器の組 `K` の版）: 元の値の式の言明と、書いた欄の列の言明から。 -/
theorem Expr.ReflectTypedFor.recordUpdate {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec)
    (hX : K.RecordUpdateSpec) {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs}
    (hb : base.ReflectTypedFor K S B Renv) (hargs : args.ReflectTypedFor K S B Renv) :
    (Expr.recordUpdate c ts n positions base args).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_recordUpdate B c ts n positions base args)
    (fun a ε g hp => ?_) g a ε
  intro o hD hV hE hok hsup hes hpath hc ho
  have hok' : base.reflectOk Renv false = true ∧ args.reflectOk Renv = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at hok
    exact hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
  generalize hro : reflectOuts os = ro at ho
  obtain ⟨cs0, obs⟩ := ro
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    have hr2 : r = .E_RecordUpdate ∨ r = .E_RecordUpdateRefined := by simpa using hr'
    obtain ⟨hslot, gb, ga, d, rfl, hcb, hta⟩ := hX hr2 hc
    have hgS : hh.Support q.formation.atoms ∧ gb.Support q.formation.atoms ∧ ga.Support q.formation.atoms := by
      have hs := hsup.guide
      simp only [Check.Guide.Support, Check.GuidesSupport] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hsS : (Ty.data d ts).Support (· ∈ q.formation.atoms) := hes.1
    have htb : ReflectTypedResult S (.data d ts) ob :=
      hb q rows Δ C Γ Φ R .other (child path' 0) (.data d ts) ε E path gb ob hD hV hE (by simpa using hok'.1)
        ⟨hsup.ctx, hsup.ret, hsS, hgS.2.1, hsup.input⟩ hes.2.1 hpath hcb (by simpa [reflectChild] using hob)
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT (skipValues := false) args (hh.tys 0)
      (child path' 1) [] (reflectChild [gb, ga] 1) os hargs hD hV hE hpath (fun _ _ h => by cases h)
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2.2 hes.2.2
      (fun i e hi _ => Exprs.reflectOk_get args hok'.2 i e hi) (by simpa [reflectChild] using hta) hos
    obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
    rw [hro] at houtC houtO
    have hchild : ∀ cs' ∈ ob.cases :: cs0, ∀ c' ∈ cs', ReflectSlotCase.Safe S c' := by
      intro cs' hcs'
      rcases List.mem_cons.mp hcs' with rfl | hcs'
      · exact htb.1.1
      · exact houtC cs' hcs'
    refine ⟨⟨reflectCombine_safe hchild (fun xs v hxs hv => by
        match xs, hxs, hv with
        | b :: ys, hxs, hv =>
          exact ReflectTermEnv.recordUpdate?_safe (hxs b (List.mem_cons_self ..))
            (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hv) hcs, ?_⟩, ?_⟩
    · intro ob' hob'
      rcases List.mem_append.mp hob' with hob' | hob'
      · exact htb.1.2 ob' hob'
      · exact houtO ob' hob'
    · intro c' hc' _
      rw [ErasedTy.reflectSlot_erase, hslot]
      exact reflectCombine_type (T := fun v => v.reflectSlot = .fixed .data)
        (fun xs v hv => by
          match xs, hv with
          | b :: ys, hv => exact ReflectTermEnv.recordUpdate?_type hv) hcs c' hc'

/-- record の更新の式の言明（全ての環境と案内）: 元の値の式の言明と、書いた欄の列の言明から。 -/
theorem Expr.ReflectTyped.recordUpdate {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs}
    (hb : base.ReflectTyped S B Renv) (hargs : args.ReflectTyped S B Renv) :
    Expr.ReflectTyped S B Renv (.recordUpdate c ts n positions base args) :=
  Expr.ReflectTypedFor.recordUpdate Check.reflectChecker_coreSpec Check.reflectChecker_typesCons
    Check.reflectChecker_recordUpdate hb hargs

/-! ## リストの構成 -/

/-- リストの構成の規則（`E_List`・`E_ListRefined`）の検査の成功の形: 検査の型の位置は list で、要素の列は型の列 `h.tys 0`
で検査する。 -/
theorem Check.checkExprAt_list {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty}
    {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide}
    (hr : r = .E_List ∨ r = .E_ListRefined)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node r h gs) = true) :
    a.reflectSlot = .fixed .list ∧ ∃ ges, gs = [ges] ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 0) es (h.tys 0) ε ges = true := by
  rcases hr with rfl | rfl
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i t' es' ges heq
      simp only [Expr.list.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
      refine ⟨?_, ges, rfl, hc.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i t' es' ges heq
      simp only [Expr.list.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
      refine ⟨?_, ges, rfl, hc.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc

theorem Expr.reflectReadsPeeled_list (B : ReflectBodyEnv) (t : Ty) (es : Exprs) :
    Expr.ReflectReadsPeeled B (.list t es) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- リストの構成の規則（`E_List`・`E_ListRefined`）: 検査の型の位置は list で、子は一つで、要素の列は案内の型の列 `h.tys 0`
で検査される。 -/
def ReflectChecker.ListSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints}
    {gs : List Guide},
    (r = .E_List ∨ r = .E_ListRefined) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node r h gs) = true →
    a.reflectSlot = .fixed .list ∧ ∃ ges, gs = [ges] ∧
      K.checkTypesAt q rows Δ C Γ Φ R (child path 0) es (h.tys 0) ε ges = true

theorem Check.reflectChecker_list : Check.reflectChecker.ListSpec := by
  intro q rows Δ C Γ Φ R p path t es a ε r h gs hr hc
  change Check.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node r h gs) = true at hc
  exact Check.checkExprAt_list hr hc

/-- リストの構成の式の言明（全ての環境と案内。検査器の組 `K` の版）: 要素の列の言明から。 -/
theorem Expr.ReflectTypedFor.list {K : ReflectChecker} (hK : K.CoreSpec) (hT : K.TypesConsSpec) (hX : K.ListSpec)
    {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {es : Exprs}
    (hes' : es.ReflectTypedFor K S B Renv) : (Expr.list t es).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_list B t es) (fun a ε g hp => ?_) g a ε
  intro o hD hV hE hok hsup hes hpath hc ho
  have hokEs : es.reflectOk Renv = true := by
    simp only [Expr.reflectOk] at hok
    exact hok
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, ho⟩ := Option.bind_eq_some_iff.mp ho
  generalize hro : reflectOuts os = ro at ho
  obtain ⟨cs0, obs⟩ := ro
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hlen⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    have hr2 : r = .E_List ∨ r = .E_ListRefined := by simpa using hr'
    obtain ⟨hslot, ges, rfl, hta⟩ := hX hr2 hc
    have hgS := guideSupport_one hsup.guide
    have hosS := Exprs.reflectCasesList?_safe_of_reflectTypedFor hT (skipValues := false) es (hh.tys 0)
      (child path' 0) [] (reflectChild [ges] 0) os hes' hD hV hE hpath (fun _ _ h => by cases h)
      hsup.ctx hsup.ret hsup.input (Ty.SupportList.iff.mp (hgS.1.tys 0)) hgS.2 hes.2
      (fun i e hi _ => Exprs.reflectOk_get es hokEs i e hi) (by simpa [reflectChild] using hta) hos
    obtain ⟨houtC, houtO⟩ := reflectOuts_safe hosS
    rw [hro] at houtC houtO
    refine ⟨⟨reflectCombine_safe houtC (fun xs v hxs hv => by
        split at hv
        · cases hv
          exact ⟨ReflectValue.typeArgsSafeSlots_of_safe xs hxs, rfl⟩
        · cases hv) hcs, houtO⟩, ?_⟩
    intro c' hc' _
    rw [ErasedTy.reflectSlot_erase, hslot]
    exact reflectCombine_type (T := fun v => v.reflectSlot = .fixed .list)
      (fun xs v hv => by
        split at hv
        · cases hv; rfl
        · cases hv) hcs c' hc'

/-- リストの構成の式の言明（全ての環境と案内）: 要素の列の言明から。 -/
theorem Expr.ReflectTyped.list {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {es : Exprs}
    (hes' : es.ReflectTyped S B Renv) : Expr.ReflectTyped S B Renv (.list t es) :=
  Expr.ReflectTypedFor.list Check.reflectChecker_coreSpec Check.reflectChecker_typesCons Check.reflectChecker_list hes'

/-! ## data の構築の組

data の構築の式の言明が使う、構成子の呼出し・record の構成・record の更新・リストの構成の規則の分解の事実の束。各規則の
事実は、検査の型の位置（`.fixed .data`・`.fixed .list`）と子の案内の検査（`checkExprAt`・`checkTypesAt`）の水準で述べ、
欄の値の検査（`valsTys`）と構成子の欄の型（`head`）は出さない。 -/

/-- data の構築の組。 -/
structure ReflectChecker.DataSpec (K : ReflectChecker) : Prop where
  conCall_inv : K.ConCallSpec
  record_inv : K.RecordSpec
  recordUpdate_inv : K.RecordUpdateSpec
  list_inv : K.ListSpec

/-- 閉じた経路の検査器は、data の構築の組の事実を満たす。 -/
theorem Check.reflectChecker_dataSpec : Check.reflectChecker.DataSpec where
  conCall_inv := Check.reflectChecker_conCall
  record_inv := Check.reflectChecker_record
  recordUpdate_inv := Check.reflectChecker_recordUpdate
  list_inv := Check.reflectChecker_list


/-! ## 最上位が `tapp` でないことの出所 -/

/-- `@reflect` の宣言の検査（`Program.reflectDeclsOk`）が通れば、`@reflect` の関数の結果の型の最上位は `tapp` でない
（署名の条件が結果の位置 `unobserved` を断る）。 -/
theorem Program.reflectDeclsOk_ret_noTopApp {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {defNames : List FunName}
    (h : p.reflectDeclsOk U R choice defNames = true) :
    ∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp := by
  intro g d' hd hr
  have hall := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have hmem : g ∈ p.reflectNames := by
    unfold Program.isReflectFun at hr
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hr).1
  have ha := List.all_eq_true.mp hall g hmem
  unfold Program.reflectAdmitted at ha
  rw [hd] at ha
  simp only [Bool.and_eq_true] at ha
  have hok : d'.reflectOk U R = true := ha.1.1.1.2
  have hsig := (Bool.and_eq_true_iff.mp hok).1
  unfold FunDecl.reflectSignatureOk at hsig
  simp only [Bool.and_eq_true] at hsig
  have hne : d'.toFunDecl.ret.reflectSlot ≠ .unobserved := by simpa only [bne_iff_ne, ne_eq] using hsig.2
  exact Ty.noTopApp_of_reflectSlot _ hne

/-- 実入口の `@reflect` の検査（`Program.reflectEntryOk`）が通れば、`@reflect` の関数の結果の型の最上位は `tapp` でない。 -/
theorem Program.reflectEntryOk_ret_noTopApp {q : Check.Input} {p : Program} (h : p.reflectEntryOk q = true) :
    ∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp :=
  Program.reflectDeclsOk_ret_noTopApp (Bool.and_eq_true_iff.mp h).1

/-- 型付けの入力の宣言の表が変性の妥当性を持ち、構成子の表がプログラムの構成子の表なら、プログラムの構成子の宣言の欄の
型の最上位は `tapp` でない。 -/
theorem Program.cons_noTopApp_of_variance {q : Check.Input} {p : Program} (hcons : q.D.cons = p.cons)
    (hv : q.D.core.VarianceValid) : ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp := by
  intro c cd hc
  exact varianceValid_cons_noTopApp hv (show q.D.cons c = some cd by rw [hcons]; exact hc)

/-! ## 本体の再検査の入力 -/

/-- 本体の再検査の入力（`CheckDeclarations.definitionInput (p.reflectFunInput q f) d`）の組込みの表は、型付けと同じ準備の
後の入力の表なので、組込みの署名と写しの結果の sort の対応は保たれる。 -/
theorem ReflectPrimInputsAgree.reflectFunInput {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    (h : ReflectPrimInputsAgree q) :
    ReflectPrimInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d) :=
  ReflectPrimInputsAgree.prepare h

/-- 本体の再検査の入力の演算子の表と組込みの表は、型付けと同じ準備の後の入力の表なので、演算子の組込みの結果の sort の
対応は保たれる。 -/
theorem ReflectOpInputsAgree.reflectFunInput {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    (h : ReflectOpInputsAgree q) :
    ReflectOpInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d) :=
  ReflectOpInputsAgree.prepare h

/-- 型付けと同じ準備の後の入力の形成の入力は、型付けの入力の形成の入力である。 -/
theorem Program.reflectFunInput_formation_base (q : Check.Input) (p : Program) (f : FunName) :
    (p.reflectFunInput q f).formation = q.formation := by
  rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
  · simp only [Program.reflectFunInput, he]
  · simp only [Program.reflectFunInput, he, CheckPreparation.input]

/-- 本体の再検査の入力の形成の入力は、型付けと同じ準備の後の入力の形成の入力の読みを、定義の読み（`@reflect` の定義は
数学の読み、ほかは実行時の読み）に替えた入力である。 -/
theorem Program.reflectFunInput_formation (q : Check.Input) (p : Program) (f : FunName) (d : Def) :
    (CheckDeclarations.definitionInput (p.reflectFunInput q f) d).formation =
      { q.formation with reading := Check.defReading d.reflect.isSome } := by
  show { (p.reflectFunInput q f).formation with reading := Check.defReading d.reflect.isSome } = _
  rw [Program.reflectFunInput_formation_base]

/-- 実入口の写しの環境と、本体の再検査の入力の対応: `ReflectInputsAgree.of_program` の前提を型付けの入力 `q` について
満たせば、本体の再検査の入力（関数 `f` の検査の入力と定義 `d` の証明の上限）について対応が成り立つ。 -/
theorem ReflectInputsAgree.of_program_reflectFunInput {q : Check.Input} {p : Program} {U : ReflectUniverse}
    {f : FunName} {d : Def}
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp) :
    ReflectInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
      (Program.reflectBodyEnv q.formation p U f) (p.reflectTermEnv d) (ReflectEnv.ofProgramWithWidening p) := by
  obtain ⟨hfuns, hcons'⟩ := Program.reflectFunInput_decls q p f d
  have h := ReflectInputsAgree.of_program (q := CheckDeclarations.definitionInput (p.reflectFunInput q f) d)
    (U := U) (f := f) (d := d) (by rw [hcons']; exact hcons) (by rw [hfuns]; exact hlook)
    (by rw [hfuns]; exact hwiden) (ReflectPrimInputsAgree.reflectFunInput hprim)
    (ReflectOpInputsAgree.reflectFunInput hops) hkinds
  have hf := Program.reflectFunInput_formation q p f d
  have hatoms : (Program.reflectBodyEnv q.formation p U f).formation.atoms =
      (CheckDeclarations.definitionInput (p.reflectFunInput q f) d).formation.atoms := by
    rw [hf]; rfl
  have hctors : (Program.reflectBodyEnv q.formation p U f).formation.ctors =
      (CheckDeclarations.definitionInput (p.reflectFunInput q f) d).formation.ctors := by
    rw [hf]; rfl
  exact ⟨⟨h.decls.sigs, h.decls.cons, h.decls.bodyCons⟩, ⟨h.patterns.cons, hatoms, hctors, h.patterns.fields⟩,
    h.testers, h.accessors, h.widenings, h.prims, h.ops, h.noTopApp⟩

end Benitoite.Release.Refinement.Surface
