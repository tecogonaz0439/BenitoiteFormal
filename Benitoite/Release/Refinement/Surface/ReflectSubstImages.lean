import Benitoite.Release.Refinement.Surface.ReflectDefsSafe

/-!
# 値の置換の像の型変数の位置の条件

値の置換による保存（`Term.typeArgsSafe_bind`・`Pred.typeArgsSafe_bind`）は、置換の像が全て `Term.TypeArgsSafe` を
満たすことを前提に置く。この前提を、置換の作り方から得る。

- 呼出しの実引数のスロットの列から作る置換（`ObservationEnv.ofArgs`。最後の実引数が番号 0）: 実引数の列が
  `Term.TypeArgsSafeSlots` を満たせば、像は全て条件を満たす。停止の義務の実引数（`MetricObligation.ArgsSafe`）と、
  写した実引数の組（`ReflectValue.Safe`）から得られる。
- 実行時の値の項（`Val.toTerm?`）: 記号の適用を含まないので、どの表でも条件を満たす。
- 変数の付け替え（束縛の下のずらしを含む）: 像は変数だけなので、どの表でも条件を満たす。
-/
namespace Benitoite.Release.Refinement

/-- 呼出しの実引数のスロットの列から作る値の置換。最後の実引数が番号 0 で、項を持たない実引数と列の外は `none`。 -/
def ObservationEnv.ofArgs (xs : List (Option Term)) : ObservationEnv := fun i => (xs.reverse[i]?).join

/-- 実引数の列が条件を満たせば、実引数から作る置換の像は全て条件を満たす。 -/
theorem ObservationEnv.ofArgs_images {S : List SortSlot} {xs : List (Option Term)}
    (h : Term.TypeArgsSafeSlots S xs) : ∀ i u, ObservationEnv.ofArgs xs i = some u → u.TypeArgsSafe S := by
  intro i u hu
  unfold ObservationEnv.ofArgs at hu
  cases hx : xs.reverse[i]? with
  | none => simp [hx] at hu
  | some o =>
    rw [hx] at hu
    have ho : o = some u := hu
    subst ho
    exact Term.TypeArgsSafeSlots.of_mem h (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i, hx⟩))

/-- 停止の義務の実引数から作る置換の像は、義務の条件の下で全て条件を満たす。 -/
theorem Surface.MetricObligation.ArgsSafe.images {S : List SortSlot} {ob : MetricObligation}
    (h : Surface.MetricObligation.ArgsSafe S ob) : ∀ i u, ObservationEnv.ofArgs ob.arguments i = some u → u.TypeArgsSafe S :=
  ObservationEnv.ofArgs_images h.1

/-- 写した実引数の組が全て `ReflectValue.Safe` なら、その項の列から作る置換の像は全て条件を満たす。 -/
theorem ObservationEnv.ofArgs_images_of_safe {S : List SortSlot} {ys : List Surface.ReflectValue}
    (h : ∀ y ∈ ys, Surface.ReflectValue.Safe S y) :
    ∀ i u, ObservationEnv.ofArgs (ys.map Prod.fst) i = some u → u.TypeArgsSafe S :=
  ObservationEnv.ofArgs_images (Surface.ReflectValue.typeArgsSafeSlots_of_safe ys h)

/-- 実引数から作る sort を保つ置換は、条件を満たす述語を条件を満たす述語へ写す。 -/
theorem Pred.typeArgsSafe_ofArgs {S₀ S : List SortSlot} {xs : List (Option Term)}
    (hν : (ObservationEnv.ofArgs xs).SortPreserving S₀ S) (hxs : Term.TypeArgsSafeSlots S xs)
    {p : Pred} (hp : p.TypeArgsSafe S₀) : (predBind (ObservationEnv.ofArgs xs) p).TypeArgsSafe S :=
  Pred.typeArgsSafe_bind hν (ObservationEnv.ofArgs_images hxs) p hp

/-- 実引数から作る sort を保つ置換は、条件を満たす項を条件を満たす項へ写す。 -/
theorem Term.typeArgsSafe_ofArgs {S₀ S : List SortSlot} {xs : List (Option Term)}
    (hν : (ObservationEnv.ofArgs xs).SortPreserving S₀ S) (hxs : Term.TypeArgsSafeSlots S xs)
    {t : Term} (ht : t.TypeArgsSafe S₀) : (termBind (ObservationEnv.ofArgs xs) t).TypeArgsSafe S :=
  Term.typeArgsSafe_termBind hν (ObservationEnv.ofArgs_images hxs) ht

/-- 変数へ付け替える置換の像は、どの表でも条件を満たす。 -/
theorem ObservationEnv.renaming_images {S : List SortSlot} (ξ : Nat → Nat) :
    ∀ i u, (fun j => some (Term.var (ξ j)) : ObservationEnv) i = some u → u.TypeArgsSafe S := by
  intro i u h
  cases h
  trivial

mutual
  /-- 公開の値の木の項は、どの表でも条件を満たす。 -/
  theorem ScopePublic.PublicTree.toTerm_typeArgsSafe (S : List SortSlot) :
      ∀ t : ScopePublic.PublicTree, t.toTerm.TypeArgsSafe S
    | .text _ | .integer _ | .bytes _ | .none _ => trivial
    | .list _ xs => ScopePublic.PublicTree.toTermSlots_typeArgsSafe S xs
    | .some _ x => ⟨ScopePublic.PublicTree.toTerm_typeArgsSafe S x, trivial⟩
    | .con _ xs => ScopePublic.PublicTree.toTermSlots_typeArgsSafe S xs
  theorem ScopePublic.PublicTree.toTermSlots_typeArgsSafe (S : List SortSlot) :
      ∀ xs : List ScopePublic.PublicTree, Term.TypeArgsSafeSlots S (ScopePublic.PublicTree.toTermSlots xs)
    | [] => trivial
    | x :: xs => ⟨ScopePublic.PublicTree.toTerm_typeArgsSafe S x, ScopePublic.PublicTree.toTermSlots_typeArgsSafe S xs⟩
end

mutual
  /-- 実行時の値の項は記号の適用を含まないので、どの表でも条件を満たす。 -/
  theorem Val.toTerm?_typeArgsSafe (S : List SortSlot) (v : Val) (t : Term) (h : v.toTerm? = some t) :
      t.TypeArgsSafe S := by
    cases v with
    | const k => cases k <;> first
      | (simp only [Val.toTerm?, Option.some.injEq] at h; subst h; trivial)
      | (simp [Val.toTerm?] at h)
    | con c _ vs =>
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      exact Val.toTermSlots_typeArgsSafe S vs
    | list vs =>
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      exact Val.toTermSlots_typeArgsSafe S vs
    | setV vs =>
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      exact Val.toTermSlots_typeArgsSafe S vs
    | mapV ks vs =>
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      exact ⟨Val.toTermSlots_typeArgsSafe S ks, Val.toTermSlots_typeArgsSafe S vs⟩
    | atError d =>
      simp only [Val.toTerm?, Option.some.injEq] at h; subst h
      exact ⟨ScopePublic.PublicTree.toTerm_typeArgsSafe S _, trivial⟩
    | _ => first
      | (simp only [Val.toTerm?, Option.some.injEq] at h; subst h; trivial)
      | (simp [Val.toTerm?] at h)
  /-- `Val.toTerm?_typeArgsSafe` のスロットの列の版。 -/
  theorem Val.toTermSlots_typeArgsSafe (S : List SortSlot) (vs : List Val) :
      Term.TypeArgsSafeSlots S (Val.toTermSlots vs) := by
    cases vs with
    | nil => trivial
    | cons v vs =>
      simp only [Val.toTermSlots]
      cases hv : v.toTerm? with
      | none => exact Val.toTermSlots_typeArgsSafe S vs
      | some t => exact ⟨Val.toTerm?_typeArgsSafe S v t hv, Val.toTermSlots_typeArgsSafe S vs⟩
end

/-- 実行時の値の項へ写す置換の像は、どの表でも条件を満たす。 -/
theorem ObservationEnv.values_images {S : List SortSlot} (σ : Nat → Val) :
    ∀ i u, (fun j => (σ j).toTerm? : ObservationEnv) i = some u → u.TypeArgsSafe S :=
  fun i u h => Val.toTerm?_typeArgsSafe S (σ i) u h

end Benitoite.Release.Refinement
