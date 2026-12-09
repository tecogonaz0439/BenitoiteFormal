import Benitoite.Release.Refinement.RangeScopeAlgebra
import Benitoite.Release.Refinement.LocalResolve

/-! # 値の改名と局所参照の解決による範囲閉性の保存

改名は型の篩の値変数も移すが、範囲の添字は変更しない。
閉包と検査済み要求の内部は、元の操作と同じく辿らない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem forall_map_scope {α β : Type} (f : α → β) (as : List α) (p : β → Prop) :
    (∀ b ∈ as.map f, p b) ↔ ∀ a ∈ as, p (f a) := by
  constructor
  · intro h a ha
    exact h (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact h a ha

private theorem renameKind_scope_iff (nr : Nat) (k : BuilderKind) (ξ : Nat → Nat) :
    (renameKind ξ k).RangesScoped nr ↔ k.RangesScoped nr := by
  cases k <;> simp only [renameKind, BuilderKind.RangesScoped, renameTy_rangesScoped_iff]

private theorem renameTel_scope_iff (nr : Nat) (t : Tel) (ξ : Nat → Nat) :
    (Tel.rawBind (renEnv ξ) t).RangesScoped nr ↔ t.RangesScoped nr :=
  Tel.rawBindValues_rangesScoped_iff nr t _

mutual
  /-- 値の改名は、型注釈と行原子を含めた範囲の上限を変更しない。 -/
  theorem Val.rename_rangesScoped_iff (nr : Nat) (v : Val) (ξ : Nat → Nat) :
      (v.rename ξ).RangesScoped nr ↔ v.RangesScoped nr := by
    cases v <;> simp only [Val.rename, Val.RangesScoped, forall_map_scope,
      renameTy_rangesScoped_iff, renameEff_rangesScoped_iff, renameTel_scope_iff,
      Val.renameList_rangesScoped_iff, Comp.rename_rangesScoped_iff,
      Val.rename_rangesScoped_iff]
  termination_by structural v

  /-- 値列の改名は範囲の上限を変更しない。 -/
  theorem Val.renameList_rangesScoped_iff (nr : Nat) (vs : List Val) (ξ : Nat → Nat) :
      Val.RangesScopedList nr (Val.renameList ξ vs) ↔ Val.RangesScopedList nr vs := by
    cases vs <;> simp only [Val.renameList, Val.RangesScopedList,
      Val.rename_rangesScoped_iff, Val.renameList_rangesScoped_iff]
  termination_by structural vs

  /-- 計算の改名は、節下の範囲の束縛も含めて範囲の上限を変更しない。 -/
  theorem Comp.rename_rangesScoped_iff (nr : Nat) (m : Comp) (ξ : Nat → Nat) :
      (m.rename ξ).RangesScoped nr ↔ m.RangesScoped nr := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.rename, Comp.RangesScoped,
        renameTy_rangesScoped_iff, Val.rename_rangesScoped_iff]
    all_goals simp only [Comp.rename, Comp.RangesScoped, forall_map_scope,
      renameKind_scope_iff, renameTy_rangesScoped_iff, renameEff_rangesScoped_iff,
      Val.rename_rangesScoped_iff, Val.renameList_rangesScoped_iff,
      Comp.rename_rangesScoped_iff, Arm.renameList_rangesScoped_iff,
      Clause.renameList_rangesScoped_iff]
  termination_by structural m

  /-- 腕列の改名はガードと本体の範囲の上限を変更しない。 -/
  theorem Arm.renameList_rangesScoped_iff (nr : Nat) (arms : List Arm) (ξ : Nat → Nat) :
      Arm.RangesScopedList nr (Arm.renameList ξ arms) ↔ Arm.RangesScopedList nr arms := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.renameList, Arm.RangesScopedList,
          Comp.rename_rangesScoped_iff, Arm.renameList_rangesScoped_iff]
  termination_by structural arms

  /-- 節列の改名は、範囲の束縛の個数を変更しない。 -/
  theorem Clause.renameList_rangesScoped_iff (nr : Nat) (cs : List Clause) (ξ : Nat → Nat) :
      Clause.RangesScopedList nr (Clause.renameList ξ cs) ↔ Clause.RangesScopedList nr cs := by
    cases cs with
    | nil => trivial
    | cons cl cs =>
      cases cl <;> simp only [Clause.renameList, Clause.RangesScopedList,
        renameTy_rangesScoped_iff, Comp.rename_rangesScoped_iff, Clause.renameList_rangesScoped_iff]
  termination_by structural cs
end

/-- 改名による値の範囲閉性の保存。 -/
theorem Val.RangesScoped.rename {nr : Nat} (v : Val) (h : v.RangesScoped nr) (ξ : Nat → Nat) :
    (v.rename ξ).RangesScoped nr := (Val.rename_rangesScoped_iff nr v ξ).mpr h

/-- 改名による値列の範囲閉性の保存。 -/
theorem Val.RangesScoped.renameList {nr : Nat} (vs : List Val)
    (h : Val.RangesScopedList nr vs) (ξ : Nat → Nat) :
    Val.RangesScopedList nr (Val.renameList ξ vs) := (Val.renameList_rangesScoped_iff nr vs ξ).mpr h

/-- 改名による計算の範囲閉性の保存。 -/
theorem Comp.RangesScoped.rename {nr : Nat} (m : Comp) (h : m.RangesScoped nr) (ξ : Nat → Nat) :
    (m.rename ξ).RangesScoped nr := (Comp.rename_rangesScoped_iff nr m ξ).mpr h

/-- 改名による腕列の範囲閉性の保存。 -/
theorem Arm.RangesScoped.renameList {nr : Nat} (arms : List Arm)
    (h : Arm.RangesScopedList nr arms) (ξ : Nat → Nat) :
    Arm.RangesScopedList nr (Arm.renameList ξ arms) := (Arm.renameList_rangesScoped_iff nr arms ξ).mpr h

/-- 改名による節列の範囲閉性の保存。 -/
theorem Clause.RangesScoped.renameList {nr : Nat} (cs : List Clause)
    (h : Clause.RangesScopedList nr cs) (ξ : Nat → Nat) :
    Clause.RangesScopedList nr (Clause.renameList ξ cs) := (Clause.renameList_rangesScoped_iff nr cs ξ).mpr h

mutual
  /-- 局所参照の解決は、値の範囲の上限を変更しない。 -/
  theorem Val.resolveLocals_rangesScoped_iff (nr : Nat) (v : Val) (ρ : Nat → LocalRef) :
      (v.resolveLocals ρ).RangesScoped nr ↔ v.RangesScoped nr := by
    cases v <;> simp only [Val.resolveLocals, Val.RangesScoped,
      Val.resolveLocalsList_rangesScoped_iff, Comp.resolveLocals_rangesScoped_iff,
      Val.resolveLocals_rangesScoped_iff]
  termination_by structural v

  /-- 局所参照の解決は、値列の範囲の上限を変更しない。 -/
  theorem Val.resolveLocalsList_rangesScoped_iff (nr : Nat) (vs : List Val) (ρ : Nat → LocalRef) :
      Val.RangesScopedList nr (Val.resolveLocalsList ρ vs) ↔ Val.RangesScopedList nr vs := by
    cases vs <;> simp only [Val.resolveLocalsList, Val.RangesScopedList,
      Val.resolveLocals_rangesScoped_iff, Val.resolveLocalsList_rangesScoped_iff]
  termination_by structural vs

  /-- 局所参照の解決は、計算の範囲の上限を変更しない。 -/
  theorem Comp.resolveLocals_rangesScoped_iff (nr : Nat) (m : Comp) (ρ : Nat → LocalRef) :
      (m.resolveLocals ρ).RangesScoped nr ↔ m.RangesScoped nr := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.resolveLocals, Comp.RangesScoped,
        Val.resolveLocals_rangesScoped_iff]
    all_goals simp only [Comp.resolveLocals, Comp.RangesScoped,
      Val.resolveLocals_rangesScoped_iff, Val.resolveLocalsList_rangesScoped_iff,
      Comp.resolveLocals_rangesScoped_iff, Arm.resolveLocalsList_rangesScoped_iff,
      Clause.resolveLocalsList_rangesScoped_iff]
  termination_by structural m

  /-- 局所参照の解決は、腕列の範囲の上限を変更しない。 -/
  theorem Arm.resolveLocalsList_rangesScoped_iff (nr : Nat) (arms : List Arm) (ρ : Nat → LocalRef) :
      Arm.RangesScopedList nr (Arm.resolveLocalsList ρ arms) ↔ Arm.RangesScopedList nr arms := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.resolveLocalsList, Arm.RangesScopedList,
          Comp.resolveLocals_rangesScoped_iff, Arm.resolveLocalsList_rangesScoped_iff]
  termination_by structural arms

  /-- 局所参照の解決は、節列の範囲の上限を変更しない。 -/
  theorem Clause.resolveLocalsList_rangesScoped_iff (nr : Nat) (cs : List Clause) (ρ : Nat → LocalRef) :
      Clause.RangesScopedList nr (Clause.resolveLocalsList ρ cs) ↔ Clause.RangesScopedList nr cs := by
    cases cs with
    | nil => trivial
    | cons cl cs =>
      cases cl <;> simp only [Clause.resolveLocalsList, Clause.RangesScopedList,
        Comp.resolveLocals_rangesScoped_iff, Clause.resolveLocalsList_rangesScoped_iff]
  termination_by structural cs
end

/-- 局所参照の解決による値の範囲閉性の保存。 -/
theorem Val.RangesScoped.resolveLocals {nr : Nat} (v : Val) (h : v.RangesScoped nr) (ρ : Nat → LocalRef) :
    (v.resolveLocals ρ).RangesScoped nr := (Val.resolveLocals_rangesScoped_iff nr v ρ).mpr h

/-- 局所参照の解決による値列の範囲閉性の保存。 -/
theorem Val.RangesScoped.resolveLocalsList {nr : Nat} (vs : List Val)
    (h : Val.RangesScopedList nr vs) (ρ : Nat → LocalRef) :
    Val.RangesScopedList nr (Val.resolveLocalsList ρ vs) := (Val.resolveLocalsList_rangesScoped_iff nr vs ρ).mpr h

/-- 局所参照の解決による計算の範囲閉性の保存。 -/
theorem Comp.RangesScoped.resolveLocals {nr : Nat} (m : Comp) (h : m.RangesScoped nr) (ρ : Nat → LocalRef) :
    (m.resolveLocals ρ).RangesScoped nr := (Comp.resolveLocals_rangesScoped_iff nr m ρ).mpr h

/-- 局所参照の解決による腕列の範囲閉性の保存。 -/
theorem Arm.RangesScoped.resolveLocalsList {nr : Nat} (arms : List Arm)
    (h : Arm.RangesScopedList nr arms) (ρ : Nat → LocalRef) :
    Arm.RangesScopedList nr (Arm.resolveLocalsList ρ arms) := (Arm.resolveLocalsList_rangesScoped_iff nr arms ρ).mpr h

/-- 局所参照の解決による節列の範囲閉性の保存。 -/
theorem Clause.RangesScoped.resolveLocalsList {nr : Nat} (cs : List Clause)
    (h : Clause.RangesScopedList nr cs) (ρ : Nat → LocalRef) :
    Clause.RangesScopedList nr (Clause.resolveLocalsList ρ cs) := (Clause.resolveLocalsList_rangesScoped_iff nr cs ρ).mpr h

end
end Benitoite.Release.Refinement
