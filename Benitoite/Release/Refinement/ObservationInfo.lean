import Benitoite.Release.Refinement.Observation

/-! # 観測の情報の順序

部分の評価 `Term.observe` と全域のモデル `Term.interpret` を比べる順序。全域のモデルは構成子の値・リスト・
写像・集合の項の欄を `Term.interpret` で読み、部分の評価は欄を `Term.observe` で読むので、
二つは等号でなくこの順序で並ぶ。 -/
namespace Benitoite.Release.Refinement

mutual
  inductive Observation.InfoLE : Observation → Observation → Prop where
    | refl (o) : InfoLE o o
    | list {xs ys} : Observation.SlotsInfoLE xs ys → InfoLE (.listValue xs) (.listValue ys)
    | map {ks ls vs ws} : Observation.SlotsInfoLE ks ls → Observation.SlotsInfoLE vs ws →
        InfoLE (.mapValue ks vs) (.mapValue ls ws)
    | set {xs ys} : Observation.SlotsInfoLE xs ys → InfoLE (.setValue xs) (.setValue ys)
    | data {c xs ys} : Observation.SlotsInfoLE xs ys → InfoLE (.dataValue c xs) (.dataValue c ys)
  inductive Observation.OptionInfoLE : Option Observation → Option Observation → Prop where
    | none (o) : OptionInfoLE none o
    | some {o p} : Observation.InfoLE o p → OptionInfoLE (some o) (some p)
  inductive Observation.SlotsInfoLE : List (Option Observation) → List (Option Observation) → Prop where
    | nil : SlotsInfoLE [] []
    | cons {x y xs ys} : Observation.OptionInfoLE x y → SlotsInfoLE xs ys →
        SlotsInfoLE (x::xs) (y::ys)
end

def ObservationEnvModel.InfoLE (η ξ : ObservationEnvModel) : Prop :=
  ∀ i, Observation.OptionInfoLE (η i) (ξ i)

theorem Observation.InfoLE.sort {o p} (h : InfoLE o p) : o.sort = p.sort := by
  cases h <;> rfl

theorem Observation.SlotsInfoLE.length {xs ys} (h : SlotsInfoLE xs ys) : xs.length = ys.length := by
  cases h with
  | nil => rfl
  | cons _ hs => exact congrArg Nat.succ hs.length

theorem Observation.SlotsInfoLE.get {xs ys} (h : SlotsInfoLE xs ys) (i : Nat) :
    match xs[i]?, ys[i]? with
    | none, none => True
    | some x, some y => OptionInfoLE x y
    | _, _ => False := by
  cases h with
  | nil => trivial
  | cons h hs => cases i with
    | zero => exact h
    | succ i => exact hs.get i

/-- `alignTo` は観測の情報の順序を保つ。 -/
theorem Observation.alignTo_infoLE {s : Option «Sort»} {a b : Observation}
    (h : Observation.InfoLE a b) :
    Observation.OptionInfoLE (Observation.alignTo s (some a)) (Observation.alignTo s (some b)) := by
  cases s with
  | none => exact .some h
  | some s =>
    have hs : a.sort = b.sort := h.sort
    simp only [Observation.alignTo]
    by_cases hsa : a.sort = s
    · have hsb : b.sort = s := hs.symm.trans hsa
      simp only [hsa, hsb, if_true]
      exact .some h
    · have hsb : b.sort ≠ s := fun hh => hsa (hs.trans hh)
      simp only [hsa, hsb, if_false]
      exact .some (.refl _)

/-- 固定の sort へそろえた結果は、元の観測の情報の順序を保つ。 -/
theorem Observation.alignTo_fixed_infoLE {s : «Sort»} {a b : Observation}
    (h : Observation.InfoLE a b) :
    Observation.InfoLE (if a.sort = s then a else Observation.default s)
      (if b.sort = s then b else Observation.default s) := by
  have hs : a.sort = b.sort := h.sort
  by_cases hsa : a.sort = s
  · have hsb : b.sort = s := hs.symm.trans hsa
    simpa only [hsa, hsb, if_true] using h
  · have hsb : b.sort ≠ s := fun hh => hsa (hs.trans hh)
    simpa only [hsa, hsb, if_false] using (Observation.InfoLE.refl (Observation.default s))

private theorem optionInfo_integer_inv {a : Int} {y : Option Observation}
    (h : Observation.OptionInfoLE (Option.some (Observation.integer a)) y) :
    y = Option.some (Observation.integer a) := by
  cases h with
  | some h =>
    cases h with
    | refl => rfl

private theorem SlotsInfoLE_refl (xs : List (Option Observation)) : Observation.SlotsInfoLE xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases x with
    | none => exact .cons (.none _) ih
    | some o => exact .cons (.some (.refl o)) ih

private theorem optionInfo_list_inv {xs : List (Option Observation)} {y : Option Observation}
    (h : Observation.OptionInfoLE (Option.some (Observation.listValue xs)) y) :
    ∃ ys, y = Option.some (Observation.listValue ys) ∧ Observation.SlotsInfoLE xs ys := by
  cases h with
  | some h =>
    cases h with
    | refl => exact ⟨xs, rfl, SlotsInfoLE_refl xs⟩
    | list h => exact ⟨_, rfl, h⟩

private theorem filterTarget_infoLE {a b : Observation} (h : Observation.InfoLE a b)
    {o : Observation} (ha : Observation.filterTarget (some a) = some o) :
    ∃ o', Observation.filterTarget (some b) = some o' ∧ Observation.InfoLE o o' := by
  cases h with
  | refl => exact ⟨o, ha, .refl o⟩
  | list hsl =>
    simp only [Observation.filterTarget] at ha ⊢
    cases ha
    exact ⟨_, rfl, .list hsl⟩
  | map hk hv =>
    simp only [Observation.filterTarget] at ha ⊢
    cases ha
    exact ⟨_, rfl, .map hk hv⟩
  | set hsl =>
    simp only [Observation.filterTarget] at ha ⊢
    cases ha
    exact ⟨_, rfl, .set hsl⟩
  | data hsl =>
    simp only [Observation.filterTarget] at ha ⊢
    cases ha
    exact ⟨_, rfl, .data hsl⟩

private theorem SlotsInfoLE_drop {xs ys : List (Option Observation)} (h : Observation.SlotsInfoLE xs ys) (n : Nat) :
    Observation.SlotsInfoLE (xs.drop n) (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => simpa using h
  | succ n ih =>
    cases h with
    | nil => exact .nil
    | cons hxy htail =>
      simpa [List.drop_succ_cons] using ih htail

private theorem SlotsInfoLE_take {xs ys : List (Option Observation)} (h : Observation.SlotsInfoLE xs ys) (n : Nat) :
    Observation.SlotsInfoLE (xs.take n) (ys.take n) := by
  induction n generalizing xs ys with
  | zero => exact .nil
  | succ n ih =>
    cases h with
    | nil => exact .nil
    | cons hxy htail =>
      simp only [List.take_succ_cons]
      exact .cons hxy (ih htail)

private theorem SlotsInfoLE_lookup {xs ys : List (Option Observation)} (h : Observation.SlotsInfoLE xs ys) (i : Nat)
    {x : Observation} (hx : xs[i]? = some (some x)) :
    ∃ y, ys[i]? = some (some y) ∧ Observation.InfoLE x y := by
  have hg := h.get i
  cases hy : ys[i]? with
  | none => simp [hx, hy] at hg
  | some y =>
    simp only [hx, hy] at hg
    cases y with
    | none => cases hg
    | some y =>
      cases hg with
      | some hxy => exact ⟨y, rfl, hxy⟩

private theorem eval_listAt_infoLE {vals vals' : List (Option Observation)} {o : Observation}
    (h : Observation.SlotsInfoLE vals vals')
    (he : LogicBuiltin.eval .listAt vals = some o) :
    ∃ o', LogicBuiltin.eval .listAt vals' = some o' ∧ Observation.InfoLE o o' := by
  cases h with
  | nil => simp [LogicBuiltin.eval] at he
  | @cons v1 v1' rest rest' h1 hs =>
    cases hs with
    | nil => simp [LogicBuiltin.eval] at he
    | @cons v2 v2' rest2 rest2' h2 hs2 =>
      cases hs2 with
      | nil =>
        cases v1 with
        | none => simp [LogicBuiltin.eval] at he
        | some o1 =>
          cases o1 with
          | listValue xs =>
            obtain ⟨ys, hv1', hxs⟩ := optionInfo_list_inv h1
            subst v1'
            cases v2 with
            | none => simp [LogicBuiltin.eval] at he
            | some o2 =>
              cases o2 with
              | integer i =>
                have hv2' := optionInfo_integer_inv h2
                subst v2'
                simp only [LogicBuiltin.eval] at he
                split at he
                · rename_i hbound
                  cases hx : xs[i.toNat]? with
                  | none => simp [hx, Observation.filterTarget] at he
                  | some slot =>
                    cases slot with
                    | none => simp [hx, Observation.filterTarget] at he
                    | some ox =>
                      have hfilt : Observation.filterTarget (some ox) = some o := by
                        simpa [hx] using he
                      obtain ⟨oy, hy, hle⟩ := SlotsInfoLE_lookup hxs i.toNat hx
                      obtain ⟨o', hf', hle'⟩ := filterTarget_infoLE hle hfilt
                      have hlen := hxs.length
                      have hbound' : (0 : Int) ≤ i ∧ i < (ys.length : Int) := by
                        constructor
                        · exact hbound.1
                        · have hc : (ys.length : Int) = (xs.length : Int) := by
                            exact_mod_cast hlen.symm
                          omega
                      refine ⟨o', ?_, hle'⟩
                      simp only [LogicBuiltin.eval]
                      rw [if_pos hbound']
                      simpa [hy] using hf'
                · simp at he
              | _ => simp [LogicBuiltin.eval] at he
          | _ => simp [LogicBuiltin.eval] at he
      | cons _ _ => simp [LogicBuiltin.eval] at he

private theorem eval_listSlice_infoLE {vals vals' : List (Option Observation)} {o : Observation}
    (h : Observation.SlotsInfoLE vals vals')
    (he : LogicBuiltin.eval .listSlice vals = some o) :
    ∃ o', LogicBuiltin.eval .listSlice vals' = some o' ∧ Observation.InfoLE o o' := by
  cases h with
  | nil => simp [LogicBuiltin.eval] at he
  | @cons v1 v1' rest rest' h1 hs =>
    cases hs with
    | nil => simp [LogicBuiltin.eval] at he
    | @cons v2 v2' rest2 rest2' h2 hs2 =>
      cases hs2 with
      | nil => simp [LogicBuiltin.eval] at he
      | @cons v3 v3' rest3 rest3' h3 hs3 =>
        cases hs3 with
        | nil =>
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | listValue xs =>
              obtain ⟨ys, hv1', hxs⟩ := optionInfo_list_inv h1
              subst v1'
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | integer a =>
                  have hv2' := optionInfo_integer_inv h2
                  subst v2'
                  cases v3 with
                  | none => simp [LogicBuiltin.eval] at he
                  | some o3 =>
                    cases o3 with
                    | integer b =>
                      have hv3' := optionInfo_integer_inv h3
                      subst v3'
                      simp only [LogicBuiltin.eval] at he
                      split at he
                      · rename_i hbound
                        simp only [Option.some.injEq] at he
                        subst o
                        have hlen := hxs.length
                        have hbound' : (0 : Int) ≤ a ∧ a ≤ b ∧ b ≤ (ys.length : Int) := by
                          refine ⟨hbound.1, hbound.2.1, ?_⟩
                          have hc : (ys.length : Int) = (xs.length : Int) := by
                            exact_mod_cast hlen.symm
                          omega
                        have hsl : Observation.SlotsInfoLE
                            ((xs.drop a.toNat).take (b - a).toNat)
                            ((ys.drop a.toNat).take (b - a).toNat) :=
                          SlotsInfoLE_take (SlotsInfoLE_drop hxs a.toNat) (b - a).toNat
                        refine ⟨_, ?_, .list hsl⟩
                        simp only [LogicBuiltin.eval]
                        rw [if_pos hbound']
                      · simp at he
                    | _ => simp [LogicBuiltin.eval] at he
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he
        | cons _ _ => simp [LogicBuiltin.eval] at he

private theorem optionInfo_string_inv {s : String} {y : Option Observation}
    (h : Observation.OptionInfoLE (Option.some (Observation.string s)) y) :
    y = Option.some (Observation.string s) := by
  cases h with
  | some h =>
    cases h with
    | refl => rfl

private theorem eval_regexMatch_infoLE {vals vals' : List (Option Observation)}
    (h : Observation.SlotsInfoLE vals vals') {o : Observation}
    (he : LogicBuiltin.eval .regexMatch vals = some o) :
    ∃ o', LogicBuiltin.eval .regexMatch vals' = some o' ∧ Observation.InfoLE o o' := by
  cases h with
  | nil => simp [LogicBuiltin.eval] at he
  | @cons v1 v1' rest rest' h1 hs =>
    cases hs with
    | nil => simp [LogicBuiltin.eval] at he
    | @cons v2 v2' rest2 rest2' h2 hs2 =>
      cases rest2 with
      | cons _ _ => simp [LogicBuiltin.eval] at he
      | nil =>
        cases hs2
        cases v1 with
        | none => simp [LogicBuiltin.eval] at he
        | some o1 =>
          cases o1 with
          | string text =>
            have hv1' := optionInfo_string_inv h1
            subst hv1'
            cases v2 with
            | none => simp [LogicBuiltin.eval] at he
            | some o2 =>
              cases o2 with
              | string pattern =>
                have hv2' := optionInfo_string_inv h2
                subst hv2'
                simp only [LogicBuiltin.eval, Option.some.injEq] at he
                subst o
                exact ⟨_, rfl, .refl _⟩
              | _ => simp [LogicBuiltin.eval] at he
          | _ => simp [LogicBuiltin.eval] at he

private theorem eval_regexPattern_infoLE {vals vals' : List (Option Observation)}
    (h : Observation.SlotsInfoLE vals vals') {o : Observation}
    (he : LogicBuiltin.eval .regexPattern vals = some o) :
    ∃ o', LogicBuiltin.eval .regexPattern vals' = some o' ∧ Observation.InfoLE o o' := by
  cases h with
  | nil => simp [LogicBuiltin.eval] at he
  | @cons v1 v1' rest rest' h1 hs =>
    cases hs with
    | nil =>
      cases v1 with
      | none => simp [LogicBuiltin.eval] at he
      | some o1 =>
        cases o1 with
        | string pattern =>
          have hv1' := optionInfo_string_inv h1
          subst hv1'
          simp only [LogicBuiltin.eval, Option.some.injEq] at he
          subst o
          exact ⟨_, rfl, .refl _⟩
        | _ => simp [LogicBuiltin.eval] at he
    | cons _ _ => simp [LogicBuiltin.eval] at he

/-- 組込みの論理関数は、引数のスロットの情報の順序を保つ。 -/
theorem LogicBuiltin.eval_infoLE {b : LogicBuiltin}
    {vals vals' : List (Option Observation)} (h : Observation.SlotsInfoLE vals vals')
    {o : Observation} (he : b.eval vals = some o) :
    ∃ o', b.eval vals' = some o' ∧ Observation.InfoLE o o' := by
  cases b with
  | intDiv =>
    cases h with
    | nil => simp [LogicBuiltin.eval] at he
    | @cons v1 v1' rest rest' h1 hs =>
      cases hs with
      | nil => simp [LogicBuiltin.eval] at he
      | @cons v2 v2' rest2 rest2' h2 hs2 =>
        cases rest2 with
        | cons _ _ => simp [LogicBuiltin.eval] at he
        | nil =>
          cases hs2
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | integer a =>
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | integer k =>
                  by_cases hk : k = 0
                  · simp [LogicBuiltin.eval, hk] at he
                  · simp only [LogicBuiltin.eval, hk, if_false, Option.some.injEq] at he
                    have h1e := optionInfo_integer_inv h1
                    have h2e := optionInfo_integer_inv h2
                    subst h1e
                    subst h2e
                    have ho : o = .integer (a.tdiv k) := he.symm
                    subst ho
                    exact ⟨.integer (a.tdiv k), by simp [LogicBuiltin.eval, hk], .refl _⟩
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he
  | intMod =>
    cases h with
    | nil => simp [LogicBuiltin.eval] at he
    | @cons v1 v1' rest rest' h1 hs =>
      cases hs with
      | nil => simp [LogicBuiltin.eval] at he
      | @cons v2 v2' rest2 rest2' h2 hs2 =>
        cases rest2 with
        | cons _ _ => simp [LogicBuiltin.eval] at he
        | nil =>
          cases hs2
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | integer a =>
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | integer k =>
                  by_cases hk : k = 0
                  · simp [LogicBuiltin.eval, hk] at he
                  · simp only [LogicBuiltin.eval, hk, if_false, Option.some.injEq] at he
                    have h1e := optionInfo_integer_inv h1
                    have h2e := optionInfo_integer_inv h2
                    subst h1e
                    subst h2e
                    have ho : o = .integer (a.tmod k) := he.symm
                    subst ho
                    exact ⟨.integer (a.tmod k), by simp [LogicBuiltin.eval, hk], .refl _⟩
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he

  | listAt => exact eval_listAt_infoLE h he
  | listSlice => exact eval_listSlice_infoLE h he
  | regexMatch => exact eval_regexMatch_infoLE h he
  | regexPattern => exact eval_regexPattern_infoLE h he
  | dataSize => simp [LogicBuiltin.eval] at he
  | fieldProj => simp [LogicBuiltin.eval] at he

/-- 組込みの論理関数が値を返すときの、引数の形。 -/
theorem LogicBuiltin.eval_args_shape {b : LogicBuiltin}
    {vals : List (Option Observation)} {o : Observation}
    (he : b.eval vals = some o) :
    match b with
    | .intDiv | .intMod => ∃ a k : Int, vals = [some (.integer a), some (.integer k)]
    | .listAt => ∃ xs : List (Option Observation), ∃ i : Int,
        vals = [some (.listValue xs), some (.integer i)]
    | .listSlice => ∃ xs : List (Option Observation), ∃ a b : Int,
        vals = [some (.listValue xs), some (.integer a), some (.integer b)]
    | .regexMatch => ∃ text pattern : String,
        vals = [some (.string text), some (.string pattern)]
    | .regexPattern => ∃ pattern : String, vals = [some (.string pattern)]
    | .dataSize => False
    | .fieldProj .. => False := by
  cases b with
  | dataSize => simp [LogicBuiltin.eval] at he
  | fieldProj => simp [LogicBuiltin.eval] at he
  | intDiv =>
    cases vals with
    | nil => simp [LogicBuiltin.eval] at he
    | cons v1 rest =>
      cases rest with
      | nil => simp [LogicBuiltin.eval] at he
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [LogicBuiltin.eval] at he
        | nil =>
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | integer a =>
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | integer k =>
                  by_cases hk : k = 0
                  · simp [LogicBuiltin.eval, hk] at he
                  · simp only [LogicBuiltin.eval, hk, if_false, Option.some.injEq] at he
                    exact ⟨a, k, rfl⟩
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he
  | intMod =>
    cases vals with
    | nil => simp [LogicBuiltin.eval] at he
    | cons v1 rest =>
      cases rest with
      | nil => simp [LogicBuiltin.eval] at he
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [LogicBuiltin.eval] at he
        | nil =>
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | integer a =>
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | integer k =>
                  by_cases hk : k = 0
                  · simp [LogicBuiltin.eval, hk] at he
                  · simp only [LogicBuiltin.eval, hk, if_false, Option.some.injEq] at he
                    exact ⟨a, k, rfl⟩
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he
  | listAt =>
    cases vals with
    | nil => simp [LogicBuiltin.eval] at he
    | cons v1 rest =>
      cases rest with
      | nil => simp [LogicBuiltin.eval] at he
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [LogicBuiltin.eval] at he
        | nil =>
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | listValue xs =>
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | integer i =>
                  simp only [LogicBuiltin.eval] at he
                  split at he
                  · exact ⟨xs, i, rfl⟩
                  · simp at he
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he
  | listSlice =>
    cases vals with
    | nil => simp [LogicBuiltin.eval] at he
    | cons v1 rest =>
      cases rest with
      | nil => simp [LogicBuiltin.eval] at he
      | cons v2 rest2 =>
        cases rest2 with
        | nil => simp [LogicBuiltin.eval] at he
        | cons v3 rest3 =>
          cases rest3 with
          | cons _ _ => simp [LogicBuiltin.eval] at he
          | nil =>
            cases v1 with
            | none => simp [LogicBuiltin.eval] at he
            | some o1 =>
              cases o1 with
              | listValue xs =>
                cases v2 with
                | none => simp [LogicBuiltin.eval] at he
                | some o2 =>
                  cases o2 with
                  | integer a =>
                    cases v3 with
                    | none => simp [LogicBuiltin.eval] at he
                    | some o3 =>
                      cases o3 with
                      | integer b =>
                        simp only [LogicBuiltin.eval] at he
                        split at he
                        · exact ⟨xs, a, b, rfl⟩
                        · simp at he
                      | _ => simp [LogicBuiltin.eval] at he
                  | _ => simp [LogicBuiltin.eval] at he
              | _ => simp [LogicBuiltin.eval] at he

  | regexMatch =>
    cases vals with
    | nil => simp [LogicBuiltin.eval] at he
    | cons v1 rest =>
      cases rest with
      | nil => simp [LogicBuiltin.eval] at he
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [LogicBuiltin.eval] at he
        | nil =>
          cases v1 with
          | none => simp [LogicBuiltin.eval] at he
          | some o1 =>
            cases o1 with
            | string text =>
              cases v2 with
              | none => simp [LogicBuiltin.eval] at he
              | some o2 =>
                cases o2 with
                | string pattern => exact ⟨text, pattern, rfl⟩
                | _ => simp [LogicBuiltin.eval] at he
            | _ => simp [LogicBuiltin.eval] at he
  | regexPattern =>
    cases vals with
    | nil => simp [LogicBuiltin.eval] at he
    | cons v1 rest =>
      cases rest with
      | cons _ _ => simp [LogicBuiltin.eval] at he
      | nil =>
        cases v1 with
        | none => simp [LogicBuiltin.eval] at he
        | some o1 =>
          cases o1 with
          | string pattern => exact ⟨pattern, rfl⟩
          | _ => simp [LogicBuiltin.eval] at he

theorem LogicBuiltin.eval_args_no_target {b : LogicBuiltin}
    {vals : List (Option Observation)} {o : Observation}
    (he : b.eval vals = some o) :
    ∀ v ∈ vals, ∀ x, v = some x → ∀ k, x.sort ≠ .target k := by
  have hs := eval_args_shape he
  cases b with
  | intDiv =>
    rcases hs with ⟨a, k, rfl⟩
    intro v hv x hx j
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hv
    rcases hv with rfl | rfl <;> (cases hx; simp [Observation.sort])
  | intMod =>
    rcases hs with ⟨a, k, rfl⟩
    intro v hv x hx j
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hv
    rcases hv with rfl | rfl <;> (cases hx; simp [Observation.sort])
  | listAt =>
    rcases hs with ⟨xs, i, rfl⟩
    intro v hv x hx j
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hv
    rcases hv with rfl | rfl <;> (cases hx; simp [Observation.sort])
  | listSlice =>
    rcases hs with ⟨xs, a, b, rfl⟩
    intro v hv x hx j
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hv
    rcases hv with rfl | rfl | rfl <;> (cases hx; simp [Observation.sort])
  | regexMatch =>
    rcases hs with ⟨text, pattern, rfl⟩
    intro v hv x hx j
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hv
    rcases hv with rfl | rfl <;> (cases hx; simp [Observation.sort])
  | regexPattern =>
    rcases hs with ⟨pattern, rfl⟩
    intro v hv x hx j
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hv
    rcases hv with rfl <;> (cases hx; simp [Observation.sort])
  | dataSize => exact hs.elim
  | fieldProj => exact hs.elim

mutual
  theorem Observation.InfoLE.keyCode {o p} (h : InfoLE o p) {code}
      (hc : o.keyCode? = some code) : p.keyCode? = some code := by
    cases h with
    | refl => exact hc
    | @list xs ys hs | @data c xs ys hs =>
      simp only [Observation.keyCode?] at hc ⊢
      cases hk : keySlotCodes xs with
      | none => simp [hk] at hc
      | some codes => rw [Observation.SlotsInfoLE.keyCodes hs hk]; simpa only [hk] using hc
    | @set xs ys hs =>
      simp only [Observation.keyCode?] at hc ⊢
      cases hk : keySetCodes xs [] with
      | none => simp [hk] at hc
      | some codes => rw [Observation.SlotsInfoLE.setCodes hs [] hk]; simpa only [hk] using hc
    | @map ks ls vs ws hk hv =>
      simp only [Observation.keyCode?] at hc ⊢
      cases hm : keyMapCodes ks vs [] with
      | none => simp [hm] at hc
      | some codes => rw [Observation.SlotsInfoLE.mapCodes hk hv [] hm]; simpa only [hm] using hc
  termination_by sizeOf o
  theorem Observation.SlotsInfoLE.keyCodes {xs ys} (h : SlotsInfoLE xs ys) {codes}
      (hc : keySlotCodes xs = some codes) : keySlotCodes ys = some codes := by
    cases h with
    | nil => exact hc
    | @cons x y xs ys h hs =>
      cases h with
      | none => simp only [keySlotCodes, reduceCtorEq] at hc
      | @some o p ho =>
        simp only [keySlotCodes] at hc ⊢
        cases hk : Observation.keyCode? o with
        | none => simp [hk] at hc
        | some code =>
          rw [Observation.InfoLE.keyCode ho hk]
          cases ht : keySlotCodes xs with
          | none => simp [hk,ht] at hc
          | some codes => rw [Observation.SlotsInfoLE.keyCodes hs ht]; simpa only [hk,ht] using hc
  termination_by sizeOf xs
  theorem Observation.SlotsInfoLE.setCodes {xs ys} (h : SlotsInfoLE xs ys) (acc) {codes}
      (hc : keySetCodes xs acc = some codes) : keySetCodes ys acc = some codes := by
    cases h with
    | nil => exact hc
    | @cons x y xs ys h hs =>
      cases h with
      | none => simp only [keySetCodes, reduceCtorEq] at hc
      | @some o p ho =>
        simp only [keySetCodes] at hc ⊢
        cases hk : Observation.keyCode? o with
        | none => simp [hk] at hc
        | some code =>
          rw [Observation.InfoLE.keyCode ho hk]
          exact Observation.SlotsInfoLE.setCodes hs _ (by simpa [hk] using hc)
  termination_by sizeOf xs
  theorem Observation.SlotsInfoLE.mapCodes {ks ls vs ws}
      (hk : SlotsInfoLE ks ls) (hv : SlotsInfoLE vs ws) (acc) {codes}
      (hc : keyMapCodes ks vs acc = some codes) : keyMapCodes ls ws acc = some codes := by
    cases hk with
    | nil => cases hv with
      | nil => exact hc
      | cons => simp only [keyMapCodes, reduceCtorEq] at hc
    | @cons k l ks ls h hs =>
      cases hv with
      | nil => simp only [keyMapCodes, reduceCtorEq] at hc
      | @cons v w vs ws g gs =>
        cases h with
        | none => simp only [keyMapCodes, reduceCtorEq] at hc
        | @some o p ho => cases g with
          | none => simp only [keyMapCodes, reduceCtorEq] at hc
          | @some v w go =>
            simp only [keyMapCodes] at hc ⊢
            cases hh : Observation.keyCode? o with
            | none => simp [hh] at hc
            | some key =>
              rw [Observation.InfoLE.keyCode ho hh]
              cases gg : Observation.keyCode? v with
              | none => simp [hh,gg] at hc
              | some value =>
                rw [Observation.InfoLE.keyCode go gg]
                exact Observation.SlotsInfoLE.mapCodes hs gs _ (by simpa [hh,gg] using hc)
  termination_by sizeOf ks + sizeOf vs
end


mutual
  theorem Observation.InfoLE.trans {a b c} (h : InfoLE a b) (g : InfoLE b c) : InfoLE a c := by
    cases h with
    | refl => exact g
    | list hs => cases g with
      | refl => exact .list hs
      | list gs => exact .list (hs.trans gs)
    | map hk hv => cases g with
      | refl => exact .map hk hv
      | map gk gv => exact .map (hk.trans gk) (hv.trans gv)
    | set hs => cases g with
      | refl => exact .set hs
      | set gs => exact .set (hs.trans gs)
    | data hs => cases g with
      | refl => exact .data hs
      | data gs => exact .data (hs.trans gs)
  theorem Observation.OptionInfoLE.trans {a b c} (h : OptionInfoLE a b) (g : OptionInfoLE b c) : OptionInfoLE a c := by
    cases h with
    | none => exact .none _
    | some h => cases g with
      | some g => exact .some (h.trans g)
  theorem Observation.SlotsInfoLE.trans {a b c} (h : SlotsInfoLE a b) (g : SlotsInfoLE b c) : SlotsInfoLE a c := by
    cases h with
    | nil => cases g; exact .nil
    | cons h hs => cases g with
      | cons g gs => exact .cons (h.trans g) (hs.trans gs)
end

mutual
  theorem Observation.InfoLE.antisymm {a b} (h : InfoLE a b) (g : InfoLE b a) : a = b := by
    cases h with
    | refl => rfl
    | list hs => cases g with
      | refl => rfl
      | list gs => rw [hs.antisymm gs]
    | map hk hv => cases g with
      | refl => rfl
      | map gk gv => rw [hk.antisymm gk,hv.antisymm gv]
    | set hs => cases g with
      | refl => rfl
      | set gs => rw [hs.antisymm gs]
    | data hs => cases g with
      | refl => rfl
      | data gs => rw [hs.antisymm gs]
  theorem Observation.OptionInfoLE.antisymm {a b} (h : OptionInfoLE a b) (g : OptionInfoLE b a) : a = b := by
    cases h with
    | none => cases g; rfl
    | some h => cases g with
      | some g => rw [h.antisymm g]
  theorem Observation.SlotsInfoLE.antisymm {a b} (h : SlotsInfoLE a b) (g : SlotsInfoLE b a) : a = b := by
    cases h with
    | nil => rfl
    | cons h hs => cases g with
      | cons g gs => rw [h.antisymm g,hs.antisymm gs]
end

private theorem insertKey_keys {α : Type} (key : List Nat) (v : α) (xs : List (List Nat × α)) :
    (insertKey key v xs).map Prod.fst =
      if key ∈ xs.map Prod.fst then xs.map Prod.fst else xs.map Prod.fst ++ [key] := by
  induction xs with
  | nil => simp [insertKey]
  | cons x xs ih =>
    rcases x with ⟨k,w⟩
    by_cases hk : key = k
    · simp [insertKey,hk]
    · simp [insertKey,hk,ih]
      split <;> simp_all

private theorem mapKeys_keys {ks vs acc} (hl : ks.length = vs.length) :
    (mapKeys.go ks vs acc).map (List.map Prod.fst) = keySetCodes ks (acc.map Prod.fst) := by
  induction ks generalizing vs acc with
  | nil => cases vs <;> simp_all [mapKeys.go,keySetCodes]
  | cons k ks ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      cases k with
      | none => simp [mapKeys.go,keySetCodes]
      | some k =>
        simp only [mapKeys.go,keySetCodes]
        cases hk : k.keyCode? with
        | none => rfl
        | some code =>
          change (mapKeys.go ks vs (insertKey code v acc)).map (List.map Prod.fst) = _
          rw [ih (by simpa using hl),insertKey_keys]
          rfl

private theorem mapKeys_length_mono {ks ls vs ws} (hk : Observation.SlotsInfoLE ks ls)
    (hv : Observation.SlotsInfoLE vs ws) {n}
    (hn : (mapKeys ks vs).map List.length = some n) :
    (mapKeys ls ws).map List.length = some n := by
  have hl : ks.length = vs.length := by
    apply Classical.byContradiction
    intro hne
    have bad : ∀ (ks vs : List (Option Observation)) (acc), ks.length ≠ vs.length → mapKeys.go ks vs acc = none := by
      intro ks
      induction ks with
      | nil => intro vs acc hh; cases vs <;> simp_all [mapKeys.go]
      | cons k ks ih =>
        intro vs acc hh
        cases vs with
        | nil => simp [mapKeys.go]
        | cons v vs =>
          cases k with
          | none => rfl
          | some k => simp [mapKeys.go]; cases hcode : k.keyCode? <;> simp [ih vs _ (by simpa using hh)]
    simp [mapKeys,bad ks vs [] hne] at hn
  have hr : ls.length = ws.length := hk.length.symm.trans (hl.trans hv.length)
  have hkeys := mapKeys_keys (acc := []) hl
  have hkeys' := mapKeys_keys (acc := []) hr
  change (mapKeys.go ks vs []).map List.length = some n at hn
  cases hm : mapKeys.go ks vs [] with
  | none => simp [hm] at hn
  | some items =>
    have hc : keySetCodes ks [] = some (items.map Prod.fst) := by simpa [hm] using hkeys.symm
    have hc' := hk.setCodes [] hc
    simp only [List.map_nil] at hkeys'
    rw [hc'] at hkeys'
    cases hm' : mapKeys.go ls ws [] with
    | none => simp [hm'] at hkeys'
    | some items' =>
      have he : items'.length = items.length := by
        have hh := congrArg (Option.map List.length) hkeys'
        simpa [hm'] using hh
      simpa [mapKeys,hm',he] using (by simpa [hm] using hn : some items.length = some n)

theorem Observation.InfoLE.measure {o p} (h : InfoLE o p) (m : Measure) {r}
    (hm : o.measure m = some r) : p.measure m = some r := by
  cases h with
  | refl => exact hm
  | list hs => cases m <;> simpa [Observation.measure,hs.length] using hm
  | data hs => cases m <;> exact hm
  | @set xs ys hs =>
    cases m <;> try exact hm
    cases hk : keySetCodes xs [] with
    | none => simp [Observation.measure,hk] at hm
    | some cs => simpa [Observation.measure,hs.setCodes [] hk] using (by simpa [Observation.measure,hk] using hm)
  | @map ks ls vs ws hs ht =>
    cases m <;> try exact hm
    cases hk : (mapKeys ks vs).map List.length with
    | none => simp [Observation.measure,hk] at hm
    | some n => simpa only [Observation.measure,mapKeys_length_mono hs ht hk] using (by simpa [Observation.measure,hk] using hm)


theorem Observation.OptionInfoLE.refl (o : Option Observation) : OptionInfoLE o o := by
  cases o with
  | none => exact .none _
  | some o => exact .some (.refl o)

theorem Observation.OptionInfoLE.integer {n o} (h : OptionInfoLE (Option.some (.integer n)) o) :
    o = Option.some (.integer n) := by cases h with | some h => cases h; rfl

theorem Observation.OptionInfoLE.scalar {o p} (h : OptionInfoLE (Option.some o) p)
    (hs : o.sort ≠ .list ∧ o.sort ≠ .map ∧ o.sort ≠ .set ∧ o.sort ≠ .data) : p = Option.some o := by
  cases h with
  | some h => cases h <;> simp_all [Observation.sort]

theorem optionInfo_field_mono {o p} (h : Observation.OptionInfoLE o p) (r : FieldRef) :
    Observation.OptionInfoLE
      (do let .dataValue c xs ← o | none
          if c != r.constructor then none else do
            let some x ← xs[r.position]? | none
            if x.sort = r.result then some x else none)
      (do let .dataValue c xs ← p | none
          if c != r.constructor then none else do
            let some x ← xs[r.position]? | none
            if x.sort = r.result then some x else none) := by
  cases h with
  | none => exact .none _
  | some h =>
    cases h with
    | refl => exact .refl _
    | list _ | map _ _ | set _ => exact .none _
    | @data c xs ys hs =>
      dsimp only [Bind.bind,Option.bind]
      by_cases hc : c = r.constructor
      · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hh := hs.get r.position
        cases hx : xs[r.position]? <;> cases hy : ys[r.position]? <;> simp only [hx,hy] at hh
        all_goals try dsimp only [Bind.bind,Option.bind]
        all_goals try contradiction
        · exact .none _
        · rename_i x y
          cases hh with
          | none => exact .none _
          | @some o p ho =>
            by_cases hsort : o.sort = r.result
            · simp only [hsort,ho.sort.symm.trans hsort,↓reduceIte]; exact .some ho
            · have hsort' : p.sort ≠ r.result := fun hh => hsort (ho.sort.trans hh)
              simp only [hsort,hsort',↓reduceIte]; exact .none _
      · simp [hc]; exact .none _

theorem optionInfo_measure_mono {o p} (h : Observation.OptionInfoLE o p) (m : Measure) :
    Observation.OptionInfoLE (o.bind (Observation.measure m)) (p.bind (Observation.measure m)) := by
  cases h with
  | none => exact .none _
  | @some o p h =>
    simp only [Option.bind_some]
    cases hm : o.measure m with
    | none => exact .none _
    | some r => rw [h.measure m hm]; exact .some (.refl r)


theorem Observation.SlotsInfoLE.lookup {xs ys : List (Option Observation)} (h : SlotsInfoLE xs ys)
    (i : Nat) {x : Observation} (hx : xs[i]? = some (some x)) :
    ∃ y, ys[i]? = some (some y) ∧ InfoLE x y := by
  induction i generalizing xs ys with
  | zero =>
    cases h with
    | nil => simp at hx
    | cons hxy _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      cases hxy with
      | some h => exact ⟨_, by simp, h⟩
  | succ i ih =>
    cases h with
    | nil => simp at hx
    | cons _ hs => simpa using ih hs (by simpa using hx)

theorem Observation.InfoLE.eq_of_scalar {o p : Observation} (h : InfoLE o p)
    (hs : o.sort ≠ .list ∧ o.sort ≠ .map ∧ o.sort ≠ .set ∧ o.sort ≠ .data) : o = p := by
  cases h with
  | refl => rfl
  | list _ => exact (hs.1 rfl).elim
  | map _ _ => exact (hs.2.1 rfl).elim
  | set _ => exact (hs.2.2.1 rfl).elim
  | data _ => exact (hs.2.2.2 rfl).elim

/-- 部分の観測で射影できた欄は、順序で上の観測の射影より情報が少ない。 -/
theorem projectObserveOption_info {r : FieldRef} {v v' x : Observation}
    (h : projectObserveOption r (some v) = some x) (hv : Observation.InfoLE v v') :
    Observation.InfoLE x (v'.projectField r) := by
  have hx := projectObserveOption_projectField h
  cases hv with
  | refl => rw [hx]; exact .refl _
  | @data c xs ys hs =>
    by_cases hc : c = r.constructor
    · cases hslot : xs[r.position]? with
      | none => simp [projectObserveOption, hc, hslot] at h
      | some slot =>
        cases slot with
        | none => simp [projectObserveOption, hc, hslot] at h
        | some y =>
          by_cases hs' : y.sort = r.result
          · have hyx : y = x := by simpa [projectObserveOption, hc, hslot, hs'] using h
            subst hyx
            obtain ⟨z, hz, hyz⟩ := hs.lookup r.position hslot
            have hzs : z.sort = r.result := hyz.sort ▸ hs'
            simpa [Observation.projectField, hc, hz, hzs] using hyz
          · simp [projectObserveOption, hc, hslot, hs'] at h
    · simp [projectObserveOption, hc] at h
  | list _ | map _ _ | set _ => simp [projectObserveOption] at h

theorem projectPath_info_of_projectObservePath {rs : List FieldRef} {v v' o : Observation}
    (h : projectObservePath rs (some v) = some o) (hv : Observation.InfoLE v v') :
    ∃ o', projectPath rs (some v') = some o' ∧ Observation.InfoLE o o' := by
  induction rs generalizing v v' o with
  | nil =>
    have hvo : v = o := Option.some.inj h
    subst hvo
    exact ⟨v', rfl, hv⟩
  | cons r rs ih =>
    simp only [projectObservePath] at h
    cases hstep : projectObserveOption r (some v) with
    | none => rw [hstep, projectObservePath_none] at h; cases h
    | some x =>
      rw [hstep] at h
      simp only [projectPath]
      exact ih h (projectObserveOption_info hstep hv)

private theorem path_info_of_other {t : Term} {η : ObservationEnvModel} {v v' : Observation}
    (hf : ∀ r t', t ≠ .field r t') (hd : ∀ c xs, t ≠ .dataValue c xs)
    (ho : t.observe η = some v) (hi : t.interpret ι η = some v') (hle : Observation.InfoLE v v') :
    ∀ rs o', (fieldPathWrap rs t).observe η = some o' →
      ∃ o'', interpretPath ι η rs t = some o'' ∧ Observation.InfoLE o' o'' := by
  intro rs o' hw
  cases rs with
  | nil =>
    have hw2 : t.observe η = some o' := hw
    rw [interpretPath_nil, hi]
    have hvo : v = o' := Option.some.inj (ho.symm.trans hw2)
    subst hvo
    exact ⟨v', rfl, hle⟩
  | cons r rs =>
    rw [interpretPath_other hf hd, hi]
    have hproj : projectObservePath (r :: rs) (some v) = some o' := by
      rw [← ho, ← fieldPathWrap_observe_eq]; exact hw
    exact projectPath_info_of_projectObservePath hproj hle

/-- 部分の観測が成功したとき、全域のモデルはそれより情報の多い値を返す。
射影の列を付けた項についても同じ形で示す。 -/
theorem Term.observe_sound_path {t : Term} {η : ObservationEnvModel} {o : Observation}
    (h : t.observe η = some o) :
    (∃ o', t.interpret ι η = some o' ∧ Observation.InfoLE o o') ∧
      ∀ rs o', (fieldPathWrap rs t).observe η = some o' →
        ∃ o'', interpretPath ι η rs t = some o'' ∧ Observation.InfoLE o' o'' := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t o with
  | ind n ih =>
    have slots : ∀ (xs : List (Option Term)), sizeOf xs < n →
        Observation.SlotsInfoLE (observeSlots η xs) (interpretSlots ι η xs) := by
      intro xs hxs
      induction xs with
      | nil => exact .nil
      | cons x xs ihx =>
        have hrest : sizeOf xs < n := by simp at hxs; omega
        cases x with
        | none => exact .cons (.none _) (ihx hrest)
        | some a =>
          have ha : sizeOf a < n := by simp at hxs; omega
          cases hao : a.observe η with
          | none =>
            simp only [observeSlots, interpretSlots, hao]
            exact .cons (.none _) (ihx hrest)
          | some v =>
            obtain ⟨v', hv', hle⟩ := (ih (sizeOf a) ha hao rfl).1
            simp only [observeSlots, interpretSlots, hao, hv']
            exact .cons (.some hle) (ihx hrest)
    cases t with
    | field r t =>
      cases ht : t.observe η with
      | none => simp [field_observe_eq, ht, projectObserveOption] at h
      | some v =>
        have ih' := (ih (sizeOf t) (by simp at hn; omega) ht rfl).2
        exact ⟨ih' [r] o h, fun rs o' hw => ih' (r :: rs) o' hw⟩
    | dataValue c xs =>
      have hs := slots xs (by simp at hn; omega)
      have hv : o = .dataValue c (observeSlots η xs) := by
        simp only [Term.observe, Option.some.injEq] at h; exact h.symm
      subst hv
      refine ⟨⟨_, rfl, .data hs⟩, fun rs o' hw => ?_⟩
      cases rs with
      | nil =>
        have hw2 : (Term.dataValue c xs).observe η = some o' := hw
        simp only [Term.observe, Option.some.injEq] at hw2
        subst hw2
        exact ⟨_, rfl, .data hs⟩
      | cons r rs =>
        have hw' : (fieldPathWrap rs (.field r (.dataValue c xs))).observe η = some o' := hw
        by_cases hc : c = r.constructor
        · cases hslot : xs[r.position]? with
          | none =>
            have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
              simp [Term.observe, observeSlots_lookup, hc, hslot]
            simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
          | some slot =>
            cases slot with
            | none =>
              have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
                simp [Term.observe, observeSlots_lookup, hc, hslot]
              simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
            | some a =>
              cases ha : a.observe η with
              | none =>
                have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
                  simp [Term.observe, observeSlots_lookup, hc, hslot, ha]
                simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
              | some x =>
                by_cases hs' : x.sort = r.result
                · have hfield : (Term.field r (.dataValue c xs)).observe η = a.observe η := by
                    simp [Term.observe, observeSlots_lookup, hc, hslot, ha, hs']
                  have hwa : (fieldPathWrap rs a).observe η = some o' := by
                    rw [fieldPathWrap_observe_eq, ← hfield, ← fieldPathWrap_observe_eq]
                    exact hw'
                  have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
                  have iha := ih (sizeOf a) (by simp at smaller; simp at hn; omega) ha rfl
                  obtain ⟨x', haint, hxx⟩ := iha.1
                  simp only [interpretPath, hc, ↓reduceIte,
                    interpretPathSlot_lookup_cons_of_sort_eq hslot haint (hxx.sort ▸ hs')]
                  exact iha.2 rs o' hwa
                · have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
                    simp [Term.observe, observeSlots_lookup, hc, hslot, ha, hs']
                  simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
        · have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
            simp [Term.observe, hc]
          simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
    | listValue xs =>
      have hs := slots xs (by simp at hn; omega)
      have hv : o = .listValue (observeSlots η xs) := by
        simp only [Term.observe, Option.some.injEq] at h; exact h.symm
      subst hv
      exact ⟨⟨_, rfl, .list hs⟩, path_info_of_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) rfl rfl (.list hs)⟩
    | setValue xs =>
      have hs := slots xs (by simp at hn; omega)
      have hv : o = .setValue (observeSlots η xs) := by
        simp only [Term.observe, Option.some.injEq] at h; exact h.symm
      subst hv
      exact ⟨⟨_, rfl, .set hs⟩, path_info_of_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) rfl rfl (.set hs)⟩
    | mapValue ks vs =>
      have hk := slots ks (by simp at hn; omega)
      have hs := slots vs (by simp at hn; omega)
      have hv : o = .mapValue (observeSlots η ks) (observeSlots η vs) := by
        simp only [Term.observe, Option.some.injEq] at h; exact h.symm
      subst hv
      exact ⟨⟨_, rfl, .map hk hs⟩, path_info_of_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) rfl rfl (.map hk hs)⟩
    | measure m t =>
      cases ht : t.observe η with
      | none => simp [Term.observe, ht] at h
      | some v =>
        obtain ⟨v', hv', hle⟩ := (ih (sizeOf t) (by simp at hn; omega) ht rfl).1
        have hmo : v.measure m = some o := by simpa [Term.observe, ht] using h
        have hm' : v'.measure m = some o := hle.measure m hmo
        have hi : (Term.measure m t).interpret ι η = some o := by simp [Term.interpret, hv', hm']
        exact ⟨⟨o, hi, .refl _⟩, path_info_of_other (by intro r' t' heq; cases heq)
          (by intro c xs heq; cases heq) h hi (.refl _)⟩
    | add a b =>
      cases ha : a.observe η with
      | none => simp [Term.observe, ha] at h
      | some x =>
        obtain ⟨x', hx', hlea⟩ := (ih (sizeOf a) (by simp at hn; omega) ha rfl).1
        cases x <;> simp only [Term.observe, ha] at h <;> try cases h
        rename_i n'
        have iha : a.interpret ι η = some (.integer n') := by cases hlea; exact hx'
        cases hb : b.observe η with
        | none => simp [hb] at h
        | some y =>
          obtain ⟨y', hy', hleb⟩ := (ih (sizeOf b) (by simp at hn; omega) hb rfl).1
          cases y <;> simp only [hb] at h <;> cases h
          rename_i m
          have ihb : b.interpret ι η = some (.integer m) := by cases hleb; exact hy'
          have hvint : (Term.add a b).interpret ι η = some (.integer (n' + m)) := by
            simp [Term.interpret, iha, ihb, Observation.integerD]
          have hvobs : (Term.add a b).observe η = some (.integer (n' + m)) := by
            simp [Term.observe, ha, hb]
          exact ⟨⟨_, hvint, .refl _⟩, path_info_of_other (by intro r' t' heq; cases heq)
            (by intro c xs heq; cases heq) hvobs hvint (.refl _)⟩
    | neg a =>
      cases ha : a.observe η with
      | none => simp [Term.observe, ha] at h
      | some x =>
        obtain ⟨x', hx', hlea⟩ := (ih (sizeOf a) (by simp at hn; omega) ha rfl).1
        cases x <;> simp only [Term.observe, ha] at h <;> cases h
        rename_i m
        have iha : a.interpret ι η = some (.integer m) := by cases hlea; exact hx'
        have hvint : (Term.neg a).interpret ι η = some (.integer (-m)) := by
          simp [Term.interpret, iha, Observation.integerD]
        have hvobs : (Term.neg a).observe η = some (.integer (-m)) := by simp [Term.observe, ha]
        exact ⟨⟨_, hvint, .refl _⟩, path_info_of_other (by intro r' t' heq; cases heq)
          (by intro c xs heq; cases heq) hvobs hvint (.refl _)⟩
    | scale c a =>
      cases ha : a.observe η with
      | none => simp [Term.observe, ha] at h
      | some x =>
        obtain ⟨x', hx', hlea⟩ := (ih (sizeOf a) (by simp at hn; omega) ha rfl).1
        cases x <;> simp only [Term.observe, ha] at h <;> cases h
        rename_i m
        have iha : a.interpret ι η = some (.integer m) := by cases hlea; exact hx'
        have hvint : (Term.scale c a).interpret ι η = some (.integer (c * m)) := by
          simp [Term.interpret, iha, Observation.integerD]
        have hvobs : (Term.scale c a).observe η = some (.integer (c * m)) := by simp [Term.observe, ha]
        exact ⟨⟨_, hvint, .refl _⟩, path_info_of_other (by intro r' t' heq; cases heq)
          (by intro c xs heq; cases heq) hvobs hvint (.refl _)⟩
    | app f sig args =>
      have recArgs : ∀ (xs : List (Option Term)) (ss : List SortSlot),
          sizeOf xs < n → ∀ vals, observeAppArgs η ss xs = some vals →
            ∃ vals', symArgs ι η ss xs = vals' ∧
              Observation.SlotsInfoLE vals vals' := by
        intro xs
        induction xs with
        | nil =>
          intro ss _ vals hv
          simp only [observeAppArgs, Option.some.injEq] at hv
          subst hv
          exact ⟨[], by simp [symArgs], .nil⟩
        | cons x xs ihx =>
          intro ss hxs vals hv
          have hrest : sizeOf xs < n := by simp at hxs; omega
          cases x with
          | none =>
            cases hcall : observeAppArgs η ss.tail xs with
            | none => simp [observeAppArgs, hcall] at hv
            | some rest =>
              simp [observeAppArgs, hcall] at hv
              have hvals : vals = none :: rest := hv.symm
              subst hvals
              obtain ⟨vals', hsym, hle⟩ := ihx ss.tail hrest rest hcall
              refine ⟨(match ss.head?.bind SortSlot.viewSort with
                | some .string => some (.string "")
                | _ => none) :: vals', ?_, .cons (.none _) hle⟩
              unfold symArgs
              rw [hsym]
              rfl
          | some t =>
            have htlt : sizeOf t < n := by simp at hxs; omega
            cases hto : t.observe η with
            | none => simp [observeAppArgs, hto] at hv
            | some ob =>
              cases hview : ss.head?.bind SortSlot.viewSort with
              | none =>
                cases hcall : observeAppArgs η ss.tail xs with
                | none => simp [observeAppArgs, hto, hview, hcall] at hv
                | some rest =>
                  simp [observeAppArgs, hto, hview, hcall] at hv
                  have hvals : vals = some ob :: rest := hv.symm
                  subst hvals
                  obtain ⟨ob', hti, hle_ob⟩ := (ih (sizeOf t) htlt hto rfl).1
                  obtain ⟨vals', hsym, hle⟩ := ihx ss.tail hrest rest hcall
                  refine ⟨some ob' :: vals', ?_, .cons (.some hle_ob) hle⟩
                  simp [symArgs, hti, hview, hsym, Observation.alignTo]
              | some s =>
                by_cases hs : ob.sort = s
                · cases hcall : observeAppArgs η ss.tail xs with
                  | none => simp [observeAppArgs, hto, hview, hs, hcall] at hv
                  | some rest =>
                    simp [observeAppArgs, hto, hview, hs, hcall] at hv
                    have hvals : vals = some ob :: rest := hv.symm
                    subst hvals
                    obtain ⟨ob', hti, hle_ob⟩ := (ih (sizeOf t) htlt hto rfl).1
                    have hs' : ob'.sort = s := hle_ob.sort.symm.trans hs
                    obtain ⟨vals', hsym, hle⟩ := ihx ss.tail hrest rest hcall
                    refine ⟨some ob' :: vals', ?_, .cons (.some hle_ob) hle⟩
                    simp [symArgs, hti, hview, hs', hsym, Observation.alignTo]
                · simp [observeAppArgs, hto, hview, hs] at hv
      have hobs : observeApp η f sig args = some o := by
        simpa only [Term.observe_app] using h
      cases f with
      | defined name | param index =>
        simp [observeApp] at hobs
      | builtin b =>
        cases sig with
        | mk arguments result resultData typeArgs =>
          cases result with
          | tvar i | unobserved => simp [observeApp] at hobs
          | fixed s =>
            simp only [observeApp] at hobs
            cases hcall : observeAppArgs η arguments args with
            | none => simp [hcall] at hobs
            | some vals =>
              simp only [hcall, Option.bind_some] at hobs
              cases heval : b.eval vals with
              | none => simp [heval] at hobs
              | some eo =>
                simp [heval] at hobs
                have hobs_eq : o = (if eo.sort = s then eo else Observation.default s) := by
                  simpa using hobs.symm
                have hargs_size : sizeOf args < n := by simp at hn; omega
                obtain ⟨vals', hsym, hle_vals⟩ := recArgs args arguments hargs_size vals hcall
                obtain ⟨eo', heval', hle_eo⟩ := LogicBuiltin.eval_infoLE hle_vals heval
                let out := if eo'.sort = s then eo' else Observation.default s
                have hfix : Observation.InfoLE
                    (if eo.sort = s then eo else Observation.default s) out :=
                  Observation.alignTo_fixed_infoLE (s := s) hle_eo
                have hvint : (Term.app (.builtin b)
                    (SymbolSig.mk arguments (.fixed s) resultData typeArgs) args).interpret ι η = some out := by
                  simp only [Term.interpret, SymbolModel.applyRef_builtin_of_eval heval', hsym,
                    SortSlot.resolve, Observation.alignTo, out]
                have hle : Observation.InfoLE o out := by
                  simpa only [hobs_eq] using hfix
                exact ⟨⟨out, hvint, hle⟩,
                  path_info_of_other (by intro r t' heq; cases heq)
                    (by intro c xs heq; cases heq) h hvint hle⟩
    | _ =>
      exact ⟨⟨o, h, .refl _⟩, path_info_of_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) h h (.refl _)⟩

/-- 部分の観測が成功したとき、全域のモデルはそれより情報の多い値を返す。 -/
theorem Term.observe_sound {t : Term} {η : ObservationEnvModel} {o : Observation}
    (h : t.observe η = some o) : ∃ o', t.interpret ι η = some o' ∧ Observation.InfoLE o o' :=
  (Term.observe_sound_path (ι := ι) h).1

/-- スカラーの sort（list・map・set・data でない）では、全域のモデルは同じ値を返す。 -/
theorem Term.observe_sound_scalar {t : Term} {η : ObservationEnvModel} {o : Observation}
    (h : t.observe η = some o)
    (hs : o.sort ≠ .list ∧ o.sort ≠ .map ∧ o.sort ≠ .set ∧ o.sort ≠ .data) :
    t.interpret ι η = some o := by
  obtain ⟨o', hi, hle⟩ := Term.observe_sound (ι := ι) h
  rw [hi, ← hle.eq_of_scalar hs]

/-- 整数の観測では、全域のモデルは同じ値を返す。 -/
theorem Term.observe_sound_integer {t : Term} {η : ObservationEnvModel} {n : Int}
    (h : t.observe η = some (.integer n)) : t.interpret ι η = some (.integer n) :=
  Term.observe_sound_scalar h (by simp [Observation.sort])

mutual
  /-- 射影・測度・演算・記号の適用を含まない値の形の項。部分の観測と全域のモデルが同じ値を返す。 -/
  def Term.ValueForm : Term → Prop
    | .field _ _ | .measure _ _ | .add _ _ | .neg _ | .scale _ _ | .app _ _ _ => False
    | .listValue xs | .setValue xs | .dataValue _ xs => valueFormSlots xs
    | .mapValue ks vs => valueFormSlots ks ∧ valueFormSlots vs
    | _ => True
  def valueFormSlot : Option Term → Prop
    | none => True
    | some t => t.ValueForm
  def valueFormSlots : List (Option Term) → Prop
    | [] => True
    | x :: xs => valueFormSlot x ∧ valueFormSlots xs
end

mutual
  /-- 値の形の項は記号の適用を含まない。 -/
  theorem Term.ValueForm.noApp {t : Term} (h : t.ValueForm) : t.noApp = true := by
    cases t <;> simp only [Term.ValueForm] at h <;> simp only [Term.noApp]
    all_goals first
      | exact h.elim
      | exact valueFormSlots_noApp h
      | (simp only [Bool.and_eq_true]; exact ⟨valueFormSlots_noApp h.1, valueFormSlots_noApp h.2⟩)
  termination_by structural t
  theorem valueFormSlots_noApp {xs : List (Option Term)} (h : valueFormSlots xs) :
      noAppSlots xs = true := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [noAppSlots, Bool.and_eq_true]
      cases x with
      | none => exact ⟨rfl, valueFormSlots_noApp h.2⟩
      | some t => exact ⟨Term.ValueForm.noApp h.1, valueFormSlots_noApp h.2⟩
  termination_by structural xs
end

/-- 記号の適用を含まない項に射影を重ねても、記号の適用を含まない。 -/
theorem fieldPathWrap_noApp {t : Term} (h : t.noApp = true) (rs : List FieldRef) :
    (fieldPathWrap rs t).noApp = true := by
  induction rs generalizing t with
  | nil => exact h
  | cons r rs ih => exact ih (t := .field r t) (by simpa only [Term.noApp] using h)

mutual
  /-- 値の形の項では、全域のモデルは部分の観測と同じ値を返す。 -/
  theorem Term.interpret_eq_observe_of_valueForm {t : Term} (η : ObservationEnvModel)
      (h : t.ValueForm) : t.interpret ι η = t.observe η := by
    cases t
    case field | measure | add | neg | scale | app => exact h.elim
    all_goals
      simp only [Term.ValueForm] at h
      simp only [Term.interpret, Term.observe] <;> first
      | rfl
      | rw [interpretSlots_eq_observeSlots_of_valueForm η h]
      | rw [interpretSlots_eq_observeSlots_of_valueForm η h.1,
          interpretSlots_eq_observeSlots_of_valueForm η h.2]
  termination_by structural t

  theorem interpretSlots_eq_observeSlots_of_valueForm {xs : List (Option Term)}
      (η : ObservationEnvModel) (h : valueFormSlots xs) : interpretSlots ι η xs = observeSlots η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [interpretSlots, observeSlots]
        rw [interpretSlots_eq_observeSlots_of_valueForm η h.2]
      | some t =>
        simp only [interpretSlots, observeSlots]
        rw [Term.interpret_eq_observe_of_valueForm (t := t) η h.1,
          interpretSlots_eq_observeSlots_of_valueForm η h.2]
  termination_by structural xs
end

/-- 解釈できないスロットも要素として数える。 -/
theorem interpretSlots_length (η : ObservationEnvModel) (slots : List (Option Term)) :
    (interpretSlots ι η slots).length = slots.length := by
  induction slots with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [interpretSlots, ih]

theorem interpret_fieldPathWrap (rs : List FieldRef) (t : Term) (η : ObservationEnvModel) :
    (fieldPathWrap rs t).interpret ι η = interpretPath ι η rs t := by
  induction rs generalizing t with
  | nil => exact (interpretPath_nil t).symm
  | cons r rs ih =>
    show (fieldPathWrap rs (.field r t)).interpret ι η = _
    rw [ih]
    simp only [interpretPath]

theorem valueFormSlots_lookup {xs : List (Option Term)} (h : valueFormSlots xs) {i : Nat} {a : Term}
    (hi : xs[i]? = some (some a)) : a.ValueForm := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact h.1
    | succ i => exact ih h.2 (by simpa using hi)

private theorem exact_path_of_other {t : Term} {η : ObservationEnvModel}
    (hf : ∀ r t', t ≠ .field r t') (hd : ∀ c xs, t ≠ .dataValue c xs)
    (hint : t.interpret ι η = t.observe η) {rs : List FieldRef} {o : Observation}
    (hw : (fieldPathWrap rs t).observe η = some o) : interpretPath ι η rs t = some o := by
  cases rs with
  | nil => rw [interpretPath_nil, hint]; exact hw
  | cons r rs =>
    rw [interpretPath_other hf hd, hint]
    rw [fieldPathWrap_observe_eq] at hw
    cases ht : t.observe η with
    | none => rw [ht, projectObservePath_none] at hw; cases hw
    | some v => rw [ht] at hw; exact projectPath_eq_of_projectObservePath_some hw

/-- 値の形の項では、射影の列の観測が成功すれば、全域のモデルも同じ値を返す。 -/
theorem Term.observe_exact_path_of_valueForm {t : Term} {η : ObservationEnvModel}
    (hv : t.ValueForm) (rs : List FieldRef) {o : Observation}
    (hw : (fieldPathWrap rs t).observe η = some o) : interpretPath ι η rs t = some o := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t rs o with
  | ind n ih =>
    have hint := Term.interpret_eq_observe_of_valueForm (ι := ι) η hv
    cases t with
    | field _ _ | measure _ _ | add _ _ | neg _ | scale _ _ | app _ _ _ => exact hv.elim
    | dataValue c xs =>
      cases rs with
      | nil => rw [interpretPath_nil, hint]; exact hw
      | cons r rs =>
        have hw' : (fieldPathWrap rs (.field r (.dataValue c xs))).observe η = some o := hw
        by_cases hc : c = r.constructor
        · cases hslot : xs[r.position]? with
          | none =>
            have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
              simp [Term.observe, observeSlots_lookup, hc, hslot]
            simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
          | some slot =>
            cases slot with
            | none =>
              have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
                simp [Term.observe, observeSlots_lookup, hc, hslot]
              simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
            | some a =>
              have hva : a.ValueForm := valueFormSlots_lookup hv hslot
              cases ha : a.observe η with
              | none =>
                have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
                  simp [Term.observe, observeSlots_lookup, hc, hslot, ha]
                simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
              | some x =>
                by_cases hs : x.sort = r.result
                · have hfield : (Term.field r (.dataValue c xs)).observe η = a.observe η := by
                    simp [Term.observe, observeSlots_lookup, hc, hslot, ha, hs]
                  have hwa : (fieldPathWrap rs a).observe η = some o := by
                    rw [fieldPathWrap_observe_eq, ← hfield, ← fieldPathWrap_observe_eq]
                    exact hw'
                  have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
                  have haint : a.interpret ι η = some x :=
                    (Term.interpret_eq_observe_of_valueForm η hva).trans ha
                  have hres := ih (sizeOf a) (by simp at smaller; simp at hn; omega) hva rs hwa rfl
                  simp only [interpretPath, hc, ↓reduceIte,
                    interpretPathSlot_lookup_cons_of_sort_eq hslot haint hs]
                  exact hres
                · have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
                    simp [Term.observe, observeSlots_lookup, hc, hslot, ha, hs]
                  simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
        · have hfn : (Term.field r (.dataValue c xs)).observe η = none := by
            simp [Term.observe, hc]
          simp [fieldPathWrap_observe_eq, hfn, projectObservePath_none] at hw'
    | _ =>
      exact exact_path_of_other (by intro r' t' heq; cases heq) (by intro c xs heq; cases heq) hint hw

/-- 空でない射影の列で構成子の値の欄を読む関数の、引いた欄による形。 -/
theorem interpretPathSlot_cons_eq {η : ObservationEnvModel} (r : FieldRef) (rs : List FieldRef)
    (xs : List (Option Term)) (i : Nat) :
    interpretPathSlot ι η (r :: rs) xs i =
      (xs[i]?).bind (Option.map fun a => match a.interpret ι η with
        | some x => if x.sort = r.result then interpretPath ι η rs a
            else some (Observation.default (fieldPathLastResult (r :: rs)))
        | none => some (Observation.default (fieldPathLastResult (r :: rs)))) := by
  induction xs generalizing i with
  | nil => simp [interpretPathSlot]
  | cons x xs ih => cases x <;> cases i <;> simp [interpretPathSlot, ih] <;> rfl

/-- 射影の列を既定値に当てると、最外の欄の sort の既定値になる。 -/
theorem projectPath_default_cons (r : FieldRef) (rs : List FieldRef) :
    projectPath rs (some (Observation.default r.result)) =
      some (Observation.default (fieldPathLastResult (r :: rs))) := by
  cases rs with
  | nil => simp [projectPath, fieldPathLastResult]
  | cons r2 rs2 =>
    rw [projectPath_default (by simp) r.result]
    simp [fieldPathLastResult]

/-- 射影の列を当てた項の解釈は、項の解釈に射影の列を当てた値に等しい。 -/
theorem interpretPath_eq_projectPath {η : ObservationEnvModel} (rs : List FieldRef) (t : Term) :
    interpretPath ι η rs t = projectPath rs (t.interpret ι η) := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t with
  | ind n ih =>
    cases t with
    | field r t =>
      have ht : sizeOf t < n := by simp at hn; omega
      simp only [interpretPath, Term.interpret]
      rw [ih _ ht (r :: rs) t rfl, ih _ ht [r] t rfl]
      simp [projectPath]
    | dataValue c xs =>
      cases rs with
      | nil => simp [interpretPath, projectPath, Term.interpret]
      | cons r rs =>
        simp only [interpretPath, Term.interpret]
        by_cases hc : c = r.constructor
        · simp only [hc, ↓reduceIte, projectPath, Observation.projectField, interpretSlots_lookup,
            interpretPathSlot_cons_eq]
          cases hslot : xs[r.position]? with
          | none => simp [projectPath_default_cons]
          | some slot =>
            cases slot with
            | none => simp [projectPath_default_cons]
            | some a =>
              have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
              have iha := ih (sizeOf a) (by simp at smaller; simp at hn; omega) rs a rfl
              cases ha : a.interpret ι η with
              | none => simp [ha, projectPath_default_cons]
              | some x =>
                by_cases hs : x.sort = r.result
                · simp [hs, iha, ha]
                · simp [ha, hs, projectPath_default_cons]
        · simp [hc, projectPath, Observation.projectField, projectPath_default_cons]
    | _ => first | rfl | simp [interpretPath, Term.interpret, projectPath]

mutual
  /-- 欄に項があるのにその観測が失敗したら、値の全体を `none` にする部分の観測。構文に項の無い欄は
  そのまま `none` の欄として許し、記号の適用は `none` である。 -/
  def Term.observeExact (η : ObservationEnvModel) : Term → Option Observation
    | .var i => η i
    | .integer n => some (.integer n) | .character c => some (.character c)
    | .float64 b => some (.float64 b) | .float32 b => some (.float32 b)
    | .decimal c s => some (.decimal c s) | .boolean b => some (.boolean b)
    | .unitValue => some .unitValue | .string s => some (.string s)
    | .listValue xs => (observeSlotsExact η xs).map .listValue
    | .bytesValue xs => some (.bytesValue xs)
    | .mapValue ks vs => do
        let ks' ← observeSlotsExact η ks
        let vs' ← observeSlotsExact η vs
        return .mapValue ks' vs'
    | .setValue xs => (observeSlotsExact η xs).map .setValue
    | .dataValue c xs => (observeSlotsExact η xs).map (.dataValue c)
    | .targetValue bs t => some (.targetValue bs t)
    | .field r t => do
        let .dataValue c xs ← t.observeExact η | none
        if c != r.constructor then none else do
          let some x ← xs[r.position]? | none
          if x.sort = r.result then some x else none
    | .measure m t => (t.observeExact η).bind (Observation.measure m)
    | .add a b => do
        let .integer x ← a.observeExact η | none
        let .integer y ← b.observeExact η | none
        return .integer (x+y)
    | .neg a => do
        let .integer x ← a.observeExact η | none
        return .integer (-x)
    | .scale c a => do
        let .integer x ← a.observeExact η | none
        return .integer (c*x)
    | .app _ _ _ => none
  /-- 欄の列の `Term.observeExact`。項のある欄の観測が一つでも失敗すれば `none` である。 -/
  def observeSlotsExact (η : ObservationEnvModel) :
      List (Option Term) → Option (List (Option Observation))
    | [] => some []
    | none :: xs => (observeSlotsExact η xs).map (none :: ·)
    | some t :: xs => do
        let o ← t.observeExact η
        let os ← observeSlotsExact η xs
        return some o :: os
end

mutual
  /-- `Term.observeExact` が値を返せば、部分の観測も全域のモデルも、どの記号の意味でも同じ値を返す。 -/
  theorem Term.observeExact_sound {t : Term} {η : ObservationEnvModel} {o : Observation}
      (h : t.observeExact η = some o) : t.observe η = some o ∧ t.interpret ι η = some o := by
    cases t with
    | var i => exact ⟨h, h⟩
    | listValue xs =>
      simp only [Term.observeExact] at h
      cases hs : observeSlotsExact η xs with
      | none => simp [hs] at h
      | some os =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := observeSlotsExact_sound (ι := ι) hs
        simp [Term.observe, Term.interpret, h1, h2]
    | setValue xs =>
      simp only [Term.observeExact] at h
      cases hs : observeSlotsExact η xs with
      | none => simp [hs] at h
      | some os =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := observeSlotsExact_sound (ι := ι) hs
        simp [Term.observe, Term.interpret, h1, h2]
    | dataValue c xs =>
      simp only [Term.observeExact] at h
      cases hs : observeSlotsExact η xs with
      | none => simp [hs] at h
      | some os =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := observeSlotsExact_sound (ι := ι) hs
        simp [Term.observe, Term.interpret, h1, h2]
    | mapValue ks vs =>
      simp only [Term.observeExact] at h
      cases hk : observeSlotsExact η ks with
      | none => simp [hk] at h
      | some ks' =>
        cases hv : observeSlotsExact η vs with
        | none => simp [hk, hv] at h
        | some vs' =>
          simp [hk, hv] at h
          subst h
          obtain ⟨k1, k2⟩ := observeSlotsExact_sound (ι := ι) hk
          obtain ⟨v1, v2⟩ := observeSlotsExact_sound (ι := ι) hv
          simp [Term.observe, Term.interpret, k1, k2, v1, v2]
    | field r t =>
      simp only [Term.observeExact] at h
      cases ht : t.observeExact η with
      | none => simp [ht] at h
      | some v =>
        obtain ⟨h1, h2⟩ := Term.observeExact_sound (ι := ι) ht
        cases v with
        | dataValue c xs =>
          simp only [ht] at h
          by_cases hc : c = r.constructor
          · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            cases hx : xs[r.position]? with
            | none => simp [hx] at h
            | some slot =>
              cases slot with
              | none => simp [hx] at h
              | some x =>
                by_cases hs : x.sort = r.result
                · simp [hx, hs] at h
                  subst h
                  refine ⟨?_, ?_⟩
                  · simp [Term.observe, h1, hc, hx, hs]
                  · simp only [Term.interpret]
                    rw [interpretPath_eq_projectPath, h2]
                    simp [projectPath, Observation.projectField, hc, hx, hs]
                · simp [hx, hs] at h
          · simp [hc] at h
        | _ => simp [ht] at h
    | measure m t =>
      simp only [Term.observeExact] at h
      cases ht : t.observeExact η with
      | none => simp [ht] at h
      | some v =>
        obtain ⟨h1, h2⟩ := Term.observeExact_sound (ι := ι) ht
        simp only [ht, Option.bind_some] at h
        exact ⟨by simp [Term.observe, h1, h], by simp [Term.interpret, h2, h]⟩
    | add a b =>
      simp only [Term.observeExact] at h
      cases ha : a.observeExact η with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨a1, a2⟩ := Term.observeExact_sound (ι := ι) ha
        cases hb : b.observeExact η with
        | none => cases x <;> simp [ha, hb] at h
        | some y =>
          obtain ⟨b1, b2⟩ := Term.observeExact_sound (ι := ι) hb
          cases x <;> cases y <;> simp [ha, hb] at h
          subst h
          exact ⟨by simp [Term.observe, a1, b1], by simp [Term.interpret, a2, b2, Observation.integerD]⟩
    | neg a =>
      simp only [Term.observeExact] at h
      cases ha : a.observeExact η with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨a1, a2⟩ := Term.observeExact_sound (ι := ι) ha
        cases x <;> simp [ha] at h
        subst h
        exact ⟨by simp [Term.observe, a1], by simp [Term.interpret, a2, Observation.integerD]⟩
    | scale c a =>
      simp only [Term.observeExact] at h
      cases ha : a.observeExact η with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨a1, a2⟩ := Term.observeExact_sound (ι := ι) ha
        cases x <;> simp [ha] at h
        subst h
        exact ⟨by simp [Term.observe, a1], by simp [Term.interpret, a2, Observation.integerD]⟩
    | app _ _ _ => simp [Term.observeExact] at h
    | _ =>
      simp only [Term.observeExact, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  termination_by structural t

  /-- 欄の列で `observeSlotsExact` が値を返せば、欄ごとの部分の観測と全域のモデルが同じ列を返す。 -/
  theorem observeSlotsExact_sound {xs : List (Option Term)} {η : ObservationEnvModel}
      {os : List (Option Observation)} (h : observeSlotsExact η xs = some os) :
      observeSlots η xs = os ∧ interpretSlots ι η xs = os := by
    cases xs with
    | nil =>
      simp only [observeSlotsExact, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
    | cons x xs =>
      cases x with
      | none =>
        simp only [observeSlotsExact] at h
        cases hs : observeSlotsExact η xs with
        | none => simp [hs] at h
        | some os' =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := observeSlotsExact_sound (ι := ι) hs
          simp [observeSlots, interpretSlots, h1, h2]
      | some t =>
        simp only [observeSlotsExact] at h
        cases ht : t.observeExact η with
        | none => simp [ht] at h
        | some o =>
          cases hs : observeSlotsExact η xs with
          | none => simp [ht, hs] at h
          | some os' =>
            simp [ht, hs] at h
            subst h
            obtain ⟨t1, t2⟩ := Term.observeExact_sound (ι := ι) ht
            obtain ⟨h1, h2⟩ := observeSlotsExact_sound (ι := ι) hs
            simp [observeSlots, interpretSlots, t1, t2, h1, h2]
  termination_by structural xs
end

/-- 構成子の値の欄の深い見方が値を返せば、その位置に項がある。 -/
theorem dataViewSlot_some {η : ObservationEnvModel} {rs : List FieldRef} :
    ∀ {xs : List (Option Term)} {i : Nat} {o : Observation},
    dataViewSlot ι η rs xs i = some o → ∃ a, xs[i]? = some (some a) ∧ dataSeeView ι η rs a = some o
  | [], _, _, h => by simp [dataViewSlot] at h
  | none :: _, 0, _, h => by simp [dataViewSlot] at h
  | some a :: _, 0, _, h => ⟨a, rfl, by simpa [dataViewSlot] using h⟩
  | _ :: _, _ + 1, _, h => by
      simp only [dataViewSlot] at h
      obtain ⟨a, ha, hs⟩ := dataViewSlot_some h
      exact ⟨a, by simpa using ha, hs⟩

/-- 深い見方が値を返せば、その値は data の観測である。 -/
theorem dataSeeView_sort {η : ObservationEnvModel} (rs : List FieldRef) (t : Term) {o : Observation}
    (h : dataSeeView ι η rs t = some o) : o.sort = .data := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t o with
  | ind n ih =>
    cases t with
    | field r t =>
      simp only [dataSeeView] at h
      exact ih (sizeOf t) (by simp at hn; omega) (r :: rs) t h rfl
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [dataSeeView, Option.some.injEq] at h
        subst h; rfl
      | cons r rs =>
        simp only [dataSeeView] at h
        split at h
        · split at h
          · rename_i o' hslot
            split at h
            · cases h
              obtain ⟨a, ha, hs⟩ := dataViewSlot_some hslot
              have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
              exact ih (sizeOf a) (by simp at smaller; simp at hn; omega) rs a hs rfl
            · cases h
          · cases h
        · cases h
    | _ => cases rs <;> simp [dataSeeView] at h

/-- 深い見方が値を返せば、射影の列を当てた全域のモデルも同じ値を返す。 -/
theorem dataSeeView_interpretPath {η : ObservationEnvModel} (rs : List FieldRef) (t : Term)
    {o : Observation} (h : dataSeeView ι η rs t = some o) : interpretPath ι η rs t = some o := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t o with
  | ind n ih =>
    cases t with
    | field r t =>
      simp only [dataSeeView] at h
      simp only [interpretPath]
      exact ih (sizeOf t) (by simp at hn; omega) (r :: rs) t h rfl
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [dataSeeView, Option.some.injEq] at h
        subst h
        have slots : ∀ (ys : List (Option Term)), sizeOf ys < n →
            dataViewSlots ι η ys = interpretSlots ι η ys := by
          intro ys hys
          induction ys with
          | nil => rfl
          | cons y ys ihy =>
            have hrest : sizeOf ys < n := by simp at hys; omega
            cases y with
            | none => simp [dataViewSlots, interpretSlots, ihy hrest]
            | some a =>
              have ha : sizeOf a < n := by simp at hys; omega
              simp only [dataViewSlots, interpretSlots, ihy hrest]
              cases hv : dataSeeView ι η [] a with
              | none => rfl
              | some v =>
                have := ih (sizeOf a) ha [] a hv rfl
                rw [interpretPath_nil] at this
                simp [this]
        simp [interpretPath, slots xs (by simp at hn; omega)]
      | cons r rs =>
        simp only [dataSeeView] at h
        split at h
        · rename_i hc
          split at h
          · rename_i o' hslot
            split at h
            · rename_i hs'
              cases h
              obtain ⟨a, ha, hs⟩ := dataViewSlot_some hslot
              have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
              have iha := ih (sizeOf a) (by simp at smaller; simp at hn; omega) rs a hs rfl
              have hsort := dataSeeView_sort rs a hs
              rw [interpretPath_eq_projectPath]
              simp only [Term.interpret, projectPath, Observation.projectField, hc, ↓reduceIte,
                interpretSlots_lookup, ha, Option.map_some, Option.bind_some]
              cases hai : a.interpret ι η with
              | none =>
                rcases Term.interpret_eq_none hai with ⟨i, rfl, _⟩ | ⟨f, sig, ys, rfl⟩ <;>
                  cases rs <;> simp [dataSeeView] at hs
              | some x =>
                rw [interpretPath_eq_projectPath, hai] at iha
                by_cases hx : x.sort = r.result
                · simp [hx, iha]
                · simp only [hx, ↓reduceIte]
                  cases rs with
                  | nil =>
                    simp [projectPath] at iha
                    subst iha
                    exact absurd hs' hx
                  | cons r2 rs2 =>
                    rw [← iha]
                    have hxd : x.sort ≠ .data := by rw [← hs', hsort] at hx; exact hx
                    simp only [projectPath, Observation.projectField_default,
                      Observation.projectField_of_sort_ne hxd]
            · cases h
          · cases h
        · cases h
    | _ => cases rs <;> simp [dataSeeView] at h

/-- 欄を全域のモデルで読む意味では、深い見方は全域のモデルに等しい。 -/
theorem dataViewG_eq_interpret {η : ObservationEnvModel} (t : Term) :
    dataViewG ι η t = t.interpret ι η := by
  unfold dataViewG
  cases hv : dataSeeView ι η [] t with
  | none => rfl
  | some o =>
    have := dataSeeView_interpretPath [] t hv
    rw [interpretPath_nil] at this
    exact this.symm

theorem dataSeeG_eq_normalizeData {η : ObservationEnvModel} (t : Term) :
    dataSeeG ι η t = normalizeData (t.interpret ι η) := by
  simp [dataSeeG, dataViewG_eq_interpret]

end Benitoite.Release.Refinement
