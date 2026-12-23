import Benitoite.Release.Refinement.Surface.ReflectDeclarations
import Benitoite.Release.Refinement.Surface.CheckPreparation

/-! # 本体の写しが扱う組込みの署名と、写しの結果の sort の対応

本体の写しは、組込みの呼出しのうち measure（`reflectMeasurePrim`）、整数の幅を広げる変換（`reflectWideningPrims`）、
正規表現の所属（`String.matches`・`String.isPattern`）、文字の範囲の述語（`String.charactersIn`）だけを扱う
（`reflectPrimNames`）。写しは、その結果を measure と幅を広げる変換では整数の項に、ほかの三つでは述語（真偽の値）に
する。型付けは同じ呼出しの結果の型を組込みの表の署名（`q.B.sig`）から読む。

この文書は、二つが合うこと（`ReflectPrimInputsAgree`）を、組込みの表の構成元から導く。標準の表（`.standard`）と、
その上に名前解決の内部行（接頭辞 `%Predicate.` の名前だけ）を重ねた表（`.resolved`。型付けと同じ準備
`CheckPreparation.prepare` の後の入力）では、無条件に成り立つ。利用者の表（`.custom`・`.checkedCustom`）では、
構成元は任意の表を持つので、この文書は導かない。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 本体の写しが扱う組込みの名前と、写しが作る結果の sort。名前の並びは `reflectPrimNames` と同じ。 -/
def reflectPrimResultSlots : List (PrimName × SortSlot) :=
  [("List.length", .fixed .integer), ("Bytes.length", .fixed .integer), ("Map.size", .fixed .integer),
   ("Set.size", .fixed .integer), ("String.byteLength", .fixed .integer),
   ("String.characterCount", .fixed .integer), ("Character.toInteger", .fixed .integer),
   ("String.charactersIn", .fixed .boolean), ("String.isPattern", .fixed .boolean),
   ("String.matches", .fixed .boolean),
   ("Byte.toInteger.refined", .fixed .integer), ("Integer8.toInteger.refined", .fixed .integer),
   ("Integer16.toInteger.refined", .fixed .integer), ("Integer32.toInteger.refined", .fixed .integer),
   ("UnsignedInteger16.toInteger.refined", .fixed .integer),
   ("UnsignedInteger32.toInteger.refined", .fixed .integer)]

/-- 写しの結果の sort。扱わない名前は `none`。 -/
def reflectPrimResultSlot (b : PrimName) : Option SortSlot := reflectPrimResultSlots.lookup b

/-- 名前の並びは、本体で呼べる組込みの一覧と同じ。 -/
theorem reflectPrimResultSlots_names : reflectPrimResultSlots.map Prod.fst = reflectPrimNames := rfl

/-- measure の名前と幅を広げる変換の名前は整数、ほかは真偽の値（写しの三つの形と同じ分け方）。 -/
theorem reflectPrimResultSlots_kinds :
    ∀ e ∈ reflectPrimResultSlots,
      ((reflectMeasurePrim e.1).isSome || reflectWideningPrims.contains e.1) = (e.2 == .fixed .integer) := by
  decide

/-- 組込みの表が、写しの扱う全ての名前で、写しの結果の sort と同じ sort の結果の型を持つ。 -/
def ReflectPrimTableAgree (B : Builtins) : Prop :=
  ∀ b slot s, reflectPrimResultSlot b = some slot → B.sig b = some s → s.ret.reflectSlot = slot

/-- 型付けの入力の組込みの表と本体の写しの組込みの結果の sort の対応。 -/
def ReflectPrimInputsAgree (q : Check.Input) : Prop := ReflectPrimTableAgree q.B

/-- 標準の表の、写しの扱う名前の署名の結果の sort。 -/
theorem standard_reflectPrimResultSlots (P : Refinement.Program) :
    ∀ e ∈ reflectPrimResultSlots,
      ((StandardModel.builtins P).sig e.1).map (fun s => s.ret.reflectSlot) = some e.2 := by
  intro e he
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem ReflectPrimTableAgree.standard (P : Refinement.Program) :
    ReflectPrimTableAgree (StandardModel.builtins P) := by
  intro b slot s hb hs
  have he := standard_reflectPrimResultSlots P (b, slot) (ScopeSignatures.lookup_mem hb)
  simp only [hs, Option.map_some, Option.some.injEq] at he
  exact he

/-- 写しの扱う名前は、名前解決の内部行の接頭辞 `%Predicate.` で始まらない。 -/
theorem reflectPrimResultSlots_unprefixed :
    ∀ e ∈ reflectPrimResultSlots, e.1.startsWith "%Predicate." = false := by
  intro e he
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> cbv

/-- 接頭辞 `%Predicate.` の名前だけの内部行を重ねても、写しの扱う名前の署名は元の表のままである。 -/
theorem ReflectPrimTableAgree.overlay {base : Builtins} {rows : PredicateProjection.Table.Rows}
    (hb : ReflectPrimTableAgree base) (prefixed : rows.all (fun row => row.1.startsWith "%Predicate.") = true) :
    ReflectPrimTableAgree (Check.predicateOverlay base rows) := by
  intro b slot s hslot hs
  have hn : rows.lookup b = none := by
    cases found : rows.lookup b with
    | none => rfl
    | some row =>
      have member := ScopeSignatures.lookup_mem found
      have hp := List.all_eq_true.mp prefixed (b, row) member
      have hu := reflectPrimResultSlots_unprefixed (b, slot) (ScopeSignatures.lookup_mem hslot)
      simp only at hp hu
      rw [hu] at hp
      cases hp
  have hs' : base.sig b = some s := by
    change (match rows.lookup b with
      | some row => some row.signature | none => base.sig b) = some s at hs
    rw [hn] at hs
    exact hs
  exact hb b slot s hslot hs'

/-- 標準の表と、その上に接頭辞 `%Predicate.` の名前だけの内部行を重ねた構成元。 -/
def standardBased : Check.BuiltinSource → Bool
  | .standard .. => true
  | .resolved base rows => standardBased base && rows.all (fun row => row.1.startsWith "%Predicate.")
  | _ => false

theorem ReflectPrimTableAgree.of_standardBased :
    ∀ {src : Check.BuiltinSource}, standardBased src = true → ReflectPrimTableAgree src.builtins
  | .standard P B built, _ => by
    simp only [Check.BuiltinSource.builtins]
    rw [built]
    exact ReflectPrimTableAgree.standard P
  | .resolved base rows, h => by
    simp only [standardBased, Bool.and_eq_true] at h
    exact ReflectPrimTableAgree.overlay (of_standardBased h.1) h.2
  | .custom _, h | .checkedCustom _ _, h | .unrestrictedRanges _, h | .predicates .., h => by
    simp [standardBased] at h

/-- 型付けと同じ準備（`CheckPreparation.prepare`）は、構成元が標準の表に基づくことを保つ。 -/
theorem standardBased_prepare {q : Check.Input} {p : Program} (h : standardBased q.builtinSource = true) :
    standardBased (CheckPreparation.prepare q p).input.builtinSource = true := by
  unfold CheckPreparation.prepare
  split
  · dsimp only
    split
    · exact h
    · change standardBased (.resolved q.builtinSource _) = true
      simp only [standardBased, h, Bool.true_and]
      refine List.all_eq_true.mpr ?_
      intro pair member
      exact PredicateRowCollection.collectAvoid_prefix member
  · exact h

/-- 標準の表（`.standard`）の入力では、組込みの署名と写しの結果の sort は合う。 -/
theorem ReflectPrimInputsAgree.of_standard {q : Check.Input} {P : Refinement.Program} {B : Builtins}
    {built : B = StandardModel.builtins P} (hs : q.builtinSource = .standard P B built) :
    ReflectPrimInputsAgree q := by
  have h : standardBased q.builtinSource = true := by rw [hs]; rfl
  exact ReflectPrimTableAgree.of_standardBased h

/-- 標準の表に基づく入力の、型付けと同じ準備の後の入力（`.resolved`）でも、組込みの署名と写しの結果の sort は合う。 -/
theorem ReflectPrimInputsAgree.of_prepare {q : Check.Input} {p : Program}
    (h : standardBased q.builtinSource = true) :
    ReflectPrimInputsAgree (CheckPreparation.prepare q p).input :=
  ReflectPrimTableAgree.of_standardBased (standardBased_prepare h)

/-- 定数の式の入力（証明の上限だけを替える）でも、組込みの署名と写しの結果の sort は合う。 -/
theorem ReflectPrimInputsAgree.forConstant {q : Check.Input} (h : ReflectPrimInputsAgree q) (path : List Nat) :
    ReflectPrimInputsAgree (q.forConstant path) := h

/-- 型付けと同じ準備（`CheckPreparation.prepare`）が重ねる内部行は接頭辞 `%Predicate.` の名前だけなので、準備の前の
入力で組込みの署名と写しの結果の sort が合えば、準備の後の入力でも合う。 -/
theorem ReflectPrimInputsAgree.prepare {q : Check.Input} {p : Program} (h : ReflectPrimInputsAgree q) :
    ReflectPrimInputsAgree (CheckPreparation.prepare q p).input := by
  unfold CheckPreparation.prepare
  split
  · dsimp only
    split
    · exact h
    · exact ReflectPrimTableAgree.overlay h (List.all_eq_true.mpr fun _ m =>
        PredicateRowCollection.collectAvoid_prefix m)
  · exact h

end Benitoite.Release.Refinement.Surface
