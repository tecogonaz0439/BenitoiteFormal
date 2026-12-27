import Benitoite.Release.Refinement.Surface.ReflectOpRet

/-! # 本体の写しが扱う組込みの署名の結果の型の形

本体の写しは、組込みの呼出しのうち measure・整数の幅を広げる変換・正規表現の所属・文字の範囲の述語だけを扱う
（`reflectPrimNames`）。型付けは同じ呼出しの結果の型を組込みの表の署名（`q.B.sig`）から読む。数学の読みで写しの値が
検査の型の意味を満たすには、署名の結果の型が、写しの値を満たす形でなければならない。

ここでは、その形の構文の判定（`reflectPrimRetOk`）を置く。仮引数の型の sort の列は名前ごとに決まる
（`reflectPrimParamSorts`。measure は入力の型の sort、幅を広げる変換は整数、`String.isPattern` は文字列、`String.matches` は
二つの文字列、`String.charactersIn` は文字列と二つの文字）。結果の型の基本型の sort は写しの結果の sort
（`reflectPrimResultSlot`）で、結果の型は次の二つの形のどちらかである。

1. 篩の無い基本型 `.base b`。
2. 基本型に期待の述語の篩を付けた型 `.refined (.base b) P`（`reflectPrimRetPred`）。仮引数は、自己（`.var 0`）の外に、
   一つなら `.var 1`、二つなら前が `.var 2`、後が `.var 1` に並ぶ。
   - 幅を広げる変換: `.eq (.var 0) (.var 1)`。
   - measure: `.eq (.var 0) (.measure m (.var 1))`。
   - `String.isPattern`: `predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1))`。
   - `String.matches`: `predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1))`。
   - `String.charactersIn` は述語の篩を持たない（写しは内部の述語の行を読む）。

組込みの表の対応（`ReflectPrimRetAgree`）は、写しの扱う全ての名前の署名がこの判定を通ることである。標準の表
（`.standard`）と、その上に名前解決の内部行（接頭辞 `%Predicate.` の名前だけ）を重ねた表（`.resolved`）では、
無条件に成り立つ。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 写しの扱う組込みの、署名の結果の型の篩に期待する述語。篩を持たない名前と、扱わない名前は `none`。 -/
def reflectPrimRetPred (b : PrimName) : Option Pred :=
  if reflectWideningPrims.contains b then some (.eq (.var 0) (.var 1))
  else match reflectMeasurePrim b with
  | some m => some (.eq (.var 0) (.measure m (.var 1)))
  | none =>
    if b == "String.isPattern" then some (predicateIff (boolCond (.var 0) true) (regexPatternAtom (.var 1)))
    else if b == "String.matches" then
      some (predicateIff (boolCond (.var 0) true) (regexMatchAtom (.var 2) (.var 1)))
    else none

/-- 写しの扱う組込みの仮引数の型の sort の列。measure は入力の型の sort、幅を広げる変換は整数、正規表現の所属は文字列、
文字の範囲の述語は文字列と二つの文字。扱わない名前は空の列。 -/
def reflectPrimParamSorts (b : PrimName) : List «Sort» :=
  if reflectWideningPrims.contains b then [.integer]
  else match reflectMeasurePrim b with
  | some .listLength => [.list]
  | some .setSize => [.set]
  | some .mapSize => [.map]
  | some .bytesLength => [.bytes]
  | some .stringBytes | some .stringCharacters => [.string]
  | some .characterCode => [.character]
  | none =>
    if b == "String.isPattern" then [.string]
    else if b == "String.matches" then [.string, .string]
    else if b == "String.charactersIn" then [.string, .character, .character]
    else []

/-- 署名の形の判定: 写しの扱う名前では、仮引数の型の sort の列が `reflectPrimParamSorts` で、結果の型は篩の無い
基本型か、期待の述語の篩を付けた基本型で、基本型の sort は写しの結果の sort。扱わない名前は照らさない。 -/
def reflectPrimRetOk (b : PrimName) (sg : PrimSig) : Bool :=
  match reflectPrimResultSlot b with
  | some (.fixed s) => decide (sg.params.map Ty.sort? = (reflectPrimParamSorts b).map some) && match sg.ret with
    | .base t => decide ((Ty.base t).sort? = some s)
    | .refined (.base t) p => decide ((Ty.base t).sort? = some s) &&
        match reflectPrimRetPred b with
        | some P => predEq p P
        | none => false
    | _ => false
  | _ => true

/-- 判定を通る、写しの扱う名前の署名の仮引数の型の sort と結果の型の形。 -/
theorem reflectPrimRetOk_shape {b : PrimName} {sg : PrimSig} {s : «Sort»}
    (hb : reflectPrimResultSlot b = some (.fixed s)) (h : reflectPrimRetOk b sg = true) :
    sg.params.map Ty.sort? = (reflectPrimParamSorts b).map some ∧ ∃ t, (Ty.base t).sort? = some s ∧
      (sg.ret = .base t ∨ ∃ P, reflectPrimRetPred b = some P ∧ sg.ret = .refined (.base t) P) := by
  unfold reflectPrimRetOk at h
  rw [hb] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  refine ⟨hn, ?_⟩
  split at h
  · rename_i t hr
    exact ⟨t, of_decide_eq_true h, .inl hr⟩
  · rename_i t p hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs, hp⟩ := h
    refine ⟨t, of_decide_eq_true hs, .inr ?_⟩
    split at hp
    · rename_i P hP
      exact ⟨P, hP, by rw [hr, (predEq_spec p P).mp hp]⟩
    · cases hp
  · cases h

/-- 組込みの表が、写しの扱う全ての名前で、署名の形の判定を通る。 -/
def ReflectPrimRetAgree (B : Builtins) : Prop :=
  ∀ b slot sg, reflectPrimResultSlot b = some slot → B.sig b = some sg → reflectPrimRetOk b sg = true

/-- 型付けの入力の組込みの表の、署名の形の対応。 -/
def ReflectPrimRetInputsAgree (q : Check.Input) : Prop := ReflectPrimRetAgree q.B

/-- 標準の表の、写しの扱う名前の署名は判定を通る。 -/
theorem standard_reflectPrimRet (P : Refinement.Program) :
    ∀ e ∈ reflectPrimResultSlots, ((StandardModel.builtins P).sig e.1).map (reflectPrimRetOk e.1) = some true := by
  intro e he
  simp only [reflectPrimResultSlots, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> first | rfl | decide

theorem ReflectPrimRetAgree.standard (P : Refinement.Program) :
    ReflectPrimRetAgree (StandardModel.builtins P) := by
  intro b slot sg hb hs
  have he := standard_reflectPrimRet P (b, slot) (ScopeSignatures.lookup_mem hb)
  simp only [hs, Option.map_some, Option.some.injEq] at he
  exact he

/-- 接頭辞 `%Predicate.` の名前だけの内部行を重ねても、写しの扱う名前の署名は元の表のままである。 -/
theorem ReflectPrimRetAgree.overlay {base : Builtins} {rows : PredicateProjection.Table.Rows}
    (hb : ReflectPrimRetAgree base) (prefixed : rows.all (fun row => row.1.startsWith "%Predicate.") = true) :
    ReflectPrimRetAgree (Check.predicateOverlay base rows) := by
  intro b slot sg hslot hs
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
  have hs' : base.sig b = some sg := by
    change (match rows.lookup b with
      | some row => some row.signature | none => base.sig b) = some sg at hs
    rw [hn] at hs
    exact hs
  exact hb b slot sg hslot hs'

theorem ReflectPrimRetAgree.of_standardBased :
    ∀ {src : Check.BuiltinSource}, standardBased src = true → ReflectPrimRetAgree src.builtins
  | .standard P B built, _ => by
    simp only [Check.BuiltinSource.builtins]
    rw [built]
    exact ReflectPrimRetAgree.standard P
  | .resolved base rows, h => by
    simp only [standardBased, Bool.and_eq_true] at h
    exact ReflectPrimRetAgree.overlay (of_standardBased h.1) h.2
  | .custom _, h | .checkedCustom _ _, h | .unrestrictedRanges _, h | .predicates .., h => by
    simp [standardBased] at h

/-- 標準の表（`.standard`）の入力では、写しの扱う組込みの署名は判定を通る。 -/
theorem ReflectPrimRetInputsAgree.of_standard {q : Check.Input} {P : Refinement.Program} {B : Builtins}
    {built : B = StandardModel.builtins P} (hs : q.builtinSource = .standard P B built) :
    ReflectPrimRetInputsAgree q := by
  have h : standardBased q.builtinSource = true := by rw [hs]; rfl
  exact ReflectPrimRetAgree.of_standardBased h

/-- 標準の表に基づく入力の、型付けと同じ準備の後の入力（`.resolved`）でも、写しの扱う組込みの署名は判定を通る。 -/
theorem ReflectPrimRetInputsAgree.of_prepare {q : Check.Input} {p : Program}
    (h : standardBased q.builtinSource = true) :
    ReflectPrimRetInputsAgree (CheckPreparation.prepare q p).input :=
  ReflectPrimRetAgree.of_standardBased (standardBased_prepare h)

/-- 定数の式の入力（証明の上限だけを替える）でも、署名の形の対応は保たれる。 -/
theorem ReflectPrimRetInputsAgree.forConstant {q : Check.Input} (h : ReflectPrimRetInputsAgree q) (path : List Nat) :
    ReflectPrimRetInputsAgree (q.forConstant path) := h

/-- 型付けと同じ準備（`CheckPreparation.prepare`）が重ねる内部行は接頭辞 `%Predicate.` の名前だけなので、準備の前の
入力で署名の形の対応が成り立てば、準備の後の入力でも成り立つ。 -/
theorem ReflectPrimRetInputsAgree.prepare {q : Check.Input} {p : Program} (h : ReflectPrimRetInputsAgree q) :
    ReflectPrimRetInputsAgree (CheckPreparation.prepare q p).input := by
  unfold CheckPreparation.prepare
  split
  · dsimp only
    split
    · exact h
    · exact ReflectPrimRetAgree.overlay h (List.all_eq_true.mpr fun _ m =>
        PredicateRowCollection.collectAvoid_prefix m)
  · exact h

/-! ## 幅を広げる変換の宣言

本体の写しは、幅を広げる変換の名前（`reflectWideningNames`）の関数の呼出しを、引数の項そのものに写す。型付けは同じ呼出しの
結果の型を宣言の表（`D.funs`）の宣言から読む。写しの値が検査の型の意味を満たすには、宣言のコアの仮引数の型が整数の sort
を一つ持ち、結果の型が整数の sort の基本型か、等式 `.eq (.var 0) (.var 1)` の篩を付けたその型でなければならない
（`reflectWidenDeclOk`）。 -/

/-- 幅を広げる変換の宣言の形の判定: コアの仮引数の型の sort の列は整数一つで、結果の型は整数の sort の篩の無い基本型か、
等式 `.eq (.var 0) (.var 1)` の篩を付けた整数の sort の基本型。 -/
def reflectWidenDeclOk (d : FunDecl) : Bool :=
  decide (d.coreParams.map Ty.sort? = [some .integer]) && match d.ret with
  | .base t => decide ((Ty.base t).sort? = some .integer)
  | .refined (.base t) p => decide ((Ty.base t).sort? = some .integer) && predEq p (.eq (.var 0) (.var 1))
  | _ => false

/-- 宣言の表の、幅を広げる変換の名前の宣言が形の判定を通ること。 -/
def ReflectWidenDeclsAgree (D : Declarations) : Prop :=
  ∀ f ∈ reflectWideningNames, ∀ d, D.funs f = some d → reflectWidenDeclOk d = true

/-- 形の判定を通る幅を広げる変換の宣言の、コアの仮引数の型と結果の型の形。 -/
theorem reflectWidenDeclOk_spec {d : FunDecl} (h : reflectWidenDeclOk d = true) :
    ∃ p0, d.coreParams = [p0] ∧ p0.sort? = some .integer ∧ ∃ t, (Ty.base t).sort? = some .integer ∧
      (d.ret = .base t ∨ d.ret = .refined (.base t) (.eq (.var 0) (.var 1))) := by
  unfold reflectWidenDeclOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, h⟩ := h
  rcases hc : d.coreParams with _ | ⟨p0, _ | ⟨_, _⟩⟩ <;> rw [hc] at hp <;> simp at hp
  refine ⟨p0, rfl, hp, ?_⟩
  split at h
  · rename_i t hr
    exact ⟨t, of_decide_eq_true h, .inl hr⟩
  · rename_i t p hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs, hpq⟩ := h
    exact ⟨t, of_decide_eq_true hs, .inr (by rw [hr, (predEq_spec p _).mp hpq])⟩
  · cases h

end Benitoite.Release.Refinement.Surface
