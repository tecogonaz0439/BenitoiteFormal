import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.ReflectPrimSignatures
import Benitoite.Release.Refinement.TermStructuralEq

/-! # 本体の写しが扱う演算子の組込みの署名の結果の型の形

本体の写しは、符号の反転・加減・乗算・商と余り・比較の値を、被演算子の値の項から作る（`Expr.reflectCases?`）。型付けは
同じ式の結果の型を、演算子の表（`q.opPrim`）が選んだ組込みの署名（`q.B.sig`）の結果の型から読む。数学の読みで写しの値が
検査の型の意味を満たすには、署名の結果の型が、写しの値を満たす形でなければならない。

ここでは、その形の構文の判定（`reflectOpRetOk`）を置く。結果の型は次の三つの形のどれかである。

1. 篩の無い基本型 `.base b`。`b` の sort は写しの結果の sort（比較は真偽値、ほかは整数）。
2. 整数の等式の篩 `.refined (.base b) (.eq (.var 0) rhs)`。`rhs` は、符号の反転が `.neg (.var 1)`、加算が
   `.add (.var 2) (.var 1)`、減算が `.add (.var 2) (.neg (.var 1))`、商と余りが `LogicBuiltin.intDiv`・`intMod` の適用。
   仮引数は、自己（`.var 0`）の外に、単項なら `.var 1`、二項なら左が `.var 2`、右が `.var 1` に並ぶ。
3. 真偽値の同値の篩 `.refined (.base .boolean) (predicateIff (boolCond (.var 0) true) P)`。`P` は写しの比較の述語
   （`reflectCompare`）を、仮引数の型の sort で作ったもの。

仮引数の型の sort も照らす（`reflectOpParamsOk`）。算術（符号の反転・加減・乗算・商と余り）は仮引数の個数が被演算子の個数で、
全ての仮引数の sort が整数で、比較は仮引数が二つで二つの sort が等しい。写しは被演算子の値を整数の観測として読み、比較の
述語を一つの sort で作るので、数学の読みで写しの値が結果の型の意味を満たすことを示すには、被演算子の型の sort も要る。

結果の型が篩を持つ比較の項目は、被演算子の型を持ち、その sort と署名の仮引数の型の sort が等しいことも照らす
（`reflectOpOperandOk`）。写しは比較の述語を被演算子の型の sort で作り、署名の結果の型の篩は仮引数の型の sort で作るからである。
篩の無い真偽値の結果の型は、写しの値の真偽に依らず意味を満たすので照らさない。

演算子の表と組込みの表の対応（`ReflectOpRetAgree`）は、写しの扱う演算子と被演算子の型について、表が選ぶ組込みの全ての署名が
この判定を通ることである。正規名の入口は演算子の項目を照らして、これを満たす（`CanonicalOperators.opPrim_retAgree`）。
数学の意味の帰結は `MathReadingOperators` に置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 写しの演算子の結果の sort: 比較は真偽値、ほかは整数。 -/
def reflectOpRetSort : Operator → «Sort»
  | .neg => .integer
  | .binary o => if (reflectComparison? o).isSome then .boolean else .integer

/-- 署名の仮引数の型の列から決まる、署名の結果の型の篩の期待の述語。 -/
def reflectOpRetPred : Operator → List Ty → Option Pred
  | .neg, [_] => some (.eq (.var 0) (.neg (.var 1)))
  | .binary .add, [_, _] => some (.eq (.var 0) (.add (.var 2) (.var 1)))
  | .binary .sub, [_, _] => some (.eq (.var 0) (.add (.var 2) (.neg (.var 1))))
  | .binary .intDiv, [_, _] =>
    some (.eq (.var 0) (.app (.builtin .intDiv) LogicBuiltin.intDiv.signature [some (.var 2), some (.var 1)]))
  | .binary .mod, [_, _] =>
    some (.eq (.var 0) (.app (.builtin .intMod) LogicBuiltin.intMod.signature [some (.var 2), some (.var 1)]))
  | .binary o, [a, _] => match a.sort? with
    | some s => (reflectCompare o (.sort s) (.var 2) (.var 1)).map fun P => predicateIff (boolCond (.var 0) true) P
    | none => none
  | _, _ => none

/-- 署名の仮引数の型の sort の照らし: 比較は仮引数が二つで、二つの sort が等しい（型変数の仮引数は sort を持たず、
二つとも型変数でもよい）。ほかは、仮引数の個数が演算子の被演算子の個数（符号の反転は一つ、二項は二つ）で、全ての仮引数の
sort が整数。 -/
def reflectOpParamsOk (op : Operator) (params : List Ty) : Bool :=
  match reflectOpRetSort op with
  | .boolean => match params with
    | [a, b] => decide (a.sort? = b.sort?)
    | _ => false
  | _ => decide (params.length = (match op with | .neg => 1 | .binary _ => 2)) &&
      params.all fun a => decide (a.sort? = some .integer)

/-- 署名の形の判定: 仮引数の型の sort が照らしに通り（`reflectOpParamsOk`）、結果の型は篩の無い基本型か、基本型に期待の
述語の篩を付けた型で、基本型の sort は写しの結果の sort。 -/
def reflectOpRetOk (op : Operator) (sg : PrimSig) : Bool :=
  reflectOpParamsOk op sg.params && match sg.ret with
  | .base b => decide ((Ty.base b).sort? = some (reflectOpRetSort op))
  | .refined (.base b) p => decide ((Ty.base b).sort? = some (reflectOpRetSort op)) &&
      match reflectOpRetPred op sg.params with
      | some P => predEq p P
      | none => false
  | _ => false

/-- 判定を通る署名の結果の型は、篩の無い基本型か、期待の述語の篩を付けた基本型で、基本型の sort は写しの結果の sort。 -/
theorem reflectOpRetOk_shape {op : Operator} {sg : PrimSig} (h : reflectOpRetOk op sg = true) :
    ∃ b, (Ty.base b).sort? = some (reflectOpRetSort op) ∧
      (sg.ret = .base b ∨ ∃ P, reflectOpRetPred op sg.params = some P ∧ sg.ret = .refined (.base b) P) := by
  unfold reflectOpRetOk at h
  simp only [Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · rename_i b hr
    exact ⟨b, of_decide_eq_true h, .inl hr⟩
  · rename_i b p hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs, hp⟩ := h
    refine ⟨b, of_decide_eq_true hs, .inr ?_⟩
    split at hp
    · rename_i P hP
      exact ⟨P, hP, by rw [hr, (predEq_spec p P).mp hp]⟩
    · cases hp
  · cases h

/-- 判定を通る署名の仮引数の型は、sort の照らしに通る。 -/
theorem reflectOpRetOk_params {op : Operator} {sg : PrimSig} (h : reflectOpRetOk op sg = true) :
    reflectOpParamsOk op sg.params = true := by
  unfold reflectOpRetOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- 算術の演算子（結果の sort が整数）の判定を通る署名の仮引数の型の sort は、全て整数。 -/
theorem reflectOpParamsOk_integer {op : Operator} {params : List Ty} (hs : reflectOpRetSort op = .integer)
    (h : reflectOpParamsOk op params = true) : ∀ a ∈ params, a.sort? = some .integer := by
  unfold reflectOpParamsOk at h
  rw [hs] at h
  simp only [Bool.and_eq_true] at h
  simpa using h.2

/-- 比較の演算子（結果の sort が真偽値）の判定を通る署名の仮引数は二つで、二つの sort は等しい。 -/
theorem reflectOpParamsOk_boolean {op : Operator} {params : List Ty} (hs : reflectOpRetSort op = .boolean)
    (h : reflectOpParamsOk op params = true) : ∃ a b, params = [a, b] ∧ a.sort? = b.sort? := by
  unfold reflectOpParamsOk at h
  rw [hs] at h
  rcases params with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at h
  · simp at h
  · simp only [decide_eq_true_eq] at h
    exact ⟨a, b, rfl, h⟩
  · simp at h

/-- 被演算子の型の sort の照らし（演算子の項目ごと）: 結果の型が篩を持つ比較の項目は、被演算子の型を持ち、署名の全ての
仮引数の型の sort が被演算子の型の sort と等しい。写しは比較の述語を被演算子の型の sort で作り、署名の結果の型の篩は仮引数の
型の sort で作るので、二つの sort が等しいことが要る。篩の無い真偽値の結果の型（被演算子の型を持たない `%eq`・`%ne` など）は
照らさない。算術の項目も照らさない（仮引数の sort は `reflectOpParamsOk` が整数に限る）。 -/
def reflectOpOperandOk (op : Operator) (operand : Option Ty) (sg : PrimSig) : Bool :=
  match reflectOpRetSort op, sg.ret with
  | .boolean, .refined _ _ => match operand with
    | some r => sg.params.all fun a => decide (a.sort? = r.sort?)
    | none => false
  | _, _ => true

/-- 被演算子の型 `t` に当たる署名の照らしの帰結: 比較の署名の結果の型が篩を持てば、全ての仮引数の型の sort は `t` の sort。 -/
def ReflectOpOperandFits (op : Operator) (t : Ty) (sg : PrimSig) : Prop :=
  reflectOpRetSort op = .boolean → (∃ x p, sg.ret = .refined x p) → ∀ a ∈ sg.params, a.sort? = t.sort?

/-- 項目の照らしを通り、項目の被演算子の型が `t` と同じ sort を持てば（被演算子の型の無い項目はどの `t` にも当たる）、
`t` に当たる署名は帰結を満たす。 -/
theorem reflectOpOperandOk_fits {op : Operator} {operand : Option Ty} {sg : PrimSig} {t : Ty}
    (h : reflectOpOperandOk op operand sg = true) (ht : ∀ r, operand = some r → t.sort? = r.sort?) :
    ReflectOpOperandFits op t sg := by
  intro hs ⟨x, p, hret⟩ a ha
  unfold reflectOpOperandOk at h
  rw [hs, hret] at h
  cases ho : operand with
  | none => rw [ho] at h; cases h
  | some r =>
    rw [ho] at h
    have h1 := List.all_eq_true.mp h a ha
    rw [ht r ho]
    simpa using h1

/-- sort の位置の読み: 固定の sort の位置は、その sort を持つ。 -/
theorem Ty.sortSlot_sort (a : Ty) : (match a.sortSlot with | .fixed s => some s | _ => none) = a.sort? := by
  unfold Ty.sortSlot
  cases a.sort? <;> rfl

/-- 型の sort は、sort の位置で決まる。 -/
theorem Ty.sort?_eq_slot (a : Ty) :
    a.sort? = (match a.reflectSlot with | .fixed s => some s | _ => none) := by
  cases a
  case refined a p =>
    simp only [Ty.reflectSlot, Ty.sort?]
    exact Ty.sort?_eq_slot a
  case tvar i => simp [Ty.reflectSlot, Ty.sort?]
  all_goals exact (Ty.sortSlot_sort _).symm
termination_by a

/-- sort の位置が等しい型は、同じ sort を持つ。 -/
theorem Ty.sort?_of_reflectSlot_eq {a b : Ty} (h : a.reflectSlot = b.reflectSlot) : a.sort? = b.sort? := by
  rw [Ty.sort?_eq_slot a, Ty.sort?_eq_slot b, h]

/-- 演算子の表と組込みの表が、写しの扱う演算子と被演算子の型の全てで、結果の型の形の判定を通る署名だけを持つ組込みを
選ぶ。比較の署名の結果の型が篩を持てば、署名の仮引数の型の sort は被演算子の型の sort である（`ReflectOpOperandFits`）。 -/
def ReflectOpRetAgree (opPrim : OpPrim) (B : Builtins) : Prop :=
  ∀ op t slot b ts, reflectOpResultSlot op t = some slot → opPrim op t = some (b, ts) →
    ∀ sg, B.sig b = some sg → reflectOpRetOk op sg = true ∧ ReflectOpOperandFits op t sg

/-- 型付けの入力の演算子の表と組込みの表の、結果の型の形の対応。 -/
def ReflectOpRetInputsAgree (q : Check.Input) : Prop := ReflectOpRetAgree q.opPrim q.B

/-- 接頭辞 `%Predicate.` の名前だけの内部行を重ねても、演算子の表が選ぶ組込みの署名は元の表のままである。 -/
theorem ReflectOpRetAgree.overlay {opPrim : OpPrim} {base : Builtins} {rows : PredicateProjection.Table.Rows}
    (ha : ReflectOpTableAgree opPrim base) (hb : ReflectOpRetAgree opPrim base)
    (prefixed : rows.all (fun row => row.1.startsWith "%Predicate.") = true) :
    ReflectOpRetAgree opPrim (Check.predicateOverlay base rows) := by
  intro op t slot b ts hslot hop sg hsg
  have hu := (ha op t slot b ts hslot hop).1
  have hn : rows.lookup b = none := by
    cases found : rows.lookup b with
    | none => rfl
    | some row =>
      have member := ScopeSignatures.lookup_mem found
      have hp := List.all_eq_true.mp prefixed (b, row) member
      simp only at hp
      rw [hu] at hp
      cases hp
  have hs' : base.sig b = some sg := by
    change (match rows.lookup b with
      | some row => some row.signature | none => base.sig b) = some sg at hsg
    rw [hn] at hsg
    exact hsg
  exact hb op t slot b ts hslot hop sg hs'

/-- 定数の式の入力（証明の上限だけを替える）でも、結果の型の形の対応は保たれる。 -/
theorem ReflectOpRetInputsAgree.forConstant {q : Check.Input} (h : ReflectOpRetInputsAgree q) (path : List Nat) :
    ReflectOpRetInputsAgree (q.forConstant path) := h

/-- 型付けと同じ準備（`CheckPreparation.prepare`）は演算子の表を変えず、重ねる内部行は接頭辞 `%Predicate.` の名前だけ
なので、準備の前の入力で結果の型の形の対応が成り立てば、準備の後の入力でも成り立つ。 -/
theorem ReflectOpRetInputsAgree.prepare {q : Check.Input} {p : Program} (ha : ReflectOpInputsAgree q)
    (h : ReflectOpRetInputsAgree q) : ReflectOpRetInputsAgree (CheckPreparation.prepare q p).input := by
  unfold CheckPreparation.prepare
  split
  · dsimp only
    split
    · exact h
    · exact ReflectOpRetAgree.overlay ha h (List.all_eq_true.mpr fun _ m =>
        PredicateRowCollection.collectAvoid_prefix m)
  · exact h

/-- 演算子の表と組込みの表の、文字列の連結の対応: 演算子の表が加算に選ぶ組込みの名前は接頭辞 `%Predicate.` で始まらず、
その署名の一つ目の仮引数の型は固定の sort を持ち、その sort が文字列なら、結果の型は篩の無い文字列の sort の基本型である。
本体の写しが定数のパターンとして読む文字列の連結（`"a" + "b"`）の検査の型の意味を、結果の型から得る。文字列でない固定の
sort を持つ仮引数の型の署名は、結果の型を縛らない。 -/
def ReflectStrAddAgree (opPrim : OpPrim) (B : Builtins) : Prop :=
  ∀ t b ts, opPrim (.binary .add) t = some (b, ts) → b.startsWith "%Predicate." = false ∧
    ∀ sg, B.sig b = some sg → ∃ p0 rest, sg.params = p0 :: rest ∧ ∃ s0, p0.sort? = some s0 ∧
      (s0 = .string → ∃ bt, sg.ret = .base bt ∧ (Ty.base bt).sort? = some .string)

/-- 型付けの入力の演算子の表と組込みの表の、文字列の連結の対応。 -/
def ReflectStrAddInputsAgree (q : Check.Input) : Prop := ReflectStrAddAgree q.opPrim q.B

/-- 接頭辞 `%Predicate.` の名前だけの内部行を重ねても、文字列の連結の対応は保たれる。 -/
theorem ReflectStrAddAgree.overlay {opPrim : OpPrim} {base : Builtins} {rows : PredicateProjection.Table.Rows}
    (hb : ReflectStrAddAgree opPrim base)
    (prefixed : rows.all (fun row => row.1.startsWith "%Predicate.") = true) :
    ReflectStrAddAgree opPrim (Check.predicateOverlay base rows) := by
  intro t b ts hop
  have hu := (hb t b ts hop).1
  refine ⟨hu, fun sg hsg => ?_⟩
  have hn : rows.lookup b = none := by
    cases found : rows.lookup b with
    | none => rfl
    | some row =>
      have member := ScopeSignatures.lookup_mem found
      have hp := List.all_eq_true.mp prefixed (b, row) member
      simp only at hp
      rw [hu] at hp
      cases hp
  have hs' : base.sig b = some sg := by
    change (match rows.lookup b with
      | some row => some row.signature | none => base.sig b) = some sg at hsg
    rw [hn] at hsg
    exact hsg
  exact (hb t b ts hop).2 sg hs'

/-- 定数の式の入力（証明の上限だけを替える）でも、文字列の連結の対応は保たれる。 -/
theorem ReflectStrAddInputsAgree.forConstant {q : Check.Input} (h : ReflectStrAddInputsAgree q) (path : List Nat) :
    ReflectStrAddInputsAgree (q.forConstant path) := h

/-- 型付けと同じ準備（`CheckPreparation.prepare`）は演算子の表を変えず、重ねる内部行は接頭辞 `%Predicate.` の名前だけ
なので、文字列の連結の対応は保たれる。 -/
theorem ReflectStrAddInputsAgree.prepare {q : Check.Input} {p : Program}
    (h : ReflectStrAddInputsAgree q) : ReflectStrAddInputsAgree (CheckPreparation.prepare q p).input := by
  unfold CheckPreparation.prepare
  split
  · dsimp only
    split
    · exact h
    · exact ReflectStrAddAgree.overlay h (List.all_eq_true.mpr fun _ m =>
        PredicateRowCollection.collectAvoid_prefix m)
  · exact h

end Benitoite.Release.Refinement.Surface
