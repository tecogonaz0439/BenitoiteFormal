import Benitoite.Exchange.CheckSupport
import Benitoite.Release.Refinement.Surface.ReflectCall
import Benitoite.Release.Refinement.Surface.ReflectOpRet

/-! # 正規名の入口の演算子の表

正規名の入口（`prepareCanonical`）は、交換の演算子の一覧（`OperatorEntry` の列）の被演算子の型を、全域の形成
（`FormationTypes.formedTy`）で型付けの型へ写し（`form?`）、型付けの演算子の表を、写した項目の列から全域の構造等号
（`CheckCompare.rawTyEq`）で被演算子の型を引いて作る（`opPrim`）。項目を引く順と型引数は交換名の入口の表
（`makeOpPrim`）と同じである。

入口は、写した全ての項目を述語の上書きの前の組込みの表に照らす（`entryOk`）。項目の演算子が本体の写しの扱う演算子で、
写しが結果の sort を決める被演算子の型（`operand = none` の項目は全ての型）なら、項目の組込みの名前は接頭辞
`%Predicate.` で始まらず、組込みの表がその名前に署名を持てば、署名の結果の sort は写しの結果の sort と同じである。
入口は、同じ項目の組込みの署名の結果の型が、本体の写しの値を満たす三つの形（篩の無い基本型、整数の等式の篩、真偽値の
同値の篩）のどれかであり、仮引数の型の sort が写しの読む sort（算術は全て整数、比較は二つの仮引数で同じ sort）であることも
照らす（`retOk`。判定は `reflectOpRetOk`）。加算の項目では、組込みの名前が接頭辞 `%Predicate.` で始まらず、
署名の一つ目の仮引数の型が固定の sort を持ち、それが文字列の sort なら結果の型が篩の無い文字列の sort の基本型であることも
照らす（`strAddOk`。本体の写しが定数のパターンとして読む文字列の連結の意味を、結果の型から得る）。
全ての項目が照らしに通れば、演算子の表と組込みの表は本体の写しの演算子の対応（`ReflectOpTableAgree`）と、結果の型の形の
対応（`ReflectOpRetAgree`）を満たし（`opPrim_agree`・`opPrim_retAgree`）、文字列の連結の対応（`ReflectStrAddAgree`）も満たす
（`opPrim_strAdd`）。 -/

namespace Benitoite.Exchange.CanonicalOperators

namespace R
export Benitoite.Release.Refinement (Ty Atom Builtins SortSlot)
end R

open Benitoite.Release.Refinement.Surface in
/-- 被演算子の型を型付けの型へ写した演算子の項目。`operand = none` は全ての型に当たる。 -/
structure Entry where
  op : String
  operand : Option R.Ty
  name : String

/-- 交換の演算子の項目の被演算子の型を、全域の形成で型付けの型へ写す。写せない項目は `none`。 -/
def form? (atoms : List R.Atom) (e : OperatorEntry) : Option Entry :=
  match e.operand with
  | none => some ⟨e.op, none, e.name⟩
  | some t => match FormationTypes.formedTy atoms t with
    | .ok r => some ⟨e.op, some r.val, e.name⟩
    | .error _ => none

/-- 写した項目の列から作る型付けの演算子の表。項目を引く順と型引数は `makeOpPrim` と同じで、被演算子の型の比較は
全域の構造等号である。 -/
def opPrim (atoms : List R.Atom) (entries : List Entry) : Benitoite.Release.Refinement.Surface.OpPrim :=
  fun op ty => (entries.findSome? fun entry =>
    if entry.op != operatorName op then none
    else if entry.operand.all (fun t => Benitoite.Release.Refinement.Surface.CheckCompare.rawTyEq atoms ty t) then
      some entry.name
    else none).map (fun name => (name, op.typeArgs ty))

/-- 演算子の表の型引数は、演算子の型だけである（`Check.Input.Sound` の欄 `operators`）。 -/
theorem opPrim_support (atoms : List R.Atom) (entries : List Entry) (s : List R.Atom) :
    ∀ o t b ts, opPrim atoms entries o t = some (b, ts) → t.Support (· ∈ s) →
      Benitoite.Release.Refinement.Ty.SupportList (· ∈ s) ts := by
  intro o t b ts h ht
  unfold opPrim at h
  obtain ⟨name, _, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  rcases o with op | _
  · cases op <;> first | exact ⟨ht, trivial⟩ | exact trivial
  · exact trivial

open Benitoite.Release.Refinement.Surface

/-- 全ての演算子。 -/
def operators : List Operator :=
  [.neg, .binary .add, .binary .sub, .binary .mul, .binary .div, .binary .intDiv, .binary .mod,
   .binary .eq, .binary .ne, .binary .lt, .binary .le, .binary .gt, .binary .ge]

theorem mem_operators (op : Operator) : op ∈ operators := by
  cases op with
  | neg => simp [operators]
  | binary b => cases b <;> simp [operators]

/-- 被演算子の型に依らない、演算子の写しの結果の sort（`operand = none` の項目を照らす位置）。 -/
def anySlot : Operator → Option R.SortSlot
  | .neg => some (.fixed .integer)
  | .binary .add | .binary .sub | .binary .mul | .binary .intDiv | .binary .mod => some (.fixed .integer)
  | .binary .eq | .binary .ne | .binary .lt | .binary .le | .binary .gt | .binary .ge => some (.fixed .boolean)
  | .binary .div => none

theorem anySlot_of {op : Operator} {t : R.Ty} {slot : R.SortSlot} (h : reflectOpResultSlot op t = some slot) :
    anySlot op = some slot := by
  cases op with
  | neg =>
    simp only [reflectOpResultSlot] at h
    split at h <;> cases h
    rfl
  | binary b =>
    cases b <;> simp only [reflectOpResultSlot] at h <;> (try split at h) <;> cases h <;> rfl

/-- 写しの演算子の結果の sort は、被演算子の型の sort の位置だけで決まる。 -/
theorem reflectOpResultSlot_congr (op : Operator) {a b : R.Ty} (h : a.reflectSlot = b.reflectSlot) :
    reflectOpResultSlot op a = reflectOpResultSlot op b := by
  have hi : a.reflectInteger = b.reflectInteger := by
    simp only [Benitoite.Release.Refinement.Ty.reflectInteger, h]
  have hs : a.reflectScalar = b.reflectScalar := by
    simp only [Benitoite.Release.Refinement.Ty.reflectScalar, h]
  cases op with
  | neg => simp only [reflectOpResultSlot, hi]
  | binary o => cases o <;> simp only [reflectOpResultSlot, hi, hs]

/-- 項目を照らす写しの結果の sort: 被演算子の型があればその型での写しの結果の sort、無ければ型に依らない sort。 -/
def candidate (e : Entry) (op : Operator) : Option R.SortSlot :=
  match e.operand with
  | none => anySlot op
  | some r => reflectOpResultSlot op r

/-- 組込みの名前が接頭辞 `%Predicate.` で始まらず、組込みの表がその名前に署名を持てば、署名の結果の sort は `slot`。 -/
def nameOk (B : R.Builtins) (name : String) (slot : R.SortSlot) : Bool :=
  !name.startsWith "%Predicate." && (B.sig name).all (fun sg => decide (sg.ret.reflectSlot = slot))

/-- 結果の型の形の照らし: 項目の演算子の名前を持つ全ての演算子について、写しが結果の sort を決めるなら、組込みの表が
項目の名前に持つ署名は、結果の型と仮引数の型の sort の判定（`reflectOpRetOk`）と、被演算子の型の sort の照らし
（`reflectOpOperandOk`。結果の型が篩を持つ比較の項目では、仮引数の型の sort が項目の被演算子の型の sort と等しい）を通る。 -/
def retOk (B : R.Builtins) (e : Entry) : Bool :=
  operators.all fun op => !(e.op == operatorName op) || (candidate e op).isNone ||
    (B.sig e.name).all (fun sg => reflectOpRetOk op sg && reflectOpOperandOk op e.operand sg)

/-- 文字列の連結の照らし: 加算の項目の組込みの名前は接頭辞 `%Predicate.` で始まらず、組込みの表がその名前に持つ署名の
一つ目の仮引数の型は固定の sort を持ち、その sort が文字列なら、結果の型は篩の無い文字列の sort の基本型である。
本体の写しが定数のパターンとして読む文字列の連結（`"a" + "b"`）の検査の型の意味を、結果の型から得るための照らしである。
文字列でない固定の sort を持つ仮引数の型（文字列でない基本型、`Bytes`・`List`・`Set`・`Map`・data の型、篩を持つ数値の
型など）の項目は、結果の型を縛らない（左の被演算子の文字列の観測は、その仮引数の型の意味を満たさない）。固定の sort を
持たない仮引数の型（型の変数など）の項目は断る。 -/
def strAddOk (B : R.Builtins) (e : Entry) : Bool :=
  !(e.op == operatorName (.binary .add)) || !e.name.startsWith "%Predicate." && (B.sig e.name).all fun sg =>
    match sg.params with
    | p0 :: _ =>
      p0.sort?.isSome && (!(p0.sort? == some .string) ||
        match sg.ret with
        | .base bt => (.base bt : R.Ty).sort? == some .string
        | _ => false)
    | [] => false

/-- 項目の照らし: 項目の演算子の名前を持つ全ての演算子について、写しが結果の sort を決めるなら、名前はその sort に合い、
署名の結果の型は写しの値を満たす形であり、加算の項目は文字列の連結の照らし（`strAddOk`）を通る。 -/
def entryOk (B : R.Builtins) (e : Entry) : Bool :=
  (operators.all fun op => !(e.op == operatorName op) || (candidate e op).all (nameOk B e.name)) && retOk B e &&
    strAddOk B e

/-- 写した全ての項目が照らしに通れば、演算子の表と組込みの表は本体の写しの演算子の対応を満たす。 -/
theorem opPrim_agree {atoms : List R.Atom} {B : R.Builtins} {entries : List Entry}
    (h : entries.all (entryOk B) = true) : ReflectOpTableAgree (opPrim atoms entries) B := by
  intro op t slot b ts hslot hop
  unfold opPrim at hop
  obtain ⟨name, hfind, hname⟩ := Option.map_eq_some_iff.mp hop
  simp only [Prod.mk.injEq] at hname
  obtain ⟨rfl, -⟩ := hname
  obtain ⟨e, he, hsome⟩ := List.exists_of_findSome?_eq_some hfind
  split at hsome
  · cases hsome
  · rename_i hne
    split at hsome
    · rename_i hall
      cases hsome
      have hok := List.all_eq_true.mp h e he
      simp only [entryOk, Bool.and_eq_true] at hok
      have hop2 := List.all_eq_true.mp hok.1.1 op (mem_operators op)
      have heq : (e.op == operatorName op) = true := by simpa using hne
      have hc : candidate e op = some slot := by
        cases hopnd : e.operand with
        | none =>
          simp only [candidate, hopnd]
          exact anySlot_of hslot
        | some r =>
          rw [hopnd] at hall
          have hr : Benitoite.Release.Refinement.Surface.CheckCompare.rawTyEq atoms t r = true := by
            simpa using hall
          simp only [candidate, hopnd]
          rw [reflectOpResultSlot_congr op (tyEqWith_reflectSlot atoms t r hr)]
          exact hslot
      simp only [heq, Bool.not_true, Bool.false_or, hc, Option.all_some] at hop2
      simp only [nameOk, Bool.and_eq_true, Bool.not_eq_true'] at hop2
      refine ⟨hop2.1, fun sg hsg => ?_⟩
      have h2 := hop2.2
      rw [hsg] at h2
      simpa using h2
    · cases hsome

/-- 写した全ての項目が照らしに通れば、演算子の表が写しの扱う演算子に選ぶ組込みの全ての署名は、結果の型の形の判定を通り、
比較の署名の結果の型が篩を持てば、仮引数の型の sort は被演算子の型の sort である。表は被演算子の型を構造等号で引くので、
引いた項目の被演算子の型は同じ sort を持つ。 -/
theorem opPrim_retAgree {atoms : List R.Atom} {B : R.Builtins} {entries : List Entry}
    (h : entries.all (entryOk B) = true) : ReflectOpRetAgree (opPrim atoms entries) B := by
  intro op t slot b ts hslot hop sg hsg
  unfold opPrim at hop
  obtain ⟨name, hfind, hname⟩ := Option.map_eq_some_iff.mp hop
  simp only [Prod.mk.injEq] at hname
  obtain ⟨rfl, -⟩ := hname
  obtain ⟨e, he, hsome⟩ := List.exists_of_findSome?_eq_some hfind
  split at hsome
  · cases hsome
  · rename_i hne
    split at hsome
    · rename_i hall
      cases hsome
      have hok := List.all_eq_true.mp h e he
      simp only [entryOk, Bool.and_eq_true] at hok
      have hop2 := List.all_eq_true.mp hok.1.2 op (mem_operators op)
      have heq : (e.op == operatorName op) = true := by simpa using hne
      have hc : candidate e op = some slot := by
        cases hopnd : e.operand with
        | none =>
          simp only [candidate, hopnd]
          exact anySlot_of hslot
        | some r =>
          rw [hopnd] at hall
          have hr : Benitoite.Release.Refinement.Surface.CheckCompare.rawTyEq atoms t r = true := by
            simpa using hall
          simp only [candidate, hopnd]
          rw [reflectOpResultSlot_congr op (tyEqWith_reflectSlot atoms t r hr)]
          exact hslot
      simp only [heq, Bool.not_true, Bool.false_or, hc, Option.isNone_some, hsg, Option.all_some, Bool.and_eq_true] at hop2
      refine ⟨hop2.1, reflectOpOperandOk_fits hop2.2 fun r hr => ?_⟩
      rw [hr] at hall
      have hr' : Benitoite.Release.Refinement.Surface.CheckCompare.rawTyEq atoms t r = true := by simpa using hall
      exact Ty.sort?_of_reflectSlot_eq (tyEqWith_reflectSlot atoms t r hr').symm
    · cases hsome

/-- 写した全ての項目が照らしに通れば、演算子の表と組込みの表は文字列の連結の対応（`ReflectStrAddAgree`）を満たす。 -/
theorem opPrim_strAdd {atoms : List R.Atom} {B : R.Builtins} {entries : List Entry}
    (h : entries.all (entryOk B) = true) : ReflectStrAddAgree (opPrim atoms entries) B := by
  intro t b ts hop
  unfold opPrim at hop
  obtain ⟨name, hfind, hname⟩ := Option.map_eq_some_iff.mp hop
  simp only [Prod.mk.injEq] at hname
  obtain ⟨rfl, -⟩ := hname
  obtain ⟨e, he, hsome⟩ := List.exists_of_findSome?_eq_some hfind
  split at hsome
  · cases hsome
  · rename_i hne
    split at hsome
    · cases hsome
      have hok := List.all_eq_true.mp h e he
      simp only [entryOk, Bool.and_eq_true] at hok
      have hs := hok.2
      have heq : (e.op == operatorName (.binary .add)) = true := by simpa using hne
      simp only [strAddOk, heq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hs
      refine ⟨hs.1, fun sg hsg => ?_⟩
      have hs2 := hs.2
      simp only [hsg, Option.all_some] at hs2
      split at hs2
      · rename_i p0 rest hps
        simp only [Bool.and_eq_true] at hs2
        obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp hs2.1
        refine ⟨p0, rest, hps, s0, hs0, fun hstr => ?_⟩
        subst hstr
        have hs3 := hs2.2
        simp only [hs0, beq_self_eq_true, Bool.not_true, Bool.false_or] at hs3
        split at hs3
        · rename_i bt hbt
          exact ⟨bt, hbt, by simpa using hs3⟩
        · cases hs3
      · cases hs2
    · cases hsome

/-! ## 入口の表と照らし -/

/-- 入口が写した項目の列: 正規名の入口は写せた項目の列、交換名の入口は空。 -/
def entriesOf (std : Bool) (atomsR : List R.Atom) (ops : List OperatorEntry) : List Entry :=
  if std then (ops.map (form? atomsR)).filterMap id else []

/-- 入口の演算子の表: 正規名の入口は写した項目の表、交換名の入口は `makeOpPrim` の表。 -/
def table (std : Bool) (atomsR : List R.Atom) (atoms : Benitoite.Exchange.Eff) (ops : List OperatorEntry) :
    Benitoite.Release.Refinement.Surface.OpPrim :=
  if std then opPrim atomsR (entriesOf std atomsR ops) else makeOpPrim atoms ops

/-- 入口の照らし: 正規名の入口では、全ての項目の被演算子の型が形成に写り、写した全ての項目が組込みの表に照らして
通ることを検査する。交換名の入口は何も検査しない。 -/
def check (std : Bool) (atomsR : List R.Atom) (ops : List OperatorEntry) (B : R.Builtins) :
    Except String (PLift (std = true → (entriesOf std atomsR ops).all (entryOk B) = true)) :=
  if standard : std = true then do
    unless (ops.map (form? atomsR)).all Option.isSome do
      let unformed := ops.filter fun e => (form? atomsR e).isNone
      throw s!"operator entry has an operand type outside the formation: {unformed.map fun e => (e.op, e.name)}"
    if agreed : (entriesOf std atomsR ops).all (entryOk B) = true then pure ⟨fun _ => agreed⟩
    else
      let bad := (entriesOf std atomsR ops).filter fun e => !entryOk B e
      throw s!"operator entry disagrees with the result sort of the body reflection: {bad.map fun e => (e.op, e.name)}"
  else pure ⟨fun h => (standard h).elim⟩

theorem table_support (std : Bool) (atomsR : List R.Atom) (atoms : Benitoite.Exchange.Eff)
    (ops : List OperatorEntry) (s : List R.Atom) :
    ∀ o t b ts, table std atomsR atoms ops o t = some (b, ts) →
      t.Support (· ∈ s) → Benitoite.Release.Refinement.Ty.SupportList (· ∈ s) ts := by
  unfold table
  cases std
  · exact CheckSupport.makeOpPrim_support atoms ops s
  · exact opPrim_support atomsR _ s

/-- 正規名の入口で照らしが通れば、入口の演算子の表は本体の写しの演算子の対応を満たす。 -/
theorem table_agree {std : Bool} {atomsR : List R.Atom} {atoms : Benitoite.Exchange.Eff}
    {ops : List OperatorEntry} {B : R.Builtins} (h : std = true → (entriesOf std atomsR ops).all (entryOk B) = true) :
    std = true → ReflectOpTableAgree (table std atomsR atoms ops) B := by
  intro hs
  subst hs
  exact opPrim_agree (h rfl)

/-- 正規名の入口で照らしが通れば、入口の演算子の表が写しの扱う演算子に選ぶ組込みの全ての署名は、結果の型の形の判定を通る。 -/
theorem table_retAgree {std : Bool} {atomsR : List R.Atom} {atoms : Benitoite.Exchange.Eff}
    {ops : List OperatorEntry} {B : R.Builtins} (h : std = true → (entriesOf std atomsR ops).all (entryOk B) = true) :
    std = true → ReflectOpRetAgree (table std atomsR atoms ops) B := by
  intro hs
  subst hs
  exact opPrim_retAgree (h rfl)

/-- 正規名の入口で照らしが通れば、入口の演算子の表と組込みの表は文字列の連結の対応（`ReflectStrAddAgree`）を満たす。 -/
theorem table_strAdd {std : Bool} {atomsR : List R.Atom} {atoms : Benitoite.Exchange.Eff}
    {ops : List OperatorEntry} {B : R.Builtins} (h : std = true → (entriesOf std atomsR ops).all (entryOk B) = true) :
    std = true → ReflectStrAddAgree (table std atomsR atoms ops) B := by
  intro hs
  subst hs
  exact opPrim_strAdd (h rfl)

end Benitoite.Exchange.CanonicalOperators
