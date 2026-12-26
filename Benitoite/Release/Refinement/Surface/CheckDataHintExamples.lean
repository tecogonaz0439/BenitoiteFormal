import Benitoite.Release.Refinement.Surface.CheckFormation

/-! 宣言と項だけから欄の名目型を求める形成の入口の適用例。 -/
namespace Benitoite.Release.Refinement.Surface.CheckDataHintExamples
open CheckFormation

private def program : Refinement.Program where
  defs := fun _ => none
  cons := fun c => if c = "Nested.make" then some ⟨"Nested", 1, [.data "Box" [.tvar 0]]⟩
    else if c = "Box.make" then some ⟨"Box", 1, [.tvar 0]⟩ else none
  ops := fun _ => none
  effects := fun _ => none
  classes := fun _ => none
  impls := fun _ => none

private def input : CheckFormation.Input where
  atoms := []
  ctors := fun _ => ["Nested.make", "Box.make"]

private def outerField : FieldRef := ⟨"Nested", "Nested.make", 0, .data⟩
private def valueField : FieldRef := ⟨"Box", "Box.make", 0, .integer⟩
private def wrongOwner : FieldRef := ⟨"Other", "Box.make", 0, .integer⟩
private def variableReceiver : Term := .field outerField (.var 0)
private def boxed : Term := .dataValue "Box.make" [some (.integer 1)]
private def nested : Term := .dataValue "Nested.make" [some boxed]
private def environment : Ctx := [some (.data "Nested" [.base .integer])]
private def listAtBox : Term :=
  .app (.builtin .listAt)
    (listAtSig .data (some ("Box", .ofList [.sort .integer])))
    [some (.var 0), some (.integer 0)]

/-- 変数の既知の型引数と、構成子で消去された型引数の両方から、二段の欄を観測できる。 -/
theorem nested_fields :
    declaredTerm input program [] environment [] (.field valueField variableReceiver) = true ∧
    declaredTerm input program [] [] [] (.field valueField (.field outerField nested)) = true := by
  constructor <;> rfl

/-- 型引数を持たない構成子の項は宣言の欄型から検査し、所有する型の不一致を拒否する。 -/
theorem erased_arguments :
    declaredTerm input program [] [] [] (.field valueField boxed) = true ∧
    declaredTerm input program [] [] [] (.field wrongOwner boxed) = false := by
  constructor <;> rfl

/-- 構成子の判定も、項と宣言から受け手の名目型を計算する。 -/
theorem constructor_source :
    declaredPred input program [] [] none [] (.constructorIs boxed "Box.make") = true := by
  rfl

#guard constructorCheck input program [] [] listAtBox "Box.make" = true
#guard fieldCheck input program [] [] listAtBox valueField = true

private theorem input_sound : input.Sound program := by
  constructor
  · intro c cd h
    simp only [program] at h
    split at h
    · rename_i hc
      subst c
      simp [input]
    · split at h
      · rename_i hc
        subst c
        simp [input]
      · cases h
  · intro c cd h
    simp only [program] at h
    split at h
    · cases h; trivial
    · split at h
      · cases h; trivial
      · cases h

/-- 同じ非空の宣言表で、計算の成功を欄の宣言の意味へ接続する。 -/
theorem nested_fields_declared :
    Term.Declared program [] environment (.field valueField variableReceiver) := by
  apply declaredTerm_sound input_sound _ nested_fields.1
  intro i a h
  cases i with
  | zero => simp only [environment, List.getElem?_cons_zero, Option.some.injEq] at h; cases h; trivial
  | succ i => simp only [environment, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

/-! ## 欄の変数の型を宣言の欄型と形で照らす

型引数を持つ data を欄に持つ構成子に変数を渡すとき、変数の型と宣言の欄型を形で照らして、
型引数を求める。型引数を既定の型で埋めると、欄の検査がその変数を断るためである。 -/

private def boxEnvironment : Ctx := [some (.data "Box" [.base .integer])]
private def nestedOfVariable : Term := .dataValue "Nested.make" [some (.var 0)]

/-- 欄の型 `Box[T]` に `Box[Integer]` の変数を渡す構成子の値。 -/
theorem nested_variable :
    declaredPred input program [] boxEnvironment none [] (.constructorIs nestedOfVariable "Nested.make") = true := by
  rfl

/-- 同じ形の判定を、述語の宣言の意味へ接続する。 -/
theorem nested_variable_declared :
    Pred.Declared program [] boxEnvironment none (.constructorIs nestedOfVariable "Nested.make") := by
  apply declaredPred_sound input_sound _ (fun _ h => by cases h) nested_variable
  intro i a h
  cases i with
  | zero => simp only [boxEnvironment, List.getElem?_cons_zero, Option.some.injEq] at h; cases h; trivial
  | succ i => simp only [boxEnvironment, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

/-- 入れ子、型引数二つ、組込みのデータ、欄の取り出しを並べた宣言表。`Box` は共変である。 -/
private def shapes : Refinement.Program where
  defs := fun _ => none
  cons := fun c =>
    if c = "Box.make" then some ⟨"Box", 1, [.tvar 0]⟩
    else if c = "Nested.make" then some ⟨"Nested", 1, [.data "Box" [.tvar 0]]⟩
    else if c = "DoubleNested.make" then some ⟨"DoubleNested", 1, [.data "Box" [.data "Box" [.tvar 0]]]⟩
    else if c = "Swap.make" then some ⟨"Swap", 2, [.data "Pair" [.tvar 1, .tvar 0], .data "Box" [.tvar 0]]⟩
    else if c = "OptionWrap.make" then some ⟨"OptionWrap", 1, [.data "Option" [.tvar 0]]⟩
    else if c = "ListBoxWrap.make" then some ⟨"ListBoxWrap", 1, [.list (.data "Box" [.tvar 0])]⟩
    else if c = "Wrap.make" then some ⟨"Wrap", 1, [.data "Box" [.tvar 0], .base .integer]⟩
    else if c = "Holder.make" then some ⟨"Holder", 1, [.data "Box" [.tvar 0]]⟩
    else if c = "SamePair.make" then some ⟨"SamePair", 1, [.data "Box" [.tvar 0], .data "Box" [.tvar 0]]⟩
    else if c = "Mixed.make" then some ⟨"Mixed", 1, [.data "Box" [.tvar 0], .tvar 0]⟩
    else if c = "Outer.make" then some ⟨"Outer", 0, [.data "Box" [.data "Box" [.base .integer]]]⟩
    else none
  ops := fun _ => none
  effects := fun _ => none
  classes := fun _ => none
  impls := fun _ => none
  dataInfo := fun d => if d = "Box" then some ⟨1, [.covariant], [], []⟩ else none

private def shapesInput : CheckFormation.Input where
  atoms := []
  ctors := fun _ => ["Box.make", "Nested.make", "DoubleNested.make", "Swap.make", "OptionWrap.make",
    "ListBoxWrap.make", "Wrap.make", "Holder.make", "SamePair.make", "Mixed.make", "Outer.make"]

private def boxOf (a : Ty) : Ty := .data "Box" [a]
private def integerTy : Ty := .base .integer
private def stringTy : Ty := .base .string
private def opaqueFile : Ty := .opaque "File" (.fixed .top)
private def scopedFile : Ty := .scoped "File" .path (.fixed .top)
private def first : Option Term := some (.var 0)
private def second : Option Term := some (.var 1)
private def innerOfNested : FieldRef := ⟨"Nested", "Nested.make", 0, .data⟩
private def innerOfDouble : FieldRef := ⟨"DoubleNested", "DoubleNested.make", 0, .data⟩
private def innerOfWrap : FieldRef := ⟨"Wrap", "Wrap.make", 0, .data⟩
private def constructs (Γ : Ctx) (t : Term) (c : Benitoite.Release.ConName) : Bool :=
  constructorCheck shapesInput shapes Γ [] t c
private def reads (Γ : Ctx) (t : Term) (ref : FieldRef) : Bool := fieldCheck shapesInput shapes Γ [] t ref

-- 入れ子の欄 `Box[Box[T]]`。
#guard constructs [some (boxOf (boxOf integerTy))] (.dataValue "DoubleNested.make" [first]) "DoubleNested.make"
-- 型引数二つの順を入れ替えた欄 `Pair[B, A]` と `Box[A]`。
#guard constructs [some (.data "Pair" [stringTy, integerTy]), some (boxOf integerTy)]
  (.dataValue "Swap.make" [first, second]) "Swap.make"
-- 篩を持つ変数。外と型引数の両方に篩がある。
#guard constructs [some (.refined (boxOf (.refined integerTy .truth)) .truth)]
  (.dataValue "Nested.make" [first]) "Nested.make"
-- 組込みのデータ `Option[T]` と `List[Box[T]]`。
#guard constructs [some (.data "Option" [integerTy])] (.dataValue "OptionWrap.make" [first]) "OptionWrap.make"
#guard constructs [some (.list (boxOf integerTy))] (.dataValue "ListBoxWrap.make" [first]) "ListBoxWrap.make"
-- 欄の取り出しの判定（`inferFieldHint`）と、欄の取り出しを欄に置く構成子（`inferSlot` から `.field`）。
#guard reads boxEnvironment (.field innerOfNested (.dataValue "Nested.make" [first])) valueField
#guard reads boxEnvironment (.dataValue "Nested.make" [first]) innerOfNested
#guard constructs [] (.dataValue "Outer.make" [some (.field innerOfDouble (.dataValue "DoubleNested.make" [none]))])
  "Outer.make"
-- 同じ型引数に `scoped` と `opaque` が集まるときは、上の `opaque` を選ぶ（どちらの順でも）。
#guard constructs [some (boxOf scopedFile), some (boxOf opaqueFile)] (.dataValue "SamePair.make" [first, second])
  "SamePair.make"
#guard constructs [some (boxOf opaqueFile), some (boxOf scopedFile)] (.dataValue "SamePair.make" [first, second])
  "SamePair.make"
-- 変数の型を形で照らすと型引数を下の型に決めてしまう形も、照らさない推定に戻って受ける。
#guard constructs [some (boxOf scopedFile), some opaqueFile] (.dataValue "Mixed.make" [first, second]) "Mixed.make"
#guard constructs [some (boxOf (boxOf scopedFile)), some (boxOf opaqueFile)]
  (.dataValue "Mixed.make" [first, second]) "Mixed.make"
-- 欄の取り出しの結果の名目と型引数を、受け手の型と欄の宣言の型から読む。
#guard constructs [some (.data "Wrap" [integerTy])] (.dataValue "Holder.make" [some (.field innerOfWrap (.var 0))])
  "Holder.make"
#guard constructs [some (.data "Wrap" [integerTy])] (.dataValue "Box.make" [some (.field innerOfWrap (.var 0))])
  "Box.make"
#guard constructs boxEnvironment
  (.dataValue "Holder.make" [some (.field innerOfWrap (.dataValue "Wrap.make" [first, some (.integer 1)]))])
  "Holder.make"

-- 断る形: 別の名目、二つの欄の型引数の矛盾、入れ子の段数の違い、順の入れ替えの違反、構成子の名前の違い、
-- 欄の sort の違い。
#guard !constructs [some (.data "Other" [integerTy])] (.dataValue "Nested.make" [first]) "Nested.make"
#guard !constructs [some (boxOf integerTy), some (boxOf stringTy)] (.dataValue "SamePair.make" [first, second])
  "SamePair.make"
#guard !constructs [some (boxOf integerTy)] (.dataValue "DoubleNested.make" [first]) "DoubleNested.make"
#guard !constructs [some (.data "Pair" [stringTy, integerTy]), some (boxOf stringTy)]
  (.dataValue "Swap.make" [first, second]) "Swap.make"
#guard !constructs boxEnvironment (.dataValue "Nested.make" [first]) "Box.make"
#guard !reads [some (boxOf stringTy)] (.field innerOfNested (.dataValue "Nested.make" [first])) valueField

end Benitoite.Release.Refinement.Surface.CheckDataHintExamples

