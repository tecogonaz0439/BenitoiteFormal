import Benitoite.Exchange.ProofRecheck
import Benitoite.Exchange.StandardCatalog

/-! # 範囲パラメータを持つ実装の交換入力の実入口の例

`ranged-impl/` の三つの文書は、処理系の交換の書き出し（処理系の `export_ranged_implementations` の試験）が
golden の `ranged-impl-accept`・`ranged-impl-contravariant`・`ranged-impl-run`・`ranged-impl-dict-argument`・
`ranged-impl-run-range-value`・`ranged-impl-builtin-type-argument` から書き出したものである。処理系はその試験で、
書き出しと三つの文書の写しのバイトの一致を確かめ、このリポジトリの検査の `shared` の単位が写しとの一致を確かめる。
各入力を `readInputs` → `normalizeV19` → `materialize` → `prepareCanonical` → `checkProgramAccepted` に通し、
次を確かめる（設計書 01-12「Type classes」、07-04「Exchange format versions」）。

- 受け入れ: 全ての入力の全ての本体と実装を、検査器が受理する。`implement[range R: path] C[Scope.PathIn[R]]` の
  実装は、呼出し元の範囲変数・閉じた範囲・`Top` の辞書として使われ（`ranged-impl-accept`）、範囲パラメータを
  持たない実装の上位の辞書としても、閉じた範囲と `Top` で使われる（`ranged-impl-run`）。呼出しの辞書の引数
  （型パラメータの制約を持つ関数・効果の操作・型クラスのメソッド自身の制約、辞書の引数の辞書）としても、
  閉じた範囲・`Top`・呼出し元の範囲変数で渡される（`ranged-impl-dict-argument`）。実行時の範囲の値を観測する
  入力（`ranged-impl-run-range-value`）も、型パラメータの制約を通す経路を含めて受理する。量化した実装の
  メソッドの本体で実装の範囲変数を、範囲を持たない実装のメソッドと関数で自身の範囲変数を含む型を、組込みの多相の
  関数（リストの関数とリストの照合、`Map`、`Lazy.force`、`Reference`）の型引数にする形も受理する
  （`ranged-impl-builtin-type-argument`）。検査器の健全性
  （`checkProgramAccepted_sound`）により、受理は表層の規則での型付けを与える。
- 対照: 範囲パラメータを持つ実装について、型クラスのメソッドが自身の範囲パラメータを持つ形と、型クラスが
  上位の型クラスを持つ形を、宣言の表だけを変えて作り、検査器が実装を断ることを確かめる。範囲パラメータを
  持たない実装は、上位の型クラスを持つ型クラスでも受理する（`ranged-impl-run` の二つ）。
-/
namespace Benitoite.Exchange.RangedImplEntryExamples
open Lean hiding Term
open CheckInput
open Benitoite.Release.Refinement.Surface
abbrev RImplDecl := Benitoite.Release.Refinement.Surface.ImplDecl
abbrev RClassDecl := Benitoite.Release.Refinement.ClassDecl
abbrev RImplName := Benitoite.Release.ImplName
abbrev RClassName := Benitoite.Release.ClassName

private def corpusText : String := include_str "ranged-impl/corpus.json"
private def builtinsText : String := include_str "ranged-impl/builtins.json"
private def stdlibText : String := include_str "ranged-impl/stdlib.json"

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"ranged implementation example failed: {label}")

/-- 書き出した文書から一つの入力を取り出し、実入口と同じ手順で準備する。 -/
private def preparedInput (doc : V19.StandardDocument) (name : String) : Except String Prepared := do
  let (_, rows) ← doc.readInputs (← Json.parse corpusText) (← Json.parse builtinsText) (← Json.parse stdlibText)
  let some (input, builtin, refs) := rows.find? (fun (i, _, _) => i.group == "golden" && i.name == name)
    | throw s!"missing input: {name}"
  unless input.excluded.isEmpty do throw s!"excluded input: {input.excluded}"
  let normalized ← normalizeV19 doc.catalog input refs
  let (input, b, s) ← doc.materialize builtin refs normalized
  let p ← prepareCanonical input b s doc.operators
  unless p.outside.isEmpty && p.constructors && p.records && p.implNames && p.unknownBuiltins.isEmpty do
    throw "entry was not fully prepared"
  return p

/-- 準備した入力の実装を、宣言の順の位置とともに並べる。 -/
private def implementations (p : Prepared) : List (Nat × RImplName × RImplDecl) :=
  (p.input.impls.zipIdx.filterMap fun (i, n) => (p.materials.program.impls i).map fun id => (n, i, id))

/-- 一つの実装を、実入口と同じ位置で検査する。 -/
private def implementationChecked (q : Check.Input) (p : Prepared) (n : Nat) (i : RImplName)
    (id : RImplDecl) : Bool :=
  (CheckDeclarations.checkImpl q i [1, n] id (p.materials.program.methodViews i)).isOk

/-- 型クラスの宣言だけを変えた検査の入力。 -/
private def withClass (q : Check.Input) (cls : RClassName) (f : RClassDecl → RClassDecl) :
    Check.Input :=
  { q with D := { q.D with classes := fun c => if c == cls then (q.D.classes c).map f else q.D.classes c } }

/-- 型クラスの全てのメソッドに、自身の範囲パラメータ（種類 `path`）を一つ足す。 -/
private def ownRange (cd : RClassDecl) : RClassDecl :=
  { cd with methods := fun m => (cd.methods m).map fun ms => { ms with rkinds := [Benitoite.Scope.Domain.Kind.path] } }

/-- 型クラスに上位の型クラスを足す。 -/
private def withSuper (super : RClassName) (cd : RClassDecl) : RClassDecl :=
  { cd with supers := cd.supers ++ [super] }

#eval do
  let doc ← V19.loadStandardDocument
  for name in ["ranged-impl-accept", "ranged-impl-contravariant", "ranged-impl-run",
      "ranged-impl-dict-argument", "ranged-impl-run-range-value", "ranged-impl-builtin-type-argument"] do
    let p ← IO.ofExcept (preparedInput doc name)
    let result := CheckAccept.checkProgramAccepted p.input p.accept p.materials.program
    require s!"{name}: accepted ({reprStr result})" (result matches .ok ())
    let ranged := (implementations p).filter fun (row : Nat × RImplName × RImplDecl) => !row.2.2.rparams.isEmpty
    require s!"{name}: a quantified implementation" (!ranged.isEmpty)
    for (n, i, id) in ranged do
      require s!"{name}/{i}: one range parameter of kind path, no type parameters"
        (id.rparams == [Benitoite.Scope.Domain.Kind.path] && id.tparams.isEmpty)
      require s!"{name}/{i}: the implementation is checked" (implementationChecked p.input p n i id)
      -- 対照 1: メソッドが自身の範囲パラメータを持つ型クラス。
      let ownQ := withClass p.input id.cls ownRange
      require s!"{name}/{i}: a method with its own range parameters is rejected"
        (!implementationChecked ownQ p n i id)
      -- 対照 2: 上位の型クラスを持つ型クラス。上位の名前は同じ型クラスにして、名前の表を変えない。
      let superQ := withClass { p.input with supers := p.input.supers ++ [id.cls] } id.cls (withSuper id.cls)
      require s!"{name}/{i}: a class with a superclass is rejected"
        (!implementationChecked superQ p n i id)
    if name == "ranged-impl-run" || name == "ranged-impl-run-range-value" then
      -- 範囲パラメータを持たない実装の上位の辞書は、量化した実装の辞書に閉じた範囲と Top を渡す。
      let plain := (implementations p).filter fun (row : Nat × RImplName × RImplDecl) => row.2.2.rparams.isEmpty
      require s!"{name}: two implementations without range parameters" (plain.length == 2)
      for (n, i, id) in plain do
        let some cd := p.input.D.classes id.cls | throw (IO.userError s!"{name}/{i}: missing class")
        require s!"{name}/{i}: the class has a superclass" (!cd.supers.isEmpty)
        require s!"{name}/{i}: the implementation is checked" (implementationChecked p.input p n i id)
    IO.println s!"{name}: accepted; {ranged.length} quantified implementations checked, contrasts rejected"

end Benitoite.Exchange.RangedImplEntryExamples
