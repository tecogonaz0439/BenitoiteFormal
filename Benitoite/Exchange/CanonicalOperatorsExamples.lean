import Benitoite.Exchange.CheckInput
import Benitoite.Exchange.StandardCatalog

/-! # 正規名の入口の演算子の表の照らしの例

正規名の入口（`prepareCanonical`）は、演算子の一覧の各項目の被演算子の型を形成で写し、本体の写しが結果の sort を決める
項目を、述語の上書きの前の組込みの表に照らす（`CanonicalOperators.check`）。標準の目録の演算子の一覧は照らしに通り、
照らす対象の全ての項目で組込みの表は署名を持つ（署名の無い名前で照らしを素通りする項目は無い）。写しの結果の sort と
合わない組込みに当てた項目と、接頭辞 `%Predicate.` の名前に当てた項目は、入口が誤りで断る。署名の結果の型が写しの値を満たす形でない
組込みに当てた項目（符号の反転を加算の組込みに当てた項目）と、仮引数の型の sort が写しの読む sort でない組込みに当てた
項目（符号の反転を文字を受ける組込みに当てた項目）と、仮引数の型の sort が被演算子の型の sort でない比較の組込みに当てた項目
（整数の等しさを、篩を持つ文字列の等しさの組込みに当てた項目）も断る。文字列の加算の項目は、署名の一つ目の仮引数の型が文字列の
sort で、結果の型が文字列でない組込み（文字列を受けて真偽値を返す組込み）に当てた項目を断り、一つ目の仮引数の型が文字列でない
固定の sort を持つ組込みに当てた項目は通す。 -/
namespace Benitoite.Exchange.CanonicalOperatorsExamples
open Lean
open CheckInput

private def require (name : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError name)

/-- 定義を持たない入力を、与えた演算子の一覧で正規名の入口へ渡す。 -/
private def emptyEntry (doc : V19.StandardDocument) (operators : List OperatorEntry) : Except String Prepared := do
  let name := "operator-table"
  let input : Input := {
    group := "operator-table", name, definitions := [], dataTypes := [], excluded := [],
    constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
    scopeAcceptance := toJson ({
      patterns := [], hosts := [],
      limits := ⟨⟨1000,1000⟩,⟨1000,1000⟩⟩} : ScopeAcceptanceEntry),
    issuerEffects := [], handlerObservations := [] }
  let document (version : Nat) (row : Json) : Json :=
    Json.mkObj [("version", toJson version), ("standardTable", toJson doc.catalog.identity),
      ("inputs", Json.arr #[row])]
  let builtinRow := Json.mkObj [("group", toJson input.group), ("name", toJson name),
    ("primitives", Json.arr #[]), ("effects", Json.arr #[]), ("dataDecls", Json.arr #[])]
  let refs : V19.StdlibInput := ⟨input.group, name, [], [], []⟩
  let (_, rows) ← doc.readInputs (document V19.corpusVersion (toJson input)) (document 11 builtinRow)
    (document 11 (toJson refs))
  let [(entry, builtinRow, refs)] := rows | throw "expected one entry"
  let normalized ← normalizeV19 doc.catalog entry refs
  let (entry, b, s) ← doc.materialize builtinRow refs normalized
  prepareCanonical entry b s operators

/-- JSON の字面から演算子の項目を読む。 -/
private def entry (text : String) : Except String OperatorEntry := do
  fromJson? (← Json.parse text)

/-- 入口が演算子の照らしの誤りで断る。 -/
private def rejectedByOperators : Except String Prepared → Bool
  | .error message => message.startsWith "operator entry disagrees with the result sort of the body reflection"
  | .ok _ => false

/-- 照らす対象の項目: 項目の演算子が本体の写しの扱う演算子で、写しが結果の sort を決める被演算子の型を持つ。 -/
private def target (e : CanonicalOperators.Entry) : Bool :=
  CanonicalOperators.operators.any fun op =>
    e.op == operatorName op && (CanonicalOperators.candidate e op).isSome

-- 標準の目録の演算子の一覧は照らしに通る。全ての項目の被演算子の型は形成に写り、照らす対象の 123 項目の全てで
-- 組込みの表は署名を持つ。
#eval do
  let doc ← V19.loadStandardDocument
  let p ← IO.ofExcept (emptyEntry doc doc.operators)
  let atoms := p.input.formation.atoms
  let formed := (checkedOperators doc.operators).map (CanonicalOperators.form? atoms)
  require "every operand type is formed" (formed.all Option.isSome)
  let targets : List CanonicalOperators.Entry := (formed.filterMap id).filter target
  require s!"target count {targets.length}" (targets.length == 123)
  let unsigned := targets.filter fun (e : CanonicalOperators.Entry) => (p.input.B.sig e.name).isNone
  require s!"targets without a signature: {unsigned.map fun (e : CanonicalOperators.Entry) => e.name}"
    unsigned.isEmpty
  require "every target agrees" (targets.all (CanonicalOperators.entryOk p.input.B))
  IO.println s!"standard operators: {doc.operators.length} entries, {targets.length} targets, all signed"

-- 符号の反転を、結果が文字列の組込み `Integer.toString` に当てた項目は断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"neg","operand":{"base":{"name":"Integer"}},"name":"Integer.toString"}"#)
  require "neg to Integer.toString rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  require "neg to Integer.toString rejected (last)" (rejectedByOperators (emptyEntry doc (doc.operators ++ [bad])))
  IO.println "neg to Integer.toString: rejected"

-- 加算を、接頭辞 `%Predicate.` の名前に当てた項目は断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"Integer"}},"name":"%Predicate.0"}"#)
  require "add to %Predicate.0 rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "add to %Predicate.0: rejected"

-- 被演算子の型を持たない（全ての型に当たる）等号の項目を `Integer.toString` に当てた項目は断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"eq","operand":null,"name":"Integer.toString"}"#)
  require "eq without operand to Integer.toString rejected"
    (rejectedByOperators (emptyEntry doc (doc.operators ++ [bad])))
  IO.println "eq without operand to Integer.toString: rejected"

-- 固定幅の整数 `Integer8` の加算を `Integer8.toString` に当てた項目は断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"Integer8"}},"name":"Integer8.toString"}"#)
  require "Integer8 add to Integer8.toString rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "Integer8 add to Integer8.toString: rejected"

-- 整数の符号の反転を、加算の組込み `%Integer.add`（結果の型は整数の sort で、加算の等式の篩を持つ）に当てた項目は断る。
-- 結果の sort は写しの結果の sort と同じだが、署名の結果の型は符号の反転の写しの値を満たす形でない。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"neg","operand":{"base":{"name":"Integer"}},"name":"%Integer.add"}"#)
  require "neg to %Integer.add rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "neg to %Integer.add: rejected"

-- 整数の符号の反転を、仮引数が文字の組込み `Character.toInteger`（結果の型は篩の無い整数）に当てた項目は断る。結果の型の形は
-- 照らしに通るが、仮引数の型の sort が整数でない。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"neg","operand":{"base":{"name":"Integer"}},"name":"Character.toInteger"}"#)
  require "neg to Character.toInteger rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "neg to Character.toInteger: rejected"

-- 整数の `==` を、文字列の等しさの組込み `%String.equal.refined`（仮引数は二つの文字列、結果の型は文字列の等しさの述語との
-- 同値の篩を持つ真偽値）に当てた項目は断る。結果の型の形と仮引数の型の sort の判定は通るが、結果の型が篩を持ち、仮引数の
-- 型の sort が被演算子の型の sort（整数）でない。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"eq","operand":{"base":{"name":"Integer"}},"name":"%String.equal.refined"}"#)
  require "Integer eq to %String.equal.refined rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "Integer eq to %String.equal.refined: rejected"

/-- 入口が、被演算子の型を形成に写せない項目の誤りで断る。 -/
private def rejectedByFormation : Except String Prepared → Bool
  | .error message => message.startsWith "operator entry has an operand type outside the formation"
  | .ok _ => false

-- 被演算子の型を形成に写せない項目（知らない基本型の名前）は、形成の誤りで断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"NoSuchType"}},"name":"%Integer.add"}"#)
  require "unformed operand rejected" (rejectedByFormation (emptyEntry doc (bad :: doc.operators)))
  IO.println "unformed operand: rejected"

-- 型の別名 `UnsignedInteger8`（形成で `Byte` に写る整数の型）の加算を `Integer.toString` に当てた項目は断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept
    (entry r#"{"op":"add","operand":{"base":{"name":"UnsignedInteger8"}},"name":"Integer.toString"}"#)
  require "UnsignedInteger8 add to Integer.toString rejected"
    (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "UnsignedInteger8 add to Integer.toString: rejected"

-- `String` の比較（スカラーの比較なので照らす）を `Integer.toString` に当てた項目は断る。
#eval do
  let doc ← V19.loadStandardDocument
  let bad ← IO.ofExcept (entry r#"{"op":"lt","operand":{"base":{"name":"String"}},"name":"Integer.toString"}"#)
  require "String lt to Integer.toString rejected" (rejectedByOperators (emptyEntry doc (bad :: doc.operators)))
  IO.println "String lt to Integer.toString: rejected"

-- 被演算子の型を持たない加算の項目を `Integer.toString` に当てた項目は断り、被演算子の型を持たない `div` の項目は
-- 照らさない。
#eval do
  let doc ← V19.loadStandardDocument
  let add ← IO.ofExcept (entry r#"{"op":"add","operand":null,"name":"Integer.toString"}"#)
  let div ← IO.ofExcept (entry r#"{"op":"div","operand":null,"name":"Integer.toString"}"#)
  require "add without operand to Integer.toString rejected"
    (rejectedByOperators (emptyEntry doc (doc.operators ++ [add])))
  require "div without operand not checked" (emptyEntry doc (doc.operators ++ [div]) matches .ok _)
  IO.println "add without operand: rejected; div without operand: not checked"

-- 写しの扱わない演算子（`div`）の項目は照らさない。写しが結果の sort を決めない被演算子の型（`String`）の加算の項目は、
-- 結果の sort の照らし（`nameOk`・`retOk`）を受けず、文字列の連結の照らし（`strAddOk`）だけを受ける。`strAddOk` は、署名の
-- 一つ目の仮引数の型が文字列でない固定の sort を持つ組込み（整数を受ける `Integer.toString`、`Bytes` を受ける
-- `Bytes.concatenate`）の結果の型を縛らない。
#eval do
  let doc ← V19.loadStandardDocument
  let div ← IO.ofExcept (entry r#"{"op":"div","operand":{"base":{"name":"Integer"}},"name":"Integer.toString"}"#)
  let str ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"String"}},"name":"Integer.toString"}"#)
  let bytes ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"String"}},"name":"Bytes.concatenate"}"#)
  require "div entry not checked" (emptyEntry doc (doc.operators ++ [div]) matches .ok _)
  require "String add to Integer.toString passes" (emptyEntry doc (doc.operators ++ [str]) matches .ok _)
  require "String add to Bytes.concatenate passes" (emptyEntry doc (doc.operators ++ [bytes]) matches .ok _)
  IO.println "div entry: not checked; String add to non-string parameter builtins: passes"

-- `String` の加算を、文字列を受けて真偽値を返す組込み（`String.isPattern`）に当てた項目と、接頭辞 `%Predicate.` の名前に
-- 当てた項目は、文字列の連結の照らし（`strAddOk`）で断る。
#eval do
  let doc ← V19.loadStandardDocument
  let pat ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"String"}},"name":"String.isPattern"}"#)
  let pred ← IO.ofExcept (entry r#"{"op":"add","operand":{"base":{"name":"String"}},"name":"%Predicate.0"}"#)
  require "String add to String.isPattern rejected" (rejectedByOperators (emptyEntry doc (doc.operators ++ [pat])))
  require "String add to %Predicate.0 rejected" (rejectedByOperators (emptyEntry doc (doc.operators ++ [pred])))
  IO.println "String add to String.isPattern: rejected; String add to %Predicate.0: rejected"

end Benitoite.Exchange.CanonicalOperatorsExamples
