import Benitoite.Exchange.Syntax

/-! # 篩を含む交換の版

入力の構文は `Exchange.Syntax` の型を使い、同じ欄を二つの型に重ねない。
コーパスと付随の表の版を一組として判定する（設計書 07-04「Exchange format versions」）。
-/
namespace Benitoite.Exchange.Refined
open Lean

abbrev RangeIndex := Benitoite.Release.Refinement.RangeIx
abbrev TyCon := Exchange.TyCon
abbrev Atom := Exchange.Atom
abbrev Ty := Exchange.Ty
abbrev Header := Exchange.Header
abbrev AliasEntry := Exchange.AliasEntry
abbrev RecordEntry := Exchange.RecordEntry
abbrev TesterEntry := Exchange.TesterEntry

/-- corpus 29 と、標準表を持つ builtins・stdlib の table 11 だけを受ける（設計書 07-04「Exchange format versions」）。
表層のラムダの引数と部分適用の穴の型は、先行する引数・穴の下で読み、ラムダの結果型と潜在効果は全引数の下で読む
（01-12「Lists, lambdas, conditionals, and match」）。 -/
def corpusVersion : Nat := 29
def tableVersion : Nat := 11

/-- 独立した網羅性の文書にはプログラム内の範囲変数の束縛がない。 -/
def coverageVersion : Nat := 8
/-- プログラム内の照合と束縛の位置ごとに範囲パラメータを持つ。 -/
def coverageProgramVersion : Nat := 9

def versionOf (kind : String) : Nat :=
  match kind with
  | "corpus" => corpusVersion
  | "coverage" => coverageVersion
  | "coverage-program" => coverageProgramVersion
  | "builtins" | "stdlib" => tableVersion
  | _ => 0

def readExpectedVersion (kind : String) (expected : Nat) (j : Json) : Except String Unit := do
  let version ← j.getObjValAs? Nat "version"
  if version != expected then
    throw s!"unsupported {kind} exchange version: {version}; regenerate with version {expected}"

def readVersion (kind : String) (j : Json) : Except String Unit := do
  let expected := versionOf kind
  if expected == 0 then throw s!"unknown exchange kind: {kind}"
  readExpectedVersion kind expected j

private def versioned (n : Nat) : Json := Json.mkObj [("version", toJson n)]

/-- 交換の文書ごとに、旧版を拒否し現在の版を受ける。 -/
example : [16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28].all (fun n => !(readVersion "corpus" (versioned n)).toBool) ∧
    (readVersion "corpus" (versioned 29)).toBool ∧
    ["builtins", "stdlib"].all (fun kind => [8, 9, 10].all fun n => !(readVersion kind (versioned n)).toBool) ∧
    ["builtins", "stdlib"].all (fun kind => (readVersion kind (versioned tableVersion)).toBool) ∧
    !(readVersion "coverage" (versioned 7)).toBool ∧
    (readVersion "coverage" (versioned coverageVersion)).toBool ∧
    [7, 8].all (fun n => !(readVersion "coverage-program" (versioned n)).toBool) ∧
    (readVersion "coverage-program" (versioned coverageProgramVersion)).toBool := by
  decide

-- 拒否の診断は受け取った版と現在の版を示す。
#guard match readVersion "corpus" (versioned 21) with
  | .error e => e == "unsupported corpus exchange version: 21; regenerate with version 29"
  | .ok _ => false
#guard match readVersion "builtins" (versioned 9) with
  | .error e => e == "unsupported builtins exchange version: 9; regenerate with version 11"
  | .ok _ => false

/-- 篩付きの引数と証明の上限を持つ関数の頭部。 -/
example : Header :=
  { tparams := [], tparamKinds := [], neffs := 0, effParams := [], names := ["x"],
    params := [.refined (.base "Integer") (.lt (.integer 0) (.var 0))], ret := .base "Integer", eff := [],
    rangeParams := [], proofSteps := some 500 }

end Benitoite.Exchange.Refined
