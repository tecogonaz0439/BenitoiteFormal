import Benitoite.Release.Refinement.MathReadingCtx
import Benitoite.Release.Refinement.MathReadingValue

/-!
# 燃料つきの評価器と標準のモデル（試行）

定義の表 `LogicDefs` の節を燃料つきで評価する評価器 `LogicDefs.evalFuel` と、燃料によらない値を選ぶ標準の値
`LogicDefs.standard` を置く。評価器の値は二重の `Option` で、外の `none` は燃料の尽きを、内の `none` は値の無さ
（どの節の guard も真でない、表に無い関数など）を表す。燃料の尽きを値の無さと分けるのは、内側の適用の燃料の尽きを
`Term.interpret` の既定値のそろえ方で値に替えないためである。

項は、型引数の sort の列 `τs` を型変数の割当にした記号の意味 `SymbolModel.ofFuel` で読む。項の中の利用者の関数の
適用が全て前の燃料で値を持つとき（`Term.fuelOk`）だけ、項の値は `Term.interpret` の値であり、そうでなければ外の
`none` である。そのため、`.app (.defined f)` の結果の `alignTo`、欄の射影・算術・組込みの読み方は、燃料が尽きなければ
`Term.interpret` と同じである。節の guard は、連言と選言を左から短絡して読む（`Pred.observeWith`）。

燃料 `n + 1` の評価器は、燃料 `n` で値の出た適用の値を保つので、燃料に単調である（`LogicDefs.evalFuel_mono`）。
燃料を増やしたときに、前の燃料の表で読んだ節の値が変わらないこと（記号の意味の一致の補題）は、まだ示していない。
どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-- 燃料つきの評価器の表（外の `none` は燃料の尽き）。 -/
abbrev FuelTable := FunName → List (Option «Sort») → List (Option Observation) → Option (Option Observation)

/-- 定義した記号の値を `g` で読む記号の意味。燃料の尽きた適用は値を持たない側に読む（その適用を含む項は
`Term.observeWith` が外の `none` にする）。型変数の割当は `τs`。 -/
def SymbolModel.ofFuel (g : FuelTable) (τs : List (Option «Sort»)) : SymbolModel where
  apply f τs' os := match f with
    | .defined n => (g n τs' os).join
    | _ => none
  tvarSort i := (τs[i]?).join

mutual
  /-- 項の中の利用者の関数の適用が、全て `g` で値を持つ（燃料が尽きない）。引数は `ι` で読む。 -/
  def Term.fuelOk (g : FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) : Term → Bool
    | .listValue xs => Term.slotsFuelOk g ι η xs
    | .setValue xs => Term.slotsFuelOk g ι η xs
    | .dataValue _ xs => Term.slotsFuelOk g ι η xs
    | .mapValue ks vs => Term.slotsFuelOk g ι η ks && Term.slotsFuelOk g ι η vs
    | .field _ t => t.fuelOk g ι η
    | .measure _ t => t.fuelOk g ι η
    | .neg t => t.fuelOk g ι η
    | .scale _ t => t.fuelOk g ι η
    | .add a b => a.fuelOk g ι η && b.fuelOk g ι η
    | .app f sig args => Term.slotsFuelOk g ι η args &&
        (match f with
         | .defined n => (g n (sig.resolvedTypeArgs ι) (symArgs ι η sig.arguments args)).isSome
         | _ => true)
    | _ => true
  def Term.slotsFuelOk (g : FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) : List (Option Term) → Bool
    | [] => true
    | none :: xs => Term.slotsFuelOk g ι η xs
    | some t :: xs => t.fuelOk g ι η && Term.slotsFuelOk g ι η xs
end

/-- 燃料つきの項の値: 燃料が尽きなければ `Term.interpret` の値、尽きれば外の `none`。 -/
def Term.observeWith (g : FuelTable) (τs : List (Option «Sort»)) (η : ObservationEnvModel) (t : Term) :
    Option (Option Observation) :=
  if t.fuelOk g (SymbolModel.ofFuel g τs) η then some (t.interpret (SymbolModel.ofFuel g τs) η) else none

/-- 原子の述語の項の燃料が尽きない。 -/
def Pred.atomFuelOk (g : FuelTable) (ι : SymbolModel) (η : ObservationEnvModel) : Pred → Bool
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.fuelOk g ι η && b.fuelOk g ι η
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      a.fuelOk g ι η
  | _ => true

/-- 燃料つきの述語の値。連言と選言は左から短絡して読み、原子は燃料が尽きなければ `Pred.atomValue` の値である。 -/
def Pred.observeWith (g : FuelTable) (τs : List (Option «Sort»)) (η : ObservationEnvModel) : Pred → Option Bool
  | .and p q => match p.observeWith g τs η with
    | some true => q.observeWith g τs η
    | some false => some false
    | none => none
  | .or p q => match p.observeWith g τs η with
    | some true => some true
    | some false => q.observeWith g τs η
    | none => none
  | .not p => (p.observeWith g τs η).map (!·)
  | p => if p.atomFuelOk g (SymbolModel.ofFuel g τs) η then some (p.atomValue (SymbolModel.ofFuel g τs) η) else none

/-- 燃料つきの項の値は、燃料が尽きなければ `Term.interpret` の値である。 -/
theorem Term.observeWith_some {g : FuelTable} {τs : List (Option «Sort»)} {η : ObservationEnvModel} {t : Term}
    {o : Option Observation} (h : t.observeWith g τs η = some o) : t.interpret (SymbolModel.ofFuel g τs) η = o := by
  unfold Term.observeWith at h
  split at h
  · exact Option.some.inj h
  · cases h

/-- 燃料つきの述語の値は、燃料が尽きなければ `Pred.interpret` の値である（短絡で読まない右の項の燃料は問わない）。 -/
theorem Pred.observeWith_some {g : FuelTable} {τs : List (Option «Sort»)} {η : ObservationEnvModel} (p : Pred) :
    ∀ {b : Bool}, p.observeWith g τs η = some b → p.interpret (SymbolModel.ofFuel g τs) η = b := by
  induction p with
  | and p q ihp ihq =>
    intro b h
    simp only [Pred.observeWith] at h
    split at h
    · rename_i hp
      simp only [Pred.interpret, ihp hp, ihq h, Bool.true_and]
    · rename_i hp
      cases h
      simp only [Pred.interpret, ihp hp, Bool.false_and]
    · cases h
  | or p q ihp ihq =>
    intro b h
    simp only [Pred.observeWith] at h
    split at h
    · rename_i hp
      cases h
      simp only [Pred.interpret, ihp hp, Bool.true_or]
    · rename_i hp
      simp only [Pred.interpret, ihp hp, ihq h, Bool.false_or]
    · cases h
  | not p ih =>
    intro b h
    simp only [Pred.observeWith] at h
    cases hp : p.observeWith g τs η with
    | none => rw [hp] at h; cases h
    | some c =>
      rw [hp] at h
      cases h
      simp only [Pred.interpret, ih hp]
  | _ =>
    intro b h
    simp only [Pred.observeWith] at h
    split at h
    · cases h; rfl
    · cases h

/-- 節を順に読み、最初に guard が真の節の結果の値を返す。どの guard も真でなければ値が無い（内の `none`）。guard か
結果の読みで燃料が尽きれば外の `none`。 -/
def LogicDefs.evalClauses (g : FuelTable) (τs : List (Option «Sort»)) (η : ObservationEnvModel) :
    List LogicClause → Option (Option Observation)
  | [] => some none
  | cl :: cls => match cl.guard.observeWith g τs η with
    | some true => cl.result.observeWith g τs η
    | some false => LogicDefs.evalClauses g τs η cls
    | none => none

/-- 燃料 `n` の評価器。燃料 0 では尽き、燃料 `n + 1` では、燃料 `n` で値の出た適用はその値を保ち、ほかは燃料 `n`
の表で評価の guard を読み、真なら節を読む（引数の環境は `ofArgs`、型変数の割当は適用の型引数の sort の列）。評価の
guard が偽なら値を持たない（篩の外の引数では評価しない）。表に無い関数は値を持たない。 -/
def LogicDefs.evalFuel (L : LogicDefs) : Nat → FuelTable
  | 0 => fun _ _ _ => none
  | n + 1 => fun f τs os => match L.evalFuel n f τs os with
    | some o => some o
    | none => match L.lookup f with
      | none => some none
      | some d => match d.evalGuard.observeWith (L.evalFuel n) τs (ObservationEnvModel.ofArgs os) with
        | some true => LogicDefs.evalClauses (L.evalFuel n) τs (ObservationEnvModel.ofArgs os) d.clauses
        | some false => some none
        | none => none

/-- 燃料を一つ増やしても、値の出た適用の値は変わらない。 -/
theorem LogicDefs.evalFuel_succ {L : LogicDefs} {n : Nat} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {o : Option Observation} (h : L.evalFuel n f τs os = some o) :
    L.evalFuel (n + 1) f τs os = some o := by
  show (match L.evalFuel n f τs os with
    | some o => some o
    | none => match L.lookup f with
      | none => some none
      | some d => match d.evalGuard.observeWith (L.evalFuel n) τs (ObservationEnvModel.ofArgs os) with
        | some true => LogicDefs.evalClauses (L.evalFuel n) τs (ObservationEnvModel.ofArgs os) d.clauses
        | some false => some none
        | none => none) = some o
  rw [h]

/-- 燃料の単調性: 燃料 `n` で値の出た適用は、それより多い燃料で同じ値を持つ。 -/
theorem LogicDefs.evalFuel_mono {L : LogicDefs} {n m : Nat} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {o : Option Observation} (hnm : n ≤ m) (h : L.evalFuel n f τs os = some o) :
    L.evalFuel m f τs os = some o := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact LogicDefs.evalFuel_succ ih

/-- 値の出た燃料が違っても、値は同じである。 -/
theorem LogicDefs.evalFuel_unique {L : LogicDefs} {n m : Nat} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {o o' : Option Observation} (h : L.evalFuel n f τs os = some o)
    (h' : L.evalFuel m f τs os = some o') : o = o' := by
  have h₁ := LogicDefs.evalFuel_mono (Nat.le_max_left n m) h
  have h₂ := LogicDefs.evalFuel_mono (Nat.le_max_right n m) h'
  rw [h₁] at h₂
  exact Option.some.inj h₂

open Classical in
/-- 標準の値: ある燃料で値が出ればその値（燃料によらない）、どの燃料でも尽きれば値が無い。 -/
noncomputable def LogicDefs.standard (L : LogicDefs) (f : FunName) (τs : List (Option «Sort»))
    (os : List (Option Observation)) : Option Observation :=
  if h : ∃ n o, L.evalFuel n f τs os = some o then Classical.choose (Classical.choose_spec h) else none

/-- ある燃料で値が出れば、標準の値はその値である。 -/
theorem LogicDefs.standard_eq {L : LogicDefs} {n : Nat} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {o : Option Observation} (h : L.evalFuel n f τs os = some o) :
    L.standard f τs os = o := by
  have hx : ∃ n o, L.evalFuel n f τs os = some o := ⟨n, o, h⟩
  unfold LogicDefs.standard
  split
  · rename_i hy
    exact LogicDefs.evalFuel_unique (Classical.choose_spec (Classical.choose_spec hy)) h
  · exact absurd hx ‹_›

/-- どの燃料でも尽きる適用の標準の値は、値が無い。 -/
theorem LogicDefs.standard_none {L : LogicDefs} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} (h : ∀ n, L.evalFuel n f τs os = none) : L.standard f τs os = none := by
  have hx : ¬ ∃ n o, L.evalFuel n f τs os = some o := fun ⟨n, o, hn⟩ => by rw [h n] at hn; cases hn
  unfold LogicDefs.standard
  split
  · exact absurd ‹_› hx
  · rfl

/-- 標準のモデル: 定義した記号を標準の値で読み、ほかの記号は値を持たない（組込みは `applyRef` が `eval` で読む）。 -/
noncomputable def LogicDefs.standardModel (L : LogicDefs) : SymbolModel where
  apply r τs os := match r with
    | .defined f => L.standard f τs os
    | _ => none
  tvarSort _ := none

/-- 閉じた項の燃料つきの評価（環境の変数は値を持たない。型変数の割当は `τs`）。 -/
def LogicDefs.evalClosedWith (L : LogicDefs) (n : Nat) (τs : List (Option «Sort»)) (t : Term) :
    Option (Option Observation) :=
  t.observeWith (L.evalFuel n) τs (fun _ => none)

/-! ## 例 -/

namespace EvalExample

/-- `seven(x) = 7`（一つの節、guard は真）。 -/
def sevenRow : LogicDef :=
  { sig := { arguments := [.fixed .data], result := .fixed .integer, resultData := none, typeArgs := [] },
    tparams := 0, params := [.data "One" []], ret := .base .integer, argumentRefinements := [],
    evalGuard := .truth, resultRefinement := .truth, clauses := [{ guard := .truth, result := .integer 7 }],
    component := 0, measure := .metric (.integer 0), obligations := [] }

def table : LogicDefs := [("seven", sevenRow)]

/-- 燃料 0 では尽き、燃料 1 で値 7 が出て、標準の値は 7 である。 -/
theorem seven_eval :
    table.evalFuel 0 "seven" [] [none] = none ∧
    table.evalFuel 1 "seven" [] [none] = some (some (.integer 7)) ∧
    table.standard "seven" [] [none] = some (.integer 7) := by
  have h1 : table.evalFuel 1 "seven" [] [none] = some (some (.integer 7)) := by
    simp [LogicDefs.evalFuel, table, LogicDefs.evalClauses, Pred.observeWith, Pred.atomFuelOk, Pred.atomValue,
      Term.observeWith, Term.fuelOk, Term.interpret, sevenRow]
  exact ⟨rfl, h1, LogicDefs.standard_eq h1⟩

/-- 表に無い関数は、燃料 1 で値が無い（内の `none`）。 -/
theorem missing_eval : table.evalFuel 1 "other" [] [] = some none := rfl

end EvalExample

/-! ## 値の意味から文脈の型の数学の意味を作る -/

/-- 外の環境が文脈の型の意味を満たし、値 `v` が型 `a` の値の意味（記号の意味 `ι` で読む）を満たせば、`v` を自己に置いた
環境（`selfModel η v`）は、型を足した文脈 `Γ.extend a` の型の数学の意味を満たす（構成子の表は `P.cons`）。 -/
theorem ValueMeaningWith.mathCtx_extend {ι : SymbolModel} {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val}
    {Γ : Ctx} (hΓ : ObservationEnvModel.MathCtx P.cons ι η Γ) (h : ValueMeaningWith ι P η a v) :
    ObservationEnvModel.MathCtx P.cons ι (selfModel η v) (Γ.extend a) := by
  rw [selfModel_eq_withSelf]
  exact hΓ.extend h.toMath

/-- 空の文脈はどの環境でも型の意味を満たす。 -/
theorem ObservationEnvModel.MathCtx.nil (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
    ObservationEnvModel.MathCtx cons ι η [] := by
  intro i a h
  simp at h

/-- 例（閉じた文脈の一つの値）: 値の意味を満たす値を置いた環境は、文脈 `[].extend a` の型の数学の意味を満たす。 -/
theorem ValueMeaningWith.mathCtx_single {ι : SymbolModel} {P : Program} {η : ObservationEnvModel} {a : Ty} {v : Val}
    (h : ValueMeaningWith ι P η a v) : ObservationEnvModel.MathCtx P.cons ι (selfModel η v) (Ctx.extend [] a) :=
  ValueMeaningWith.mathCtx_extend (ObservationEnvModel.MathCtx.nil P.cons ι η) h

/-- 例（`At` の誤りの値）: 標準の誤りの型の宣言を持つプログラムでは、`At` の誤りの値の観測を自己に置いた環境は、文脈
`Γ.extend atErrorType` の型の数学の意味を満たす。 -/
theorem MathCtx.extend_atError {P : Program}
    (hs : ResultShape.StandardError P ⟨"Result", "Ok", "Error", atErrorType⟩) {ι : SymbolModel}
    {η : ObservationEnvModel} {Γ : Ctx} (hΓ : ObservationEnvModel.MathCtx P.cons ι η Γ) (d : AtError) :
    ObservationEnvModel.MathCtx P.cons ι (η.withSelf (selfObservation (.atError d))) (Γ.extend atErrorType) :=
  hΓ.extend (MathMeaning.atError hs ι η d)

end Benitoite.Release.Refinement
