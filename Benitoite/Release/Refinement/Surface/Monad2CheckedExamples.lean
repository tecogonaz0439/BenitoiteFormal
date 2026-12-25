import Benitoite.Release.Refinement.Surface.Monad2Examples
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 二引数の型構成子のクラスのプログラムを、篩付きの表層の検査器の実入口が受理する

`Monad2Examples` のプログラム（三つの二引数のクラス `Functor2`・`Applicative2`・`Monad2`、二つの data 型 `Result`・
`UserResult` へのそれぞれ三つ、合わせて六つの実装、汎用の関数 `genericMap`）を、篩付きの表層の検査器の実入口
`CheckAccept.checkProgramAccepted` が受理することを証明の中で示す。`Monad2Examples` は表層の型付けの導出を直接
与えるが、検査器がこのプログラムを受理することは述べない。

検査器の定義の形は変えない。値の実引数の推論 `CheckInfer.inferArg` は整礎再帰で定義されており、定義の展開による
証明（`rfl`・`with_unfolding_all rfl`・`decide +kernel`）は整礎再帰の展開で止まる。`cbv` は定義の等式の補題で
書き換えて評価するので、整礎再帰の関数も展開でき、カーネルがその書き換えの証明を検査する（docs/todo の TODO-331）。

検査の入力は、実入口の健全性の定理 `CheckAccept.checkProgramAccepted_empty` の前提を満たす。組み込みの表の
`sat`（`p = {}`）に対して、判定 `satDec` は等値と鍵の制約をどちらも持たない型パラメータだけを真とする。組み込みの
表の署名は空なので、`admitsDec` は既定の値のまま許容の健全性を満たす。名前の一覧はプログラムの実在する定義・実装・
メソッド・上位のクラス・構成子を全て含み、型と効果の原子は原子の一覧 `[ρ]` にある。この定理を当て、受理から
プログラムの型付けと必須の判定の受理を導く（`program_checked_typed`）。 -/
namespace Benitoite.Release.Refinement.Surface.Monad2CheckedExamples
open Monad2Examples CheckDeclarations

/-- 六つの実装の名前。 -/
private def implNames : List String :=
  [functorName "Result", applicativeName "Result", monadName "Result",
    functorName "UserResult", applicativeName "UserResult", monadName "UserResult"]

/-- メソッドの値の引数の実名（宣言の `names` と同じ）。 -/
private def paramNames : String → String → List String := fun _ m =>
  if m = "map" then mapSig.names else if m = "pure" then pureSig.names
  else if m = "apply" then applySig.names else if m = "flatMap" then flatMapSig.names else []

/-- プログラム自身の宣言の表と、宣言と本体に現れる名前の全一覧を持つ検査の入力。組み込みの表は空である。 -/
private def input : Check.Input where
  D := program.declarations
  builtinSource := .custom builtins
  opPrim := op
  formation := { atoms := [.rho 0], ctors := ctors }
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  proofSteps := 100
  defs := ["genericMap"]
  impls := implNames
  methods := ["map", "pure", "apply", "flatMap"]
  supers := ["Functor2", "Applicative2"]
  ctorNames := (consOf "Result" ++ consOf "UserResult").map Prod.fst
  methodParamNames := paramNames

/-- 必須の範囲の判定を持たない受理の入力。 -/
private def required : CheckAccept.AcceptInput := {
  ok := "Ok", rules := fun _ => none, limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩,
  methodKey := fun i m => i ++ "." ++ m }

/-- 実入口は、六つの実装の四つのメソッドの本体（照合の入れ子と値の頭の呼出し）と汎用の関数を型検査し、受理する。 -/
theorem program_checked : CheckAccept.checkProgramAccepted input required program = .ok () := by
  cbv

/-! ## 実入口の健全性の定理の前提 -/

private theorem row_support : row.Support (· ∈ input.formation.atoms) := by
  refine ⟨?_, trivial⟩
  intro x hx
  simp only [decide_eq_true_eq] at hx
  subst hx
  exact List.mem_singleton.mpr rfl

-- 有限支持の目標（型・効果・本体の支持）を構成子ごとに分け、行 ρ と空の効果の支持で閉じる。
local macro "support" : tactic => `(tactic| repeat' first
  | trivial
  | exact row_support
  | exact Check.empty_effect_support _
  | (intro e he; cases he)
  | (intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact row_support)
  | apply And.intro)

/-- 型パラメータの制約は等値と鍵の二つの欄だけなので、二つが偽なら組み込みの表の `sat` の `p = {}` である。 -/
private theorem sat_sound : CheckArguments.SatSound input.B input.satDec := by
  intro C a p h
  change (!p.equality && !p.key) = true at h
  change p = {}
  cases p with
  | mk e k => cases e <;> cases k <;> simp_all

private theorem class_cases {c : ClassName} {cd : ClassDecl} (h : program.classes c = some cd) :
    cd = functor2 ∨ cd = applicative2 ∨ cd = monad2 := by
  change classTable c = some cd at h
  simp only [classTable] at h
  split at h
  · exact .inl (Option.some.inj h).symm
  · split at h
    · exact .inr (.inl (Option.some.inj h).symm)
    · split at h
      · exact .inr (.inr (Option.some.inj h).symm)
      · cases h

private theorem generic_lookup {f : FunName} {d : Def} (h : program.defs f = some d) : f = "genericMap" ∧ d = genericMap := by
  change (if f = "genericMap" then some genericMap else none) = some d at h
  split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · cases h

private theorem input_sound : input.Sound := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_⟩, sat_sound, ?_, ?_, ?_⟩
  · intro c cd h
    obtain ⟨m, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := cons_cases h <;> simp [input, ctors]
  · intro c cd h
    obtain ⟨m, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := cons_cases h <;> support
  · intro i d h
    obtain ⟨id, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨name, -, rfl | rfl | rfl⟩ := impl_cases hi <;> support
  · intro f fd h
    change program.lookupFun Def.toFunDecl (@accessorDecl) testerDecl f = some fd at h
    simp only [Program.lookupFun] at h
    split at h
    · rename_i d hd
      obtain ⟨rfl, rfl⟩ := generic_lookup hd
      cases h
      support
    · cases h
  · intro b s h; cases h
  · intro o d h; cases h
  · intro c cd m ms hc hm
    rcases class_cases hc with rfl | rfl | rfl
    · change (if m = "map" then some mapSig else none) = some ms at hm
      split at hm
      · cases hm; support
      · cases hm
    · change (if m = "pure" then some pureSig else if m = "apply" then some applySig else none) = some ms at hm
      split at hm
      · cases hm; support
      · split at hm
        · cases hm; support
        · cases hm
    · change (if m = "flatMap" then some flatMapSig else none) = some ms at hm
      split at hm
      · cases hm; support
      · cases hm
  · intro f d h; cases h
  · intro b signature C ts h; cases h
  · intro b rs h; cases h
  · intro o t b ts h; cases h

private theorem names_complete : CheckTables.NamesComplete input program where
  defs := by
    intro n d h
    obtain ⟨rfl, -⟩ := generic_lookup h
    simp [input]
  impls := by
    intro n id h
    have hm := CheckTables.lookup_mem (show CheckTables.lookup (implsOf "Result" ++ implsOf "UserResult") n = some id from h)
    simp only [implsOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [input, implNames]
  effects := by intro n os h; cases h
  operations := by intro n od h; cases h
  dataNames := by intro n info h; cases h
  ctorNames := by
    intro c cd h
    obtain ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := cons_cases h <;>
      rcases hm with rfl | rfl <;> simp [input, consOf]

private theorem accept_names_complete : CheckAccept.NamesComplete input program := by
  refine ⟨names_complete.defs, names_complete.impls, ?_⟩
  intro i id hi m body hm
  obtain ⟨name, -, rfl | rfl | rfl⟩ := impl_cases hi
  · change (if m = "map" then some (mapBody name) else none) = some body at hm
    split at hm
    · subst m; simp [input]
    · cases hm
  · change (if m = "pure" then some (pureBody name) else if m = "apply" then some (applyBody name) else none) = some body at hm
    split at hm
    · subst m; simp [input]
    · split at hm
      · subst m; simp [input]
      · cases hm
  · change (if m = "flatMap" then some (flatMapBody name) else none) = some body at hm
    split at hm
    · subst m; simp [input]
    · cases hm

private theorem defs_support : ∀ n d, program.defs n = some d → DefSupport input d := by
  intro n d h
  obtain ⟨-, rfl⟩ := generic_lookup h
  constructor <;> support

private theorem impls_support : ∀ n id, program.impls n = some id → ImplSupport input id := by
  intro n id h
  obtain ⟨name, -, rfl | rfl | rfl⟩ := impl_cases h
  · refine ⟨trivial, ?_, ?_⟩
    · intro m body hm
      change (if m = "map" then some (mapBody name) else none) = some body at hm
      split at hm
      · cases hm; support
      · cases hm
    · intro s u hu; cases hu
  · refine ⟨trivial, ?_, ?_⟩
    · intro m body hm
      change (if m = "pure" then some (pureBody name) else if m = "apply" then some (applyBody name) else none) = some body at hm
      split at hm
      · cases hm; support
      · split at hm
        · cases hm; support
        · cases hm
    · intro s u hu
      change (if s = "Functor2" then some (DictEv.impl (functorName name) [] []) else none) = some u at hu
      split at hu
      · cases hu; support
      · cases hu
  · refine ⟨trivial, ?_, ?_⟩
    · intro m body hm
      change (if m = "flatMap" then some (flatMapBody name) else none) = some body at hm
      split at hm
      · cases hm; support
      · cases hm
    · intro s u hu
      change (if s = "Applicative2" then some (DictEv.impl (applicativeName name) [] []) else none) = some u at hu
      split at hu
      · cases hu; support
      · cases hu

private theorem impl_names_complete : ∀ n id, program.impls n = some id → ImplNamesComplete input id := by
  intro n id h
  obtain ⟨name, -, rfl | rfl | rfl⟩ := impl_cases h
  · refine ⟨?_, ?_⟩
    · intro cd hc m hm
      have hcd : cd = functor2 := by
        change classTable "Functor2" = some cd at hc; simp [classTable] at hc; exact hc.symm
      subst hcd
      by_cases h1 : m = "map"
      · subst h1; simp [input]
      · simp [functorImpl, functor2, h1] at hm
    · intro s u hu; cases hu
  · refine ⟨?_, ?_⟩
    · intro cd hc m hm
      have hcd : cd = applicative2 := by
        change classTable "Applicative2" = some cd at hc; simp [classTable] at hc; exact hc.symm
      subst hcd
      by_cases h1 : m = "pure"
      · subst h1; simp [input]
      · by_cases h2 : m = "apply"
        · subst h2; simp [input]
        · simp [applicativeImpl, applicative2, h1, h2] at hm
    · intro s u hu
      change (if s = "Functor2" then some (DictEv.impl (functorName name) [] []) else none) = some u at hu
      split at hu
      · subst s; simp [input]
      · cases hu
  · refine ⟨?_, ?_⟩
    · intro cd hc m hm
      have hcd : cd = monad2 := by
        change classTable "Monad2" = some cd at hc; simp [classTable] at hc; exact hc.symm
      subst hcd
      by_cases h1 : m = "flatMap"
      · subst h1; simp [input]
      · simp [monadImpl, monad2, h1] at hm
    · intro s u hu
      change (if s = "Applicative2" then some (DictEv.impl (applicativeName name) [] []) else none) = some u at hu
      split at hu
      · subst s; simp [input]
      · cases hu

/-- 実入口の健全性の定理を当て、受理からプログラムの型付けと必須の判定の受理を得る。準備は独自の組み込みの表の
入力を変えない（`CheckPreparation.prepare_custom`）。 -/
theorem program_checked_typed :
    program.WellTyped builtins op ∧ CheckAccept.Accepted required input program := by
  have entry := @CheckAccept.checkProgramAccepted_empty input required program
  rw [CheckPreparation.prepare_custom input program builtins rfl] at entry
  exact entry input_sound names_complete defs_support impls_support impl_names_complete rfl
    accept_names_complete program_checked

end Benitoite.Release.Refinement.Surface.Monad2CheckedExamples
