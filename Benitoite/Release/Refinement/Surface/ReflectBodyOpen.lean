import Benitoite.Release.Refinement.Surface.ReflectBodySafe

/-! # 開いた経路の本体の再検査の入力と、本体の写しの環境の対応

範囲の引数を持つか、本体が範囲の節を持つ定義は、`CheckOpenDeclarations.definitionInput` で検査する（`Def.reflectGuide?`
の開いた経路）。この入力は、閉じた経路の入力（`CheckDeclarations.definitionInput`）と宣言の表・組込みの表・演算子の表が
同じで、形成の入力の範囲の kind の列だけを定義の範囲の引数に替える。

- 宣言の表と形成の入力: `Program.reflectFunInput_open_decls`・`Program.reflectFunInput_open_formation`。
- 写しが扱う組込みの署名の結果の sort: `ReflectPrimInputsAgree.reflectFunInput_open`。演算子の組込みの結果の sort:
  `ReflectOpInputsAgree.reflectFunInput_open`。
- 本体の写しの環境との対応: 写しの環境の形成の入力を、範囲の kind の列を定義の範囲の引数に替えた入力にすれば成り立つ
  （`ReflectInputsAgree.of_program_reflectFunInput_open`）。逆に、対応が成り立てば、写しの環境の形成の入力の範囲の kind
  の列は定義の範囲の引数である（`ReflectInputsAgree.open_rangeKinds`）。実入口の定義の表（`Program.reflectDefs`）は、
  全ての関数の写しの環境に型付けの入力の形成の入力を使うので、その範囲の kind の列が定義の範囲の引数と異なれば、
  対応は成り立たない（`ReflectInputsAgree.not_open_of_rangeKinds_ne`）。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 開いた経路の入力の宣言の表は、閉じた経路の入力の宣言の表である。 -/
theorem CheckOpenDeclarations.definitionInput_D (q : Check.Input) (d : Def) :
    (CheckOpenDeclarations.definitionInput q d).D = (CheckDeclarations.definitionInput q d).D := rfl

/-- 開いた経路の本体の再検査の入力の宣言の表は、型付けの入力の宣言の表と同じ関数と構成子を持つ。 -/
theorem Program.reflectFunInput_open_decls (q : Check.Input) (p : Program) (f : FunName) (d : Def) :
    (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d).D.funs = q.D.funs ∧
      (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d).D.cons = q.D.cons :=
  Program.reflectFunInput_decls q p f d

/-- 開いた経路の本体の再検査の入力の形成の入力は、型付けの入力の形成の入力の範囲の kind の列を、定義の範囲の引数に替えた
入力である。 -/
theorem Program.reflectFunInput_open_formation (q : Check.Input) (p : Program) (f : FunName) (d : Def) :
    (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d).formation =
      { q.formation with rangeKinds := d.rangeParams } := by
  have h : (p.reflectFunInput q f).formation = q.formation := Program.reflectFunInput_formation q p f d
  show { (p.reflectFunInput q f).formation with rangeKinds := d.rangeParams } = _
  rw [h]

/-- 開いた経路の本体の再検査の入力の組込みの表は、閉じた経路の入力の表なので、組込みの署名と写しの結果の sort の対応は
保たれる。 -/
theorem ReflectPrimInputsAgree.reflectFunInput_open {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    (h : ReflectPrimInputsAgree q) :
    ReflectPrimInputsAgree (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) :=
  ReflectPrimInputsAgree.reflectFunInput (p := p) (f := f) (d := d) h

/-- 開いた経路の本体の再検査の入力の演算子の表と組込みの表は、閉じた経路の入力の表なので、演算子の組込みの結果の sort の
対応は保たれる。 -/
theorem ReflectOpInputsAgree.reflectFunInput_open {q : Check.Input} {p : Program} {f : FunName} {d : Def}
    (h : ReflectOpInputsAgree q) :
    ReflectOpInputsAgree (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d) :=
  ReflectOpInputsAgree.reflectFunInput (p := p) (f := f) (d := d) h

/-- 開いた経路の本体の再検査の入力と写しの環境の対応: `ReflectInputsAgree.of_program` の前提を型付けの入力 `q` について
満たせば、写しの環境の形成の入力を、範囲の kind の列を定義の範囲の引数に替えた入力にした環境について、対応が成り立つ。 -/
theorem ReflectInputsAgree.of_program_reflectFunInput_open {q : Check.Input} {p : Program} {U : ReflectUniverse}
    {f : FunName} {d : Def}
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp) :
    ReflectInputsAgree (CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d)
      (Program.reflectBodyEnv { q.formation with rangeKinds := d.rangeParams } p U f) (p.reflectTermEnv d)
      (ReflectEnv.ofProgramWithWidening p) := by
  obtain ⟨hfuns, hcons'⟩ := Program.reflectFunInput_open_decls q p f d
  have h := ReflectInputsAgree.of_program (q := CheckOpenDeclarations.definitionInput (p.reflectFunInput q f) d)
    (U := U) (f := f) (d := d) (by rw [hcons']; exact hcons) (by rw [hfuns]; exact hlook)
    (by rw [hfuns]; exact hwiden) (ReflectPrimInputsAgree.reflectFunInput_open hprim)
    (ReflectOpInputsAgree.reflectFunInput_open hops) hkinds
  rwa [Program.reflectFunInput_open_formation] at h

/-- 開いた経路の入力と写しの環境が対応すれば、写しの環境の形成の入力の範囲の kind の列は、定義の範囲の引数である。 -/
theorem ReflectInputsAgree.open_rangeKinds {q : Check.Input} {d : Def} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {Renv : ReflectEnv} (h : ReflectInputsAgree (CheckOpenDeclarations.definitionInput q d) B E Renv) :
    B.formation.rangeKinds = d.rangeParams := by
  rw [h.patterns.formation]
  rfl

/-- 写しの環境の形成の入力が、型付けの入力の形成の入力で、その範囲の kind の列が定義の範囲の引数と異なれば（範囲の引数を
持つ関数を、範囲の kind の列が空の入力の実入口で写すとき）、開いた経路の入力と写しの環境は対応しない。 -/
theorem ReflectInputsAgree.not_open_of_rangeKinds_ne {q q' : Check.Input} {p : Program} {U : ReflectUniverse}
    {f : FunName} {d : Def} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (hne : q.formation.rangeKinds ≠ d.rangeParams) :
    ¬ ReflectInputsAgree (CheckOpenDeclarations.definitionInput q' d) (Program.reflectBodyEnv q.formation p U f) E Renv :=
  fun h => hne (ReflectInputsAgree.open_rangeKinds h)

end Benitoite.Release.Refinement.Surface
