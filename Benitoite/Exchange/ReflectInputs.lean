import Benitoite.Exchange.CheckInput
import Benitoite.Release.Refinement.Surface.ReflectCall

/-! # 正規名の準備の入力と、本体の写しの環境の対応

正規名の準備（`prepareCanonical`）が成功し、準備したプログラムが `@reflect` の実入口の検査
（`Program.reflectEntryOk`）を通れば、本体の再検査の入力（`CheckDeclarations.definitionInput`）と本体の写しの環境は
対応する（`ReflectInputsAgree`）。`ReflectInputsAgree.of_program_reflectFunInput` の前提を、準備の補題から満たす。

- 構成子の表と関数の検索: 準備した入力の宣言の表は、材料のプログラムの宣言の表を拡げる（`prepareCanonical_realizes`）。
- 幅を広げる変換の宣言の結果の sort: `prepareCanonical_widenings`。
- 写しが扱う組込みの署名の結果の sort: `prepareCanonical_reflectPrim`。
- 写しが扱う演算子の組込みの結果の sort: `prepareCanonical_reflectOp`。
- `@reflect` の関数の結果の型と構成子の欄の型の最上位が `tapp` でないこと: 実入口の検査と、準備の変性の妥当性
  （`prepareCanonical_variance`）。
- 開いた経路の本体の再検査の入力（`CheckOpenDeclarations.definitionInput`）との対応: `prepareCanonical_reflectInputs_open`。 -/

namespace Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

/-- 正規名の準備の入力では、準備した入力の構成子の表は材料のプログラムの構成子の表である。 -/
theorem prepareCanonical_cons {input : Input} {b : BuiltinInput} {s : StdlibInput} {operators : List OperatorEntry}
    {p : Prepared} (h : prepareCanonical input b s operators = .ok p) :
    p.input.D.cons = p.materials.program.cons := by
  have hr := prepareCanonical_realizes h
  dsimp only at hr
  exact congrArg Benitoite.Release.Refinement.Program.cons hr.1.2.2.1

/-- 正規名の準備の入力と本体の写しの環境の対応: 準備が成功し、材料のプログラムが `@reflect` の実入口の検査を通れば、
本体の再検査の入力について、写しの環境は型付けの入力と対応する。 -/
theorem prepareCanonical_reflectInputs {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {p : Prepared} {U : ReflectUniverse} {f d}
    (h : prepareCanonical input b s operators = .ok p)
    (hentry : p.materials.program.reflectEntryOk p.input = true) :
    ReflectInputsAgree (CheckDeclarations.definitionInput (p.materials.program.reflectFunInput p.input f) d)
      (Program.reflectBodyEnv p.input.formation p.materials.program U f) (p.materials.program.reflectTermEnv d)
      (ReflectEnv.ofProgramWithWidening p.materials.program) := by
  have hr := prepareCanonical_realizes h
  dsimp only at hr
  have hcons := prepareCanonical_cons h
  refine ReflectInputsAgree.of_program_reflectFunInput hcons ?_ ?_ (prepareCanonical_reflectPrim h)
    (prepareCanonical_reflectOp h)
    ⟨Program.reflectEntryOk_ret_noTopApp hentry,
      Program.cons_noTopApp_of_variance hcons (prepareCanonical_variance h)⟩
  · intro g x hx
    exact hr.1.1 g x hx
  · intro g hg _ d' hd'
    exact prepareCanonical_widenings h g hg d' hd'

/-- 開いた経路の版: 準備が成功し、材料のプログラムが `@reflect` の実入口の検査を通れば、開いた経路の本体の再検査の入力
（`CheckOpenDeclarations.definitionInput`）についても、写しの環境は型付けの入力と対応する
（`ReflectInputsAgree.of_program_reflectFunInput_open` に当たる）。 -/
theorem prepareCanonical_reflectInputs_open {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {p : Prepared} {U : ReflectUniverse} {f d}
    (h : prepareCanonical input b s operators = .ok p)
    (hentry : p.materials.program.reflectEntryOk p.input = true) :
    ReflectInputsAgree (CheckOpenDeclarations.definitionInput (p.materials.program.reflectFunInput p.input f) d)
      (Program.reflectBodyEnv p.input.formation p.materials.program U f) (p.materials.program.reflectTermEnv d)
      (ReflectEnv.ofProgramWithWidening p.materials.program) :=
  ReflectInputsAgree.definitionInput_open (prepareCanonical_reflectInputs h hentry)

end Benitoite.Exchange.CheckInput
