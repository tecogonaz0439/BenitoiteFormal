import Benitoite.Exchange.ReflectInputs
import Benitoite.Release.Refinement.MathReadingBodySteps

/-! # 正規名の入口での、`@reflect` の定義の表の本体の意味

正規名の入口の検査（`checkCanonical`）が成功すれば、本体の意味の実入口の定理
（`Program.reflectDefs_bodyMeaning_of_accepted_agree`）の前提のうち、型付けの健全、一覧の完全、定義の支持、宣言の表の
広げ、関数の検索、幅を広げる変換の宣言、組込みの表の対応、演算子の表の対応、宣言の表の実現と標準の合成プログラムの包含、
構文の整形式は、準備の補題から出る。演算子の表の対応（`ReflectOpInputsAgree`・`ReflectOpRetInputsAgree`・
`ReflectStrAddInputsAgree`）は、入口が演算子の項目を述語の上書きの前の組込みの表に照らした事実
（`CanonicalOperators.table_agree`・`table_retAgree`・`table_strAdd`）と、準備が重ねる内部行の名前の接頭辞から出る
（`prepareCanonical_reflectOp`・`prepareCanonical_reflectOpRet`・`prepareCanonical_strAdd`）。残りの前提は、範囲を
持たない閉じた本体と、停止の義務の意味である。 -/

namespace Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

/-- 正規名の入口の検査の成功の系: 範囲を持たない閉じた本体と停止の義務の意味を満たせば、実入口の定義の表は本体の意味を
満たす。 -/
theorem checkCanonical_reflectDefs_bodyMeaning {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {entry}
    (h : checkCanonical input b s operators = .ok entry)
    (hclosed : ∀ f r dd, (entry.val.materials.program.reflectDefs entry.val.input).lookup f = some r →
      entry.val.materials.program.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hdec : (entry.val.materials.program.reflectDefs entry.val.input).ObligationsDecrease
      entry.val.materials.program.cons) :
    (entry.val.materials.program.reflectDefs entry.val.input).BodyMeaning entry.val.materials.program.cons := by
  have hp := checkCanonical_prepared h
  obtain ⟨hacc, hid, hq⟩ := entry.property
  obtain ⟨hn, -, hds, -⟩ := prepareCanonical_support hp
  have hr := prepareCanonical_realizes hp
  dsimp only at hr
  obtain ⟨hext, hR, hI⟩ := hr
  exact Program.reflectDefs_bodyMeaning_of_accepted_agree hacc hid hq hn hds hclosed hext
    (fun g x hx => hext.1 g x hx) (fun g hg _ d' hd' => prepareCanonical_widenings hp g hg d' hd')
    (prepareCanonical_reflectPrim hp) (prepareCanonical_reflectPrimRet hp) (prepareCanonical_reflectPrim_sig hp)
    (prepareCanonical_reflectOp hp) (prepareCanonical_reflectOpRet hp) (prepareCanonical_strAdd hp) hdec hR hI
    (prepareCanonical_wellFormed hp)

end Benitoite.Exchange.CheckInput
