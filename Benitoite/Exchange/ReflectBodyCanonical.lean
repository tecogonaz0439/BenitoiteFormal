import Benitoite.Exchange.ReflectInputs
import Benitoite.Release.Refinement.Surface.ReflectBodySafe

/-! # 正規名の準備の入力での、一つの `@reflect` の関数の本体の写しの安全

正規名の準備（`prepareCanonical`）が成功し、準備したプログラムが `@reflect` の実入口の検査を通り、型付けと同じ準備が
恒等でプログラムの検査が通れば、`reflectNames` の閉じた経路の関数の本体の写しの場合は、引数の表について安全で、結果の型の
位置にある。本体の再検査の入力と写しの環境の対応は `prepareCanonical_reflectInputs` から得る。符号の反転と二項演算の言明は
仮定に置く。 -/

namespace Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

/-- 正規名の入口の系: 本体の写しの場合は、引数の表について安全で、結果の型の位置にある。 -/
theorem prepareCanonical_reflectBodyOut?_typed {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (hneg : ∀ (t : Release.Refinement.Ty) (x : Release.Refinement.Surface.Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program) →
      (Release.Refinement.Surface.Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program))
    (hbin : ∀ (op : Release.Refinement.Surface.BinOp) (t : Release.Refinement.Ty) (l r : Release.Refinement.Surface.Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program) →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program) →
      (Release.Refinement.Surface.Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program))
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hid : CheckPreparation.prepare pr.input pr.materials.program = ⟨pr.input, pr.materials.program⟩)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport pr.input d) (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (pr.materials.program.reflectBodyEnv pr.input.formation U f)
          (pr.materials.program.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hlen := Program.def_names_length_of_identity hid hc hi hd hk hb
  have hagree := ReflectInputsAgree.of_reflectFunInput_identity (f := f) (d := d) hid
    (prepareCanonical_reflectInputs (U := U) (f := f) (d := d) h hentry)
  exact Program.reflectBodyOut?_typed_of_identity hneg hbin hid hc hi hd hk hb hs hq hdict hlen hagree hok

/-- 正規名の入口の写しの結果の系: 本体の写しの結果は、結果の型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem prepareCanonical_reflectBodyOut?_safe {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (hneg : ∀ (t : Release.Refinement.Ty) (x : Release.Refinement.Surface.Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program) →
      (Release.Refinement.Surface.Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program))
    (hbin : ∀ (op : Release.Refinement.Surface.BinOp) (t : Release.Refinement.Ty) (l r : Release.Refinement.Surface.Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program) →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program) →
      (Release.Refinement.Surface.Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params)
        (pr.materials.program.reflectBodyEnv pr.input.formation U f) (ReflectEnv.ofProgramWithWidening pr.materials.program))
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hid : CheckPreparation.prepare pr.input pr.materials.program = ⟨pr.input, pr.materials.program⟩)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport pr.input d) (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
        out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hlen := Program.def_names_length_of_identity hid hc hi hd hk hb
  have hagree := ReflectInputsAgree.of_reflectFunInput_identity (f := f) (d := d) hid
    (prepareCanonical_reflectInputs (U := U) (f := f) (d := d) h hentry)
  exact Program.reflectBodyOut?_safe_of_identity hneg hbin hid hc hi hd hk hb hs hq hdict hlen hagree hok

end Benitoite.Exchange.CheckInput
