import Benitoite.Exchange.ReflectInputs
import Benitoite.Release.Refinement.Surface.ReflectBodySafe
import Benitoite.Release.Refinement.Surface.ReflectResolved

/-! # 正規名の準備の入力での、一つの `@reflect` の関数の本体の写しの安全

正規名の準備（`prepareCanonical`）が成功し、準備したプログラムが `@reflect` の実入口の検査を通り、型付けと同じ準備が
恒等でプログラムの検査が通れば、`reflectNames` の関数の本体の写しの場合は、引数の表について安全で、結果の型の位置にある。
範囲の引数を持つか本体が範囲の節を持つ関数（開いた経路で検査する関数）も覆う（`prepareCanonical_reflectBodyOut?_typed_any`・
`_safe_any`）。範囲の引数と節が無いことを仮定に置く定理は、その系である。本体の再検査の入力と写しの環境の対応は
`prepareCanonical_reflectInputs` から、定義の支持は `prepareCanonical_support` から得る。準備が恒等なことの代わりに、
準備の後も定義が同じことを前提に置く形は、名前に `_prepared` を含む定理である。準備が恒等なことも、準備の後も定義が同じ
ことも前提に置かない形（準備で本体が変わる関数も覆う）は、名前に `_resolved` を含む定理であり、ほかの形はその系である。 -/

namespace Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

/-- 正規名の入口の系（準備で本体が変わってもよい関数、閉じた経路と開いた経路の両方）: 型付けと同じ準備が恒等なことも、
準備の後も定義が同じことも前提に置かず、本体の写しの場合は、引数の表について安全で、結果の型の位置にある。準備が判定の
呼出しを解決した関数も覆う。 -/
theorem prepareCanonical_reflectBodyOut?_typed_resolved_any {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (pr.materials.program.reflectBodyEnv pr.input.formation U f)
          (pr.materials.program.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hs := (prepareCanonical_support h).2.2.1 f d hd
  exact Program.reflectBodyOut?_typed_of_resolved_any hc hi hd hs hq hdict
    (Program.def_names_length_of_original hc hi hd)
    (prepareCanonical_reflectInputs (U := U) (f := f) (d := d) h hentry) hok

/-- 正規名の入口の写しの結果の系（準備で本体が変わってもよい関数、閉じた経路と開いた経路の両方）: 本体の写しの結果は、
結果の型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem prepareCanonical_reflectBodyOut?_safe_resolved_any {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
        out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot := by
  obtain ⟨_, hdict, hok⟩ := Program.reflectEntryOk_def_ok hentry hf hd
  have hs := (prepareCanonical_support h).2.2.1 f d hd
  exact Program.reflectBodyOut?_safe_of_resolved_any hc hi hd hs hq hdict
    (Program.def_names_length_of_original hc hi hd)
    (prepareCanonical_reflectInputs (U := U) (f := f) (d := d) h hentry) hok

/-- 正規名の入口の系（閉じた経路と開いた経路の両方）: 本体の写しの場合は、引数の表について安全で、結果の型の位置に
ある。 -/
theorem prepareCanonical_reflectBodyOut?_typed_any {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hid : CheckPreparation.prepare pr.input pr.materials.program = ⟨pr.input, pr.materials.program⟩)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (pr.materials.program.reflectBodyEnv pr.input.formation U f)
          (pr.materials.program.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out :=
  (fun _ => prepareCanonical_reflectBodyOut?_typed_resolved_any h hentry hf hc hi hd hq) hid

/-- 正規名の入口の系: 本体の写しの場合は、引数の表について安全で、結果の型の位置にある。 -/
theorem prepareCanonical_reflectBodyOut?_typed {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hid : CheckPreparation.prepare pr.input pr.materials.program = ⟨pr.input, pr.materials.program⟩)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (pr.materials.program.reflectBodyEnv pr.input.formation U f)
          (pr.materials.program.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out :=
  (fun _ _ => prepareCanonical_reflectBodyOut?_typed_any h hentry hf hid hc hi hd hq) hk hb

/-- 正規名の入口の写しの結果の系（閉じた経路と開いた経路の両方）: 本体の写しの結果は、結果の型の位置について
`ReflectOut.SafeAt` を満たす。 -/
theorem prepareCanonical_reflectBodyOut?_safe_any {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hid : CheckPreparation.prepare pr.input pr.materials.program = ⟨pr.input, pr.materials.program⟩)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
        out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  (fun _ => prepareCanonical_reflectBodyOut?_safe_resolved_any h hentry hf hc hi hd hq) hid

/-- 正規名の入口の写しの結果の系: 本体の写しの結果は、結果の型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem prepareCanonical_reflectBodyOut?_safe {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hid : CheckPreparation.prepare pr.input pr.materials.program = ⟨pr.input, pr.materials.program⟩)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
        out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  (fun _ _ => prepareCanonical_reflectBodyOut?_safe_any h hentry hf hid hc hi hd hq) hk hb

/-- 正規名の入口の系（準備の後も定義が同じ関数、閉じた経路と開いた経路の両方）: 型付けと同じ準備が恒等なことの代わりに、
準備の後のプログラムでも `f` の定義が `d` であれば（`hp`）、本体の写しの場合は、引数の表について安全で、結果の型の位置に
ある。 -/
theorem prepareCanonical_reflectBodyOut?_typed_prepared_any {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hp : (CheckPreparation.prepare pr.input pr.materials.program).program.defs f = some d)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
      ∃ o, d.body.reflectCases? (pr.materials.program.reflectBodyEnv pr.input.formation U f)
          (pr.materials.program.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out :=
  (fun _ => prepareCanonical_reflectBodyOut?_typed_resolved_any h hentry hf hc hi hd hq) hp

/-- 正規名の入口の写しの結果の系（準備の後も定義が同じ関数、閉じた経路と開いた経路の両方）: 本体の写しの結果は、結果の
型の位置について `ReflectOut.SafeAt` を満たす。 -/
theorem prepareCanonical_reflectBodyOut?_safe_prepared_any {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {pr : Prepared} {U : ReflectUniverse} {f : Release.FunName} {i : Nat} {d : Release.Refinement.Surface.Def}
    (h : prepareCanonical input b s operators = .ok pr)
    (hentry : pr.materials.program.reflectEntryOk pr.input = true) (hf : f ∈ pr.materials.program.reflectNames)
    (hc : CheckTables.checkProgram pr.input pr.materials.program = .ok ())
    (hi : pr.input.defs.idxOf? f = some i) (hd : pr.materials.program.defs f = some d)
    (hp : (CheckPreparation.prepare pr.input pr.materials.program).program.defs f = some d)
    (hq : pr.input.formation.Sound pr.input.D.core) :
    ∃ g, pr.materials.program.reflectGuideFor? pr.input f = some g ∧
      ∀ out, pr.materials.program.reflectBodyOut? pr.input.formation U f d g = some out →
        out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  (fun _ => prepareCanonical_reflectBodyOut?_safe_resolved_any h hentry hf hc hi hd hq) hp

end Benitoite.Exchange.CheckInput
