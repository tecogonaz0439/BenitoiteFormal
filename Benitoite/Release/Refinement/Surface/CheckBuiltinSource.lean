import Benitoite.Release.Refinement.StandardModelCoreRows
import Benitoite.Release.Refinement.Surface.PredicateProjectionTable
import Benitoite.Release.Refinement.Surface.OpenSurface

/-! # 検査器が使う組込みの表の構成元 -/
namespace Benitoite.Release.Refinement.Surface.Check

/-- 開いた範囲の判定と、同じ表での全具体化の許容の証明。入力の信頼条件ではなく構成時に検証する証拠である。 -/
structure RangeAdmission (table : Builtins) where
  check : PrimName → List RangeIx → Bool
  sound : ∀ {ks b s xs}, RangeArguments ks xs s.rkinds → check b xs = true →
    OpenSurface.RangesAdmit table ks b s xs
  /-- 表の制約の照合は宣言の要約から作ったものである。要約による照合は範囲の具体化で同値なので、開いた範囲を含む
  型引数の制約の照合と関数の許容を、一度の照合から全ての具体化へ写せる（`PredicateRangeLeaves.satisfies_of_check`）。 -/
  sat : ∃ S, table.sat = ModelConstraints.sat S
  /-- 表の組込みの署名の許容は範囲の具体化で保たれる。開いた範囲を含む型引数の組込みの許容を、一度の照合から
  全ての具体化へ写せる（`PredicateRangeLeaves.primitive_of_instR`）。 -/
  primitive : ∀ {b s}, table.sig b = some s → ∀ (C : List TParam) (ts : List Ty) (rs : List RangeExpr),
    s.admits C ts → s.admits C (ts.map (Ty.instR rs))

/-- 組込みの表の構成元。標準表と、判定の内部行を加えた標準表は、その宣言データから構成した表を、構成の等号とともに
持つ。名前解決した内部行は、元の構成元の表へ重ねる。 -/
inductive BuiltinSource where
  | custom (table : Builtins)
  | checkedCustom (table : Builtins) (ranges : RangeAdmission table)
  | standard (program : Refinement.Program) (table : Builtins := StandardModel.builtins program)
      (built : table = StandardModel.builtins program := by rfl)
  | unrestrictedRanges (table : Builtins)
  | predicates {program : Refinement.Program} (data : StandardModel.DataTable program)
      (rows : PredicateProjection.Table.Rows)
      (table : Builtins := PredicateProjection.Table.builtins data rows)
      (built : table = PredicateProjection.Table.builtins data rows := by rfl)
  | resolved (base : BuiltinSource) (rows : PredicateProjection.Table.Rows)

/-- 公開の表の全欄を保ち、名前解決した内部行の署名と純粋な応答だけを加える。 -/
def predicateOverlay (base : Builtins) (rows : PredicateProjection.Table.Rows) : Builtins :=
  { base with
    sig := fun name => match rows.lookup name with
      | some row => some row.signature
      | none => base.sig name
    delta := fun name ts es rs vs => match rows.lookup name with
      | some row => row.delta ts es rs vs
      | none => base.delta name ts es rs vs }

def BuiltinSource.builtins : BuiltinSource → Builtins
  | .custom B | .checkedCustom B _ => B
  | .standard _ B _ => B
  | .resolved base rows => predicateOverlay base.builtins rows
  | .predicates _ _ B _ => B
  | .unrestrictedRanges B => { B with admitsR := fun _ _ => True }

end Benitoite.Release.Refinement.Surface.Check
