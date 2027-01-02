import Benitoite.Release.Refinement.StandardModelApplicationExamples
import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse

namespace Benitoite.Release.Refinement.StandardOperatorPrecision
noncomputable section

def Entry.row : Entry → StandardModel.Primitive
  | .order .integer8 .lt => .p393
  | .order .integer8 .le => .p394
  | .order .integer8 .gt => .p395
  | .order .integer8 .ge => .p396
  | .order .integer16 .lt => .p397
  | .order .integer16 .le => .p398
  | .order .integer16 .gt => .p399
  | .order .integer16 .ge => .p400
  | .order .integer32 .lt => .p401
  | .order .integer32 .le => .p402
  | .order .integer32 .gt => .p403
  | .order .integer32 .ge => .p404
  | .order .integer64 .lt => .p405
  | .order .integer64 .le => .p406
  | .order .integer64 .gt => .p407
  | .order .integer64 .ge => .p408
  | .order .unsignedInteger16 .lt => .p409
  | .order .unsignedInteger16 .le => .p410
  | .order .unsignedInteger16 .gt => .p411
  | .order .unsignedInteger16 .ge => .p412
  | .order .unsignedInteger32 .lt => .p413
  | .order .unsignedInteger32 .le => .p414
  | .order .unsignedInteger32 .gt => .p415
  | .order .unsignedInteger32 .ge => .p416
  | .order .unsignedInteger64 .lt => .p417
  | .order .unsignedInteger64 .le => .p418
  | .order .unsignedInteger64 .gt => .p419
  | .order .unsignedInteger64 .ge => .p420
  | .order .byte .lt => .p421
  | .order .byte .le => .p422
  | .order .byte .gt => .p423
  | .order .byte .ge => .p424
  | .order .character .lt => .p425
  | .order .character .le => .p426
  | .order .character .gt => .p427
  | .order .character .ge => .p428
  | .order .float32 .lt => .p429
  | .order .float32 .le => .p430
  | .order .float32 .gt => .p431
  | .order .float32 .ge => .p432
  | .order .float64 .lt => .p433
  | .order .float64 .le => .p434
  | .order .float64 .gt => .p435
  | .order .float64 .ge => .p436
  | .order .decimal .lt => .p437
  | .order .decimal .le => .p438
  | .order .decimal .gt => .p439
  | .order .decimal .ge => .p440
  | .add .integer8 => .p441
  | .subtract .integer8 => .p442
  | .add .integer16 => .p443
  | .subtract .integer16 => .p444
  | .add .integer32 => .p445
  | .subtract .integer32 => .p446
  | .add .integer64 => .p447
  | .subtract .integer64 => .p448
  | .add .unsignedInteger16 => .p449
  | .subtract .unsignedInteger16 => .p450
  | .add .unsignedInteger32 => .p451
  | .subtract .unsignedInteger32 => .p452
  | .add .unsignedInteger64 => .p453
  | .subtract .unsignedInteger64 => .p454
  | .negate .integer8 => .p455
  | .negate .integer16 => .p456
  | .negate .integer32 => .p457
  | .negate .integer64 => .p458
  | .widen .byte => .p509
  | .widen .integer8 => .p510
  | .widen .integer16 => .p511
  | .widen .integer32 => .p512
  | .widen .unsignedInteger16 => .p513
  | .widen .unsignedInteger32 => .p514

theorem row_name (entry : Entry) : entry.row.name = entry.name := by
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op <;> rfl)
    | (rename_i k; cases k <;> rfl)

theorem row_signature (entry : Entry) : entry.row.signature = entry.signature := by
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op <;> rfl)
    | (rename_i k; cases k <;> rfl)

theorem row_signatureWith (entry : Entry) (sat) : entry.row.signatureWith sat = entry.signature := by
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op <;> rfl)
    | (rename_i k; cases k <;> rfl)

theorem row_provider (entry : Entry) : entry.row.provider = table StandardModel.signatureBase := by
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op <;> rfl)
    | (rename_i k; cases k <;> rfl)

theorem row_readsKeys (entry : Entry) : entry.row.readsKeys = false := by
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op <;> rfl)
    | (rename_i k; cases k <;> rfl)

theorem model_lookup (P : Program) (entry : Entry) :
    (StandardModel.builtins P).sig entry.name = some entry.signature := by
  rw [← row_name entry,← row_signature entry]
  exact StandardModel.row_lookup P entry.row

theorem model_delta (P : Program) (entry : Entry) :
    (StandardModel.builtins P).delta entry.name = entry.delta entry.name := by
  rw [← row_name entry,StandardModel.RowLookup.delta entry.row (row_readsKeys entry),row_provider,row_name]
  funext ts es rs ws
  simp only [table,dispatch_name,Option.bind_some]

theorem complete_lookup {L : StandardModel.NameLists} (hL : L.WF) {P : Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) (entry : Entry) :
    (StandardModel.complete L T A).sig entry.name = some entry.signature := by
  have member : entry.row.name ∈ L.composed := hL.composedAll entry.row.name (by
    simp [StandardModel.baseBuiltins,StandardModel.signature,StandardModel.primitive_lookup])
  rw [← row_name entry]
  change (if entry.row.name ∈ L.composed then T.base.sig entry.row.name else if entry.row.name ∈ L.assumed then A.sig entry.row.name else none) = _
  rw [ite_eq_left member]
  change (StandardModel.primitive entry.row.name).map (StandardModel.Primitive.signatureWith T.base.sat) = _
  rw [StandardModel.primitive_lookup,Option.map_some,row_signatureWith]

/-- 仮定側で上書きできない精密名の、完成した表の同じ実δ。 -/
theorem complete_delta {L : StandardModel.NameLists} (hL : L.WF) {P : Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) (entry : Entry) :
    (StandardModel.complete L T A).delta entry.name = entry.delta entry.name := by
  rw [← row_name entry,StandardModel.complete_delta hL T A,
    StandardModel.Primitive.deltaWith_of_not_readsKeys (row_readsKeys entry),row_provider,row_name]
  funext ts es rs ws
  simp only [table,dispatch_name,Option.bind_some]

/-- 精密な行を含む完成表は、追加の公理や応答の仮定を持たず既存のCoreAssumptionsを満たす。 -/
theorem complete_core (externals : List (ExternalKey × ExternalDecl)) :
    Builtins.CoreAssumptions (StandardModel.program externals)
      (StandardModel.complete StandardModel.nameLists (StandardModel.dataTable externals) StandardModel.ApplicationExamples.noAssumptions) :=
  (StandardModel.completion_core _ externals StandardModel.nameLists_wf _ _ _
    (StandardModel.Includes.refl externals) rfl
    (StandardModel.ApplicationExamples.noAssumptions_completion StandardModel.nameLists_wf _)).1

end
end Benitoite.Release.Refinement.StandardOperatorPrecision
