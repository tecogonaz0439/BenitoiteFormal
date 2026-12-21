import Benitoite.Release.Refinement.StandardModelPureRows
import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse

/-! # 合成表の演算子の行と構造の等号

演算子の母集団は、%で始まる組込みの行から %Map.replaceValues・%eq・%ne を除いた107行（算術25・
順序48・演算子の表34）と、全構造値の %eq/%ne の2行に精密な別名110行と、幅を広げる整数の変換の精密な別名6行（名前は%で始まらない）を加えた、計225行である。各行の証拠は、既存の任意のP/Bの応答の補題を
合成表の同じlookupと同じBuiltinArgsへ当てて得る。%eq/%neは全型の一つの署名（Equalityの制約を持つ
一つの型パラメータ）に統一した行であり、不適格な構造の比較は誤り `InternalComparison` を返す。 -/
namespace Benitoite.Release.Refinement.StandardModel
noncomputable section
open Benitoite.Interval StandardScalar

/-- 整数の各幅の加減乗算と符号反転の行。 -/
theorem PureRow.arithmetic {P : Program} {B : Builtins} [RowLookup B] (row : Primitive) (k : IntKind) (api : StandardArithmeticResponse.API)
    (available : StandardArithmeticResponse.API.available k api)
    (hname : row.name = StandardArithmeticResponse.API.name k api)
    (hsig : row.signatureWith B.sat = StandardArithmeticResponse.API.signature k api)
    (hprovider : row.provider.delta = integerDelta)
    (hrow : row.readsKeys = false := by decide) :
    PureRowOn P B row.name :=
  PureRow.of_response (hrow := hrow) row hname hsig (fun ts es rs ws => by rw [hprovider])
    (fun _ _ _ _ _ _ _ args => by
      obtain ⟨_, _, _, out, delta, typed, adequate, nonexit, _⟩ :=
        StandardArithmeticResponse.response_math k api available args
      exact ⟨out, delta, typed, adequate, nonexit⟩)

private theorem order_delta (kind : StandardOrderResponse.Kind) (op : Comparison)
    (ordered : StandardOrderResponse.Ordered op) (ts es rs ws) :
    (StandardOrderResponse.table signatureBase).delta (StandardOrderResponse.name kind op) ts es rs ws =
      kind.delta (StandardOrderResponse.name kind op) ts es rs ws := by
  cases kind <;> rcases ordered with rfl | rfl | rfl | rfl
  all_goals simp [StandardOrderResponse.table, StandardOrderResponse.name, StandardOrderResponse.Kind.module,
    StandardOrderResponse.Kind.delta]

/-- 十二の型の四つの順序の比較の行。 -/
theorem PureRow.order {P : Program} {B : Builtins} [RowLookup B] (row : Primitive) (kind : StandardOrderResponse.Kind) (op : Comparison)
    (ordered : StandardOrderResponse.Ordered op)
    (hname : row.name = StandardOrderResponse.name kind op)
    (hsig : row.signatureWith B.sat = StandardOrderResponse.signature kind)
    (hprovider : row.provider.delta = (StandardOrderResponse.table signatureBase).delta)
    (hrow : row.readsKeys = false := by decide) :
    PureRowOn P B row.name :=
  PureRow.of_response (hrow := hrow) row hname hsig (delta := kind.delta)
    (fun ts es rs ws => by rw [hprovider]; exact order_delta kind op ordered ts es rs ws)
    (fun _ _ _ _ _ _ _ args => by
      obtain ⟨out, delta, typed, adequate, nonexit, _⟩ :=
        StandardOrderResponse.response_math kind op ordered (fun _ => none) args
      exact ⟨out, delta, typed, adequate, nonexit⟩)

/-- 全構造値の等号と不等号の行。署名は全型の一つで、型引数にEqualityの制約を持つ。 -/
theorem PureRow.structural {P : Program} {B : Builtins} [RowLookup B] (row : Primitive) (equal : Bool)
    (hname : row.name = if equal then "%eq" else "%ne")
    (hsig : row.signatureWith B.sat = StandardEqualityResponse.fullSignature B.sat)
    (hprovider : row.provider.delta = StandardStructuralEqualityResponse.delta)
    (hrow : row.readsKeys = false := by decide) :
    PureRowOn P B row.name :=
  PureRow.of_response (hrow := hrow) row hname hsig (fun ts es rs ws => by rw [hprovider])
    (fun _ _ _ _ _ _ _ args => by
      obtain ⟨_, _, _, _, _, out, delta, typed, adequate, nonexit⟩ :=
        StandardStructuralEqualityResponse.response equal args
      exact ⟨out, delta, typed, adequate, nonexit⟩)

/-- 精密な別名の全応答を、同じ完成表の行へ接続する。 -/
theorem PureRow.operatorPrecision {P : Program} {B : Builtins} [RowLookup B] (row : Primitive)
    (entry : StandardOperatorPrecision.Entry)
    (hname : row.name = entry.name) (hsig : row.signatureWith B.sat = entry.signature)
    (hprovider : row.provider.delta = (StandardOperatorPrecision.table signatureBase).delta)
    (hrow : row.readsKeys = false := by decide) : PureRowOn P B row.name :=
  PureRow.of_response (hrow := hrow) row hname hsig (delta := entry.delta)
    (fun ts es rs ws => by
      rw [hprovider]
      simp only [StandardOperatorPrecision.table,StandardOperatorPrecision.dispatch_name,Option.bind_some])
    (fun _ _ _ _ _ _ _ args => StandardOperatorPrecision.response entry args)

/-- スカラーの等号と不等号の精密な別名の全応答を、同じ完成表の行へ接続する。 -/
theorem PureRow.equalityPrecision {P : Program} {B : Builtins} [RowLookup B] (row : Primitive)
    (entry : StandardEqualityPrecision.Entry)
    (hname : row.name = entry.name) (hsig : row.signatureWith B.sat = entry.signature)
    (hprovider : row.provider.delta = (StandardEqualityPrecision.table signatureBase).delta)
    (hrow : row.readsKeys = false := by decide) : PureRowOn P B row.name :=
  PureRow.of_response (hrow := hrow) row hname hsig (delta := entry.delta)
    (fun ts es rs ws => by
      rw [hprovider]
      simp only [StandardEqualityPrecision.table,StandardEqualityPrecision.dispatch_name,Option.bind_some])
    (fun _ _ _ _ _ _ _ args => StandardEqualityPrecision.response entry args)

/-- 整数の商と余りの精密な別名の全応答を、同じ完成表の行へ接続する。 -/
theorem PureRow.divModPrecision {P : Program} {B : Builtins} [RowLookup B] (row : Primitive)
    (entry : StandardDivModPrecision.Entry)
    (hname : row.name = entry.name) (hsig : row.signatureWith B.sat = entry.signature)
    (hprovider : row.provider.delta = (StandardDivModPrecision.table signatureBase).delta)
    (hrow : row.readsKeys = false := by decide) : PureRowOn P B row.name :=
  PureRow.of_response (hrow := hrow) row hname hsig (delta := entry.delta)
    (fun ts es rs ws => by
      rw [hprovider]
      simp only [StandardDivModPrecision.table,StandardDivModPrecision.dispatch_name,Option.bind_some])
    (fun _ _ _ _ _ _ _ args => StandardDivModPrecision.response entry args)

/-- 演算子の行：%で始まる組込みの行のうち、%Map.replaceValues以外の219行（従来107演算子と %eq/%ne、精密な別名110行）と、幅を広げる整数の変換の精密な別名6行。 -/
def Primitive.operator : Primitive → Bool
  | .p001 | .p002 | .p003 | .p004 | .p005 | .p006 | .p007 | .p008 | .p009 | .p010 | .p011 | .p012 | .p013 | .p014 | .p015 | .p016 | .p017 | .p018 | .p019 | .p020 | .p021 | .p022 | .p023 | .p024 | .p025 | .p026 | .p027 | .p028 | .p029 | .p030 | .p031 | .p032 | .p033 | .p034 | .p035 | .p036 | .p037 | .p038 | .p039 | .p040 | .p041 | .p042 | .p043 | .p044 | .p045 | .p046 | .p047 | .p048 | .p049 | .p050 | .p051 | .p052 | .p053 | .p054 | .p055 | .p056 | .p057 | .p058 | .p059 | .p060 | .p061 | .p062 | .p063 | .p064 | .p065 | .p066 | .p067 | .p068 | .p069 | .p070 | .p071 | .p072 | .p073 | .p074 | .p075 | .p077 | .p078 | .p079 | .p080 | .p081 | .p082 | .p083 | .p084 | .p085 | .p086 | .p087 | .p088 | .p089 | .p090 | .p091 | .p092 | .p093 | .p094 | .p095 | .p096 | .p097 | .p098 | .p099 | .p100 | .p101 | .p102 | .p103 | .p104 | .p105 | .p106 | .p107 | .p108 | .p109 | .p110 => true
  | .p393 | .p394 | .p395 | .p396 | .p397 | .p398 | .p399 | .p400 | .p401 | .p402 | .p403 | .p404 | .p405 | .p406 | .p407 | .p408 | .p409 | .p410 | .p411 | .p412 | .p413 | .p414 | .p415 | .p416 | .p417 | .p418 | .p419 | .p420 | .p421 | .p422 | .p423 | .p424 | .p425 | .p426 | .p427 | .p428 | .p429 | .p430 | .p431 | .p432 | .p433 | .p434 | .p435 | .p436 | .p437 | .p438 | .p439 | .p440 | .p441 | .p442 | .p443 | .p444 | .p445 | .p446 | .p447 | .p448 | .p449 | .p450 | .p451 | .p452 | .p453 | .p454 | .p455 | .p456 | .p457 | .p458 => true
  | .p462 | .p463 | .p464 | .p465 | .p466 | .p467 | .p468 | .p469 | .p470 | .p471 | .p472 | .p473 | .p474 | .p475 | .p476 | .p477 | .p478 | .p479 | .p480 | .p481 | .p482 | .p483 | .p484 | .p485 | .p486 | .p487 | .p488 | .p489 | .p490 | .p491 => true
  | .p492 => true
  | .p493 => true
  | .p494 => true
  | .p495 => true
  | .p496 => true
  | .p497 => true
  | .p498 => true
  | .p499 => true
  | .p500 => true
  | .p501 => true
  | .p502 => true
  | .p503 => true
  | .p504 => true
  | .p505 => true
  | .p509 => true
  | .p510 => true
  | .p511 => true
  | .p512 => true
  | .p513 => true
  | .p514 => true
  | _ => false

/-- 従来の演算子107行と構造の等号2行、精密な別名116行の全BuiltinArgsは、合成表の同じlookupで型付きの非exitの応答を
持つ。演算子の表の最初の十六行は `first_sixteen` の接続を読む。 -/
theorem operator_rows_of {P : Program} {B : Builtins} [RowLookup B] (row : Primitive)
    (operator : row.operator = true) : PureRowOn P B row.name := by
  cases row
  case p393 => exact PureRow.operatorPrecision .p393 (.order .integer8 .lt) rfl rfl rfl
  case p394 => exact PureRow.operatorPrecision .p394 (.order .integer8 .le) rfl rfl rfl
  case p395 => exact PureRow.operatorPrecision .p395 (.order .integer8 .gt) rfl rfl rfl
  case p396 => exact PureRow.operatorPrecision .p396 (.order .integer8 .ge) rfl rfl rfl
  case p397 => exact PureRow.operatorPrecision .p397 (.order .integer16 .lt) rfl rfl rfl
  case p398 => exact PureRow.operatorPrecision .p398 (.order .integer16 .le) rfl rfl rfl
  case p399 => exact PureRow.operatorPrecision .p399 (.order .integer16 .gt) rfl rfl rfl
  case p400 => exact PureRow.operatorPrecision .p400 (.order .integer16 .ge) rfl rfl rfl
  case p401 => exact PureRow.operatorPrecision .p401 (.order .integer32 .lt) rfl rfl rfl
  case p402 => exact PureRow.operatorPrecision .p402 (.order .integer32 .le) rfl rfl rfl
  case p403 => exact PureRow.operatorPrecision .p403 (.order .integer32 .gt) rfl rfl rfl
  case p404 => exact PureRow.operatorPrecision .p404 (.order .integer32 .ge) rfl rfl rfl
  case p405 => exact PureRow.operatorPrecision .p405 (.order .integer64 .lt) rfl rfl rfl
  case p406 => exact PureRow.operatorPrecision .p406 (.order .integer64 .le) rfl rfl rfl
  case p407 => exact PureRow.operatorPrecision .p407 (.order .integer64 .gt) rfl rfl rfl
  case p408 => exact PureRow.operatorPrecision .p408 (.order .integer64 .ge) rfl rfl rfl
  case p409 => exact PureRow.operatorPrecision .p409 (.order .unsignedInteger16 .lt) rfl rfl rfl
  case p410 => exact PureRow.operatorPrecision .p410 (.order .unsignedInteger16 .le) rfl rfl rfl
  case p411 => exact PureRow.operatorPrecision .p411 (.order .unsignedInteger16 .gt) rfl rfl rfl
  case p412 => exact PureRow.operatorPrecision .p412 (.order .unsignedInteger16 .ge) rfl rfl rfl
  case p413 => exact PureRow.operatorPrecision .p413 (.order .unsignedInteger32 .lt) rfl rfl rfl
  case p414 => exact PureRow.operatorPrecision .p414 (.order .unsignedInteger32 .le) rfl rfl rfl
  case p415 => exact PureRow.operatorPrecision .p415 (.order .unsignedInteger32 .gt) rfl rfl rfl
  case p416 => exact PureRow.operatorPrecision .p416 (.order .unsignedInteger32 .ge) rfl rfl rfl
  case p417 => exact PureRow.operatorPrecision .p417 (.order .unsignedInteger64 .lt) rfl rfl rfl
  case p418 => exact PureRow.operatorPrecision .p418 (.order .unsignedInteger64 .le) rfl rfl rfl
  case p419 => exact PureRow.operatorPrecision .p419 (.order .unsignedInteger64 .gt) rfl rfl rfl
  case p420 => exact PureRow.operatorPrecision .p420 (.order .unsignedInteger64 .ge) rfl rfl rfl
  case p421 => exact PureRow.operatorPrecision .p421 (.order .byte .lt) rfl rfl rfl
  case p422 => exact PureRow.operatorPrecision .p422 (.order .byte .le) rfl rfl rfl
  case p423 => exact PureRow.operatorPrecision .p423 (.order .byte .gt) rfl rfl rfl
  case p424 => exact PureRow.operatorPrecision .p424 (.order .byte .ge) rfl rfl rfl
  case p425 => exact PureRow.operatorPrecision .p425 (.order .character .lt) rfl rfl rfl
  case p426 => exact PureRow.operatorPrecision .p426 (.order .character .le) rfl rfl rfl
  case p427 => exact PureRow.operatorPrecision .p427 (.order .character .gt) rfl rfl rfl
  case p428 => exact PureRow.operatorPrecision .p428 (.order .character .ge) rfl rfl rfl
  case p429 => exact PureRow.operatorPrecision .p429 (.order .float32 .lt) rfl rfl rfl
  case p430 => exact PureRow.operatorPrecision .p430 (.order .float32 .le) rfl rfl rfl
  case p431 => exact PureRow.operatorPrecision .p431 (.order .float32 .gt) rfl rfl rfl
  case p432 => exact PureRow.operatorPrecision .p432 (.order .float32 .ge) rfl rfl rfl
  case p433 => exact PureRow.operatorPrecision .p433 (.order .float64 .lt) rfl rfl rfl
  case p434 => exact PureRow.operatorPrecision .p434 (.order .float64 .le) rfl rfl rfl
  case p435 => exact PureRow.operatorPrecision .p435 (.order .float64 .gt) rfl rfl rfl
  case p436 => exact PureRow.operatorPrecision .p436 (.order .float64 .ge) rfl rfl rfl
  case p437 => exact PureRow.operatorPrecision .p437 (.order .decimal .lt) rfl rfl rfl
  case p438 => exact PureRow.operatorPrecision .p438 (.order .decimal .le) rfl rfl rfl
  case p439 => exact PureRow.operatorPrecision .p439 (.order .decimal .gt) rfl rfl rfl
  case p440 => exact PureRow.operatorPrecision .p440 (.order .decimal .ge) rfl rfl rfl
  case p441 => exact PureRow.operatorPrecision .p441 (.add .integer8) rfl rfl rfl
  case p442 => exact PureRow.operatorPrecision .p442 (.subtract .integer8) rfl rfl rfl
  case p443 => exact PureRow.operatorPrecision .p443 (.add .integer16) rfl rfl rfl
  case p444 => exact PureRow.operatorPrecision .p444 (.subtract .integer16) rfl rfl rfl
  case p445 => exact PureRow.operatorPrecision .p445 (.add .integer32) rfl rfl rfl
  case p446 => exact PureRow.operatorPrecision .p446 (.subtract .integer32) rfl rfl rfl
  case p447 => exact PureRow.operatorPrecision .p447 (.add .integer64) rfl rfl rfl
  case p448 => exact PureRow.operatorPrecision .p448 (.subtract .integer64) rfl rfl rfl
  case p449 => exact PureRow.operatorPrecision .p449 (.add .unsignedInteger16) rfl rfl rfl
  case p450 => exact PureRow.operatorPrecision .p450 (.subtract .unsignedInteger16) rfl rfl rfl
  case p451 => exact PureRow.operatorPrecision .p451 (.add .unsignedInteger32) rfl rfl rfl
  case p452 => exact PureRow.operatorPrecision .p452 (.subtract .unsignedInteger32) rfl rfl rfl
  case p453 => exact PureRow.operatorPrecision .p453 (.add .unsignedInteger64) rfl rfl rfl
  case p454 => exact PureRow.operatorPrecision .p454 (.subtract .unsignedInteger64) rfl rfl rfl
  case p455 => exact PureRow.operatorPrecision .p455 (.negate .integer8) rfl rfl rfl
  case p456 => exact PureRow.operatorPrecision .p456 (.negate .integer16) rfl rfl rfl
  case p457 => exact PureRow.operatorPrecision .p457 (.negate .integer32) rfl rfl rfl
  case p458 => exact PureRow.operatorPrecision .p458 (.negate .integer64) rfl rfl rfl
  case p509 => exact PureRow.operatorPrecision .p509 (.widen .byte) rfl rfl rfl
  case p510 => exact PureRow.operatorPrecision .p510 (.widen .integer8) rfl rfl rfl
  case p511 => exact PureRow.operatorPrecision .p511 (.widen .integer16) rfl rfl rfl
  case p512 => exact PureRow.operatorPrecision .p512 (.widen .integer32) rfl rfl rfl
  case p513 => exact PureRow.operatorPrecision .p513 (.widen .unsignedInteger16) rfl rfl rfl
  case p514 => exact PureRow.operatorPrecision .p514 (.widen .unsignedInteger32) rfl rfl rfl
  case p462 => exact PureRow.equalityPrecision .p462 ⟨.ordered .integer8,true⟩ rfl rfl rfl
  case p463 => exact PureRow.equalityPrecision .p463 ⟨.ordered .integer8,false⟩ rfl rfl rfl
  case p464 => exact PureRow.equalityPrecision .p464 ⟨.ordered .integer16,true⟩ rfl rfl rfl
  case p465 => exact PureRow.equalityPrecision .p465 ⟨.ordered .integer16,false⟩ rfl rfl rfl
  case p466 => exact PureRow.equalityPrecision .p466 ⟨.ordered .integer32,true⟩ rfl rfl rfl
  case p467 => exact PureRow.equalityPrecision .p467 ⟨.ordered .integer32,false⟩ rfl rfl rfl
  case p468 => exact PureRow.equalityPrecision .p468 ⟨.ordered .integer64,true⟩ rfl rfl rfl
  case p469 => exact PureRow.equalityPrecision .p469 ⟨.ordered .integer64,false⟩ rfl rfl rfl
  case p470 => exact PureRow.equalityPrecision .p470 ⟨.ordered .unsignedInteger16,true⟩ rfl rfl rfl
  case p471 => exact PureRow.equalityPrecision .p471 ⟨.ordered .unsignedInteger16,false⟩ rfl rfl rfl
  case p472 => exact PureRow.equalityPrecision .p472 ⟨.ordered .unsignedInteger32,true⟩ rfl rfl rfl
  case p473 => exact PureRow.equalityPrecision .p473 ⟨.ordered .unsignedInteger32,false⟩ rfl rfl rfl
  case p474 => exact PureRow.equalityPrecision .p474 ⟨.ordered .unsignedInteger64,true⟩ rfl rfl rfl
  case p475 => exact PureRow.equalityPrecision .p475 ⟨.ordered .unsignedInteger64,false⟩ rfl rfl rfl
  case p476 => exact PureRow.equalityPrecision .p476 ⟨.ordered .byte,true⟩ rfl rfl rfl
  case p477 => exact PureRow.equalityPrecision .p477 ⟨.ordered .byte,false⟩ rfl rfl rfl
  case p478 => exact PureRow.equalityPrecision .p478 ⟨.ordered .character,true⟩ rfl rfl rfl
  case p479 => exact PureRow.equalityPrecision .p479 ⟨.ordered .character,false⟩ rfl rfl rfl
  case p480 => exact PureRow.equalityPrecision .p480 ⟨.ordered .float32,true⟩ rfl rfl rfl
  case p481 => exact PureRow.equalityPrecision .p481 ⟨.ordered .float32,false⟩ rfl rfl rfl
  case p482 => exact PureRow.equalityPrecision .p482 ⟨.ordered .float64,true⟩ rfl rfl rfl
  case p483 => exact PureRow.equalityPrecision .p483 ⟨.ordered .float64,false⟩ rfl rfl rfl
  case p484 => exact PureRow.equalityPrecision .p484 ⟨.ordered .decimal,true⟩ rfl rfl rfl
  case p485 => exact PureRow.equalityPrecision .p485 ⟨.ordered .decimal,false⟩ rfl rfl rfl
  case p486 => exact PureRow.equalityPrecision .p486 ⟨.boolean,true⟩ rfl rfl rfl
  case p487 => exact PureRow.equalityPrecision .p487 ⟨.boolean,false⟩ rfl rfl rfl
  case p488 => exact PureRow.equalityPrecision .p488 ⟨.string,true⟩ rfl rfl rfl
  case p489 => exact PureRow.equalityPrecision .p489 ⟨.string,false⟩ rfl rfl rfl
  case p490 => exact PureRow.equalityPrecision .p490 ⟨.unit,true⟩ rfl rfl rfl
  case p491 => exact PureRow.equalityPrecision .p491 ⟨.unit,false⟩ rfl rfl rfl
  case p492 => exact PureRow.divModPrecision .p492 (.integer .integer8 false) rfl rfl rfl
  case p493 => exact PureRow.divModPrecision .p493 (.integer .integer8 true) rfl rfl rfl
  case p494 => exact PureRow.divModPrecision .p494 (.integer .integer16 false) rfl rfl rfl
  case p495 => exact PureRow.divModPrecision .p495 (.integer .integer16 true) rfl rfl rfl
  case p496 => exact PureRow.divModPrecision .p496 (.integer .integer32 false) rfl rfl rfl
  case p497 => exact PureRow.divModPrecision .p497 (.integer .integer32 true) rfl rfl rfl
  case p498 => exact PureRow.divModPrecision .p498 (.integer .integer64 false) rfl rfl rfl
  case p499 => exact PureRow.divModPrecision .p499 (.integer .integer64 true) rfl rfl rfl
  case p500 => exact PureRow.divModPrecision .p500 (.integer .unsignedInteger16 false) rfl rfl rfl
  case p501 => exact PureRow.divModPrecision .p501 (.integer .unsignedInteger16 true) rfl rfl rfl
  case p502 => exact PureRow.divModPrecision .p502 (.integer .unsignedInteger32 false) rfl rfl rfl
  case p503 => exact PureRow.divModPrecision .p503 (.integer .unsignedInteger32 true) rfl rfl rfl
  case p504 => exact PureRow.divModPrecision .p504 (.integer .unsignedInteger64 false) rfl rfl rfl
  case p505 => exact PureRow.divModPrecision .p505 (.integer .unsignedInteger64 true) rfl rfl rfl
  case p001 => exact PureRow.order .p001 .byte .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p002 => exact PureRow.order .p002 .byte .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p003 => exact PureRow.order .p003 .byte .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p004 => exact PureRow.order .p004 .byte .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p005 => exact PureRow.order .p005 .character .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p006 => exact PureRow.order .p006 .character .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p007 => exact PureRow.order .p007 .character .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p008 => exact PureRow.order .p008 .character .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p009 => exact PureRow.operator .p009 (.decimal .add) rfl rfl rfl
  case p010 => exact PureRow.operator .p010 (.decimal .divide) rfl rfl rfl
  case p011 => exact PureRow.order .p011 .decimal .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p012 => exact PureRow.order .p012 .decimal .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p013 => exact PureRow.order .p013 .decimal .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p014 => exact PureRow.order .p014 .decimal .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p015 => exact PureRow.operator .p015 (.decimal .multiply) rfl rfl rfl
  case p016 => exact PureRow.operator .p016 (.decimal .negate) rfl rfl rfl
  case p017 => exact PureRow.operator .p017 (.decimal .subtract) rfl rfl rfl
  case p018 => exact first_sixteen_of (.floating false .add) (by rw [first_sixteen_entries]; simp)
  case p019 => exact PureRow.operator .p019 (.floating false .divide) rfl rfl rfl
  case p020 => exact PureRow.order .p020 .float64 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p021 => exact PureRow.order .p021 .float64 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p022 => exact PureRow.order .p022 .float64 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p023 => exact PureRow.order .p023 .float64 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p024 => exact PureRow.operator .p024 (.floating false .multiply) rfl rfl rfl
  case p025 => exact PureRow.operator .p025 (.floating false .negate) rfl rfl rfl
  case p026 => exact first_sixteen_of (.floating false .subtract) (by rw [first_sixteen_entries]; simp)
  case p027 => exact PureRow.operator .p027 (.floating true .add) rfl rfl rfl
  case p028 => exact PureRow.operator .p028 (.floating true .divide) rfl rfl rfl
  case p029 => exact PureRow.order .p029 .float32 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p030 => exact PureRow.order .p030 .float32 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p031 => exact PureRow.order .p031 .float32 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p032 => exact PureRow.order .p032 .float32 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p033 => exact PureRow.operator .p033 (.floating true .multiply) rfl rfl rfl
  case p034 => exact PureRow.operator .p034 (.floating true .negate) rfl rfl rfl
  case p035 => exact PureRow.operator .p035 (.floating true .subtract) rfl rfl rfl
  case p036 => exact PureRow.arithmetic .p036 .integer64 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p037 => exact first_sixteen_of (.integer .integer64 false) (by rw [first_sixteen_entries]; simp)
  case p038 => exact PureRow.order .p038 .integer64 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p039 => exact PureRow.order .p039 .integer64 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p040 => exact PureRow.order .p040 .integer64 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p041 => exact PureRow.order .p041 .integer64 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p042 => exact first_sixteen_of (.integer .integer64 true) (by rw [first_sixteen_entries]; simp)
  case p043 => exact PureRow.arithmetic .p043 .integer64 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p044 => exact PureRow.arithmetic .p044 .integer64 .negate (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p045 => exact PureRow.arithmetic .p045 .integer64 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p046 => exact PureRow.arithmetic .p046 .integer16 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p047 => exact first_sixteen_of (.integer .integer16 false) (by rw [first_sixteen_entries]; simp)
  case p048 => exact PureRow.order .p048 .integer16 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p049 => exact PureRow.order .p049 .integer16 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p050 => exact PureRow.order .p050 .integer16 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p051 => exact PureRow.order .p051 .integer16 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p052 => exact first_sixteen_of (.integer .integer16 true) (by rw [first_sixteen_entries]; simp)
  case p053 => exact PureRow.arithmetic .p053 .integer16 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p054 => exact PureRow.arithmetic .p054 .integer16 .negate (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p055 => exact PureRow.arithmetic .p055 .integer16 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p056 => exact PureRow.arithmetic .p056 .integer32 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p057 => exact first_sixteen_of (.integer .integer32 false) (by rw [first_sixteen_entries]; simp)
  case p058 => exact PureRow.order .p058 .integer32 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p059 => exact PureRow.order .p059 .integer32 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p060 => exact PureRow.order .p060 .integer32 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p061 => exact PureRow.order .p061 .integer32 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p062 => exact first_sixteen_of (.integer .integer32 true) (by rw [first_sixteen_entries]; simp)
  case p063 => exact PureRow.arithmetic .p063 .integer32 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p064 => exact PureRow.arithmetic .p064 .integer32 .negate (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p065 => exact PureRow.arithmetic .p065 .integer32 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p066 => exact PureRow.arithmetic .p066 .integer8 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p067 => exact first_sixteen_of (.integer .integer8 false) (by rw [first_sixteen_entries]; simp)
  case p068 => exact PureRow.order .p068 .integer8 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p069 => exact PureRow.order .p069 .integer8 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p070 => exact PureRow.order .p070 .integer8 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p071 => exact PureRow.order .p071 .integer8 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p072 => exact first_sixteen_of (.integer .integer8 true) (by rw [first_sixteen_entries]; simp)
  case p073 => exact PureRow.arithmetic .p073 .integer8 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p074 => exact PureRow.arithmetic .p074 .integer8 .negate (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p075 => exact PureRow.arithmetic .p075 .integer8 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p077 => exact PureRow.operator .p077 (.string .add) rfl rfl rfl
  case p078 => exact PureRow.operator .p078 (.string .greater) rfl rfl rfl
  case p079 => exact PureRow.operator .p079 (.string .greaterOrEqual) rfl rfl rfl
  case p080 => exact PureRow.operator .p080 (.string .less) rfl rfl rfl
  case p081 => exact PureRow.operator .p081 (.string .lessOrEqual) rfl rfl rfl
  case p082 => exact PureRow.arithmetic .p082 .unsignedInteger16 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p083 => exact first_sixteen_of (.integer .unsignedInteger16 false) (by rw [first_sixteen_entries]; simp)
  case p084 => exact PureRow.order .p084 .unsignedInteger16 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p085 => exact PureRow.order .p085 .unsignedInteger16 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p086 => exact PureRow.order .p086 .unsignedInteger16 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p087 => exact PureRow.order .p087 .unsignedInteger16 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p088 => exact first_sixteen_of (.integer .unsignedInteger16 true) (by rw [first_sixteen_entries]; simp)
  case p089 => exact PureRow.arithmetic .p089 .unsignedInteger16 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p090 => exact PureRow.arithmetic .p090 .unsignedInteger16 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p091 => exact PureRow.arithmetic .p091 .unsignedInteger32 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p092 => exact first_sixteen_of (.integer .unsignedInteger32 false) (by rw [first_sixteen_entries]; simp)
  case p093 => exact PureRow.order .p093 .unsignedInteger32 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p094 => exact PureRow.order .p094 .unsignedInteger32 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p095 => exact PureRow.order .p095 .unsignedInteger32 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p096 => exact PureRow.order .p096 .unsignedInteger32 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p097 => exact first_sixteen_of (.integer .unsignedInteger32 true) (by rw [first_sixteen_entries]; simp)
  case p098 => exact PureRow.arithmetic .p098 .unsignedInteger32 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p099 => exact PureRow.arithmetic .p099 .unsignedInteger32 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p100 => exact PureRow.arithmetic .p100 .unsignedInteger64 .add (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p101 => exact first_sixteen_of (.integer .unsignedInteger64 false) (by rw [first_sixteen_entries]; simp)
  case p102 => exact PureRow.order .p102 .unsignedInteger64 .gt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p103 => exact PureRow.order .p103 .unsignedInteger64 .ge (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p104 => exact PureRow.order .p104 .unsignedInteger64 .lt (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p105 => exact PureRow.order .p105 .unsignedInteger64 .le (by unfold StandardOrderResponse.Ordered; decide) rfl rfl rfl
  case p106 => exact first_sixteen_of (.integer .unsignedInteger64 true) (by rw [first_sixteen_entries]; simp)
  case p107 => exact PureRow.arithmetic .p107 .unsignedInteger64 .multiply (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p108 => exact PureRow.arithmetic .p108 .unsignedInteger64 .subtract (by unfold StandardArithmeticResponse.API.available; decide) rfl rfl rfl
  case p109 => exact PureRow.structural .p109 true rfl rfl rfl
  case p110 => exact PureRow.structural .p110 false rfl rfl rfl
  all_goals cases operator

theorem operator_rows (P : Program) (row : Primitive) (operator : row.operator = true) :
    PureRow P row.name :=
  operator_rows_of row operator

/-- 全構造値の %eq と、Integerの順序の比較 %Integer.less の行。 -/
example (P : Program) : PureRow P "%eq" ∧ PureRow P "%Integer.less" :=
  ⟨operator_rows P .p109 rfl, operator_rows P .p040 rfl⟩

end
end Benitoite.Release.Refinement.StandardModel
