import Benitoite.Release.Refinement.RefinementObservation
import Benitoite.Release.Refinement.ClosedDecidable
import Benitoite.Release.Refinement.ProofContract
import Benitoite.Release.Refinement.TypedMeaning
import Benitoite.Release.Refinement.Surface.CheckFormation
import Benitoite.Exchange.RefinedJson

/-! 構成値の欄の全域解釈と、部分観測の境界を確かめる。 -/
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface.CheckFormation

private def boundsAndPositive (i : Nat) : List Pred :=
  [.le (.integer (-9223372036854775808)) (.var i),
   .le (.var i) (.integer 9223372036854775807),
   .lt (.integer 0) (.var i)]

private def premises : List Pred :=
  boundsAndPositive 0 ++ [.eq (.var 0) (.var 2)] ++
  boundsAndPositive 1 ++ [.eq (.var 1) (.var 3)] ++
  boundsAndPositive 2 ++ boundsAndPositive 3

private def reference (i : Nat) : FieldRef := ⟨"R", "R", i, .integer⟩
private def projection (i : Nat) : Term :=
  .field (reference i) (.dataValue "R" [some (.var 1), some (.var 0)])

private def goal (a b : Term) : Pred :=
  .and (.lt (.integer 0) a) (.and (.lt (.integer 0) b) .truth)

private def original := goal (projection 0) (projection 1)
private def scalar := goal (.var 1) (.var 0)
private def selected : Term := .add (.var 4) (.integer 1)
private def substitution : ObservationEnv := fun _ => some selected
private def model : ObservationEnvModel := fun _ => none

-- 欄の関係を付けた候補。元の置換の反例では、前提だけが真になった。
private theorem premisesTrue :
    (premises.map (predBind substitution)).all (Pred.interpret SymbolModel.empty model) = true := by decide

private theorem originalTrue : (predBind substitution original).interpret SymbolModel.empty model = true := by decide
private theorem scalarTrue : (predBind substitution scalar).interpret SymbolModel.empty model = true := by decide
private theorem projectionPartialNone :
    (termBind substitution (projection 0)).observe model = none := by rfl

-- 構成子の値の欄の射影は、その欄の項の解釈を読む。欄の結果の sort と合う観測はそのまま返し、
-- 合わない観測と、項の解釈が none の場合は、結果の sort の既定値にする。
private theorem selectedProjection (η : ObservationEnvModel) :
    (projection 0).interpret SymbolModel.empty η =
      match η 1 with
      | some x => if x.sort = (reference 0).result then some x
          else some (Observation.default (reference 0).result)
      | none => some (Observation.default (reference 0).result) :=
  Term.interpret_constructed_field_eq (ι := SymbolModel.empty) (r := reference 0) (c := "R")
    (xs := [some (.var 1), some (.var 0)]) (a := .var 1) rfl rfl

private theorem selectedNoneStillNone (η : ObservationEnvModel) (h : η 1 = none) :
    (projection 0).interpret SymbolModel.empty η = some (.integer 0) := by
  rw [selectedProjection, h]
  rfl

private theorem selectedIntegerKept (η : ObservationEnvModel) (n : Int) (h : η 1 = some (.integer n)) :
    (projection 0).interpret SymbolModel.empty η = η 1 :=
  Term.interpret_constructed_field (r := reference 0) (c := "R")
    (xs := [some (.var 1), some (.var 0)]) (a := .var 1) rfl rfl h rfl

private theorem selectedWrongSortDefault (η : ObservationEnvModel) (h : η 1 = some (.string "x")) :
    (projection 0).interpret SymbolModel.empty η = some (.integer 0) := by
  rw [selectedProjection, h]
  rfl

private def record : Term := .dataValue "R" [some selected, some selected]
private def innerField : Term :=
  .field ⟨"Outer", "Outer", 0, .data⟩ (.dataValue "Outer" [some record])
-- 解釈は受け手の射影の鎖を構成子の値まで辿って欄を読む。鎖の途中の欄の結果の sort が
-- 読んだ値の sort と合わないときは、内側を読まず既定値になる。証明書の側の射影の簡約は、
-- 欄を読む受け手の中を簡約しない（下の `nested` の照合）。
private def wrongSortInner : Term :=
  .field ⟨"Outer", "Outer", 0, .integer⟩ (.dataValue "Outer" [some record])
private theorem nestedReceiverWarning :
    integerAs SymbolModel.empty model (.field (reference 0) innerField) = 1 ∧
      integerAs SymbolModel.empty model (.field (reference 0) wrongSortInner) = 0 ∧
      integerAs SymbolModel.empty model (.field (reference 0) record) = 1 := by decide

private def recordImage : ObservationEnv := fun _ => some record
private def recordModel : ObservationEnvModel := fun _ => record.observe model

private theorem bridgeImages :
    ∀ i, ∃ u, recordImage i = some u ∧ u.observe model = recordModel i := by
  intro i
  exact ⟨record, rfl, rfl⟩

-- 像の一致だけでは、任意の項の全域解釈は移送できない。スロットの部分観測は移送できる。
private theorem openBridgeCounterexample :
    (termBind recordImage (.field (reference 0) (.var 0))).interpret SymbolModel.empty model = some (.integer 1) ∧
    (Term.field (reference 0) (.var 0)).interpret SymbolModel.empty recordModel = some (.integer 0) ∧
    observeSlots model (bindSlots recordImage [some (.var 0)]) =
      observeSlots recordModel [some (.var 0)] := by
  exact ⟨rfl, rfl, rfl⟩

-- 旧補題の前提（値の項が閉じていること）を満たす述語は、型付きの新しい前提を満たさない。
-- 欄の sort を確かめずに読むと（`projectFieldRaw`）、Integer と宣言した欄から String の値を読み、
-- 開いた側の比較が真になる。今の解釈は欄の sort を確かめて既定値を読むので、両辺とも偽で一致する。
-- 述語は型付きの前提（sort の整合）で断られる。
private def η : ObservationEnvModel := fun _ => none
private def v : Val := .con "R" [] [.const (.string "x")]
private def t : Term := .dataValue "R" [some (.string "x")]
private def p : Pred :=
  .compare .string .eq (.field ⟨"R", "R", 0, .integer⟩ (.var 0)) (.string "x")

private theorem closedBridgeCounterexample :
    v.toTerm? = some t ∧ t.Closed ∧
      (t.interpret SymbolModel.empty η).map (Observation.projectFieldRaw ⟨"R", "R", 0, .integer⟩) = some (.string "x") ∧
      (p.open t).interpret SymbolModel.empty η = false ∧
      p.interpret SymbolModel.empty (selfModel η v) = false ∧
      ¬ p.Sorted [] (some (.data "R" [])) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, by decide⟩
  simp [t, Term.Closed, termWF, Term.VarsIn, varsInSlots, varsInSlot]

private def declaration (a : Ty := .base .integer) (b : Ty := .base .integer) : Program :=
  { defs := fun _ => none
    cons := fun c => if c = "R" ∨ c = "S" then some ⟨"R", 0, [a, b]⟩ else none
    ops := fun _ => none
    effects := fun _ => none
    classes := fun _ => none
    impls := fun _ => none }

private def formation : Input := ⟨[], fun d => if d = "R" then ["R", "S"] else [], []⟩
private def ints : Ctx := [some (.base .integer), some (.base .integer)]
private def allowed (P : Program := declaration) (Γ : Ctx := ints) : Term → Bool :=
  projectionCheck formation P Γ

private def positive (u : Term) : Pred := .lt (.integer 0) u
private def field (r : FieldRef) (xs : List (Option Term)) : Term := .field r (.dataValue "R" xs)
private def slots : List (Option Term) := [some (.var 1), some (.var 0)]

private def replay (approve : Term → Bool) (premises : List Pred) (conclusion : Pred) : Bool :=
  let proof := (Certificate.use 0).prepareProjection approve premises conclusion
  (checkAccounted 1 [.work .input .node] (Pred.ofConjuncts premises) conclusion proof).isProved

#guard replay allowed [positive (.var 1)] (positive (projection 0))
#guard !(replay allowed [positive (.var 1)] (positive (projection 1)))
#guard !(replay allowed [positive (.var 1)] (positive (field ⟨"R", "S", 0, .integer⟩ slots)))
#guard !(replay allowed [positive (.var 1)] (positive (field ⟨"S", "R", 0, .integer⟩ slots)))
#guard !(replay allowed [positive (.var 1)] (positive (field ⟨"R", "R", 0, .string⟩ slots)))
#guard !(replay (allowed (declaration (.base .string))) [positive (.var 1)] (positive (projection 0)))
#guard !(replay (allowed declaration [some (.base .integer), some (.base .string)])
  [positive (.var 1)] (positive (projection 0)))
#guard !(replay allowed [positive (.var 1)] (positive (projection 2)))
#guard !(replay allowed [positive (.var 1)] (positive (field (reference 0) [none, some (.var 0)])))
#guard !(replay allowed [positive (.var 1)] (positive (field (reference 0) [some (.var 1)])))
#guard !(replay allowed [] (positive (projection 0)))

private def nested : Pred := positive (.field (reference 0) innerField)
#guard predEq (IntegerProjection.predicate allowed nested) nested

private def measureTypes : List (Measure × Ty) :=
  [(.stringCharacters, .base .string), (.stringBytes, .base .string),
   (.bytesLength, .bytes), (.mapSize, .map (.base .integer) (.base .integer)),
   (.setSize, .set (.base .integer)), (.characterCode, .base .character),
   (.listLength, .list (.base .integer))]

private def measuredProjectionChecks (m : Measure) (a : Ty) : Bool :=
  let Γ : Ctx := [some a, some a]
  let allow := certificateProjectionCheck formation (declaration a a) Γ
  let bound := fun t => positive (.measure m t)
  let left := bound (.var 1)
  let right := bound (.var 0)
  let r : FieldRef := ⟨"R", "R", 0, m.input⟩
  let first := bound (field r slots)
  let second := bound (field { r with position := 1 } slots)
  let unchanged := fun approve p =>
    predEq (IntegerProjection.predicate approve p) p && !(replay approve [left] p)
  replay allow [left] first && replay allow [first] left &&
    replay allow [right] second && !(replay allow [left] second) &&
    unchanged (certificateProjectionCheck formation (declaration (.base .integer) a) Γ) first &&
    unchanged (certificateProjectionCheck formation (declaration a a) [some a, some (.base .integer)]) first &&
    unchanged allow (bound (field { r with result := .integer } slots)) &&
    unchanged allow (bound (field { r with constructor := "S" } slots)) &&
    unchanged allow (bound (field { r with owner := "S" } slots)) &&
    unchanged allow (bound (field { r with position := 2 } slots)) &&
    unchanged allow (bound (field r [none, some (.var 0)])) &&
    unchanged allow (bound (field r [some (.var 1)])) &&
    unchanged allow (bound (.field r (.var 1)))

-- 比較の再生には宣言・構成子・欄の位置が必要である。別の有効な位置は別の前提で再生する。
#guard measureTypes.all fun (m, a) => measuredProjectionChecks m a

-- 宣言は List の欄を許可するが、別の入力 sort の測度まで簡約できるわけではない。
#eval show IO Unit from do
  let a : Ty := .list (.base .integer)
  let allow := certificateProjectionCheck formation (declaration a a) [some a, some a]
  let listField := field ⟨"R", "R", 0, .list⟩ slots
  unless allow listField do throw (IO.userError "the list field must be approved")
  let original := positive (.measure .stringCharacters listField)
  unless predEq (IntegerProjection.predicate allow original) original do
    throw (IO.userError "a string measure simplified an approved list field")

private def absentMeasureChecks (m : Measure) : Bool :=
  let r : FieldRef := ⟨"R", "R", 0, m.input⟩
  let original : Term := .measure m (field r [some (.var 1), none])
  let selected : Term := .measure m (.var 1)
  let check := fun ν : ObservationEnv =>
    let x := termBind ν original
    let y := termBind ν selected
    (x.observe model).isNone && (y.observe model).isNone &&
      integerAs SymbolModel.empty model x == 0 && integerAs SymbolModel.empty model y == 0
  check (fun _ => none) && check (fun i => some (.var i))

-- 置換像の欠落と、像はあるが観測できない場合は、部分観測を成功にしない。
#guard measureTypes.all fun (m, _) => absentMeasureChecks m

private def observesMeasure (m : Measure) (a : Term) (n : Int) : Bool :=
  let r : FieldRef := ⟨"R", "R", 0, m.input⟩
  match (Term.measure m (field r [some a, none])).observe model with
  | some (.integer value) => value == n
  | _ => false

-- 正常に観測できる空の値、および同じ文字列を読む二つの測度を区別する。
#guard observesMeasure .stringCharacters (.string "") 0 &&
  observesMeasure .stringCharacters (.string "é") 1 && observesMeasure .stringBytes (.string "é") 2 &&
  observesMeasure .bytesLength (.bytesValue []) 0 && observesMeasure .listLength (.listValue []) 0 &&
  observesMeasure .mapSize (.mapValue [] []) 0 && observesMeasure .setSize (.setValue []) 0 &&
  observesMeasure .characterCode (.character '\x00') 0

-- 入力から宣言を照合した証拠を設定する形は、交換の証明書の形式に含まれない。
#guard !(Lean.fromJson? (α := Certificate) (Lean.Json.mkObj [("projected", Lean.Json.null)])).isOk

#guard
  let premise := positive (.var 1)
  let conclusion := positive (projection 0)
  let proof := (Certificate.use 0).prepareProjection allowed [premise] conclusion
  match checkAccounted 0 [.work .input .node] premise conclusion proof with
  | .stopped .stepsExhausted => true
  | _ => false

-- このファイルで証明した定理は Benitoite の全定数の走査には含まれない。
#print axioms premisesTrue
#print axioms originalTrue
#print axioms scalarTrue
#print axioms projectionPartialNone
#print axioms selectedProjection
#print axioms selectedNoneStillNone
#print axioms selectedIntegerKept
#print axioms selectedWrongSortDefault
#print axioms nestedReceiverWarning
#print axioms bridgeImages
#print axioms openBridgeCounterexample
#print axioms closedBridgeCounterexample
