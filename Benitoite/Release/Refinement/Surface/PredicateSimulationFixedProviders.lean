import Benitoite.Release.Refinement.Surface.PredicateSimulationFixedResponses
import Benitoite.Release.Refinement.Surface.PredicateSimulationListArguments
import Benitoite.Release.Refinement.Surface.PredicateSimulationScalarProviders
import Benitoite.Release.Refinement.Surface.PredicateSimulationPureProviders
import Benitoite.Release.Refinement.Surface.PredicateSimulationNumericProviders
import Benitoite.Release.Refinement.Surface.PredicateSimulationOperatorProviders
import Benitoite.Release.Refinement.Surface.PredicateSimulationDecimalProviders
import Benitoite.Release.Refinement.Surface.PredicateSimulationBytesProviders
import Benitoite.Release.Refinement.Surface.PredicateSimulationOperatorPrecision
import Benitoite.Release.Refinement.StandardPatternResponse

/-! # 標準台帳の純粋応答と禁止名不在 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

/-- 精密な長さの行でも、同じ列長から応答の対応と整数応答の禁止名不在を得る。 -/
private theorem refined_length_response {P B Ψ source rows keys ts es rs xs ys r e}
    (typed : BuiltinArgs P B Ψ "List.length" StandardListLengthResponse.signature ts es rs ys r e)
    (related : Values source rows xs ys) :
    OptionalOutcomeRel source rows
      ((StandardListLengthResponse.table StandardModel.signatureBase).delta "List.length" ts es rs xs)
      ((StandardListLengthResponse.table StandardModel.signatureBase).delta "List.length" ts es rs ys) ∧
      OptionalOutcomeAvoid keys
        ((StandardListLengthResponse.table StandardModel.signatureBase).delta "List.length" ts es rs xs) := by
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp typed.admissible.typeCount
  have effects : es = [] := List.length_eq_zero_iff.mp typed.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp typed.ranges.1
  subst es; subst rs
  have ann := typed.signature.types a (by simp)
  have normal := (typed.types a (by simp)).2
  have arguments := typed.arguments
  rw [StandardListLengthResponse.instantiated ann.wf,normal] at arguments
  cases arguments with | param _ first rest =>
    obtain ⟨ys,_,rfl,_,_⟩ := first.canonical_list rfl
    cases rest
    cases related with | cons head rest =>
      cases rest
      cases head with | list children =>
        exact ⟨list_length_delta children a,list_length_noMint a⟩

/-- 文字数の等号を持つ精密な行でも、引数は文字の定数の列なので、対応する両入力は等しい。 -/
private theorem fromCharacters_inputs_equal {P B Ψ source rows ts es rs xs ys r e}
    (typed : BuiltinArgs P B Ψ "String.fromCharacters" StandardStringOrdinaryResponse.FromCharacters.signature
      ts es rs ys r e)
    (related : Values source rows xs ys) : xs = ys := by
  have types : ts = [] := List.length_eq_zero_iff.mp typed.admissible.typeCount
  have effects : es = [] := List.length_eq_zero_iff.mp typed.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp typed.ranges.1
  subst ts; subst es; subst rs
  have arguments := typed.arguments
  rw [StandardStringOrdinaryResponse.FromCharacters.instantiated] at arguments
  cases arguments with | param _ first rest =>
    cases rest
    cases related with | cons head tail =>
      cases tail
      rw [constant_input_equal (.list (.base .character)) first head]

/-- 精密な行の provider は通常のStringの δ を共有し、同じ入力に同じ応答を返す。 -/
private theorem fromCharacters_provider_delta {P B Ψ source rows ts es rs xs ys r e}
    (typed : BuiltinArgs P B Ψ "String.fromCharacters" StandardStringOrdinaryResponse.FromCharacters.signature
      ts es rs ys r e)
    (related : Values source rows xs ys) :
    OptionalOutcomeRel source rows
      ((StandardStringOrdinaryResponse.FromCharacters.table StandardModel.signatureBase).delta
        "String.fromCharacters" ts es rs xs)
      ((StandardStringOrdinaryResponse.FromCharacters.table StandardModel.signatureBase).delta
        "String.fromCharacters" ts es rs ys) := by
  rw [fromCharacters_inputs_equal typed related]
  exact .refl _

/-- 精密な行の provider の δ は通常のStringの δ であり、禁止名を作らない。 -/
private theorem fromCharacters_noMint {keys ts es rs values} : OptionalOutcomeAvoid keys
    ((StandardStringOrdinaryResponse.FromCharacters.table StandardModel.signatureBase).delta
      "String.fromCharacters" ts es rs values) := by
  change OptionalOutcomeAvoid keys ((StandardStringOrdinaryResponse.table StandardModel.signatureBase).delta
    "String.fromCharacters" ts es rs values)
  exact string_table_noMint

/-- 精密な Bytes・String の長さの行の引数は文字列・Bytes・byte の列の定数なので、対応する両入力は等しい。 -/
private theorem bytesPrecise_inputs_equal {P B Ψ source rows ts es rs xs ys r e} (api : StandardBytesResponse.API)
    (typed : BuiltinArgs P B Ψ api.name (StandardBytesPreciseResponse.signature api) ts es rs ys r e)
    (related : Values source rows xs ys) : xs = ys := by
  have types : ts = [] := List.length_eq_zero_iff.mp typed.admissible.typeCount
  have effects : es = [] := List.length_eq_zero_iff.mp typed.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp typed.ranges.1
  subst ts; subst es; subst rs
  have shape : ConstantInputType (StandardBytesPreciseResponse.input api) := by
    cases api
    all_goals first | exact .base _ | exact .bytes | exact .list (.base _)
  have arguments := typed.arguments
  rw [StandardBytesPreciseResponse.instantiated] at arguments
  cases arguments with | param _ first rest =>
    cases rest
    cases related with | cons head tail =>
      cases tail
      rw [constant_input_equal shape first head]

private theorem bytes_map_noMint {keys} (found : Option (List Nat)) :
    OptionalOutcomeAvoid keys (found.map fun ns => Outcome.val (.bytesV ns)) := by
  cases found with
  | none => trivial
  | some ns => intro name member; cases member

/-- 精密な行の provider の δ は通常の Bytes・String の長さの δ であり、禁止名を作らない。 -/
private theorem bytesPrecise_noMint {keys name ts es rs values} : OptionalOutcomeAvoid keys
    ((StandardBytesPreciseResponse.table StandardModel.signatureBase).delta name ts es rs values) := by
  change OptionalOutcomeAvoid keys (if name = "Bytes.fromList" ∨ name = "Bytes.toList" then
    StandardBytesResponse.bytesListDelta name ts es rs values
    else StandardCollections.lengthDelta name ts es rs values)
  split
  · unfold StandardBytesResponse.bytesListDelta
    split
    · exact bytes_map_noMint _
    · split
      · exact ValueAvoid.list (fun v hv => by
          simp only [List.mem_map] at hv
          obtain ⟨n,_,rfl⟩ := hv
          exact ValueAvoid.constant _ _)
      · trivial
    · trivial
  · unfold StandardCollections.lengthDelta
    split
    · split
      all_goals first
        | exact count_noMint _
        | exact ValueAvoid.constant _ _
        | trivial
        | (split <;> first | exact count_noMint _ | trivial)
    · trivial

/-- 空判定・前置き・連結・反転の精密な行でも、δ は通常の行と同じなので、同じ実引数から応答の対応と
禁止名不在を得る。精密な署名から得るのは引数の形だけであり、結果の篩は使わない。 -/
private theorem refined_list_relation_response {P B Ψ source rows keys ts es rs xs ys r e}
    (api : StandardListLengthRelations.API)
    (typed : BuiltinArgs P B Ψ api.name api.signature ts es rs ys r e)
    (related : Values source rows xs ys) (avoid : ValuesAvoid keys xs) :
    OptionalOutcomeRel source rows
      ((StandardListLengthRelations.table StandardModel.signatureBase).delta api.name ts es rs xs)
      ((StandardListLengthRelations.table StandardModel.signatureBase).delta api.name ts es rs ys) ∧
      OptionalOutcomeAvoid keys
        ((StandardListLengthRelations.table StandardModel.signatureBase).delta api.name ts es rs xs) := by
  cases api
  all_goals
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp typed.admissible.typeCount
    have effects : es = [] := List.length_eq_zero_iff.mp typed.admissible.rowCount
    have ranges : rs = [] := List.length_eq_zero_iff.mp typed.ranges.1
    subst es; subst rs
    have ann := typed.signature.types a (by simp)
    have normal := (typed.types a (by simp)).2
    have arguments := typed.arguments
    simp only [StandardListLengthRelations.API.signature] at arguments
  case isEmpty | reverse =>
    first
    | rw [StandardListLengthRelations.isEmpty_tel ann.wf,normal] at arguments
    | rw [StandardListLengthRelations.reverse_tel ann.wf,normal] at arguments
    cases arguments with | param _ first rest =>
      obtain ⟨ys,_,rfl,_,_⟩ := first.canonical_list rfl
      cases rest
      cases related with | cons head rest =>
        cases rest
        cases head with | list children =>
          have sourceAvoid := (ValuesAvoid.cons.mp avoid).1.list_inv
          first
          | exact ⟨list_empty_delta children a,list_empty_noMint a⟩
          | exact ⟨list_reverse_delta children a,list_reverse_noMint sourceAvoid a⟩
  case prepend =>
    rw [StandardListLengthRelations.prepend_tel ann.wf,normal] at arguments
    cases arguments with | param _ first rest =>
      obtain ⟨ys,_,rfl,_,_⟩ := first.canonical_list rfl
      cases rest with | param _ second rest =>
        cases rest
        cases related with | cons head rest => cases rest with | cons element rest =>
          cases rest
          cases head with | list children =>
            exact ⟨list_insert_delta children element false a,
              list_insert_noMint (ValuesAvoid.cons.mp avoid).1.list_inv
                (ValuesAvoid.cons.mp (ValuesAvoid.cons.mp avoid).2).1 false a⟩
  case concatenate =>
    rw [StandardListLengthRelations.concatenate_tel ann.wf,normal] at arguments
    cases arguments with | param _ first rest =>
      obtain ⟨ys,_,rfl,_,_⟩ := first.canonical_list rfl
      cases rest with | param _ second rest =>
        obtain ⟨zs,_,rfl,_,_⟩ := second.canonical_list rfl
        cases rest
        cases related with | cons head rest => cases rest with | cons second rest =>
          cases rest
          cases head with | list left => cases second with | list right =>
            exact ⟨list_concatenate_delta left right a,
              list_concatenate_noMint (ValuesAvoid.cons.mp avoid).1.list_inv
                (ValuesAvoid.cons.mp (ValuesAvoid.cons.mp avoid).2).1.list_inv a⟩

/-- 固定台帳の実行先だけが型付くとき、対応する実引数から応答の対応と元の禁止名不在を得る。 -/
private theorem divMod_fixed_rows {P B Ψ source rows keys ts es rs xs ys a e}
    [environment : StandardModel.RowEnv P B]
    (row : StandardModel.Primitive)
    (typed : BuiltinArgs P B Ψ row.name (row.signatureWith B.sat) ts es rs ys a e)
    (related : Values source rows xs ys) (avoid : ValuesAvoid keys xs)
    (resultTyped : ∀ out, row.deltaWith ((environment.keys.declarations.flatMap StandardKeyTyping.DataDecl.entries).map Prod.fst)
      row.name ts es rs ys = some out → Outcome.Typed P B Ψ out a)
    (hrow : row = .p492 ∨ row = .p493 ∨ row = .p494 ∨ row = .p495 ∨ row = .p496 ∨ row = .p497 ∨ row = .p498 ∨ row = .p499 ∨ row = .p500 ∨ row = .p501 ∨ row = .p502 ∨ row = .p503 ∨ row = .p504 ∨ row = .p505) :
    let constructors := (environment.keys.declarations.flatMap StandardKeyTyping.DataDecl.entries).map Prod.fst
    OptionalOutcomeRel source rows (row.deltaWith constructors row.name ts es rs xs)
      (row.deltaWith constructors row.name ts es rs ys) ∧
      OptionalOutcomeAvoid keys (row.deltaWith constructors row.name ts es rs xs) := by
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer8 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer8 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer8 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer8 true) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer16 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer16 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer16 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer16 true) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer32 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer32 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer32 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer32 true) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer64 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer64 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .integer64 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .integer64 true) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .unsignedInteger16 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .unsignedInteger16 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .unsignedInteger16 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .unsignedInteger16 true) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .unsignedInteger32 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .unsignedInteger32 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .unsignedInteger32 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .unsignedInteger32 true) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .unsignedInteger64 false) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .unsignedInteger64 false) typed (resultTyped out response))
  · exact fixed_inputs_response _ (divMod_precision_inputs_equal (.integer .unsignedInteger64 true) typed related)
      (fun out response => divMod_precision_reply_noMint (.integer .unsignedInteger64 true) typed (resultTyped out response))

private theorem pattern_inputs_equal {P B Ψ source rows ts es rs xs ys a e}
    (entry : StandardPatternResponse.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ys a e)
    (related : Values source rows xs ys) : xs = ys := by
  cases entry
  · obtain ⟨_,_,_,_,text,lt,rfl,htext,_,_,_,_,_⟩ :=
      StandardPatternResponse.isPattern_arguments typed
    cases related with
    | cons head tail =>
      cases tail
      rw [constant_input_equal (.base .string) htext head]
  · obtain ⟨_,_,_,_,text,pattern,lt,rt,rfl,htext,hpattern,_,_,_,_,_,_,_,_⟩ :=
      StandardPatternResponse.matches_arguments typed
    cases related with
    | cons head tail =>
      cases tail with
      | cons second tail =>
        cases tail
        rw [constant_input_equal (.base .string) htext head,
          constant_input_equal (.base .string) hpattern second]
  · obtain ⟨_,_,_,_,text,lt,rfl,htext,_,_,_,_,_⟩ :=
      StandardPatternResponse.inspect_arguments typed
    cases related with
    | cons head tail =>
      cases tail
      rw [constant_input_equal (.base .string) htext head]

private theorem inspectReply_avoid (keys : List PrimName) (s : String) :
    OutcomeAvoid keys (StandardPatternResponse.inspectReply s) := by
  unfold StandardPatternResponse.inspectReply
  cases Regex.inspect s with
  | mk position reason =>
    cases h1 : StandardScalar.integerConvert .integer64 position <;>
      cases h2 : StandardScalar.integerConvert .integer64 reason <;>
      simp [OutcomeAvoid, ValueAvoid, NamesAvoid, PredicateGeneratedNames.valueNames, PredicateGeneratedNames.valuesNames, h1, h2]

private theorem pattern_delta_noMint {keys name ts es rs values} :
    OptionalOutcomeAvoid keys
      ((StandardPatternResponse.table StandardModel.signatureBase).delta name ts es rs values) := by
  change OptionalOutcomeAvoid keys (StandardPatternResponse.delta name ts es rs values)
  unfold StandardPatternResponse.delta
  split <;> simp [OptionalOutcomeAvoid,OutcomeAvoid]
  all_goals exact inspectReply_avoid keys _

private theorem pattern_fixed_rows {P B Ψ source rows keys ts es rs xs ys a e}
    (entry : StandardPatternResponse.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ys a e)
    (related : Values source rows xs ys) :
    OptionalOutcomeRel source rows
      ((StandardPatternResponse.table StandardModel.signatureBase).delta entry.name ts es rs xs)
      ((StandardPatternResponse.table StandardModel.signatureBase).delta entry.name ts es rs ys) ∧
    OptionalOutcomeAvoid keys
      ((StandardPatternResponse.table StandardModel.signatureBase).delta entry.name ts es rs xs) := by
  exact fixed_inputs_response _ (pattern_inputs_equal entry typed related)
    (fun out response => by
      have h := pattern_delta_noMint (keys := keys) (name := entry.name) (ts := ts) (es := es)
        (rs := rs) (values := ys)
      rw [response] at h
      exact h)

theorem fixed_pure_response {P B Ψ source rows keys ts es rs xs ys a e}
    [environment : StandardModel.RowEnv P B] (core : B.CoreAssumptions P)
    (row : StandardModel.Primitive) (pure : (row.signatureWith B.sat).kind = .pure)
    (typed : BuiltinArgs P B Ψ row.name (row.signatureWith B.sat) ts es rs ys a e)
    (related : Values source rows xs ys) (avoid : ValuesAvoid keys xs) :
    let constructors := (environment.keys.declarations.flatMap StandardKeyTyping.DataDecl.entries).map Prod.fst
    OptionalOutcomeRel source rows (row.deltaWith constructors row.name ts es rs xs)
      (row.deltaWith constructors row.name ts es rs ys) ∧
      OptionalOutcomeAvoid keys (row.deltaWith constructors row.name ts es rs xs) := by
  have resultTyped : ∀ out, row.deltaWith ((environment.keys.declarations.flatMap StandardKeyTyping.DataDecl.entries).map Prod.fst)
      row.name ts es rs ys = some out → Outcome.Typed P B Ψ out a := by
    obtain ⟨out,response,_noExit,typedResult,_adequate⟩ :=
      core.delta_typed Ψ row.name (row.signatureWith B.sat) ts es rs ys a e (StandardModel.RowLookup.sig row) pure typed
    rw [StandardModel.RowEnv.keyDelta (P := P) row] at response
    intro result found
    cases Option.some.inj (found.symm.trans response)
    exact typedResult
  cases row with
  | p001 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .byte .gt typed related)
      (fun out response => order_fixed_reply_noMint .byte .gt environment.options environment.valid typed (resultTyped out response))
  | p002 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .byte .ge typed related)
      (fun out response => order_fixed_reply_noMint .byte .ge environment.options environment.valid typed (resultTyped out response))
  | p003 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .byte .lt typed related)
      (fun out response => order_fixed_reply_noMint .byte .lt environment.options environment.valid typed (resultTyped out response))
  | p004 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .byte .le typed related)
      (fun out response => order_fixed_reply_noMint .byte .le environment.options environment.valid typed (resultTyped out response))
  | p005 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .character .gt typed related)
      (fun out response => order_fixed_reply_noMint .character .gt environment.options environment.valid typed (resultTyped out response))
  | p006 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .character .ge typed related)
      (fun out response => order_fixed_reply_noMint .character .ge environment.options environment.valid typed (resultTyped out response))
  | p007 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .character .lt typed related)
      (fun out response => order_fixed_reply_noMint .character .lt environment.options environment.valid typed (resultTyped out response))
  | p008 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .character .le typed related)
      (fun out response => order_fixed_reply_noMint .character .le environment.options environment.valid typed (resultTyped out response))
  | p009 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.decimal .add) typed related)
      (fun out response => operator_reply_noMint (.decimal .add) typed (resultTyped out response))
  | p010 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.decimal .divide) typed related)
      (fun out response => operator_reply_noMint (.decimal .divide) typed (resultTyped out response))
  | p011 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .decimal .gt typed related)
      (fun out response => order_fixed_reply_noMint .decimal .gt environment.options environment.valid typed (resultTyped out response))
  | p012 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .decimal .ge typed related)
      (fun out response => order_fixed_reply_noMint .decimal .ge environment.options environment.valid typed (resultTyped out response))
  | p013 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .decimal .lt typed related)
      (fun out response => order_fixed_reply_noMint .decimal .lt environment.options environment.valid typed (resultTyped out response))
  | p014 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .decimal .le typed related)
      (fun out response => order_fixed_reply_noMint .decimal .le environment.options environment.valid typed (resultTyped out response))
  | p015 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.decimal .multiply) typed related)
      (fun out response => operator_reply_noMint (.decimal .multiply) typed (resultTyped out response))
  | p016 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.decimal .negate) typed related)
      (fun out response => operator_reply_noMint (.decimal .negate) typed (resultTyped out response))
  | p017 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.decimal .subtract) typed related)
      (fun out response => operator_reply_noMint (.decimal .subtract) typed (resultTyped out response))
  | p018 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating false .add) typed related)
      (fun out response => operator_reply_noMint (.floating false .add) typed (resultTyped out response))
  | p019 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating false .divide) typed related)
      (fun out response => operator_reply_noMint (.floating false .divide) typed (resultTyped out response))
  | p020 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float64 .gt typed related)
      (fun out response => order_fixed_reply_noMint .float64 .gt environment.options environment.valid typed (resultTyped out response))
  | p021 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float64 .ge typed related)
      (fun out response => order_fixed_reply_noMint .float64 .ge environment.options environment.valid typed (resultTyped out response))
  | p022 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float64 .lt typed related)
      (fun out response => order_fixed_reply_noMint .float64 .lt environment.options environment.valid typed (resultTyped out response))
  | p023 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float64 .le typed related)
      (fun out response => order_fixed_reply_noMint .float64 .le environment.options environment.valid typed (resultTyped out response))
  | p024 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating false .multiply) typed related)
      (fun out response => operator_reply_noMint (.floating false .multiply) typed (resultTyped out response))
  | p025 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating false .negate) typed related)
      (fun out response => operator_reply_noMint (.floating false .negate) typed (resultTyped out response))
  | p026 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating false .subtract) typed related)
      (fun out response => operator_reply_noMint (.floating false .subtract) typed (resultTyped out response))
  | p027 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating true .add) typed related)
      (fun out response => operator_reply_noMint (.floating true .add) typed (resultTyped out response))
  | p028 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating true .divide) typed related)
      (fun out response => operator_reply_noMint (.floating true .divide) typed (resultTyped out response))
  | p029 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float32 .gt typed related)
      (fun out response => order_fixed_reply_noMint .float32 .gt environment.options environment.valid typed (resultTyped out response))
  | p030 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float32 .ge typed related)
      (fun out response => order_fixed_reply_noMint .float32 .ge environment.options environment.valid typed (resultTyped out response))
  | p031 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float32 .lt typed related)
      (fun out response => order_fixed_reply_noMint .float32 .lt environment.options environment.valid typed (resultTyped out response))
  | p032 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .float32 .le typed related)
      (fun out response => order_fixed_reply_noMint .float32 .le environment.options environment.valid typed (resultTyped out response))
  | p033 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating true .multiply) typed related)
      (fun out response => operator_reply_noMint (.floating true .multiply) typed (resultTyped out response))
  | p034 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating true .negate) typed related)
      (fun out response => operator_reply_noMint (.floating true .negate) typed (resultTyped out response))
  | p035 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.floating true .subtract) typed related)
      (fun out response => operator_reply_noMint (.floating true .subtract) typed (resultTyped out response))
  | p036 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer64 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer64 .add environment.options environment.valid typed (resultTyped out response))
  | p037 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer64 false) typed related)
      (fun out response => operator_reply_noMint (.integer .integer64 false) typed (resultTyped out response))
  | p038 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer64 .gt typed related)
      (fun out response => order_fixed_reply_noMint .integer64 .gt environment.options environment.valid typed (resultTyped out response))
  | p039 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer64 .ge typed related)
      (fun out response => order_fixed_reply_noMint .integer64 .ge environment.options environment.valid typed (resultTyped out response))
  | p040 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer64 .lt typed related)
      (fun out response => order_fixed_reply_noMint .integer64 .lt environment.options environment.valid typed (resultTyped out response))
  | p041 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer64 .le typed related)
      (fun out response => order_fixed_reply_noMint .integer64 .le environment.options environment.valid typed (resultTyped out response))
  | p042 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer64 true) typed related)
      (fun out response => operator_reply_noMint (.integer .integer64 true) typed (resultTyped out response))
  | p043 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer64 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer64 .multiply environment.options environment.valid typed (resultTyped out response))
  | p044 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer64 .negate typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer64 .negate environment.options environment.valid typed (resultTyped out response))
  | p045 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer64 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer64 .subtract environment.options environment.valid typed (resultTyped out response))
  | p046 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer16 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer16 .add environment.options environment.valid typed (resultTyped out response))
  | p047 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer16 false) typed related)
      (fun out response => operator_reply_noMint (.integer .integer16 false) typed (resultTyped out response))
  | p048 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer16 .gt typed related)
      (fun out response => order_fixed_reply_noMint .integer16 .gt environment.options environment.valid typed (resultTyped out response))
  | p049 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer16 .ge typed related)
      (fun out response => order_fixed_reply_noMint .integer16 .ge environment.options environment.valid typed (resultTyped out response))
  | p050 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer16 .lt typed related)
      (fun out response => order_fixed_reply_noMint .integer16 .lt environment.options environment.valid typed (resultTyped out response))
  | p051 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer16 .le typed related)
      (fun out response => order_fixed_reply_noMint .integer16 .le environment.options environment.valid typed (resultTyped out response))
  | p052 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer16 true) typed related)
      (fun out response => operator_reply_noMint (.integer .integer16 true) typed (resultTyped out response))
  | p053 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer16 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer16 .multiply environment.options environment.valid typed (resultTyped out response))
  | p054 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer16 .negate typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer16 .negate environment.options environment.valid typed (resultTyped out response))
  | p055 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer16 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer16 .subtract environment.options environment.valid typed (resultTyped out response))
  | p056 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer32 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer32 .add environment.options environment.valid typed (resultTyped out response))
  | p057 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer32 false) typed related)
      (fun out response => operator_reply_noMint (.integer .integer32 false) typed (resultTyped out response))
  | p058 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer32 .gt typed related)
      (fun out response => order_fixed_reply_noMint .integer32 .gt environment.options environment.valid typed (resultTyped out response))
  | p059 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer32 .ge typed related)
      (fun out response => order_fixed_reply_noMint .integer32 .ge environment.options environment.valid typed (resultTyped out response))
  | p060 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer32 .lt typed related)
      (fun out response => order_fixed_reply_noMint .integer32 .lt environment.options environment.valid typed (resultTyped out response))
  | p061 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer32 .le typed related)
      (fun out response => order_fixed_reply_noMint .integer32 .le environment.options environment.valid typed (resultTyped out response))
  | p062 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer32 true) typed related)
      (fun out response => operator_reply_noMint (.integer .integer32 true) typed (resultTyped out response))
  | p063 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer32 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer32 .multiply environment.options environment.valid typed (resultTyped out response))
  | p064 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer32 .negate typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer32 .negate environment.options environment.valid typed (resultTyped out response))
  | p065 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer32 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer32 .subtract environment.options environment.valid typed (resultTyped out response))
  | p066 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer8 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer8 .add environment.options environment.valid typed (resultTyped out response))
  | p067 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer8 false) typed related)
      (fun out response => operator_reply_noMint (.integer .integer8 false) typed (resultTyped out response))
  | p068 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer8 .gt typed related)
      (fun out response => order_fixed_reply_noMint .integer8 .gt environment.options environment.valid typed (resultTyped out response))
  | p069 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer8 .ge typed related)
      (fun out response => order_fixed_reply_noMint .integer8 .ge environment.options environment.valid typed (resultTyped out response))
  | p070 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer8 .lt typed related)
      (fun out response => order_fixed_reply_noMint .integer8 .lt environment.options environment.valid typed (resultTyped out response))
  | p071 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .integer8 .le typed related)
      (fun out response => order_fixed_reply_noMint .integer8 .le environment.options environment.valid typed (resultTyped out response))
  | p072 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .integer8 true) typed related)
      (fun out response => operator_reply_noMint (.integer .integer8 true) typed (resultTyped out response))
  | p073 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer8 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer8 .multiply environment.options environment.valid typed (resultTyped out response))
  | p074 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer8 .negate typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer8 .negate environment.options environment.valid typed (resultTyped out response))
  | p075 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .integer8 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .integer8 .subtract environment.options environment.valid typed (resultTyped out response))
  | p076 =>
    exact ⟨precision_delta related _ _ _ _ _,precision_delta_noMint avoid _ _ _ _ _⟩
  | p461 =>
    exact ⟨precision_delta related _ _ _ _ _,precision_delta_noMint avoid _ _ _ _ _⟩
  | p077 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.string .add) typed related)
      (fun out response => operator_reply_noMint (.string .add) typed (resultTyped out response))
  | p078 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.string .greater) typed related)
      (fun out response => operator_reply_noMint (.string .greater) typed (resultTyped out response))
  | p079 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.string .greaterOrEqual) typed related)
      (fun out response => operator_reply_noMint (.string .greaterOrEqual) typed (resultTyped out response))
  | p080 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.string .less) typed related)
      (fun out response => operator_reply_noMint (.string .less) typed (resultTyped out response))
  | p081 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.string .lessOrEqual) typed related)
      (fun out response => operator_reply_noMint (.string .lessOrEqual) typed (resultTyped out response))
  | p082 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger16 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger16 .add environment.options environment.valid typed (resultTyped out response))
  | p083 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .unsignedInteger16 false) typed related)
      (fun out response => operator_reply_noMint (.integer .unsignedInteger16 false) typed (resultTyped out response))
  | p084 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger16 .gt typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger16 .gt environment.options environment.valid typed (resultTyped out response))
  | p085 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger16 .ge typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger16 .ge environment.options environment.valid typed (resultTyped out response))
  | p086 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger16 .lt typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger16 .lt environment.options environment.valid typed (resultTyped out response))
  | p087 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger16 .le typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger16 .le environment.options environment.valid typed (resultTyped out response))
  | p088 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .unsignedInteger16 true) typed related)
      (fun out response => operator_reply_noMint (.integer .unsignedInteger16 true) typed (resultTyped out response))
  | p089 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger16 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger16 .multiply environment.options environment.valid typed (resultTyped out response))
  | p090 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger16 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger16 .subtract environment.options environment.valid typed (resultTyped out response))
  | p091 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger32 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger32 .add environment.options environment.valid typed (resultTyped out response))
  | p092 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .unsignedInteger32 false) typed related)
      (fun out response => operator_reply_noMint (.integer .unsignedInteger32 false) typed (resultTyped out response))
  | p093 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger32 .gt typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger32 .gt environment.options environment.valid typed (resultTyped out response))
  | p094 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger32 .ge typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger32 .ge environment.options environment.valid typed (resultTyped out response))
  | p095 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger32 .lt typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger32 .lt environment.options environment.valid typed (resultTyped out response))
  | p096 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger32 .le typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger32 .le environment.options environment.valid typed (resultTyped out response))
  | p097 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .unsignedInteger32 true) typed related)
      (fun out response => operator_reply_noMint (.integer .unsignedInteger32 true) typed (resultTyped out response))
  | p098 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger32 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger32 .multiply environment.options environment.valid typed (resultTyped out response))
  | p099 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger32 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger32 .subtract environment.options environment.valid typed (resultTyped out response))
  | p100 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger64 .add typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger64 .add environment.options environment.valid typed (resultTyped out response))
  | p101 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .unsignedInteger64 false) typed related)
      (fun out response => operator_reply_noMint (.integer .unsignedInteger64 false) typed (resultTyped out response))
  | p102 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger64 .gt typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger64 .gt environment.options environment.valid typed (resultTyped out response))
  | p103 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger64 .ge typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger64 .ge environment.options environment.valid typed (resultTyped out response))
  | p104 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger64 .lt typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger64 .lt environment.options environment.valid typed (resultTyped out response))
  | p105 =>
    exact fixed_inputs_response _ (order_fixed_inputs_equal .unsignedInteger64 .le typed related)
      (fun out response => order_fixed_reply_noMint .unsignedInteger64 .le environment.options environment.valid typed (resultTyped out response))
  | p106 =>
    exact fixed_inputs_response _ (operator_inputs_equal (.integer .unsignedInteger64 true) typed related)
      (fun out response => operator_reply_noMint (.integer .unsignedInteger64 true) typed (resultTyped out response))
  | p107 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger64 .multiply typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger64 .multiply environment.options environment.valid typed (resultTyped out response))
  | p108 =>
    exact fixed_inputs_response _ (arithmetic_fixed_inputs_equal .unsignedInteger64 .subtract typed related)
      (fun out response => arithmetic_fixed_reply_noMint .unsignedInteger64 .subtract environment.options environment.valid typed (resultTyped out response))
  | p109 =>
    exact ⟨equality_delta related _ _ _ _,equality_delta_noMint⟩
  | p110 =>
    exact ⟨equality_delta related _ _ _ _,equality_delta_noMint⟩
  | p111 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteAnd typed related)
      (fun out response => scalar_reply_noMint .byteAnd environment.options environment.valid typed (resultTyped out response))
  | p112 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteXor typed related)
      (fun out response => scalar_reply_noMint .byteXor environment.options environment.valid typed (resultTyped out response))
  | p113 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteNot typed related)
      (fun out response => scalar_reply_noMint .byteNot environment.options environment.valid typed (resultTyped out response))
  | p114 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteOr typed related)
      (fun out response => scalar_reply_noMint .byteOr environment.options environment.valid typed (resultTyped out response))
  | p115 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteFrom typed related)
      (fun out response => scalar_reply_noMint .byteFrom environment.options environment.valid typed (resultTyped out response))
  | p116 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteLeft typed related)
      (fun out response => scalar_reply_noMint .byteLeft environment.options environment.valid typed (resultTyped out response))
  | p117 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteRight typed related)
      (fun out response => scalar_reply_noMint .byteRight environment.options environment.valid typed (resultTyped out response))
  | p118 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .byteTo typed related)
      (fun out response => scalar_reply_noMint .byteTo environment.options environment.valid typed (resultTyped out response))
  | p119 =>
    exact fixed_inputs_response _ (byte_string_inputs_equal typed related)
      (fun out response => byte_string_reply_noMint typed (resultTyped out response))
  | p120 =>
    exact ⟨bytes_ordinary_provider_delta .concatenate typed related,bytes_table_noMint⟩
  | p121 =>
    exact ⟨bytes_ordinary_provider_delta .empty typed related,bytes_table_noMint⟩
  | p122 =>
    exact ⟨bytes_ordinary_provider_delta .fromBinary typed related,bytes_table_noMint⟩
  | p123 =>
    exact ⟨bytes_ordinary_provider_delta .fromHex typed related,bytes_table_noMint⟩
  | p124 =>
    exact ⟨bytes_ordinary_provider_delta .fromIntegers typed related,bytes_table_noMint⟩
  | p125 =>
    cases bytesPrecise_inputs_equal .bytesFromList typed related
    exact ⟨.refl _,bytesPrecise_noMint⟩
  | p126 =>
    exact ⟨bytes_ordinary_provider_delta .fromSigned typed related,bytes_table_noMint⟩
  | p127 =>
    exact ⟨bytes_ordinary_provider_delta .fromUnsigned typed related,bytes_table_noMint⟩
  | p128 =>
    exact ⟨bytes_ordinary_provider_delta .get typed related,bytes_table_noMint⟩
  | p129 =>
    cases bytesPrecise_inputs_equal .bytesLength typed related
    exact ⟨.refl _,bytesPrecise_noMint⟩
  | p130 =>
    exact ⟨bytes_ordinary_provider_delta .readSigned typed related,bytes_table_noMint⟩
  | p131 =>
    exact ⟨bytes_ordinary_provider_delta .readUnsigned typed related,bytes_table_noMint⟩
  | p132 =>
    exact ⟨bytes_ordinary_provider_delta .slice typed related,bytes_table_noMint⟩
  | p133 =>
    exact ⟨bytes_ordinary_provider_delta .toBinary typed related,bytes_table_noMint⟩
  | p134 =>
    exact ⟨bytes_ordinary_provider_delta .toHex typed related,bytes_table_noMint⟩
  | p135 =>
    cases bytesPrecise_inputs_equal .bytesToList typed related
    exact ⟨.refl _,bytesPrecise_noMint⟩
  | p136 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .characterFrom typed related)
      (fun out response => scalar_reply_noMint .characterFrom environment.options environment.valid typed (resultTyped out response))
  | p137 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isASCIIDigit typed related)
      (fun out response => character_fixed_reply_noMint .isASCIIDigit environment.options environment.valid typed (resultTyped out response))
  | p138 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isASCIIWhitespace typed related)
      (fun out response => character_fixed_reply_noMint .isASCIIWhitespace environment.options environment.valid typed (resultTyped out response))
  | p139 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isAlphabetic typed related)
      (fun out response => character_fixed_reply_noMint .isAlphabetic environment.options environment.valid typed (resultTyped out response))
  | p140 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isLowercase typed related)
      (fun out response => character_fixed_reply_noMint .isLowercase environment.options environment.valid typed (resultTyped out response))
  | p141 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isNumeric typed related)
      (fun out response => character_fixed_reply_noMint .isNumeric environment.options environment.valid typed (resultTyped out response))
  | p142 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isUppercase typed related)
      (fun out response => character_fixed_reply_noMint .isUppercase environment.options environment.valid typed (resultTyped out response))
  | p143 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .isWhitespace typed related)
      (fun out response => character_fixed_reply_noMint .isWhitespace environment.options environment.valid typed (resultTyped out response))
  | p144 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .characterTo typed related)
      (fun out response => scalar_reply_noMint .characterTo environment.options environment.valid typed (resultTyped out response))
  | p145 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .toLowercase typed related)
      (fun out response => character_fixed_reply_noMint .toLowercase environment.options environment.valid typed (resultTyped out response))
  | p146 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .toString typed related)
      (fun out response => character_fixed_reply_noMint .toString environment.options environment.valid typed (resultTyped out response))
  | p147 =>
    exact fixed_inputs_response _ (character_fixed_inputs_equal .toUppercase typed related)
      (fun out response => character_fixed_reply_noMint .toUppercase environment.options environment.valid typed (resultTyped out response))
  | p148 =>
    exact fixed_inputs_response _ (decimal_inputs_equal environment.rounding .absolute typed related)
      (fun out response => decimal_reply_noMint .absolute environment.options environment.valid typed (resultTyped out response))
  | p149 =>
    exact ⟨numeric_provider_delta .Decimal_fromFloat typed related,numeric_table_noMint⟩
  | p150 =>
    exact fixed_inputs_response _ (decimal_inputs_equal environment.rounding .fromInteger typed related)
      (fun out response => decimal_reply_noMint .fromInteger environment.options environment.valid typed (resultTyped out response))
  | p151 =>
    exact ⟨numeric_provider_delta .Decimal_parse typed related,numeric_table_noMint⟩
  | p152 =>
    exact fixed_inputs_response _ (decimal_inputs_equal environment.rounding .round typed related)
      (fun out response => decimal_reply_noMint .round environment.options environment.valid typed (resultTyped out response))
  | p153 =>
    exact ⟨numeric_provider_delta .Decimal_toFloat typed related,numeric_table_noMint⟩
  | p154 =>
    exact ⟨numeric_provider_delta .Decimal_toString typed related,numeric_table_noMint⟩
  | p155 =>
    exact fixed_inputs_response _ (decimal_inputs_equal environment.rounding .truncate typed related)
      (fun out response => decimal_reply_noMint .truncate environment.options environment.valid typed (resultTyped out response))
  | p156 =>
    cases pure
  | p157 =>
    cases pure
  | p158 =>
    cases pure
  | p159 =>
    cases pure
  | p160 =>
    cases pure
  | p161 =>
    cases pure
  | p162 =>
    cases pure
  | p163 =>
    cases pure
  | p164 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal false .absolute typed related)
      (fun out response => float_math_fixed_reply_noMint false .absolute environment.options environment.valid typed (resultTyped out response))
  | p165 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal false .ceiling typed related)
      (fun out response => float_math_fixed_reply_noMint false .ceiling environment.options environment.valid typed (resultTyped out response))
  | p166 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal false .floor typed related)
      (fun out response => float_math_fixed_reply_noMint false .floor environment.options environment.valid typed (resultTyped out response))
  | p167 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .floatNaN typed related)
      (fun out response => scalar_reply_noMint .floatNaN environment.options environment.valid typed (resultTyped out response))
  | p168 =>
    exact ⟨numeric_provider_delta .Float_parse typed related,numeric_table_noMint⟩
  | p169 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal false .round typed related)
      (fun out response => float_math_fixed_reply_noMint false .round environment.options environment.valid typed (resultTyped out response))
  | p170 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal false .squareRoot typed related)
      (fun out response => float_math_fixed_reply_noMint false .squareRoot environment.options environment.valid typed (resultTyped out response))
  | p171 =>
    exact ⟨numeric_provider_delta .Float_toString typed related,numeric_table_noMint⟩
  | p172 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal false .truncate typed related)
      (fun out response => float_math_fixed_reply_noMint false .truncate environment.options environment.valid typed (resultTyped out response))
  | p173 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal true .absolute typed related)
      (fun out response => float_math_fixed_reply_noMint true .absolute environment.options environment.valid typed (resultTyped out response))
  | p174 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal true .ceiling typed related)
      (fun out response => float_math_fixed_reply_noMint true .ceiling environment.options environment.valid typed (resultTyped out response))
  | p175 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal true .floor typed related)
      (fun out response => float_math_fixed_reply_noMint true .floor environment.options environment.valid typed (resultTyped out response))
  | p176 =>
    exact ⟨numeric_provider_delta .Float32_fromFloat typed related,numeric_table_noMint⟩
  | p177 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .float32Infinite typed related)
      (fun out response => scalar_reply_noMint .float32Infinite environment.options environment.valid typed (resultTyped out response))
  | p178 =>
    exact fixed_inputs_response _ (scalar_inputs_equal .float32NaN typed related)
      (fun out response => scalar_reply_noMint .float32NaN environment.options environment.valid typed (resultTyped out response))
  | p179 =>
    exact ⟨numeric_provider_delta .Float32_parse typed related,numeric_table_noMint⟩
  | p180 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal true .round typed related)
      (fun out response => float_math_fixed_reply_noMint true .round environment.options environment.valid typed (resultTyped out response))
  | p181 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal true .squareRoot typed related)
      (fun out response => float_math_fixed_reply_noMint true .squareRoot environment.options environment.valid typed (resultTyped out response))
  | p182 =>
    exact ⟨numeric_provider_delta .Float32_toFloat typed related,numeric_table_noMint⟩
  | p183 =>
    exact ⟨numeric_provider_delta .Float32_toString typed related,numeric_table_noMint⟩
  | p184 =>
    exact fixed_inputs_response _ (float_math_fixed_inputs_equal true .truncate typed related)
      (fun out response => float_math_fixed_reply_noMint true .truncate environment.options environment.valid typed (resultTyped out response))
  | p185 =>
    exact ⟨scope_response_delta related "Http.checkRequestIn" ts es rs,scope_response_noMint (name := "Http.checkRequestIn") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p186 =>
    exact ⟨scope_response_delta related "Http.requestInValue" ts es rs,scope_response_noMint (name := "Http.requestInValue") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p187 =>
    cases pure
  | p188 =>
    exact ⟨scope_response_delta related "Http.widenRequestIn" ts es rs,scope_response_noMint (name := "Http.widenRequestIn") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p189 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .absolute environment.options environment.valid typed (resultTyped out response))
  | p190 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p191 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p192 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p193 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p194 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p195 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p196 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer64 true typed related)
      (fun out response => minmax_fixed_reply_noMint .integer64 true environment.options environment.valid typed (resultTyped out response))
  | p197 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer64 false typed related)
      (fun out response => minmax_fixed_reply_noMint .integer64 false environment.options environment.valid typed (resultTyped out response))
  | p198 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer64 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer64 .parse environment.options environment.valid typed (resultTyped out response))
  | p199 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p200 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p201 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer64 .shiftRightUnsigned typed related)
      (fun out response => integer_fixed_reply_noMint .integer64 .shiftRightUnsigned environment.options environment.valid typed (resultTyped out response))
  | p202 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer64 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer64 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p203 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer64 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer64 .toString environment.options environment.valid typed (resultTyped out response))
  | p204 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .absolute environment.options environment.valid typed (resultTyped out response))
  | p205 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p206 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p207 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p208 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p209 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p210 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p211 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .integer16 true typed related)
      (fun out response => conversion_fixed_reply_noMint .integer16 true environment.options environment.valid typed (resultTyped out response))
  | p212 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer16 true typed related)
      (fun out response => minmax_fixed_reply_noMint .integer16 true environment.options environment.valid typed (resultTyped out response))
  | p213 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer16 false typed related)
      (fun out response => minmax_fixed_reply_noMint .integer16 false environment.options environment.valid typed (resultTyped out response))
  | p214 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer16 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer16 .parse environment.options environment.valid typed (resultTyped out response))
  | p215 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p216 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p217 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer16 .shiftRightUnsigned typed related)
      (fun out response => integer_fixed_reply_noMint .integer16 .shiftRightUnsigned environment.options environment.valid typed (resultTyped out response))
  | p218 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer16 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer16 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p219 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .integer16 false typed related)
      (fun out response => conversion_fixed_reply_noMint .integer16 false environment.options environment.valid typed (resultTyped out response))
  | p220 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer16 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer16 .toString environment.options environment.valid typed (resultTyped out response))
  | p221 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .absolute environment.options environment.valid typed (resultTyped out response))
  | p222 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p223 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p224 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p225 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p226 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p227 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p228 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .integer32 true typed related)
      (fun out response => conversion_fixed_reply_noMint .integer32 true environment.options environment.valid typed (resultTyped out response))
  | p229 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer32 true typed related)
      (fun out response => minmax_fixed_reply_noMint .integer32 true environment.options environment.valid typed (resultTyped out response))
  | p230 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer32 false typed related)
      (fun out response => minmax_fixed_reply_noMint .integer32 false environment.options environment.valid typed (resultTyped out response))
  | p231 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer32 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer32 .parse environment.options environment.valid typed (resultTyped out response))
  | p232 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p233 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p234 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer32 .shiftRightUnsigned typed related)
      (fun out response => integer_fixed_reply_noMint .integer32 .shiftRightUnsigned environment.options environment.valid typed (resultTyped out response))
  | p235 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer32 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer32 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p236 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .integer32 false typed related)
      (fun out response => conversion_fixed_reply_noMint .integer32 false environment.options environment.valid typed (resultTyped out response))
  | p237 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer32 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer32 .toString environment.options environment.valid typed (resultTyped out response))
  | p238 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .absolute environment.options environment.valid typed (resultTyped out response))
  | p239 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p240 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p241 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p242 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p243 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p244 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p245 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .integer8 true typed related)
      (fun out response => conversion_fixed_reply_noMint .integer8 true environment.options environment.valid typed (resultTyped out response))
  | p246 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer8 true typed related)
      (fun out response => minmax_fixed_reply_noMint .integer8 true environment.options environment.valid typed (resultTyped out response))
  | p247 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .integer8 false typed related)
      (fun out response => minmax_fixed_reply_noMint .integer8 false environment.options environment.valid typed (resultTyped out response))
  | p248 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer8 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer8 .parse environment.options environment.valid typed (resultTyped out response))
  | p249 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p250 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p251 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .integer8 .shiftRightUnsigned typed related)
      (fun out response => integer_fixed_reply_noMint .integer8 .shiftRightUnsigned environment.options environment.valid typed (resultTyped out response))
  | p252 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer8 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer8 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p253 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .integer8 false typed related)
      (fun out response => conversion_fixed_reply_noMint .integer8 false environment.options environment.valid typed (resultTyped out response))
  | p254 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .integer8 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .integer8 .toString environment.options environment.valid typed (resultTyped out response))
  | p255 =>
    exact refined_append_response typed related avoid
  | p256 =>
    exact refined_list_relation_response .concatenate typed related avoid
  | p257 =>
    exact remaining_list_response .contains typed related avoid
  | p258 =>
    exact remaining_list_response .drop typed related avoid
  | p259 =>
    exact remaining_list_response .get typed related avoid
  | p260 =>
    exact head_tail_response false typed related avoid
  | p261 =>
    exact refined_list_relation_response .isEmpty typed related avoid
  | p262 =>
    exact refined_length_response typed related
  | p263 =>
    exact refined_list_relation_response .prepend typed related avoid
  | p264 =>
    exact ⟨list_range_delta typed related,list_range_noMint⟩
  | p265 =>
    exact refined_list_relation_response .reverse typed related avoid
  | p266 =>
    exact remaining_list_response .sort typed related avoid
  | p267 =>
    exact head_tail_response true typed related avoid
  | p268 =>
    exact remaining_list_response .take typed related avoid
  | p269 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p270 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p271 =>
    exact ⟨precision_delta related _ _ _ _ _,precision_delta_noMint avoid _ _ _ _ _⟩
  | p272 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p273 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p274 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p275 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p276 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p277 =>
    exact ⟨precision_delta related _ _ _ _ _,precision_delta_noMint avoid _ _ _ _ _⟩
  | p278 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p279 =>
    cases pure
  | p280 =>
    cases pure
  | p459 =>
    exact ⟨scope_response_delta related "Scope.checkPathInAt" ts es rs,
      scope_response_noMint (name := "Scope.checkPathInAt") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p281 =>
    exact ⟨scope_response_delta related "Scope.checkPathIn" ts es rs,scope_response_noMint (name := "Scope.checkPathIn") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p282 =>
    exact ⟨scope_response_delta related "Scope.pathInValue" ts es rs,scope_response_noMint (name := "Scope.pathInValue") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p283 =>
    exact ⟨scope_response_delta related "Scope.widenPathIn" ts es rs,scope_response_noMint (name := "Scope.widenPathIn") (ts := ts) (es := es) (rs := rs) avoid⟩
  | p284 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p285 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p286 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p287 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p288 =>
    exact ⟨precision_delta related _ _ _ _ _,precision_delta_noMint avoid _ _ _ _ _⟩
  | p289 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p290 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p291 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p292 =>
    exact ⟨precision_delta related _ _ _ _ _,precision_delta_noMint avoid _ _ _ _ _⟩
  | p293 =>
    exact ⟨collection_delta related _ _ _ _ _,collection_delta_noMint avoid _ _ _ _ _⟩
  | p294 =>
    exact ⟨string_provider_delta .byteIndexOf typed related,string_table_noMint⟩
  | p295 =>
    cases bytesPrecise_inputs_equal .stringBytes typed related
    exact ⟨.refl _,bytesPrecise_noMint⟩
  | p296 =>
    exact ⟨string_provider_delta .byteSlice typed related,string_table_noMint⟩
  | p297 =>
    exact ⟨string_provider_delta .characterAt typed related,string_table_noMint⟩
  | p298 =>
    cases bytesPrecise_inputs_equal .stringCharacters typed related
    exact ⟨.refl _,bytesPrecise_noMint⟩
  | p299 =>
    exact ⟨string_provider_delta .characterSlice typed related,string_table_noMint⟩
  | p300 =>
    exact ⟨string_provider_delta .characters typed related,string_table_noMint⟩
  | p301 =>
    exact ⟨string_provider_delta .contains typed related,string_table_noMint⟩
  | p302 =>
    exact ⟨string_provider_delta .displayWidth typed related,string_table_noMint⟩
  | p303 =>
    exact ⟨string_provider_delta .displayWidthCJK typed related,string_table_noMint⟩
  | p304 =>
    exact ⟨string_provider_delta .displayWidthPadEnd typed related,string_table_noMint⟩
  | p305 =>
    exact ⟨string_provider_delta .displayWidthPadEndCJK typed related,string_table_noMint⟩
  | p306 =>
    exact ⟨string_provider_delta .displayWidthPadStart typed related,string_table_noMint⟩
  | p307 =>
    exact ⟨string_provider_delta .displayWidthPadStartCJK typed related,string_table_noMint⟩
  | p308 =>
    exact ⟨string_provider_delta .endsWith typed related,string_table_noMint⟩
  | p309 =>
    exact ⟨fromCharacters_provider_delta typed related,fromCharacters_noMint⟩
  | p310 =>
    exact ⟨string_provider_delta .fromUTF8 typed related,string_table_noMint⟩
  | p311 =>
    exact ⟨string_provider_delta .isEmpty typed related,string_table_noMint⟩
  | p312 =>
    exact ⟨string_provider_delta .join typed related,string_table_noMint⟩
  | p313 =>
    exact ⟨string_provider_delta .lines typed related,string_table_noMint⟩
  | p314 =>
    exact ⟨string_provider_delta .repeat typed related,string_table_noMint⟩
  | p315 =>
    exact ⟨string_provider_delta .replace typed related,string_table_noMint⟩
  | p316 =>
    exact ⟨string_provider_delta .split typed related,string_table_noMint⟩
  | p317 =>
    exact ⟨string_provider_delta .startsWith typed related,string_table_noMint⟩
  | p318 =>
    exact ⟨string_provider_delta .toLowercase typed related,string_table_noMint⟩
  | p319 =>
    exact ⟨string_provider_delta .toUTF8 typed related,string_table_noMint⟩
  | p320 =>
    exact ⟨string_provider_delta .toUppercase typed related,string_table_noMint⟩
  | p321 =>
    exact ⟨string_provider_delta .trim typed related,string_table_noMint⟩
  | p322 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .absolute environment.options environment.valid typed (resultTyped out response))
  | p323 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p324 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p325 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p326 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p327 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p328 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p329 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .unsignedInteger16 true typed related)
      (fun out response => conversion_fixed_reply_noMint .unsignedInteger16 true environment.options environment.valid typed (resultTyped out response))
  | p330 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .unsignedInteger16 true typed related)
      (fun out response => minmax_fixed_reply_noMint .unsignedInteger16 true environment.options environment.valid typed (resultTyped out response))
  | p331 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .unsignedInteger16 false typed related)
      (fun out response => minmax_fixed_reply_noMint .unsignedInteger16 false environment.options environment.valid typed (resultTyped out response))
  | p332 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger16 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger16 .parse environment.options environment.valid typed (resultTyped out response))
  | p333 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p334 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger16 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger16 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p335 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger16 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger16 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p336 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .unsignedInteger16 false typed related)
      (fun out response => conversion_fixed_reply_noMint .unsignedInteger16 false environment.options environment.valid typed (resultTyped out response))
  | p337 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger16 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger16 .toString environment.options environment.valid typed (resultTyped out response))
  | p338 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .absolute environment.options environment.valid typed (resultTyped out response))
  | p339 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p340 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p341 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p342 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p343 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p344 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p345 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .unsignedInteger32 true typed related)
      (fun out response => conversion_fixed_reply_noMint .unsignedInteger32 true environment.options environment.valid typed (resultTyped out response))
  | p346 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .unsignedInteger32 true typed related)
      (fun out response => minmax_fixed_reply_noMint .unsignedInteger32 true environment.options environment.valid typed (resultTyped out response))
  | p347 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .unsignedInteger32 false typed related)
      (fun out response => minmax_fixed_reply_noMint .unsignedInteger32 false environment.options environment.valid typed (resultTyped out response))
  | p348 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger32 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger32 .parse environment.options environment.valid typed (resultTyped out response))
  | p349 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p350 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger32 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger32 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p351 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger32 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger32 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p352 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .unsignedInteger32 false typed related)
      (fun out response => conversion_fixed_reply_noMint .unsignedInteger32 false environment.options environment.valid typed (resultTyped out response))
  | p353 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger32 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger32 .toString environment.options environment.valid typed (resultTyped out response))
  | p354 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .absolute typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .absolute environment.options environment.valid typed (resultTyped out response))
  | p355 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .bitwiseAnd typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .bitwiseAnd environment.options environment.valid typed (resultTyped out response))
  | p356 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .bitwiseExclusiveOr typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .bitwiseExclusiveOr environment.options environment.valid typed (resultTyped out response))
  | p357 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .bitwiseNot typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .bitwiseNot environment.options environment.valid typed (resultTyped out response))
  | p358 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .bitwiseOr typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .bitwiseOr environment.options environment.valid typed (resultTyped out response))
  | p359 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .floorDivide typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .floorDivide environment.options environment.valid typed (resultTyped out response))
  | p360 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .floorModulo typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .floorModulo environment.options environment.valid typed (resultTyped out response))
  | p361 =>
    exact fixed_inputs_response _ (decimal_inputs_equal environment.rounding .fromDecimal typed related)
      (fun out response => decimal_reply_noMint .fromDecimal environment.options environment.valid typed (resultTyped out response))
  | p362 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .unsignedInteger64 true typed related)
      (fun out response => conversion_fixed_reply_noMint .unsignedInteger64 true environment.options environment.valid typed (resultTyped out response))
  | p363 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .unsignedInteger64 true typed related)
      (fun out response => minmax_fixed_reply_noMint .unsignedInteger64 true environment.options environment.valid typed (resultTyped out response))
  | p364 =>
    exact fixed_inputs_response _ (minmax_fixed_inputs_equal .unsignedInteger64 false typed related)
      (fun out response => minmax_fixed_reply_noMint .unsignedInteger64 false environment.options environment.valid typed (resultTyped out response))
  | p365 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger64 .parse typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger64 .parse environment.options environment.valid typed (resultTyped out response))
  | p366 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .shiftLeft typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .shiftLeft environment.options environment.valid typed (resultTyped out response))
  | p367 =>
    exact fixed_inputs_response _ (integer_fixed_inputs_equal .unsignedInteger64 .shiftRight typed related)
      (fun out response => integer_fixed_reply_noMint .unsignedInteger64 .shiftRight environment.options environment.valid typed (resultTyped out response))
  | p368 =>
    exact fixed_inputs_response _ (decimal_inputs_equal environment.rounding .toDecimal typed related)
      (fun out response => decimal_reply_noMint .toDecimal environment.options environment.valid typed (resultTyped out response))
  | p369 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger64 .toFloat typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger64 .toFloat environment.options environment.valid typed (resultTyped out response))
  | p370 =>
    exact fixed_inputs_response _ (conversion_fixed_inputs_equal .unsignedInteger64 false typed related)
      (fun out response => conversion_fixed_reply_noMint .unsignedInteger64 false environment.options environment.valid typed (resultTyped out response))
  | p371 =>
    exact fixed_inputs_response _ (integer_text_fixed_inputs_equal .unsignedInteger64 .toString typed related)
      (fun out response => integer_text_fixed_reply_noMint .unsignedInteger64 .toString environment.options environment.valid typed (resultTyped out response))
  | p374 =>
    cases pure
  | p375 =>
    cases pure
  | p376 =>
    cases pure
  | p377 | p460 =>
    exact safe_front_response typed related avoid
  | p378 =>
    exact ⟨public_predicate_provider_delta (.path) typed related,public_predicate_noMint (.path)⟩
  | p379 =>
    exact ⟨public_predicate_provider_delta (.host) typed related,public_predicate_noMint (.host)⟩
  | p380 =>
    exact ⟨public_predicate_provider_delta (.characters) typed related,public_predicate_noMint (.characters)⟩
  | p381 =>
    exact ⟨public_predicate_provider_delta (.floating .binary64 .finite) typed related,public_predicate_noMint (.floating .binary64 .finite)⟩
  | p382 =>
    exact ⟨public_predicate_provider_delta (.floating .binary64 .infinite) typed related,public_predicate_noMint (.floating .binary64 .infinite)⟩
  | p383 =>
    exact ⟨public_predicate_provider_delta (.floating .binary64 .positiveInfinity) typed related,public_predicate_noMint (.floating .binary64 .positiveInfinity)⟩
  | p384 =>
    exact ⟨public_predicate_provider_delta (.floating .binary64 .negativeInfinity) typed related,public_predicate_noMint (.floating .binary64 .negativeInfinity)⟩
  | p385 =>
    exact ⟨public_predicate_provider_delta (.floating .binary64 .positiveZero) typed related,public_predicate_noMint (.floating .binary64 .positiveZero)⟩
  | p386 =>
    exact ⟨public_predicate_provider_delta (.floating .binary64 .negativeZero) typed related,public_predicate_noMint (.floating .binary64 .negativeZero)⟩
  | p387 =>
    exact ⟨public_predicate_provider_delta (.floating .binary32 .finite) typed related,public_predicate_noMint (.floating .binary32 .finite)⟩
  | p388 =>
    exact ⟨public_predicate_provider_delta (.floating .binary32 .positiveInfinity) typed related,public_predicate_noMint (.floating .binary32 .positiveInfinity)⟩
  | p389 =>
    exact ⟨public_predicate_provider_delta (.floating .binary32 .negativeInfinity) typed related,public_predicate_noMint (.floating .binary32 .negativeInfinity)⟩
  | p390 =>
    exact ⟨public_predicate_provider_delta (.floating .binary32 .positiveZero) typed related,public_predicate_noMint (.floating .binary32 .positiveZero)⟩
  | p391 =>
    exact ⟨public_predicate_provider_delta (.floating .binary32 .negativeZero) typed related,public_predicate_noMint (.floating .binary32 .negativeZero)⟩
  | p392 =>
    exact ⟨check_delta related _ _ _ _ _,check_delta_noMint avoid _ _ _ _ _⟩
  | p393 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer8 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .integer8 .lt) typed (resultTyped out response))
  | p394 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer8 .le) typed related)
      (fun out response => precision_reply_noMint (.order .integer8 .le) typed (resultTyped out response))
  | p395 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer8 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .integer8 .gt) typed (resultTyped out response))
  | p396 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer8 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .integer8 .ge) typed (resultTyped out response))
  | p397 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer16 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .integer16 .lt) typed (resultTyped out response))
  | p398 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer16 .le) typed related)
      (fun out response => precision_reply_noMint (.order .integer16 .le) typed (resultTyped out response))
  | p399 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer16 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .integer16 .gt) typed (resultTyped out response))
  | p400 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer16 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .integer16 .ge) typed (resultTyped out response))
  | p401 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer32 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .integer32 .lt) typed (resultTyped out response))
  | p402 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer32 .le) typed related)
      (fun out response => precision_reply_noMint (.order .integer32 .le) typed (resultTyped out response))
  | p403 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer32 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .integer32 .gt) typed (resultTyped out response))
  | p404 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer32 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .integer32 .ge) typed (resultTyped out response))
  | p405 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer64 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .integer64 .lt) typed (resultTyped out response))
  | p406 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer64 .le) typed related)
      (fun out response => precision_reply_noMint (.order .integer64 .le) typed (resultTyped out response))
  | p407 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer64 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .integer64 .gt) typed (resultTyped out response))
  | p408 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .integer64 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .integer64 .ge) typed (resultTyped out response))
  | p409 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger16 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger16 .lt) typed (resultTyped out response))
  | p410 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger16 .le) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger16 .le) typed (resultTyped out response))
  | p411 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger16 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger16 .gt) typed (resultTyped out response))
  | p412 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger16 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger16 .ge) typed (resultTyped out response))
  | p413 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger32 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger32 .lt) typed (resultTyped out response))
  | p414 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger32 .le) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger32 .le) typed (resultTyped out response))
  | p415 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger32 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger32 .gt) typed (resultTyped out response))
  | p416 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger32 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger32 .ge) typed (resultTyped out response))
  | p417 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger64 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger64 .lt) typed (resultTyped out response))
  | p418 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger64 .le) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger64 .le) typed (resultTyped out response))
  | p419 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger64 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger64 .gt) typed (resultTyped out response))
  | p420 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .unsignedInteger64 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .unsignedInteger64 .ge) typed (resultTyped out response))
  | p421 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .byte .lt) typed related)
      (fun out response => precision_reply_noMint (.order .byte .lt) typed (resultTyped out response))
  | p422 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .byte .le) typed related)
      (fun out response => precision_reply_noMint (.order .byte .le) typed (resultTyped out response))
  | p423 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .byte .gt) typed related)
      (fun out response => precision_reply_noMint (.order .byte .gt) typed (resultTyped out response))
  | p424 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .byte .ge) typed related)
      (fun out response => precision_reply_noMint (.order .byte .ge) typed (resultTyped out response))
  | p425 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .character .lt) typed related)
      (fun out response => precision_reply_noMint (.order .character .lt) typed (resultTyped out response))
  | p426 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .character .le) typed related)
      (fun out response => precision_reply_noMint (.order .character .le) typed (resultTyped out response))
  | p427 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .character .gt) typed related)
      (fun out response => precision_reply_noMint (.order .character .gt) typed (resultTyped out response))
  | p428 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .character .ge) typed related)
      (fun out response => precision_reply_noMint (.order .character .ge) typed (resultTyped out response))
  | p429 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float32 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .float32 .lt) typed (resultTyped out response))
  | p430 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float32 .le) typed related)
      (fun out response => precision_reply_noMint (.order .float32 .le) typed (resultTyped out response))
  | p431 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float32 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .float32 .gt) typed (resultTyped out response))
  | p432 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float32 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .float32 .ge) typed (resultTyped out response))
  | p433 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float64 .lt) typed related)
      (fun out response => precision_reply_noMint (.order .float64 .lt) typed (resultTyped out response))
  | p434 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float64 .le) typed related)
      (fun out response => precision_reply_noMint (.order .float64 .le) typed (resultTyped out response))
  | p435 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float64 .gt) typed related)
      (fun out response => precision_reply_noMint (.order .float64 .gt) typed (resultTyped out response))
  | p436 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .float64 .ge) typed related)
      (fun out response => precision_reply_noMint (.order .float64 .ge) typed (resultTyped out response))
  | p437 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .decimal .lt) typed related)
      (fun out response => precision_reply_noMint (.order .decimal .lt) typed (resultTyped out response))
  | p438 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .decimal .le) typed related)
      (fun out response => precision_reply_noMint (.order .decimal .le) typed (resultTyped out response))
  | p439 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .decimal .gt) typed related)
      (fun out response => precision_reply_noMint (.order .decimal .gt) typed (resultTyped out response))
  | p440 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.order .decimal .ge) typed related)
      (fun out response => precision_reply_noMint (.order .decimal .ge) typed (resultTyped out response))
  | p441 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .integer8) typed related)
      (fun out response => precision_reply_noMint (.add .integer8) typed (resultTyped out response))
  | p442 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .integer8) typed related)
      (fun out response => precision_reply_noMint (.subtract .integer8) typed (resultTyped out response))
  | p443 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .integer16) typed related)
      (fun out response => precision_reply_noMint (.add .integer16) typed (resultTyped out response))
  | p444 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .integer16) typed related)
      (fun out response => precision_reply_noMint (.subtract .integer16) typed (resultTyped out response))
  | p445 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .integer32) typed related)
      (fun out response => precision_reply_noMint (.add .integer32) typed (resultTyped out response))
  | p446 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .integer32) typed related)
      (fun out response => precision_reply_noMint (.subtract .integer32) typed (resultTyped out response))
  | p447 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .integer64) typed related)
      (fun out response => precision_reply_noMint (.add .integer64) typed (resultTyped out response))
  | p448 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .integer64) typed related)
      (fun out response => precision_reply_noMint (.subtract .integer64) typed (resultTyped out response))
  | p449 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .unsignedInteger16) typed related)
      (fun out response => precision_reply_noMint (.add .unsignedInteger16) typed (resultTyped out response))
  | p450 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .unsignedInteger16) typed related)
      (fun out response => precision_reply_noMint (.subtract .unsignedInteger16) typed (resultTyped out response))
  | p451 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .unsignedInteger32) typed related)
      (fun out response => precision_reply_noMint (.add .unsignedInteger32) typed (resultTyped out response))
  | p452 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .unsignedInteger32) typed related)
      (fun out response => precision_reply_noMint (.subtract .unsignedInteger32) typed (resultTyped out response))
  | p453 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.add .unsignedInteger64) typed related)
      (fun out response => precision_reply_noMint (.add .unsignedInteger64) typed (resultTyped out response))
  | p454 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.subtract .unsignedInteger64) typed related)
      (fun out response => precision_reply_noMint (.subtract .unsignedInteger64) typed (resultTyped out response))
  | p455 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.negate .integer8) typed related)
      (fun out response => precision_reply_noMint (.negate .integer8) typed (resultTyped out response))
  | p456 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.negate .integer16) typed related)
      (fun out response => precision_reply_noMint (.negate .integer16) typed (resultTyped out response))
  | p457 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.negate .integer32) typed related)
      (fun out response => precision_reply_noMint (.negate .integer32) typed (resultTyped out response))
  | p458 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.negate .integer64) typed related)
      (fun out response => precision_reply_noMint (.negate .integer64) typed (resultTyped out response))
  | p509 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.widen .byte) typed related)
      (fun out response => precision_reply_noMint (.widen .byte) typed (resultTyped out response))
  | p510 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.widen .integer8) typed related)
      (fun out response => precision_reply_noMint (.widen .integer8) typed (resultTyped out response))
  | p511 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.widen .integer16) typed related)
      (fun out response => precision_reply_noMint (.widen .integer16) typed (resultTyped out response))
  | p512 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.widen .integer32) typed related)
      (fun out response => precision_reply_noMint (.widen .integer32) typed (resultTyped out response))
  | p513 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.widen .unsignedInteger16) typed related)
      (fun out response => precision_reply_noMint (.widen .unsignedInteger16) typed (resultTyped out response))
  | p514 =>
    exact fixed_inputs_response _ (precision_inputs_equal (.widen .unsignedInteger32) typed related)
      (fun out response => precision_reply_noMint (.widen .unsignedInteger32) typed (resultTyped out response))
  | p462 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer8,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer8,true⟩ typed (resultTyped out response))
  | p463 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer8,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer8,false⟩ typed (resultTyped out response))
  | p464 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer16,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer16,true⟩ typed (resultTyped out response))
  | p465 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer16,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer16,false⟩ typed (resultTyped out response))
  | p466 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer32,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer32,true⟩ typed (resultTyped out response))
  | p467 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer32,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer32,false⟩ typed (resultTyped out response))
  | p468 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer64,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer64,true⟩ typed (resultTyped out response))
  | p469 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .integer64,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .integer64,false⟩ typed (resultTyped out response))
  | p470 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .unsignedInteger16,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .unsignedInteger16,true⟩ typed (resultTyped out response))
  | p471 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .unsignedInteger16,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .unsignedInteger16,false⟩ typed (resultTyped out response))
  | p472 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .unsignedInteger32,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .unsignedInteger32,true⟩ typed (resultTyped out response))
  | p473 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .unsignedInteger32,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .unsignedInteger32,false⟩ typed (resultTyped out response))
  | p474 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .unsignedInteger64,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .unsignedInteger64,true⟩ typed (resultTyped out response))
  | p475 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .unsignedInteger64,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .unsignedInteger64,false⟩ typed (resultTyped out response))
  | p476 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .byte,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .byte,true⟩ typed (resultTyped out response))
  | p477 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .byte,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .byte,false⟩ typed (resultTyped out response))
  | p478 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .character,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .character,true⟩ typed (resultTyped out response))
  | p479 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .character,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .character,false⟩ typed (resultTyped out response))
  | p480 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .float32,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .float32,true⟩ typed (resultTyped out response))
  | p481 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .float32,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .float32,false⟩ typed (resultTyped out response))
  | p482 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .float64,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .float64,true⟩ typed (resultTyped out response))
  | p483 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .float64,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .float64,false⟩ typed (resultTyped out response))
  | p484 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .decimal,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .decimal,true⟩ typed (resultTyped out response))
  | p485 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.ordered .decimal,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.ordered .decimal,false⟩ typed (resultTyped out response))
  | p486 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.boolean,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.boolean,true⟩ typed (resultTyped out response))
  | p487 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.boolean,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.boolean,false⟩ typed (resultTyped out response))
  | p488 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.string,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.string,true⟩ typed (resultTyped out response))
  | p489 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.string,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.string,false⟩ typed (resultTyped out response))
  | p490 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.unit,true⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.unit,true⟩ typed (resultTyped out response))
  | p491 =>
    exact fixed_inputs_response _ (equality_precision_inputs_equal ⟨.unit,false⟩ typed related)
      (fun out response => equality_precision_reply_noMint ⟨.unit,false⟩ typed (resultTyped out response))
  | p492 => exact divMod_fixed_rows .p492 typed related avoid resultTyped (Or.inl rfl)
  | p493 => exact divMod_fixed_rows .p493 typed related avoid resultTyped (Or.inr (Or.inl rfl))
  | p494 => exact divMod_fixed_rows .p494 typed related avoid resultTyped (Or.inr (Or.inr (Or.inl rfl)))
  | p495 => exact divMod_fixed_rows .p495 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | p496 => exact divMod_fixed_rows .p496 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | p497 => exact divMod_fixed_rows .p497 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | p498 => exact divMod_fixed_rows .p498 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | p499 => exact divMod_fixed_rows .p499 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | p500 => exact divMod_fixed_rows .p500 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | p501 => exact divMod_fixed_rows .p501 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  | p502 => exact divMod_fixed_rows .p502 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | p503 => exact divMod_fixed_rows .p503 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | p504 => exact divMod_fixed_rows .p504 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | p505 => exact divMod_fixed_rows .p505 typed related avoid resultTyped (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
  | p506 => exact pattern_fixed_rows .isPattern typed related
  | p507 => exact pattern_fixed_rows .matches typed related
  | p508 => exact pattern_fixed_rows .inspectPattern typed related


end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
