import Benitoite.Release.Refinement.StandardOperatorResponse
import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse

/-! # 整数の `div`・`mod` の精密な別名

七つの整数の型ごとに `%<型>.div.refined`・`%<型>.mod.refined` の別名を置く。署名は型引数を
持たず、二つの実引数はその型の基の型である。結果の型は、結果の値が `intDiv`・`intMod` の
適用と等しいことを表す。実δは元の `%<型>.div`・`%<型>.mod` の応答をそのまま使う。 -/
namespace Benitoite.Release.Refinement.StandardDivModPrecision
open Benitoite.Interval StandardScalar

/-- 整数の商と余りの記号の署名。 -/
def logicSig : SymbolSig :=
  ⟨[.fixed .integer, .fixed .integer], .fixed .integer, none, []⟩

/-- 七つの整数の型と、商か余りの別。 -/
inductive Entry where
  | integer (kind : IntKind) (modulo : Bool)
  deriving DecidableEq

def Entry.kind : Entry → IntKind
  | .integer k _ => k

def Entry.modulo : Entry → Bool
  | .integer _ m => m

def Entry.base (entry : Entry) : BaseTy :=
  StandardIntegerOperatorResponse.base entry.kind

def Entry.original (entry : Entry) : PrimName :=
  StandardIntegerOperatorResponse.name entry.kind entry.modulo

def Entry.name (entry : Entry) : PrimName := entry.original ++ ".refined"

def Entry.app (entry : Entry) (left right : Term) : Term :=
  .app (.builtin (if entry.modulo then .intMod else .intDiv)) logicSig
    [some left, some right]

def Entry.predicate (entry : Entry) (left right : Term) : Pred :=
  .eq (.var 0) (entry.app left right)

def Entry.result (entry : Entry) (left right : Term) : Ty :=
  .refined (.base entry.base) (entry.predicate left right)

/-- 型引数は持たず、実引数の型は基の型である。 -/
def Entry.signature (entry : Entry) : PrimSig :=
  ⟨[],0,["left","right"],[.base entry.base,.base entry.base],
    entry.result (.var 2) (.var 1),Eff.empty,(fun _ ts => ts = []),.pure,none,[],.untargeted⟩

/-- 別名の応答は、元の `%<型>.div`・`%<型>.mod` の実δへ渡す。 -/
def Entry.delta (entry : Entry) (_ : PrimName) (ts : List Ty) (es : List Eff)
    (rs : List RangeExpr) (ws : List Val) : Option Outcome :=
  StandardIntegerOperatorResponse.delta entry.kind entry.modulo entry.original ts es rs ws

def kinds : List IntKind :=
  [.integer8,.integer16,.integer32,.integer64,.unsignedInteger16,.unsignedInteger32,
    .unsignedInteger64]

def entries : List Entry := kinds.flatMap (fun k => [.integer k false,.integer k true])

def dispatch (name : PrimName) : Option Entry := entries.find? (fun entry => name = entry.name)
def lookup (name : PrimName) : Option PrimSig := (dispatch name).map Entry.signature

def table (base : Builtins) : Builtins := {base with
  sig := lookup
  ioResponse := fun _ _ _ _ _ _ => False
  delta := fun name ts es rs ws => (dispatch name).bind (fun entry => entry.delta name ts es rs ws)}

theorem entries_count : entries.length = 14 := rfl
theorem entries_unique : (entries.map Entry.name).Pairwise (· ≠ ·) := by decide

theorem dispatch_name (entry : Entry) : dispatch entry.name = some entry := by
  cases entry with
  | integer k m =>
    cases k <;> cases m <;> rfl

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 3000000 in
/-- 型引数の無い署名の具体化は、実引数の型と結果の型を変えない。 -/
theorem instantiated (entry : Entry) :
    instantiatedTel (Tel.instR [] entry.signature.tel) [] [] =
      .param "left" (.base entry.base) (.param "right" (.base entry.base)
        (.done (entry.result (.var 2) (.var 1)) Eff.empty)) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  cases entry with
  | integer k m =>
    cases m <;> cases k <;>
      simp [Entry.signature,Entry.result,Entry.predicate,Entry.app,Entry.base,
        StandardIntegerOperatorResponse.base,logicSig,PrimSig.tel,signatureTel,instantiatedTel,
        Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,mapRangesTys,
        Eff.rawMapRanges,Tel.bind,Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,
        Ty.norm,Ty.normTys,Eff.norm,Eff.empty,typeEnvAt,SubstEnv.up,substAtoms_nil,
        instAtoms_nil,rowFails,emptyRange,predBind,termBind,termBind?,bindSlots,slotBind,
        upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
        Pred.ofConjuncts,Ty.core,Ty.shiftV]

/-- 実引数を代入した結果型の束縛は、全体の置換の像と一致する。 -/
theorem result_bind_total (entry : Entry) (θ : SubstEnv) (l r : Term)
    (hθ : ∀ i, (upValues θ.values i).isSome = true) :
    (entry.result l r).bind θ =
      entry.result (termBind (upValues θ.values) l)
        (termBind (upValues θ.values) r) := by
  have hsome : ∀ t : Term,
      termBind? (upValues θ.values) t = some (termBind (upValues θ.values) t) := by
    intro t
    cases t with
    | var i =>
      have hi := hθ i
      cases h : upValues θ.values i with
      | none => simp [h] at hi
      | some s => simp [termBind, termBind?, h]
    | _ => simp [termBind?, termBind]
  cases entry with
  | integer k m =>
    cases m <;>
      simp only [Entry.result,Entry.predicate,Entry.app,logicSig,Ty.bind,Ty.rawBind,
        Ty.norm,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
        Pred.ofConjuncts,Ty.core,predBind,termBind_var,termBind_app,bindSlots,slotBind,
        upValues,Option.getD_some,hsome,List.nil_append]

private theorem shape {P B Ψ v} (kind : IntKind)
    (typed : HasTypeVQ P B Ψ Qempty [] [] [] v (.base (StandardIntegerOperatorResponse.base kind))) :
    ∃ n : IntegerValue kind, v = .const (embedConst (IntegerValue.toConst kind n)) := by
  cases kind <;> obtain ⟨c,rfl,hc,ht⟩ := typed.canonical_scalar rfl
  all_goals cases c <;> cases ht
  all_goals first | exact ⟨_,rfl⟩ | exact ⟨⟨_,hc⟩,rfl⟩

private theorem base_type (k : IntKind) (v : IntegerValue k) :
    (embedConst (IntegerValue.toConst k v)).type =
      Ty.base (StandardIntegerOperatorResponse.base k) := by
  cases k <;> rfl

private theorem constOK (B : Builtins) (k : IntKind) (v : IntegerValue k) :
    ConstOK B (embedConst (IntegerValue.toConst k v)) := by
  have bounds := v.toInt_bounds
  cases k <;> first | trivial | exact bounds

private theorem base_hasSort (k : IntKind) :
    (Ty.base (StandardIntegerOperatorResponse.base k)).carrier.HasSort .integer := by
  cases k <;> rfl

/-- 依存する結果の注釈は、同じ実引数のtelを独立に検査した導出から得る。 -/
theorem arguments {P B Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ts = [] ∧ es = [] ∧ rs = [] ∧ e = Eff.empty ∧
    ∃ left right : Val, ∃ lt rt : Term,
      ws = [left,right] ∧
      HasTypeVQ P B Ψ Qempty [] [] [] left (.base entry.base) ∧
      HasTypeVQ P B Ψ Qempty [] [] [] right (.base entry.base) ∧
      left.toTerm? = some lt ∧ right.toTerm? = some rt ∧
      lt.Closed ∧ rt.Closed ∧ lt.HasSort [] .integer ∧ rt.HasSort [] .integer ∧
      a = entry.result lt rt := by
  have ts0 : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have rs0 : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst ts; subst es; subst rs
  have values := args.arguments
  rw [instantiated] at values
  have htotBase (v : Val) (hv : v.toTerm?.isSome = true) :
      ∀ i, (upValues ((Tel.argumentsEnv v).values) i).isSome = true := by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [upValues]
      cases i with
      | zero => simp [Tel.argumentsEnv,valEnv,hv]
      | succ j => simp [Tel.argumentsEnv,valEnv,Val.toTerm?]
  have htotUp (v : Val) (hv : v.toTerm?.isSome = true) :
      ∀ i, (upValues ((Tel.argumentsEnv v).up.values) i).isSome = true := by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [SubstEnv.up_values, upValues]
      cases i with
      | zero => simp [upValues, Tel.argumentsEnv, valEnv]
      | succ j =>
        cases j with
        | zero => simp [Tel.argumentsEnv,valEnv,hv]
        | succ k => simp [Tel.argumentsEnv,valEnv,Val.toTerm?]
  cases values with
  | @param _ _ _ _ _ _ _ _ left _ _ _ _ hl rest =>
    obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := hl.represented (base_hasSort entry.kind)
    have hlSome : left.toTerm?.isSome = true := by simp [hlterm]
    have hR1 := result_bind_total entry (Tel.argumentsEnv left).up (.var 2) (.var 1)
      (htotUp left hlSome)
    have hleft2 : termBind (upValues (Tel.argumentsEnv left).up.values) (Term.var 2) = lt := by
      rw [termBind_var]
      simp only [SubstEnv.up_values, upValues, Tel.argumentsEnv, valEnv, Val.toTerm?, hlterm,
        Option.map_some, Option.getD_some]
      simp only [StandardOperatorPrecision.termBind_closed_eq hlclosed]
    have hleft1 : termBind (upValues (Tel.argumentsEnv left).up.values) (Term.var 1) = Term.var 1 := by
      rw [termBind_var]
      simp only [SubstEnv.up_values, upValues, Tel.argumentsEnv, valEnv, Val.toTerm?,
        Option.map_some, Option.getD_some]
      rw [termBind_var]
      simp
    simp only [Tel.bind_param,Tel.bind_done,StandardOperatorPrecision.base_bind,
      StandardOperatorPrecision.empty_bind] at rest
    rw [hR1, hleft2, hleft1] at rest
    cases rest with
    | @param _ _ _ _ _ _ _ _ right _ _ _ _ hr done =>
      obtain ⟨rt,hrterm,hrt_sort,hrclosed⟩ := hr.represented (base_hasSort entry.kind)
      have hrSome : right.toTerm?.isSome = true := by simp [hrterm]
      simp only [Tel.bind_done,StandardOperatorPrecision.base_bind,
        StandardOperatorPrecision.empty_bind] at done
      have hR2 := result_bind_total entry (Tel.argumentsEnv right) lt (.var 1)
        (htotBase right hrSome)
      rw [hR2] at done
      have hrightlt : termBind (upValues (Tel.argumentsEnv right).values) lt = lt :=
        StandardOperatorPrecision.termBind_closed_eq hlclosed _
      have hright1 : termBind (upValues (Tel.argumentsEnv right).values) (Term.var 1) = rt := by
        rw [termBind_var]
        simp only [upValues, Tel.argumentsEnv, valEnv, Val.toTerm?, hrterm,
          Option.map_some, Option.getD_some]
        simp only [StandardOperatorPrecision.termBind_closed_eq hrclosed]
      rw [hrightlt, hright1] at done
      cases done
      exact ⟨rfl,rfl,rfl,rfl,left,right,lt,rt,rfl,hl,hr,hlterm,hrterm,
        hlclosed,hrclosed,hlsort,hrt_sort,rfl⟩

/-- 別名の正常な応答は、結果の値が `intDiv`・`intMod` の適用に等しいことを示す。 -/
theorem divMod_fact (entry : Entry) (left right target : Int)
    (hk : right ≠ 0)
    (hmath : target = if entry.modulo then left.tmod right else left.tdiv right) :
    Entails [] .empty [] [] ((entry.predicate (.integer left) (.integer right)).open (.integer target)) := by
  cases entry with
  | integer kind modulo =>
    have hmath' : target = if modulo then left.tmod right else left.tdiv right := by
      cases modulo <;> simpa [Entry.modulo] using hmath
    have hopen :
        ((Entry.integer kind modulo).predicate (.integer left) (.integer right)).open (.integer target) =
          .eq (.integer target) (Entry.app (.integer kind modulo) (.integer left) (.integer right)) := by
      cases modulo <;>
        simp [Entry.predicate,Entry.modulo,Entry.kind,Entry.app,Pred.open,predBind,termBind,
          termBind?,termBind_var,termBind_app,bindSlots,slotBind,Option.getD_some]
    rw [hopen]
    have hwf : (Pred.eq (.integer target)
        (Entry.app (.integer kind modulo) (.integer left) (.integer right))).WF 0 := by
      cases modulo <;>
        simp [Pred.WF,Pred.VarsIn,Term.VarsIn,Term.Closed,termWF,varsInSlots,varsInSlot,
          Entry.app,logicSig]
    have hsorted : (Pred.eq (.integer target)
        (Entry.app (.integer kind modulo) (.integer left) (.integer right))).Sorted [] none := by
      cases modulo <;>
        simp [Pred.Sorted,Term.HasSort,Term.References,Term.Shape,Term.VarsIn,Ctx.Readable,
          varsInSlots,varsInSlot,Entry.app,logicSig]
    apply Entails.closed hwf hsorted
    have hready : (Pred.eq (.integer target)
        (Entry.app (.integer kind modulo) (.integer left) (.integer right))).atomReady
          (fun _ => none) = true := by
      cases modulo <;>
        simp [Pred.atomReady,termReady,Entry.app,Entry.modulo,logicSig,Term.observe,observeApp,
          observeAppArgs,SortSlot.viewSort,Observation.alignTo,Observation.default,Observation.sort,
          LogicBuiltin.eval,hk]
    have hval : (Pred.eq (.integer target)
        (Entry.app (.integer kind modulo) (.integer left) (.integer right))).atomValue
          SymbolModel.empty (fun _ => none) = true := by
      cases modulo <;>
        simp [Pred.atomValue,integerAs,observeAs,Entry.app,Entry.modulo,logicSig,Term.interpret,
          SymbolModel.applyRef,LogicBuiltin.eval,symArgs,SortSlot.viewSort,SortSlot.resolve,
          Observation.alignTo,Observation.default,Observation.integerD,Observation.sort,hk,hmath']
    have heval : (Pred.eq (.integer target)
        (Entry.app (.integer kind modulo) (.integer left) (.integer right))).evalWith
          (fun _ => none) = some true := by
      simp [Pred.evalWith,hready,hval]
    simp only [Pred.evalClosed,hwf,hsorted,and_self,ite_true,heval]

/-- 十四名の精密な別名の行は追加の信頼条件を持たず、全型付き実引数へ応答する。 -/
theorem response {P B Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ∃ out, entry.delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨rfl,rfl,rfl,rfl,left,right,lt,rt,rfl,hl,hr,hlt,hrt,hwl,hwr,hsl,hsr,ha⟩ := arguments entry args
  have ann := args.arguments.resultAnnotation
  subst a
  cases entry with
  | integer kind modulo =>
    obtain ⟨lv, rfl⟩ := shape kind hl
    obtain ⟨rv, rfl⟩ := shape kind hr
    have hlt' : lt = .integer lv.toInt := by
      have h := (NumericContracts.integer_result kind lv).2
      rw [h] at hlt
      exact Option.some.inj hlt.symm
    have hrt' : rt = .integer rv.toInt := by
      have h := (NumericContracts.integer_result kind rv).2
      rw [h] at hrt
      exact Option.some.inj hrt.symm
    subst hlt'
    subst hrt'
    have ann' : Ty.Annotation P [] []
        (Entry.result (.integer kind modulo) (.integer lv.toInt) (.integer rv.toInt)) := by
      simpa only [Entry.result,Entry.predicate,Entry.app,Entry.base,Entry.kind,Entry.modulo,
        StandardIntegerOperatorResponse.base,logicSig] using ann
    have hdelta :
        (Entry.integer kind modulo).delta (Entry.integer kind modulo).name [] [] []
          [.const (embedConst (IntegerValue.toConst kind lv)),
           .const (embedConst (IntegerValue.toConst kind rv))] =
          some (integerBinaryDelta kind (if modulo then .mod else .intDiv) lv rv) := by
      cases modulo <;>
        simp [Entry.delta,Entry.original,Entry.kind,Entry.modulo,
          StandardIntegerOperatorResponse.delta,StandardIntegerOperatorResponse.name,
          integerRead_const]
    cases modulo
    · simp only [Bool.false_eq_true,ite_false] at hdelta
      rcases divMod_delta_split kind lv rv false with hzero | ⟨hover,_⟩ | ⟨v,hv,hnormal,_⟩
      · refine ⟨.err "DivisionByZero", ?_, trivial, by intro σ _ _; trivial, by intro i; simp⟩
        simpa only [Entry.name,Entry.kind,Entry.modulo,Entry.original,
          StandardIntegerOperatorResponse.name] using hdelta.trans (congrArg some hzero)
      · refine ⟨.err "IntegerOverflow", ?_, trivial, by intro σ _ _; trivial, by intro i; simp⟩
        simpa only [Entry.name,Entry.kind,Entry.modulo,Entry.original,
          StandardIntegerOperatorResponse.name] using hdelta.trans (congrArg some hover)
      · have hrv : rv.toInt ≠ 0 := by
          intro hz
          have hzout := divMod_zero kind lv rv hz false
          simp only [Bool.false_eq_true,ite_false] at hzout
          rw [hnormal] at hzout
          cases hzout
        let c := embedConst (IntegerValue.toConst kind v)
        have hvterm : (Val.const c).toTerm? = some (.integer v.toInt) :=
          (NumericContracts.integer_result kind v).2
        have base : HasTypeVQ P B Ψ Qempty [] [] [] (.const c)
            (.base (StandardIntegerOperatorResponse.base kind)) := by
          rw [← base_type kind v]
          exact .V_Const (constOK B kind v)
        have hsort : Ty.HasSort (.base (StandardIntegerOperatorResponse.base kind)) .integer := by
          cases kind <;> rfl
        have fact := divMod_fact (.integer kind false) lv.toInt rv.toInt v.toInt hrv
          (by simpa [Entry.modulo] using hv)
        refine ⟨.val (.const c), ?_, ?_, by intro σ _ _; trivial, by intro i; simp⟩
        · simpa only [c,Entry.name,Entry.kind,Entry.modulo,Entry.original,
            StandardIntegerOperatorResponse.name] using hdelta.trans (congrArg some hnormal)
        · exact ⟨.V_Refine₀ base hsort hvterm ann'.sorted.2 ann'.wf.2.1 fact trivial ann'.declared.2,
            trivial⟩
    · simp only [ite_true] at hdelta
      rcases divMod_delta_split kind lv rv true with hzero | ⟨v,hv,hnormal,_⟩
      · refine ⟨.err "DivisionByZero", ?_, trivial, by intro σ _ _; trivial, by intro i; simp⟩
        simpa only [Entry.name,Entry.kind,Entry.modulo,Entry.original,
          StandardIntegerOperatorResponse.name] using hdelta.trans (congrArg some hzero)
      · have hrv : rv.toInt ≠ 0 := by
          intro hz
          have hzout := divMod_zero kind lv rv hz true
          simp only [ite_true] at hzout
          rw [hnormal] at hzout
          cases hzout
        let c := embedConst (IntegerValue.toConst kind v)
        have hvterm : (Val.const c).toTerm? = some (.integer v.toInt) :=
          (NumericContracts.integer_result kind v).2
        have base : HasTypeVQ P B Ψ Qempty [] [] [] (.const c)
            (.base (StandardIntegerOperatorResponse.base kind)) := by
          rw [← base_type kind v]
          exact .V_Const (constOK B kind v)
        have hsort : Ty.HasSort (.base (StandardIntegerOperatorResponse.base kind)) .integer := by
          cases kind <;> rfl
        have fact := divMod_fact (.integer kind true) lv.toInt rv.toInt v.toInt hrv
          (by simpa [Entry.modulo] using hv)
        refine ⟨.val (.const c), ?_, ?_, by intro σ _ _; trivial, by intro i; simp⟩
        · simpa only [c,Entry.name,Entry.kind,Entry.modulo,Entry.original,
            StandardIntegerOperatorResponse.name] using hdelta.trans (congrArg some hnormal)
        · exact ⟨.V_Refine₀ base hsort hvterm ann'.sorted.2 ann'.wf.2.1 fact trivial ann'.declared.2,
            trivial⟩

theorem table_response {P base Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P (table base) Ψ entry.name entry.signature ts es rs ws a e) :
    (table base).sig entry.name = some entry.signature ∧
    ∃ out, (table base).delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P (table base) Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨out,delta,typed,adequate,nonexit⟩ := response entry args
  exact ⟨by simp only [table,lookup,dispatch_name,Option.map_some],out,
    by simpa only [table,dispatch_name,Option.bind_some] using delta,typed,adequate,nonexit⟩

set_option maxHeartbeats 4000000 in
/-- 精密な署名は、追加の宣言や仮定を使わず形成される。 -/
theorem signature_scoped (P : Program) (entry : Entry) : PrimSig.Scoped P entry.signature := by
  cases entry with
  | integer k m =>
    cases m <;> cases k <;>
      constructor <;> simp +decide [Entry.signature,Entry.result,Entry.predicate,Entry.app,
        Entry.base,Entry.kind,Entry.modulo,StandardIntegerOperatorResponse.base,logicSig,
        PrimSig.tel,signatureTel,NamesWF,
        Ty.SourceScoped,Eff.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
        Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,Ty.RangesScoped,Tel.RangesScoped,
        rangesScopedTypes,Eff.RangesScoped,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
        Ty.HasKind,kindsTel,kindsList,kindsEff,TypeCtx.kinds,Tel.Sorted,Ty.Sorted,sortedTys,
        sortedEff,Tel.Declared,Ty.Declared,declaredTys,declaredEff,declaredSlot,declaredSlots,
        PrimSig.OperationWF,BinderTypes.TargetWF,Ty.TargetWF,atErrorType,Pred.Sorted,Pred.WF,
        Pred.VarsIn,Pred.Declared,Term.Declared,Term.HasSort,Term.Shape,Term.References,
        Term.VarsIn,Ctx.Readable,Ctx.declarationSelf,Ty.NotContCore,Ty.HasSort,Ty.sort?,
        Ctx.extend,Ordinary,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV]

set_option maxHeartbeats 4000000 in
/-- 実引数に型引数は無く、結果の注釈は二つの注釈のテルから得る。 -/
theorem signature_instance (P : Program) (entry : Entry) :
    SignatureInstance P [] [] (Tel.instR [] entry.signature.tel)
      (entry.signature.tparams.map TParamDecl.kind) [] [] := by
  have formed := (signature_scoped P entry).inst (rs := []) rfl (by simp)
  constructor
  · exact formed.2.2.2.wf
  · intro t ht; simp at ht
  · refine ⟨rfl, ?_⟩
    intro i a k ha hk
    simp at ha
  · intro e he; cases he
  · intro e he; cases he
  · rw [instantiated]
    cases entry with
    | integer k m =>
      cases m <;> cases k <;>
        constructor <;> simp +decide [Entry.result,Entry.predicate,Entry.app,Entry.base,
          Entry.kind,Entry.modulo,StandardIntegerOperatorResponse.base,logicSig,
          Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
          Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
          declaredEff,declaredSlot,declaredSlots,Pred.Sorted,Pred.WF,Pred.VarsIn,Pred.Declared,
          Term.Declared,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,Ctx.Readable,
          Ctx.declarationSelf,Ty.HasSort,Ty.sort?,Ctx.extend,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,
          Ty.dependentFn,Comparison.Allowed,Ty.NotContCore]
  · intro t ht; simp at ht
  · intro e he; cases he

end Benitoite.Release.Refinement.StandardDivModPrecision
