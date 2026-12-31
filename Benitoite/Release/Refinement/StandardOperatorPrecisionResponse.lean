import Benitoite.Release.Refinement.StandardOperatorPrecision

namespace Benitoite.Release.Refinement.StandardOperatorPrecision
open Benitoite.Interval StandardScalar
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 3000000 in
theorem instantiated (entry : Entry) :
    instantiatedTel (Tel.instR [] entry.signature.tel) [] [] =
      if entry.unary then .param entry.unaryName (.base entry.input)
        (.done (entry.result (.var 1) (.var 1)) Eff.empty)
      else .param "left" (.base entry.input) (.param "right" (.base entry.input)
        (.done (entry.result (.var 2) (.var 1)) Eff.empty)) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op)
    | (rename_i k; cases k)
  all_goals simp [Entry.signature,Entry.result,Entry.predicate,Entry.unary,Entry.output,Entry.input,
    integerBase,Signed.kind,WidenKind.intKind,Entry.unaryName,Order.comparison,StandardOrderResponse.predicate,integerComparePred,
    StandardOperatorArguments.signature,predicateIff,boolCond,PrimSig.tel,signatureTel,instantiatedTel,
    Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,mapRangesTys,Eff.rawMapRanges,
    Tel.bind,Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,
    Eff.norm,Eff.empty,typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,emptyRange,
    predBind,termBind,termBind?,upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Ty.shiftV,embedTy,IntKind.type,StandardOrderResponse.Kind.base]

set_option maxHeartbeats 3000000 in
theorem result_bind (entry : Entry) (θ : SubstEnv) (left right : Term) :
    (entry.result left right).bind θ =
      entry.result (termBind (upValues θ.values) left) (termBind (upValues θ.values) right) := by
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op)
    | (rename_i k; cases k)
  all_goals simp [Entry.result,Entry.predicate,Entry.unary,Entry.output,Entry.input,
    integerBase,Signed.kind,WidenKind.intKind,Entry.unaryName,Order.comparison,StandardOrderResponse.predicate,integerComparePred,
    predicateIff,boolCond,Ty.bind,Ty.rawBind,Ty.norm,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,predBind,upValues,embedTy,IntKind.type,StandardOrderResponse.Kind.base]

@[simp] theorem termBind_closed_eq {t : Term} (h : t.Closed) (ν : ObservationEnv) :
    termBind ν t = t := by simp only [termBind,Term.bind_closed h,Option.getD_some]

@[simp] theorem base_bind (b : BaseTy) (θ : SubstEnv) : (Ty.base b).bind θ = .base b := rfl
@[simp] theorem empty_bind (θ : SubstEnv) : Eff.bind θ Eff.empty = Eff.empty := by
  have inst : instAtoms θ.ranges (fun _ => false) = (fun _ => false) := by
    funext a
    cases a with
    | name l ix => cases ix <;> simp [instAtoms,List.any_eq_false]
    | rho _ => rfl
  have filtered : (List.range θ.rows.length).filter (fun _ => false) = [] := by
    simp only [List.filter_eq_nil_iff]; intro i _; decide
  simp [Eff.bind,Eff.rawBind,Eff.empty,Eff.norm,inst,substAtoms_false,rowFails,filtered]

def inputSort (entry : Entry) : «Sort» := match entry with
  | .order .character _ => .character | .order .float32 _ => .float32
  | .order .float64 _ => .float64 | .order .decimal _ => .decimal
  | _ => .integer

theorem input_hasSort (entry : Entry) : (Ty.base entry.input).carrier.HasSort (inputSort entry) := by
  cases entry with
  | order k op => cases k <;> rfl
  | add k => cases k <;> rfl
  | subtract k => cases k <;> rfl
  | negate k => cases k <;> rfl
  | widen k => cases k <;> rfl

/-- 依存する結果の注釈は、同じ実引数のtelを独立に検査した導出から得る。 -/
theorem arguments {P B Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ts = [] ∧ es = [] ∧ rs = [] ∧ e = Eff.empty ∧
    ∃ left right : Val, ∃ lt rt : Term,
      ws = (if entry.unary then [left] else [left,right]) ∧
      HasTypeVQ P B Ψ Qempty [] [] [] left (.base entry.input) ∧
      HasTypeVQ P B Ψ Qempty [] [] [] right (.base entry.input) ∧
      left.toTerm? = some lt ∧ right.toTerm? = some rt ∧
      lt.Closed ∧ rt.Closed ∧ lt.HasSort [] (inputSort entry) ∧ rt.HasSort [] (inputSort entry) ∧
      a = entry.result lt rt := by
  have ts0 : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have rs0 : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst ts; subst es; subst rs
  have values := args.arguments
  rw [instantiated] at values
  cases unary : entry.unary with
  | true =>
    simp only [unary,ite_true] at values
    cases values with
    | @param _ _ _ _ _ _ _ _ left _ _ _ _ hl rest =>
      obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := hl.represented (input_hasSort entry)
      simp only [Tel.bind_done,result_bind,empty_bind,termBind_var,upValues,
        Tel.argumentsEnv,valEnv,hlterm,Option.map_some,termBind_closed_eq hlclosed,
        Option.getD_some] at rest
      cases rest
      exact ⟨rfl,rfl,rfl,rfl,left,left,lt,lt,by simp [unary],hl,hl,hlterm,hlterm,
        hlclosed,hlclosed,hlsort,hlsort,rfl⟩
  | false =>
    simp only [unary,ite_false] at values
    cases values with
    | @param _ _ _ _ _ _ _ _ left _ _ _ _ hl rest =>
      obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := hl.represented (input_hasSort entry)
      simp only [Tel.bind_param,Tel.bind_done,result_bind,base_bind,empty_bind,termBind_var,
        SubstEnv.up_values,upValues,Tel.argumentsEnv,valEnv,hlterm,Option.map_some,
        termBind_closed_eq hlclosed,Option.getD_some,Val.toTerm?] at rest
      cases rest with
      | @param _ _ _ _ _ _ _ _ right _ _ _ _ hr done =>
        obtain ⟨rt,hrterm,hrsort,hrclosed⟩ := hr.represented (input_hasSort entry)
        simp only [Tel.bind_done,result_bind,empty_bind,termBind_var,upValues,
          Tel.argumentsEnv,valEnv,hrterm,Option.map_some,termBind_closed_eq hlclosed,
          termBind_closed_eq hrclosed,Option.getD_some] at done
        cases done
        exact ⟨rfl,rfl,rfl,rfl,left,right,lt,rt,by simp [unary],hl,hr,hlterm,hrterm,
          hlclosed,hrclosed,hlsort,hrsort,rfl⟩

/-- 十二型の閉じた比較は、NaNを含む同じ実δの真偽を保存する。 -/
theorem comparison_fact (k : StandardOrderResponse.Kind) (op : Order) (left right : Term) (value : Bool)
    (hl : left.HasSort [] (inputSort (.order k op))) (hr : right.HasSort [] (inputSort (.order k op)))
    (hwl : left.Closed) (hwr : right.Closed)
    (rl : termReady (fun _ => none) (inputSort (.order k op)) left = true)
    (rr : termReady (fun _ => none) (inputSort (.order k op)) right = true)
    (fact : (StandardOrderResponse.predicate k op.comparison left right).interpret SymbolModel.empty (fun _ => none) = value) :
    Entails [] .empty [] [] (((Entry.order k op).predicate left right).open (.boolean value)) := by
  have hw : (StandardOrderResponse.predicate k op.comparison left right).WF 0 := by
    cases k <;> cases op <;>
      simp_all [StandardOrderResponse.predicate,Order.comparison,integerComparePred,Pred.WF,Pred.VarsIn,Term.Closed,termWF]
  have hs : (StandardOrderResponse.predicate k op.comparison left right).Sorted [] none := by
    cases k <;> cases op <;>
      simp_all [StandardOrderResponse.predicate,Order.comparison,integerComparePred,Pred.Sorted,inputSort,Comparison.Allowed]
  have evaluation : (StandardOrderResponse.predicate k op.comparison left right).evalWith (fun _ => none) = some value := by
    cases k <;> cases op <;>
      simp_all [StandardOrderResponse.predicate,Order.comparison,integerComparePred,Pred.evalWith,
        Pred.atomReady,Pred.interpret,inputSort,Comparison.Allowed] <;> rfl
  have self : (boolCond (.boolean value) true).evalWith (fun _ => none) = some value := by
    cases value <;> rfl
  have iffEvaluation := predicateIff_eval self evaluation
  have opened : ((Entry.order k op).predicate left right).open (.boolean value) =
      predicateIff (boolCond (.boolean value) true) (StandardOrderResponse.predicate k op.comparison left right) := by
    cases k <;> cases op <;>
      simp [Entry.predicate,StandardOrderResponse.predicate,Order.comparison,integerComparePred,
        predicateIff,boolCond,Pred.open,predBind,termBind_closed_eq hwl,termBind_closed_eq hwr]
  rw [opened]
  have closed : (predicateIff (boolCond (.boolean value) true) (StandardOrderResponse.predicate k op.comparison left right)).WF 0 := by
    simpa only [predicateIff,boolCond,Pred.WF,Pred.VarsIn,Term.VarsIn,true_and] using And.intro hw hw
  have sorted : (predicateIff (boolCond (.boolean value) true) (StandardOrderResponse.predicate k op.comparison left right)).Sorted [] none := by
    simp [predicateIff,boolCond,Pred.Sorted,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,hs,Comparison.Allowed]
  exact .closed closed sorted (by simpa only [Pred.evalClosed,closed,sorted,and_self,ite_true] using iffEvaluation)

/-- 精密な比較の全BuiltinArgsを、旧名の同じ実δへ接続する。 -/
theorem order_response {P B Ψ ts es rs ws a e} (k : StandardOrderResponse.Kind) (op : Order)
    (args : BuiltinArgs P B Ψ (.order k op : Entry).name (.order k op : Entry).signature ts es rs ws a e) :
    ∃ out, (.order k op : Entry).delta (.order k op : Entry).name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨rfl,rfl,rfl,rfl,left,right,lt,rt,hws,hl,hr,hlt,hrt,hwl,hwr,hsl,hsr,rfl⟩ := arguments (.order k op) args
  simp only [Entry.unary,Bool.false_eq_true,ite_false] at hws
  subst ws
  have values : HasTypeVsQ P B Ψ Qempty [] [] [] [left,right] [.base k.base,.base k.base] :=
    .cons hl (.cons hr .nil)
  obtain ⟨out,delta,typed,adequate,nonexit,related⟩ :=
    StandardOrderResponse.response_values k op.comparison op.ordered (fun _ => none) values
  obtain ⟨l,r,tl,tr,value,hw,htl,htr,rfl,fact⟩ := related
  have same : left = l ∧ right = r := by simpa using hw
  rcases same with ⟨rfl,rfl⟩
  have tl_eq := Option.some.inj (hlt.symm.trans htl)
  have tr_eq := Option.some.inj (hrt.symm.trans htr)
  subst tl; subst tr
  obtain ⟨ol,hol,osl⟩ := Val.toTerm_observed hlt hsl (fun _ => none)
  obtain ⟨or_,hor,osr⟩ := Val.toTerm_observed hrt hsr (fun _ => none)
  have rl : termReady (fun _ => none) (inputSort (.order k op)) lt = true := by simp [termReady,hol,osl]
  have rr : termReady (fun _ => none) (inputSort (.order k op)) rt = true := by simp [termReady,hor,osr]
  have ann := args.arguments.resultAnnotation
  refine ⟨_,delta,?_,adequate,nonexit⟩
  exact ⟨.V_Refine₀ typed.1 rfl rfl ann.sorted.2 ann.wf.2.1
    (comparison_fact k op lt rt value hsl hsr hwl hwr rl rr fact) trivial ann.declared.2,typed.2⟩

def arithmeticPredicate (api : StandardArithmeticResponse.API) (left right : Term) : Pred :=
  match api with
  | .add => .eq (.var 0) (.add left right)
  | .subtract => .eq (.var 0) (.add left (.neg right))
  | .negate => .eq (.var 0) (.neg left)
  | .multiply => .truth

/-- 正常な整数応答の数値契約から、閉じた篩の証拠を導く。 -/
theorem integer_fact (api : StandardArithmeticResponse.API) (left right target : Int)
    (math : target = api.number left right) :
    Entails [] .empty [] [] ((arithmeticPredicate api (.integer left) (.integer right)).open (.integer target)) := by
  cases api
  all_goals apply Entails.closed
  all_goals simp [arithmeticPredicate,Pred.open,predBind,termBind,termBind?,
    Pred.WF,Pred.VarsIn,Pred.Sorted,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,
    Pred.evalClosed,Pred.evalWith,Pred.atomReady,Pred.atomValue,termReady,Term.observe,Term.interpret,
    integerAs,observeAs,Observation.sort,StandardArithmeticResponse.API.number,Int.sub_eq_add_neg] at math ⊢
  all_goals exact math

theorem base_integerBase (k : IntKind) : Ty.base (integerBase k) = embedTy k.type := by cases k <;> rfl

theorem integer_refined {P B Ψ} (k : IntKind) (api : StandardArithmeticResponse.API)
    (left right : Int) (target : IntegerValue k)
    (ann : Ty.Annotation P [] [] (.refined (embedTy k.type) (arithmeticPredicate api (.integer left) (.integer right))))
    (math : target.toInt = api.number left right) :
    HasTypeVQ P B Ψ Qempty [] [] [] (.const (embedConst (IntegerValue.toConst k target)))
      (.refined (embedTy k.type) (arithmeticPredicate api (.integer left) (.integer right))) := by
  have base : HasTypeVQ P B Ψ Qempty [] [] [] (.const (embedConst (IntegerValue.toConst k target))) (embedTy k.type) := by
    cases k <;> exact integer_result_typed P B Ψ Qempty [] [] [] _ _
  exact .V_Refine₀ base (by cases k <;> rfl) (NumericContracts.integer_result k target).2
    ann.sorted.2 ann.wf.2.1 (integer_fact api left right target.toInt math) ann.declared.1 ann.declared.2

/-- 整数の別名は、正常値だけを精密にし、同じ失敗と適格性を保つ。 -/
theorem integer_response {P B Ψ ts es rs ws a e} (entry : Entry) (k : IntKind)
    (api : StandardArithmeticResponse.API) (available : StandardArithmeticResponse.API.available k api)
    (hi : entry.input = integerBase k) (ho : entry.output = integerBase k)
    (hu : entry.unary = decide (api = .negate))
    (hp : ∀ left right, entry.predicate left right = arithmeticPredicate api left right)
    (hd : ∀ ts es rs ws, entry.delta entry.name ts es rs ws = integerDelta (StandardArithmeticResponse.API.name k api) ts es rs ws)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ∃ out, entry.delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨rfl,rfl,rfl,rfl,left,right,lt,rt,hws,hl,hr,hlt,hrt,_,_,_,_,ha⟩ := arguments entry args
  rw [hi,base_integerBase] at hl hr
  have values : HasTypeVsQ P B Ψ Qempty [] [] [] ws
      (if api = .negate then [embedTy k.type] else [embedTy k.type,embedTy k.type]) := by
    by_cases unary : api = .negate
    · simpa [hu,unary,hws] using HasTypeVsQ.cons hl HasTypeVsQ.nil
    · simpa [hu,unary,hws] using HasTypeVsQ.cons hl (HasTypeVsQ.cons hr HasTypeVsQ.nil)
  obtain ⟨nl,nr,hw,out,delta,typed,adequate,nonexit,_,_,normal⟩ :=
    StandardArithmeticResponse.response_values k api available values
  have pred : entry.predicate lt rt = arithmeticPredicate api (.integer nl.toInt) (.integer nr.toInt) := by
    rw [hp]
    have same := hws.symm.trans hw
    by_cases unary : api = .negate
    · simp [hu,unary] at same
      have leftEq := same
      rw [leftEq,(NumericContracts.integer_result k nl).2] at hlt
      have lteq := Option.some.inj hlt
      subst lt
      simp [unary,arithmeticPredicate]
    · simp [hu,unary] at same
      rcases same with ⟨leftEq,rightEq⟩
      rw [leftEq,(NumericContracts.integer_result k nl).2] at hlt
      rw [rightEq,(NumericContracts.integer_result k nr).2] at hrt
      have lteq := Option.some.inj hlt
      have rteq := Option.some.inj hrt
      subst lt; subst rt
      rfl
  have result : a = .refined (embedTy k.type) (arithmeticPredicate api (.integer nl.toInt) (.integer nr.toInt)) := by
    rw [ha,Entry.result,ho,base_integerBase,pred]
  refine ⟨out,(hd _ _ _ _).trans delta,?_,adequate,nonexit⟩
  cases out with
  | err message => trivial
  | exit n => exact False.elim (nonexit n rfl)
  | val value =>
    obtain ⟨target,rfl,math⟩ := normal value rfl
    rw [result]
    exact ⟨integer_refined k api nl.toInt nr.toInt target (result ▸ args.arguments.resultAnnotation) math,typed.2⟩

/-- 幅を広げる変換の閉じた篩の証拠。結果の整数は引数の整数と等しい。 -/
theorem widen_fact (source target : Int) (math : target = source) :
    Entails [] .empty [] [] ((Pred.eq (.var 0) (.integer source)).open (.integer target)) := by
  apply Entails.closed
  all_goals simp [Pred.open,predBind,termBind,termBind?,
    Pred.WF,Pred.VarsIn,Pred.Sorted,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,
    Pred.evalClosed,Pred.evalWith,Pred.atomReady,Pred.atomValue,termReady,Term.observe,Term.interpret,
    integerAs,observeAs,Observation.sort] at math ⊢
  all_goals exact math

/-- 精密な結果の型 `Integer{v | v = source}` を、同じ整数の Integer の定数に与える。 -/
theorem widen_refined {P B Ψ} (source : Int) (target : Benitoite.Release.Integer64Value)
    (ann : Ty.Annotation P [] [] (.refined (.base .integer) (.eq (.var 0) (.integer source))))
    (math : target.toInt = source) :
    HasTypeVQ P B Ψ Qempty [] [] [] (.const (.integer target))
      (.refined (.base .integer) (.eq (.var 0) (.integer source))) := by
  have base : HasTypeVQ P B Ψ Qempty [] [] [] (.const (.integer target)) (.base .integer) :=
    integer_result_typed P B Ψ Qempty [] [] [] .integer64 target
  exact .V_Refine₀ base rfl (NumericContracts.integer_result .integer64 target).2
    ann.sorted.2 ann.wf.2.1 (widen_fact source target.toInt math) ann.declared.1 ann.declared.2

private theorem widen_integer_shape {P B Ψ v} (k : IntKind)
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v (embedTy k.type)) :
    ∃ n : IntegerValue k, v = .const (embedConst (IntegerValue.toConst k n)) := by
  cases k <;> obtain ⟨c,rfl,hc,ht⟩ := h.canonical_scalar rfl
  all_goals cases c <;> cases ht
  all_goals first | exact ⟨_,rfl⟩ | exact ⟨⟨_,hc⟩,rfl⟩

/-- Byte の実引数: 定数の形、`byte_result` の実δ、観測の整数の等しさ。 -/
private theorem widen_byte {P B Ψ left lt}
    (hl : HasTypeVQ P B Ψ Qempty [] [] [] left (.base .byte)) (hlt : left.toTerm? = some lt) :
    ∃ source : Int, ∃ target : Benitoite.Release.Integer64Value,
      lt = .integer source ∧ target.toInt = source ∧
      byteDelta "Byte.toInteger" [] [] [] [left] = some (.val (.const (.integer target))) := by
  obtain ⟨c,rfl,hc,tag⟩ := hl.canonical_scalar rfl
  cases c <;> cases tag
  rename_i n
  let source : UInt8 := UInt8.ofNatLT n (by change n < 256; change n ≤ 255 at hc; omega)
  obtain ⟨_,term,delta⟩ := byte_result P B Ψ source
  exact ⟨source.toNat,byteToInteger source,(Option.some.inj (term.symm.trans hlt)).symm,rfl,delta⟩

/-- 五つの幅の実引数: 定数の形、`integerWiden` と `integerDelta_toInteger` の実δ、観測の整数の等しさ。 -/
private theorem widen_integer {P B Ψ left lt} (k : IntKind) (small : k ≠ .unsignedInteger64)
    (hasAPI : k ≠ .integer64)
    (hl : HasTypeVQ P B Ψ Qempty [] [] [] left (embedTy k.type)) (hlt : left.toTerm? = some lt) :
    ∃ source : Int, ∃ target : Benitoite.Release.Integer64Value,
      lt = .integer source ∧ target.toInt = source ∧
      integerDelta (integerModule k ++ ".toInteger") [] [] [] [left] =
        some (.val (.const (.integer target))) := by
  obtain ⟨v,rfl⟩ := widen_integer_shape k hl
  obtain ⟨w,conversion,same⟩ := integerWiden k small v
  refine ⟨v.toInt,w,(Option.some.inj ((NumericContracts.integer_result k v).2.symm.trans hlt)).symm,same,?_⟩
  rw [integerDelta_toInteger k v hasAPI]
  simp [integerToIntegerDelta,small,conversion]
  rfl

/-- 幅を広げる変換の別名は、旧名と同じ実δの正常値に、引数と等しい精密な結果の型を与える。 -/
theorem widen_response {P B Ψ ts es rs ws a e} (k : WidenKind)
    (args : BuiltinArgs P B Ψ (Entry.widen k).name (Entry.widen k).signature ts es rs ws a e) :
    ∃ out, (Entry.widen k).delta (Entry.widen k).name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  have ann := args.arguments.resultAnnotation
  obtain ⟨rfl,rfl,rfl,rfl,left,_,lt,_,hws,hl,_,hlt,_,_,_,_,_,ha⟩ := arguments (.widen k) args
  subst ha
  have single : ws = [left] := by simpa [Entry.unary] using hws
  subst single
  obtain ⟨source,target,hsource,math,delta⟩ : ∃ source : Int, ∃ target : Benitoite.Release.Integer64Value,
      lt = .integer source ∧ target.toInt = source ∧
      (Entry.widen k).delta (Entry.widen k).name [] [] [] [left] =
        some (.val (.const (.integer target))) := by
    cases k with
    | byte => exact widen_byte hl hlt
    | integer8 => exact widen_integer .integer8 (by decide) (by decide) hl hlt
    | integer16 => exact widen_integer .integer16 (by decide) (by decide) hl hlt
    | integer32 => exact widen_integer .integer32 (by decide) (by decide) hl hlt
    | unsignedInteger16 => exact widen_integer .unsignedInteger16 (by decide) (by decide) hl hlt
    | unsignedInteger32 => exact widen_integer .unsignedInteger32 (by decide) (by decide) hl hlt
  subst hsource
  exact ⟨_,delta,⟨widen_refined source target ann math,trivial⟩,by intro σ _ _; trivial,by intro i; simp⟩

/-- 72名の精密な行は追加の信頼条件を持たず、全型付き実引数へ応答する。 -/
theorem response {P B Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ∃ out, entry.delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  cases entry with
  | order k op => exact order_response k op args
  | add k => exact integer_response (.add k) k .add (by intro h; cases h) rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl) args
  | subtract k => exact integer_response (.subtract k) k .subtract (by intro h; cases h) rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl) args
  | negate k =>
    exact integer_response (.negate k) k.kind .negate (by intro _; cases k <;> decide) rfl rfl rfl
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) args
  | widen k => exact widen_response k args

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
  cases entry <;> first
    | (rename_i k op; cases k <;> cases op)
    | (rename_i k; cases k)
  all_goals constructor <;> simp [Entry.signature,Entry.result,Entry.predicate,Entry.unary,Entry.output,Entry.input,
    integerBase,Signed.kind,WidenKind.intKind,Entry.unaryName,Order.comparison,StandardOrderResponse.predicate,integerComparePred,
    StandardOrderResponse.Kind.base,predicateIff,boolCond,PrimSig.tel,signatureTel,NamesWF,
    Ty.SourceScoped,Eff.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
    Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,Ty.RangesScoped,Tel.RangesScoped,rangesScopedTypes,Eff.RangesScoped,
    Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,Ty.HasKind,kindsTel,kindsList,kindsEff,
    TypeCtx.kinds,Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
    declaredEff,PrimSig.OperationWF,BinderTypes.TargetWF,Ty.TargetWF,atErrorType,Pred.Sorted,Pred.WF,Pred.VarsIn,
    Pred.Declared,Term.Declared,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,Ctx.Readable,Ctx.declarationSelf,
    Ty.NotContCore,Ty.HasSort,Ty.sort?,Ctx.extend,Ordinary,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,
    StandardOperatorArguments.signature,embedTy,IntKind.type,Comparison.Allowed]

/-- 型・行の実引数が空の具体化は、依存列の正規化である。 -/
theorem instantiated_nil (t : Tel) : instantiatedTel t [] [] = Tel.norm t := by
  have identity : typeEnvAt 0 [] [] = renEnv id := by
    change SubstEnv.mk _ _ _ _ = SubstEnv.mk _ _ _ _
    congr 1 <;> funext i <;> simp [typeEnvAt,renEnv]
  simp only [instantiatedTel,identity,Tel.bind,Tel.rawBind_id]

theorem signature_instance (P : Program) (entry : Entry) :
    SignatureInstance P [] [] (Tel.instR [] entry.signature.tel) [] [] [] := by
  have formed := (signature_scoped P entry).inst (rs := []) rfl (by simp)
  have ann := formed.2.2.2
  constructor
  · exact ann.wf
  · intro t ht; cases ht
  · exact ⟨rfl,by intro i t k ht _; cases ht⟩
  · intro e he; cases he
  · intro e he; cases he
  · rw [instantiated_nil]
    exact ⟨Tel.wf_norm ann.wf,Tel.sorted_norm ann.sorted,Tel.Declared.norm ann.declared⟩
  · intro t ht; cases ht
  · intro e he; cases he

end Benitoite.Release.Refinement.StandardOperatorPrecision
