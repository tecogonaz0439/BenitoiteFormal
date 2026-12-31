import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse
import Benitoite.Release.Refinement.StandardStructuralEqualityResponse

/-! # スカラーの等号と不等号の精密な別名

順序の比較の別名（`StandardOperatorPrecision`）と同じく、`=`・`<>` の被演算子がスカラーの型のとき、
演算子の表は `%<型>.equal.refined`・`%<型>.notEqual.refined` を選ぶ。表層の `E_Binary` は `=`・`<>` の
型引数を被演算子の型一つ（`Operator.typeArgs`）に決めるので、別名は使わない型パラメータを一つ持つ。
実引数の型は基の型で、型引数は読まない。応答は `%eq`・`%ne` の構造の等号の実δをそのまま使う。 -/
namespace Benitoite.Release.Refinement.StandardEqualityPrecision
open Benitoite.Interval StandardScalar

/-- 精密な等号を持つ十五のスカラーの型。順序の比較の十二の型に Boolean・String・Unit を加える。 -/
inductive Kind where
  | ordered (kind : StandardOrderResponse.Kind)
  | boolean | string | unit
  deriving DecidableEq

def Kind.base : Kind → BaseTy
  | .ordered k => k.base | .boolean => .boolean | .string => .string | .unit => .unit

def Kind.module : Kind → String
  | .ordered k => k.module | .boolean => "Boolean" | .string => "String" | .unit => "Unit"

/-- 篩の写しと同じ原子。整数の各幅と Byte は `eq`、ほかは `compare s`。 -/
def Kind.atom (kind : Kind) (op : Comparison) (left right : Term) : Pred :=
  match kind with
  | .ordered k => StandardOrderResponse.predicate k op left right
  | .boolean => .compare .boolean op left right
  | .string => .compare .string op left right
  | .unit => .compare .unit op left right

def Kind.sort : Kind → «Sort»
  | .ordered .character => .character | .ordered .float32 => .float32
  | .ordered .float64 => .float64 | .ordered .decimal => .decimal
  | .ordered _ => .integer
  | .boolean => .boolean | .string => .string | .unit => .unit

structure Entry where
  kind : Kind
  equal : Bool
  deriving DecidableEq

def Entry.comparison (entry : Entry) : Comparison := if entry.equal then .eq else .ne

/-- 多相の組込みの名前。応答はこの名前の構造の等号の実δである。 -/
def Entry.polymorphic (entry : Entry) : PrimName := if entry.equal then "%eq" else "%ne"

def Entry.original (entry : Entry) : PrimName :=
  "%" ++ entry.kind.module ++ (if entry.equal then ".equal" else ".notEqual")

def Entry.name (entry : Entry) : PrimName := entry.original ++ ".refined"

def Entry.predicate (entry : Entry) (left right : Term) : Pred :=
  predicateIff (boolCond (.var 0) true) (entry.kind.atom entry.comparison left right)

def Entry.result (entry : Entry) (left right : Term) : Ty :=
  .refined (.base .boolean) (entry.predicate left right)

/-- 型パラメータは一つで、実引数の型と結果の型は読まない。 -/
def Entry.signature (entry : Entry) : PrimSig :=
  ⟨[{}],0,["left","right"],[.base entry.kind.base,.base entry.kind.base],
    entry.result (.var 2) (.var 1),Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩

/-- 別名の応答は、同じ型引数と実引数を `%eq`・`%ne` の構造の等号の実δへ渡す。 -/
def Entry.delta (entry : Entry) (_ : PrimName) (ts : List Ty) (es : List Eff)
    (rs : List RangeExpr) (ws : List Val) : Option Outcome :=
  StandardStructuralEqualityResponse.delta entry.polymorphic ts es rs ws

def kinds : List Kind :=
  [.ordered .integer8,.ordered .integer16,.ordered .integer32,.ordered .integer64,
    .ordered .unsignedInteger16,.ordered .unsignedInteger32,.ordered .unsignedInteger64,
    .ordered .byte,.ordered .character,.ordered .float32,.ordered .float64,.ordered .decimal,
    .boolean,.string,.unit]

def entries : List Entry := kinds.flatMap (fun k => [⟨k,true⟩,⟨k,false⟩])

def dispatch (name : PrimName) : Option Entry := entries.find? (fun entry => name = entry.name)
def lookup (name : PrimName) : Option PrimSig := (dispatch name).map Entry.signature

def table (base : Builtins) : Builtins := {base with
  sig := lookup
  ioResponse := fun _ _ _ _ _ _ => False
  delta := fun name ts es rs ws => (dispatch name).bind (fun entry => entry.delta name ts es rs ws)}

theorem entries_count : entries.length = 30 := rfl
theorem entries_unique : (entries.map Entry.name).Pairwise (· ≠ ·) := by decide

theorem dispatch_name (entry : Entry) : dispatch entry.name = some entry := by
  obtain ⟨kind,equal⟩ := entry
  cases kind with
  | ordered k => cases k <;> cases equal <;> rfl
  | boolean | string | unit => cases equal <;> rfl

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 3000000 in
/-- 使わない型パラメータの具体化は、実引数の型と結果の型を変えない。 -/
theorem instantiated (entry : Entry) (T : Ty) :
    instantiatedTel (Tel.instR [] entry.signature.tel) [T] [] =
      .param "left" (.base entry.kind.base) (.param "right" (.base entry.kind.base)
        (.done (entry.result (.var 2) (.var 1)) Eff.empty)) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  obtain ⟨kind,equal⟩ := entry
  cases equal <;> cases kind <;> (try (rename_i k; cases k))
  all_goals simp [Entry.signature,Entry.result,Entry.predicate,Entry.comparison,Kind.atom,Kind.base,
    StandardOrderResponse.predicate,integerComparePred,predicateIff,boolCond,PrimSig.tel,signatureTel,
    instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,mapRangesTys,
    Eff.rawMapRanges,Tel.bind,Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,
    Eff.norm,Eff.empty,typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,emptyRange,
    predBind,termBind,termBind?,upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Ty.shiftV,StandardOrderResponse.Kind.base]

theorem base_core (kind : Kind) : (Ty.base kind.base).norm.core = .base kind.base := by
  cases kind <;> (try (rename_i k; cases k)) <;> rfl

theorem input_hasSort (kind : Kind) : (Ty.base kind.base).carrier.HasSort kind.sort := by
  cases kind <;> (try (rename_i k; cases k)) <;> rfl

set_option maxHeartbeats 3000000 in
theorem result_bind (entry : Entry) (θ : SubstEnv) (l r : Term) :
    (entry.result l r).bind θ =
      entry.result (termBind (upValues θ.values) l) (termBind (upValues θ.values) r) := by
  obtain ⟨kind,equal⟩ := entry
  cases equal <;> rcases kind with (k | _ | _ | _)
  all_goals (try cases k)
  all_goals simp [Entry.result,Entry.predicate,Entry.comparison,Kind.atom,
    StandardOrderResponse.predicate,integerComparePred,
    predicateIff,boolCond,Ty.bind,Ty.rawBind,Ty.norm,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,predBind,upValues]

/-- 依存する結果の注釈は、同じ実引数のtelを独立に検査した導出から得る。型引数は一つで読まない。 -/
theorem arguments {P B Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    (∃ T, ts = [T]) ∧ es = [] ∧ rs = [] ∧ e = Eff.empty ∧
    ∃ left right : Val, ∃ lt rt : Term,
      ws = [left,right] ∧
      HasTypeVQ P B Ψ Qempty [] [] [] left (.base entry.kind.base) ∧
      HasTypeVQ P B Ψ Qempty [] [] [] right (.base entry.kind.base) ∧
      left.toTerm? = some lt ∧ right.toTerm? = some rt ∧
      lt.Closed ∧ rt.Closed ∧ lt.HasSort [] entry.kind.sort ∧ rt.HasSort [] entry.kind.sort ∧
      a = entry.result lt rt := by
  have count := args.admissible.typeCount
  change ts.length = 1 at count
  obtain ⟨T,rfl⟩ : ∃ T, ts = [T] := by
    rcases ts with _ | ⟨T,_ | ⟨_,_⟩⟩
    · cases count
    · exact ⟨T,rfl⟩
    · simp at count
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have rs0 : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  have values := args.arguments
  rw [instantiated] at values
  cases values with
  | @param _ _ _ _ _ _ _ _ left _ _ _ _ hl rest =>
    obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := hl.represented (input_hasSort entry.kind)
    simp only [Tel.bind_param,Tel.bind_done,result_bind,StandardOperatorPrecision.base_bind,
      StandardOperatorPrecision.empty_bind,termBind_var,
      SubstEnv.up_values,upValues,Tel.argumentsEnv,valEnv,hlterm,Option.map_some,
      StandardOperatorPrecision.termBind_closed_eq hlclosed,Option.getD_some,Val.toTerm?] at rest
    cases rest with
    | @param _ _ _ _ _ _ _ _ right _ _ _ _ hr done =>
      obtain ⟨rt,hrterm,hrsort,hrclosed⟩ := hr.represented (input_hasSort entry.kind)
      simp only [Tel.bind_done,result_bind,StandardOperatorPrecision.empty_bind,termBind_var,upValues,
        Tel.argumentsEnv,valEnv,hrterm,Option.map_some,StandardOperatorPrecision.termBind_closed_eq hlclosed,
        StandardOperatorPrecision.termBind_closed_eq hrclosed,Option.getD_some] at done
      cases done
      exact ⟨⟨T,rfl⟩,rfl,rfl,rfl,left,right,lt,rt,rfl,hl,hr,hlterm,hrterm,
        hlclosed,hrclosed,hlsort,hrsort,rfl⟩

private theorem ieee_ne (f e x y : Nat) : ieeeCompare f e x y .ne = !ieeeCompare f e x y .eq := by
  unfold ieeeCompare
  split <;> simp [Comparison.fromEqLt]

/-- 同じ型の二つのスカラーの構造の比較は、篩の原子の閉じた評価と同じ真偽を返す。 -/
theorem reply_fact {P B Ψ} (kind : Kind) (equal : Bool) {left right : Val} {lt rt : Term}
    (hl : HasTypeVQ P B Ψ Qempty [] [] [] left (.base kind.base))
    (hr : HasTypeVQ P B Ψ Qempty [] [] [] right (.base kind.base))
    (hlt : left.toTerm? = some lt) (hrt : right.toTerm? = some rt) :
    ∃ value, StandardStructuralEqualityResponse.reply equal left right = .val (.const (.boolean value)) ∧
      (kind.atom (if equal then .eq else .ne) lt rt).evalWith (fun _ => none) = some value := by
  obtain ⟨c,rfl,_,hc⟩ := hl.canonical_scalar (base_core kind)
  obtain ⟨d,rfl,_,hd⟩ := hr.canonical_scalar (base_core kind)
  rcases kind with (k | _ | _ | _)
  all_goals (try cases k)
  all_goals cases c <;> simp [Const.type,Ty.norm,Ty.core,Kind.base,StandardOrderResponse.Kind.base] at hc
  all_goals cases d <;> simp [Const.type,Ty.norm,Ty.core,Kind.base,StandardOrderResponse.Kind.base] at hd
  all_goals simp only [Val.toTerm?,Option.some.injEq] at hlt hrt
  all_goals (subst hlt; subst hrt)
  all_goals cases equal
  all_goals simp +decide [Kind.atom,StandardOrderResponse.predicate,integerComparePred,Pred.evalWith,Pred.atomReady,
    Pred.atomValue,termReady,Term.observe,integerAs,observeAs,Observation.sort,Observation.compare,
    Comparison.fromEqLt,StandardStructuralEqualityResponse.reply,
    StandardListRemainingResponse.structuralEqual,StandardListRemainingResponse.snapshotDepth,
    StandardListRemainingResponse.equalityFuel,Val.toTerm?,Term.interpret,decide_eq_true_eq,ieee_ne]
  all_goals (try simp only [ieee_ne,Bool.not_not])
  all_goals first
    | rfl
    | exact Classical.em _
    | (rw [Bool.eq_iff_iff]; simp)
    | (simp only [decide_eq_true_eq,and_true,true_and,and_self]; exact Classical.em _)
    | (simp; done)
    | (cases (ieeeCompare _ _ _ _ _) <;> simp)

/-- 閉じた比較の真偽から、精密な結果の篩の閉じた証拠を作る。 -/
theorem equality_fact (entry : Entry) (left right : Term) (value : Bool)
    (hl : left.HasSort [] entry.kind.sort) (hr : right.HasSort [] entry.kind.sort)
    (hwl : left.Closed) (hwr : right.Closed)
    (evaluation : (entry.kind.atom entry.comparison left right).evalWith (fun _ => none) = some value) :
    Entails [] .empty [] [] ((entry.predicate left right).open (.boolean value)) := by
  obtain ⟨kind,equal⟩ := entry
  have hw : (kind.atom (if equal then .eq else .ne) left right).WF 0 := by
    rcases kind with (k | _ | _ | _)
    all_goals (try cases k)
    all_goals cases equal <;>
      simp_all [Kind.atom,StandardOrderResponse.predicate,integerComparePred,Pred.WF,Pred.VarsIn,Term.Closed,termWF]
  have hs : (kind.atom (if equal then .eq else .ne) left right).Sorted [] none := by
    rcases kind with (k | _ | _ | _)
    all_goals (try cases k)
    all_goals cases equal <;>
      simp_all +decide [Kind.atom,Kind.sort,StandardOrderResponse.predicate,integerComparePred,Pred.Sorted]
  have self : (boolCond (.boolean value) true).evalWith (fun _ => none) = some value := by
    cases value <;> rfl
  have iffEvaluation := predicateIff_eval self evaluation
  have opened : ((⟨kind,equal⟩ : Entry).predicate left right).open (.boolean value) =
      predicateIff (boolCond (.boolean value) true) (kind.atom (if equal then .eq else .ne) left right) := by
    rcases kind with (k | _ | _ | _)
    all_goals (try cases k)
    all_goals cases equal <;>
      simp [Entry.predicate,Entry.comparison,Kind.atom,StandardOrderResponse.predicate,integerComparePred,
        predicateIff,boolCond,Pred.open,predBind,StandardOperatorPrecision.termBind_closed_eq hwl,
        StandardOperatorPrecision.termBind_closed_eq hwr]
  rw [opened]
  have closed : (predicateIff (boolCond (.boolean value) true) (kind.atom (if equal then .eq else .ne) left right)).WF 0 := by
    simpa only [predicateIff,boolCond,Pred.WF,Pred.VarsIn,Term.VarsIn,true_and] using And.intro hw hw
  have sorted : (predicateIff (boolCond (.boolean value) true) (kind.atom (if equal then .eq else .ne) left right)).Sorted [] none := by
    simp [predicateIff,boolCond,Pred.Sorted,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,hs,Comparison.Allowed]
  exact .closed closed sorted (by simpa only [Pred.evalClosed,closed,sorted,and_self,ite_true,Entry.comparison] using iffEvaluation)

/-- 三十名の精密な等号の行は追加の信頼条件を持たず、全型付き実引数へ応答する。 -/
theorem response {P B Ψ ts es rs ws a e} (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ∃ out, entry.delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨⟨T,rfl⟩,rfl,rfl,rfl,left,right,lt,rt,rfl,hl,hr,hlt,hrt,hwl,hwr,hsl,hsr,rfl⟩ := arguments entry args
  obtain ⟨value,reply,evaluation⟩ := reply_fact entry.kind entry.equal hl hr hlt hrt
  have hdelta : entry.delta entry.name [T] [] [] [left,right] =
      some (StandardStructuralEqualityResponse.reply entry.equal left right) := by
    obtain ⟨kind,equal⟩ := entry
    cases equal <;> simp [Entry.delta,Entry.polymorphic,StandardStructuralEqualityResponse.delta]
  have ann := args.arguments.resultAnnotation
  have fact := equality_fact entry lt rt value hsl hsr hwl hwr (by
    simpa only [Entry.comparison] using evaluation)
  refine ⟨.val (.const (.boolean value)),by rw [hdelta,reply],?_,by intro σ _ _; trivial,by intro i; simp⟩
  exact ⟨.V_Refine₀ (.V_Const trivial) rfl rfl ann.sorted.2 ann.wf.2.1 fact trivial ann.declared.2,trivial⟩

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
  obtain ⟨kind,equal⟩ := entry
  rcases kind with (k | _ | _ | _)
  all_goals (try cases k)
  all_goals cases equal
  all_goals constructor <;> simp +decide [Entry.signature,Entry.result,Entry.predicate,Entry.comparison,Kind.atom,Kind.base,
    StandardOrderResponse.predicate,integerComparePred,
    StandardOrderResponse.Kind.base,predicateIff,boolCond,PrimSig.tel,signatureTel,NamesWF,
    Ty.SourceScoped,Eff.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
    Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,Ty.RangesScoped,Tel.RangesScoped,rangesScopedTypes,Eff.RangesScoped,
    Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,Ty.HasKind,kindsTel,kindsList,kindsEff,
    TypeCtx.kinds,Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
    declaredEff,PrimSig.OperationWF,BinderTypes.TargetWF,Ty.TargetWF,atErrorType,Pred.Sorted,Pred.WF,Pred.VarsIn,
    Pred.Declared,Term.Declared,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,Ctx.Readable,Ctx.declarationSelf,
    Ty.NotContCore,Ty.HasSort,Ty.sort?,Ctx.extend,Ordinary,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV]

set_option maxHeartbeats 4000000 in
/-- 型引数Integerで具体化した署名は、呼出しの型引数と結果の注釈の条件を満たす。型引数は読まない。 -/
theorem signature_instance (P : Program) (entry : Entry) :
    SignatureInstance P [] [] (Tel.instR [] entry.signature.tel) (entry.signature.tparams.map TParamDecl.kind)
      [.base .integer] [] := by
  have formed := (signature_scoped P entry).inst (rs := []) rfl (by simp)
  constructor
  · exact formed.2.2.2.wf
  · intro t ht; simp at ht; subst ht; exact ⟨by simp [Ty.WF], by trivial, by trivial⟩
  · refine ⟨rfl, ?_⟩
    intro i a k ha hk
    cases i with
    | zero =>
      simp at ha hk; subst ha
      obtain ⟨d, hd, rfl⟩ := hk
      simp [Entry.signature] at hd; subst hd
      exact ⟨by constructor, by simp [Ordinary]⟩
    | succ i => simp at ha
  · intro e he; cases he
  · intro e he; cases he
  · rw [instantiated]
    obtain ⟨kind,equal⟩ := entry
    rcases kind with (k | _ | _ | _)
    all_goals (try cases k)
    all_goals cases equal
    all_goals constructor <;> simp +decide [Entry.result,Entry.predicate,Entry.comparison,Kind.atom,Kind.base,
      StandardOrderResponse.predicate,integerComparePred,
      StandardOrderResponse.Kind.base,predicateIff,boolCond,
      Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
      Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
      declaredEff,Pred.Sorted,Pred.WF,Pred.VarsIn,
      Pred.Declared,Term.Declared,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,Ctx.Readable,Ctx.declarationSelf,
      Ty.HasSort,Ty.sort?,Ctx.extend,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,Ty.dependentFn,Comparison.Allowed,Ty.NotContCore]
  · intro t ht; simp at ht; subst ht; simp [Ty.RangesScoped]
  · intro e he; cases he

end Benitoite.Release.Refinement.StandardEqualityPrecision
