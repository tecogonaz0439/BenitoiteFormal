import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse
import Benitoite.Release.Refinement.StandardMapSet
import Benitoite.Release.Refinement.FieldRelations

/-! # 正規表現の述語 `String.isPattern`・`String.matches` の精密な行

二つの行は型引数を持たない。`String.isPattern` は一つの文字列を取り、結果の Boolean が
真であることと入力が正しいパターンであることとを結ぶ。`String.matches` は本文とパターンの
二つの文字列を取り、パターンの引数の型に正しいパターンであることの篩を置き、結果の Boolean が
真であることと全体の一致とを結ぶ。実行は正規表現の土台と同じ判定を使う。 -/
namespace Benitoite.Release.Refinement.StandardPatternResponse
open Benitoite.Interval StandardScalar

/-- 正しいパターンかどうかの結果の Boolean と原子が同値であることを表す。 -/
def isPatternPredicate (result text : Term) : Pred :=
  predicateIff (boolCond result true) (regexPatternAtom text)

/-- 全体の一致の結果の Boolean と原子が同値であることを表す。 -/
def matchesPredicate (result text pattern : Term) : Pred :=
  predicateIff (boolCond result true) (regexMatchAtom text pattern)

/-- `String.isPattern` の署名。型引数は持たず、一つの文字列を読む。 -/
def isPatternSignature : PrimSig :=
  ⟨[],0,["text"],[.base .string],
    .refined (.base .boolean) (isPatternPredicate (.var 0) (.var 1)),
    Eff.empty,(fun _ ts => ts = []),.pure,none,[],.untargeted⟩

/-- `String.matches` の署名。型引数は持たず、本文と篩付きのパターンを読む。 -/
def matchesSignature : PrimSig :=
  ⟨[],0,["text","pattern"],
    [.base .string, .refined (.base .string) (regexPatternAtom (.var 0))],
    .refined (.base .boolean) (matchesPredicate (.var 0) (.var 2) (.var 1)),
    Eff.empty,(fun _ ts => ts = []),.pure,none,[],.untargeted⟩

/-- `String.inspectPattern` の署名。型引数を持たず、位置と理由の番号を返す。 -/
def inspectSignature : PrimSig :=
  ⟨[],0,["text"],[.base .string],
    .data "Pair" [.base .integer, .base .integer],
    Eff.empty,(fun _ ts => ts = []),.pure,none,[],.untargeted⟩

/-- 位置と理由の番号を `Integer` の組にする。入らない位置は応答の誤りに残す。 -/
def inspectReply (s : String) : Outcome :=
  match Regex.inspect s with
  | (position, reason) =>
    match StandardScalar.integerConvert .integer64 position,
          StandardScalar.integerConvert .integer64 reason with
    | some p, some r =>
        .val (.con "Pair.Pair" [.base .integer, .base .integer]
          [.const (.integer p), .const (.integer r)])
    | _, _ => .err "length does not fit Integer"

/-- 三つの正規表現の行。 -/
inductive Entry where
  | isPattern | matches | inspectPattern
  deriving DecidableEq

def Entry.name : Entry → PrimName
  | .isPattern => "String.isPattern"
  | .matches => "String.matches"
  | .inspectPattern => "String.inspectPattern"

def Entry.signature : Entry → PrimSig
  | .isPattern => isPatternSignature
  | .matches => matchesSignature
  | .inspectPattern => inspectSignature

@[simp] theorem Entry.signature_isPattern : Entry.signature .isPattern = isPatternSignature := rfl
@[simp] theorem Entry.signature_matches : Entry.signature .matches = matchesSignature := rfl
@[simp] theorem Entry.signature_inspectPattern : Entry.signature .inspectPattern = inspectSignature := rfl

def entries : List Entry := [.isPattern,.matches,.inspectPattern]

def dispatch (name : PrimName) : Option Entry := entries.find? (fun entry => name = entry.name)
def lookup (name : PrimName) : Option PrimSig := (dispatch name).map Entry.signature

/-- 行の実行は、正しいパターンかどうか、全体の一致、位置と理由の番号をそのまま返す。 -/
def delta (name : PrimName) (ts : List Ty) (es : List Eff) (rs : List RangeExpr) (ws : List Val) : Option Outcome :=
  match name,ts,es,rs,ws with
  | "String.isPattern",[],[],[],[.const (.string p)] => some (.val (.const (.boolean (Regex.isValidPattern p))))
  | "String.matches",[],[],[],[.const (.string s),.const (.string p)] =>
      some (.val (.const (.boolean (Regex.matchesPattern p s))))
  | "String.inspectPattern",[],[],[],[.const (.string s)] => some (inspectReply s)
  | _,_,_,_,_ => none

def table (base : Builtins) : Builtins := {base with
  sig := lookup
  ioResponse := fun _ _ _ _ _ _ => False
  delta := fun name ts es rs ws => delta name ts es rs ws}

theorem entries_count : entries.length = 3 := rfl
theorem entries_unique : (entries.map Entry.name).Pairwise (· ≠ ·) := by decide

theorem dispatch_name (entry : Entry) : dispatch entry.name = some entry := by
  cases entry <;> rfl

theorem lookup_name (entry : Entry) : lookup entry.name = some entry.signature := by
  simp only [lookup,dispatch_name,Option.map_some,Entry.signature]

/-- 型引数の無い署名の具体化は、実引数の型と結果の型を変えない。 -/
def Entry.result (entry : Entry) (text pattern : Term) : Ty :=
  match entry with
  | .isPattern => .refined (.base .boolean) (isPatternPredicate (.var 0) text)
  | .matches => .refined (.base .boolean) (matchesPredicate (.var 0) text pattern)
  | .inspectPattern => .data "Pair" [.base .integer, .base .integer]

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
theorem isPattern_instantiated :
    instantiatedTel (Tel.instR [] isPatternSignature.tel) [] [] =
      .param "text" (.base .string)
        (.done (Entry.result .isPattern (.var 1) (.var 1)) Eff.empty) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  simp [isPatternSignature,Entry.result,isPatternPredicate,predicateIff,boolCond,
    regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
    PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,
    Tel.rawMapRanges,Ty.rawMapRanges,mapRangesTys,Eff.rawMapRanges,Tel.bind,Tel.rawBind,
    Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,emptyRange,predBind,
    termBind,termBind?,bindSlots,slotBind,upValues,Ty.refineNorm,Ty.packRefinements,
    Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,Ty.core,Ty.shiftV]

set_option maxHeartbeats 4000000 in
theorem matches_instantiated :
    instantiatedTel (Tel.instR [] matchesSignature.tel) [] [] =
      .param "text" (.base .string)
        (.param "pattern" (.refined (.base .string) (regexPatternAtom (.var 0)))
          (.done (Entry.result .matches (.var 2) (.var 1)) Eff.empty)) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  simp [matchesSignature,Entry.result,matchesPredicate,predicateIff,boolCond,
    regexMatchAtom,regexMatchAtomForm,regexMatchTerm,regexMatchSig,
    regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
    PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,
    Tel.rawMapRanges,Ty.rawMapRanges,mapRangesTys,Eff.rawMapRanges,Tel.bind,Tel.rawBind,
    Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,emptyRange,predBind,
    termBind,termBind?,bindSlots,slotBind,upValues,Ty.refineNorm,Ty.packRefinements,
    Ty.refinementPredicates,Pred.conjuncts,Pred.ofConjuncts,Ty.core,Ty.shiftV]

set_option maxHeartbeats 4000000 in
theorem inspect_instantiated :
    instantiatedTel (Tel.instR [] inspectSignature.tel) [] [] =
      .param "text" (.base .string)
        (.done (Entry.result .inspectPattern (.var 1) (.var 1)) Eff.empty) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  simp [inspectSignature,Entry.result,PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,
    Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,mapRangesTys,Eff.rawMapRanges,
    Tel.bind,Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,
    Eff.empty,typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,emptyRange,predBind,
    termBind,termBind?,bindSlots,slotBind,upValues,Ty.shiftV]

theorem instantiated (entry : Entry) :
    instantiatedTel (Tel.instR [] entry.signature.tel) [] [] =
      match entry with
      | .isPattern => .param "text" (.base .string)
          (.done (Entry.result .isPattern (.var 1) (.var 1)) Eff.empty)
      | .matches => .param "text" (.base .string)
          (.param "pattern" (.refined (.base .string) (regexPatternAtom (.var 0)))
            (.done (Entry.result .matches (.var 2) (.var 1)) Eff.empty))
      | .inspectPattern => .param "text" (.base .string)
          (.done (Entry.result .inspectPattern (.var 1) (.var 1)) Eff.empty) := by
  cases entry
  · exact isPattern_instantiated
  · exact matches_instantiated
  · exact inspect_instantiated

set_option maxHeartbeats 3000000 in
private theorem regexMatchAtomSlots_some (text pattern : Term) :
    regexMatchAtomSlots (some text) (some pattern) = regexMatchAtom text pattern := rfl

private theorem regexPatternAtomSlots_some (pattern : Term) :
    regexPatternAtomSlots (some pattern) = regexPatternAtom pattern := rfl

/-- 結果の型の束縛は、全体の置換の像と一致する。 -/
theorem result_bind_total (entry : Entry) (θ : SubstEnv) (text pattern : Term)
    (hθ : ∀ i, (upValues θ.values i).isSome = true) :
    (entry.result text pattern).bind θ =
      entry.result (termBind (upValues θ.values) text)
        (termBind (upValues θ.values) pattern) := by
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
  cases entry
  · simp only [Entry.result,isPatternPredicate,predicateIff,predicateIff_bind,
      boolCond,regexMatchAtom_bind,regexPatternAtom_bind,regexMatchAtomSlots_some,
      regexPatternAtomSlots_some,termBind_var,termBind_boolean,termBind_string,termBind_app,
      bindSlots,slotBind,upValues,hsome,Option.getD_some,List.nil_append,Ty.bind,Ty.rawBind,
      Ty.norm,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
      Pred.ofConjuncts,Ty.core,predBind]
  · simp only [Entry.result,matchesPredicate,predicateIff,predicateIff_bind,
      boolCond,regexMatchAtom_bind,regexPatternAtom_bind,regexMatchAtomSlots_some,
      regexPatternAtomSlots_some,termBind_var,termBind_boolean,termBind_string,termBind_app,
      bindSlots,slotBind,upValues,hsome,Option.getD_some,List.nil_append,Ty.bind,Ty.rawBind,
      Ty.norm,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
      Pred.ofConjuncts,Ty.core,predBind]
  · simp [Entry.result,Ty.bind,Ty.rawBind,Ty.norm,Ty.normTys,rawBindTys]

private theorem string_shape {P B Ψ v} (h : HasTypeVQ P B Ψ Qempty [] [] [] v (.base .string)) :
    ∃ s : String, v = .const (.string s) := by
  obtain ⟨c, rfl, _, tag⟩ := h.canonical_scalar rfl
  cases c <;> cases tag
  exact ⟨_, rfl⟩

private theorem base_string_typing {P B Ψ Q C Γ Φ v p}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v (.refined (.base .string) p)) :
    HasTypeVQ P B Ψ Q C Γ Φ v (.base .string) :=
  .V_Sub₀ h .forget (by trivial) (by trivial) (by trivial)

private theorem base_string_hasSort : (Ty.base .string).carrier.HasSort .string := rfl

private theorem string_term_eq {s : String} {v : Val} {t : Term}
    (hv : v = .const (.string s)) (ht : v.toTerm? = some t) : t = .string s := by
  subst hv
  simp only [Val.toTerm?,Option.some.injEq] at ht
  exact ht.symm

theorem pattern_type_bind (θ : SubstEnv) :
    Ty.bind θ (.refined (.base .string) (regexPatternAtom (.var 0))) =
      .refined (.base .string) (regexPatternAtom (.var 0)) := by
  rfl

private theorem upValues_argumentsEnv {v : Val} (hv : v.toTerm?.isSome = true) :
    ∀ i, (upValues ((Tel.argumentsEnv v).values) i).isSome = true := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upValues]
    cases i with
    | zero => simp [Tel.argumentsEnv,valEnv,hv]
    | succ j => simp [Tel.argumentsEnv,valEnv,Val.toTerm?]

private theorem upValues_argumentsEnv_up {v : Val} (hv : v.toTerm?.isSome = true) :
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

/-- 一引数の行の全引数は、文字列の値一つである。 -/
theorem isPattern_arguments {P B Ψ ts es rs ws a e}
    (args : BuiltinArgs P B Ψ "String.isPattern" isPatternSignature ts es rs ws a e) :
    ts = [] ∧ es = [] ∧ rs = [] ∧ e = Eff.empty ∧
    ∃ text : Val, ∃ lt : Term,
      ws = [text] ∧
      HasTypeVQ P B Ψ Qempty [] [] [] text (.base .string) ∧
      text.toTerm? = some lt ∧ lt.Closed ∧ lt.HasSort [] .string ∧
      a = Entry.result .isPattern lt lt := by
  have ts0 : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have rs0 : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst ts; subst es; subst rs
  have values := args.arguments
  rw [isPattern_instantiated] at values
  cases values with
  | @param _ _ _ _ _ _ _ _ text _ _ _ _ htext rest =>
    obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := htext.represented base_string_hasSort
    have hlSome : text.toTerm?.isSome = true := by simp [hlterm]
    have hR := result_bind_total .isPattern (Tel.argumentsEnv text) (.var 1) (.var 1)
      (upValues_argumentsEnv hlSome)
    have hterm : termBind (upValues (Tel.argumentsEnv text).values) (Term.var 1) = lt := by
      rw [termBind_var]
      simp only [SubstEnv.up_values, upValues, Tel.argumentsEnv, valEnv, Val.toTerm?, hlterm,
        Option.map_some, Option.getD_some]
      simp only [StandardOperatorPrecision.termBind_closed_eq hlclosed]
    simp only [Tel.bind_done,StandardOperatorPrecision.empty_bind] at rest
    rw [hR, hterm] at rest
    cases rest with
    | done ret =>
      exact ⟨rfl,rfl,rfl,rfl,text,lt,rfl,htext,hlterm,hlclosed,hlsort,rfl⟩

/-- `String.inspectPattern` の全引数は、文字列の値一つである。 -/
theorem inspect_arguments {P B Ψ ts es rs ws a e}
    (args : BuiltinArgs P B Ψ "String.inspectPattern" inspectSignature ts es rs ws a e) :
    ts = [] ∧ es = [] ∧ rs = [] ∧ e = Eff.empty ∧
    ∃ text : Val, ∃ lt : Term,
      ws = [text] ∧
      HasTypeVQ P B Ψ Qempty [] [] [] text (.base .string) ∧
      text.toTerm? = some lt ∧ lt.Closed ∧ lt.HasSort [] .string ∧
      a = Entry.result .inspectPattern lt lt := by
  have ts0 : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have rs0 : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst ts; subst es; subst rs
  have values := args.arguments
  rw [inspect_instantiated] at values
  cases values with
  | @param _ _ _ _ _ _ _ _ text _ _ _ _ htext rest =>
    obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := htext.represented base_string_hasSort
    have hlSome : text.toTerm?.isSome = true := by simp [hlterm]
    have hR := result_bind_total .inspectPattern (Tel.argumentsEnv text) (.var 1) (.var 1)
      (upValues_argumentsEnv hlSome)
    have hterm : termBind (upValues (Tel.argumentsEnv text).values) (Term.var 1) = lt := by
      rw [termBind_var]
      simp only [SubstEnv.up_values, upValues, Tel.argumentsEnv, valEnv, Val.toTerm?, hlterm,
        Option.map_some, Option.getD_some]
      simp only [StandardOperatorPrecision.termBind_closed_eq hlclosed]
    simp only [Tel.bind_done,StandardOperatorPrecision.empty_bind] at rest
    rw [hR, hterm] at rest
    cases rest with
    | done ret =>
      exact ⟨rfl,rfl,rfl,rfl,text,lt,rfl,htext,hlterm,hlclosed,hlsort,rfl⟩

/-- 二引数の行の全引数は、本文とパターンの文字列の値である。 -/
theorem matches_arguments {P B Ψ ts es rs ws a e}
    (args : BuiltinArgs P B Ψ "String.matches" matchesSignature ts es rs ws a e) :
    ts = [] ∧ es = [] ∧ rs = [] ∧ e = Eff.empty ∧
    ∃ text pattern : Val, ∃ lt rt : Term,
      ws = [text,pattern] ∧
      HasTypeVQ P B Ψ Qempty [] [] [] text (.base .string) ∧
      HasTypeVQ P B Ψ Qempty [] [] [] pattern (.base .string) ∧
      text.toTerm? = some lt ∧ pattern.toTerm? = some rt ∧
      lt.Closed ∧ rt.Closed ∧ lt.HasSort [] .string ∧ rt.HasSort [] .string ∧
      a = Entry.result .matches lt rt := by
  have ts0 : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have rs0 : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst ts; subst es; subst rs
  have values := args.arguments
  rw [matches_instantiated] at values
  cases values with
  | @param _ _ _ _ _ _ _ _ text _ _ _ _ htext rest =>
    obtain ⟨lt,hlterm,hlsort,hlclosed⟩ := htext.represented base_string_hasSort
    have hlSome : text.toTerm?.isSome = true := by simp [hlterm]
    have hR1 := result_bind_total .matches (Tel.argumentsEnv text).up (.var 2) (.var 1)
      (upValues_argumentsEnv_up hlSome)
    have hleft2 : termBind (upValues ((Tel.argumentsEnv text).up.values)) (Term.var 2) = lt := by
      rw [termBind_var]
      simp only [SubstEnv.up_values, upValues, Tel.argumentsEnv, valEnv, Val.toTerm?, hlterm,
        Option.map_some, Option.getD_some]
      simp only [StandardOperatorPrecision.termBind_closed_eq hlclosed]
    have hleft1 : termBind (upValues ((Tel.argumentsEnv text).up.values)) (Term.var 1) =
        Term.var 1 := by
      rw [termBind_var]
      simp only [SubstEnv.up_values, upValues, Tel.argumentsEnv, valEnv, Val.toTerm?,
        Option.map_some, Option.getD_some]
      rw [termBind_var]
      simp
    simp only [Tel.bind_param,pattern_type_bind] at rest
    rw [Tel.bind_done, hR1, hleft2, hleft1, StandardOperatorPrecision.empty_bind] at rest
    cases rest with
    | @param _ _ _ _ _ _ _ _ pattern _ _ _ _ hpattern done =>
      have hpatternBase : HasTypeVQ P B Ψ Qempty [] [] [] pattern (.base .string) :=
        base_string_typing hpattern
      obtain ⟨rt,hrterm,hrt_sort,hrclosed⟩ := hpatternBase.represented base_string_hasSort
      have hrSome : pattern.toTerm?.isSome = true := by simp [hrterm]
      simp only [Tel.bind_done,StandardOperatorPrecision.empty_bind] at done
      have hR2 := result_bind_total .matches (Tel.argumentsEnv pattern) lt (.var 1)
        (upValues_argumentsEnv hrSome)
      rw [hR2] at done
      have hrightlt : termBind (upValues (Tel.argumentsEnv pattern).values) lt = lt :=
        StandardOperatorPrecision.termBind_closed_eq hlclosed _
      have hright1 : termBind (upValues (Tel.argumentsEnv pattern).values) (Term.var 1) = rt := by
        rw [termBind_var]
        simp only [upValues, Tel.argumentsEnv, valEnv, Val.toTerm?, hrterm, Option.map_some,
          Option.getD_some]
        simp only [StandardOperatorPrecision.termBind_closed_eq hrclosed]
      rw [hrightlt, hright1] at done
      cases done
      exact ⟨rfl,rfl,rfl,rfl,text,pattern,lt,rt,rfl,htext,hpatternBase,hlterm,hrterm,
        hlclosed,hrclosed,hlsort,hrt_sort,rfl⟩

/-! ## 閉じた原子の値 -/

private theorem regexPatternAtom_string_ready (pattern : String) :
    (regexPatternAtom (.string pattern)).atomReady (fun _ => none) = true := by
  simp [regexPatternAtom,regexPatternAtomForm,Pred.atomReady,termReady,Comparison.Allowed,
    regexPatternAtomForm,regexPatternTerm,regexPatternSig,RegexAtomForm.comparison,
    RegexAtomForm.constant,Term.observe,observeApp,observeAppArgs,LogicBuiltin.eval,
    Observation.sort,SortSlot.viewSort,decide_eq_true_eq]
  rfl

private theorem regexPatternAtom_string_evalWith (pattern : String) :
    (regexPatternAtom (.string pattern)).evalWith (fun _ => none) =
      some (Regex.isValidPattern pattern) := by
  cases h : Regex.isValidPattern pattern
  · simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      RegexAtomForm.comparison,RegexAtomForm.constant,Pred.evalWith,Pred.atomReady,
      Pred.atomValue,termReady,Term.observe,observeApp,observeAppArgs,Term.interpret,
      SymbolModel.applyRef,LogicBuiltin.eval,symArgs,Observation.alignTo,Observation.default,
      Observation.compare,Comparison.fromEqLt,Observation.sort,SortSlot.viewSort,
      SortSlot.resolve,observeAs,h]
  · simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      RegexAtomForm.comparison,RegexAtomForm.constant,Pred.evalWith,Pred.atomReady,
      Pred.atomValue,termReady,Term.observe,observeApp,observeAppArgs,Term.interpret,
      SymbolModel.applyRef,LogicBuiltin.eval,symArgs,Observation.alignTo,Observation.default,
      Observation.compare,Comparison.fromEqLt,Observation.sort,SortSlot.viewSort,
      SortSlot.resolve,observeAs,h]

private theorem regexMatchAtom_string_evalWith (text pattern : String) :
    (regexMatchAtom (.string text) (.string pattern)).evalWith (fun _ => none) =
      some (Regex.matchesPattern pattern text) := by
  cases h : Regex.matchesPattern pattern text
  · simp [regexMatchAtom,regexMatchAtomForm,regexMatchTerm,regexMatchSig,
      RegexAtomForm.comparison,RegexAtomForm.constant,Pred.evalWith,Pred.atomReady,
      Pred.atomValue,termReady,Term.observe,observeApp,observeAppArgs,Term.interpret,
      SymbolModel.applyRef,LogicBuiltin.eval,symArgs,Observation.alignTo,Observation.default,
      Observation.compare,Comparison.fromEqLt,Observation.sort,SortSlot.viewSort,
      SortSlot.resolve,observeAs,h]
  · simp [regexMatchAtom,regexMatchAtomForm,regexMatchTerm,regexMatchSig,
      RegexAtomForm.comparison,RegexAtomForm.constant,Pred.evalWith,Pred.atomReady,
      Pred.atomValue,termReady,Term.observe,observeApp,observeAppArgs,Term.interpret,
      SymbolModel.applyRef,LogicBuiltin.eval,symArgs,Observation.alignTo,Observation.default,
      Observation.compare,Comparison.fromEqLt,Observation.sort,SortSlot.viewSort,
      SortSlot.resolve,observeAs,h]

/-- 正しいパターンの文字列の定数は、正しいパターンであることの篩の型を持つ。 -/
theorem validPattern_typed {P B Ψ} (pattern : String)
    (valid : Regex.isValidPattern pattern = true) :
    HasTypeVQ P B Ψ Qempty [] [] [] (.const (.string pattern))
      (.refined (.base .string) (regexPatternAtom (.var 0))) := by
  have heval : ((regexPatternAtom (.var 0)).open (.string pattern)).evalWith
      (fun _ => none) = some true := by
    rw [show (regexPatternAtom (.var 0)).open (.string pattern) =
        regexPatternAtom (.string pattern) from rfl, regexPatternAtom_string_evalWith, valid]
  have hopen : (regexPatternAtom (.var 0)).open (.string pattern) =
      regexPatternAtom (.string pattern) := rfl
  have heval' : (regexPatternAtom (.string pattern)).evalWith (fun _ => none) = some true := by
    rw [regexPatternAtom_string_evalWith, valid]
  refine .V_Refine₀ (.V_Const trivial) (by rfl) (by rfl) ?_ ?_ ?_ (by trivial) ?_
  · simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      RegexAtomForm.comparison,RegexAtomForm.constant,Pred.Sorted,Term.HasSort,Term.Shape,
      Term.References,Term.VarsIn,varsInSlots,varsInSlot,Comparison.Allowed,Ctx.extend,
      Ctx.Readable,Ordinary,Ty.core,Ty.sort?,Ty.HasSort]
  · simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot]
  · apply Entails.closed
    · rw [hopen]
      simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
        Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot]
    · rw [hopen]
      simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
        RegexAtomForm.comparison,RegexAtomForm.constant,Pred.Sorted,Term.HasSort,Term.Shape,
        Term.References,Term.VarsIn,varsInSlots,varsInSlot,Comparison.Allowed]
    · rw [hopen]
      have hw : (regexPatternAtom (.string pattern)).WF 0 := by
        simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
          Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot]
      have hs : (regexPatternAtom (.string pattern)).Sorted [] none := by
        simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
          RegexAtomForm.comparison,RegexAtomForm.constant,Pred.Sorted,Term.HasSort,Term.Shape,
          Term.References,Term.VarsIn,varsInSlots,varsInSlot,Comparison.Allowed]
      simpa only [Pred.evalClosed,hw,hs,and_self,ite_true] using heval'
  · simp [regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      Pred.Declared,Term.Declared,declaredSlot,declaredSlots,Ctx.declarationSelf,Ctx.extend,
      Ctx.Readable,Ordinary,Ty.core,Ty.shiftV]

/-- 正しいパターンかどうかの事実は、結果の真偽と原子の値から閉じた評価で示す。 -/
theorem isPattern_fact (pattern : String) :
    Entails [] .empty [] [] ((isPatternPredicate (.var 0) (.string pattern)).open
      (.boolean (Regex.isValidPattern pattern))) := by
  have heval := regexPatternAtom_string_evalWith pattern
  have hself : (boolCond (.boolean (Regex.isValidPattern pattern)) true).evalWith (fun _ => none) =
      some (Regex.isValidPattern pattern) := by
    cases Regex.isValidPattern pattern <;> rfl
  have iff := predicateIff_eval hself heval
  have hopen : (isPatternPredicate (.var 0) (.string pattern)).open
        (.boolean (Regex.isValidPattern pattern)) =
      predicateIff (boolCond (.boolean (Regex.isValidPattern pattern)) true)
        (regexPatternAtom (.string pattern)) := by
    rfl
  rw [hopen]
  have hw : (predicateIff (boolCond (.boolean (Regex.isValidPattern pattern)) true)
        (regexPatternAtom (.string pattern))).WF 0 := by
    simp [predicateIff,boolCond,regexPatternAtom,regexPatternAtomForm,regexPatternTerm,
      regexPatternSig,Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot]
  have hs : (predicateIff (boolCond (.boolean (Regex.isValidPattern pattern)) true)
        (regexPatternAtom (.string pattern))).Sorted [] none := by
    simp [predicateIff,boolCond,regexPatternAtom,regexPatternAtomForm,regexPatternTerm,
      regexPatternSig,RegexAtomForm.comparison,RegexAtomForm.constant,Pred.Sorted,Term.HasSort,
      Term.Shape,Term.References,Term.VarsIn,varsInSlots,varsInSlot,Comparison.Allowed]
  apply Entails.closed hw hs
  simpa only [Pred.evalClosed,hw,hs,and_self,ite_true] using iff

/-- 全体の一致の事実は、結果の真偽と原子の値から閉じた評価で示す。 -/
theorem matches_fact (text pattern : String) :
    Entails [] .empty [] [] ((matchesPredicate (.var 0) (.string text) (.string pattern)).open
      (.boolean (Regex.matchesPattern pattern text))) := by
  have heval := regexMatchAtom_string_evalWith text pattern
  have hself : (boolCond (.boolean (Regex.matchesPattern pattern text)) true).evalWith
      (fun _ => none) = some (Regex.matchesPattern pattern text) := by
    cases Regex.matchesPattern pattern text <;> rfl
  have iff := predicateIff_eval hself heval
  have hopen : (matchesPredicate (.var 0) (.string text) (.string pattern)).open
        (.boolean (Regex.matchesPattern pattern text)) =
      predicateIff (boolCond (.boolean (Regex.matchesPattern pattern text)) true)
        (regexMatchAtom (.string text) (.string pattern)) := by
    rfl
  rw [hopen]
  have hw : (predicateIff (boolCond (.boolean (Regex.matchesPattern pattern text)) true)
        (regexMatchAtom (.string text) (.string pattern))).WF 0 := by
    simp [predicateIff,boolCond,regexMatchAtom,regexMatchAtomForm,regexMatchTerm,
      regexMatchSig,Pred.WF,Pred.VarsIn,Term.VarsIn,varsInSlots,varsInSlot]
  have hs : (predicateIff (boolCond (.boolean (Regex.matchesPattern pattern text)) true)
        (regexMatchAtom (.string text) (.string pattern))).Sorted [] none := by
    simp [predicateIff,boolCond,regexMatchAtom,regexMatchAtomForm,regexMatchTerm,
      regexMatchSig,RegexAtomForm.comparison,RegexAtomForm.constant,Pred.Sorted,Term.HasSort,
      Term.Shape,Term.References,Term.VarsIn,varsInSlots,varsInSlot,Comparison.Allowed]
  apply Entails.closed hw hs
  simpa only [Pred.evalClosed,hw,hs,and_self,ite_true] using iff

/-- 正しいパターンかどうかの行の応答。 -/
theorem isPattern_response {P B Ψ ts es rs ws a e}
    (args : BuiltinArgs P B Ψ "String.isPattern" isPatternSignature ts es rs ws a e) :
    ∃ out, delta "String.isPattern" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨rfl,rfl,rfl,rfl,text,lt,rfl,htext,hlterm,hlclosed,hlsort,ha⟩ := isPattern_arguments args
  subst a
  obtain ⟨s, htextEq⟩ := string_shape htext
  have hltEq : lt = .string s := string_term_eq htextEq hlterm
  subst text; subst lt
  have ann := args.arguments.resultAnnotation
  have fact := isPattern_fact s
  refine ⟨.val (.const (.boolean (Regex.isValidPattern s))), by simp [delta], ?_,
    by intro σ _ _; trivial, by intro i; simp⟩
  exact ⟨.V_Refine₀ (.V_Const trivial) (by rfl) rfl ann.sorted.2 ann.wf.2.1 fact trivial
    ann.declared.2, trivial⟩

/-- 全体の一致の行の応答。 -/
theorem matches_response {P B Ψ ts es rs ws a e}
    (args : BuiltinArgs P B Ψ "String.matches" matchesSignature ts es rs ws a e) :
    ∃ out, delta "String.matches" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨rfl,rfl,rfl,rfl,text,pattern,lt,rt,rfl,htext,hpattern,hlterm,hrterm,hlclosed,hrclosed,
    hlsort,hrt_sort,ha⟩ := matches_arguments args
  subst a
  obtain ⟨s, htextEq⟩ := string_shape htext
  obtain ⟨p, hpatternEq⟩ := string_shape hpattern
  have hltEq : lt = .string s := string_term_eq htextEq hlterm
  have hrtEq : rt = .string p := string_term_eq hpatternEq hrterm
  subst text; subst pattern; subst lt; subst rt
  have ann := args.arguments.resultAnnotation
  have fact := matches_fact s p
  refine ⟨.val (.const (.boolean (Regex.matchesPattern p s))), by simp [delta], ?_,
    by intro σ _ _; trivial, by intro i; simp⟩
  exact ⟨.V_Refine₀ (.V_Const trivial) (by rfl) rfl ann.sorted.2 ann.wf.2.1 fact trivial
    ann.declared.2, trivial⟩

set_option maxHeartbeats 2000000 in
/-- `String.inspectPattern` の行の応答。位置と理由の番号を Integer の組で返す。 -/
theorem inspect_response {P B Ψ ts es rs ws a e} (decls : StandardCollections.MapSetDeclarations P)
    (args : BuiltinArgs P B Ψ "String.inspectPattern" inspectSignature ts es rs ws a e) :
    ∃ out, delta "String.inspectPattern" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨rfl,rfl,rfl,rfl,text,lt,rfl,htext,hlterm,hlclosed,hlsort,ha⟩ := inspect_arguments args
  subst a
  obtain ⟨s, htextEq⟩ := string_shape htext
  have hltEq : lt = .string s := string_term_eq htextEq hlterm
  subst text; subst lt
  unfold delta inspectReply
  cases hinspect : Regex.inspect s with
  | mk position reason =>
    cases hp : StandardScalar.integerConvert .integer64 position with
    | none =>
      refine ⟨.err "length does not fit Integer", by simp [hinspect,hp], trivial,
        by intro σ _ _; trivial, by intro i; simp⟩
    | some pv =>
      cases hr : StandardScalar.integerConvert .integer64 reason with
      | none =>
        refine ⟨.err "length does not fit Integer", by simp [hinspect,hp,hr], trivial,
          by intro σ _ _; trivial, by intro i; simp⟩
      | some rv =>
        let pair : Val := .con "Pair.Pair" [.base .integer, .base .integer]
          [.const (.integer pv), .const (.integer rv)]
        have kinded : TypeArgsKinded P [] [.base .integer, .base .integer] [.value, .value] := by
          refine ⟨rfl, ?_⟩
          intro i a k ha hk
          rcases i with _ | _ | i <;> simp at ha hk
          all_goals (subst ha; subst hk; exact ⟨trivial, fun _ => by simp [Ty.core]⟩)
        have intAnn : Ty.Annotation P [] [] (.base .integer) := ⟨trivial,trivial,trivial⟩
        have typed : HasTypeVQ P B Ψ Qempty [] [] [] pair
            (.data "Pair" [.base .integer, .base .integer]) :=
          StandardCollections.pair_typed decls intAnn intAnn kinded (.V_Const trivial) (.V_Const trivial)
        refine ⟨.val pair, by simp [hinspect,hp,hr,pair], ⟨typed, ?_⟩, ?_, by intro i; simp⟩
        · simp [pair, Val.Ground, Val.ClosedAt, Val.ClosedList, Ty.WF]
        · intro σ _ _; simp [pair, Outcome.Adequate, Val.Adequate, adequateVals]

/-- 三つの行は、内容の証拠を持つ位置引数の組を除き、追加の信頼条件を持たない。 -/
theorem response {P B Ψ ts es rs ws a e} (decls : StandardCollections.MapSetDeclarations P) (entry : Entry)
    (args : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ws a e) :
    ∃ out, delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  cases entry
  · exact isPattern_response args
  · exact matches_response args
  · exact inspect_response decls args

theorem table_response {P base Ψ ts es rs ws a e} (decls : StandardCollections.MapSetDeclarations P) (entry : Entry)
    (args : BuiltinArgs P (table base) Ψ entry.name entry.signature ts es rs ws a e) :
    (table base).sig entry.name = some entry.signature ∧
    ∃ out, (table base).delta entry.name ts es rs ws = some out ∧
      Outcome.Typed P (table base) Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  obtain ⟨out,delta,typed,adequate,nonexit⟩ := response decls entry args
  exact ⟨lookup_name entry,out,by simpa only [table] using delta,typed,adequate,nonexit⟩

set_option maxHeartbeats 4000000 in
/-- 精密な署名は、追加の宣言や仮定を使わず形成される。 -/
theorem signature_scoped (P : Program) (pairDecl : P.DataArity "Pair" 2)
    (pairTy : TyCon.arity P (.data "Pair") = some 2) (entry : Entry) :
    PrimSig.Scoped P entry.signature := by
  cases entry
  · constructor <;> simp +decide [Entry.signature,isPatternSignature,isPatternPredicate,
      predicateIff,boolCond,regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      PrimSig.tel,signatureTel,NamesWF,
      Ty.SourceScoped,Eff.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
      Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,Ty.RangesScoped,Tel.RangesScoped,
      rangesScopedTypes,Eff.RangesScoped,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
      Ty.HasKind,kindsTel,kindsList,kindsEff,TypeCtx.kinds,Tel.Sorted,Ty.Sorted,sortedTys,
      sortedEff,Tel.Declared,Ty.Declared,declaredTys,declaredEff,PrimSig.OperationWF,
      BinderTypes.TargetWF,Ty.TargetWF,atErrorType,Pred.Sorted,Pred.WF,Pred.VarsIn,
      Pred.Declared,Term.Declared,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,
      Ctx.Readable,Ctx.declarationSelf,Ty.NotContCore,Ty.HasSort,Ty.sort?,Ctx.extend,Ordinary,
      Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,declaredSlot,declaredSlots]
  · constructor <;> simp +decide [Entry.signature,matchesSignature,matchesPredicate,
      predicateIff,boolCond,regexMatchAtom,regexMatchAtomForm,regexMatchTerm,regexMatchSig,
      regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
      PrimSig.tel,signatureTel,NamesWF,
      Ty.SourceScoped,Eff.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
      Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,Ty.RangesScoped,Tel.RangesScoped,
      rangesScopedTypes,Eff.RangesScoped,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
      Ty.HasKind,kindsTel,kindsList,kindsEff,TypeCtx.kinds,Tel.Sorted,Ty.Sorted,sortedTys,
      sortedEff,Tel.Declared,Ty.Declared,declaredTys,declaredEff,PrimSig.OperationWF,
      BinderTypes.TargetWF,Ty.TargetWF,atErrorType,Pred.Sorted,Pred.WF,Pred.VarsIn,
      Pred.Declared,Term.Declared,Term.HasSort,Term.Shape,Term.References,Term.VarsIn,
      Ctx.Readable,Ctx.declarationSelf,Ty.NotContCore,Ty.HasSort,Ty.sort?,Ctx.extend,Ordinary,
      Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,declaredSlot,declaredSlots]
  · constructor <;> simp +decide [Entry.signature,inspectSignature,pairDecl,pairTy,
      PrimSig.tel,signatureTel,NamesWF,
      Ty.SourceScoped,Eff.SourceScoped,Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,
      Ty.RowsIn,Tel.RowsIn,Ty.RowsInList,Eff.RowsIn,Ty.RangesScoped,Tel.RangesScoped,
      rangesScopedTypes,Eff.RangesScoped,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
      Ty.HasKind,kindsTel,kindsList,kindsEff,TypeCtx.kinds,Tel.Sorted,Ty.Sorted,sortedTys,
      sortedEff,Tel.Declared,Ty.Declared,declaredTys,declaredEff,PrimSig.OperationWF,
      BinderTypes.TargetWF,Ty.TargetWF,atErrorType,Ty.NotContCore,Ty.HasSort,Ty.sort?,Ctx.extend,
      Ordinary,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,declaredSlot,declaredSlots]

set_option maxHeartbeats 4000000 in
/-- 型引数の無い署名の具体化は、依存列の正規化である。 -/
theorem signature_instance (P : Program) (pairDecl : P.DataArity "Pair" 2)
    (pairTy : TyCon.arity P (.data "Pair") = some 2) (entry : Entry) :
    SignatureInstance P [] [] (Tel.instR [] entry.signature.tel)
      (entry.signature.tparams.map TParamDecl.kind) [] [] := by
  cases entry
  · have formed := (signature_scoped P pairDecl pairTy .isPattern).inst (rs := []) (by rfl) (by simp)
    constructor
    · exact formed.2.2.2.wf
    · intro t ht; simp at ht
    · refine ⟨rfl, ?_⟩
      intro i a k ha hk
      simp at ha
    · intro e he; cases he
    · intro e he; cases he
    · rw [show Entry.signature Entry.isPattern = isPatternSignature from rfl,
        isPattern_instantiated]
      constructor <;> simp +decide [Entry.result,isPatternPredicate,predicateIff,boolCond,
        regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
        Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
        Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
        declaredEff,Pred.Sorted,Pred.WF,Pred.VarsIn,Pred.Declared,Term.Declared,Term.HasSort,
        Term.Shape,Term.References,Term.VarsIn,Ctx.Readable,Ctx.declarationSelf,Ty.HasSort,
        Ty.sort?,Ctx.extend,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,Ty.dependentFn,
        Comparison.Allowed,Ty.NotContCore,declaredSlot,declaredSlots]
    · intro t ht; simp at ht
    · intro e he; cases he
  · have formed := (signature_scoped P pairDecl pairTy .matches).inst (rs := []) (by rfl) (by simp)
    constructor
    · exact formed.2.2.2.wf
    · intro t ht; simp at ht
    · refine ⟨rfl, ?_⟩
      intro i a k ha hk
      simp at ha
    · intro e he; cases he
    · intro e he; cases he
    · rw [show Entry.signature Entry.matches = matchesSignature from rfl,
        matches_instantiated]
      constructor <;> simp +decide [Entry.result,matchesPredicate,predicateIff,boolCond,
        regexMatchAtom,regexMatchAtomForm,regexMatchTerm,regexMatchSig,
        regexPatternAtom,regexPatternAtomForm,regexPatternTerm,regexPatternSig,
        Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
        Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
        declaredEff,Pred.Sorted,Pred.WF,Pred.VarsIn,Pred.Declared,Term.Declared,Term.HasSort,
        Term.Shape,Term.References,Term.VarsIn,Ctx.Readable,Ctx.declarationSelf,Ty.HasSort,
        Ty.sort?,Ctx.extend,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,Ty.dependentFn,
        Comparison.Allowed,Ty.NotContCore,declaredSlot,declaredSlots]
    · intro t ht; simp at ht
    · intro e he; cases he
  · have formed := (signature_scoped P pairDecl pairTy .inspectPattern).inst (rs := []) (by rfl) (by simp)
    constructor
    · exact formed.2.2.2.wf
    · intro t ht; simp at ht
    · refine ⟨rfl, ?_⟩
      intro i a k ha hk
      simp at ha
    · intro e he; cases he
    · intro e he; cases he
    · rw [show Entry.signature Entry.inspectPattern = inspectSignature from rfl,
        inspect_instantiated]
      constructor <;> simp +decide [Entry.result,pairDecl,pairTy,
        Ty.WF,Tel.WF,Ty.WFList,RangeIx.WF,Eff.WF,Eff.empty,Eff.Canonical,Eff.norm,Ty.normTys,
        Tel.Sorted,Ty.Sorted,sortedTys,sortedEff,Tel.Declared,Ty.Declared,declaredTys,
        declaredEff,Ty.HasSort,Ty.sort?,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,Ty.dependentFn,
        Ty.NotContCore,declaredSlot,declaredSlots]
    · intro t ht; simp at ht
    · intro e he; cases he

end Benitoite.Release.Refinement.StandardPatternResponse
