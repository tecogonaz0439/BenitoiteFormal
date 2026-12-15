import Benitoite.Release.Refinement.StandardListResponse
import Benitoite.Release.Refinement.StandardHeadTailResponse
import Benitoite.Release.Refinement.FieldRelationSyntax

/-!
# List.isEmpty・prepend・concatenate・reverse の長さの精密な行

通常の行（`StandardListResponse`）と同じ δ を共有し、署名の結果の型だけに入力列の長さとの
関係を記す。正常値の篩は実際の応答の値の観測から証明し、入力へ長さの仮定を足さない。
-/
namespace Benitoite.Release.Refinement.StandardListLengthRelations
noncomputable section
open StandardCollections
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def length (t : Term) : Term := .measure .listLength t

/-- 空の判定の結果を、入力列の長さが0であることと同値にする。 -/
def isEmptyPredicate (result xs : Term) : Pred :=
  predicateIff (boolCond result true) (.eq (length xs) (.integer 0))
/-- 前置きの結果は、入力列より一つ長い。 -/
def prependPredicate (result xs : Term) : Pred :=
  .eq (length result) (.add (length xs) (.integer 1))
/-- 連結の結果の長さは、二つの入力列の長さの和である。 -/
def concatenatePredicate (result xs ys : Term) : Pred :=
  .eq (length result) (.add (length xs) (length ys))
/-- 反転の結果の長さは、入力列の長さと等しい。 -/
def reversePredicate (result xs : Term) : Pred :=
  .eq (length result) (length xs)

/-- 空の判定から長さの事実を得るため、結果の真偽と長さ0とを結ぶ。 -/
def isEmptySignature : PrimSig :=
  ⟨[TypeCtx.valueParam],0,["xs"],[.list (.tvar 0)],
    .refined (.base .boolean) (isEmptyPredicate (.var 0) (.var 1)),
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩
/-- 前置きの結果を非空の列として渡すため、長さの増分を記す。 -/
def prependSignature : PrimSig :=
  ⟨[TypeCtx.valueParam],0,["xs","x"],[.list (.tvar 0),.tvar 0],
    .refined (.list (.tvar 0)) (prependPredicate (.var 0) (.var 2)),
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩
/-- 連結の結果の長さを後続の契約へ渡すため、二つの入力の長さの和を記す。 -/
def concatenateSignature : PrimSig :=
  ⟨[TypeCtx.valueParam],0,["xs","ys"],[.list (.tvar 0),.list (.tvar 0)],
    .refined (.list (.tvar 0)) (concatenatePredicate (.var 0) (.var 2) (.var 1)),
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩
/-- 反転の前後で長さの事実を保つため、長さの等号を記す。 -/
def reverseSignature : PrimSig :=
  ⟨[TypeCtx.valueParam],0,["xs"],[.list (.tvar 0)],
    .refined (.list (.tvar 0)) (reversePredicate (.var 0) (.var 1)),
    Eff.empty,(fun _ ts => ts.length = 1),.pure,none,[],.untargeted⟩

/-- 精密にする四つの名前。通常の行の API の部分集合である。 -/
inductive API where
  | isEmpty | prepend | concatenate | reverse
  deriving DecidableEq

def API.base : API → StandardListResponse.API
  | .isEmpty => .isEmpty | .prepend => .prepend | .concatenate => .concatenate | .reverse => .reverse

def API.name (api : API) : PrimName := api.base.name

def API.signature : API → PrimSig
  | .isEmpty => isEmptySignature | .prepend => prependSignature
  | .concatenate => concatenateSignature | .reverse => reverseSignature

/-- 精密な署名は、通常の署名の結果の型に篩を足しただけである。 -/
theorem signature_erases (api : API) :
    {api.signature with ret := (api.base.signature).ret} = api.base.signature := by
  cases api <;> rfl

private theorem empty_range : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
  funext x; cases x <;> simp [mapRangeAtoms]

local macro "tel_simp" : tactic => `(tactic|
  simp [isEmptySignature,prependSignature,concatenateSignature,reverseSignature,
    isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
    predicateIff,boolCond,PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,Tel.substRAt,
    Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,mapRangesTys,Tel.bind,
    Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,rowFails,substAtoms_nil,instAtoms_nil,predBind,termBind,termBind?,
    upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
    Pred.ofConjuncts,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,empty_range])

theorem isEmpty_tel {a : Ty} (_wf : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] isEmptySignature.tel) [a] [] =
      .param "xs" (.list a.norm)
        (.done (.refined (.base .boolean) (isEmptyPredicate (.var 0) (.var 1))) Eff.empty) := by
  tel_simp

theorem prepend_tel {a : Ty} (wf : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] prependSignature.tel) [a] [] =
      .param "xs" (.list a.norm) (.param "x" a.norm
        (.done (.refined (.list a.norm) (prependPredicate (.var 0) (.var 2))) Eff.empty)) := by
  tel_simp
  simp [Ty.shiftV_of_wf_zero wf]

theorem concatenate_tel {a : Ty} (wf : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] concatenateSignature.tel) [a] [] =
      .param "xs" (.list a.norm) (.param "ys" (.list a.norm)
        (.done (.refined (.list a.norm) (concatenatePredicate (.var 0) (.var 2) (.var 1)))
          Eff.empty)) := by
  tel_simp
  simp [Ty.shiftV_of_wf_zero wf]

theorem reverse_tel {a : Ty} (wf : a.WF 0 0 0) :
    instantiatedTel (Tel.instR [] reverseSignature.tel) [a] [] =
      .param "xs" (.list a.norm)
        (.done (.refined (.list a.norm) (reversePredicate (.var 0) (.var 1))) Eff.empty) := by
  tel_simp
  simp [Ty.shiftV_of_wf_zero wf]

/-! ## 正常値の篩の評価

実際の δ が返す値の観測で、述語が真になることを示す。列の大きさを具体化しない。 -/

private theorem observeSlots_length (η : ObservationEnvModel) (xs : List (Option Term)) :
    (observeSlots η xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [observeSlots,ih]

local macro "eval_simp" : tactic => `(tactic|
  simp [isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
    predicateIff,boolCond,Pred.evalWith,Pred.atomReady,Pred.atomValue,termReady,Term.observe,
    Term.interpret,integerAs,observeAs,Observation.sort,Observation.measure,observeSlots_length,interpretSlots_length,
    Val.toTermSlots_eq_map,Observation.integerD,Int.natCast_add,Pred.interpret,
    Observation.compare,Comparison.fromEqLt])

theorem isEmpty_eval (xs : List Val) :
    (isEmptyPredicate (.boolean xs.isEmpty) (.listValue (Val.toTermSlots xs))).evalWith
      (fun _ => none) = some true := by
  cases xs with
  | nil => eval_simp
  | cons x xs =>
    have positive : (xs.length : Int) + 1 ≠ 0 := by omega
    eval_simp
    simp [positive]

theorem prepend_eval (xs : List Val) (x : Val) :
    (prependPredicate (.listValue (Val.toTermSlots (x :: xs))) (.listValue (Val.toTermSlots xs))).evalWith
      (fun _ => none) = some true := by
  eval_simp

theorem concatenate_eval (xs ys : List Val) :
    (concatenatePredicate (.listValue (Val.toTermSlots (xs ++ ys))) (.listValue (Val.toTermSlots xs))
      (.listValue (Val.toTermSlots ys))).evalWith (fun _ => none) = some true := by
  eval_simp

theorem reverse_eval (xs : List Val) :
    (reversePredicate (.listValue (Val.toTermSlots xs.reverse)) (.listValue (Val.toTermSlots xs))).evalWith
      (fun _ => none) = some true := by
  eval_simp

/-- 述語は空でない。契約を越える組（長さの合わない結果）では偽になる。 -/
example : (isEmptyPredicate (.boolean true) (.listValue [some (.integer 1)])).evalWith
    (fun _ => none) = some false := by eval_simp
example : (isEmptyPredicate (.boolean false) (.listValue [])).evalWith
    (fun _ => none) = some false := by eval_simp
example : (prependPredicate (.listValue [some (.integer 1)]) (.listValue [some (.integer 1)])).evalWith
    (fun _ => none) = some false := by eval_simp
example : (concatenatePredicate (.listValue [some (.integer 1)]) (.listValue [some (.integer 1)])
    (.listValue [some (.integer 2)])).evalWith (fun _ => none) = some false := by eval_simp
example : (reversePredicate (.listValue []) (.listValue [some (.integer 1)])).evalWith
    (fun _ => none) = some false := by eval_simp

/-! ## 結果の値の閉じ方と適切さ

通常の行（`StandardListResponse`）の非公開の補助と同じ内容である。結果の各要素は入力の
値か入力の列の要素なので、入力の閉じ方と適切さを受け継ぐ。 -/

private theorem closed_elements {xs : List Val} (h : Val.ClosedList 0 0 xs) : ∀ x ∈ xs, x.Ground := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih h.2 y hy

private theorem adequate_elements {σ : PathEnv} {xs : List Val} (h : adequateVals σ xs) :
    ∀ x ∈ xs, x.Adequate σ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih h.2 y hy

private theorem close_elements {xs : List Val} (h : ∀ x ∈ xs, x.Ground) : Val.ClosedList 0 0 xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

private theorem adequate_elements_intro {σ : PathEnv} {xs : List Val} (h : ∀ x ∈ xs, x.Adequate σ) :
    adequateVals σ xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

/-- 結果の列の要素がすべて入力から来るなら、結果は閉じていて適切である。 -/
private theorem list_safe (ws ys : List Val)
    (ground : ∀ w ∈ ws, w.Ground)
    (origin : ∀ y ∈ ys, (y ∈ ws) ∨ ∃ xs, Val.list xs ∈ ws ∧ y ∈ xs) :
    (Val.list ys).Ground ∧ AdequateResult ws (.val (.list ys)) := by
  refine ⟨close_elements ?_,?_⟩
  · intro y hy
    rcases origin y hy with direct | ⟨xs,member,elem⟩
    · exact ground y direct
    · exact closed_elements (ground (.list xs) member) y elem
  · intro σ _ inputs
    apply adequate_elements_intro
    intro y hy
    rcases origin y hy with direct | ⟨xs,member,elem⟩
    · exact inputs y direct
    · exact adequate_elements (inputs (.list xs) member) y elem

private theorem closed_list (xs : List Val) (g : (Val.list xs).Ground) (ν : ObservationEnv) :
    termBind ν (.listValue (Val.toTermSlots xs)) = .listValue (Val.toTermSlots xs) := by
  unfold termBind
  rw [Term.bind_closed (Val.observation_wf g rfl) ν]
  rfl

private theorem bind_slots (xs : List Val) (g : (Val.list xs).Ground) (ν : ObservationEnv) :
    bindSlots ν (Val.toTermSlots xs) = Val.toTermSlots xs :=
  Term.listValue.inj (Option.some.inj (Term.bind_closed (Val.observation_wf g rfl) ν))

/-! ## 型の付いた実入力の正常値 -/

theorem isEmpty_value {P B Ψ xs}
    (ground : (Val.list xs).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.base .boolean)
      (isEmptyPredicate (.var 0) (.listValue (Val.toTermSlots xs))))) :
    Outcome.Typed P B Ψ (.val (.const (.boolean xs.isEmpty)))
      (.refined (.base .boolean) (isEmptyPredicate (.var 0) (.listValue (Val.toTermSlots xs)))) ∧
    AdequateResult [.list xs] (.val (.const (.boolean xs.isEmpty))) ∧
    (∀ n, Outcome.val (.const (.boolean xs.isEmpty)) ≠ .exit n) := by
  have typed : HasTypeVQ P B Ψ Qempty [] [] [] (.const (.boolean xs.isEmpty)) (.base .boolean) :=
    .V_Const trivial
  have refined := StandardHeadTail.refine_value typed rfl (sort := .boolean) rfl ret (by
    simpa only [isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
      predicateIff,boolCond,Pred.open,predBind,termBind_var,termBind_measure,termBind_integer,
      termBind_add,termBind_boolean,Option.getD_some,closed_list xs ground] using isEmpty_eval xs)
  exact ⟨⟨refined,trivial⟩,by intro σ _ _; trivial,by intro n; simp⟩

theorem prepend_value {P B Ψ a xs x}
    (ann : Ty.Annotation P [] [] a) (typed : HasTypeEachQ P B Ψ Qempty [] [] [] xs a)
    (element : HasTypeVQ P B Ψ Qempty [] [] [] x a)
    (ground : (Val.list xs).Ground) (gx : x.Ground)
    (ret : Ty.Annotation P [] [] (.refined (.list a)
      (prependPredicate (.var 0) (.listValue (Val.toTermSlots xs))))) :
    Outcome.Typed P B Ψ (.val (.list (x :: xs)))
      (.refined (.list a) (prependPredicate (.var 0) (.listValue (Val.toTermSlots xs)))) ∧
    AdequateResult [.list xs,x] (.val (.list (x :: xs))) ∧
    (∀ n, Outcome.val (.list (x :: xs)) ≠ .exit n) := by
  obtain ⟨ys,hd,hy,_⟩ := insert_reply ann typed element false
  cases Option.some.inj hd
  have safe := list_safe [.list xs,x] (x :: xs)
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption) (by
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl (by simp)
      · exact Or.inr ⟨xs,by simp,hy⟩)
  refine ⟨⟨StandardHeadTail.refine_value hy rfl rfl ret ?_,safe.1⟩,safe.2,by intro n h; cases h⟩
  simpa only [isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
      predicateIff,boolCond,Pred.open,predBind,termBind_var,termBind_measure,termBind_integer,
      termBind_add,termBind_boolean,Option.getD_some,closed_list xs ground] using prepend_eval xs x

theorem concatenate_value {P B Ψ a xs ys}
    (ann : Ty.Annotation P [] [] a) (left : HasTypeEachQ P B Ψ Qempty [] [] [] xs a)
    (right : HasTypeEachQ P B Ψ Qempty [] [] [] ys a)
    (gx : (Val.list xs).Ground) (gy : (Val.list ys).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.list a)
      (concatenatePredicate (.var 0) (.listValue (Val.toTermSlots xs))
        (.listValue (Val.toTermSlots ys))))) :
    Outcome.Typed P B Ψ (.val (.list (xs ++ ys)))
      (.refined (.list a) (concatenatePredicate (.var 0) (.listValue (Val.toTermSlots xs))
        (.listValue (Val.toTermSlots ys)))) ∧
    AdequateResult [.list xs,.list ys] (.val (.list (xs ++ ys))) ∧
    (∀ n, Outcome.val (.list (xs ++ ys)) ≠ .exit n) := by
  have reply := concatenate_reply ann left right
  have safe := list_safe [.list xs,.list ys] (xs ++ ys)
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption) (by
      intro y member; rcases List.mem_append.mp member with l | r
      · exact Or.inr ⟨xs,by simp,l⟩
      · exact Or.inr ⟨ys,by simp,r⟩)
  refine ⟨⟨StandardHeadTail.refine_value reply.2.1 rfl rfl ret ?_,safe.1⟩,safe.2,
    by intro n h; cases h⟩
  simpa only [isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
      predicateIff,boolCond,Pred.open,predBind,termBind_var,termBind_measure,termBind_integer,
      termBind_add,termBind_boolean,Option.getD_some,closed_list xs gx,closed_list ys gy] using concatenate_eval xs ys

theorem reverse_value {P B Ψ a xs}
    (ann : Ty.Annotation P [] [] a) (typed : HasTypeEachQ P B Ψ Qempty [] [] [] xs a)
    (ground : (Val.list xs).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.list a)
      (reversePredicate (.var 0) (.listValue (Val.toTermSlots xs))))) :
    Outcome.Typed P B Ψ (.val (.list xs.reverse))
      (.refined (.list a) (reversePredicate (.var 0) (.listValue (Val.toTermSlots xs)))) ∧
    AdequateResult [.list xs] (.val (.list xs.reverse)) ∧
    (∀ n, Outcome.val (.list xs.reverse) ≠ .exit n) := by
  have reply := reverse_reply ann typed
  have safe := list_safe [.list xs] xs.reverse
    (by intro w hw; simp at hw; subst hw; exact ground) (by
      intro y member; exact Or.inr ⟨xs,by simp,by simpa using member⟩)
  refine ⟨⟨StandardHeadTail.refine_value reply.2.1 rfl rfl ret ?_,safe.1⟩,safe.2,
    by intro n h; cases h⟩
  simpa only [isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
      predicateIff,boolCond,Pred.open,predBind,termBind_var,termBind_measure,termBind_integer,
      termBind_add,termBind_boolean,Option.getD_some,closed_list xs ground] using reverse_eval xs

/-! ## 署名に従う全入力の応答

型引数・実引数・Ψ を任意にとり、通常の行と同じ δ が返す応答を精密な結果の型で型付ける。
停止の応答（通常の δ は四つとも停止を返さない）を正常値へ変えない。 -/

local macro "arg_simp" "[" a:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
    predicateIff,boolCond,predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident] at $h:ident)

local macro "arg_simp" "[" a:ident "," b:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
    predicateIff,boolCond,predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident,$b:ident] at $h:ident)

local macro "arg_simp" "[" a:ident "," b:ident "," c:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,isEmptyPredicate,prependPredicate,concatenatePredicate,reversePredicate,length,
    predicateIff,boolCond,predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident,$b:ident,$c:ident] at $h:ident)

theorem isEmpty_response {P B Ψ ts es rs ws r e}
    (args : BuiltinArgs P B Ψ "List.isEmpty" isEmptySignature ts es rs ws r e) :
    ∃ out, lengthDelta "List.isEmpty" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  have count : ts.length = 1 := args.admissible.typeCount
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp count
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  have ann := args.signature.types a (by simp)
  have na : a.norm = a := (args.types a (by simp)).2
  have values := args.arguments
  rw [isEmpty_tel ann.wf,na] at values
  cases values with
  | param _ hx rest =>
    obtain ⟨xs,rfl,_⟩ := StandardHeadTail.list_elements hx ann
    have ground := args.ground (.list xs) (by simp)
    have bx := bind_slots xs ground
    arg_simp [bx] at rest
    cases rest with
    | done ret =>
      exact ⟨_,rfl,isEmpty_value ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩

/-- 型引数の閉じた型は、観測の束縛で変わらない。 -/
private theorem closed_type {P a} (ann : Ty.Annotation P [] [] a) (ν : ObservationEnv) :
    Ty.rawBind ⟨Ty.tvar,[],[],ν⟩ a = a := by
  rw [←Ty.rawSubstV_eq_rawBind,Ty.rawSubstV_of_wf_zero ann.wf]

theorem prepend_response {P B Ψ ts es rs ws r e}
    (args : BuiltinArgs P B Ψ "List.prepend" prependSignature ts es rs ws r e) :
    ∃ out, insertDelta "List.prepend" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  have count : ts.length = 1 := args.admissible.typeCount
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp count
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  have ann := args.signature.types a (by simp)
  have na : a.norm = a := (args.types a (by simp)).2
  have values := args.arguments
  rw [prepend_tel ann.wf,na] at values
  cases values with
  | param _ hx rest =>
    obtain ⟨xs,rfl,each⟩ := StandardHeadTail.list_elements hx ann
    have ground := args.ground (.list xs) (by simp)
    have bx := bind_slots xs ground
    have closed := closed_type ann
    arg_simp [bx,closed,na] at rest
    cases rest with
    | param _ element done =>
      have gx := args.ground _ (List.mem_cons_of_mem _ List.mem_cons_self)
      arg_simp [bx,closed,na] at done
      cases done with
      | done ret =>
        exact ⟨_,rfl,prepend_value ann each element ground gx ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩

theorem concatenate_response {P B Ψ ts es rs ws r e}
    (args : BuiltinArgs P B Ψ "List.concatenate" concatenateSignature ts es rs ws r e) :
    ∃ out, sequenceDelta "List.concatenate" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  have count : ts.length = 1 := args.admissible.typeCount
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp count
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  have ann := args.signature.types a (by simp)
  have na : a.norm = a := (args.types a (by simp)).2
  have values := args.arguments
  rw [concatenate_tel ann.wf,na] at values
  cases values with
  | param _ hx rest =>
    obtain ⟨xs,rfl,left⟩ := StandardHeadTail.list_elements hx ann
    have gx := args.ground (.list xs) (by simp)
    have bx := bind_slots xs gx
    have closed := closed_type ann
    arg_simp [bx,closed,na] at rest
    cases rest with
    | param _ hy done =>
      obtain ⟨ys,rfl,right⟩ := StandardHeadTail.list_elements hy ann
      have gy := args.ground (.list ys) (List.mem_cons_of_mem _ List.mem_cons_self)
      have byy := bind_slots ys gy
      arg_simp [bx,byy,closed] at done
      simp only [na] at done
      cases done with
      | done ret =>
        exact ⟨_,rfl,concatenate_value ann left right gx gy ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩

theorem reverse_response {P B Ψ ts es rs ws r e}
    (args : BuiltinArgs P B Ψ "List.reverse" reverseSignature ts es rs ws r e) :
    ∃ out, sequenceDelta "List.reverse" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  have count : ts.length = 1 := args.admissible.typeCount
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp count
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  have ann := args.signature.types a (by simp)
  have na : a.norm = a := (args.types a (by simp)).2
  have values := args.arguments
  rw [reverse_tel ann.wf,na] at values
  cases values with
  | param _ hx rest =>
    obtain ⟨xs,rfl,each⟩ := StandardHeadTail.list_elements hx ann
    have ground := args.ground (.list xs) (by simp)
    have bx := bind_slots xs ground
    have closed := closed_type ann
    arg_simp [bx,closed,na] at rest
    cases rest with
    | done ret =>
      exact ⟨_,rfl,reverse_value ann each ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩

/-- 四つの精密な署名に従う全入力で、通常の行と同じ δ の応答を精密な型で型付ける。 -/
theorem response {P B Ψ ts es rs ws r e} (api : API)
    (args : BuiltinArgs P B Ψ api.name api.signature ts es rs ws r e) :
    ∃ out, api.base.delta api.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  cases api
  · exact isEmpty_response args
  · exact prepend_response args
  · exact concatenate_response args
  · exact reverse_response args

/-! ## 署名の表

δ は通常の行の表（`StandardListResponse.table`）をそのまま使い、四つの名前の署名だけを
精密にする。 -/

def lookup (name : PrimName) : Option PrimSig :=
  if name = "List.isEmpty" then some isEmptySignature
  else if name = "List.prepend" then some prependSignature
  else if name = "List.concatenate" then some concatenateSignature
  else if name = "List.reverse" then some reverseSignature
  else none

theorem lookup_name (api : API) : lookup api.name = some api.signature := by
  cases api <;> simp [lookup,API.name,API.base,API.signature,StandardListResponse.API.name]

def table (base : Builtins) : Builtins :=
  {StandardListResponse.table base with sig := lookup}

/-- 精密にしても、通常の行の応答の算法を変えない。 -/
theorem table_delta (base : Builtins) :
    (table base).delta = (StandardListResponse.table base).delta := rfl

theorem table_response {P base Ψ ts es rs ws r e} (api : API)
    (args : BuiltinArgs P (table base) Ψ api.name api.signature ts es rs ws r e) :
    (table base).sig api.name = some api.signature ∧
    ∃ out, (table base).delta api.name ts es rs ws = some out ∧
      Outcome.Typed P (table base) Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  refine ⟨lookup_name api,?_⟩
  obtain ⟨out,delta,rest⟩ := response api args
  refine ⟨out,?_,rest⟩
  cases api <;> simpa [table,StandardListResponse.table,API.name,API.base,
    StandardListResponse.API.name,StandardListResponse.API.delta] using delta

end
end Benitoite.Release.Refinement.StandardListLengthRelations
