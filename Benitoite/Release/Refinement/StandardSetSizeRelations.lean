import Benitoite.Release.Refinement.StandardCollectionResponse
import Benitoite.Release.Refinement.StandardHeadTailResponse

/-!
# Set.size・add・remove・union・intersection・difference の大きさの精密な行

通常の行（`StandardCollections.SetAPI`）と同じ δ（`setDelta`）を共有し、署名の結果の型だけに入力の
Set の大きさとの関係を記す。`add` は同じ要素の有無で n か n+1、`remove` は n か n−1 になるので、
二つの枝の論理和にする（常に一方の等号にはしない）。集合演算は縮約があるので等号を付けず、上下限
だけを記す（和は max(n,k) 以上 n+k 以下、共通部分は min(n,k) 以下、差は n 以下）。正常値の篩は実際の
応答の値の観測から証明し、入力へ大きさの仮定を足さない。述語は表層の構文で書ける形
（`=`・`<=`・`+`・`-`・`and`・`or`）に限り、`min`・`max` は二つの不等号の連言で書く。
-/
namespace Benitoite.Release.Refinement.StandardSetSizeRelations
noncomputable section
open StandardCollections
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def size (t : Term) : Term := .measure .setSize t

/-- 大きさの結果は、入力の Set の大きさと等しい（`Map.size` の精密な行と同じ向き）。 -/
def sizePredicate (result s : Term) : Pred := .eq result (size s)
/-- 追加の結果の大きさは、入力と等しいか一つ大きい。 -/
def addPredicate (result s : Term) : Pred :=
  .or (.eq (size result) (size s)) (.eq (size result) (.add (size s) (.integer 1)))
/-- 削除の結果の大きさは、入力と等しいか一つ小さい。`Set.size(s) - 1` の写しは `S(s) + (-1)` である。 -/
def removePredicate (result s : Term) : Pred :=
  .or (.eq (size result) (size s)) (.eq (size result) (.add (size s) (.integer (-1))))
/-- 和集合の大きさは、両入力の大きさ以上で、和以下である。連言は正規形（右結合）で書く。 -/
def unionPredicate (result a b : Term) : Pred :=
  .and (.le (size a) (size result))
    (.and (.le (size b) (size result)) (.le (size result) (.add (size a) (size b))))
/-- 共通部分の大きさは、両入力の大きさ以下である（min(n,k) 以下）。 -/
def intersectionPredicate (result a b : Term) : Pred :=
  .and (.le (size result) (size a)) (.le (size result) (size b))
/-- 差集合の大きさは、左の入力の大きさ以下である。 -/
def differencePredicate (result a : Term) : Pred := .le (size result) (size a)

/-- 精密にする六つの名前。通常の行の API の部分集合である。 -/
inductive API where
  | size | add | remove | union | intersection | difference
  deriving DecidableEq

def API.base : API → SetAPI
  | .size => .size | .add => .add | .remove => .remove
  | .union => .union | .intersection => .intersection | .difference => .difference

def API.name (api : API) : PrimName := api.base.name

/-- 結果の篩。`.var 0` は結果、`.var 1` 以降は後ろの引数から数える（s は size で 1、add・remove で 2。
集合演算は a が 2、b が 1）。 -/
def API.predicate : API → Pred
  | .size => sizePredicate (.var 0) (.var 1)
  | .add => addPredicate (.var 0) (.var 2)
  | .remove => removePredicate (.var 0) (.var 2)
  | .union => unionPredicate (.var 0) (.var 2) (.var 1)
  | .intersection => intersectionPredicate (.var 0) (.var 2) (.var 1)
  | .difference => differencePredicate (.var 0) (.var 2)

/-- 大きさの関係を後続の契約へ渡すため、通常の署名の結果の型に篩を足す。 -/
def API.signature (sat : List TParam → Ty → TParam → Prop) (api : API) : PrimSig :=
  ⟨[⟨TParam.keyC,.value⟩],0,api.base.names,api.base.inputs (.tvar 0),
    .refined (api.base.result (.tvar 0)) api.predicate,Eff.empty,
    (fun C ts => ts.length = 1 ∧ ∀ (i : Nat) (t : Ty) (p : TParam),
      ts[i]? = some t → [TParam.keyC][i]? = some p → sat C t p),
    .pure,none,[],.untargeted⟩

def sizeSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .size
def addSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .add
def removeSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .remove
def unionSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .union
def intersectionSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig :=
  API.signature sat .intersection
def differenceSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig :=
  API.signature sat .difference

/-- 精密な署名は、通常の署名の結果の型に篩を足しただけである。 -/
theorem signature_erases (sat : List TParam → Ty → TParam → Prop) (api : API) :
    {api.signature sat with ret := (api.base.signature sat).ret} = api.base.signature sat := by
  cases api <;> rfl

private theorem empty_range : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
  funext x; cases x <;> simp [mapRangeAtoms]

/-- 型引数を具体化した依存列。 -/
def API.tel (a : Ty) : API → Tel
  | .size => .param "s" (.set a)
      (.done (.refined (.base .integer) (sizePredicate (.var 0) (.var 1))) Eff.empty)
  | .add => .param "s" (.set a) (.param "x" a
      (.done (.refined (.set a) (addPredicate (.var 0) (.var 2))) Eff.empty))
  | .remove => .param "s" (.set a) (.param "x" a
      (.done (.refined (.set a) (removePredicate (.var 0) (.var 2))) Eff.empty))
  | .union => .param "a" (.set a) (.param "b" (.set a)
      (.done (.refined (.set a) (unionPredicate (.var 0) (.var 2) (.var 1))) Eff.empty))
  | .intersection => .param "a" (.set a) (.param "b" (.set a)
      (.done (.refined (.set a) (intersectionPredicate (.var 0) (.var 2) (.var 1))) Eff.empty))
  | .difference => .param "a" (.set a) (.param "b" (.set a)
      (.done (.refined (.set a) (differencePredicate (.var 0) (.var 2))) Eff.empty))

theorem api_tel (sat : List TParam → Ty → TParam → Prop) (api : API) {a : Ty}
    (wa : a.WF 0 0 0) (na : a.norm = a) :
    instantiatedTel (Tel.instR [] (api.signature sat).tel) [a] [] = api.tel a := by
  cases api <;>
  simp [API.signature,API.predicate,API.base,API.tel,SetAPI.names,SetAPI.inputs,SetAPI.result,
    sizePredicate,addPredicate,removePredicate,unionPredicate,intersectionPredicate,
    differencePredicate,size,
    PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,Tel.substRAt,
    Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,mapRangesTys,Tel.bind,
    Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,rowFails,substAtoms_nil,instAtoms_nil,predBind,termBind,termBind?,
    upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
    Pred.ofConjuncts,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,empty_range,na,
    Ty.shiftV_of_wf_zero wa]

/-! ## 正常値の篩の評価

実際の δ が返す値の観測で、述語が真になることを示す。Set の大きさを具体化しない。 -/

private theorem eq_eval {t u : Term} {n : Int}
    (ht : t.observe (fun _ => none) = some (.integer n))
    (hu : u.observe (fun _ => none) = some (.integer n)) :
    (Pred.eq t u).evalWith (fun _ => none) = some true := by
  simp [Pred.evalWith,Pred.atomReady,termReady,ht,hu,Term.observe_sound_integer ht,Term.observe_sound_integer hu,
    Pred.atomValue,integerAs,observeAs,Term.interpret,Observation.sort,Observation.integerD]

private theorem le_eval {t u : Term} {n m : Int}
    (ht : t.observe (fun _ => none) = some (.integer n))
    (hu : u.observe (fun _ => none) = some (.integer m)) (le : n ≤ m) :
    (Pred.le t u).evalWith (fun _ => none) = some true := by
  simp [Pred.evalWith,Pred.atomReady,termReady,ht,hu,Term.observe_sound_integer ht,Term.observe_sound_integer hu,
    Pred.atomValue,integerAs,observeAs,Term.interpret,Observation.sort,Observation.integerD,le]

private theorem or_left {p q : Pred} (h : p.evalWith (fun _ => none) = some true) :
    (Pred.or p q).evalWith (fun _ => none) = some true := by
  simp only [Pred.evalWith,h]

private theorem or_right {p q : Pred} (h : q.evalWith (fun _ => none) = some true) :
    (Pred.or p q).evalWith (fun _ => none) = some true := by
  simp only [Pred.evalWith,h]
  cases p.evalWith (fun _ => none) with
  | none => rfl
  | some b => cases b <;> rfl

private theorem and_eval {p q : Pred} (hp : p.evalWith (fun _ => none) = some true)
    (hq : q.evalWith (fun _ => none) = some true) :
    (Pred.and p q).evalWith (fun _ => none) = some true := by
  simp only [Pred.evalWith,hp,hq]

private theorem add_observe {t : Term} {n c : Int}
    (ht : t.observe (fun _ => none) = some (.integer n)) :
    (Term.add t (.integer c)).observe (fun _ => none) = some (.integer (n + c)) := by
  simp [Term.observe,ht]

private theorem sum_observe {t u : Term} {n m : Int}
    (ht : t.observe (fun _ => none) = some (.integer n))
    (hu : u.observe (fun _ => none) = some (.integer m)) :
    (Term.add t u).observe (fun _ => none) = some (.integer (n + m)) := by
  simp [Term.observe,ht,hu]

/-- 鍵の列が閉じた Set の値の観測の大きさは、正規化した項目の数である。 -/
private theorem input_measure {cs xs entries}
    (closed : Key.ClosedSlots (Val.toTermSlots xs)) (normal : normalizedSet cs xs = some entries) :
    (size (.setValue (Val.toTermSlots xs))).observe (fun _ => none) = some (.integer entries.length) :=
  normalized_set_measure (fun _ => none) closed normal

theorem size_eval {n : Int} {s : Term}
    (hs : (size s).observe (fun _ => none) = some (.integer n)) :
    (sizePredicate (.integer n) s).evalWith (fun _ => none) = some true :=
  eq_eval (by simp [Term.observe]) hs

theorem add_eval {r s : Term} {n : Nat} (member : Prop) [Decidable member]
    (hr : (size r).observe (fun _ => none) =
      some (.integer (Int.ofNat (if member then n else n + 1))))
    (hs : (size s).observe (fun _ => none) = some (.integer n)) :
    (addPredicate r s).evalWith (fun _ => none) = some true := by
  by_cases h : member
  · exact or_left (eq_eval (by simpa [h] using hr) hs)
  · apply or_right
    exact eq_eval (by simpa [h] using hr) (by simpa using add_observe (c := 1) hs)

theorem remove_eval {r s : Term} {n : Nat} (member : Prop) [Decidable member] (positive : member → 0 < n)
    (hr : (size r).observe (fun _ => none) =
      some (.integer (Int.ofNat (if member then n - 1 else n))))
    (hs : (size s).observe (fun _ => none) = some (.integer n)) :
    (removePredicate r s).evalWith (fun _ => none) = some true := by
  by_cases h : member
  · have pos := positive h
    have shifted : ((n - 1 : Nat) : Int) = (n : Int) + -1 := by omega
    apply or_right
    exact eq_eval (by simpa [h,shifted] using hr) (add_observe (c := -1) hs)
  · exact or_left (eq_eval (by simpa [h] using hr) hs)

theorem union_eval {r a b : Term} {m n k : Nat}
    (hr : (size r).observe (fun _ => none) = some (.integer m))
    (ha : (size a).observe (fun _ => none) = some (.integer n))
    (hb : (size b).observe (fun _ => none) = some (.integer k))
    (lower : max n k ≤ m) (upper : m ≤ n + k) :
    (unionPredicate r a b).evalWith (fun _ => none) = some true := by
  have hn : (n : Int) ≤ m := by have := Nat.le_max_left n k; omega
  have hk : (k : Int) ≤ m := by have := Nat.le_max_right n k; omega
  have hs : (m : Int) ≤ (n : Int) + k := by omega
  exact and_eval (le_eval ha hr hn) (and_eval (le_eval hb hr hk) (le_eval hr (sum_observe ha hb) hs))

theorem intersection_eval {r a b : Term} {m n k : Nat}
    (hr : (size r).observe (fun _ => none) = some (.integer m))
    (ha : (size a).observe (fun _ => none) = some (.integer n))
    (hb : (size b).observe (fun _ => none) = some (.integer k))
    (upper : m ≤ min n k) :
    (intersectionPredicate r a b).evalWith (fun _ => none) = some true := by
  have hn : (m : Int) ≤ n := by have := Nat.min_le_left n k; omega
  have hk : (m : Int) ≤ k := by have := Nat.min_le_right n k; omega
  exact and_eval (le_eval hr ha hn) (le_eval hr hb hk)

theorem difference_eval {r a : Term} {m n : Nat}
    (hr : (size r).observe (fun _ => none) = some (.integer m))
    (ha : (size a).observe (fun _ => none) = some (.integer n))
    (upper : m ≤ n) :
    (differencePredicate r a).evalWith (fun _ => none) = some true :=
  le_eval hr ha (by omega)

private def one : Term := .integer 1
private def s1 : Term := .setValue [some one]
private def s0 : Term := .setValue []

local macro "example_simp" : tactic => `(tactic|
  simp [sizePredicate,addPredicate,removePredicate,unionPredicate,intersectionPredicate,
    differencePredicate,size,s1,s0,one,
    Pred.evalWith,Pred.atomReady,Pred.atomValue,termReady,Term.observe,Term.interpret,integerAs,
    observeAs,Observation.sort,Observation.measure,Observation.integerD,observeSlots,interpretSlots,keySetCodes,
    Observation.keyCode?])

/-- 述語は空でない。契約を越える組（大きさの合わない結果）では偽になる。 -/
example : (sizePredicate (.integer 2) s1).evalWith (fun _ => none) = some false := by example_simp
example : (addPredicate s0 s1).evalWith (fun _ => none) = some false := by example_simp
example : (removePredicate s1 s0).evalWith (fun _ => none) = some false := by example_simp
example : (unionPredicate s0 s1 s0).evalWith (fun _ => none) = some false := by example_simp
example : (intersectionPredicate s1 s1 s0).evalWith (fun _ => none) = some false := by example_simp
example : (differencePredicate s1 s0).evalWith (fun _ => none) = some false := by example_simp

/-! ## 結果の値の閉じ方 -/

private theorem closed_set (xs : List Val) (g : (Val.setV xs).Ground) (ν : ObservationEnv) :
    termBind ν (.setValue (Val.toTermSlots xs)) = .setValue (Val.toTermSlots xs) := by
  unfold termBind
  rw [Term.bind_closed (Val.observation_wf g rfl) ν]
  rfl

private theorem bind_elements (xs : List Val) (g : (Val.setV xs).Ground) (ν : ObservationEnv) :
    bindSlots ν (Val.toTermSlots xs) = Val.toTermSlots xs :=
  Term.setValue.inj (Option.some.inj (Term.bind_closed (Val.observation_wf g rfl) ν))

private theorem key_code {P B Ψ a v} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (typed : HasTypeVQ P B Ψ Qempty [] [] [] v a)
    (sat : B.sat [] a.norm TParam.keyC) : ∃ c, valKeyCode v = some c := by
  obtain ⟨t,c,term,code⟩ := StandardKeyTyping.KeyObservation.code
    (StandardKeyTyping.key_table_sound table valid sat) typed (fun _ => none)
  exact ⟨c,by simp [valKeyCode,term,code]⟩

private theorem set_exists {P B Ψ a xs} (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (sat : B.sat [] a.norm TParam.keyC) (cs : List ConName) :
    ∃ entries, normalizedSet cs xs = some entries :=
  normalized_map_exists table valid hx sat cs (xs.map (fun _ => .const .unit)) (by simp)

/-! ## 型の付いた実入力の正常値 -/

/-- 大きさ。表現外の大きさは通常の行と同じ停止に残し、正常値へ変えない。 -/
theorem size_value {P B Ψ cs xs entries} (ws : List Val)
    (closed : Key.ClosedSlots (Val.toTermSlots xs)) (normal : normalizedSet cs xs = some entries)
    (ground : (Val.setV xs).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.base .integer)
      (sizePredicate (.var 0) (.setValue (Val.toTermSlots xs))))) :
    Outcome.Typed P B Ψ (countReply entries.length) (.refined (.base .integer)
      (sizePredicate (.var 0) (.setValue (Val.toTermSlots xs)))) ∧
    AdequateResult ws (countReply entries.length) ∧ (∀ n, countReply entries.length ≠ .exit n) := by
  cases converted : StandardScalar.integerConvert .integer64 entries.length with
  | none =>
    refine ⟨by simp [countReply,converted,Outcome.Typed],?_,by intro n; simp [countReply,converted]⟩
    intro σ _ _
    simp [countReply,converted,Outcome.Adequate]
  | some value =>
    have eq := (StandardScalar.integerConvert_some .integer64 entries.length value).mp converted
    have eq64 : Benitoite.Release.Integer64Value.toInt value = entries.length := eq
    have typed : HasTypeVQ P B Ψ Qempty [] [] [] (.const (.integer value)) (.base .integer) :=
      .V_Const trivial
    have measure : (size (.setValue (Val.toTermSlots xs))).observe (fun _ => none) =
        some (.integer (Benitoite.Release.Integer64Value.toInt value)) := by
      rw [eq64]; exact input_measure closed normal
    have refined := StandardHeadTail.refine_value typed rfl (sort := .integer) rfl ret (by
      simpa only [sizePredicate,size,Pred.open,predBind,termBind_var,termBind_measure,Option.getD_some,
        closed_set xs ground] using size_eval measure)
    simp only [countReply,converted]
    exact ⟨⟨refined,trivial⟩,by intro σ _ _; trivial,by intro n; simp⟩

/-- 追加。結果の大きさは同じ要素の有無で n か n+1 になる（`set_add_measure`）。 -/
theorem add_value {P B Ψ a cs xs entries x code}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (ha : Ty.Annotation P [] [] a)
    (sat : B.sat [] a.norm TParam.keyC) (value : HasTypeVQ P B Ψ Qempty [] [] [] x a)
    (normal : normalizedSet cs xs = some entries) (hcode : valKeyCode x = some code)
    (ground : (Val.setV xs).Ground ∧ x.Ground)
    (ret : Ty.Annotation P [] [] (.refined (.set a)
      (addPredicate (.var 0) (.setValue (Val.toTermSlots xs))))) :
    ∃ out, setDelta cs "Set.add" [a] [] [] [.setV xs,x] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.set a)
        (addPredicate (.var 0) (.setValue (Val.toTermSlots xs)))) ∧
      AdequateResult [.setV xs,x] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,measure⟩ := set_add_measure table valid hx ha sat value normal hcode (fun _ => none)
  obtain ⟨out',delta',typed,_⟩ := set_add_reply hx ha sat value normal hcode
  have same : setValue out' = setValue out := Outcome.val.inj (Option.some.inj (delta'.symm.trans delta))
  rw [same] at typed
  have input := input_measure (StandardKeyTyping.key_closed_slots table valid hx sat) normal
  have eval := add_eval (code ∈ entries.map MapEntry.code) measure input
  refine ⟨_,delta,⟨StandardHeadTail.refine_value typed rfl rfl ret ?_,
    set_update_ground a normal hcode ground (.inl delta)⟩,?_,by intro n h; cases h⟩
  · simpa only [addPredicate,size,Pred.open,predBind,termBind_var,termBind_measure,termBind_add,
      termBind_integer,Option.getD_some,closed_set xs ground.1] using eval
  · intro σ _ inputs
    obtain ⟨changed,removed,hd,_,_,good,_,_⟩ := set_update_ready a normal hcode ground σ
      (inputs (.setV xs) (by simp)) (inputs _ (by simp))
    have eq := Outcome.val.inj (Option.some.inj (delta.symm.trans hd))
    exact eq.symm ▸ good

/-- 削除。結果の大きさは同じ要素の有無で n−1 か n になる（`set_remove_measure`）。 -/
theorem remove_value {P B Ψ a cs xs entries x code}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (ha : Ty.Annotation P [] [] a)
    (sat : B.sat [] a.norm TParam.keyC)
    (normal : normalizedSet cs xs = some entries) (hcode : valKeyCode x = some code)
    (ground : (Val.setV xs).Ground ∧ x.Ground)
    (ret : Ty.Annotation P [] [] (.refined (.set a)
      (removePredicate (.var 0) (.setValue (Val.toTermSlots xs))))) :
    ∃ out, setDelta cs "Set.remove" [a] [] [] [.setV xs,x] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.set a)
        (removePredicate (.var 0) (.setValue (Val.toTermSlots xs)))) ∧
      AdequateResult [.setV xs,x] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,measure⟩ := set_remove_measure table valid hx ha sat normal hcode (fun _ => none)
  have reply := set_remove_reply hx ha sat normal hcode
  have same : setValue (removeCode code entries) = setValue out :=
    Outcome.val.inj (Option.some.inj (reply.1.symm.trans delta))
  have typed := reply.2.1
  rw [same] at typed
  have input := input_measure (StandardKeyTyping.key_closed_slots table valid hx sat) normal
  have positive : code ∈ entries.map MapEntry.code → 0 < entries.length := by
    intro mem
    simpa only [List.length_map] using List.length_pos_of_mem mem
  have eval := remove_eval (code ∈ entries.map MapEntry.code) positive measure input
  refine ⟨_,delta,⟨StandardHeadTail.refine_value typed rfl rfl ret ?_,
    set_update_ground a normal hcode ground (.inr delta)⟩,?_,by intro n h; cases h⟩
  · simpa only [removePredicate,size,Pred.open,predBind,termBind_var,termBind_measure,termBind_add,
      termBind_integer,Option.getD_some,closed_set xs ground.1] using eval
  · intro σ _ inputs
    obtain ⟨changed,removed,_,hd,_,_,_,good⟩ := set_update_ready a normal hcode ground σ
      (inputs (.setV xs) (by simp)) (inputs _ (by simp))
    have eq := Outcome.val.inj (Option.some.inj (delta.symm.trans hd))
    exact eq.symm ▸ good

/-- 集合演算の結果の正常値。結果の値の観測の大きさは項目の数であり（`set_algebra_measure`）、項目の数の
上下限は通常の行の補題（`set_union_reply_bounds`・`set_algebra_reply`）から得る。 -/
private theorem algebra_common {P B Ψ a cs xs ys left right}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (hy : HasTypeEachQ P B Ψ Qempty [] [] [] ys a)
    (ha : Ty.Annotation P [] [] a) (sat : B.sat [] a.norm TParam.keyC)
    (hl : normalizedSet cs xs = some left) (hr : normalizedSet cs ys = some right)
    (name : PrimName) (known : name = "Set.union" ∨ name = "Set.intersection" ∨ name = "Set.difference") :
    ∃ out, setDelta cs name [a] [] [] [.setV xs,.setV ys] = some (.val (setValue out)) ∧
      HasTypeVQ P B Ψ Qempty [] [] [] (setValue out) (.set a) ∧
      (size (.setValue (Val.toTermSlots (out.map MapEntry.key)))).observe (fun _ => none) =
        some (.integer out.length) ∧
      (name = "Set.union" → max left.length right.length ≤ out.length ∧ out.length ≤ left.length+right.length) ∧
      (name = "Set.intersection" → out.length ≤ min left.length right.length) ∧
      (name = "Set.difference" → out.length ≤ left.length) := by
  obtain ⟨out,delta,measure⟩ := set_algebra_measure table valid hx hy ha sat hl hr name known (fun _ => none)
  obtain ⟨out',delta',typed,_,inter,diff⟩ := set_algebra_reply hx hy ha sat hl hr name known
  have same : setValue out' = setValue out := Outcome.val.inj (Option.some.inj (delta'.symm.trans delta))
  have length : out'.length = out.length := by
    have keys := Val.setV.inj same
    simpa only [List.length_map] using congrArg List.length keys
  rw [same] at typed
  refine ⟨out,delta,typed,measure,?_,?_,?_⟩
  · intro eq
    subst name
    obtain ⟨out'',delta'',lower,upper⟩ := set_union_reply_bounds (cs := cs) a hl hr
    have same' : setValue out'' = setValue out := Outcome.val.inj (Option.some.inj (delta''.symm.trans delta))
    have length' : out''.length = out.length := by
      have keys := Val.setV.inj same'
      simpa only [List.length_map] using congrArg List.length keys
    exact ⟨length' ▸ lower,length' ▸ upper⟩
  · intro eq; exact length ▸ inter eq
  · intro eq; exact length ▸ diff eq

private theorem algebra_ground {P B Ψ a cs xs ys left right out p}
    (hl : normalizedSet cs xs = some left) (hr : normalizedSet cs ys = some right)
    (ground : (Val.setV xs).Ground ∧ (Val.setV ys).Ground)
    (name : PrimName) (known : name = "Set.union" ∨ name = "Set.intersection" ∨ name = "Set.difference")
    (delta : setDelta cs name [a] [] [] [.setV xs,.setV ys] = some (.val (setValue out)))
    (typed : HasTypeVQ P B Ψ Qempty [] [] [] (setValue out) (.refined (.set a) p)) :
    Outcome.Typed P B Ψ (.val (setValue out)) (.refined (.set a) p) ∧
    AdequateResult [.setV xs,.setV ys] (.val (setValue out)) ∧ (∀ n, Outcome.val (setValue out) ≠ .exit n) := by
  refine ⟨⟨typed,set_algebra_ground a hl hr ground name known delta⟩,?_,by intro n h; cases h⟩
  intro σ _ inputs
  obtain ⟨out',hd,_,good⟩ := set_algebra_ready a hl hr ground σ
    (inputs (.setV xs) (by simp)) (inputs (.setV ys) (by simp)) name known
  have eq := Outcome.val.inj (Option.some.inj (delta.symm.trans hd))
  exact eq.symm ▸ good

theorem union_value {P B Ψ a cs xs ys left right}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (hy : HasTypeEachQ P B Ψ Qempty [] [] [] ys a)
    (ha : Ty.Annotation P [] [] a) (sat : B.sat [] a.norm TParam.keyC)
    (hl : normalizedSet cs xs = some left) (hr : normalizedSet cs ys = some right)
    (ground : (Val.setV xs).Ground ∧ (Val.setV ys).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.set a)
      (unionPredicate (.var 0) (.setValue (Val.toTermSlots xs)) (.setValue (Val.toTermSlots ys))))) :
    ∃ out, setDelta cs "Set.union" [a] [] [] [.setV xs,.setV ys] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.set a)
        (unionPredicate (.var 0) (.setValue (Val.toTermSlots xs)) (.setValue (Val.toTermSlots ys)))) ∧
      AdequateResult [.setV xs,.setV ys] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,typed,measure,bounds,_,_⟩ := algebra_common table valid hx hy ha sat hl hr "Set.union" (.inl rfl)
  obtain ⟨lower,upper⟩ := bounds rfl
  have il := input_measure (StandardKeyTyping.key_closed_slots table valid hx sat) hl
  have ir := input_measure (StandardKeyTyping.key_closed_slots table valid hy sat) hr
  have eval := union_eval measure il ir lower upper
  have refined := StandardHeadTail.refine_value typed rfl rfl ret (by
    simpa only [unionPredicate,size,Pred.open,predBind,termBind_var,termBind_measure,termBind_add,
      Option.getD_some,closed_set xs ground.1,closed_set ys ground.2] using eval)
  exact ⟨_,delta,algebra_ground hl hr ground "Set.union" (.inl rfl) delta refined⟩

theorem intersection_value {P B Ψ a cs xs ys left right}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (hy : HasTypeEachQ P B Ψ Qempty [] [] [] ys a)
    (ha : Ty.Annotation P [] [] a) (sat : B.sat [] a.norm TParam.keyC)
    (hl : normalizedSet cs xs = some left) (hr : normalizedSet cs ys = some right)
    (ground : (Val.setV xs).Ground ∧ (Val.setV ys).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.set a)
      (intersectionPredicate (.var 0) (.setValue (Val.toTermSlots xs)) (.setValue (Val.toTermSlots ys))))) :
    ∃ out, setDelta cs "Set.intersection" [a] [] [] [.setV xs,.setV ys] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.set a)
        (intersectionPredicate (.var 0) (.setValue (Val.toTermSlots xs)) (.setValue (Val.toTermSlots ys)))) ∧
      AdequateResult [.setV xs,.setV ys] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,typed,measure,_,bounds,_⟩ :=
    algebra_common table valid hx hy ha sat hl hr "Set.intersection" (.inr (.inl rfl))
  have il := input_measure (StandardKeyTyping.key_closed_slots table valid hx sat) hl
  have ir := input_measure (StandardKeyTyping.key_closed_slots table valid hy sat) hr
  have eval := intersection_eval measure il ir (bounds rfl)
  have refined := StandardHeadTail.refine_value typed rfl rfl ret (by
    simpa only [intersectionPredicate,size,Pred.open,predBind,termBind_var,termBind_measure,
      Option.getD_some,closed_set xs ground.1,closed_set ys ground.2] using eval)
  exact ⟨_,delta,algebra_ground hl hr ground "Set.intersection" (.inr (.inl rfl)) delta refined⟩

theorem difference_value {P B Ψ a cs xs ys left right}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hx : HasTypeEachQ P B Ψ Qempty [] [] [] xs a) (hy : HasTypeEachQ P B Ψ Qempty [] [] [] ys a)
    (ha : Ty.Annotation P [] [] a) (sat : B.sat [] a.norm TParam.keyC)
    (hl : normalizedSet cs xs = some left) (hr : normalizedSet cs ys = some right)
    (ground : (Val.setV xs).Ground ∧ (Val.setV ys).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.set a)
      (differencePredicate (.var 0) (.setValue (Val.toTermSlots xs))))) :
    ∃ out, setDelta cs "Set.difference" [a] [] [] [.setV xs,.setV ys] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.set a)
        (differencePredicate (.var 0) (.setValue (Val.toTermSlots xs)))) ∧
      AdequateResult [.setV xs,.setV ys] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,typed,measure,_,_,bounds⟩ :=
    algebra_common table valid hx hy ha sat hl hr "Set.difference" (.inr (.inr rfl))
  have il := input_measure (StandardKeyTyping.key_closed_slots table valid hx sat) hl
  have eval := difference_eval measure il (bounds rfl)
  have refined := StandardHeadTail.refine_value typed rfl rfl ret (by
    simpa only [differencePredicate,size,Pred.open,predBind,termBind_var,termBind_measure,
      Option.getD_some,closed_set xs ground.1] using eval)
  exact ⟨_,delta,algebra_ground hl hr ground "Set.difference" (.inr (.inr rfl)) delta refined⟩

/-! ## 署名に従う全入力の応答

型引数・実引数・Ψ・構成子の並びを任意にとり、通常の行と同じ δ が返す応答を精密な結果の型で
型付ける。表現外の大きさの停止（size）を正常値へ変えない。 -/

/-- 精密な署名の全 `BuiltinArgs` から、型引数の数・行・範囲と型引数の注釈・鍵の制約を回収する。 -/
private theorem shape {P B Ψ ts es rs ws r e} (api : API)
    (args : BuiltinArgs P B Ψ api.name (api.signature B.sat) ts es rs ws r e) :
    ∃ a, ts = [a] ∧ es = [] ∧ rs = [] ∧ Ty.Annotation P [] [] a ∧ a.norm = a ∧
      B.sat [] a.norm TParam.keyC := by
  have count := args.admissible.typeCount
  change ts.length = 1 at count
  rcases ts with _ | ⟨a,ts⟩
  · cases count
  have tail : ts = [] := List.length_eq_zero_iff.mp (by simpa using count)
  subst ts
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  exact ⟨a,rfl,rfl,rfl,args.signature.types a (by simp),(args.types a (by simp)).2,
    args.admissible.admits.2 0 _ _ rfl rfl⟩

/-- 型引数の閉じた型は、観測の束縛で変わらない。 -/
private theorem closed_type {P a} (ann : Ty.Annotation P [] [] a) (ν : ObservationEnv) :
    Ty.rawBind ⟨Ty.tvar,[],[],ν⟩ a = a := by
  rw [←Ty.rawSubstV_eq_rawBind,Ty.rawSubstV_of_wf_zero ann.wf]

local macro "arg_simp" "[" a:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,sizePredicate,addPredicate,removePredicate,unionPredicate,intersectionPredicate,
    differencePredicate,size,
    predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident] at $h:ident)

local macro "arg_simp" "[" a:ident "," c:ident "," n:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,sizePredicate,addPredicate,removePredicate,unionPredicate,intersectionPredicate,
    differencePredicate,size,
    predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident,$c:ident,$n:ident] at $h:ident)

local macro "arg_simp" "[" a:ident "," b:ident "," c:ident "," n:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,sizePredicate,addPredicate,removePredicate,unionPredicate,intersectionPredicate,
    differencePredicate,size,
    predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident,$b:ident,$c:ident,$n:ident] at $h:ident)

theorem size_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.size.name (API.size.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs "Set.size" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,rfl,rfl,rfl,ha,na,sat⟩ := shape .size args
  have values := args.arguments
  rw [api_tel B.sat .size ha.wf na] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨xs,rfl,hx⟩ := typed_set_components typed ha
    have ground := args.ground (.setV xs) (by simp)
    have bx := bind_elements xs ground
    arg_simp [bx] at rest
    cases rest with
    | done ret =>
      obtain ⟨entries,normal⟩ := set_exists table valid hx sat cs
      exact ⟨_,by simp [setDelta,normal],size_value _ (StandardKeyTyping.key_closed_slots table valid hx sat)
        normal ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩

/-- 追加と削除は同じ形の依存列（`s`・`x`）を持つ。 -/
theorem add_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.add.name (API.add.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs "Set.add" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,rfl,rfl,rfl,ha,na,sat⟩ := shape .add args
  have values := args.arguments
  rw [api_tel B.sat .add ha.wf na] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨xs,rfl,hx⟩ := typed_set_components typed ha
    have gs := args.ground (.setV xs) (by simp)
    have bx := bind_elements xs gs
    have ca := closed_type ha
    arg_simp [bx,ca,na] at rest
    cases rest with
    | param _ query done =>
      arg_simp [bx,ca,na] at done
      cases done with
      | done ret =>
        obtain ⟨entries,normal⟩ := set_exists table valid hx sat cs
        obtain ⟨code,hcode⟩ := key_code table valid query sat
        have gx := args.ground _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact add_value table valid hx ha sat query normal hcode ⟨gs,gx⟩
          ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

theorem remove_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.remove.name (API.remove.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs "Set.remove" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,rfl,rfl,rfl,ha,na,sat⟩ := shape .remove args
  have values := args.arguments
  rw [api_tel B.sat .remove ha.wf na] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨xs,rfl,hx⟩ := typed_set_components typed ha
    have gs := args.ground (.setV xs) (by simp)
    have bx := bind_elements xs gs
    have ca := closed_type ha
    arg_simp [bx,ca,na] at rest
    cases rest with
    | param _ query done =>
      arg_simp [bx,ca,na] at done
      cases done with
      | done ret =>
        obtain ⟨entries,normal⟩ := set_exists table valid hx sat cs
        obtain ⟨code,hcode⟩ := key_code table valid query sat
        have gx := args.ground _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact remove_value table valid hx ha sat normal hcode ⟨gs,gx⟩
          ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

theorem union_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.union.name (API.union.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs "Set.union" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,rfl,rfl,rfl,ha,na,sat⟩ := shape .union args
  have values := args.arguments
  rw [api_tel B.sat .union ha.wf na] at values
  simp only [API.tel] at values
  cases values with
  | param _ left rest =>
    obtain ⟨xs,rfl,hx⟩ := typed_set_components left ha
    have gl := args.ground (.setV xs) (by simp)
    have bx := bind_elements xs gl
    have ca := closed_type ha
    arg_simp [bx,ca,na] at rest
    cases rest with
    | param _ right done =>
      obtain ⟨ys,rfl,hy⟩ := typed_set_components right ha
      have gr := args.ground (.setV ys) (List.mem_cons_of_mem _ List.mem_cons_self)
      have byy := bind_elements ys gr
      arg_simp [bx,byy,ca,na] at done
      cases done with
      | done ret =>
        obtain ⟨left,hl⟩ := set_exists table valid hx sat cs
        obtain ⟨right,hr⟩ := set_exists table valid hy sat cs
        exact union_value table valid hx hy ha sat hl hr ⟨gl,gr⟩ ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

theorem intersection_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.intersection.name (API.intersection.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs "Set.intersection" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,rfl,rfl,rfl,ha,na,sat⟩ := shape .intersection args
  have values := args.arguments
  rw [api_tel B.sat .intersection ha.wf na] at values
  simp only [API.tel] at values
  cases values with
  | param _ left rest =>
    obtain ⟨xs,rfl,hx⟩ := typed_set_components left ha
    have gl := args.ground (.setV xs) (by simp)
    have bx := bind_elements xs gl
    have ca := closed_type ha
    arg_simp [bx,ca,na] at rest
    cases rest with
    | param _ right done =>
      obtain ⟨ys,rfl,hy⟩ := typed_set_components right ha
      have gr := args.ground (.setV ys) (List.mem_cons_of_mem _ List.mem_cons_self)
      have byy := bind_elements ys gr
      arg_simp [bx,byy,ca,na] at done
      cases done with
      | done ret =>
        obtain ⟨left,hl⟩ := set_exists table valid hx sat cs
        obtain ⟨right,hr⟩ := set_exists table valid hy sat cs
        exact intersection_value table valid hx hy ha sat hl hr ⟨gl,gr⟩ ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

theorem difference_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.difference.name (API.difference.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs "Set.difference" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,rfl,rfl,rfl,ha,na,sat⟩ := shape .difference args
  have values := args.arguments
  rw [api_tel B.sat .difference ha.wf na] at values
  simp only [API.tel] at values
  cases values with
  | param _ left rest =>
    obtain ⟨xs,rfl,hx⟩ := typed_set_components left ha
    have gl := args.ground (.setV xs) (by simp)
    have bx := bind_elements xs gl
    have ca := closed_type ha
    arg_simp [bx,ca,na] at rest
    cases rest with
    | param _ right done =>
      obtain ⟨ys,rfl,hy⟩ := typed_set_components right ha
      have gr := args.ground (.setV ys) (List.mem_cons_of_mem _ List.mem_cons_self)
      have byy := bind_elements ys gr
      arg_simp [bx,byy,ca,na] at done
      cases done with
      | done ret =>
        obtain ⟨left,hl⟩ := set_exists table valid hx sat cs
        obtain ⟨right,hr⟩ := set_exists table valid hy sat cs
        exact difference_value table valid hx hy ha sat hl hr ⟨gl,gr⟩ ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

/-- 六つの精密な署名に従う全入力で、通常の行と同じ δ の応答を精密な型で型付ける。
鍵の符号化は表（`StandardKeyTyping.Table`）から読み、構成子の並び `cs` は任意である。 -/
theorem response {P B Ψ ts es rs ws r e} (api : API) (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ api.name (api.signature B.sat) ts es rs ws r e) :
    ∃ out, setDelta cs api.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  cases api
  · exact size_response table valid cs args
  · exact add_response table valid cs args
  · exact remove_response table valid cs args
  · exact union_response table valid cs args
  · exact intersection_response table valid cs args
  · exact difference_response table valid cs args

/-! ## 署名の表

δ は与えた表のものをそのまま使い、六つの名前の署名だけを精密にする。合成表の行
（`collectionProvider` の δ）への接続は、この表の δ が元の表の δ と同じであることで行う。 -/

def lookup (sat : List TParam → Ty → TParam → Prop) (name : PrimName) : Option PrimSig :=
  if name = "Set.size" then some (sizeSignature sat)
  else if name = "Set.add" then some (addSignature sat)
  else if name = "Set.remove" then some (removeSignature sat)
  else if name = "Set.union" then some (unionSignature sat)
  else if name = "Set.intersection" then some (intersectionSignature sat)
  else if name = "Set.difference" then some (differenceSignature sat)
  else none

theorem lookup_name (sat : List TParam → Ty → TParam → Prop) (api : API) :
    lookup sat api.name = some (api.signature sat) := by
  cases api <;> simp [lookup,API.name,API.base,SetAPI.name,sizeSignature,addSignature,removeSignature,
    unionSignature,intersectionSignature,differenceSignature]

/-- 元の表の δ を保ち、六つの名前の署名だけを精密にした表。 -/
def withSignatures (base : Builtins) (sat : List TParam → Ty → TParam → Prop) : Builtins :=
  {base with sig := lookup sat}

/-- 精密にしても、元の表の応答の算法を変えない。 -/
theorem withSignatures_delta (base : Builtins) (sat : List TParam → Ty → TParam → Prop) :
    (withSignatures base sat).delta = base.delta := rfl

theorem withSignatures_sig (base : Builtins) (sat : List TParam → Ty → TParam → Prop) (api : API) :
    (withSignatures base sat).sig api.name = some (api.signature sat) :=
  lookup_name sat api

end
end Benitoite.Release.Refinement.StandardSetSizeRelations
