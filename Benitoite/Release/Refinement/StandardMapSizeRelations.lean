import Benitoite.Release.Refinement.StandardCollectionResponse
import Benitoite.Release.Refinement.StandardHeadTailResponse

/-!
# Map.size・set・remove・keys・values の大きさの精密な行

通常の行（`StandardCollections.MapAPI`）と同じ δ（`mapDelta`）を共有し、署名の結果の型だけに入力の
Map の大きさとの関係を記す。`set` は同じ鍵の有無で n か n+1、`remove` は n か n−1 になるので、
二つの枝の論理和にする（常に一方の等号にはしない）。正常値の篩は実際の応答の値の観測から証明し、
入力へ大きさの仮定を足さない。述語は表層の構文で書ける形（`=`・`+`・`-`・`or`）に限る。
-/
namespace Benitoite.Release.Refinement.StandardMapSizeRelations
noncomputable section
open StandardCollections
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def size (t : Term) : Term := .measure .mapSize t
def length (t : Term) : Term := .measure .listLength t

/-- 大きさの結果は、入力の Map の大きさと等しい（`List.length` の精密な行と同じ向き）。 -/
def sizePredicate (result m : Term) : Pred := .eq result (size m)
/-- 設定の結果の大きさは、入力と等しいか一つ大きい。 -/
def setPredicate (result m : Term) : Pred :=
  .or (.eq (size result) (size m)) (.eq (size result) (.add (size m) (.integer 1)))
/-- 削除の結果の大きさは、入力と等しいか一つ小さい。`Map.size(m) - 1` の写しは `M(m) + (-1)` である。 -/
def removePredicate (result m : Term) : Pred :=
  .or (.eq (size result) (size m)) (.eq (size result) (.add (size m) (.integer (-1))))
/-- 鍵と値の列の長さは、入力の Map の大きさと等しい（`Map.toList` の精密な行と同じ向き）。 -/
def projectionPredicate (result m : Term) : Pred := .eq (length result) (size m)

/-- 精密にする五つの名前。通常の行の API の部分集合である。 -/
inductive API where
  | size | set | remove | keys | values
  deriving DecidableEq

def API.base : API → MapAPI
  | .size => .size | .set => .set | .remove => .remove | .keys => .keys | .values => .values

def API.name (api : API) : PrimName := api.base.name

/-- 結果の篩。`.var 0` は結果、`.var 1` 以降は後ろの引数から数える（m は size・keys・values で 1、
remove で 2、set で 3）。 -/
def API.predicate : API → Pred
  | .size => sizePredicate (.var 0) (.var 1)
  | .set => setPredicate (.var 0) (.var 3)
  | .remove => removePredicate (.var 0) (.var 2)
  | .keys | .values => projectionPredicate (.var 0) (.var 1)

/-- 大きさの関係を後続の契約へ渡すため、通常の署名の結果の型に篩を足す。 -/
def API.signature (sat : List TParam → Ty → TParam → Prop) (api : API) : PrimSig :=
  ⟨[⟨TParam.keyC,.value⟩,TypeCtx.valueParam],0,api.base.names,api.base.inputs (.tvar 0) (.tvar 1),
    .refined (api.base.result (.tvar 0) (.tvar 1)) api.predicate,Eff.empty,
    (fun C ts => ts.length = 2 ∧ ∀ (i : Nat) (t : Ty) (p : TParam),
      ts[i]? = some t → [TParam.keyC,{}][i]? = some p → sat C t p),
    .pure,none,[],.untargeted⟩

def sizeSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .size
def setSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .set
def removeSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .remove
def keysSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .keys
def valuesSignature (sat : List TParam → Ty → TParam → Prop) : PrimSig := API.signature sat .values

/-- 精密な署名は、通常の署名の結果の型に篩を足しただけである。 -/
theorem signature_erases (sat : List TParam → Ty → TParam → Prop) (api : API) :
    {api.signature sat with ret := (api.base.signature sat).ret} = api.base.signature sat := by
  cases api <;> rfl

private theorem empty_range : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
  funext x; cases x <;> simp [mapRangeAtoms]

/-- 型引数を具体化した依存列。 -/
def API.tel (a b : Ty) : API → Tel
  | .size => .param "m" (.map a b)
      (.done (.refined (.base .integer) (sizePredicate (.var 0) (.var 1))) Eff.empty)
  | .set => .param "m" (.map a b) (.param "k" a (.param "value" b
      (.done (.refined (.map a b) (setPredicate (.var 0) (.var 3))) Eff.empty)))
  | .remove => .param "m" (.map a b) (.param "k" a
      (.done (.refined (.map a b) (removePredicate (.var 0) (.var 2))) Eff.empty))
  | .keys => .param "m" (.map a b)
      (.done (.refined (.list a) (projectionPredicate (.var 0) (.var 1))) Eff.empty)
  | .values => .param "m" (.map a b)
      (.done (.refined (.list b) (projectionPredicate (.var 0) (.var 1))) Eff.empty)

theorem api_tel (sat : List TParam → Ty → TParam → Prop) (api : API) {a b : Ty}
    (wa : a.WF 0 0 0) (wb : b.WF 0 0 0) (na : a.norm = a) (nb : b.norm = b) :
    instantiatedTel (Tel.instR [] (api.signature sat).tel) [a,b] [] = api.tel a b := by
  cases api <;>
  simp [API.signature,API.predicate,API.base,API.tel,MapAPI.names,MapAPI.inputs,MapAPI.result,
    sizePredicate,setPredicate,removePredicate,projectionPredicate,size,length,
    PrimSig.tel,signatureTel,instantiatedTel,Tel.instR,Tel.substRAt,
    Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,mapRangesTys,Tel.bind,
    Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,rowFails,substAtoms_nil,instAtoms_nil,predBind,termBind,termBind?,
    upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,Pred.conjuncts,
    Pred.ofConjuncts,Ty.core,Ty.shiftV,shiftVTys,Eff.shiftV,empty_range,na,nb,
    Ty.shiftV_of_wf_zero wa,Ty.shiftV_of_wf_zero wb]

/-! ## 正常値の篩の評価

実際の δ が返す値の観測で、述語が真になることを示す。Map の大きさを具体化しない。 -/

private theorem eq_eval {t u : Term} {n : Int}
    (ht : t.observe (fun _ => none) = some (.integer n))
    (hu : u.observe (fun _ => none) = some (.integer n)) :
    (Pred.eq t u).evalWith (fun _ => none) = some true := by
  simp [Pred.evalWith,Pred.atomReady,termReady,ht,hu,Term.observe_sound_integer ht,Term.observe_sound_integer hu,
    Pred.atomValue,integerAs,observeAs,Term.interpret,Observation.sort,Observation.integerD]

private theorem or_left {p q : Pred} (h : p.evalWith (fun _ => none) = some true) :
    (Pred.or p q).evalWith (fun _ => none) = some true := by
  simp only [Pred.evalWith,h]

private theorem or_right {p q : Pred} (h : q.evalWith (fun _ => none) = some true) :
    (Pred.or p q).evalWith (fun _ => none) = some true := by
  simp only [Pred.evalWith,h]
  cases p.evalWith (fun _ => none) with
  | none => rfl
  | some b => cases b <;> rfl

private theorem add_observe {t : Term} {n c : Int}
    (ht : t.observe (fun _ => none) = some (.integer n)) :
    (Term.add t (.integer c)).observe (fun _ => none) = some (.integer (n + c)) := by
  simp [Term.observe,ht]

/-- 鍵の列が閉じた Map の値の観測の大きさは、正規化した項目の数である。 -/
private theorem input_measure {cs ks vs entries}
    (closed : Key.ClosedSlots (Val.toTermSlots ks)) (normal : normalizedMap cs ks vs = some entries) :
    (size (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs))).observe (fun _ => none) =
      some (.integer entries.length) :=
  normalized_map_measure (fun _ => none) closed normal

theorem size_eval {n : Int} {m : Term}
    (hm : (size m).observe (fun _ => none) = some (.integer n)) :
    (sizePredicate (.integer n) m).evalWith (fun _ => none) = some true :=
  eq_eval (by simp [Term.observe]) hm

theorem set_eval {r m : Term} {n : Nat} (member : Prop) [Decidable member]
    (hr : (size r).observe (fun _ => none) =
      some (.integer (Int.ofNat (if member then n else n + 1))))
    (hm : (size m).observe (fun _ => none) = some (.integer n)) :
    (setPredicate r m).evalWith (fun _ => none) = some true := by
  by_cases h : member
  · exact or_left (eq_eval (by simpa [h] using hr) hm)
  · apply or_right
    exact eq_eval (by simpa [h] using hr) (by simpa using add_observe (c := 1) hm)

theorem remove_eval {r m : Term} {n : Nat} (member : Prop) [Decidable member] (positive : member → 0 < n)
    (hr : (size r).observe (fun _ => none) =
      some (.integer (Int.ofNat (if member then n - 1 else n))))
    (hm : (size m).observe (fun _ => none) = some (.integer n)) :
    (removePredicate r m).evalWith (fun _ => none) = some true := by
  by_cases h : member
  · have pos := positive h
    have shifted : ((n - 1 : Nat) : Int) = (n : Int) + -1 := by omega
    apply or_right
    exact eq_eval (by simpa [h,shifted] using hr) (add_observe (c := -1) hm)
  · exact or_left (eq_eval (by simpa [h] using hr) hm)

theorem projection_eval {xs : List Val} {m : Term} {n : Nat} (hlen : xs.length = n)
    (hm : (size m).observe (fun _ => none) = some (.integer n)) :
    (projectionPredicate (.listValue (Val.toTermSlots xs)) m).evalWith (fun _ => none) = some true := by
  apply eq_eval _ hm
  simp [length,Term.observe,Observation.measure,Val.toTermSlots_eq_map,MatchFacts.observeSlots_length,interpretSlots_length,hlen]

private def one : Term := .integer 1
private def m1 : Term := .mapValue [some one] [some one]
private def m0 : Term := .mapValue [] []

local macro "example_simp" : tactic => `(tactic|
  simp [sizePredicate,setPredicate,removePredicate,projectionPredicate,size,length,m1,m0,one,
    Pred.evalWith,Pred.atomReady,Pred.atomValue,termReady,Term.observe,Term.interpret,integerAs,
    observeAs,Observation.sort,Observation.measure,Observation.integerD,observeSlots,interpretSlots,mapKeys,
    mapKeys.go,insertKey,Observation.keyCode?])

/-- 述語は空でない。契約を越える組（大きさの合わない結果）では偽になる。 -/
example : (sizePredicate (.integer 2) m1).evalWith (fun _ => none) = some false := by example_simp
example : (setPredicate m0 m1).evalWith (fun _ => none) = some false := by example_simp
example : (removePredicate m1 m0).evalWith (fun _ => none) = some false := by example_simp
example : (projectionPredicate (.listValue []) m1).evalWith (fun _ => none) = some false := by example_simp

/-! ## 結果の値の閉じ方と適切さ

通常の行（`StandardCollectionResponse`）の非公開の補助と同じ内容である。結果の各要素は入力の
Map の鍵か値なので、入力の閉じ方と適切さを受け継ぐ。 -/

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

private theorem list_projection_ground {cs ks vs entries} (normal : normalizedMap cs ks vs = some entries)
    (ground : (Val.mapV ks vs).Ground) (value : Bool) :
    (Val.list (entries.map (if value then MapEntry.value else MapEntry.key))).Ground := by
  apply close_elements
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have mem := normalized_map_members normal e he
  cases value
  · exact closed_elements ground.1 _ mem.1
  · exact closed_elements ground.2 _ mem.2

private theorem list_projection_adequate {cs ks vs entries σ} (normal : normalizedMap cs ks vs = some entries)
    (adequate : (Val.mapV ks vs).Adequate σ) (value : Bool) :
    (Val.list (entries.map (if value then MapEntry.value else MapEntry.key))).Adequate σ := by
  apply adequate_elements_intro
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have mem := normalized_map_members normal e he
  cases value
  · exact adequate_elements adequate.1 _ mem.1
  · exact adequate_elements adequate.2 _ mem.2

private theorem closed_map (ks vs : List Val) (g : (Val.mapV ks vs).Ground) (ν : ObservationEnv) :
    termBind ν (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs)) =
      .mapValue (Val.toTermSlots ks) (Val.toTermSlots vs) := by
  unfold termBind
  rw [Term.bind_closed (Val.observation_wf g rfl) ν]
  rfl

private theorem bind_keys (ks vs : List Val) (g : (Val.mapV ks vs).Ground) (ν : ObservationEnv) :
    bindSlots ν (Val.toTermSlots ks) = Val.toTermSlots ks :=
  (Term.mapValue.inj (Option.some.inj (Term.bind_closed (Val.observation_wf g rfl) ν))).1

private theorem bind_values (ks vs : List Val) (g : (Val.mapV ks vs).Ground) (ν : ObservationEnv) :
    bindSlots ν (Val.toTermSlots vs) = Val.toTermSlots vs :=
  (Term.mapValue.inj (Option.some.inj (Term.bind_closed (Val.observation_wf g rfl) ν))).2

private theorem key_code {P B Ψ a v} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (typed : HasTypeVQ P B Ψ Qempty [] [] [] v a)
    (sat : B.sat [] a.norm TParam.keyC) : ∃ c, valKeyCode v = some c := by
  obtain ⟨t,c,term,code⟩ := StandardKeyTyping.KeyObservation.code
    (StandardKeyTyping.key_table_sound table valid sat) typed (fun _ => none)
  exact ⟨c,by simp [valKeyCode,term,code]⟩

/-! ## 型の付いた実入力の正常値 -/

/-- 大きさ。表現外の大きさは通常の行と同じ停止に残し、正常値へ変えない。 -/
theorem size_value {P B Ψ cs ks vs entries} (ws : List Val)
    (closed : Key.ClosedSlots (Val.toTermSlots ks)) (normal : normalizedMap cs ks vs = some entries)
    (ground : (Val.mapV ks vs).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.base .integer)
      (sizePredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs))))) :
    Outcome.Typed P B Ψ (countReply entries.length) (.refined (.base .integer)
      (sizePredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs)))) ∧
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
    have measure : (size (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs))).observe (fun _ => none) =
        some (.integer (Benitoite.Release.Integer64Value.toInt value)) := by
      rw [eq64]; exact input_measure closed normal
    have refined := StandardHeadTail.refine_value typed rfl (sort := .integer) rfl ret (by
      simpa only [sizePredicate,size,Pred.open,predBind,termBind_var,termBind_measure,Option.getD_some,
        closed_map ks vs ground] using size_eval measure)
    simp only [countReply,converted]
    exact ⟨⟨refined,trivial⟩,by intro σ _ _; trivial,by intro n; simp⟩

/-- 設定。結果の大きさは同じ鍵の有無で n か n+1 になる（`map_set_measure`）。 -/
theorem set_value {P B Ψ a b cs ks vs entries k v code}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hk : HasTypeEachQ P B Ψ Qempty [] [] [] ks a) (hv : HasTypeEachQ P B Ψ Qempty [] [] [] vs b)
    (ha : Ty.Annotation P [] [] a) (hb : Ty.Annotation P [] [] b) (sat : B.sat [] a.norm TParam.keyC)
    (key : HasTypeVQ P B Ψ Qempty [] [] [] k a) (value : HasTypeVQ P B Ψ Qempty [] [] [] v b)
    (normal : normalizedMap cs ks vs = some entries) (hcode : valKeyCode k = some code)
    (ground : (Val.mapV ks vs).Ground ∧ k.Ground ∧ v.Ground)
    (ret : Ty.Annotation P [] [] (.refined (.map a b)
      (setPredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs))))) :
    ∃ out, mapDelta cs "Map.set" [a,b] [] [] [.mapV ks vs,k,v] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.map a b)
        (setPredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs)))) ∧
      AdequateResult [.mapV ks vs,k,v] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,measure⟩ := map_set_measure table valid hk hv ha hb sat key value normal hcode (fun _ => none)
  obtain ⟨out',delta',typed,_⟩ := map_set_reply hk hv ha hb sat key value normal hcode
  have same : mapValue out' = mapValue out := Outcome.val.inj (Option.some.inj (delta'.symm.trans delta))
  rw [same] at typed
  have input := input_measure (vs := vs) (StandardKeyTyping.key_closed_slots table valid hk sat) normal
  have eval := set_eval (code ∈ entries.map MapEntry.code) measure input
  refine ⟨_,delta,⟨StandardHeadTail.refine_value typed rfl rfl ret ?_,
    map_update_ground a b normal hcode ground (.inl delta)⟩,?_,by intro n h; cases h⟩
  · simpa only [setPredicate,size,Pred.open,predBind,termBind_var,termBind_measure,termBind_add,
      termBind_integer,Option.getD_some,closed_map ks vs ground.1] using eval
  · intro σ _ inputs
    obtain ⟨changed,removed,hd,_,_,good,_,_⟩ := map_update_ready a b normal hcode ground σ
      (inputs (.mapV ks vs) (by simp)) (inputs _ (by simp)) (inputs _ (by simp))
    have eq := Outcome.val.inj (Option.some.inj (delta.symm.trans hd))
    exact eq.symm ▸ good

/-- 削除。結果の大きさは同じ鍵の有無で n−1 か n になる（`map_remove_measure`）。 -/
theorem remove_value {P B Ψ a b cs ks vs entries k code}
    (table : StandardKeyTyping.Table P B) (valid : P.VarianceValid)
    (hk : HasTypeEachQ P B Ψ Qempty [] [] [] ks a) (hv : HasTypeEachQ P B Ψ Qempty [] [] [] vs b)
    (ha : Ty.Annotation P [] [] a) (hb : Ty.Annotation P [] [] b) (sat : B.sat [] a.norm TParam.keyC)
    (normal : normalizedMap cs ks vs = some entries) (hcode : valKeyCode k = some code)
    (ground : (Val.mapV ks vs).Ground ∧ k.Ground)
    (ret : Ty.Annotation P [] [] (.refined (.map a b)
      (removePredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs))))) :
    ∃ out, mapDelta cs "Map.remove" [a,b] [] [] [.mapV ks vs,k] = some out ∧
      Outcome.Typed P B Ψ out (.refined (.map a b)
        (removePredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs)))) ∧
      AdequateResult [.mapV ks vs,k] out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨out,delta,measure⟩ := map_remove_measure table valid hk hv ha hb sat normal hcode (fun _ => none)
  have reply := map_remove_reply hk hv ha hb sat normal hcode
  have same : mapValue (removeCode code entries) = mapValue out :=
    Outcome.val.inj (Option.some.inj (reply.1.symm.trans delta))
  have typed := reply.2.1
  rw [same] at typed
  have input := input_measure (vs := vs) (StandardKeyTyping.key_closed_slots table valid hk sat) normal
  have positive : code ∈ entries.map MapEntry.code → 0 < entries.length := by
    intro mem
    simpa only [List.length_map] using List.length_pos_of_mem mem
  have eval := remove_eval (code ∈ entries.map MapEntry.code) positive measure input
  have gs : (Val.mapV ks vs).Ground ∧ k.Ground ∧ (Val.const .unit).Ground := ⟨ground.1,ground.2,trivial⟩
  refine ⟨_,delta,⟨StandardHeadTail.refine_value typed rfl rfl ret ?_,
    map_update_ground a b normal hcode gs (.inr delta)⟩,?_,by intro n h; cases h⟩
  · simpa only [removePredicate,size,Pred.open,predBind,termBind_var,termBind_measure,termBind_add,
      termBind_integer,Option.getD_some,closed_map ks vs ground.1] using eval
  · intro σ _ inputs
    obtain ⟨changed,removed,_,hd,_,_,_,good⟩ := map_update_ready a b normal hcode gs σ
      (inputs (.mapV ks vs) (by simp)) (inputs _ (by simp)) trivial
    have eq := Outcome.val.inj (Option.some.inj (delta.symm.trans hd))
    exact eq.symm ▸ good

/-- 鍵と値の列。どちらも正規化した項目の射影であり、長さは項目の数である。 -/
theorem projection_value {P B Ψ a b cs ks vs entries} (value : Bool)
    (hk : HasTypeEachQ P B Ψ Qempty [] [] [] ks a) (hv : HasTypeEachQ P B Ψ Qempty [] [] [] vs b)
    (ha : Ty.Annotation P [] [] a) (hb : Ty.Annotation P [] [] b)
    (closed : Key.ClosedSlots (Val.toTermSlots ks)) (normal : normalizedMap cs ks vs = some entries)
    (ground : (Val.mapV ks vs).Ground)
    (ret : Ty.Annotation P [] [] (.refined (.list (if value then b else a))
      (projectionPredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs))))) :
    mapDelta cs (if value then "Map.values" else "Map.keys") [a,b] [] [] [.mapV ks vs] =
      some (.val (.list (entries.map (if value then MapEntry.value else MapEntry.key)))) ∧
    Outcome.Typed P B Ψ (.val (.list (entries.map (if value then MapEntry.value else MapEntry.key))))
      (.refined (.list (if value then b else a))
        (projectionPredicate (.var 0) (.mapValue (Val.toTermSlots ks) (Val.toTermSlots vs)))) ∧
    AdequateResult [.mapV ks vs] (.val (.list (entries.map (if value then MapEntry.value else MapEntry.key)))) ∧
    (∀ n, Outcome.val (.list (entries.map (if value then MapEntry.value else MapEntry.key))) ≠ .exit n) := by
  have reply := map_projections_reply hk hv ha hb normal
  have typed : HasTypeVQ P B Ψ Qempty [] [] [] (.list (entries.map (if value then MapEntry.value else MapEntry.key)))
      (.list (if value then b else a)) := by
    cases value
    · exact reply.1.2
    · exact reply.2.1.2
  have delta : mapDelta cs (if value then "Map.values" else "Map.keys") [a,b] [] [] [.mapV ks vs] =
      some (.val (.list (entries.map (if value then MapEntry.value else MapEntry.key)))) := by
    cases value
    · exact reply.1.1
    · exact reply.2.1.1
  have eval := projection_eval (xs := entries.map (if value then MapEntry.value else MapEntry.key))
    (by simp) (input_measure closed normal)
  refine ⟨delta,⟨StandardHeadTail.refine_value typed rfl (sort := .list) (by cases value <;> rfl) ret ?_,
    list_projection_ground normal ground value⟩,?_,by intro n h; cases h⟩
  · simpa only [projectionPredicate,size,length,Pred.open,predBind,termBind_var,termBind_measure,
      Option.getD_some,closed_map ks vs ground] using eval
  · intro σ _ inputs
    exact list_projection_adequate normal (inputs _ (by simp)) value

/-! ## 署名に従う全入力の応答

型引数・実引数・Ψ・構成子の並びを任意にとり、通常の行と同じ δ が返す応答を精密な結果の型で
型付ける。表現外の大きさの停止（size）を正常値へ変えない。 -/

/-- 精密な署名の全 `BuiltinArgs` から、型引数の数・行・範囲と型引数の注釈・鍵の制約を回収する。 -/
private theorem shape {P B Ψ ts es rs ws r e} (api : API)
    (args : BuiltinArgs P B Ψ api.name (api.signature B.sat) ts es rs ws r e) :
    ∃ a b, ts = [a,b] ∧ es = [] ∧ rs = [] ∧ Ty.Annotation P [] [] a ∧ Ty.Annotation P [] [] b ∧
      a.norm = a ∧ b.norm = b ∧ B.sat [] a.norm TParam.keyC := by
  have count := args.admissible.typeCount
  change ts.length = 2 at count
  rcases ts with _ | ⟨a,ts⟩
  · cases count
  rcases ts with _ | ⟨b,ts⟩
  · cases count
  have tail : ts = [] := List.length_eq_zero_iff.mp (by simpa using count)
  subst ts
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst es; subst rs
  exact ⟨a,b,rfl,rfl,rfl,args.signature.types a (by simp),args.signature.types b (by simp),
    (args.types a (by simp)).2,(args.types b (by simp)).2,args.admissible.admits.2 0 _ _ rfl rfl⟩

/-- 型引数の閉じた型は、観測の束縛で変わらない。 -/
private theorem closed_type {P a} (ann : Ty.Annotation P [] [] a) (ν : ObservationEnv) :
    Ty.rawBind ⟨Ty.tvar,[],[],ν⟩ a = a := by
  rw [←Ty.rawSubstV_eq_rawBind,Ty.rawSubstV_of_wf_zero ann.wf]

local macro "arg_simp" "[" a:ident "," b:ident "]" "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,sizePredicate,setPredicate,removePredicate,projectionPredicate,size,length,
    predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident,$b:ident] at $h:ident)

local macro "arg_simp" "[" a:ident "," b:ident "," c:ident "," d:ident "," n:ident "," m:ident "]"
    "at" h:ident : tactic => `(tactic|
  simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
    SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
    instAtoms_nil,sizePredicate,setPredicate,removePredicate,projectionPredicate,size,length,
    predBind,termBind,termBind?,upValues,Val.toTerm?,Ty.shiftV,
    ←Val.toTermSlots_eq_map,$a:ident,$b:ident,$c:ident,$d:ident,$n:ident,$m:ident] at $h:ident)

theorem size_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.size.name (API.size.signature B.sat) ts es rs ws r e) :
    ∃ out, mapDelta cs "Map.size" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,b,rfl,rfl,rfl,ha,hb,na,nb,sat⟩ := shape .size args
  have values := args.arguments
  rw [api_tel B.sat .size ha.wf hb.wf na nb] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨ks,vs,rfl,hk,_,len⟩ := typed_map_components typed ha hb
    have ground := args.ground (.mapV ks vs) (by simp)
    have bk := bind_keys ks vs ground
    have bv := bind_values ks vs ground
    arg_simp [bk,bv] at rest
    cases rest with
    | done ret =>
      obtain ⟨entries,normal⟩ := normalized_map_exists table valid hk sat cs vs len
      exact ⟨_,by simp [mapDelta,normal],size_value _ (StandardKeyTyping.key_closed_slots table valid hk sat)
        normal ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩

theorem set_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.set.name (API.set.signature B.sat) ts es rs ws r e) :
    ∃ out, mapDelta cs "Map.set" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,b,rfl,rfl,rfl,ha,hb,na,nb,sat⟩ := shape .set args
  have values := args.arguments
  rw [api_tel B.sat .set ha.wf hb.wf na nb] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨ks,vs,rfl,hk,hv,len⟩ := typed_map_components typed ha hb
    have gm := args.ground (.mapV ks vs) (by simp)
    have bk := bind_keys ks vs gm
    have bv := bind_values ks vs gm
    have ca := closed_type ha
    have cb := closed_type hb
    arg_simp [bk,bv,ca,cb,na,nb] at rest
    cases rest with
    | param _ key rest =>
      arg_simp [bk,bv,ca,cb,na,nb] at rest
      cases rest with
      | param _ value done =>
        arg_simp [bk,bv,ca,cb,na,nb] at done
        cases done with
        | done ret =>
          obtain ⟨entries,normal⟩ := normalized_map_exists table valid hk sat cs vs len
          obtain ⟨code,hcode⟩ := key_code table valid key sat
          have gk := args.ground _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have gv := args.ground _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          exact set_value table valid hk hv ha hb sat key value normal hcode ⟨gm,gk,gv⟩
            ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

theorem remove_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.remove.name (API.remove.signature B.sat) ts es rs ws r e) :
    ∃ out, mapDelta cs "Map.remove" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,b,rfl,rfl,rfl,ha,hb,na,nb,sat⟩ := shape .remove args
  have values := args.arguments
  rw [api_tel B.sat .remove ha.wf hb.wf na nb] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨ks,vs,rfl,hk,hv,len⟩ := typed_map_components typed ha hb
    have gm := args.ground (.mapV ks vs) (by simp)
    have bk := bind_keys ks vs gm
    have bv := bind_values ks vs gm
    have ca := closed_type ha
    have cb := closed_type hb
    arg_simp [bk,bv,ca,cb,na,nb] at rest
    cases rest with
    | param _ key done =>
      arg_simp [bk,bv,ca,cb,na,nb] at done
      cases done with
      | done ret =>
        obtain ⟨entries,normal⟩ := normalized_map_exists table valid hk sat cs vs len
        obtain ⟨code,hcode⟩ := key_code table valid key sat
        have gk := args.ground _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact remove_value table valid hk hv ha hb sat normal hcode ⟨gm,gk⟩
          ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩

theorem keys_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.keys.name (API.keys.signature B.sat) ts es rs ws r e) :
    ∃ out, mapDelta cs "Map.keys" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,b,rfl,rfl,rfl,ha,hb,na,nb,sat⟩ := shape .keys args
  have values := args.arguments
  rw [api_tel B.sat .keys ha.wf hb.wf na nb] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨ks,vs,rfl,hk,hv,len⟩ := typed_map_components typed ha hb
    have ground := args.ground (.mapV ks vs) (by simp)
    have bk := bind_keys ks vs ground
    have bv := bind_values ks vs ground
    have ca := closed_type ha
    have cb := closed_type hb
    arg_simp [bk,bv,ca,cb,na,nb] at rest
    cases rest with
    | done ret =>
      obtain ⟨entries,normal⟩ := normalized_map_exists table valid hk sat cs vs len
      have reply := projection_value false hk hv ha hb (StandardKeyTyping.key_closed_slots table valid hk sat)
        normal ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩
      exact ⟨_,reply.1,reply.2⟩

theorem values_response {P B Ψ ts es rs ws r e} (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ API.values.name (API.values.signature B.sat) ts es rs ws r e) :
    ∃ out, mapDelta cs "Map.values" ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  obtain ⟨a,b,rfl,rfl,rfl,ha,hb,na,nb,sat⟩ := shape .values args
  have values := args.arguments
  rw [api_tel B.sat .values ha.wf hb.wf na nb] at values
  simp only [API.tel] at values
  cases values with
  | param _ typed rest =>
    obtain ⟨ks,vs,rfl,hk,hv,len⟩ := typed_map_components typed ha hb
    have ground := args.ground (.mapV ks vs) (by simp)
    have bk := bind_keys ks vs ground
    have bv := bind_values ks vs ground
    have ca := closed_type ha
    have cb := closed_type hb
    arg_simp [bk,bv,ca,cb,na,nb] at rest
    cases rest with
    | done ret =>
      obtain ⟨entries,normal⟩ := normalized_map_exists table valid hk sat cs vs len
      have reply := projection_value true hk hv ha hb (StandardKeyTyping.key_closed_slots table valid hk sat)
        normal ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩
      exact ⟨_,reply.1,reply.2⟩

/-- 五つの精密な署名に従う全入力で、通常の行と同じ δ の応答を精密な型で型付ける。
鍵の符号化は表（`StandardKeyTyping.Table`）から読み、構成子の並び `cs` は任意である。 -/
theorem response {P B Ψ ts es rs ws r e} (api : API) (table : StandardKeyTyping.Table P B)
    (valid : P.VarianceValid) (cs : List ConName)
    (args : BuiltinArgs P B Ψ api.name (api.signature B.sat) ts es rs ws r e) :
    ∃ out, mapDelta cs api.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ n, out ≠ .exit n) := by
  cases api
  · exact size_response table valid cs args
  · exact set_response table valid cs args
  · exact remove_response table valid cs args
  · exact keys_response table valid cs args
  · exact values_response table valid cs args

/-! ## 署名の表

δ は与えた表のものをそのまま使い、五つの名前の署名だけを精密にする。合成表の行
（`collectionProvider` の δ）への接続は、この表の δ が元の表の δ と同じであることで行う。 -/

def lookup (sat : List TParam → Ty → TParam → Prop) (name : PrimName) : Option PrimSig :=
  if name = "Map.size" then some (sizeSignature sat)
  else if name = "Map.set" then some (setSignature sat)
  else if name = "Map.remove" then some (removeSignature sat)
  else if name = "Map.keys" then some (keysSignature sat)
  else if name = "Map.values" then some (valuesSignature sat)
  else none

theorem lookup_name (sat : List TParam → Ty → TParam → Prop) (api : API) :
    lookup sat api.name = some (api.signature sat) := by
  cases api <;> simp [lookup,API.name,API.base,MapAPI.name,sizeSignature,setSignature,removeSignature,
    keysSignature,valuesSignature]

/-- 元の表の δ を保ち、五つの名前の署名だけを精密にした表。 -/
def withSignatures (base : Builtins) (sat : List TParam → Ty → TParam → Prop) : Builtins :=
  {base with sig := lookup sat}

/-- 精密にしても、元の表の応答の算法を変えない。 -/
theorem withSignatures_delta (base : Builtins) (sat : List TParam → Ty → TParam → Prop) :
    (withSignatures base sat).delta = base.delta := rfl

theorem withSignatures_sig (base : Builtins) (sat : List TParam → Ty → TParam → Prop) (api : API) :
    (withSignatures base sat).sig api.name = some (api.signature sat) :=
  lookup_name sat api

end
end Benitoite.Release.Refinement.StandardMapSizeRelations
