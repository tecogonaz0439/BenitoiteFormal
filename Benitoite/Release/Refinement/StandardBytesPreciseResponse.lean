import Benitoite.Release.Refinement.StandardBytesResponse
import Benitoite.Release.Refinement.StandardHeadTailResponse

/-! # Bytes と String の長さ・相互変換の精密な行

`StandardBytesResponse` の五つの名前（`String.byteLength`・`String.characterCount`・
`Bytes.length`・`Bytes.fromList`・`Bytes.toList`）に、結果と入力の長さの関係を篩として持つ
署名を与える。δ は通常の行と同じものを共有し、署名だけを精密にする。 -/
namespace Benitoite.Release.Refinement.StandardBytesPreciseResponse
noncomputable section
open StandardScalar StandardCollections
open StandardBytesResponse (API bytesListDelta)
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- 結果（`.var 0`）と入力（`.var 1`）の長さの関係。三つの長さは結果そのものが入力の測度に等しい。 -/
def predicate : API → Pred
  | .stringBytes => .eq (.var 0) (.measure .stringBytes (.var 1))
  | .stringCharacters => .eq (.var 0) (.measure .stringCharacters (.var 1))
  | .bytesLength => .eq (.var 0) (.measure .bytesLength (.var 1))
  | .bytesFromList => .eq (.measure .bytesLength (.var 0)) (.measure .listLength (.var 1))
  | .bytesToList => .eq (.measure .listLength (.var 0)) (.measure .bytesLength (.var 1))

/-- 唯一の引数の名前。通常の行の `API.names` と同じ。 -/
def argName : API → String
  | .stringBytes | .stringCharacters => "s" | .bytesFromList => "bs" | _ => "b"

/-- 唯一の引数の型。通常の行の `API.inputs` と同じ。 -/
def input : API → Ty
  | .stringBytes | .stringCharacters => .base .string
  | .bytesFromList => .list (.base .byte) | _ => .bytes

theorem names_eq (api : API) : [argName api] = api.names := by cases api <;> rfl
theorem inputs_eq (api : API) : [input api] = api.inputs := by cases api <;> rfl

/-- 通常の署名の結果の型に、入力との長さの関係を篩として足す。 -/
def signature (api : API) : PrimSig :=
  ⟨[],0,[argName api],[input api],.refined api.result (predicate api),
    Eff.empty,(fun _ ts => ts = []),.pure,none,[],.untargeted⟩

theorem instantiated (api : API) :
    instantiatedTel (Tel.instR [] (signature api).tel) [] [] =
      .param (argName api) (input api)
        (.done (.refined api.result (predicate api)) Eff.empty) := by
  have emptyRange : mapRangeAtoms (rangeAt 0 []) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  cases api <;> simp [emptyRange,signature,predicate,argName,input,API.result,PrimSig.tel,
    signatureTel,instantiatedTel,Tel.instR,
    Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,Ty.rawMapRanges,Eff.rawMapRanges,Tel.bind,
    Tel.rawBind,Ty.rawBind,rawBindTys,Eff.rawBind,Tel.norm,Ty.norm,Ty.normTys,Eff.norm,
    Eff.empty,typeEnvAt,SubstEnv.up,rowFails,substAtoms_nil,instAtoms_nil,predBind,
    termBind,termBind?,upValues,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
    Pred.conjuncts,Pred.ofConjuncts,Ty.core,Ty.shiftV]

/-- 両辺の閉じた観測が同じ整数なら、等号の原子は評価できて真である。 -/
private theorem eq_true {a b : Term} {n : Int}
    (ha : a.observe (fun _ => none) = some (.integer n))
    (hb : b.observe (fun _ => none) = some (.integer n)) :
    (Pred.eq a b).evalWith (fun _ => none) = some true := by
  have ia := Term.observe_sound_integer (ι := SymbolModel.empty) ha
  have ib := Term.observe_sound_integer (ι := SymbolModel.empty) hb
  simp [Pred.evalWith,Pred.atomReady,termReady,ha,hb,Observation.sort,Pred.atomValue,
    integerAs,observeAs,ia,ib]

/-- 長さの応答（`countReply`）。正常値は入力の測度と等しく、表現外は通常の行と同じ停止に残す。 -/
private theorem count_value {P B Ψ ws} (m : Measure) (arg : Term) (n : Nat)
    (closed : ∀ ν, termBind ν arg = arg)
    (obs : (Term.measure m arg).observe (fun _ => none) = some (.integer n))
    (ret : Ty.Annotation P [] [] (.refined (.base .integer) (.eq (.var 0) (.measure m arg)))) :
    Outcome.Typed P B Ψ (countReply n) (.refined (.base .integer) (.eq (.var 0) (.measure m arg))) ∧
      AdequateResult ws (countReply n) ∧ (∀ i, countReply n ≠ .exit i) := by
  cases converted : StandardScalar.integerConvert .integer64 n with
  | none =>
    refine ⟨by simp [countReply,converted,Outcome.Typed],?_,by intro i; simp [countReply,converted]⟩
    intro σ _ _
    simp [countReply,converted,Outcome.Adequate]
  | some value =>
    have eq := (StandardScalar.integerConvert_some .integer64 n value).mp converted
    have eq64 : Benitoite.Release.Integer64Value.toInt value = n := eq
    have typed : HasTypeVQ P B Ψ Qempty [] [] [] (.const (.integer value)) (.base .integer) :=
      .V_Const trivial
    have refined := StandardHeadTail.refine_value typed rfl (sort := .integer) rfl ret (by
      simp only [Pred.open,predBind,termBind_var,termBind_measure,closed,Option.getD_some]
      exact eq_true (n := n) (by simp [Term.observe,eq64]) obs)
    simp only [countReply,converted]
    exact ⟨⟨refined,trivial⟩,by intro σ _ _; trivial,by intro i; simp⟩

private theorem typed_bytes {P B Ψ xs}
    (typed : HasTypeEachQ P B Ψ Qempty [] [] [] xs (.base .byte)) :
    ∃ bytes : List UInt8, xs = bytes.map (fun v => .const (.byte v.toNat)) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons v xs ih =>
    cases typed with
    | cons h hs =>
      obtain ⟨c,rfl,hc,tag⟩ := h.canonical_scalar rfl
      cases c <;> cases tag
      rename_i n
      let b : UInt8 := UInt8.ofNatLT n (by change n < 256; change n ≤ 255 at hc; omega)
      obtain ⟨bs,rfl⟩ := ih hs
      exact ⟨b::bs,rfl⟩

private theorem nat_bytes (ns : List Nat) (bound : ∀ n ∈ ns, n ≤ 255) :
    ∃ bytes : List UInt8, bytes.map UInt8.toNat = ns := by
  induction ns with
  | nil => exact ⟨[],rfl⟩
  | cons n ns ih =>
    have hn := bound n (by simp)
    let b : UInt8 := UInt8.ofNatLT n (by change n < 256; omega)
    obtain ⟨bs,eq⟩ := ih (fun m hm => bound m (by simp [hm]))
    exact ⟨b::bs,by simp [eq,b]⟩

private theorem byte_bound (bs : List UInt8) : (bs.map UInt8.toNat).all (· ≤ 255) = true := by
  simp only [List.all_eq_true,List.mem_map,decide_eq_true_eq]
  rintro _ ⟨v,_,rfl⟩
  have := v.toNat_lt
  omega

/-- 通常の行の `Bytes.fromList` の δ が使う byte 列の読み取り（非公開）を、その展開の等式とともに
取り出す。読み取りの関数は δ の展開との単一化で決まり、等式は構成子の上の定義の展開で示す。 -/
private theorem fromList_reader : ∃ f : List Val → Option (List Nat),
    (∀ xs, bytesListDelta "Bytes.fromList" [] [] [] [.list xs] =
      (f xs).map (fun ns => .val (.bytesV ns))) ∧
    f [] = some [] ∧
    (∀ n xs, f (.const (.byte n) :: xs) = if n ≤ 255 then (f xs).map (n :: ·) else none) :=
  ⟨_,fun _ => rfl,rfl,fun _ _ => rfl⟩

private theorem byte_values (xs : List UInt8) :
    bytesListDelta "Bytes.fromList" [] [] [] [.list (xs.map (fun v => .const (.byte v.toNat)))] =
      some (.val (bytesFromList xs)) := by
  obtain ⟨f,delta,nil,cons⟩ := fromList_reader
  have values : ∀ ys : List UInt8,
      f (ys.map (fun v => .const (.byte v.toNat))) = some (ys.map UInt8.toNat) := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons v ys ih =>
      have bound : v.toNat ≤ 255 := by have := v.toNat_lt; omega
      simp [cons,bound,ih]
  rw [delta,values]; rfl

private theorem list_slots_length (xs : List Val) :
    (Term.measure .listLength (.listValue (Val.toTermSlots xs))).observe (fun _ => none) =
      some (.integer xs.length) := by
  simp [Term.observe,Observation.measure,MatchFacts.observeSlots_length,interpretSlots_length]

private theorem bytes_length (ns : List Nat) (bound : ns.all (· ≤ 255) = true) :
    (Term.measure .bytesLength (.bytesValue ns)).observe (fun _ => none) =
      some (.integer ns.length) := by
  simp [Term.observe,Observation.measure,bound]

/-- `Bytes.fromList` の正常値の byte 数は、元の列の長さと等しい。 -/
private theorem fromList_value {P B Ψ ws} (bs : List UInt8)
    (ground : (Val.list (bs.map (fun v => Val.const (.byte v.toNat)))).Ground)
    (ret : Ty.Annotation P [] [] (.refined .bytes (.eq (.measure .bytesLength (.var 0))
      (.measure .listLength (.listValue (Val.toTermSlots
        (bs.map (fun v => Val.const (.byte v.toNat))))))))) :
    Outcome.Typed P B Ψ (.val (bytesFromList bs)) (.refined .bytes (.eq (.measure .bytesLength (.var 0))
      (.measure .listLength (.listValue (Val.toTermSlots
        (bs.map (fun v => Val.const (.byte v.toNat))))))))  ∧
      AdequateResult ws (.val (bytesFromList bs)) ∧ (∀ i, Outcome.val (bytesFromList bs) ≠ .exit i) := by
  have closed : ∀ ν, termBind ν (.listValue (Val.toTermSlots
      (bs.map (fun v => Val.const (.byte v.toNat))))) =
      .listValue (Val.toTermSlots (bs.map (fun v => Val.const (.byte v.toNat)))) := by
    intro ν
    unfold termBind
    rw [Term.bind_closed (Val.observation_wf ground rfl)]
    rfl
  have refined := StandardHeadTail.refine_value (bytesFromList_typed P B Ψ bs).1 rfl
    (sort := .bytes) rfl ret (by
      simp only [Pred.open,predBind,termBind_var,termBind_measure,closed,Option.getD_some]
      refine eq_true (n := bs.length) ?_ ?_
      · have := bytes_length (bs.map UInt8.toNat) (byte_bound bs)
        simpa using this
      · have := list_slots_length (bs.map (fun v => Val.const (.byte v.toNat)))
        simpa using this)
  exact ⟨⟨refined,trivial⟩,by intro σ _ _; trivial,by intro i; simp⟩

private theorem list_byte_safe (xs : List UInt8) (ws : List Val) :
    (bytesToList xs).Ground ∧ AdequateResult ws (.val (bytesToList xs)) := by
  constructor
  · change Val.ClosedList 0 0 (xs.map (fun v => .const (.byte v.toNat)))
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨trivial,ih⟩
  · intro σ _ _
    change adequateVals σ (xs.map (fun v => .const (.byte v.toNat)))
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨trivial,ih⟩

/-- `Bytes.toList` の正常値の長さは、元の Bytes の byte 数と等しい。 -/
private theorem toList_value {P B Ψ ws} (bs : List UInt8)
    (ret : Ty.Annotation P [] [] (.refined (.list (.base .byte))
      (.eq (.measure .listLength (.var 0)) (.measure .bytesLength (.bytesValue (bs.map UInt8.toNat)))))) :
    Outcome.Typed P B Ψ (.val (bytesToList bs)) (.refined (.list (.base .byte))
      (.eq (.measure .listLength (.var 0)) (.measure .bytesLength (.bytesValue (bs.map UInt8.toNat))))) ∧
      AdequateResult ws (.val (bytesToList bs)) ∧ (∀ i, Outcome.val (bytesToList bs) ≠ .exit i) := by
  have refined := StandardHeadTail.refine_value (bytesToList_typed P B Ψ bs) rfl
    (sort := .list) rfl ret (by
      simp only [Pred.open,predBind,termBind_var,termBind_measure,termBind_bytesValue,
        Option.getD_some]
      refine eq_true (n := bs.length) ?_ ?_
      · have := list_slots_length (bs.map (fun v => Val.const (.byte v.toNat)))
        simpa using this
      · have := bytes_length (bs.map UInt8.toNat) (byte_bound bs)
        simpa using this)
  exact ⟨⟨refined,(list_byte_safe bs []).1⟩,(list_byte_safe bs ws).2,by intro i; simp⟩

/-- 任意の型付き実入力へ、通常の行と同じ δ を精密な結果型で適用する。表現外の長さの停止は
正常値へ変えない。 -/
theorem response {P B Ψ ts es rs ws r e} (api : API)
    (args : BuiltinArgs P B Ψ api.name (signature api) ts es rs ws r e) :
    ∃ out, api.delta api.name ts es rs ws = some out ∧
      Outcome.Typed P B Ψ out r ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  have types : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have rows : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  have ranges : rs = [] := List.length_eq_zero_iff.mp args.ranges.1
  subst ts; subst es; subst rs
  have values := args.arguments
  rw [instantiated] at values
  cases api with
  | stringBytes =>
    cases values with
    | param _ hx rest =>
      obtain ⟨c,rfl,_,tag⟩ := hx.canonical_scalar rfl
      cases c <;> cases tag
      rename_i _ s _
      simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
        SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
        Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
        instAtoms_nil,predicate,API.result,predBind,termBind,termBind?,upValues,Val.toTerm?,
        Ty.shiftV] at rest
      cases rest with
      | done ret =>
        exact ⟨countReply s.utf8ByteSize,rfl,count_value .stringBytes (.string s) _
          (fun _ => rfl) (by simp [Term.observe,Observation.measure])
          ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩
  | stringCharacters =>
    cases values with
    | param _ hx rest =>
      obtain ⟨c,rfl,_,tag⟩ := hx.canonical_scalar rfl
      cases c <;> cases tag
      rename_i _ s _
      simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
        SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
        Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
        instAtoms_nil,predicate,API.result,predBind,termBind,termBind?,upValues,Val.toTerm?,
        Ty.shiftV] at rest
      cases rest with
      | done ret =>
        exact ⟨countReply s.toList.length,rfl,count_value .stringCharacters (.string s) _
          (fun _ => rfl) (by simp [Term.observe,Observation.measure])
          ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩
  | bytesLength =>
    cases values with
    | param _ hx rest =>
      obtain ⟨ns,rfl⟩ := hx.canonical_bytes rfl
      have bound := (hx.inv_bytesV rfl).1
      have all : ns.all (· ≤ 255) = true := List.all_eq_true.mpr (by simpa using bound)
      simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
        SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
        Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
        instAtoms_nil,predicate,API.result,predBind,termBind,termBind?,upValues,Val.toTerm?,
        Ty.shiftV] at rest
      cases rest with
      | done ret =>
        refine ⟨countReply ns.length,?_,count_value .bytesLength (.bytesValue ns) _
          (fun _ => rfl) (bytes_length ns all) ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩
        change (if ns.all (· ≤ 255) then some _ else none) = some _
        exact ite_eq_left all
  | bytesFromList =>
    cases values with
    | param _ hx rest =>
      obtain ⟨xs,rfl,each⟩ := StandardHeadTail.list_elements hx ⟨trivial,trivial,trivial⟩
      have ground := args.ground (.list xs) (by simp)
      have bx (ν : ObservationEnv) : bindSlots ν (Val.toTermSlots xs) = Val.toTermSlots xs := by
        exact Term.listValue.inj (Option.some.inj
          (Term.bind_closed (Val.observation_wf ground rfl) ν))
      simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
        SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
        Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
        instAtoms_nil,predicate,API.result,predBind,termBind,termBind?,upValues,Val.toTerm?,
        Ty.shiftV,bx,←Val.toTermSlots_eq_map] at rest
      cases rest with
      | done ret =>
        obtain ⟨bs,rfl⟩ := typed_bytes each
        exact ⟨_,byte_values bs,fromList_value bs ground ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩
  | bytesToList =>
    cases values with
    | param _ hx rest =>
      obtain ⟨ns,rfl⟩ := hx.canonical_bytes rfl
      have bound := (hx.inv_bytesV rfl).1
      obtain ⟨bs,rfl⟩ := nat_bytes ns bound
      simp [Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,Tel.norm,Ty.norm,Tel.argumentsEnv,valEnv,
        SubstEnv.up,rawBindTys,Ty.normTys,Ty.refineNorm,Ty.packRefinements,Ty.refinementPredicates,
        Pred.conjuncts,Pred.ofConjuncts,Ty.core,Eff.norm,Eff.empty,rowFails,substAtoms_nil,
        instAtoms_nil,predicate,API.result,predBind,termBind,termBind?,upValues,Val.toTerm?,
        Ty.shiftV] at rest
      cases rest with
      | done ret =>
        refine ⟨.val (bytesToList bs),?_,toList_value bs ⟨ret.wf.1,ret.sorted.1,ret.declared.1⟩⟩
        change (if (bs.map UInt8.toNat).all (· ≤ 255) then some _ else none) = some _
        rw [ite_eq_left (byte_bound bs)]
        simp only [bytesToList,List.map_map]
        rfl

/-- 五つの名前の精密な署名。他の名前は持たない。 -/
def lookup (b : PrimName) : Option PrimSig :=
  [API.stringBytes,.stringCharacters,.bytesLength,.bytesFromList,.bytesToList].findSome?
    fun api => if b = api.name then some (signature api) else none

theorem lookup_name (api : API) : lookup api.name = some (signature api) := by
  cases api <;> simp [lookup,API.name,List.findSome?]

/-- 通常の行（`StandardBytesResponse.table`）の δ をそのまま共有し、署名だけを精密にする。 -/
def table (base : Builtins) : Builtins :=
  {StandardBytesResponse.table base with sig := lookup}

theorem table_delta (base : Builtins) : (table base).delta = (StandardBytesResponse.table base).delta :=
  rfl

/-- 表の署名と δ で、任意の型付き実入力に精密な結果型の応答を返す。 -/
theorem table_response {P base Ψ ts es rs ws a e} (api : API)
    (args : BuiltinArgs P (table base) Ψ api.name (signature api) ts es rs ws a e) :
    (table base).sig api.name = some (signature api) ∧
    ∃ out, (table base).delta api.name ts es rs ws = some out ∧
      Outcome.Typed P (table base) Ψ out a ∧ AdequateResult ws out ∧ (∀ i, out ≠ .exit i) := by
  refine ⟨lookup_name api,?_⟩
  obtain ⟨out,delta,rest⟩ := response api args
  refine ⟨out,?_,rest⟩
  cases api <;> simpa [table,StandardBytesResponse.table,API.name,API.delta] using delta

/-! 下層の表が返す依存列。合成表でも同じ形になる。 -/
example (base : Builtins) : ((table base).sig "String.byteLength").map PrimSig.tel = some
    (.param "s" (.base .string)
      (.done (.refined (.base .integer) (.eq (.var 0) (.measure .stringBytes (.var 1)))) Eff.empty)) :=
  rfl
example (base : Builtins) : ((table base).sig "String.characterCount").map PrimSig.tel = some
    (.param "s" (.base .string)
      (.done (.refined (.base .integer) (.eq (.var 0) (.measure .stringCharacters (.var 1))))
        Eff.empty)) :=
  rfl
example (base : Builtins) : ((table base).sig "Bytes.length").map PrimSig.tel = some
    (.param "b" .bytes
      (.done (.refined (.base .integer) (.eq (.var 0) (.measure .bytesLength (.var 1)))) Eff.empty)) :=
  rfl
example (base : Builtins) : ((table base).sig "Bytes.fromList").map PrimSig.tel = some
    (.param "bs" (.list (.base .byte))
      (.done (.refined .bytes (.eq (.measure .bytesLength (.var 0)) (.measure .listLength (.var 1))))
        Eff.empty)) :=
  rfl
example (base : Builtins) : ((table base).sig "Bytes.toList").map PrimSig.tel = some
    (.param "b" .bytes
      (.done (.refined (.list (.base .byte))
        (.eq (.measure .listLength (.var 0)) (.measure .bytesLength (.var 1)))) Eff.empty)) :=
  rfl
/-- 他の名前（例えば通常の行の `String.isEmpty`）は、この表に署名を持たない。 -/
example (base : Builtins) : (table base).sig "String.isEmpty" = none := rfl

end
end Benitoite.Release.Refinement.StandardBytesPreciseResponse
