import Benitoite.Exchange.BuiltinAgreement
import Benitoite.Exchange.CanonicalNames
import Benitoite.Release.Refinement.BuiltinTypingTransport
import Benitoite.Release.Refinement.Surface.PredicateGeneratedNames
import Benitoite.Release.Refinement.Surface.PredicateProjectionValues
import Benitoite.Release.Refinement.Surface.PredicateSimulationConfigReplies

/-! # 完成表との照合で使う組込みの登録と効果の所属 -/
namespace Benitoite.Exchange.CompletionAgreement
open Benitoite.Release.Refinement

/-- 仮定側の核の署名の実行区分を、正規鍵が引く静的な分類と照合する。 -/
def assumedKind (name : String) (kind : PrimKind) : Bool :=
  match StandardModel.resourceClassifications.lookup name with
  | some row => kind == row.execution.kind
  | none =>
    (StandardModel.deltaNames.contains name && decide (kind = .pure)) ||
      (StandardModel.ioNames.contains name && decide (kind = .io ∨ kind = .exit))

def registeredAssumption (name : String) : Bool :=
  (StandardModel.deltaNames ++ StandardModel.ioNames ++ StandardModel.stateNames).contains name

/-- 照合する名前に署名があり、合成済みか、仮定側の登録と種類を満たすことを検査する。 -/
def checkRegistration (B : Builtins) (name : String) : Except String Unit := do
  let some s := B.sig name | throw s!"missing builtin signature: {name}"
  let composed := (StandardModel.primitive name).isSome
  unless composed || registeredAssumption name do throw s!"unknown builtin: {name}"
  unless composed || assumedKind name s.kind do
    throw s!"assumed builtin kind disagrees with the standard list: {name}"
  if let some expected := StandardModel.resourceClassifications.lookup name then
    unless s.opEff == expected.opEff do
      throw s!"builtin resource operation effect mismatch: {name}"

private def catalogEffects : Except String (List EffectEntry) := do
  let catalog ← Lean.Json.parse V19.standardCatalogText
  catalog.getObjValAs? (List EffectEntry) "effects"

/-- 所属を完成表の列の順に揃える。重複した操作も列に残す。 -/
def effectOrder (members : List String) : List String :=
  let names := StandardModel.nameLists.composed ++ StandardModel.nameLists.assumed
  members.mergeSort (fun a b => names.idxOf a ≤ names.idxOf b)

/-- ハンドラが読む所属を、カタログに記録した全操作と発行の列で照合する。 -/
def checkEffect (B : Builtins) (label : String) : Except String Unit := do
  let some actual := B.effects label | throw s!"missing builtin effect: {label}"
  let some row := (← catalogEffects).find? (·.name == label)
    | throw s!"builtin effect not in standard catalog: {label}"
  let expected := row.ops ++ row.issuers
  unless effectOrder actual == effectOrder expected do
    throw s!"builtin effect membership disagrees with the standard table: {label}"

/-- 範囲の種類と個数は署名で照らし、許容する列の規則は `ScopeSignatures.admitsR` の名前ごとの形と照らす。 -/
def standardRangeRule (name : String) : Option AdmitsRule :=
  if name == "Scope.widenPathIn" || name == "Http.widenRequestIn" then some (.covers 0 1)
  else if ["File.readTextIn", "File.readBytesIn", "File.writeTextIn", "File.appendTextIn",
      "File.writeBytesIn", "File.appendBytesIn", "Http.sendIn", "Scope.checkPathIn",
      "Http.checkRequestIn", "Scope.pathInValue", "Http.requestInValue", "Scope.checkPathInAt"].contains name then
    some .any
  else none

def checkRangeRule (entries : List AdmitsEntry) (name : String) : Except String Unit :=
  let actual := (entries.find? (·.name == name)).map (·.rule)
  if actual = standardRangeRule name then .ok ()
  else .error s!"builtin range admission disagrees with the standard table: {name}"

/-- 閉じた範囲の列を標準表の許容と同じ個数・被覆で判定する。 -/
def standardRangeAdmits (name : String) (rs : List RangeExpr) : Bool :=
  match standardRangeRule name, rs with
  | some .any, [_] => true
  | some (.covers _ _), [inner, outer] => rangeExprCovers outer inner
  | _, _ => false

theorem standardRangeAdmits_sound {name : String} {rs : List RangeExpr}
    (h : standardRangeAdmits name rs = true) : ScopeSignatures.admitsR name rs := by
  by_cases widen : name = "Scope.widenPathIn" ∨ name = "Http.widenRequestIn"
  · rcases widen with rfl | rfl <;>
      match rs with
      | [inner, outer] => exact ⟨inner, outer, rfl, (rangeExprCovers_spec outer inner).mp h⟩
      | [] | [_] | _ :: _ :: _ :: _ => cases h
  · have different := not_or.mp widen
    have check : (name == "Scope.widenPathIn" || name == "Http.widenRequestIn") = false := by
      simp [different.1, different.2]
    by_cases member : ["File.readTextIn", "File.readBytesIn", "File.writeTextIn", "File.appendTextIn",
        "File.writeBytesIn", "File.appendBytesIn", "Http.sendIn", "Scope.checkPathIn",
        "Http.checkRequestIn", "Scope.pathInValue", "Http.requestInValue", "Scope.checkPathInAt"].contains name = true
    · have known := List.contains_iff_mem.mp member
      have length : rs.length = 1 := by
        have admitted := h
        unfold standardRangeAdmits standardRangeRule at admitted
        simp only [check, Bool.false_eq_true, ite_false, ite_eq_left member] at admitted
        match rs with
        | [_] => rfl
        | [] | _ :: _ :: _ => cases admitted
      simp only [List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [ScopeSignatures.admitsR] using length
    · unfold standardRangeAdmits standardRangeRule at h
      simp only [check, Bool.false_eq_true, ite_false, ite_eq_right member] at h

open Surface in
private def checkExactEffect (atoms : List Benitoite.Release.Refinement.Atom) (actual : Benitoite.Release.Refinement.Eff) (support : actual.Support (· ∈ atoms))
    (expectedAtoms : List Benitoite.Release.Refinement.Atom) (expected : Benitoite.Release.Refinement.Eff) (expectedSupport : expected.Support (· ∈ expectedAtoms)) :
    Except String (PLift (actual = expected)) :=
  if h : CheckCompare.rawEffEq (atoms ++ expectedAtoms) actual expected = true then
    .ok ⟨(CheckCompare.rawEffEq_spec
      (Eff.support_mono actual support (fun _ h => List.mem_append_left _ h))
      (Eff.support_mono expected expectedSupport (fun _ h => List.mem_append_right _ h))).mp h⟩
  else .error "incorrect builtin latent effect"

private theorem singleAtom_support (a : Benitoite.Release.Refinement.Atom) :
    Benitoite.Release.Refinement.Eff.Support (· ∈ [a]) (.mk (fun b => decide (b = a)) []) := by
  refine ⟨?_, trivial⟩
  intro atom member
  exact List.mem_singleton.mpr (of_decide_eq_true member)

/-- 署名と所属列から、IO の遷移が使う潜在効果・範囲・引数の形を全て照合する。 -/
def checkIOShape (B : Builtins) (atoms : List Benitoite.Release.Refinement.Atom) (name : String) (s : PrimSig)
    (support : s.eff.Support (· ∈ atoms)) : Except String (PLift (B.ShapeOk name s)) := do
  match label : s.opEff with
  | none => throw s!"missing operation owner: {name}"
  | some l =>
    match members : B.effects l with
    | none => throw s!"missing operation members: {l}"
    | some bs =>
      if h : s.neffs = 0 ∧ name ∈ bs then
        let checked : PLift (match s.shape with
          | .untargeted => B.effKind l = none ∧ s.rkinds = [] ∧ s.eff = Eff.single l
          | .topTargeted k => B.effKind l = some k ∧ s.rkinds = [] ∧ s.eff = Eff.single l
          | .single k i => B.effKind l = some k ∧ s.rkinds = [k] ∧
              s.eff = .mk (fun a => decide (a = .name l (.rvar 0))) [] ∧
              ∃ o, s.params[i]? = some (.opaque o (.rvar 0)) ∧ B.valKind o = some k) ←
          match shape : s.shape with
          | .untargeted => do
            if kind : B.effKind l = none ∧ s.rkinds = [] then
              let effect ← checkExactEffect atoms s.eff support [.name l .top] (Eff.single l)
                (singleAtom_support (.name l .top))
              pure ⟨by rw [shape]; exact ⟨kind.1, kind.2, effect.down⟩⟩
            else throw s!"untargeted operation range: {name}"
          | .topTargeted k => do
            if kind : B.effKind l = some k ∧ s.rkinds = [] then
              let effect ← checkExactEffect atoms s.eff support [.name l .top] (Eff.single l)
                (singleAtom_support (.name l .top))
              pure ⟨by rw [shape]; exact ⟨kind.1, kind.2, effect.down⟩⟩
            else throw s!"top operation range: {name}"
          | .single k i => do
            if kind : B.effKind l = some k ∧ s.rkinds = [k] then
              match target : s.params[i]? with
              | some (.opaque o (.rvar n)) =>
                if parameter : n = 0 ∧ B.valKind o = some k then
                  let effect ← checkExactEffect atoms s.eff support [.name l (.rvar 0)]
                    (.mk (fun a => decide (a = .name l (.rvar 0))) [])
                    (singleAtom_support (.name l (.rvar 0)))
                  pure ⟨by rw [shape]; exact ⟨kind.1, kind.2, effect.down, o, parameter.1 ▸ target, parameter.2⟩⟩
                else throw s!"scoped operation parameter: {name}"
              | _ => throw s!"missing scoped operation parameter: {name}"
            else throw s!"scoped operation range: {name}"
        return ⟨⟨l, bs, label, h.1, members, h.2, checked.down⟩⟩
      else throw s!"operation absent from owner or has row parameters: {name}"

/-- 資源関数（明示 close と要求取得）の署名の形。引数は不透明な型一つであり、close の結果は、範囲の種類を持たない
不透明な型を失敗に持つ `Result` である（設計書 07-04「Assumptions of the formalization」）。 -/
structure ResourceSignatureShape (B : Builtins) (s : PrimSig) : Prop where
  argument : ∃ n o ix, s.names = [n] ∧ s.params = [.opaque o ix]
  closeResult : s.kind = .resourceClose →
    ∃ e ix, s.ret = .data "Result" [.base .unit, .opaque e ix] ∧ B.valKind e = none

/-- 資源関数の署名の形を検査する。 -/
def checkResourceSignature (B : Builtins) (name : String) (s : PrimSig) :
    Except String (PLift (ResourceSignatureShape B s)) :=
  match hn : s.names, hp : s.params with
  | [n], [.opaque o ix] =>
    if hk : s.kind = .resourceClose then
      match hr : s.ret with
      | .data "Result" [.base .unit, .opaque e ix'] =>
        if hv : B.valKind e = none then pure ⟨⟨⟨n, o, ix, hn, hp⟩, fun _ => ⟨e, ix', hr, hv⟩⟩⟩
        else throw s!"resource close error type has a range kind: {name}"
      | _ => throw s!"incorrect builtin resource close result: {name}"
    else pure ⟨⟨⟨n, o, ix, hn, hp⟩, fun h => (hk h).elim⟩⟩
  | _, _ => throw s!"incorrect builtin resource function argument: {name}"

/-- 資源表に保持した値を返す照会は、不透明な引数一つと、それぞれの固定の結果型を持つ。 -/
structure ResourceQueryShapes (lookup : String → Option PrimSig) : Prop where
  request : ∀ s, lookup "Network.Http.requestOf" = some s →
    s.ret = .data "Benitoite.Network.Http.Request" [] ∧
    ∃ n o ix, s.names = [n] ∧ s.params = [.opaque o ix]
  port : ∀ s, lookup "Http.listenerPort" = some s →
    s.ret = .base .integer ∧ ∃ n o ix, s.names = [n] ∧ s.params = [.opaque o ix]

private def checkQueryArgument (name : String) (s : PrimSig) :
    Except String (PLift (∃ n o ix, s.names = [n] ∧ s.params = [.opaque o ix])) :=
  match s.names, s.params with
  | [n], [.opaque o ix] => .ok ⟨⟨n, o, ix, rfl, rfl⟩⟩
  | _, _ => .error s!"incorrect resource query argument: {name}"

/-- カタログの二つの資源照会について、応答の結果を照合するための署名の証拠を得る。 -/
def checkResourceQueryShapes (lookup : String → Option PrimSig) :
    Except String (PLift (ResourceQueryShapes lookup)) :=
  match req : lookup "Network.Http.requestOf", port : lookup "Http.listenerPort" with
  | some request, some listener => do
    let requestArg ← checkQueryArgument "Network.Http.requestOf" request
    let portArg ← checkQueryArgument "Http.listenerPort" listener
    let requestRet : PLift (request.ret = .data "Benitoite.Network.Http.Request" []) ←
      match ret : request.ret with
      | .data name [] =>
        if eq : name = "Benitoite.Network.Http.Request" then pure ⟨eq ▸ ret⟩
        else throw "incorrect resource query result: Network.Http.requestOf"
      | _ => throw "incorrect resource query result: Network.Http.requestOf"
    let portRet : PLift (listener.ret = .base .integer) ←
      match ret : listener.ret with
      | .base .integer => pure ⟨ret⟩
      | _ => throw "incorrect resource query result: Http.listenerPort"
    return ⟨⟨fun _ found => Option.some.inj (req.symm.trans found) ▸ ⟨requestRet.down, requestArg.down⟩,
      fun _ found => Option.some.inj (port.symm.trans found) ▸ ⟨portRet.down, portArg.down⟩⟩⟩
  | none, _ => throw "missing catalog signature: Network.Http.requestOf"
  | _, none => throw "missing catalog signature: Http.listenerPort"

/-- 仮定側の行の、応答を使わない区分と操作の条件。 -/
structure AssumedRowShape (B : Builtins) (name : String) (s : PrimSig) : Prop where
  deltaKind : name ∈ StandardModel.deltaNames → s.kind = .pure
  ioKind : name ∈ StandardModel.ioNames ∨ name ∈ StandardModel.stateNames →
    match ResourceOperation.lookup name with
    | some op => (StandardModel.classifyResource op).Matches s
    | none => s.kind = .io ∨ s.kind = .exit
  kinds : s.kind = .pure ∨ s.kind = .io ∨ s.kind = .exit ∨
    s.kind = .resourceClose ∨ s.kind = .resourceRequest
  ioShape : s.kind = .io ∨ s.kind = .exit → B.ShapeOk name s
  opOwner : ∀ label, s.opEff = some label → s.kind = .io ∨ s.kind = .exit
  store : s.StoreShape
  stateFree : s.opEff ≠ some Benitoite.Release.stateEff
  resourceSignature : s.kind = .resourceClose ∨ s.kind = .resourceRequest → ResourceSignatureShape B s

theorem AssumedRowShape.of_fields {B D : Builtins} {name s}
    (h : AssumedRowShape B name s) (effects : B.effects = D.effects)
    (kinds : B.effKind = D.effKind) (values : B.valKind = D.valKind) : AssumedRowShape D name s := by
  refine { h with ioShape := ?_, resourceSignature := ?_ }
  rotate_left
  · intro kind
    obtain ⟨argument, closeResult⟩ := h.resourceSignature kind
    refine ⟨argument, fun close => ?_⟩
    obtain ⟨e, ix, ret, none⟩ := closeResult close
    exact ⟨e, ix, ret, values ▸ none⟩
  intro kind
  obtain ⟨l, bs, op, count, rows, member, shape⟩ := h.ioShape kind
  refine ⟨l, bs, op, count, effects ▸ rows, member, ?_⟩
  cases key : s.shape <;> simpa only [key, kinds, values] using shape

open Surface in
private def checkResourceShape (atoms : List Benitoite.Release.Refinement.Atom) (s : PrimSig) (support : s.eff.Support (· ∈ atoms))
    (op : ResourceOperation) : Except String (PLift ((StandardModel.classifyResource op).Matches s)) := do
  let expected := StandardModel.classifyResource op
  if shape : s.kind = expected.execution.kind ∧ s.opEff = expected.opEff then
    match effect : expected.latent with
    | none =>
      let same ← checkExactEffect atoms s.eff support [] Eff.empty (by
        simp [Eff.Support, Eff.empty, Benitoite.Release.Refinement.Ty.SupportList])
      return ⟨⟨shape.1, shape.2, by rw [effect]; exact same.down⟩⟩
    | some label =>
      let same ← checkExactEffect atoms s.eff support [.name label .top] (Eff.single label)
        (singleAtom_support (.name label .top))
      return ⟨⟨shape.1, shape.2, by rw [effect]; exact same.down⟩⟩
  else throw "incorrect builtin resource signature"

/-- カタログの仮定側の静的な行について、実行区分と所属の証拠を作る。 -/
def checkAssumedRowShape (B : Builtins) (atoms : List Benitoite.Release.Refinement.Atom) (name : String) (s : PrimSig)
    (support : s.eff.Support (· ∈ atoms)) : Except String (PLift (AssumedRowShape B name s)) := do
  let delta : PLift (name ∈ StandardModel.deltaNames → s.kind = .pure) ←
    if h : name ∈ StandardModel.deltaNames → s.kind = .pure then pure ⟨h⟩
    else throw s!"incorrect builtin pure kind: {name}"
  let classified : PLift ((name ∈ StandardModel.ioNames ∨ name ∈ StandardModel.stateNames) →
      match ResourceOperation.lookup name with
      | some op => (StandardModel.classifyResource op).Matches s
      | none => s.kind = .io ∨ s.kind = .exit) ←
    if member : name ∈ StandardModel.ioNames ∨ name ∈ StandardModel.stateNames then do
      match key : ResourceOperation.lookup name with
      | some op =>
        let checked ← checkResourceShape atoms s support op
        pure ⟨fun _ => by rw [key]; exact checked.down⟩
      | none =>
        if kind : s.kind = .io ∨ s.kind = .exit then pure ⟨fun _ => by rw [key]; exact kind⟩
        else throw s!"incorrect builtin IO kind: {name}"
    else pure ⟨fun h => (member h).elim⟩
  if kinds : s.kind = .pure ∨ s.kind = .io ∨ s.kind = .exit ∨
      s.kind = .resourceClose ∨ s.kind = .resourceRequest then
    if owner : s.opEff.isSome → s.kind = .io ∨ s.kind = .exit then
      if stateFree : s.opEff ≠ some Benitoite.Release.stateEff then
        let io : PLift (s.kind = .io ∨ s.kind = .exit → B.ShapeOk name s) ←
          if kind : s.kind = .io ∨ s.kind = .exit then do
            let shape ← checkIOShape B atoms name s support
            pure ⟨fun _ => shape.down⟩
          else pure ⟨fun h => (kind h).elim⟩
        let store : PLift s.StoreShape ←
          match h : s.kind with
          | .resourceClose => do
            if owner : s.opEff = none then
              let l := Benitoite.Release.stateEff
              let effect ← checkExactEffect atoms s.eff support [.name l .top] (Eff.single l)
                (singleAtom_support (.name l .top))
              pure ⟨by unfold PrimSig.StoreShape; rw [h]; exact ⟨owner, effect.down⟩⟩
            else throw s!"resource close has an operation owner: {name}"
          | .resourceRequest => do
            if owner : s.opEff = none then
              let effect ← checkExactEffect atoms s.eff support [] Eff.empty (by simp [Eff.Support, Eff.empty, Benitoite.Release.Refinement.Ty.SupportList])
              pure ⟨by unfold PrimSig.StoreShape; rw [h]; exact ⟨owner, effect.down⟩⟩
            else throw s!"resource request has an operation owner: {name}"
          | .pure | .io | .exit => pure ⟨by unfold PrimSig.StoreShape; rw [h]; trivial⟩
          | .refNew | .refGet | .refSet | .refUpdate | .force | .pathBases =>
            pure (False.elim (by simp [h] at kinds))
        let resource : PLift (s.kind = .resourceClose ∨ s.kind = .resourceRequest → ResourceSignatureShape B s) ←
          if kind : s.kind = .resourceClose ∨ s.kind = .resourceRequest then do
            let shape ← checkResourceSignature B name s
            pure ⟨fun _ => shape.down⟩
          else pure ⟨fun h => (kind h).elim⟩
        return ⟨⟨delta.down, classified.down, kinds, io.down,
          fun label found => owner (Option.isSome_iff_exists.mpr ⟨label, found⟩), store.down, stateFree,
          resource.down⟩⟩
      else throw s!"State cannot own a builtin operation: {name}"
    else throw s!"invalid kind of builtin operation: {name}"
  else throw s!"unexpected assumed builtin kind: {name}"

private def refinementSuffix (base target : Benitoite.Release.Refinement.Ty) : Benitoite.Release.Refinement.Pred :=
  Benitoite.Release.Refinement.Pred.ofConjuncts
    (target.refinementPredicates.drop base.refinementPredicates.length)

/-- `Refinement.check` の型引数の許容。目標型の残りの連言を付け足し、目標型と正規形で比べる。 -/
def refinementAdmits (atoms : List Benitoite.Release.Refinement.Atom)
    (types : List Benitoite.Release.Refinement.Ty) : Bool :=
  match types with
  | [base, target] => Surface.CheckCompare.normTyEq atoms target (.refined base (refinementSuffix base target))
  | _ => false

/-- 有限支持を持つ型引数では、末尾の連言を証人に選べば合成署名の許容と一致する。 -/
theorem refinementAdmits_spec {atoms : List Benitoite.Release.Refinement.Atom}
    {types : List Benitoite.Release.Refinement.Ty}
    (support : Benitoite.Release.Refinement.Ty.SupportList (· ∈ atoms) types)
    (C : List Benitoite.Release.TParam) :
    refinementAdmits atoms types = true ↔ PublicNames.checkAdmits C types := by
  match types with
  | [] | [_] | _ :: _ :: _ :: _ => simp [refinementAdmits, PublicNames.checkAdmits]
  | [base, target] =>
    have targetSupport : target.Support (· ∈ atoms) := support.2.1
    have refinedSupport : (Benitoite.Release.Refinement.Ty.refined base
      (refinementSuffix base target)).Support (· ∈ atoms) := support.1
    rw [refinementAdmits, Surface.CheckCompare.normTyEq_spec targetSupport refinedSupport]
    constructor
    · exact fun h => ⟨refinementSuffix base target, h⟩
    · rintro ⟨predicate, same⟩
      have conjuncts := congrArg Benitoite.Release.Refinement.Ty.refinementPredicates same
      simp only [Benitoite.Release.Refinement.Ty.predicates_norm,
        Benitoite.Release.Refinement.Ty.refinementPredicates] at conjuncts
      have suffix : target.refinementPredicates.drop base.refinementPredicates.length = predicate.conjuncts := by
        rw [conjuncts, List.drop_left]
      have atomsOfPredicate : ∀ p ∈ predicate.conjuncts, p.ConjAtom :=
        Benitoite.Release.Refinement.Pred.conjuncts_atoms predicate
      simp only [Benitoite.Release.Refinement.Ty.norm, Benitoite.Release.Refinement.Ty.refineNorm,
        refinementSuffix, suffix, Benitoite.Release.Refinement.Pred.conjuncts_ofConjuncts atomsOfPredicate] at same ⊢
      exact same

private def constraintAdmission (S : Benitoite.Release.SummaryTable) (C : List Benitoite.Release.TParam) :
    List Benitoite.Release.TParam → List Benitoite.Release.Refinement.Ty → Bool
  | [], [] => true
  | p :: ps, t :: ts => satDecOf S C t p && constraintAdmission S C ps ts
  | _, _ => false

private theorem constraintAdmission_spec (S : Benitoite.Release.SummaryTable) (C : List Benitoite.Release.TParam)
    (ps : List Benitoite.Release.TParam) (ts : List Benitoite.Release.Refinement.Ty) :
    constraintAdmission S C ps ts = true ↔ ModelConstraints.admits S ps C ts := by
  induction ps generalizing ts with
  | nil => cases ts <;> simp [constraintAdmission, ModelConstraints.admits]
  | cons p ps ih =>
    cases ts with
    | nil => simp [constraintAdmission, ModelConstraints.admits]
    | cons t ts =>
      simp only [constraintAdmission, Bool.and_eq_true_iff, ih, satDecOf, ModelConstraints.admits,
        List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨head, len, tail⟩
        refine ⟨len, ?_⟩
        intro i a q ha hq
        cases i with
        | zero => cases Option.some.inj ha; cases Option.some.inj hq; exact head
        | succ i => exact tail i a q ha hq
      · rintro ⟨len, all⟩
        exact ⟨all 0 t p rfl rfl, len, fun i a q ha hq => all (i + 1) a q ha hq⟩

private theorem catalogConstraintAdmission (S : Benitoite.Release.SummaryTable)
    (C : List Benitoite.Release.TParam) (constraints : List Benitoite.Release.BuiltinConstraint)
    (types : List Benitoite.Release.Refinement.Ty)
    (ordered : ∀ c ∈ constraints, c.ordered = false) :
    Benitoite.Release.admitsB S constraints C (StandardKeyTyping.carriers types) =
      constraintAdmission S C (constraints.map (fun c => ⟨c.equality, c.key⟩)) types := by
  induction constraints generalizing types with
  | nil => cases types <;> rfl
  | cons c cs ih =>
    cases types with
    | nil => rfl
    | cons t ts =>
      simp only [StandardKeyTyping.carriers, List.map_cons, Benitoite.Release.admitsB,
        ordered c (List.mem_cons_self), Bool.not_false, Bool.true_or, Bool.and_true,
        constraintAdmission, satDecOf]
      rw [ih ts (fun p hp => ordered p (List.mem_cons_of_mem _ hp))]

private theorem catalogConstraintParams (constraints : List Benitoite.Release.BuiltinConstraint)
    (kinds : List TyKind) (arity : constraints.length = kinds.length) :
    (constraints.zipWith (fun c k => (⟨⟨c.equality, c.key⟩, k⟩ : TParamDecl)) kinds).map
      TParamDecl.constraints = constraints.map (fun c => ⟨c.equality, c.key⟩) := by
  induction constraints generalizing kinds with
  | nil => rfl
  | cons c cs ih =>
    cases kinds with
    | nil => simp at arity
    | cons k ks =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact ih ks (Nat.succ.inj arity)

/-- 仮定側の署名では、順序制約の不在と型パラメータの個数の照合から、許容を型パラメータの制約に結べる。 -/
theorem catalogAdmits_form (S : Benitoite.Release.SummaryTable) (entry : BuiltinEntry) (m : PrimMaterial)
    (arity : m.constraints.length = m.tparamKinds.length)
    (ordered : ∀ c ∈ m.constraints, c.ordered = false) :
    StandardModel.AdmitsSatWith S (primSignature S entry m) := by
  intro C types
  change Benitoite.Release.admitsB S m.constraints C (StandardKeyTyping.carriers types) = true ↔
    ModelConstraints.admits S ((m.constraints.zipWith (fun c k => ⟨⟨c.equality, c.key⟩, k⟩)
      m.tparamKinds).map TParamDecl.constraints) C types
  rw [catalogConstraintAdmission S C _ _ ordered, catalogConstraintParams _ _ arity]
  exact constraintAdmission_spec _ _ _ _

private theorem orderedCarrier (t : Benitoite.Release.Refinement.Ty) :
    Benitoite.Release.orderedB (StandardKeyTyping.carrier t) = true ↔ StandardListRemainingResponse.orderedType t := by
  cases t with
  | base b => cases b <;> simp [Benitoite.Release.orderedB, StandardKeyTyping.carrier,
      StandardListRemainingResponse.orderedType, StandardScalar.scalarTypeCore]
  | refined base _ => exact orderedCarrier base
  | _ => exact Iff.of_eq (by simp [Benitoite.Release.orderedB, StandardKeyTyping.carrier,
        StandardListRemainingResponse.orderedType, StandardScalar.scalarTypeCore])

/-- 合成署名の許容を、有限支持を持つ引数について判定する。 -/
def composedAdmits (atoms : List Benitoite.Release.Refinement.Atom) (S : Benitoite.Release.SummaryTable)
    (row : StandardModel.Primitive) (C : List Benitoite.Release.TParam)
    (ts : List Benitoite.Release.Refinement.Ty) : Bool :=
  if row.name = PublicNames.checkName then refinementAdmits atoms ts
  else if row.name = "List.sort" then
    match ts with | [t] => Benitoite.Release.orderedB (StandardKeyTyping.carrier t) | _ => false
  else constraintAdmission S C ((row.signatureWith (ModelConstraints.sat S)).tparams.map TParamDecl.constraints) ts

theorem composedAdmits_spec {atoms : List Benitoite.Release.Refinement.Atom}
    (S : Benitoite.Release.SummaryTable) (row : StandardModel.Primitive) (C : List Benitoite.Release.TParam)
    {ts : List Benitoite.Release.Refinement.Ty}
    (support : Benitoite.Release.Refinement.Ty.SupportList (· ∈ atoms) ts) :
    composedAdmits atoms S row C ts = true ↔ (row.signatureWith (ModelConstraints.sat S)).admits C ts := by
  have lookup := StandardModel.primitive_lookup row
  by_cases check : row.name = PublicNames.checkName
  · rw [check] at lookup
    have same : row = .p392 := Option.some.inj (lookup.symm.trans (by rfl))
    subst row
    exact refinementAdmits_spec support C
  · by_cases sort : row.name = "List.sort"
    · rw [sort] at lookup
      have same : row = .p266 := Option.some.inj (lookup.symm.trans (by rfl))
      subst row
      unfold composedAdmits
      rw [ite_eq_right check, ite_eq_left sort, StandardModel.sort_admits]
      match ts with
      | [t] => exact (orderedCarrier t).trans (by simp)
      | [] | _ :: _ :: _ => simp
    · unfold composedAdmits
      rw [ite_eq_right check, ite_eq_right sort, constraintAdmission_spec]
      rcases StandardModel.admits_formWith S row with usual | rfl | rfl
      · exact (usual C ts).symm
      · exact (sort rfl).elim
      · exact (check rfl).elim

local instance : DecidableEq Benitoite.Release.TParam := by
  intro a b
  cases a; cases b
  simp only [Benitoite.Release.TParam.mk.injEq]
  infer_instance

local instance : DecidableEq TParamDecl := by
  intro a b
  cases a; cases b
  simp only [TParamDecl.mk.injEq]
  infer_instance

private def functionMatches (atoms : List Benitoite.Release.Refinement.Atom)
    (d : Benitoite.Release.Refinement.Surface.FunDecl) (standard : Def) : Bool :=
  decide (d.tparams = standard.tparams) &&
    decide (d.neffs = standard.neffs) && decide (d.rangeParams = standard.rkinds) &&
    Surface.CheckCompare.rawTelEq atoms d.tel standard.tel

/-- 対応先の実定義と、型パラメータ・効果と範囲の幅・辞書を含む依存列を照らす。 -/
def checkFunction (atoms : List Benitoite.Release.Refinement.Atom) (key : String)
    (d : Benitoite.Release.Refinement.Surface.FunDecl) : Except String Unit :=
  match (StandardModel.program []).defs key with
  | none => .error s!"unknown standard function body key: {key}"
  | some standard =>
    if functionMatches atoms d standard then .ok ()
    else .error s!"standard function signature disagrees with its body: {key}"

/-- 両署名の有限支持があれば、照合の成功から核の定義が実現する署名の等式を得る。 -/
theorem checkFunction_sound {atoms : List Benitoite.Release.Refinement.Atom} {key : String}
    {d : Benitoite.Release.Refinement.Surface.FunDecl} {standard : Def}
    (found : (StandardModel.program []).defs key = some standard)
    (source : d.tel.Support (· ∈ atoms)) (target : standard.tel.Support (· ∈ atoms))
    (h : checkFunction atoms key d = .ok ()) :
    d.tparams = standard.tparams ∧ d.neffs = standard.neffs ∧
      d.rangeParams = standard.rkinds ∧ d.tel = standard.tel := by
  have passed : functionMatches atoms d standard = true := by
    by_cases hm : functionMatches atoms d standard = true
    · exact hm
    · simp [checkFunction, found, hm] at h
  simp only [functionMatches, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨⟨params, effects⟩, ranges⟩, tel⟩ := passed
  exact ⟨params, effects, ranges, (Surface.CheckCompare.rawTelEq_spec source target).mp tel⟩

/-- 仮定側の静的な署名は、実行について与えられた仮定と同じレコードに登録する。 -/
def registerAssumed (B : Builtins) (A : StandardModel.AssumedTable) : StandardModel.AssumedTable :=
  { A with sig := fun n => if registeredAssumption n then B.sig n else none }

theorem complete_assumed {P : Program} (T : StandardModel.DataTable P)
    (B : Builtins) (A : StandardModel.AssumedTable) {n : String}
    (hn : n ∈ StandardModel.nameLists.assumed) :
    (StandardModel.complete StandardModel.nameLists T (registerAssumed B A)).sig n = B.sig n := by
  have notComposed : n ∉ StandardModel.nameLists.composed :=
    fun hc => StandardModel.nameLists_wf.disjoint n hc hn
  have registered : registeredAssumption n = true := List.contains_iff_mem.mpr hn
  simp only [StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase,
    ite_eq_right notComposed, ite_eq_left hn, registerAssumed, registered, ite_true]

/-- 署名の構造と型引数の許容がそろえば、型付けが参照する署名そのものが一致する。 -/
theorem signature_eq {s t : PrimSig} (shape : BuiltinAgreement.ShapeEq s t)
    (admission : ∀ C ts, s.admits C ts ↔ t.admits C ts) : s = t := by
  have admit : s.admits = t.admits := funext fun C => funext fun ts => propext (admission C ts)
  cases s
  cases t
  cases shape
  simp only [PrimSig.mk.injEq] at *
  subst_vars
  simp

/-- 型付けが名前で参照する有限の一覧。型の制約は宣言の要約から定まる一つの判定として照らす。 -/
structure Reads where
  prims : List String
  effects : List String
  opaques : List String

/-- 参照の一覧を越える使用を検出するための表。型の制約の判定は宣言の要約によるものを使う。 -/
def Reads.restrict (r : Reads) (B : Builtins) : Builtins :=
  { B with
    sig := fun n => if n ∈ r.prims then B.sig n else none
    admitsR := fun n rs => n ∈ r.prims ∧ B.admitsR n rs
    effects := fun n => if n ∈ r.effects then B.effects n else none
    isResource := fun n => r.opaques.contains n && B.isResource n
    valKind := fun n => if n ∈ r.opaques then B.valKind n else none
    valContent := fun n => if n ∈ r.opaques then B.valContent n else none }

/-- 名をそろえた表どうしで、実際に参照する静的な欄を照らす条件。 -/
structure Reads.Agrees (r : Reads) (B C : Builtins) : Prop where
  sig : ∀ n ∈ r.prims, B.sig n = C.sig n
  sat : B.sat = C.sat
  ranges : ∀ n ∈ r.prims, ∀ rs, B.admitsR n rs ↔ C.admitsR n rs
  effects : ∀ n ∈ r.effects, B.effects n = C.effects n
  resources : ∀ n ∈ r.opaques, B.isResource n = C.isResource n
  kinds : ∀ n ∈ r.opaques, B.valKind n = C.valKind n
  content : ∀ n ∈ r.opaques, B.valContent n = C.valContent n

theorem Reads.Agrees.fields {r : Reads} {B C : Builtins} (h : r.Agrees B C) :
    (r.restrict B).TypingFieldsEq (r.restrict C) := by
  refine ⟨?_, h.sat, ?_, ?_, ?_, ?_, ?_⟩
  · funext n
    by_cases hn : n ∈ r.prims
    · simpa [Reads.restrict, hn] using h.sig n hn
    · simp [Reads.restrict, hn]
  · funext n rs
    apply propext
    exact and_congr_right (fun hn => h.ranges n hn rs)
  · funext n
    by_cases hn : n ∈ r.opaques
    · simpa [Reads.restrict, hn] using h.resources n hn
    · simp [Reads.restrict, hn]
  · funext n
    by_cases hn : n ∈ r.opaques
    · simpa [Reads.restrict, hn] using h.kinds n hn
    · simp [Reads.restrict, hn]
  · funext n
    by_cases hn : n ∈ r.opaques
    · simpa [Reads.restrict, hn] using h.content n hn
    · simp [Reads.restrict, hn]
  · funext n
    by_cases hn : n ∈ r.effects
    · simpa [Reads.restrict, hn] using h.effects n hn
    · simp [Reads.restrict, hn]

private theorem bodyOfFields {P B C Ψ Q kinds ts Γ Φ t body} (fields : B.TypingFieldsEq C)
    (h : TelBodyTyR P B Ψ Q kinds ts Γ Φ t body) : TelBodyTyR P C Ψ Q kinds ts Γ Φ t body := by
  by_cases hk : kinds = []
  · subst kinds
    exact telBodyTyR_nil.mpr ((telBodyTyR_nil.mp h).of_fields fields)
  · simp only [TelBodyTyR, hk, ↓reduceIte] at h ⊢
    exact fun _ hr => (h _ hr).of_fields fields

private theorem definitionOfFields {P : Program} {B C : Builtins} {d : Def}
    (fields : Builtins.TypingFieldsEq B C) (h : d.WellTyped P B) : d.WellTyped P C := by
  obtain ⟨names, kinds, annotation, body⟩ := h
  exact ⟨names, kinds, annotation, bodyOfFields fields body⟩

private theorem implementationOfFields {P : Program} {B C : Builtins} {decl : ImplDecl}
    (fields : Builtins.TypingFieldsEq B C) (h : decl.WellTyped P B) : decl.WellTyped P C := by
  obtain ⟨cl, cls, methods, supers, kind, annotations, hbody, hsup⟩ := h
  refine ⟨cl, cls, methods, supers, kind, annotations, ?_, ?_⟩
  · intro m sig lookup
    obtain ⟨body, found, names, typed⟩ := hbody m sig lookup
    exact ⟨body, found, names, fun rsI hI => bodyOfFields fields (typed rsI hI)⟩
  · intro n member
    obtain ⟨v, found, typed⟩ := hsup n member
    exact ⟨v, found, fun rsI hI => (typed rsI hI).of_fields fields⟩

private theorem programOfFields {P : Program} {B C : Builtins} (fields : Builtins.TypingFieldsEq B C)
    (h : P.WellTyped B) : P.WellTyped C :=
  ⟨h.variance, h.external, fun n d hd => definitionOfFields fields (h.defs n d hd),
    fun i decl hd => implementationOfFields fields (h.impls i decl hd)⟩

/-- 同じ名前へ写した核のプログラムで、閉包の内外を変えても型付けを移せる条件。 -/
def Reads.Local (r : Reads) (P : Program) : Prop :=
  ∀ B, P.WellTyped B ↔ P.WellTyped (r.restrict B)

/-- 閉包の弱化と、閉包内の静的な欄の一致を使い、名前を写した核の型付けを完成表へ移す。 -/
theorem typed_complete {P : Program} {r : Reads} {B : Builtins}
    (L : StandardModel.NameLists) (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable)
    (locality : r.Local P) (agreement : r.Agrees B (StandardModel.complete L T A))
    (h : P.WellTyped B) :
    P.WellTyped (StandardModel.complete L T A) :=
  (locality _).mpr (programOfFields agreement.fields ((locality B).mp h))

/-- 標準本体の型付けを作り直さず、追加した宣言の義務にだけ閉包の弱化を適用する。 -/
def Reads.LocalAdditions (r : Reads) (base program : Program) (B : Builtins) : Prop :=
  Program.Additions base program B ↔ Program.Additions base program (r.restrict B)

private theorem additionsOfFields {base program : Program} {B C : Builtins}
    (fields : Builtins.TypingFieldsEq B C) (h : Program.Additions base program B) :
    Program.Additions base program C :=
  { h with
    defs := fun n d absent found =>
      let typed := h.defs n d absent found
      ⟨definitionOfFields fields typed.1, typed.2⟩
    impls := fun n d absent found =>
      let typed := h.impls n d absent found
      ⟨implementationOfFields fields typed.1, typed.2⟩
    builtinEffects := fun l ops absent found => fields.effects ▸ h.builtinEffects l ops absent found }

theorem additions_complete {base P : Program} {r : Reads} {B : Builtins}
    (L : StandardModel.NameLists) (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable)
    (sourceLocal : r.LocalAdditions base P B)
    (targetLocal : r.LocalAdditions base P (StandardModel.complete L T A))
    (agreement : r.Agrees B (StandardModel.complete L T A))
    (h : Program.Additions base P B) :
    Program.Additions base P (StandardModel.complete L T A) :=
  targetLocal.mpr (additionsOfFields agreement.fields (sourceLocal.mp h))

/-! ## 完成表の七射影と全定義域の移送

型付けが読む七射影（`Builtins.TypingFieldsEq`）は、完成表の仮定側のうち署名と資源の印だけを読み、δ・IO 応答・解放の
応答を読まない。そこで、仮定側の静的な欄（`StaticAssumed`）に生成した内部行を重ねて名前の一覧と静的な欄を作り
（`completeStatic`）、応答を空にした完成表（`staticBuiltins`）を検査器の表の静的な形とする。同じ静的な欄に任意の応答を
与えた完成表は、この表と七射影が等しい（`completeStatic_fields`）。

七射影の全域の等式があれば、完成表が値を持つ全ての名前を並べた有限の一覧（`Reads.complete`）について、
`additions_complete` の三前提（`sourceLocal`・`targetLocal`・`agreement`）が成り立つ（`fields_premises`）。一覧が
両側の定義域を覆うので、両側の制限は七射影を保つ（`Reads.Covers.restrict_fields`）。閉包による定義域の絞り込みは
使わない（設計書 07-04「Correspondence with 01-12」）。 -/

noncomputable section
open Surface.PredicateProjection
open Benitoite.Release (PrimName EffName OpaqueName)

private theorem fieldsSymm {B C : Builtins} (h : B.TypingFieldsEq C) : C.TypingFieldsEq B :=
  ⟨h.sig.symm, h.sat.symm, h.ranges.symm, h.resources.symm, h.kinds.symm, h.content.symm, h.effects.symm⟩

private theorem fieldsTrans {B C D : Builtins} (h : B.TypingFieldsEq C) (g : C.TypingFieldsEq D) :
    B.TypingFieldsEq D :=
  ⟨h.sig.trans g.sig, h.sat.trans g.sat, h.ranges.trans g.ranges, h.resources.trans g.resources,
    h.kinds.trans g.kinds, h.content.trans g.content, h.effects.trans g.effects⟩

/-- 完成表の仮定側のうち、応答を持たない静的な欄。署名・資源の印・効果の種類である。 -/
structure StaticAssumed where
  sig : PrimName → Option PrimSig
  isResource : OpaqueName → Bool
  effKind : EffName → Option Scope.Domain.Kind

/-- 仮定側の表の静的な欄。 -/
def StaticAssumed.of (A : StandardModel.AssumedTable) : StaticAssumed := ⟨A.sig, A.isResource, A.effKind⟩

/-- 静的な欄に応答を与えた仮定側の表。 -/
def StaticAssumed.withResponses (S : StaticAssumed)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (ioResponse : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff → List Benitoite.Release.Refinement.Val → Outcome → List Scope.Domain.Target → Prop)
    (releaseResponse : Benitoite.Release.Refinement.Val → Option Benitoite.Release.ErrKind → Prop) : StandardModel.AssumedTable :=
  ⟨S.sig, delta, ioResponse, S.isResource, releaseResponse, S.effKind⟩

/-- 応答を与えた表の静的な欄は、与えた静的な欄である。 -/
theorem StaticAssumed.of_withResponses (S : StaticAssumed)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (ioResponse : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff → List Benitoite.Release.Refinement.Val → Outcome → List Scope.Domain.Target → Prop)
    (releaseResponse : Benitoite.Release.Refinement.Val → Option Benitoite.Release.ErrKind → Prop) :
    StaticAssumed.of (S.withResponses delta ioResponse releaseResponse) = S := rfl

/-- 応答を空にした仮定側の表。 -/
def StaticAssumed.table (S : StaticAssumed) : StandardModel.AssumedTable :=
  S.withResponses (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False) (fun _ _ => False)

/-- 署名を持たず、資源の印と効果の種類を持たない静的な欄。 -/
def StaticAssumed.empty : StaticAssumed := ⟨fun _ => none, fun _ => false, fun _ => none⟩

/-- 生成した内部行を静的な欄に重ねる。行のある鍵では行の署名を、ない鍵では元の署名を引く
（検査器の表の重ね方 `Surface.Check.predicateOverlay` と同じ形）。 -/
def StaticAssumed.overlay (S : StaticAssumed) (rows : Table.Rows) : StaticAssumed :=
  { S with sig := fun name => match Table.lookup rows name with
    | some row => some row.signature
    | none => S.sig name }

/-- 静的な完成。名前の一覧は、標準の一覧の δ の区分に内部行の名前を足した一覧（`Table.names`）であり、仮定側は
同じ内部行を重ねた静的な欄である。 -/
def completeStatic (S : StaticAssumed) (rows : Table.Rows) : StandardModel.NameLists × StaticAssumed :=
  (Table.names rows, S.overlay rows)

/-- 応答を空にした静的な完成表。 -/
def staticBuiltins (S : StaticAssumed) (rows : Table.Rows) {P : Program} (T : StandardModel.DataTable P) :
    Builtins :=
  StandardModel.complete (completeStatic S rows).1 T (completeStatic S rows).2.table

/-- カタログから形成した署名のうち、標準の仮定側の三つの区分を読む。 -/
def catalogAssumed (raw : Builtins) : StaticAssumed :=
  let L := StandardModel.nameLists
  ⟨fun name => if name ∈ L.assumed then raw.sig name else none,
    L.resources.contains, fun label => if label ∈ L.composedEffects then none else raw.effKind label⟩

/-- カタログの仮定側の三つの静的な欄が値を持つ名前。 -/
structure StaticAssumed.Catalog (S : StaticAssumed) : Prop where
  domain : ∀ n, (S.sig n).isSome → n ∈ StandardModel.nameLists.assumed
  resources : ∀ n, S.isResource n = true → n ∈ StandardModel.resourceNames
  kinds : ∀ l ∈ StandardModel.nameLists.composedEffects, S.effKind l = none

theorem catalogAssumed_catalog (raw : Builtins) : (catalogAssumed raw).Catalog where
  domain := by
    intro n found
    by_cases member : n ∈ StandardModel.nameLists.assumed
    · exact member
    · simp only [catalogAssumed, ite_eq_right member, Option.isSome_none, Bool.false_eq_true] at found
  resources := fun _ h => List.contains_iff_mem.mp h
  kinds := by intro l member; simp only [catalogAssumed, ite_eq_left member]

/-- 仮定側の δ に生成行の実装を重ねる。旧規則が読む IO は、空の資源表から許される状態付きの応答で解釈する。 -/
def assumeFromCatalog (S : StaticAssumed) (rows : Table.Rows)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff → List RangeExpr →
      List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) : StandardModel.AssumedTable :=
  (completeStatic S rows).2.withResponses
    (fun n ts es rs vs => match Table.lookup rows n with
      | some row => row.delta ts es rs vs
      | none => delta n ts es rs vs)
    (fun n ts es vs out obs => (n ∈ StandardModel.ioNames ∨ n ∈ StandardModel.stateNames) ∧
      ∃ after, reply.ioResponse n ts es vs ResourceState.empty out obs after)
    (fun _ _ => False)

/-- カタログの仮定側と合成側の署名を、宣言列の同じ要約の下で組み合わせる。 -/
def catalogBuiltins (S : Benitoite.Release.SummaryTable) (raw : Builtins) : Builtins :=
  let L := StandardModel.nameLists
  let assumed := catalogAssumed raw
  { raw with
    sig := fun name => if name ∈ L.composed then
        (StandardModel.primitive name).map (StandardModel.Primitive.signatureWith (ModelConstraints.sat S))
      else if name ∈ L.assumed then assumed.sig name else none
    sat := ModelConstraints.sat S
    effects := fun label => StandardModel.completeEffect (StandardModel.effects label)
      (StandardModel.assumedOps L assumed.table label)
    isResource := fun name => if name ∈ L.resources then assumed.isResource name else name == "File.Handle"
    admitsR := ScopeSignatures.admitsR
    valKind := TargetTable.valKind
    valContent := TargetTable.valContent
    effKind := fun label => if label ∈ L.composedEffects then ScopeSignatures.effKind label else assumed.effKind label }

theorem catalogBuiltins_fields (S : Benitoite.Release.SummaryTable) (raw : Builtins)
    {P : Program} (T : StandardModel.DataTable P) (sat : ModelConstraints.sat S = T.sat) :
    (catalogBuiltins S raw).TypingFieldsEq (staticBuiltins (catalogAssumed raw) [] T) := by
  refine ⟨?_, sat, rfl, rfl, rfl, rfl, rfl⟩
  funext name
  change (if name ∈ StandardModel.nameLists.composed then
      (StandardModel.primitive name).map (StandardModel.Primitive.signatureWith (ModelConstraints.sat S))
    else if name ∈ StandardModel.nameLists.assumed then (catalogAssumed raw).sig name else none) = _
  rw [sat]
  rfl

theorem catalogBuiltins_effectKinds (S : Benitoite.Release.SummaryTable) (raw : Builtins)
    {P : Program} (T : StandardModel.DataTable P) (rows : Table.Rows) :
    (catalogBuiltins S raw).effKind = (staticBuiltins (catalogAssumed raw) rows T).effKind := rfl

/-- 生成名が既存の区分と交わらなければ、静的な完成の名前の一覧は整形式である。 -/
theorem completeStatic_wf (S : StaticAssumed) {rows : Table.Rows} (fresh : rows.Fresh) :
    (completeStatic S rows).1.WF :=
  Table.names_wf_of_fresh fresh

/-- 完成表の七射影は、仮定側の署名と資源の印だけで決まる。 -/
theorem complete_fields (L : StandardModel.NameLists) {P : Program} (T : StandardModel.DataTable P)
    {A A' : StandardModel.AssumedTable} (sig : A.sig = A'.sig) (resource : A.isResource = A'.isResource) :
    (StandardModel.complete L T A).TypingFieldsEq (StandardModel.complete L T A') := by
  have ops : ∀ l, StandardModel.assumedOps L A l = StandardModel.assumedOps L A' l := by
    intro l
    simp only [StandardModel.assumedOps, sig]
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · funext b
    simp only [StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase, sig]
  · funext o
    simp only [StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase, resource]
  · funext l
    simp only [StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase, ops]

/-- 静的な完成表と、同じ静的な欄に任意の応答を与えた完成表は、型付けの七射影が等しい。 -/
theorem completeStatic_fields (S : StaticAssumed) (rows : Table.Rows) {P : Program}
    (T : StandardModel.DataTable P) {A : StandardModel.AssumedTable}
    (static : StaticAssumed.of A = (completeStatic S rows).2) :
    (staticBuiltins S rows T).TypingFieldsEq (StandardModel.complete (completeStatic S rows).1 T A) :=
  complete_fields _ T (congrArg StaticAssumed.sig static).symm (congrArg StaticAssumed.isResource static).symm

/-- 静的な完成表との照合は、同じ静的な欄に応答を与えた完成表にも成り立つ。 -/
theorem complete_fields_of_static {B : Builtins} (S : StaticAssumed) (rows : Table.Rows) {P : Program}
    (T : StandardModel.DataTable P) {A : StandardModel.AssumedTable}
    (static : StaticAssumed.of A = (completeStatic S rows).2)
    (fields : B.TypingFieldsEq (staticBuiltins S rows T)) :
    B.TypingFieldsEq (StandardModel.complete (completeStatic S rows).1 T A) :=
  fieldsTrans fields (completeStatic_fields S rows T static)

/-- 値の改名と置換の条件は、同じ核に対して型付けの七射影が等しい表へ移る。 -/
theorem values_of_fields {P : Program} {B C : Builtins} (fields : B.TypingFieldsEq C)
    (values : Builtins.ValueAssumptions P B) : Builtins.ValueAssumptions P C where
  sat_rename Ctx Γ Δ a p ξ increasing source target holds := by
    rw [← fields.sat] at holds ⊢
    exact values.sat_rename Ctx Γ Δ a p ξ increasing source target holds
  admits_rename b sg Ctx Γ Δ ts ξ found increasing source target holds :=
    values.admits_rename b sg Ctx Γ Δ ts ξ (fields.sig.symm ▸ found) increasing source target holds
  sat_values Ψ Q Ctx Γ Δ Ξ ν a p images ann holds := by
    rw [← fields.sat] at holds ⊢
    exact values.sat_values Ψ Q Ctx Γ Δ Ξ ν a p
      (fun i ty found ordinary => (images i ty found ordinary).of_fields fields.symm) ann holds
  admits_values b sg Ψ Q Ctx Γ Δ Ξ ν ts found images ann holds :=
    values.admits_values b sg Ψ Q Ctx Γ Δ Ξ ν ts (fields.sig.symm ▸ found)
      (fun i ty found ordinary => (images i ty found ordinary).of_fields fields.symm) ann holds

/-- 既存の内部行の完成表（`Table.builtins`）は、空の静的な欄に同じ行を重ねた静的な完成表と七射影が等しい。 -/
theorem table_builtins_fields {P : Program} (T : StandardModel.DataTable P) (rows : Table.Rows) :
    (staticBuiltins StaticAssumed.empty rows T).TypingFieldsEq (Table.builtins T rows) := by
  apply complete_fields
  · funext name
    change (match Table.lookup rows name with
      | some row => some row.signature
      | none => none) = (Table.lookup rows name).map Surface.PredicateProjection.Row.signature
    cases Table.lookup rows name <;> rfl
  · rfl

private theorem lookup_none_not_mem {rows : Table.Rows} {name : PrimName}
    (h : Table.lookup rows name = none) : name ∉ rows.map Prod.fst := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨n, r⟩
    unfold Table.lookup at h
    simp only [List.lookup] at h
    split at h
    · cases h
    · rename_i different
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun same => by simp [same] at different, ih h⟩

private theorem lookup_none_of_not_mem {rows : Table.Rows} {name : PrimName}
    (h : name ∉ rows.map Prod.fst) : Table.lookup rows name = none := by
  cases found : Table.lookup rows name with
  | none => rfl
  | some row => exact absurd (List.mem_map_of_mem (f := Prod.fst) (ScopeSignatures.lookup_mem found)) h

private theorem names_assumed {rows : Table.Rows} {name : PrimName} :
    name ∈ (Table.names rows).assumed ↔ name ∈ StandardModel.nameLists.assumed ∨ name ∈ rows.map Prod.fst := by
  simp only [Table.names, StandardModel.NameLists.assumed, List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
  · rintro (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inr h))

/-- 内部行を重ねても、仮定側の操作の所属は変わらない。内部行は操作の効果を持たず、生成名は標準の区分の名前と
交わらないので、標準の区分の名前の署名も変わらない。 -/
private theorem overlay_ops (S : StaticAssumed) {rows : Table.Rows} (fresh : rows.Fresh) (l : EffName) :
    StandardModel.assumedOps (completeStatic S rows).1 (completeStatic S rows).2.table l =
      StandardModel.assumedOps (completeStatic S []).1 (completeStatic S []).2.table l := by
  have standard : ∀ name, name ∉ rows.map Prod.fst →
      ((completeStatic S rows).2.table.sig name) = ((completeStatic S []).2.table.sig name) := by
    intro name absent
    change (match Table.lookup rows name with
      | some row => some row.signature
      | none => S.sig name) = (match Table.lookup [] name with
      | some row => some row.signature
      | none => S.sig name)
    rw [lookup_none_of_not_mem absent]
    rfl
  have notKey : ∀ (part : List PrimName), (∀ name ∈ part, ∀ entry, (name, entry) ∉ rows) →
      ∀ name ∈ part, name ∉ rows.map Prod.fst := by
    intro part free name member key
    obtain ⟨⟨n, entry⟩, hm, rfl⟩ := List.mem_map.mp key
    exact free n member entry hm
  have congr : ∀ (part : List PrimName), (∀ name ∈ part, ∀ entry, (name, entry) ∉ rows) →
      part.filter (fun b => ((completeStatic S rows).2.table.sig b).bind PrimSig.opEff == some l) =
        part.filter (fun b => ((completeStatic S []).2.table.sig b).bind PrimSig.opEff == some l) := by
    intro part free
    apply List.filter_congr
    intro name member
    rw [standard name (notKey part free name member)]
  have keys : (rows.map Prod.fst).filter
      (fun b => ((completeStatic S rows).2.table.sig b).bind PrimSig.opEff == some l) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro name member
    cases found : Table.lookup rows name with
    | none => exact absurd member (lookup_none_not_mem found)
    | some row =>
      change ¬ (((match Table.lookup rows name with
        | some row => some row.signature
        | none => S.sig name).bind PrimSig.opEff == some l) = true)
      rw [found]
      cases row <;> simp [Surface.PredicateProjection.Row.signature, Surface.PredicateRows.Entry.signature,
        Surface.PredicateProjection.Projection.signature]
  have delta := congr StandardModel.nameLists.delta fun name member entry hm => (fresh _ _ hm).2.2.2.2 member
  have io := congr StandardModel.nameLists.io fun name member entry hm => (fresh _ _ hm).2.1 member
  have state := congr StandardModel.nameLists.state fun name member entry hm => (fresh _ _ hm).2.2.1 member
  simp only [StandardModel.assumedOps, completeStatic, Table.names, StandardModel.NameLists.assumed,
    List.filter_append, List.map_nil, List.append_nil] at delta io state keys ⊢
  rw [delta, keys, io, state, List.append_nil]

/-- 静的な完成表に内部行を重ねても、行のない鍵の lookup は変わらない。 -/
private theorem staticBuiltins_sig_absent (S : StaticAssumed) {rows : Table.Rows} {P : Program}
    (T : StandardModel.DataTable P) {name : PrimName} (absent : Table.lookup rows name = none) :
    (staticBuiltins S rows T).sig name = (staticBuiltins S [] T).sig name := by
  have notKey := lookup_none_not_mem absent
  have assumed : name ∈ (Table.names rows).assumed ↔ name ∈ (Table.names []).assumed := by
    rw [names_assumed, names_assumed]
    simp [notKey]
  change (if name ∈ (Table.names rows).composed then T.base.sig name
      else if name ∈ (Table.names rows).assumed then
      (match Table.lookup rows name with
        | some row => some row.signature
        | none => S.sig name) else none) =
    (if name ∈ (Table.names []).composed then T.base.sig name
      else if name ∈ (Table.names []).assumed then
      (match Table.lookup [] name with
        | some row => some row.signature
        | none => S.sig name) else none)
  rw [absent]
  by_cases inside : name ∈ (Table.names []).assumed
  · rw [ite_eq_left (assumed.mpr inside), ite_eq_left inside]
    rfl
  · rw [ite_eq_right (fun h => inside (assumed.mp h)), ite_eq_right inside]
    rfl

/-- 静的な完成表の効果の所属は、内部行を重ねても変わらない。 -/
private theorem staticBuiltins_effects (S : StaticAssumed) {rows : Table.Rows} (fresh : rows.Fresh) {P : Program}
    (T : StandardModel.DataTable P) : (staticBuiltins S rows T).effects = (staticBuiltins S [] T).effects := by
  funext l
  have ops := overlay_ops S fresh l
  change (match T.base.effects l with
      | some bs => some (bs ++ StandardModel.assumedOps (completeStatic S rows).1 (completeStatic S rows).2.table l)
      | none => if StandardModel.assumedOps (completeStatic S rows).1 (completeStatic S rows).2.table l = [] then none
        else some (StandardModel.assumedOps (completeStatic S rows).1 (completeStatic S rows).2.table l)) =
    (match T.base.effects l with
      | some bs => some (bs ++ StandardModel.assumedOps (completeStatic S []).1 (completeStatic S []).2.table l)
      | none => if StandardModel.assumedOps (completeStatic S []).1 (completeStatic S []).2.table l = [] then none
        else some (StandardModel.assumedOps (completeStatic S []).1 (completeStatic S []).2.table l))
  rw [ops]

/-- 検査器の表の重ね方の移送。内部行を重ねる前の表が、行のない静的な完成表と七射影で等しければ、行を重ねた検査器の
表は、同じ行を重ねた静的な完成表と七射影で等しい。生成名の非衝突（`Rows.Fresh`）だけを読み、行の形成の条件は
読まない。 -/
theorem overlay_fields (S : StaticAssumed) {rows : Table.Rows} (fresh : rows.Fresh) {P : Program}
    (T : StandardModel.DataTable P) {base : Builtins}
    (fields : base.TypingFieldsEq (staticBuiltins S [] T)) :
    (Surface.Check.predicateOverlay base rows).TypingFieldsEq (staticBuiltins S rows T) := by
  refine ⟨?_, fields.sat, fields.ranges, fields.resources, fields.kinds, fields.content, ?_⟩
  · funext name
    change (match Table.lookup rows name with
      | some row => some row.signature
      | none => base.sig name) = _
    cases found : Table.lookup rows name with
    | some row =>
      have member : (name, row) ∈ rows := ScopeSignatures.lookup_mem found
      have composed : name ∉ (Table.names rows).composed := (fresh _ _ member).1
      have assumed : name ∈ (Table.names rows).assumed :=
        names_assumed.mpr (Or.inr (List.mem_map_of_mem (f := Prod.fst) member))
      change some row.signature = (if name ∈ (Table.names rows).composed then T.base.sig name
        else if name ∈ (Table.names rows).assumed then
        (match Table.lookup rows name with
          | some row => some row.signature
          | none => S.sig name) else none)
      rw [ite_eq_right composed, ite_eq_left assumed, found]
    | none =>
      change base.sig name = _
      rw [congrFun fields.sig name, staticBuiltins_sig_absent S T found]
  · exact fields.effects.trans (staticBuiltins_effects S fresh T).symm

/-! ### 全定義域の一覧 -/

/-- 表が値を持つ全ての名前を、一覧が含むこと。 -/
structure Reads.Covers (r : Reads) (B : Builtins) : Prop where
  sig : ∀ n s, B.sig n = some s → n ∈ r.prims
  ranges : ∀ n rs, B.admitsR n rs → n ∈ r.prims
  effects : ∀ l bs, B.effects l = some bs → l ∈ r.effects
  resources : ∀ o, B.isResource o = true → o ∈ r.opaques
  kinds : ∀ o k, B.valKind o = some k → o ∈ r.opaques
  content : ∀ o a, B.valContent o = some a → o ∈ r.opaques

/-- 定義域を覆う一覧への制限は、七射影を保つ。 -/
theorem Reads.Covers.restrict_fields {r : Reads} {B : Builtins} (h : r.Covers B) :
    (r.restrict B).TypingFieldsEq B := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext n
    change (if n ∈ r.prims then B.sig n else none) = B.sig n
    by_cases hn : n ∈ r.prims
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]
      cases hs : B.sig n with
      | none => rfl
      | some s => exact absurd (h.sig n s hs) hn
  · funext n rs
    exact propext ⟨fun hr => hr.2, fun hb => ⟨h.ranges n rs hb, hb⟩⟩
  · funext o
    change (r.opaques.contains o && B.isResource o) = B.isResource o
    cases hb : B.isResource o with
    | false => simp
    | true => simpa using h.resources o hb
  · funext o
    change (if o ∈ r.opaques then B.valKind o else none) = B.valKind o
    by_cases ho : o ∈ r.opaques
    · rw [ite_eq_left ho]
    · rw [ite_eq_right ho]
      cases hk : B.valKind o with
      | none => rfl
      | some k => exact absurd (h.kinds o k hk) ho
  · funext o
    change (if o ∈ r.opaques then B.valContent o else none) = B.valContent o
    by_cases ho : o ∈ r.opaques
    · rw [ite_eq_left ho]
    · rw [ite_eq_right ho]
      cases ha : B.valContent o with
      | none => rfl
      | some a => exact absurd (h.content o a ha) ho
  · funext l
    change (if l ∈ r.effects then B.effects l else none) = B.effects l
    by_cases hl : l ∈ r.effects
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      cases he : B.effects l with
      | none => rfl
      | some bs => exact absurd (h.effects l bs he) hl

/-- 定義域を覆う一覧では、追加した宣言の義務は制限の前後で同値である。 -/
theorem Reads.Covers.localAdditions {r : Reads} {B : Builtins} (h : r.Covers B) (base P : Program) :
    r.LocalAdditions base P B :=
  ⟨additionsOfFields (fieldsSymm h.restrict_fields), additionsOfFields h.restrict_fields⟩

/-- 七射影の等しい表は、同じ一覧に覆われる。 -/
theorem Reads.Covers.of_fields {r : Reads} {B C : Builtins} (fields : B.TypingFieldsEq C) (h : r.Covers C) :
    r.Covers B where
  sig n s found := h.sig n s (fields.sig ▸ found)
  ranges n rs admitted := h.ranges n rs (fields.ranges ▸ admitted)
  effects l bs found := h.effects l bs (fields.effects ▸ found)
  resources o found := h.resources o (fields.resources ▸ found)
  kinds o k found := h.kinds o k (fields.kinds ▸ found)
  content o a found := h.content o a (fields.content ▸ found)

/-- 七射影の全域の等式は、どの一覧についても静的な欄の一致を与える。 -/
theorem Reads.agrees_of_fields (r : Reads) {B C : Builtins} (fields : B.TypingFieldsEq C) : r.Agrees B C where
  sig n _ := congrFun fields.sig n
  sat := fields.sat
  ranges n _ rs := by rw [fields.ranges]
  effects n _ := congrFun fields.effects n
  resources n _ := congrFun fields.resources n
  kinds n _ := congrFun fields.kinds n
  content n _ := congrFun fields.content n

/-- 合成表の範囲の具体化の制約を持つ名前（`ScopeSignatures.admitsR` の全場合）。 -/
def rangeNames : List PrimName :=
  ["Scope.widenPathIn", "Http.widenRequestIn", "File.readTextIn", "File.readBytesIn", "File.writeTextIn",
   "File.appendTextIn", "File.writeBytesIn", "File.appendBytesIn", "Http.sendIn", "Scope.checkPathIn",
   "Http.checkRequestIn", "Scope.pathInValue", "Http.requestInValue", "Scope.checkPathInAt"]

/-- 合成表の不透明型の欄が値を持つ名前。資源の `File.Handle` と、対象の種類または保持する内容を持つ範囲付きの値型。 -/
def opaqueNames : List OpaqueName := ["File.Handle", "Scope.PathIn", "Http.RequestIn"]

private theorem admitsR_names {n : PrimName} {rs : List RangeExpr} (h : ScopeSignatures.admitsR n rs) :
    n ∈ rangeNames := by
  unfold ScopeSignatures.admitsR at h
  split at h
  · simp [rangeNames]
  · simp [rangeNames]
  · obtain ⟨names, -⟩ := h
    rcases names with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [rangeNames]

private theorem valKind_names {o : OpaqueName} {k : Scope.Domain.Kind} (h : TargetTable.valKind o = some k) :
    o ∈ opaqueNames := by
  unfold TargetTable.valKind at h
  split at h
  · simp [opaqueNames]
  · simp [opaqueNames]
  · cases h

private theorem valContent_names {o : OpaqueName} {a : Benitoite.Release.Refinement.Ty} (h : TargetTable.valContent o = some a) :
    o ∈ opaqueNames := by
  simp only [TargetTable.valContent, Benitoite.Release.TargetTable.valContent] at h
  split at h
  · simp [opaqueNames]
  · cases h

/-- 完成表が値を持つ全ての名前の一覧。署名は合成済みと仮定側の名前と範囲の制約を持つ名前、効果は合成表のラベルと
仮定側の操作のラベル、不透明型は仮定側の資源と合成表の三つの名前である。 -/
def Reads.complete (L : StandardModel.NameLists) (A : StandardModel.AssumedTable) : Reads where
  prims := L.composed ++ L.assumed ++ rangeNames
  effects := StandardModel.nameLists.composedEffects ++ L.assumed.filterMap fun b => (A.sig b).bind PrimSig.opEff
  opaques := L.resources ++ opaqueNames

/-- 一覧 `Reads.complete` は完成表の定義域を覆う。 -/
theorem Reads.complete_covers (L : StandardModel.NameLists) {P : Program} (T : StandardModel.DataTable P)
    (A : StandardModel.AssumedTable) : (Reads.complete L A).Covers (StandardModel.complete L T A) where
  sig n s found := by
    rcases StandardModel.complete_sig_cover L T A found with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  ranges n rs admitted := List.mem_append_right _ (admitsR_names admitted)
  effects l bs found := by
    change (match T.base.effects l with
      | some bs => some (bs ++ StandardModel.assumedOps L A l)
      | none => if StandardModel.assumedOps L A l = [] then none
        else some (StandardModel.assumedOps L A l)) = some bs at found
    cases composed : T.base.effects l with
    | some cs =>
      have isSome : (StandardModel.baseBuiltins.effects l).isSome = true := by
        change (T.base.effects l).isSome = true
        rw [composed]
        rfl
      exact List.mem_append_left _ (StandardModel.nameLists_wf.effects l isSome)
    | none =>
      rw [composed] at found
      cases ops : StandardModel.assumedOps L A l with
      | nil => simp [ops] at found
      | cons b rest =>
        have member : b ∈ StandardModel.assumedOps L A l := ops ▸ List.mem_cons_self
        obtain ⟨assumed, label⟩ := List.mem_filter.mp member
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, assumed, beq_iff_eq.mp label⟩)
  resources o found := by
    rcases StandardModel.complete_resource_cover L T A found with h | h
    · change (o == "File.Handle") = true at h
      rw [beq_iff_eq.mp h]
      simp [Reads.complete, opaqueNames]
    · exact List.mem_append_left _ h
  kinds o k found := List.mem_append_right _ (valKind_names found)
  content o a found := List.mem_append_right _ (valContent_names found)

/-- 検査器の表が完成表と七射影で全域に等しければ、完成表の全定義域の一覧について、`additions_complete` の三前提
（両側の弱化と静的な欄の一致）が成り立つ。 -/
theorem fields_premises {base P : Program} {B : Builtins} (L : StandardModel.NameLists) {Q : Program}
    (T : StandardModel.DataTable Q) (A : StandardModel.AssumedTable)
    (fields : B.TypingFieldsEq (StandardModel.complete L T A)) :
    (Reads.complete L A).LocalAdditions base P B ∧
      (Reads.complete L A).LocalAdditions base P (StandardModel.complete L T A) ∧
      (Reads.complete L A).Agrees B (StandardModel.complete L T A) := by
  have covers := Reads.complete_covers L T A
  exact ⟨(covers.of_fields fields).localAdditions base P, covers.localAdditions base P,
    Reads.agrees_of_fields _ fields⟩

/-- 検査器の表が静的な完成表と七射影で等しければ、同じ静的な欄に応答を与えたどの完成表についても、全定義域の一覧で
三前提が成り立つ。 -/
theorem static_premises {base P : Program} {B : Builtins} (S : StaticAssumed) (rows : Table.Rows)
    {Q : Program} (T : StandardModel.DataTable Q) {A : StandardModel.AssumedTable}
    (static : StaticAssumed.of A = (completeStatic S rows).2)
    (fields : B.TypingFieldsEq (staticBuiltins S rows T)) :
    (Reads.complete (completeStatic S rows).1 A).LocalAdditions base P B ∧
      (Reads.complete (completeStatic S rows).1 A).LocalAdditions base P
        (StandardModel.complete (completeStatic S rows).1 T A) ∧
      (Reads.complete (completeStatic S rows).1 A).Agrees B
        (StandardModel.complete (completeStatic S rows).1 T A) :=
  fields_premises _ T A (complete_fields_of_static S rows T static fields)

/-- 七射影の全域の等式から、全定義域の一覧の三前提を通して、追加した宣言の義務を完成表へ移す。 -/
theorem additions_of_fields {base P : Program} {B : Builtins} (L : StandardModel.NameLists)
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable)
    (fields : B.TypingFieldsEq (StandardModel.complete L T A)) (h : Program.Additions base P B) :
    Program.Additions base P (StandardModel.complete L T A) :=
  let premises := fields_premises (base := base) (P := P) L T A fields
  additions_complete L T A premises.1 premises.2.1 premises.2.2 h

open Surface in
/-- 結合先での宣言の実現と検査器での型付けを使い、全域で七射影が一致する完成表の下で同じ核を検査する。 -/
theorem linked_of_fields {p : Benitoite.Release.Refinement.Surface.Program} {q : Check.Input} {externals}
    {L : StandardModel.NameLists}
    (wf : L.WF)
    (T : StandardModel.DataTable (linkProgram (StandardModel.program externals) q.opPrim p))
    (A : StandardModel.AssumedTable)
    (fields : q.B.TypingFieldsEq (StandardModel.complete L T A))
    (formed : p.WellFormed) (checked : CheckTables.CheckedUnder p q) :
    let base := StandardModel.program externals
    let P := linkProgram base q.opPrim p
    q.D.Realizes P → StandardModel.Includes externals P → Builtins.ValueAssumptions P q.B →
    P.WellFormed ∧ P.WellTyped (StandardModel.complete L T A) ∧ P.EffectsOk (StandardModel.complete L T A) := by
  intro base P realizes includes values
  have added := additions_of_fields L T A fields (link_additions base formed checked realizes values)
  exact ⟨StandardModel.included_wellFormed includes realizes.externalWF added,
    StandardModel.included_typed wf T includes (StandardModel.complete_agree L T A) realizes.externalWF added,
    StandardModel.included_effectsOk includes added⟩

/-! ### 全域の等式が要求する合成済みの行 -/

/-- 名前の一覧が整形式なら、完成表と七射影で等しい表は、合成表の全ての行を同じ署名で持つ。 -/
theorem fields_composed {B : Builtins} {L : StandardModel.NameLists} (wf : L.WF) {P : Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable)
    (fields : B.TypingFieldsEq (StandardModel.complete L T A)) (row : StandardModel.Primitive) :
    B.sig row.name = some (row.signatureWith T.sat) := by
  have member : row.name ∈ L.composed := wf.composedAll row.name (by
    change ((StandardModel.primitive row.name).map StandardModel.Primitive.signature).isSome = true
    rw [StandardModel.primitive_lookup row]
    rfl)
  rw [fields.sig]
  change (if row.name ∈ L.composed then T.base.sig row.name
    else if row.name ∈ L.assumed then A.sig row.name else none) = _
  rw [ite_eq_left member]
  change (StandardModel.primitive row.name).map (StandardModel.Primitive.signatureWith T.sat) = _
  rw [StandardModel.primitive_lookup row]
  rfl

/-- 合成表の行を一つでも欠く表は、整形式の名前の一覧で作ったどの完成表とも七射影で等しくない。 -/
theorem not_fields_of_missing {B : Builtins} {L : StandardModel.NameLists} (wf : L.WF) {P : Program}
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) (row : StandardModel.Primitive)
    (missing : B.sig row.name = none) : ¬ B.TypingFieldsEq (StandardModel.complete L T A) := by
  intro fields
  rw [fields_composed wf T A fields row] at missing
  cases missing

/-- 静的な署名の検査と内部行の形成は、応答を与える前の同じ完成表で行う。 -/
structure CatalogFormation {P : Program} (S : StaticAssumed) (rows : Table.Rows)
    (T : StandardModel.DataTable P) : Prop where
  catalog : S.Catalog
  valid : rows.Valid P
  signatureScopes : ∀ b s, (staticBuiltins S rows T).sig b = some s → s.Scoped P
  assumed : ∀ b ∈ StandardModel.nameLists.assumed, ∀ s, (staticBuiltins S rows T).sig b = some s →
    AssumedRowShape (staticBuiltins S rows T) b s ∧
      StandardModel.AdmitsSatWith (Benitoite.Release.dataSummaries
        (T.declarations.map StandardKeyTyping.DataDecl.summaryInput)) s

private theorem internal_admits_form (S : Benitoite.Release.SummaryTable) (row : Surface.PredicateProjection.Row) :
    StandardModel.AdmitsSatWith S row.signature := by
  intro C ts
  rw [Table.row_admits_length]
  constructor
  · intro len
    refine ⟨by simpa only [List.length_map] using len, ?_⟩
    intro i a p _ found
    cases row with
    | scalar entry => cases found
    | projected projection =>
      have member := List.mem_of_getElem? found
      simp only [Surface.PredicateProjection.Row.signature, Surface.PredicateProjection.Projection.signature,
        List.map_replicate, TypeCtx.valueParam, List.mem_replicate] at member
      obtain ⟨_, rfl⟩ := member
      exact ModelConstraints.sat_unconstrained _ _ _
  · intro h
    simpa only [List.length_map] using h.1

/-- 仮定側の実行応答と静的な形成を合わせ、完成表の信頼条件を名前ごとに供給する。 -/
theorem catalogCompletion {P : Program} (S : StaticAssumed) (rows : Table.Rows) (T : StandardModel.DataTable P)
    (formed : CatalogFormation S rows T) (program : P.WellFormed)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff →
      List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses)
    (responses : CompletedResponseContract P
      (StandardModel.complete (completeStatic S rows).1 T (assumeFromCatalog S rows delta reply)) reply) :
    StandardModel.Completion (completeStatic S rows).1 T (assumeFromCatalog S rows delta reply) := by
  let L := (completeStatic S rows).1
  let A := assumeFromCatalog S rows delta reply
  let B := StandardModel.complete L T A
  let summaries := Benitoite.Release.dataSummaries (T.declarations.map StandardKeyTyping.DataDecl.summaryInput)
  have wf := completeStatic_wf S formed.valid.2
  have fields : (staticBuiltins S rows T).TypingFieldsEq B := completeStatic_fields S rows T rfl
  have signatureScope {b s} (found : B.sig b = some s) : s.Scoped P := formed.signatureScopes b s (fields.sig.symm ▸ found)
  have domain {b} (selected : (A.sig b).isSome) : b ∈ L.assumed := by
    apply names_assumed.mpr
    change ((match Table.lookup rows b with | some r => some r.signature | none => S.sig b)).isSome at selected
    cases key : Table.lookup rows b with
    | none =>
      rw [key] at selected
      exact .inl (formed.catalog.domain b selected)
    | some row => exact .inr (List.mem_map_of_mem (f := Prod.fst) (ScopeSignatures.lookup_mem key))
  have assumeSig {b s} (found : A.sig b = some s) : B.sig b = some s := by
    have member := domain (Option.isSome_iff_exists.mpr ⟨s, found⟩)
    have notComposed : b ∉ L.composed := fun h => wf.disjoint b h member
    change (if b ∈ L.composed then T.base.sig b else if b ∈ L.assumed then A.sig b else none) = some s
    rw [ite_eq_right notComposed, ite_eq_left member]
    exact found
  have original {b s} (member : b ∈ StandardModel.nameLists.assumed) (found : B.sig b = some s) :
      AssumedRowShape B b s ∧ StandardModel.AdmitsSatWith summaries s := by
    obtain ⟨shape, admits⟩ := formed.assumed b member s (fields.sig.symm ▸ found)
    exact ⟨shape.of_fields fields.effects rfl fields.kinds, admits⟩
  have classify {b s} (member : b ∈ L.assumed) (found : B.sig b = some s) :
      (b ∈ StandardModel.nameLists.assumed ∧ AssumedRowShape B b s ∧ StandardModel.AdmitsSatWith summaries s) ∨
      ∃ row, Table.lookup rows b = some row ∧ s = row.signature := by
    rcases names_assumed.mp member with originalName | generated
    · exact .inl ⟨originalName, original originalName found⟩
    · cases key : Table.lookup rows b with
      | none => exact (lookup_none_not_mem key generated).elim
      | some row =>
        have same : A.sig b = some row.signature := by
          change (match Table.lookup rows b with | some r => some r.signature | none => S.sig b) = _
          rw [key]
        exact .inr ⟨row, rfl, Option.some.inj (found.symm.trans (assumeSig same))⟩
  have forms {b s} (member : b ∈ L.assumed) (found : B.sig b = some s) :
      StandardModel.AdmitsSatWith summaries s := by
    rcases classify member found with ⟨_, _, h⟩ | ⟨row, _, rfl⟩
    · exact h
    · exact internal_admits_form _ row
  have kindCases {b s} (member : b ∈ L.assumed) (found : B.sig b = some s) :
      s.kind = .pure ∨ s.kind = .io ∨ s.kind = .exit ∨
        s.kind = .resourceClose ∨ s.kind = .resourceRequest := by
    rcases classify member found with ⟨_, h, _⟩ | ⟨row, _, rfl⟩
    · exact h.kinds
    · cases row <;> exact .inl rfl
  have ioKey {b s} (member : b ∈ L.assumed) (found : B.sig b = some s)
      (kind : s.kind = .io ∨ s.kind = .exit) :
      b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames := by
    rcases classify member found with ⟨name, shape, _⟩ | ⟨row, _, rfl⟩
    · have names : b ∈ StandardModel.deltaNames ∨ b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames := by
        simpa only [StandardModel.nameLists, StandardModel.NameLists.assumed, List.mem_append, or_assoc] using name
      rcases names with deltaName | io
      · simp [shape.deltaKind deltaName] at kind
      · exact io
    · cases row <;> cases kind <;> contradiction
  have io {b} (member : b ∈ L.assumed) ts es ws out obs :
      B.ioResponse b ts es ws out obs ↔
        (b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames) ∧
        ∃ after, reply.ioResponse b ts es ws ResourceState.empty out obs after := by
    have notComposed : b ∉ L.composed := fun hc => wf.disjoint b hc member
    change (if b ∈ L.composed then T.base.ioResponse b else A.ioResponse b) ts es ws out obs ↔ _
    rw [ite_eq_right notComposed]
    rfl
  have generatedDelta {b row} (key : Table.lookup rows b = some row) :
      B.delta b = row.delta := by
    have separate := formed.valid.2 b row (ScopeSignatures.lookup_mem key)
    funext ts es rs vs
    change (if b ∈ L.composed then T.base.delta b else A.delta b) ts es rs vs = _
    have notComposed : b ∉ L.composed := separate.1
    rw [ite_eq_right notComposed]
    change (match Table.lookup rows b with | some r => r.delta ts es rs vs | none => delta b ts es rs vs) = _
    rw [key]
  have answered {Ψ b sg ts es rs ws a e} (member : b ∈ L.assumed) (found : B.sig b = some sg)
      (kind : sg.kind = .pure) (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) :
      ∃ out, B.delta b ts es rs ws = some out ∧ (∀ n, out ≠ .exit n) ∧
        Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ out.RangesPreserved ws := by
    rcases classify member found with ⟨known, shape, _⟩ | ⟨row, key, rfl⟩
    · have classes : b ∈ StandardModel.deltaNames ∨ b ∈ StandardModel.ioNames ∨ b ∈ StandardModel.stateNames := by
        simpa only [StandardModel.nameLists, StandardModel.NameLists.assumed, List.mem_append, or_assoc] using known
      have pureName : b ∈ StandardModel.deltaNames := by
        rcases classes with pureName | ioName
        · exact pureName
        · have checked := shape.ioKind ioName
          cases res : ResourceOperation.lookup b with
          | none => rw [res] at checked; simp [kind] at checked
          | some op =>
            rw [res] at checked
            have bad := checked.1
            cases op with
            | io op =>
              have impossible : sg.kind = .io := by cases op <;> exact bad
              rw [kind] at impossible
              cases impossible
            | call fn =>
              cases fn with
              | close _ =>
                have impossible : sg.kind = .resourceClose := bad
                rw [kind] at impossible
                cases impossible
              | request =>
                have impossible : sg.kind = .resourceRequest := bad
                rw [kind] at impossible
                cases impossible
      obtain ⟨out, answer, noExit, typed, adequate⟩ :=
        responses.delta_typed Ψ b sg ts es rs ws a e pureName found kind args
      exact ⟨out, answer, noExit, typed, adequate,
        responses.delta_ranges Ψ b sg ts es rs ws a e out pureName found kind args answer⟩
    · have valid := formed.valid.1 b row (ScopeSignatures.lookup_mem key)
      have result : ∃ out, row.delta ts es rs ws = some out ∧ Outcome.Typed P B Ψ out a ∧
          AdequateResult ws out ∧ ∀ n, out ≠ .exit n := by
        cases row with
        | scalar entry => exact Surface.PredicateRows.response entry valid args
        | projected projection => exact Surface.PredicateProjection.response projection valid program T.valid args
      obtain ⟨out, answer, typed, adequate, noExit⟩ := result
      have ranges : out.RangesPreserved ws := by
        intro v _ same
        subst out
        cases row with
        | scalar entry =>
          change entry.delta ts es rs ws = some (.val v) at answer
          unfold Surface.PredicateRows.Entry.delta at answer
          split at answer
          · cases answer; trivial
          · cases answer
        | projected projection =>
          change projection.delta ts es rs ws = some (.val v) at answer
          unfold Surface.PredicateProjection.Projection.delta at answer
          split at answer
          · cases answer; trivial
          · cases answer
      exact ⟨out, by rw [generatedDelta key]; exact answer, noExit, typed, adequate, ranges⟩
  have ioValid {Ψ b sg ts es rs ws a e out obs} (member : b ∈ L.assumed) (found : B.sig b = some sg)
      (args : BuiltinArgs P B Ψ b sg ts es rs ws a e) (answer : B.ioResponse b ts es ws out obs) :
      ((sg.kind = .io ∧ ∀ n, out ≠ .exit n) ∨ (sg.kind = .exit ∧ ∀ v, out ≠ .val v)) ∧
        Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧ out.RangesPreserved ws ∧
        Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs := by
    obtain ⟨name, after, output⟩ := (io member ts es ws out obs).mp answer
    have valid := responses.io_valid Ψ b sg ts es rs ws a e ResourceState.empty out obs after name found args
      (ResourceWF.empty P B) output
    exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2.1⟩
  refine ⟨fun _ => domain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b s found name
    cases key : Table.lookup rows b with
    | some row =>
      have eq : row.signature = s := Option.some.inj (by
        simpa only [A, assumeFromCatalog, completeStatic, StaticAssumed.withResponses, StaticAssumed.overlay, key] using found)
      subst s
      cases row <;> rfl
    | none =>
      change b ∈ StandardModel.deltaNames ++ rows.map Prod.fst at name
      rcases List.mem_append.mp name with standard | generated
      · have assumed : b ∈ StandardModel.nameLists.assumed :=
          List.mem_append_left _ (List.mem_append_left _ standard)
        exact (original assumed (assumeSig found)).1.deltaKind standard
      · exact (lookup_none_not_mem key generated).elim
  · intro b s found name
    have included : b ∈ StandardModel.nameLists.assumed := by
      rcases name with io | state
      · exact List.mem_append_left _ (List.mem_append_right _ io)
      · exact List.mem_append_right _ state
    exact (original included (assumeSig found)).1.ioKind name
  · constructor
    · intro b sg C Γ Δ ts ξ member found _ _ _ allowed
      have form := forms member found
      exact (form _ _).mpr (ModelConstraints.admits_rename summaries _ _ _ ξ ((form _ _).mp allowed))
    · intro b sg Ψ Q C Γ Δ Ξ ν ts member found _ _ allowed
      have form := forms member found
      exact (form _ _).mpr (ModelConstraints.admits_values summaries _ _ _ ν ((form _ _).mp allowed))
    · intro b sg C C' Γ Δ ts ρ member found ren _ _ allowed
      have form := forms member found
      exact (form _ _).mpr (ModelConstraints.admits_renameTypes ren ((form _ _).mp allowed))
    · intro b sg C0 C1 ts ts' es' member found allowed wf images count
      have form := forms member found
      exact (form _ _).mpr (ModelConstraints.admits_subst (es := es') ((form _ _).mp allowed) wf images count)
    · intro Ψ b sg ts es rs ws a e member found kind args
      obtain ⟨out, answer, noExit, typed, adequate, _⟩ := answered member found kind args
      exact ⟨out, answer, noExit, typed, adequate⟩
    · intro Ψ b sg ts es rs ws a e out obs member found _ args answer
      have valid := ioValid member found args answer
      exact ⟨valid.2.1, valid.2.2.1⟩
    · intro Ψ b sg ts es rs ws a e out obs member found args answer
      exact (ioValid member found args answer).1
    · intro Ψ b sg ts es rs ws a e member found kind args
      have name := ioKey member found kind
      obtain ⟨out, obs, after, answer⟩ := responses.io_exists Ψ b sg ts es rs ws a e
        ResourceState.empty name found kind args (ResourceWF.empty P B)
      exact ⟨out, obs, (io member ts es ws out obs).mpr ⟨name, after, answer⟩⟩
    · intro b sg _ found
      exact signatureScope found
    · intro b sg C ts member found allowed
      have constraints := (forms member found _ _).mp allowed
      refine ⟨by simpa only [Ty.normTys_eq_map, List.length_map] using constraints.1, ?_⟩
      intro i t parameter ty param
      have norm : (Ty.normTys ts)[i]? = some t.norm := by simp [Ty.normTys_eq_map, ty]
      exact constraints.2 i t.norm parameter norm param
    · intro b sg member found path
      rcases kindCases member found with h | h | h | h | h <;> rw [path] at h <;> cases h
    · intro b sg member found kind
      have names := ioKey member found kind
      have originalName : b ∈ StandardModel.nameLists.assumed := by
        rcases names with io | state
        · exact List.mem_append_left _ (List.mem_append_right _ io)
        · exact List.mem_append_right _ state
      exact (original originalName found).1.ioShape kind
    · intro b sg l member found operation
      rcases classify member found with ⟨_, shape, _⟩ | ⟨row, _, rfl⟩
      · rcases shape.opOwner l operation with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · cases row <;> cases operation
    · intro b sg member found _
      rcases classify member found with ⟨_, shape, _⟩ | ⟨row, _, rfl⟩
      · exact shape.store
      · cases row <;> trivial
    · intro b sg C ts member found hp hi he _ hc hr _
      rcases kindCases member found with h | h | h | h | h <;> first
        | exact (hp h).elim | exact (hi h).elim | exact (he h).elim
        | exact (hc h).elim | exact (hr h).elim
    · intro Ψ b sg ts es rs ws a e out obs member found _ args answer
      exact (ioValid member found args answer).2.2.2.2
    · intro Ψ b sg ts es rs ws a e v member found kind args closed result
      obtain ⟨out, answer, _, _, _, ranges⟩ := answered member found kind args
      exact ranges v closed (Option.some.inj (answer.symm.trans result))
    · intro Ψ b sg ts es rs ws a e v obs member found _ args closed result
      exact (ioValid member found args result).2.2.2.1 v closed rfl
  · intro Ψ v o name typed isResource
    have notTarget : ∀ o, B.isResource o = true → B.valKind o = none := by
      intro n resource
      rcases StandardModel.complete_resource_cover L T A resource with h | h
      · change (n == "File.Handle") = true at h
        rw [beq_iff_eq.mp h]
        rfl
      · change n ∈ StandardModel.resourceNames at h
        simp only [StandardModel.resourceNames, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨none, .inl (ResourceRelease.typed_response notTarget typed isResource none)⟩
  · exact formed.catalog.resources
  · exact formed.catalog.kinds
  · intro b sg found
    have member := domain (Option.isSome_iff_exists.mpr ⟨sg, found⟩)
    rcases classify member (assumeSig found) with ⟨_, shape, _⟩ | ⟨row, _, rfl⟩
    · exact shape.stateFree
    · cases row <;> intro h <;> cases h
  · intro Ψ v o r _ _ impossible
    exact impossible.elim

open Surface.PredicateSimulation in
/-- カタログで完成した表の純粋な応答。追加した判定行の応答は、その行の実装を使う。 -/
theorem catalog_pure_response {P : Program} (S : StaticAssumed) (rows : Table.Rows)
    (T : StandardModel.DataTable P) (fresh : rows.Fresh)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff →
      List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let L := (completeStatic S rows).1
    let A := assumeFromCatalog S rows delta reply
    let B := StandardModel.complete L T A
    StandardModel.Completion L T A → CompletedSimulationResponseContract P B reply →
    StandardModel.RowEnv P B → B.CoreAssumptions P →
    ∀ {Ψ source keys b s ts es rs xs ys a e}, B.sig b = some s → s.kind = .pure →
      BuiltinArgs P B Ψ b s ts es rs ys a e → Values source rows xs ys → ValuesAvoid keys xs →
      OptionalOutcomeRel source rows (B.delta b ts es rs xs) (B.delta b ts es rs ys) ∧
      OptionalOutcomeAvoid keys (B.delta b ts es rs xs) := by
  intro L A B completion responses env core Ψ source keys b s ts es rs xs ys a e found kind typed related avoid
  letI : StandardModel.RowEnv P B := env
  refine complete_pure_response T completion ?_ responses core found kind typed related avoid
  intro name selected assumed
  change name ∈ StandardModel.deltaNames ++ rows.map Prod.fst at selected
  have present := (List.mem_append.mp selected).resolve_left assumed
  cases key : Table.lookup rows name with
  | none => exact (lookup_none_not_mem key present).elim
  | some row =>
    have separate := fresh name row (ScopeSignatures.lookup_mem key)
    have notComposed : name ∉ L.composed := separate.1
    refine ⟨row, ?_⟩
    funext ts es rs ws
    change (if name ∈ L.composed then T.base.delta name else A.delta name) ts es rs ws = _
    rw [ite_eq_right notComposed]
    change (match Table.lookup rows name with
      | some found => found.delta ts es rs ws
      | none => delta name ts es rs ws) = _
    rw [key]

/-- 内部行のない鍵については、解決前後の完成表は同じ署名と純粋な応答を読む。 -/
theorem catalog_without_row {P : Program} (S : StaticAssumed) (rows : Table.Rows)
    (T : StandardModel.DataTable P)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff →
      List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) {name} (absent : Table.lookup rows name = none) :
    let B := StandardModel.complete (completeStatic S []).1 T (assumeFromCatalog S [] delta reply)
    let D := StandardModel.complete (completeStatic S rows).1 T (assumeFromCatalog S rows delta reply)
    B.sig name = D.sig name ∧ B.delta name = D.delta name := by
  intro B D
  have selectRows : name ∈ (Table.names rows).assumed ↔ name ∈ StandardModel.nameLists.assumed := by
    rw [names_assumed]
    simp [lookup_none_not_mem absent]
  have selectEmpty : name ∈ (Table.names []).assumed ↔ name ∈ StandardModel.nameLists.assumed := by
    simp [names_assumed]
  constructor
  · change (if name ∈ StandardModel.nameLists.composed then T.base.sig name
      else if name ∈ (Table.names []).assumed then S.sig name else none) =
      (if name ∈ StandardModel.nameLists.composed then T.base.sig name
        else if name ∈ (Table.names rows).assumed then _ else none)
    simp only [selectRows, selectEmpty, assumeFromCatalog, StaticAssumed.withResponses, completeStatic,
      StaticAssumed.overlay, absent]
  · funext ts es rs ws
    change (if name ∈ StandardModel.nameLists.composed then T.base.delta name else delta name) ts es rs ws =
      (if name ∈ StandardModel.nameLists.composed then T.base.delta name else _) ts es rs ws
    by_cases composed : name ∈ StandardModel.nameLists.composed
    · simp only [ite_eq_left composed]
    · simp only [ite_eq_right composed, assumeFromCatalog, StaticAssumed.withResponses, absent]

/-- 標準の仮定側の純粋な名前では、完成表は生成した内部行や合成側の δ を選ばない。 -/
theorem catalog_delta {P : Program} (S : StaticAssumed) {rows : Table.Rows}
    (T : StandardModel.DataTable P) (fresh : rows.Fresh)
    (delta : PrimName → List Benitoite.Release.Refinement.Ty → List Benitoite.Release.Refinement.Eff →
      List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) {name} (member : name ∈ StandardModel.deltaNames) :
    (StandardModel.complete (completeStatic S rows).1 T (assumeFromCatalog S rows delta reply)).delta name =
      delta name := by
  have absent : Table.lookup rows name = none := by
    cases found : Table.lookup rows name with
    | none => rfl
    | some row => exact ((fresh name row (ScopeSignatures.lookup_mem found)).2.2.2.2 member).elim
  rw [← (catalog_without_row S rows T delta reply absent).2]
  have assumed : name ∈ StandardModel.nameLists.assumed :=
    List.mem_append_left _ (List.mem_append_left _ member)
  have separate := fun h => StandardModel.nameLists_wf.disjoint name h assumed
  change (if name ∈ StandardModel.nameLists.composed then T.base.delta name else delta name) = delta name
  exact ite_eq_right separate

/-- 完成表の資源の不透明型は範囲の種類を持たない。 -/
theorem complete_plain_resource {P : Program} (L : StandardModel.NameLists)
    (T : StandardModel.DataTable P) (A : StandardModel.AssumedTable) (kind : ResourceKind) :
    (StandardModel.complete L T A).valKind kind.opaqueName = none := by
  cases kind <;> rfl

end

end Benitoite.Exchange.CompletionAgreement
