import Benitoite.Release.Refinement.FieldFacts
import Benitoite.Release.Refinement.MeasureContracts
import Benitoite.Release.Refinement.RefinementObservation

/-! # リストの要素の観測と関係の閉じた導出 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem filterTarget_some_of_not_target {o : Observation}
    (h : ∀ k, o.sort ≠ .target k) :
    Observation.filterTarget (some o) = some o := by
  cases o with
  | targetValue bs t =>
      exfalso
      exact h t.kind (by simp [Observation.sort])
  | _ => rfl

private theorem eval_listAt_eq {xs : List (Option Observation)} {i : Int} {o : Observation}
    (hi : 0 ≤ i ∧ i < (xs.length : Int))
    (hlook : xs[i.toNat]? = some (some o))
    (hnt : ∀ k, o.sort ≠ .target k) :
    LogicBuiltin.eval .listAt [some (.listValue xs), some (.integer i)] = some o := by
  simp only [LogicBuiltin.eval, if_pos hi]
  rw [hlook]
  simp [Option.join, filterTarget_some_of_not_target hnt]

private theorem symArgs_listAt (s : «Sort») (data : Option (DataName × ErasedTyList))
    (ι : SymbolModel) (η : ObservationEnvModel) (sx si : Option Term) :
    symArgs ι η (listAtSig s data).arguments [sx, si] =
      [Option.bind sx (fun t => Observation.alignTo (some .list) (t.interpret ι η)),
       Option.bind si (fun t => Observation.alignTo (some .integer) (t.interpret ι η))] := by
  cases sx <;> cases si <;> simp [listAtSig, symArgs, SortSlot.viewSort]

private theorem listIndexTerm_observe_interpret (slots : List (Option Term))
    (idx : ListIndex) (pos : Nat)
    (hpos : match idx with
      | .front i => i = pos
      | .back k => k = slots.length - pos)
    (hposLt : pos < slots.length) :
    let it := listIndexTerm (.listValue slots) idx
    it.observe (fun _ => none) = some (.integer (Int.ofNat pos)) ∧
    (∀ ι : SymbolModel,
      it.interpret ι (fun _ => none) = some (.integer (Int.ofNat pos))) := by
  cases idx with
  | front i =>
    simp only at hpos
    subst hpos
    constructor
    · simp [listIndexTerm, Term.observe]
    · intro ι
      simp [listIndexTerm, Term.interpret]
  | back k =>
    simp only at hpos
    have hcast : ((slots.length : Nat) : Int) + -((k : Nat) : Int) = ((pos : Nat) : Int) := by
      have hkNat : k + pos = slots.length := by omega
      have hk' : ((k : Nat) : Int) + ((pos : Nat) : Int) = ((slots.length : Nat) : Int) := by
        exact_mod_cast hkNat
      omega
    constructor
    · simp [listIndexTerm, Term.observe, Observation.measure, Observation.sort,
        observeSlots_length]
      simpa using hcast
    · intro ι
      simp [listIndexTerm, Term.interpret, Observation.measure, Observation.sort,
        interpretSlots_length, Observation.integerD]
      simpa using hcast

private theorem listAtTerm_observe_interpret {slots : List (Option Term)} {tw : Term}
    {s : «Sort»} (data : Option (DataName × ErasedTyList)) {idx : ListIndex} {pos : Nat} {o : Observation}
    (hslot : slots[pos]? = some (some tw))
    (hpos : match idx with
      | .front i => i = pos
      | .back k => k = slots.length - pos)
    (hobs : tw.observe (fun _ => none) = some o)
    (hint : ∀ ι : SymbolModel, tw.interpret ι (fun _ => none) = some o)
    (hos : o.sort = s) (hnt : ∀ k, o.sort ≠ .target k) :
    (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data).observe
        (fun _ => none) = some o ∧
    (∀ ι : SymbolModel,
      (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data).interpret
        ι (fun _ => none) = some o) := by
  have hposLt : pos < slots.length := (List.getElem?_eq_some_iff.mp hslot).1
  have hidx := listIndexTerm_observe_interpret slots idx pos hpos hposLt
  have hidxObs : (listIndexTerm (.listValue slots) idx).observe (fun _ => none) =
      some (.integer (Int.ofNat pos)) := hidx.1
  have hidxInt : ∀ ι : SymbolModel,
      (listIndexTerm (.listValue slots) idx).interpret ι (fun _ => none) =
        some (.integer (Int.ofNat pos)) := hidx.2
  refine ⟨?_, ?_⟩
  · have hobsLen : (observeSlots (fun _ => none) slots).length = slots.length := by
      simpa using observeSlots_length (fun _ => none) slots
    have hlook : (observeSlots (fun _ => none) slots)[pos]? = some (some o) := by
      rw [observeSlots_lookup (η := fun _ => none) (xs := slots) (i := pos), hslot]
      simp [hobs]
    have hi : 0 ≤ (Int.ofNat pos) ∧
        (Int.ofNat pos) < ((observeSlots (fun _ => none) slots).length : Int) := by
      constructor
      · exact Int.ofNat_nonneg pos
      · rw [hobsLen]
        simpa using (show (pos : Int) < (slots.length : Int) from by exact_mod_cast hposLt)
    have heval := eval_listAt_eq (xs := observeSlots (fun _ => none) slots)
      (i := Int.ofNat pos) (o := o) hi hlook hnt
    have hdecList : decide ((Observation.listValue
        (observeSlots (fun _ => none) slots)).sort = .list) = true := rfl
    have hdecInt : decide ((Observation.integer (Int.ofNat pos)).sort = .integer) = true := rfl
    simp only [listAtTerm, Term.observe_app, observeApp, listAtSig, observeAppArgs,
      SortSlot.viewSort, List.head?_cons, List.tail_cons, Term.observe, hidxObs,
      hdecList, hdecInt, ↓reduceIte, Option.bind_some, Option.map_some, Bind.bind, Option.bind]
    rw [heval]
    simp [hos]
  · intro ι
    have hintLen : (interpretSlots ι (fun _ => none) slots).length = slots.length := by
      simpa using interpretSlots_length (fun _ => none) slots
    have hlook : (interpretSlots ι (fun _ => none) slots)[pos]? = some (some o) := by
      rw [interpretSlots_lookup (η := fun _ => none) (xs := slots) (i := pos), hslot]
      simp [hint ι]
    have hi : 0 ≤ (Int.ofNat pos) ∧
        (Int.ofNat pos) < ((interpretSlots ι (fun _ => none) slots).length : Int) := by
      constructor
      · exact Int.ofNat_nonneg pos
      · rw [hintLen]
        simpa using (show (pos : Int) < (slots.length : Int) from by exact_mod_cast hposLt)
    have heval := LogicBuiltin.evalListAt_of_eval (eval_listAt_eq (xs := interpretSlots ι (fun _ => none) slots)
      (i := Int.ofNat pos) (o := o) hi hlook hnt)
    have hraw : (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data).interpret
        ι (fun _ => none) =
        Observation.alignTo (some s) (LogicBuiltin.evalListAt
          (symArgs ι (fun _ => none) (listAtSig s data).arguments
            [some (.listValue slots), some (listIndexTerm (.listValue slots) idx)])) := by
      simp only [listAtTerm, Term.interpret, listAtSig, SortSlot.resolve, SymbolModel.applyRef]
    rw [hraw, symArgs_listAt]
    have hlist : Observation.alignTo (some .list)
        ((Term.listValue slots).interpret ι (fun _ => none)) =
        some (.listValue (interpretSlots ι (fun _ => none) slots)) := by
      simp [Term.interpret, Observation.alignTo, Observation.sort]
    have hintIdx : Observation.alignTo (some .integer)
        ((listIndexTerm (.listValue slots) idx).interpret ι (fun _ => none)) =
        some (.integer (Int.ofNat pos)) := by
      rw [hidxInt ι]
      simp [Observation.alignTo, Observation.sort]
    simp only [Option.bind_some, SymbolModel.applyRef, hlist, hintIdx]
    rw [heval]
    simp [Observation.alignTo, Observation.default, hos]

theorem noAppSlots_toTermSlots (vs : List Val) : noAppSlots (Val.toTermSlots vs) = true := by
  rw [Val.toTermSlots_eq_map]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, noAppSlots, noAppSlot, Bool.and_eq_true]
    constructor
    · cases hv : v.toTerm? with
      | none => rfl
      | some t => exact (Val.toTerm?_valueForm hv).noApp
    · exact ih

/-- リストの要素の観測が対応する位置の値と一致するとき、要素の関係を閉じた導出で結ぶ。 -/
theorem listAt_relation_entails {slots : List (Option Term)} {tw : Term} {s : «Sort»}
    {cs : List ConName} (data : Option (DataName × ErasedTyList)) {idx : ListIndex} {pos : Nat} {o : Observation}
    {w : Val} (hwit : w.toTerm? = some tw)
    (hslot : slots[pos]? = some (some tw))
    (hpos : match idx with
      | .front i => i = pos
      | .back k => k = slots.length - pos)
    (htw : tw.HasSort [] s)
    (hobs : tw.observe (fun _ => none) = some o)
    (hint : ∀ ι : SymbolModel, tw.interpret ι (fun _ => none) = some o)
    (hos : o.sort = s) (hnt : ∀ k, o.sort ≠ .target k)
    (htwNoApp : tw.noApp = true) (hslotNoApp : noAppSlots slots = true)
    (hvalid : FieldRelation.Valid s cs none)
    (sorted : (fieldRelation s cs none tw
      (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data)).Sorted [] none) :
    Entails [] .empty [] []
      (fieldRelation s cs none tw
        (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data)) := by
  have hsem := listAtTerm_observe_interpret data hslot hpos hobs hint hos hnt
  have hsorts := fieldRelation_sorted hvalid sorted
  have hna : tw.References [] := htw.1
  have hnb : (listAtTerm s (.listValue slots)
      (listIndexTerm (.listValue slots) idx) data).References [] := hsorts.2.1
  have hcleanTw : BuiltinSchema.cleanModel tw = true :=
    BuiltinSchema.cleanModel_of_noApp htwNoApp
  have hIdxNoApp : (listIndexTerm (.listValue slots) idx).noApp = true := by
    cases idx with
    | front i => simp [listIndexTerm, Term.noApp]
    | back k => simp [listIndexTerm, Term.noApp, hslotNoApp]
  have hArgsNoApp : noAppSlots
      [some (.listValue slots), some (listIndexTerm (.listValue slots) idx)] = true := by
    simp [noAppSlots, noAppSlot, Term.noApp, hslotNoApp, hIdxNoApp]
  have hcleanB : BuiltinSchema.cleanModel
      (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data) = true := by
    unfold listAtTerm
    exact BuiltinSchema.cleanModel_app (s := s) (by simp [listAtSig]) hArgsNoApp
  have hdataT : dataSeeG SymbolModel.empty (fun _ => none) tw = normalizeData (some o) := by
    rw [dataSeeG_toTerm?_eq hwit]
    simp [hobs]
  have hdataB : dataSeeG SymbolModel.empty (fun _ => none)
      (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data) =
      normalizeData (some o) := by
    have h := hsem.2 SymbolModel.empty
    simp only [dataSeeG, dataViewG, dataSeeView, listAtTerm]
    change normalizeData (Term.interpret SymbolModel.empty (fun _ => none)
      (listAtTerm s (.listValue slots) (listIndexTerm (.listValue slots) idx) data)) =
      normalizeData (some o)
    rw [h]
  exact fieldRelation_entails (Term.references_wf hna) (Term.references_wf hnb)
    hcleanTw hcleanB hobs hsem.1 (fun _ => hint _) (fun ι => hsem.2 ι) hos sorted
    (fun _ _ => ⟨hcleanTw, hcleanB, hdataT.trans hdataB.symm⟩)

end
end Benitoite.Release.Refinement
