import Benitoite.Release.Refinement.Surface.TypeSubstSafeSorts

/-!
# 型変数の位置の条件の下での代入の解釈の保存

型変数を残す sort の表と型変数の位置の構文の条件（`Surface/TypeSubstSafeSorts.lean`）の下で、型の代入が論理の項と
述語の解釈を保つことを示す。閉じた項と `measured`、篩を消した型と観測の型の型変数の対応も置く。
-/

namespace Benitoite.Release.Refinement

/-! ## 型変数の位置の条件の下での代入の解釈の保存

項と述語が型変数の位置の条件（`Term.TypeArgsSafe`・`Pred.TypeArgsSafe`）を満たし、環境が代入の前の表に、代入から
作った割当で合うなら、代入した項と述語を `ι` で読むことは、元の項と述語を代入から作った割当で読むことと同じである。
射影（`interpretPath`）、data の観測（`dataSeeView`）、全ての述語を含む。記号の適用の結果の読みと適用の値は、代入から
作った割当との間で条件なしに一致し（`SortSlot.resolve_substTypeAt`・`SymbolSig.resolvedTypeArgs_substTypeAt`）、引数の
見方の違いは型変数の位置の条件で埋める（`Term.alignTo_substTypeAt_of_slotIn_tvar`）。 -/

/-- 記号の適用の値は、代入した署名を `ι` で読むことと、元の署名を代入から作った割当で読むことで同じである。 -/
theorem SymbolModel.applyRef_substTypeAt (ι : SymbolModel) (c : Nat) (ts : List ErasedTy) (g : SymbolRef)
    (sig : SymbolSig) (vs : List (Option Observation)) :
    ι.applyRef g (sig.substTypeAt c ts) vs = (ι.substTypeAt c ts).applyRef g sig vs := by
  cases g with
  | builtin b => simp only [SymbolModel.applyRef_builtin]
  | defined f => simp only [SymbolModel.applyRef, SymbolSig.resolvedTypeArgs_substTypeAt, SymbolModel.substTypeAt]
  | param i => simp only [SymbolModel.applyRef, SymbolSig.resolvedTypeArgs_substTypeAt, SymbolModel.substTypeAt]

section SafeSubst
variable {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel} {η : ObservationEnvModel}

mutual
  /-- 型変数の位置の条件を満たす項の代入の解釈。 -/
  theorem Term.interpret_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (t : Term)
      (hs : t.TypeArgsSafe S) :
      (t.mapSigs (SymbolSig.substTypeAt c ts)).interpret ι η = t.interpret (ι.substTypeAt c ts) η := by
    cases t
    case field r t =>
      simp only [Term.mapSigs, Term.interpret]
      exact interpretPath_substTypeAt_safe hη [r] t hs
    case app g sig xs =>
      simp only [Term.mapSigs, Term.interpret]
      have hr : (SymbolSig.substTypeAt c ts sig).result.resolve ι = sig.result.resolve (ι.substTypeAt c ts) :=
        SortSlot.resolve_substTypeAt ι c ts sig.result
      rw [symArgs_substTypeAt_safe hη (SymbolSig.substTypeAt c ts sig).arguments sig.arguments rfl xs hs.1 hs.2,
        SymbolModel.applyRef_substTypeAt, hr]
    case listValue xs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη xs hs]
    case setValue xs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη xs hs]
    case dataValue _ xs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη xs hs]
    case mapValue ks vs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη ks hs.1,
        interpretSlots_substTypeAt_safe hη vs hs.2]
    case measure _ a =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs]
    case add a b =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs.1,
        Term.interpret_substTypeAt_safe hη b hs.2]
    case neg a =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs]
    case scale _ a =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs]
    all_goals rfl
  termination_by structural t

  /-- 記号の適用の引数の観測（`ss` は代入した署名の位置の列）。 -/
  theorem symArgs_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (ss ss' : List SortSlot)
      (hss : ss = ss'.map (SortSlot.substTypeAt c ts)) (xs : List (Option Term)) (hT : Term.TVarArgsIn S ss' xs)
      (hs : Term.TypeArgsSafeSlots S xs) :
      symArgs ι η ss (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) = symArgs (ι.substTypeAt c ts) η ss' xs := by
    subst hss
    cases xs with
    | nil => simp [Term.mapSigsSlots, symArgs]
    | cons x xs =>
      cases ss' with
      | nil =>
        cases x with
        | none =>
          have ih := symArgs_substTypeAt_safe hη _ [] rfl xs trivial hs
          simp only [List.map_nil] at ih
          simp only [List.map_nil, Term.mapSigsSlots, symArgs, List.head?_nil, Option.bind_none, List.tail_nil, ih]
        | some t =>
          have ih := symArgs_substTypeAt_safe hη _ [] rfl xs trivial hs.2
          have h0 := Term.interpret_substTypeAt_safe hη t hs.1
          simp only [List.map_nil] at ih
          simp only [List.map_nil, Term.mapSigsSlots, symArgs, List.head?_nil, Option.bind_none, List.tail_nil, ih, h0]
      | cons σ σs =>
        cases x with
        | none =>
          cases σ with
          | tvar k => obtain ⟨⟨t, ht, _⟩, _⟩ := hT; cases ht
          | fixed s =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih]
            rfl
          | unobserved =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih]
            rfl
        | some t =>
          have h0 := Term.interpret_substTypeAt_safe hη t hs.1
          cases σ with
          | tvar k =>
            obtain ⟨⟨t', ht', hsl⟩, hrest⟩ := hT
            cases ht'
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hrest hs.2
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons,
              ih, h0]
            rw [Term.alignTo_substTypeAt_of_slotIn_tvar hsl hη]
            rfl
          | fixed s =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs.2
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons,
              ih, h0]
            rfl
          | unobserved =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs.2
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons,
              ih, h0]
            rfl
  termination_by structural xs

  theorem interpretSlots_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (xs : List (Option Term))
      (hs : Term.TypeArgsSafeSlots S xs) :
      interpretSlots ι η (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) = interpretSlots (ι.substTypeAt c ts) η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, interpretSlots]
        rw [interpretSlots_substTypeAt_safe hη xs hs]
      | some t =>
        simp only [Term.mapSigsSlots, interpretSlots]
        rw [Term.interpret_substTypeAt_safe hη t hs.1, interpretSlots_substTypeAt_safe hη xs hs.2]
  termination_by structural xs

  theorem interpretPath_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef) (t : Term)
      (hs : t.TypeArgsSafe S) :
      interpretPath ι η rs (t.mapSigs (SymbolSig.substTypeAt c ts)) = interpretPath (ι.substTypeAt c ts) η rs t := by
    cases t with
    | field r t =>
      simp only [Term.mapSigs, interpretPath]
      exact interpretPath_substTypeAt_safe hη (r :: rs) t hs
    | dataValue c' xs =>
      cases rs with
      | nil =>
        simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη xs hs]
      | cons r rs =>
        by_cases hc : c' = r.constructor
        · simp only [Term.mapSigs, interpretPath, hc, ↓reduceIte, interpretPathSlot_substTypeAt_safe hη (r :: rs) xs hs]
        · simp [Term.mapSigs, interpretPath, hc]
    | add a b =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs.1, Term.interpret_substTypeAt_safe hη b hs.2]
    | measure m a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs]
    | neg a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs]
    | scale k a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs]
    | listValue xs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη xs hs]
    | setValue xs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη xs hs]
    | mapValue ks vs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη ks hs.1,
        interpretSlots_substTypeAt_safe hη vs hs.2]
    | app g sig xs =>
      simp only [Term.mapSigs, interpretPath]
      have hr : (SymbolSig.substTypeAt c ts sig).result.resolve ι = sig.result.resolve (ι.substTypeAt c ts) :=
        SortSlot.resolve_substTypeAt ι c ts sig.result
      rw [symArgs_substTypeAt_safe hη (SymbolSig.substTypeAt c ts sig).arguments sig.arguments rfl xs hs.1 hs.2,
        SymbolModel.applyRef_substTypeAt, hr]
    | _ => rfl
  termination_by structural t

  theorem interpretPathSlot_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef)
      (xs : List (Option Term)) (hs : Term.TypeArgsSafeSlots S xs) (i : Nat) :
      interpretPathSlot ι η rs (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) i =
        interpretPathSlot (ι.substTypeAt c ts) η rs xs i := by
    cases xs with
    | nil => simp only [Term.mapSigsSlots, interpretPathSlot]
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => simp only [Term.mapSigsSlots, interpretPathSlot]
        | succ i =>
          simpa only [Term.mapSigsSlots, interpretPathSlot] using interpretPathSlot_substTypeAt_safe hη rs xs hs i
      | some a =>
        cases i with
        | zero =>
          simp only [Term.mapSigsSlots]
          cases rs with
          | nil =>
            simp only [interpretPathSlot]
            exact congrArg some (Term.interpret_substTypeAt_safe hη a hs.1)
          | cons r rs =>
            have hplain := Term.interpret_substTypeAt_safe hη a hs.1
            have hpath := interpretPath_substTypeAt_safe hη rs a hs.1
            cases ha : (a.mapSigs (SymbolSig.substTypeAt c ts)).interpret ι η with
            | none =>
              have ha2 : a.interpret (ι.substTypeAt c ts) η = none := hplain.symm.trans ha
              simp [interpretPathSlot, ha, ha2]
            | some y =>
              have ha2 : a.interpret (ι.substTypeAt c ts) η = some y := hplain.symm.trans ha
              by_cases hy : y.sort = r.result <;> simp [interpretPathSlot, ha, ha2, hy, hpath]
        | succ i =>
          simpa only [Term.mapSigsSlots, interpretPathSlot] using interpretPathSlot_substTypeAt_safe hη rs xs hs.2 i
  termination_by structural xs
end

mutual
  theorem dataSeeView_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef) (t : Term)
      (hs : t.TypeArgsSafe S) :
      dataSeeView ι η rs (t.mapSigs (SymbolSig.substTypeAt c ts)) = dataSeeView (ι.substTypeAt c ts) η rs t := by
    cases t with
    | field r t =>
      simp only [Term.mapSigs, dataSeeView]
      exact dataSeeView_substTypeAt_safe hη (r :: rs) t hs
    | dataValue c' xs =>
      cases rs with
      | nil =>
        simp only [Term.mapSigs, dataSeeView, dataViewSlots_substTypeAt_safe hη xs hs]
      | cons r rs =>
        by_cases hc : c' = r.constructor
        · simp only [Term.mapSigs, dataSeeView, hc, ↓reduceIte, dataViewSlot_substTypeAt_safe hη rs xs hs]
        · simp [Term.mapSigs, dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  theorem dataViewSlots_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (xs : List (Option Term))
      (hs : Term.TypeArgsSafeSlots S xs) :
      dataViewSlots ι η (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) = dataViewSlots (ι.substTypeAt c ts) η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, dataViewSlots]
        rw [dataViewSlots_substTypeAt_safe hη xs hs]
      | some t =>
        simp only [Term.mapSigsSlots, dataViewSlots]
        rw [dataSeeView_substTypeAt_safe hη [] t hs.1, Term.interpret_substTypeAt_safe hη t hs.1,
          dataViewSlots_substTypeAt_safe hη xs hs.2]
  termination_by structural xs

  theorem dataViewSlot_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef)
      (xs : List (Option Term)) (hs : Term.TypeArgsSafeSlots S xs) (i : Nat) :
      dataViewSlot ι η rs (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) i =
        dataViewSlot (ι.substTypeAt c ts) η rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => rfl
        | succ i => simpa only [Term.mapSigsSlots, dataViewSlot] using dataViewSlot_substTypeAt_safe hη rs xs hs i
      | some a =>
        cases i with
        | zero =>
          simp only [Term.mapSigsSlots, dataViewSlot]
          exact dataSeeView_substTypeAt_safe hη rs a hs.1
        | succ i => simpa only [Term.mapSigsSlots, dataViewSlot] using dataViewSlot_substTypeAt_safe hη rs xs hs.2 i
  termination_by structural xs
end

theorem observeAs_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (s : «Sort») (t : Term)
    (hs : t.TypeArgsSafe S) :
    observeAs ι η s (t.mapSigs (SymbolSig.substTypeAt c ts)) = observeAs (ι.substTypeAt c ts) η s t := by
  unfold observeAs
  rw [Term.interpret_substTypeAt_safe hη t hs]

theorem integerAs_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (t : Term) (hs : t.TypeArgsSafe S) :
    integerAs ι η (t.mapSigs (SymbolSig.substTypeAt c ts)) = integerAs (ι.substTypeAt c ts) η t := by
  unfold integerAs
  rw [observeAs_substTypeAt_safe hη _ t hs]

theorem dataSeeG_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (t : Term) (hs : t.TypeArgsSafe S) :
    dataSeeG ι η (t.mapSigs (SymbolSig.substTypeAt c ts)) = dataSeeG (ι.substTypeAt c ts) η t := by
  unfold dataSeeG dataViewG
  rw [dataSeeView_substTypeAt_safe hη [] t hs, Term.interpret_substTypeAt_safe hη t hs]

/-- 型変数の位置の条件を満たす述語の代入の解釈（data の観測の等しさ `obsEq .data` を含む）。 -/
theorem Pred.interpret_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) :
    (p : Pred) → p.TypeArgsSafe S →
      (p.mapSigs (SymbolSig.substTypeAt c ts)).interpret ι η = p.interpret (ι.substTypeAt c ts) η
  | .and p q, hs => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_substTypeAt_safe hη p hs.1,
      Pred.interpret_substTypeAt_safe hη q hs.2]
  | .or p q, hs => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_substTypeAt_safe hη p hs.1,
      Pred.interpret_substTypeAt_safe hη q hs.2]
  | .not p, hs => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_substTypeAt_safe hη p hs]
  | .truth, _ => rfl
  | .falsity, _ => rfl
  | .eq a b, hs => by
    show Pred.atomValue ι η (.eq (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.eq a b)
    simp only [Pred.atomValue, integerAs_substTypeAt_safe hη a hs.1, integerAs_substTypeAt_safe hη b hs.2]
  | .le a b, hs => by
    show Pred.atomValue ι η (.le (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.le a b)
    simp only [Pred.atomValue, integerAs_substTypeAt_safe hη a hs.1, integerAs_substTypeAt_safe hη b hs.2]
  | .lt a b, hs => by
    show Pred.atomValue ι η (.lt (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.lt a b)
    simp only [Pred.atomValue, integerAs_substTypeAt_safe hη a hs.1, integerAs_substTypeAt_safe hη b hs.2]
  | .compare s o a b, hs => by
    show Pred.atomValue ι η (.compare s o (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.compare s o a b)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs.1, observeAs_substTypeAt_safe hη _ b hs.2]
  | .floatClass w k a, hs => by
    show Pred.atomValue ι η (.floatClass w k (a.mapSigs _)) = Pred.atomValue _ η (.floatClass w k a)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .decimalRepresented a, hs => by
    show Pred.atomValue ι η (.decimalRepresented (a.mapSigs _)) = Pred.atomValue _ η (.decimalRepresented a)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .charactersIn a l u, hs => by
    show Pred.atomValue ι η (.charactersIn (a.mapSigs _) l u) = Pred.atomValue _ η (.charactersIn a l u)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .member k a r, hs => by
    show Pred.atomValue ι η (.member k (a.mapSigs _) r) = Pred.atomValue _ η (.member k a r)
    simp only [Pred.atomValue, Term.interpret_substTypeAt_safe hη a hs, observeAs_substTypeAt_safe hη _ a hs]
  | .constructorIs a k, hs => by
    show Pred.atomValue ι η (.constructorIs (a.mapSigs _) k) = Pred.atomValue _ η (.constructorIs a k)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .obsEq s a b, hs => by
    show Pred.atomValue ι η (.obsEq s (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.obsEq s a b)
    simp only [Pred.atomValue, dataSeeG_substTypeAt_safe hη a hs.1, dataSeeG_substTypeAt_safe hη b hs.2,
      observeAs_substTypeAt_safe hη _ a hs.1, observeAs_substTypeAt_safe hη _ b hs.2]

end SafeSubst

/-- 型変数の位置の条件を満たす項の代入（`Term.substTypeAt`）の解釈。環境は、位置を代入した表に元の割当で合う。 -/
theorem Term.interpret_substTypeAt_of_safe {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
    {η : ObservationEnvModel} (hη : η.WellSorted ι (S.map (SortSlot.substTypeAt c ts))) {t : Term}
    (hs : t.TypeArgsSafe S) : (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η :=
  Term.interpret_substTypeAt_safe (ObservationEnvModel.wellSorted_substTypeAt_iff.mp hη) t hs

/-- 述語の版。 -/
theorem Pred.interpret_substTypeAt_of_safe {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
    {η : ObservationEnvModel} (hη : η.WellSorted ι (S.map (SortSlot.substTypeAt c ts))) {p : Pred}
    (hs : p.TypeArgsSafe S) : (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η :=
  Pred.interpret_substTypeAt_safe (ObservationEnvModel.wellSorted_substTypeAt_iff.mp hη) p hs

/-! ## 閉じた項と `measured` -/

/-- 閉じた項（変数を持たない）が型変数の位置に合うのは、結果が同じ型変数の適用としてであり、表に依らない。 -/
theorem Term.slotIn_tvar_of_closedVars {S S' : List SortSlot} {t : Term} {k : Nat} (h : t.SlotIn S (.tvar k))
    (hv : t.VarsIn (fun i => i < 0)) : t.SlotIn S' (.tvar k) := by
  rcases h with ⟨i, rfl, _⟩ | h
  · exact absurd (show i < 0 from hv) (Nat.not_lt_zero i)
  · exact .inr h

theorem Term.tvarArgsIn_of_closedVars {S S' : List SortSlot} :
    (σs : List SortSlot) → (xs : List (Option Term)) → Term.TVarArgsIn S σs xs →
      varsInSlots (fun i => i < 0) xs → Term.TVarArgsIn S' σs xs
  | .tvar _ :: σs, _ :: xs, h, hv => by
      obtain ⟨⟨t, rfl, ht⟩, hr⟩ := h
      exact ⟨⟨t, rfl, Term.slotIn_tvar_of_closedVars ht hv.1⟩, Term.tvarArgsIn_of_closedVars σs xs hr hv.2⟩
  | .fixed _ :: σs, _ :: xs, h, hv => Term.tvarArgsIn_of_closedVars σs xs h hv.2
  | .unobserved :: σs, _ :: xs, h, hv => Term.tvarArgsIn_of_closedVars σs xs h hv.2
  | [], _, _, _ => trivial
  | σ :: _, [], _, _ => by cases σ <;> trivial

mutual
  theorem Term.typeArgsSafe_of_closedVars {S S' : List SortSlot} :
      (t : Term) → t.TypeArgsSafe S → t.VarsIn (fun i => i < 0) → t.TypeArgsSafe S'
    | .listValue xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv
    | .setValue xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv
    | .dataValue _ xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv
    | .mapValue ks vs, h, hv =>
        ⟨Term.typeArgsSafeSlots_of_closedVars ks h.1 hv.1, Term.typeArgsSafeSlots_of_closedVars vs h.2 hv.2⟩
    | .field _ a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .measure _ a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .neg a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .scale _ a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .add a b, h, hv => ⟨Term.typeArgsSafe_of_closedVars a h.1 hv.1, Term.typeArgsSafe_of_closedVars b h.2 hv.2⟩
    | .app _ sig xs, h, hv => ⟨Term.tvarArgsIn_of_closedVars sig.arguments xs h.1 hv,
        Term.typeArgsSafeSlots_of_closedVars xs h.2 hv⟩
    | .var _, _, _ | .integer _, _, _ | .character _, _, _ | .float64 _, _, _ | .float32 _, _, _
    | .decimal _ _, _, _ | .boolean _, _, _ | .unitValue, _, _ | .string _, _, _ | .bytesValue _, _, _
    | .targetValue _ _, _, _ => trivial
  theorem Term.typeArgsSafeSlots_of_closedVars {S S' : List SortSlot} :
      (xs : List (Option Term)) → Term.TypeArgsSafeSlots S xs → varsInSlots (fun i => i < 0) xs →
        Term.TypeArgsSafeSlots S' xs
    | [], _, _ => trivial
    | none :: xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv.2
    | some t :: xs, h, hv => ⟨Term.typeArgsSafe_of_closedVars t h.1 hv.1, Term.typeArgsSafeSlots_of_closedVars xs h.2 hv.2⟩
end

/-- 閉じた項の型変数の位置の条件は、表に依らない（空の表へ移せる）。 -/
theorem Term.TypeArgsSafe.of_closed {S S' : List SortSlot} {t : Term} (h : t.TypeArgsSafe S) (hc : t.Closed) :
    t.TypeArgsSafe S' :=
  Term.typeArgsSafe_of_closedVars t h hc

/-- 閉じた項の全てのモデルでの解釈の保存: 型変数の位置の条件を満たす閉じた項の代入を、どのモデル `ι` で読んでも、
元の項を代入から作った割当で読むことと同じである（空の環境は空の表に合う）。 -/
theorem Term.interpret_substTypeAt_closed {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {t : Term}
    (hs : t.TypeArgsSafe S) (hc : t.Closed) (ι : SymbolModel) :
    (t.substTypeAt c ts).interpret ι (fun _ => none) = t.interpret (ι.substTypeAt c ts) (fun _ => none) :=
  Term.interpret_substTypeAt_safe (S := []) (ObservationEnvModel.wellSorted_nil _ _) t (hs.of_closed hc)

/-- `Entails.measured` の写し: 型変数の位置の条件を満たす閉じた二項の測度の等式は、代入の後も、今の規則
`Entails.measured` で導ける（全てのモデルの前提は変えず、代入から作った割当に当てる）。 -/
theorem Entails.measured_substTypeAt {L : LogicDefs} {A : ResultScope} {S₀ : List SortSlot} {Ξ : List Pred}
    {S : List SortSlot} {a b : Term} {m : Measure} {o : Observation} (c : Nat) (ts : List ErasedTy)
    (hac : a.Closed) (hbc : b.Closed) (has : a.TypeArgsSafe S) (hbs : b.TypeArgsSafe S)
    (ha : ∀ ι : SymbolModel, a.interpret ι (fun _ => none) = some o)
    (hb : ∀ ι : SymbolModel, b.interpret ι (fun _ => none) = some o) :
    Entails L A S₀ Ξ (Pred.substTypeAt c ts (.eq (.measure m a) (.measure m b))) := by
  show Entails L A S₀ Ξ (.eq (.measure m (a.substTypeAt c ts)) (.measure m (b.substTypeAt c ts)))
  exact .measured ((Term.closed_mapSigs _ a).mpr hac) ((Term.closed_mapSigs _ b).mpr hbc)
    (fun ι => (Term.interpret_substTypeAt_closed has hac ι).trans (ha _))
    (fun ι => (Term.interpret_substTypeAt_closed hbs hbc ι).trans (hb _))

/-! ## 篩を消した型と観測の型の型変数 -/

/-- 篩を消した型が型変数 `i` であることと、観測の型が型変数 `i` であることは同じである（どちらも篩を外し、型変数
そのものだけを同じ番号の型変数にする。型変数の適用 `.tapp` は、消すと `.other`、観測の型は `.tapp` である）。 -/
theorem Ty.erase_eq_tvar_iff (i : Nat) : (a : Ty) → (a.erase = .tvar i ↔ a.observationType = .tvar i)
  | .refined a _ => by simpa only [Ty.erase, Ty.observationType] using Ty.erase_eq_tvar_iff i a
  | .base ι => by cases ι <;> simp [Ty.erase, Ty.observationType]
  | .tvar j => by simp [Ty.erase, Ty.observationType]
  | .opaque .. | .data .. | .list .. | .fn .. | .reference .. | .lazy .. | .cont .. | .map .. | .set .. | .bytes
  | .dict .. | .tapp .. | .ctor .. | .dependentFn .. | .external .. | .scoped .. | .pathBases | .scopePattern .. => by
      simp [Ty.erase, Ty.observationType]

/-- 観測の型が型変数 `i` の型に、型だけの代入（`Ty.bind`、正規化を含む）をした型の観測の型は、`i` に置く型の観測の
型である（既存の `Ty.observationType_norm`・`Ty.observationType_rawBind_typesOnly` から）。 -/
theorem Ty.observationType_bind_typesOnly_of_tvar {a : Ty} {i : Nat} (f : Nat → Ty) (h : a.observationType = .tvar i) :
    (Ty.bind (.typesOnly f) a).observationType = (f i).observationType := by
  rw [Ty.bind, Ty.observationType_norm, Ty.observationType_rawBind_typesOnly, h]
  simp [Ty.rawBind, SubstEnv.typesOnly, Ty.observationType_idem]

/-- 篩を消した型が型変数 `i` の型でも同じ（`Ty.erase_eq_tvar_iff`）。 -/
theorem Ty.observationType_bind_typesOnly_of_erase {a : Ty} {i : Nat} (f : Nat → Ty) (h : a.erase = .tvar i) :
    (Ty.bind (.typesOnly f) a).observationType = (f i).observationType :=
  Ty.observationType_bind_typesOnly_of_tvar f ((Ty.erase_eq_tvar_iff i a).mp h)

end Benitoite.Release.Refinement
