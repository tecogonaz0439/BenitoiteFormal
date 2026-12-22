import Benitoite.Release.Refinement.TermTypeSubst
import Benitoite.Release.Refinement.SymbolSigSubstModel
import Benitoite.Release.Refinement.ClosedEvaluation
import Benitoite.Release.Refinement.LogicScope

/-!
# 項と述語の署名の写しと解釈

項と述語の全ての記号の適用の署名を `F` で写したもの（`Term.mapSigs`・`Pred.mapSigs`）の解釈を、写す前の項と述語の
解釈と結ぶ。写した後を記号の意味 `ι` で読み、写す前を `ι'` で読む。署名ごとに次の三つが成り立てば（`SigMapAgrees`）、
射影・測度・data の観測を含む全ての項と述語で、解釈が等しい。

- 結果の sort の位置の読み（`SortSlot.resolve`）が等しい。
- 引数の位置の見方（`SortSlot.viewSort`）の列が等しい。
- 記号の適用の値（`SymbolModel.applyRef`）が等しい。適用の関数が同じなら、型引数の解決の列が等しいことから得る。

型変数のずらし（`Term.shiftTypes`）はどの項でもこの条件を満たす。型の代入（`Term.substTypeAt`）は、代入先の型の sort の
位置の見方が全て `none` なら（観測をそのまま渡す型、観測の無い型、型変数）この条件を満たす。代入先に見方を持つ型
（Integer・String など）があると、一般に引数の観測が変わる（`Surface/TypeSubstCounterexamples.lean`）。

値の変数の範囲（`Term.VarsIn`）は署名を読まないので、どの写しでも変わらない。
-/

namespace Benitoite.Release.Refinement

/-- 署名の写し `F` が、写した後の記号の意味 `ι` と写す前の記号の意味 `ι'` の下で、記号の適用の読み方を変えない条件。 -/
structure SigMapAgrees (F : SymbolSig → SymbolSig) (ι ι' : SymbolModel) : Prop where
  result : ∀ sig, (F sig).result.resolve ι = sig.result.resolve ι'
  view : ∀ sig, (F sig).arguments.map SortSlot.viewSort = sig.arguments.map SortSlot.viewSort
  applyRef : ∀ g sig vs, ι.applyRef g (F sig) vs = ι'.applyRef g sig vs

/-- 適用の関数が同じで、型引数の解決の列が等しければ、記号の適用の値は等しい。 -/
theorem SigMapAgrees.of_resolvedTypeArgs {F : SymbolSig → SymbolSig} {ι ι' : SymbolModel}
    (result : ∀ sig, (F sig).result.resolve ι = sig.result.resolve ι')
    (view : ∀ sig, (F sig).arguments.map SortSlot.viewSort = sig.arguments.map SortSlot.viewSort)
    (typeArgs : ∀ sig, (F sig).resolvedTypeArgs ι = sig.resolvedTypeArgs ι')
    (apply : ι.apply = ι'.apply) : SigMapAgrees F ι ι' where
  result := result
  view := view
  applyRef g sig vs := by
    cases g with
    | builtin b => rfl
    | defined f => simp only [SymbolModel.applyRef, typeArgs sig, apply]
    | param i => simp only [SymbolModel.applyRef, typeArgs sig, apply]

private theorem viewSort_head_tail {ss ss' : List SortSlot}
    (h : ss.map SortSlot.viewSort = ss'.map SortSlot.viewSort) :
    ss.head?.bind SortSlot.viewSort = ss'.head?.bind SortSlot.viewSort ∧
      ss.tail.map SortSlot.viewSort = ss'.tail.map SortSlot.viewSort := by
  cases ss <;> cases ss' <;> simp_all

section
variable {F : SymbolSig → SymbolSig} {ι ι' : SymbolModel}

mutual
  /-- 署名を写した項の解釈は、写す前の項の解釈である。 -/
  theorem Term.interpret_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (t : Term) :
      (t.mapSigs F).interpret ι η = t.interpret ι' η := by
    cases t
    case field r t =>
      simp only [Term.mapSigs, Term.interpret]
      exact interpretPath_mapSigs h η [r] t
    case app g sig xs =>
      simp only [Term.mapSigs, Term.interpret]
      rw [symArgs_mapSigs h η _ _ (h.view sig) xs, h.result sig, h.applyRef]
    all_goals
      simp only [Term.mapSigs, Term.interpret] <;>
        first | rfl | simp only [Term.interpret_mapSigs h η, interpretSlots_mapSigs h η]
  termination_by structural t

  /-- 記号の適用の引数の観測。見方の列が等しい二つの位置の列で読む。 -/
  theorem symArgs_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (ss ss' : List SortSlot)
      (hs : ss.map SortSlot.viewSort = ss'.map SortSlot.viewSort) (xs : List (Option Term)) :
      symArgs ι η ss (Term.mapSigsSlots F xs) = symArgs ι' η ss' xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨hh, ht⟩ := viewSort_head_tail hs
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, symArgs, hh]
        rw [symArgs_mapSigs h η ss.tail ss'.tail ht xs]
      | some t =>
        simp only [Term.mapSigsSlots, symArgs, hh]
        rw [Term.interpret_mapSigs h η t, symArgs_mapSigs h η ss.tail ss'.tail ht xs]
  termination_by structural xs

  theorem interpretSlots_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (xs : List (Option Term)) :
      interpretSlots ι η (Term.mapSigsSlots F xs) = interpretSlots ι' η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, interpretSlots]
        rw [interpretSlots_mapSigs h η xs]
      | some t =>
        simp only [Term.mapSigsSlots, interpretSlots]
        rw [Term.interpret_mapSigs h η t, interpretSlots_mapSigs h η xs]
  termination_by structural xs

  theorem interpretPath_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (rs : List FieldRef) (t : Term) :
      interpretPath ι η rs (t.mapSigs F) = interpretPath ι' η rs t := by
    cases t with
    | field r t =>
      simp only [Term.mapSigs, interpretPath]
      exact interpretPath_mapSigs h η (r :: rs) t
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [Term.mapSigs, interpretPath, interpretSlots_mapSigs h η]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [Term.mapSigs, interpretPath, hc, ↓reduceIte, interpretPathSlot_mapSigs h η]
        · simp [Term.mapSigs, interpretPath, hc]
    | add a b =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_mapSigs h η a, Term.interpret_mapSigs h η b]
    | measure m t =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_mapSigs h η t]
    | neg a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_mapSigs h η a]
    | scale c a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_mapSigs h η a]
    | listValue xs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_mapSigs h η]
    | setValue xs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_mapSigs h η]
    | mapValue ks vs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_mapSigs h η]
    | app g sig xs =>
      simp only [Term.mapSigs, interpretPath]
      rw [symArgs_mapSigs h η _ _ (h.view sig) xs, h.result sig, h.applyRef]
    | _ => rfl
  termination_by structural t

  theorem interpretPathSlot_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (rs : List FieldRef)
      (xs : List (Option Term)) (i : Nat) :
      interpretPathSlot ι η rs (Term.mapSigsSlots F xs) i = interpretPathSlot ι' η rs xs i := by
    cases xs with
    | nil => simp only [Term.mapSigsSlots, interpretPathSlot]
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => simp only [Term.mapSigsSlots, interpretPathSlot]
        | succ i => simpa only [Term.mapSigsSlots, interpretPathSlot] using interpretPathSlot_mapSigs h η rs xs i
      | some a =>
        cases i with
        | zero =>
          simp only [Term.mapSigsSlots]
          cases rs with
          | nil =>
            simp only [interpretPathSlot]
            exact congrArg some (Term.interpret_mapSigs h η a)
          | cons r rs =>
            have hplain := Term.interpret_mapSigs h η a
            have hpath := interpretPath_mapSigs h η rs a
            cases ha : (a.mapSigs F).interpret ι η with
            | none =>
              have ha2 : a.interpret ι' η = none := hplain.symm.trans ha
              simp [interpretPathSlot, ha, ha2]
            | some y =>
              have ha2 : a.interpret ι' η = some y := hplain.symm.trans ha
              by_cases hy : y.sort = r.result <;> simp [interpretPathSlot, ha, ha2, hy, hpath]
        | succ i => simpa only [Term.mapSigsSlots, interpretPathSlot] using interpretPathSlot_mapSigs h η rs xs i
  termination_by structural xs
end

mutual
  theorem dataSeeView_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (rs : List FieldRef) (t : Term) :
      dataSeeView ι η rs (t.mapSigs F) = dataSeeView ι' η rs t := by
    cases t with
    | field r t =>
      simp only [Term.mapSigs, dataSeeView]
      exact dataSeeView_mapSigs h η (r :: rs) t
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [Term.mapSigs, dataSeeView, dataViewSlots_mapSigs h η]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [Term.mapSigs, dataSeeView, hc, ↓reduceIte, dataViewSlot_mapSigs h η]
        · simp [Term.mapSigs, dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  theorem dataViewSlots_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (xs : List (Option Term)) :
      dataViewSlots ι η (Term.mapSigsSlots F xs) = dataViewSlots ι' η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, dataViewSlots]
        rw [dataViewSlots_mapSigs h η xs]
      | some t =>
        simp only [Term.mapSigsSlots, dataViewSlots]
        rw [dataSeeView_mapSigs h η [] t, Term.interpret_mapSigs h η t, dataViewSlots_mapSigs h η xs]
  termination_by structural xs

  theorem dataViewSlot_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (rs : List FieldRef)
      (xs : List (Option Term)) (i : Nat) :
      dataViewSlot ι η rs (Term.mapSigsSlots F xs) i = dataViewSlot ι' η rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => rfl
        | succ i => simpa only [Term.mapSigsSlots, dataViewSlot] using dataViewSlot_mapSigs h η rs xs i
      | some a =>
        cases i with
        | zero =>
          simp only [Term.mapSigsSlots, dataViewSlot]
          exact dataSeeView_mapSigs h η rs a
        | succ i => simpa only [Term.mapSigsSlots, dataViewSlot] using dataViewSlot_mapSigs h η rs xs i
  termination_by structural xs
end

theorem observeAs_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (s : «Sort») (t : Term) :
    observeAs ι η s (t.mapSigs F) = observeAs ι' η s t := by
  unfold observeAs
  rw [Term.interpret_mapSigs h η t]

theorem integerAs_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (t : Term) :
    integerAs ι η (t.mapSigs F) = integerAs ι' η t := by
  unfold integerAs
  rw [observeAs_mapSigs h η]

theorem dataSeeG_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (t : Term) :
    dataSeeG ι η (t.mapSigs F) = dataSeeG ι' η t := by
  unfold dataSeeG dataViewG
  rw [dataSeeView_mapSigs h η [] t, Term.interpret_mapSigs h η t]

/-- 署名を写した述語の解釈は、写す前の述語の解釈である（data の観測の等しさ `obsEq .data` を含む）。 -/
theorem Pred.interpret_mapSigs (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) :
    (p : Pred) → (p.mapSigs F).interpret ι η = p.interpret ι' η
  | .and p q => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_mapSigs h η p, Pred.interpret_mapSigs h η q]
  | .or p q => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_mapSigs h η p, Pred.interpret_mapSigs h η q]
  | .not p => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_mapSigs h η p]
  | .truth => rfl
  | .falsity => rfl
  | .eq a b => by
    show Pred.atomValue ι η (.eq (a.mapSigs F) (b.mapSigs F)) = Pred.atomValue ι' η (.eq a b)
    simp only [Pred.atomValue, integerAs_mapSigs h η]
  | .le a b => by
    show Pred.atomValue ι η (.le (a.mapSigs F) (b.mapSigs F)) = Pred.atomValue ι' η (.le a b)
    simp only [Pred.atomValue, integerAs_mapSigs h η]
  | .lt a b => by
    show Pred.atomValue ι η (.lt (a.mapSigs F) (b.mapSigs F)) = Pred.atomValue ι' η (.lt a b)
    simp only [Pred.atomValue, integerAs_mapSigs h η]
  | .compare s o a b => by
    show Pred.atomValue ι η (.compare s o (a.mapSigs F) (b.mapSigs F)) = Pred.atomValue ι' η (.compare s o a b)
    simp only [Pred.atomValue, observeAs_mapSigs h η]
  | .floatClass w c a => by
    show Pred.atomValue ι η (.floatClass w c (a.mapSigs F)) = Pred.atomValue ι' η (.floatClass w c a)
    simp only [Pred.atomValue, observeAs_mapSigs h η]
  | .decimalRepresented a => by
    show Pred.atomValue ι η (.decimalRepresented (a.mapSigs F)) = Pred.atomValue ι' η (.decimalRepresented a)
    simp only [Pred.atomValue, observeAs_mapSigs h η]
  | .charactersIn a l u => by
    show Pred.atomValue ι η (.charactersIn (a.mapSigs F) l u) = Pred.atomValue ι' η (.charactersIn a l u)
    simp only [Pred.atomValue, observeAs_mapSigs h η]
  | .member k a r => by
    show Pred.atomValue ι η (.member k (a.mapSigs F) r) = Pred.atomValue ι' η (.member k a r)
    simp only [Pred.atomValue, Term.interpret_mapSigs h η, observeAs_mapSigs h η]
  | .constructorIs a c => by
    show Pred.atomValue ι η (.constructorIs (a.mapSigs F) c) = Pred.atomValue ι' η (.constructorIs a c)
    simp only [Pred.atomValue, observeAs_mapSigs h η]
  | .obsEq s a b => by
    show Pred.atomValue ι η (.obsEq s (a.mapSigs F) (b.mapSigs F)) = Pred.atomValue ι' η (.obsEq s a b)
    simp only [Pred.atomValue, dataSeeG_mapSigs h η, observeAs_mapSigs h η]

end

/-! ## 値の変数の範囲 -/

mutual
  /-- 値の変数の範囲は署名を読まないので、どの写しでも変わらない。 -/
  theorem Term.varsIn_mapSigs (F : SymbolSig → SymbolSig) (P : Nat → Prop) :
      (t : Term) → (t.mapSigs F).VarsIn P ↔ t.VarsIn P
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => Iff.rfl
    | .listValue xs => by simp only [Term.mapSigs, Term.VarsIn, varsInSlots_mapSigs F P xs]
    | .mapValue ks vs => by simp only [Term.mapSigs, Term.VarsIn, varsInSlots_mapSigs F P ks, varsInSlots_mapSigs F P vs]
    | .setValue xs => by simp only [Term.mapSigs, Term.VarsIn, varsInSlots_mapSigs F P xs]
    | .dataValue _ xs => by simp only [Term.mapSigs, Term.VarsIn, varsInSlots_mapSigs F P xs]
    | .field _ a => by simp only [Term.mapSigs, Term.VarsIn, Term.varsIn_mapSigs F P a]
    | .measure _ a => by simp only [Term.mapSigs, Term.VarsIn, Term.varsIn_mapSigs F P a]
    | .add a b => by simp only [Term.mapSigs, Term.VarsIn, Term.varsIn_mapSigs F P a, Term.varsIn_mapSigs F P b]
    | .neg a => by simp only [Term.mapSigs, Term.VarsIn, Term.varsIn_mapSigs F P a]
    | .scale _ a => by simp only [Term.mapSigs, Term.VarsIn, Term.varsIn_mapSigs F P a]
    | .app _ _ xs => by simp only [Term.mapSigs, Term.VarsIn, varsInSlots_mapSigs F P xs]
  theorem varsInSlots_mapSigs (F : SymbolSig → SymbolSig) (P : Nat → Prop) :
      (xs : List (Option Term)) → varsInSlots P (Term.mapSigsSlots F xs) ↔ varsInSlots P xs
    | [] => Iff.rfl
    | none :: xs => by simp only [Term.mapSigsSlots, varsInSlots, varsInSlot, varsInSlots_mapSigs F P xs]
    | some t :: xs => by
      simp only [Term.mapSigsSlots, varsInSlots, varsInSlot, Term.varsIn_mapSigs F P t, varsInSlots_mapSigs F P xs]
end

theorem Pred.varsIn_mapSigs (F : SymbolSig → SymbolSig) (P : Nat → Prop) :
    (p : Pred) → (p.mapSigs F).VarsIn P ↔ p.VarsIn P
  | .and p q => by simp only [Pred.mapSigs, Pred.VarsIn, Pred.varsIn_mapSigs F P p, Pred.varsIn_mapSigs F P q]
  | .or p q => by simp only [Pred.mapSigs, Pred.VarsIn, Pred.varsIn_mapSigs F P p, Pred.varsIn_mapSigs F P q]
  | .not p => by simp only [Pred.mapSigs, Pred.VarsIn, Pred.varsIn_mapSigs F P p]
  | .truth | .falsity => Iff.rfl
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => by
    simp only [Pred.mapSigs, Pred.VarsIn, Term.varsIn_mapSigs]
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => by
    simp only [Pred.mapSigs, Pred.VarsIn, Term.varsIn_mapSigs]

theorem Term.closed_mapSigs (F : SymbolSig → SymbolSig) (t : Term) : (t.mapSigs F).Closed ↔ t.Closed :=
  Term.varsIn_mapSigs F _ t

theorem Term.wf_mapSigs (F : SymbolSig → SymbolSig) (n : Nat) (t : Term) : termWF n (t.mapSigs F) ↔ termWF n t :=
  Term.varsIn_mapSigs F _ t

theorem Pred.wf_mapSigs (F : SymbolSig → SymbolSig) (n : Nat) (p : Pred) : (p.mapSigs F).WF n ↔ p.WF n :=
  Pred.varsIn_mapSigs F _ p

/-! ## 型変数のずらし -/

/-- 型変数のずらしは、どの記号の意味でも、ずらしから作った割当との間で `SigMapAgrees` を満たす。 -/
theorem SigMapAgrees.shiftTypes (ι : SymbolModel) (k c : Nat) :
    SigMapAgrees (SymbolSig.shiftTypes k c) ι (ι.shiftTypes k c) where
  result sig := SortSlot.resolve_shiftTypes ι k c sig.result
  view sig := by
    simp only [SymbolSig.shiftTypes, List.map_map]
    apply List.map_congr_left
    intro s _
    exact SortSlot.viewSort_shiftTypes k c s
  applyRef g sig vs := SymbolModel.applyRef_shiftTypes ι k c g sig vs

/-- 型変数をずらした項を `ι` で読むことは、元の項を、ずらしから作った割当で読むことと同じである。 -/
theorem Term.interpret_shiftTypes (ι : SymbolModel) (η : ObservationEnvModel) (k c : Nat) (t : Term) :
    (t.shiftTypes k c).interpret ι η = t.interpret (ι.shiftTypes k c) η :=
  Term.interpret_mapSigs (SigMapAgrees.shiftTypes ι k c) η t

/-- 述語の版（射影と data の観測を含む）。 -/
theorem Pred.interpret_shiftTypes (ι : SymbolModel) (η : ObservationEnvModel) (k c : Nat) (p : Pred) :
    (p.shiftTypes k c).interpret ι η = p.interpret (ι.shiftTypes k c) η :=
  Pred.interpret_mapSigs (SigMapAgrees.shiftTypes ι k c) η p

/-! ## 見方を変えない型の代入 -/

/-- 代入先の型の sort の位置の見方が全て `none` なら、sort の位置の見方は代入で変わらない。 -/
theorem SortSlot.viewSort_substTypeAt_of {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.viewSort = none) (s : SortSlot) :
    (s.substTypeAt c ts).viewSort = s.viewSort := by
  cases s with
  | fixed s => rfl
  | unobserved => rfl
  | tvar i =>
    show (ErasedTy.typeEnvAt c ts i).reflectSlot.viewSort = none
    unfold ErasedTy.typeEnvAt
    split
    · rfl
    · split
      · rename_i hlt
        rw [ErasedTy.reflectSlot_shiftTypes, SortSlot.viewSort_shiftTypes,
          List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hts _ (List.getElem_mem hlt)
      · rfl

/-- 代入先の型の sort の位置の見方が全て `none` なら、型の代入は、代入から作った割当との間で `SigMapAgrees` を満たす。 -/
theorem SigMapAgrees.substTypeAt_of (ι : SymbolModel) {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.viewSort = none) :
    SigMapAgrees (SymbolSig.substTypeAt c ts) ι (ι.substTypeAt c ts) :=
  SigMapAgrees.of_resolvedTypeArgs
    (fun sig => SortSlot.resolve_substTypeAt ι c ts sig.result)
    (fun sig => by
      simp only [SymbolSig.substTypeAt, List.map_map]
      apply List.map_congr_left
      intro s _
      exact SortSlot.viewSort_substTypeAt_of hts s)
    (fun sig => SymbolSig.resolvedTypeArgs_substTypeAt ι c ts sig)
    rfl

/-- 見方を変えない型の代入では、代入した項を `ι` で読むことは、元の項を、代入から作った割当で読むことと同じである。 -/
theorem Term.interpret_substTypeAt_of (ι : SymbolModel) (η : ObservationEnvModel) {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.viewSort = none) (t : Term) :
    (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η :=
  Term.interpret_mapSigs (SigMapAgrees.substTypeAt_of ι hts) η t

/-- 述語の版。 -/
theorem Pred.interpret_substTypeAt_of (ι : SymbolModel) (η : ObservationEnvModel) {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.viewSort = none) (p : Pred) :
    (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η :=
  Pred.interpret_mapSigs (SigMapAgrees.substTypeAt_of ι hts) η p

/-! ## 部分の観測と閉じた評価 -/

/-- 署名の写しが部分の観測（`Term.observe`）と形（`Term.Shape`）を変えない条件: 引数の位置の見方の列が等しく、
結果の位置が固定の sort であることとその sort が等しい。 -/
structure SigMapObserves (F : SymbolSig → SymbolSig) : Prop where
  view : ∀ sig, (F sig).arguments.map SortSlot.viewSort = sig.arguments.map SortSlot.viewSort
  result : ∀ sig s, (F sig).result = .fixed s ↔ sig.result = .fixed s

section
variable {F : SymbolSig → SymbolSig}

mutual
  /-- 署名を写した項の部分の観測は、写す前の項の部分の観測である。 -/
  theorem Term.observe_mapSigs (h : SigMapObserves F) (η : ObservationEnvModel) (t : Term) :
      (t.mapSigs F).observe η = t.observe η := by
    cases t
    case app g sig xs =>
      simp only [Term.mapSigs, Term.observe_app]
      cases g with
      | builtin b =>
        cases hr : sig.result with
        | fixed s =>
          have hF : (F sig).result = .fixed s := (h.result sig s).mpr hr
          simp only [observeApp, hF, hr, observeAppArgs_mapSigs h η _ _ (h.view sig) xs]
        | tvar i =>
          cases hF : (F sig).result with
          | fixed s => exact absurd ((h.result sig s).mp hF) (by rw [hr]; intro e; cases e)
          | tvar j => simp only [observeApp, hF, hr]
          | unobserved => simp only [observeApp, hF, hr]
        | unobserved =>
          cases hF : (F sig).result with
          | fixed s => exact absurd ((h.result sig s).mp hF) (by rw [hr]; intro e; cases e)
          | tvar j => simp only [observeApp, hF, hr]
          | unobserved => simp only [observeApp, hF, hr]
      | defined _ => first | rfl | simp [observeApp]
      | param _ => first | rfl | simp [observeApp]
    all_goals
      simp only [Term.mapSigs, Term.observe] <;>
        first | rfl | simp only [Term.observe_mapSigs h η, observeSlots_mapSigs h η]
  termination_by structural t

  theorem observeAppArgs_mapSigs (h : SigMapObserves F) (η : ObservationEnvModel) (ss ss' : List SortSlot)
      (hs : ss.map SortSlot.viewSort = ss'.map SortSlot.viewSort) (xs : List (Option Term)) :
      observeAppArgs η ss (Term.mapSigsSlots F xs) = observeAppArgs η ss' xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨hh, ht⟩ := viewSort_head_tail hs
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, observeAppArgs]
        rw [observeAppArgs_mapSigs h η ss.tail ss'.tail ht xs]
      | some t =>
        simp only [Term.mapSigsSlots, observeAppArgs, hh]
        rw [Term.observe_mapSigs h η t, observeAppArgs_mapSigs h η ss.tail ss'.tail ht xs]
  termination_by structural xs

  theorem observeSlots_mapSigs (h : SigMapObserves F) (η : ObservationEnvModel) (xs : List (Option Term)) :
      observeSlots η (Term.mapSigsSlots F xs) = observeSlots η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, observeSlots]
        rw [observeSlots_mapSigs h η xs]
      | some t =>
        simp only [Term.mapSigsSlots, observeSlots]
        rw [Term.observe_mapSigs h η t, observeSlots_mapSigs h η xs]
  termination_by structural xs
end

/-- 項の形（文脈の下の sort）は、署名の写しで変わらない。 -/
theorem Term.shape_mapSigs (h : SigMapObserves F) (Γ : Ctx) : (t : Term) → (s : «Sort») →
    (t.mapSigs F).Shape Γ s ↔ t.Shape Γ s
  | .field r t, s => by simp only [Term.mapSigs, Term.Shape, Term.shape_mapSigs h Γ t]
  | .measure m t, s => by simp only [Term.mapSigs, Term.Shape, Term.shape_mapSigs h Γ t]
  | .add a b, s => by simp only [Term.mapSigs, Term.Shape, Term.shape_mapSigs h Γ a, Term.shape_mapSigs h Γ b]
  | .neg a, s => by simp only [Term.mapSigs, Term.Shape, Term.shape_mapSigs h Γ a]
  | .scale c a, s => by simp only [Term.mapSigs, Term.Shape, Term.shape_mapSigs h Γ a]
  | .app g sig xs, s => by simp only [Term.mapSigs, Term.Shape]; exact h.result sig s
  | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _
  | .boolean _, _ | .unitValue, _ | .string _, _ | .listValue _, _ | .bytesValue _, _ | .mapValue _ _, _
  | .setValue _, _ | .dataValue _ _, _ | .targetValue _ _, _ => Iff.rfl

theorem Term.hasSort_mapSigs (h : SigMapObserves F) (Γ : Ctx) (t : Term) (s : «Sort») :
    (t.mapSigs F).HasSort Γ s ↔ t.HasSort Γ s := by
  unfold Term.HasSort Term.References
  rw [Term.varsIn_mapSigs, Term.shape_mapSigs h]

theorem Pred.sorted_mapSigs (h : SigMapObserves F) (Γ : Ctx) (self : Option Ty) :
    (p : Pred) → (p.mapSigs F).Sorted Γ self ↔ p.Sorted Γ self
  | .and p q => by
    simp only [Pred.mapSigs, Pred.Sorted, Pred.sorted_mapSigs h Γ self p, Pred.sorted_mapSigs h Γ self q]
  | .or p q => by
    simp only [Pred.mapSigs, Pred.Sorted, Pred.sorted_mapSigs h Γ self p, Pred.sorted_mapSigs h Γ self q]
  | .not p => by simp only [Pred.mapSigs, Pred.Sorted, Pred.sorted_mapSigs h Γ self p]
  | .truth | .falsity => Iff.rfl
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => by
    simp only [Pred.mapSigs, Pred.Sorted, Term.hasSort_mapSigs h]
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => by
    simp only [Pred.mapSigs, Pred.Sorted, Term.hasSort_mapSigs h]

theorem Pred.atomReady_mapSigs (h : SigMapObserves F) (η : ObservationEnvModel) (p : Pred) :
    (p.mapSigs F).atomReady η = p.atomReady η := by
  cases p <;> simp only [Pred.mapSigs, Pred.atomReady, termReady, memberReady, Term.observe_mapSigs h η]

theorem Pred.atomValue_mapSigs {ι ι' : SymbolModel} (h : SigMapAgrees F ι ι') (η : ObservationEnvModel) (p : Pred) :
    (p.mapSigs F).atomValue ι η = p.atomValue ι' η := by
  cases p <;> simp only [Pred.mapSigs, Pred.atomValue, integerAs_mapSigs h η, observeAs_mapSigs h η,
    Term.interpret_mapSigs h η, dataSeeG_mapSigs h η]

private theorem Pred.evalWith_atom (η : ObservationEnvModel) (p : Pred) (hp : p.Atomic) :
    p.evalWith η = if p.atomReady η then some (p.atomValue SymbolModel.empty η) else none := by
  cases p <;> first | rfl | exact False.elim hp

private theorem Pred.evalWith_mapSigs_atom (hO : SigMapObserves F)
    (hA : SigMapAgrees F SymbolModel.empty SymbolModel.empty) (η : ObservationEnvModel) (p : Pred) (hp : p.Atomic) :
    (p.mapSigs F).evalWith η = p.evalWith η := by
  have hp' : (p.mapSigs F).Atomic := by cases p <;> first | trivial | exact hp
  rw [Pred.evalWith_atom η _ hp', Pred.evalWith_atom η p hp, Pred.atomReady_mapSigs hO η,
    Pred.atomValue_mapSigs hA η]

/-- 閉じた述語の部分の評価（環境を与えた版）は、署名の写しで変わらない。 -/
theorem Pred.evalWith_mapSigs (hO : SigMapObserves F) (hA : SigMapAgrees F SymbolModel.empty SymbolModel.empty)
    (η : ObservationEnvModel) (p : Pred) : (p.mapSigs F).evalWith η = p.evalWith η := by
  induction p with
  | and p q ihp ihq => simp only [Pred.mapSigs, Pred.evalWith, ihp, ihq]
  | or p q ihp ihq => simp only [Pred.mapSigs, Pred.evalWith, ihp, ihq]
  | not p ih => simp only [Pred.mapSigs, Pred.evalWith, ih]
  | _ => exact Pred.evalWith_mapSigs_atom hO hA η _ trivial

/-- 閉じた述語の評価（`Entails.closed` の前提）は、署名の写しで変わらない。 -/
theorem Pred.evalClosed_mapSigs (hO : SigMapObserves F) (hA : SigMapAgrees F SymbolModel.empty SymbolModel.empty)
    (p : Pred) : (p.mapSigs F).evalClosed = p.evalClosed := by
  unfold Pred.evalClosed
  rw [Pred.evalWith_mapSigs hO hA]
  simp only [Pred.wf_mapSigs, Pred.sorted_mapSigs hO]

end

/-- 型変数のずらしは部分の観測と形を変えない。 -/
theorem SigMapObserves.shiftTypes (k c : Nat) : SigMapObserves (SymbolSig.shiftTypes k c) where
  view := (SigMapAgrees.shiftTypes SymbolModel.empty k c).view
  result sig s := by
    show sig.result.shiftTypes k c = .fixed s ↔ sig.result = .fixed s
    cases sig.result <;> simp [SortSlot.shiftTypes, SortSlot.mapTVar]

private theorem SymbolModel.empty_shiftTypes (k c : Nat) : SymbolModel.empty.shiftTypes k c = SymbolModel.empty := rfl

theorem Term.observe_shiftTypes (η : ObservationEnvModel) (k c : Nat) (t : Term) :
    (t.shiftTypes k c).observe η = t.observe η :=
  Term.observe_mapSigs (SigMapObserves.shiftTypes k c) η t

theorem Term.closed_shiftTypes (k c : Nat) (t : Term) : (t.shiftTypes k c).Closed ↔ t.Closed :=
  Term.closed_mapSigs _ t

theorem Pred.wf_shiftTypes (k c n : Nat) (p : Pred) : (p.shiftTypes k c).WF n ↔ p.WF n :=
  Pred.wf_mapSigs _ n p

theorem Pred.sorted_shiftTypes_iff (k c : Nat) (Γ : Ctx) (self : Option Ty) (p : Pred) :
    (p.shiftTypes k c).Sorted Γ self ↔ p.Sorted Γ self :=
  Pred.sorted_mapSigs (SigMapObserves.shiftTypes k c) Γ self p

theorem Pred.evalClosed_shiftTypes (k c : Nat) (p : Pred) : (p.shiftTypes k c).evalClosed = p.evalClosed :=
  Pred.evalClosed_mapSigs (SigMapObserves.shiftTypes k c)
    (SymbolModel.empty_shiftTypes k c ▸ SigMapAgrees.shiftTypes SymbolModel.empty k c) p

/-! ## 型変数だけを置く代入と閉じた評価

`Term.interpret_substTypeAt_of` の前提（代入先の見方が無い）は Decimal などの固定の sort を許すが、それらは適用の結果を
固定の sort にして部分の観測を変える。型変数だけを置く代入（型変数の付け替え）は、部分の観測と形も変えない。 -/

private theorem SortSlot.substTypeAt_tvars {c : Nat} {ts : List ErasedTy} (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j)
    (i : Nat) : ∃ j, (SortSlot.tvar i).substTypeAt c ts = .tvar j := by
  show ∃ j, (ErasedTy.typeEnvAt c ts i).reflectSlot = .tvar j
  unfold ErasedTy.typeEnvAt
  split
  · exact ⟨i, rfl⟩
  · split
    · rename_i hlt
      rw [ErasedTy.reflectSlot_shiftTypes, List.getElem?_eq_getElem hlt, Option.getD_some]
      obtain ⟨j, hj⟩ := hts _ (List.getElem_mem hlt)
      rw [hj]
      exact ⟨if j < 0 then j else j + c, rfl⟩
    · exact ⟨_, rfl⟩

private theorem SortSlot.substTypeAt_tvars_fixed {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j) (r : SortSlot) (s : «Sort») :
    r.substTypeAt c ts = .fixed s ↔ r = .fixed s := by
  cases r with
  | fixed _ => exact Iff.rfl
  | unobserved => exact Iff.rfl
  | tvar i =>
    obtain ⟨j, hj⟩ := SortSlot.substTypeAt_tvars hts (c := c) i
    rw [hj]
    constructor <;> intro h <;> cases h

private theorem viewSort_none_of_tvars {ts : List ErasedTy} (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j) :
    ∀ e ∈ ts, e.reflectSlot.viewSort = none := fun e he => by
  obtain ⟨j, hj⟩ := hts e he
  rw [hj]; rfl

/-- 型変数だけを置く代入は、部分の観測と形を変えない。 -/
theorem SigMapObserves.substTypeAt_tvars {c : Nat} {ts : List ErasedTy} (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j) :
    SigMapObserves (SymbolSig.substTypeAt c ts) where
  view := (SigMapAgrees.substTypeAt_of SymbolModel.empty (viewSort_none_of_tvars hts)).view
  result sig s := SortSlot.substTypeAt_tvars_fixed hts sig.result s

private theorem SymbolModel.empty_substTypeAt_tvars {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j) : SymbolModel.empty.substTypeAt c ts = SymbolModel.empty := by
  unfold SymbolModel.substTypeAt
  congr 1
  funext i
  obtain ⟨j, hj⟩ := SortSlot.substTypeAt_tvars hts (c := c) i
  change ((SortSlot.tvar i).substTypeAt c ts).resolve SymbolModel.empty = none
  rw [hj]; rfl

theorem Term.observe_substTypeAt_tvars {c : Nat} {ts : List ErasedTy} (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j)
    (η : ObservationEnvModel) (t : Term) : (t.substTypeAt c ts).observe η = t.observe η :=
  Term.observe_mapSigs (SigMapObserves.substTypeAt_tvars hts) η t

theorem Pred.evalClosed_substTypeAt_tvars {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, ∃ j, e.reflectSlot = .tvar j) (p : Pred) :
    (p.substTypeAt c ts).evalClosed = p.evalClosed :=
  Pred.evalClosed_mapSigs (SigMapObserves.substTypeAt_tvars hts) (by
    have h := SigMapAgrees.substTypeAt_of SymbolModel.empty (c := c) (viewSort_none_of_tvars hts)
    rwa [SymbolModel.empty_substTypeAt_tvars hts] at h) p

/-! ## 空のモデルで読めない位置だけを置く代入と閉じた評価

型変数だけを置く代入の結果は、観測の無い型（`.other`）を置く代入にも広がる。代入先の sort の位置が空のモデルで sort に
読めない（型変数か `unobserved`）なら、代入は固定の sort の位置を新しく作らず、見方も変えない。 -/

private theorem SortSlot.substTypeAt_unresolved {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) (i : Nat) :
    ((SortSlot.tvar i).substTypeAt c ts).resolve SymbolModel.empty = none := by
  show (ErasedTy.typeEnvAt c ts i).reflectSlot.resolve SymbolModel.empty = none
  unfold ErasedTy.typeEnvAt
  split
  · rfl
  · split
    · rename_i hlt
      rw [ErasedTy.reflectSlot_shiftTypes, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hj := hts _ (List.getElem_mem hlt)
      revert hj
      generalize (ts[i - c]'hlt).reflectSlot = r
      intro hj
      cases r with
      | fixed _ => simp [SortSlot.resolve] at hj
      | tvar _ => rfl
      | unobserved => rfl
    · rfl

private theorem SortSlot.substTypeAt_unresolved_fixed {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) (r : SortSlot) (s : «Sort») :
    r.substTypeAt c ts = .fixed s ↔ r = .fixed s := by
  cases r with
  | fixed _ => exact Iff.rfl
  | unobserved => exact Iff.rfl
  | tvar i =>
    have h := SortSlot.substTypeAt_unresolved hts (c := c) i
    constructor
    · intro he
      rw [he] at h
      simp [SortSlot.resolve] at h
    · intro he
      cases he

private theorem viewSort_none_of_unresolved {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) :
    ∀ e ∈ ts, e.reflectSlot.viewSort = none := fun e he => by
  have h := hts e he
  revert h
  generalize e.reflectSlot = r
  intro h
  cases r with
  | fixed _ => simp [SortSlot.resolve] at h
  | tvar _ => rfl
  | unobserved => rfl

/-- 空のモデルで読めない位置だけを置く代入は、部分の観測と形を変えない。 -/
theorem SigMapObserves.substTypeAt_unresolved {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) :
    SigMapObserves (SymbolSig.substTypeAt c ts) where
  view := (SigMapAgrees.substTypeAt_of SymbolModel.empty (viewSort_none_of_unresolved hts)).view
  result sig s := SortSlot.substTypeAt_unresolved_fixed hts sig.result s

private theorem SymbolModel.empty_substTypeAt_unresolved {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) :
    SymbolModel.empty.substTypeAt c ts = SymbolModel.empty := by
  unfold SymbolModel.substTypeAt
  congr 1
  funext i
  exact SortSlot.substTypeAt_unresolved hts (c := c) i

theorem Term.observe_substTypeAt_unresolved {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none)
    (η : ObservationEnvModel) (t : Term) : (t.substTypeAt c ts).observe η = t.observe η :=
  Term.observe_mapSigs (SigMapObserves.substTypeAt_unresolved hts) η t

theorem Pred.evalClosed_substTypeAt_unresolved {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) (p : Pred) :
    (p.substTypeAt c ts).evalClosed = p.evalClosed :=
  Pred.evalClosed_mapSigs (SigMapObserves.substTypeAt_unresolved hts) (by
    have h := SigMapAgrees.substTypeAt_of SymbolModel.empty (c := c) (viewSort_none_of_unresolved hts)
    rwa [SymbolModel.empty_substTypeAt_unresolved hts] at h) p

/-- 閉じた評価の成功（`Entails.closed` の前提の形）は、空のモデルで読めない位置だけを置く代入の後も成り立つ。 -/
theorem Pred.evalClosed_true_substTypeAt_unresolved {c : Nat} {ts : List ErasedTy}
    (hts : ∀ e ∈ ts, e.reflectSlot.resolve SymbolModel.empty = none) {p : Pred} (h : p.evalClosed = some true) :
    (p.substTypeAt c ts).evalClosed = some true := by
  rw [Pred.evalClosed_substTypeAt_unresolved hts, h]

/-! ## 型変数の位置に合う項の sort -/

/-- 型変数 `k` の位置に合う項（同じ型変数の位置の変数か、結果が型変数 `k` の記号の適用。`Term.SlotIn`）は、
環境が表に合い、割当が `k` を sort `s` に読むなら、sort `s` の観測を持つ。記号の適用の引数の観測は問わない。 -/
theorem Term.interpret_sort_of_slotIn_tvar {S : List SortSlot} {t : Term} {k : Nat} {ι : SymbolModel}
    {η : ObservationEnvModel} {s : «Sort»} (ht : t.SlotIn S (.tvar k)) (hη : η.WellSorted ι S)
    (hk : ι.tvarSort k = some s) : ∃ o, t.interpret ι η = some o ∧ o.sort = s := by
  rcases ht with ⟨i, rfl, hi⟩ | ⟨g, sig, xs, rfl, hr⟩
  · exact hη i (.tvar k) s hi hk
  · simp only [Term.interpret, hr, SortSlot.resolve, hk]
    cases ι.applyRef g sig (symArgs ι η sig.arguments xs) with
    | none => exact ⟨_, rfl, Observation.default_sort s⟩
    | some o =>
      by_cases h : o.sort = s
      · exact ⟨o, by simp [Observation.alignTo, h], h⟩
      · exact ⟨_, by simp [Observation.alignTo, h], Observation.default_sort s⟩

end Benitoite.Release.Refinement
