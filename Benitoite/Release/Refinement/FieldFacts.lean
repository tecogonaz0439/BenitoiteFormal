import Benitoite.Release.Refinement.FieldRelations

/-! # 構成子の欄とパターン束縛の等号 -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 左から数えた生の束縛位置と、そこへ至る構成子の欄の列。 -/
inductive BinderPath : Pat → Nat → List FieldRef → Prop where
  | var : BinderPath .var 0 []
  | con {c ps j p i route ref} : ps[j]? = some p → ref.constructor = c →
      ref.position = j → BinderPath p i route →
      BinderPath (.con c ps) (Pat.bindersList (ps.take j) + i) (ref :: route)

/-- リストのパターンの要素の位置。前から数えるか、後ろから数えるか。 -/
inductive ListIndex where
  | front (n : Nat)
  | back (n : Nat)

/-- リストの要素と残りの部分への束縛のつながり。 -/
inductive ListLinkKind where
  | element (index : ListIndex)
  | rest (before after : Nat)

/-- 束縛位置、欄の経路、測度と構成子の判定の有限列。 -/
structure FieldLink where
  slot : Nat
  raw : Nat
  route : List FieldRef
  measure : Option Measure
  constructors : List ConName := []
  listKind : Option ListLinkKind := none
  elementSort : «Sort» := .integer
  /-- 要素が data のとき、`listAt` の署名に持たせる data の名前と消した型引数。 -/
  elementData : Option (DataName × ErasedTyList) := none

/-- 経路の最後に宣言した欄の sort。 -/
def FieldLink.sort (link : FieldLink) : «Sort» :=
  match link.listKind with
  | some (.element _) => link.elementSort
  | some (.rest _ _) => .list
  | none => ((link.route.getLast?).map FieldRef.result).getD .integer

def ListLinkKind.readVal (kind : ListLinkKind) (v : Val) : Option Val :=
  match kind, v with
  | .element (.front i), .list elems => elems[i]?
  | .element (.back k), .list elems =>
      if k ≤ elems.length then elems[elems.length - k]? else none
  | .rest before after, .list elems =>
      if before + after ≤ elems.length then
        some (.list ((elems.drop before).take (elems.length - (before + after))))
      else none
  | _, _ => none

/-- リストのパターンでの、生の束縛位置と要素・残りの位置の整合。 -/
def ListLinkKind.Valid (kind : ListLinkKind) (before : List Pat) (rest : Option ListRest)
    (after : List Pat) (raw : Nat) : Prop :=
  match kind with
  | .element (.front i) =>
      before[i]? = some .var ∧ raw = Pat.bindersList (before.take i)
  | .element (.back k) =>
      ∃ j, k = after.length - j ∧ after[j]? = some .var ∧
        raw = Pat.bindersList before + (rest.map ListRest.binders).getD 0 +
          Pat.bindersList (after.take j)
  | .rest b a =>
      b = before.length ∧ a = after.length ∧ rest = some .bind ∧
        raw = Pat.bindersList before ∧ 0 < before.length + after.length

/-- 独立の意味論的前提を置かず、パターンとslotsだけで経路を検査する。 -/
def FieldLink.Valid (alts : List Alt) (n : Nat) (link : FieldLink) : Prop :=
  match link.listKind with
  | none =>
    ∃ alt, alts = [alt] ∧ (∃ c ps, alt.pat = .con c ps) ∧
      link.slot < n ∧ alt.slots[link.slot]? = some link.raw ∧
      BinderPath alt.pat link.raw link.route ∧ link.route ≠ [] ∧
      FieldRelation.Valid link.sort link.constructors link.measure
  | some kind =>
    ∃ alt before rest after, alts = [alt] ∧ alt.pat = .list before rest after ∧
      link.slot < n ∧ alt.slots[link.slot]? = some link.raw ∧
      ListLinkKind.Valid kind before rest after link.raw ∧
      (match kind with
       | .element _ => FieldRelation.Valid link.sort link.constructors none ∧
           (listAtSig link.sort link.elementData).WellFormed
       | .rest _ _ => True)

theorem FieldLink.Valid.slot_lt {alts n} {link : FieldLink} (h : link.Valid alts n) : link.slot < n := by
  unfold FieldLink.Valid at h
  split at h
  · rcases h with ⟨_, _, _, hs, _, _, _, _⟩
    exact hs
  · rcases h with ⟨_, _, _, _, _, _, hs, _, _, _⟩
    exact hs

private theorem ListLinkKind.Valid.nonempty {kind : ListLinkKind} {before after : List Pat}
    {rest : Option ListRest} {raw : Nat}
    (h : kind.Valid before rest after raw) : 0 < before.length + after.length := by
  cases kind with
  | element idx =>
    cases idx with
    | front i =>
      simp only [ListLinkKind.Valid] at h
      have hi := (List.getElem?_eq_some_iff.mp h.1).1
      omega
    | back k =>
      simp only [ListLinkKind.Valid] at h
      obtain ⟨j, _, ha, _⟩ := h
      have hj := (List.getElem?_eq_some_iff.mp ha).1
      omega
  | rest b a =>
    simp only [ListLinkKind.Valid] at h
    exact h.2.2.2.2

def LinksValid (alts : List Alt) (n : Nat) (links : List FieldLink) : Prop :=
  ∀ link ∈ links, link.Valid alts n

def routeTerm (t : Term) : List FieldRef → Term
  | [] => t
  | r :: rs => routeTerm (.field r t) rs

def viewTerm (m : Option Measure) (t : Term) : Term :=
  match m with | none => t | some m => .measure m t

def receiverTerm (n : Nat) (t : Term) : Term :=
  termBind (fun i => some (.var (n+i))) t

def listIndexTerm (r : Term) : ListIndex → Term
  | .front k => .integer (Int.ofNat k)
  | .back k => .add (.measure .listLength r) (.neg (.integer (Int.ofNat k)))

@[simp] theorem listIndexTerm_bind (ν : ObservationEnv) (r : Term) (idx : ListIndex) :
    termBind ν (listIndexTerm r idx) = listIndexTerm (termBind ν r) idx := by
  cases idx <;> rfl

theorem termBind_listAtTerm_of (ν : ObservationEnv) (s : «Sort») (r i r' i' : Term)
    (hr : termBind? ν r = some r') (hi : termBind? ν i = some i')
    (data : Option (DataName × ErasedTyList) := none) :
    termBind ν (listAtTerm s r i data) = listAtTerm s r' i' data := by
  simp [listAtTerm, termBind_app, bindSlots, slotBind, hr, hi]

theorem termBind_listSliceTerm_of (ν : ObservationEnv) (r a b r' a' b' : Term)
    (hr : termBind? ν r = some r') (ha : termBind? ν a = some a')
    (hb : termBind? ν b = some b') :
    termBind ν (listSliceTerm r a b) = listSliceTerm r' a' b' := by
  simp [listSliceTerm, termBind_app, bindSlots, slotBind, hr, ha, hb]

def FieldLink.predicate (n : Nat) (t : Term) (link : FieldLink) : Pred :=
  match link.listKind with
  | none =>
    fieldRelation link.sort link.constructors link.measure (.var (n-1-link.slot))
      (routeTerm (receiverTerm n t) link.route)
  | some (.element idx) =>
    fieldRelation link.sort link.constructors none (.var (n-1-link.slot))
      (listAtTerm link.sort (receiverTerm n t) (listIndexTerm (receiverTerm n t) idx) link.elementData)
  | some (.rest before after) =>
    .obsEq .list (.var (n-1-link.slot))
      (listSliceTerm (receiverTerm n t) (.integer (Int.ofNat before))
        (.add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after)))))

def fieldFacts (n : Nat) (obs : Option Term) (links : List FieldLink) : List Pred :=
  match obs with | none => [] | some t => links.map (FieldLink.predicate n t)


@[simp] theorem routeTerm_bind (ν : ObservationEnv) (t : Term) (rs : List FieldRef) :
    termBind ν (routeTerm t rs) = routeTerm (termBind ν t) rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => exact ih (.field r t)

@[simp] theorem viewTerm_bind (ν : ObservationEnv) (m : Option Measure) (t : Term) :
    termBind ν (viewTerm m t) = viewTerm m (termBind ν t) := by
  cases m <;> rfl

/-- 束縛したn変数を固定する改名は、受け手をn個持ち上げる操作と可換である。 -/
theorem lift_receiver_rename (n : Nat) (ξ : Nat → Nat) (t : Term) :
    termBind (fun i => some (.var (upRen n ξ i)))
      (termBind (fun i => some (.var (n+i))) t) =
    termBind (fun i => some (.var (n+i)))
      (termBind (fun i => some (.var (ξ i))) t) := by
  rw [termBind_comp,termBind_comp]
  congr 1
  funext i
  simp [termBind?,upRen,Nat.not_lt.mpr (Nat.le_add_right n i),Nat.add_comm]

private theorem lift_receiver_upTerms (n : Nat) (ν : ObservationEnv) {t u : Term}
    (hobs : termBind? ν t = some u) :
    termBind (upTerms n ν) (receiverTerm n t) = receiverTerm n u := by
  rw [show receiverTerm n t = termBind (fun i => some (.var (n+i))) t from rfl]
  rw [show receiverTerm n u = termBind (fun i => some (.var (n+i))) u from rfl]
  rw [termBind_comp]
  have he : (fun i => (some (Term.var (n+i))).bind (termBind? (upTerms n ν))) =
      (fun i => (ν i).bind (termBind? (fun j => some (.var (n+j))))) := by
    funext i
    simp [upTerms, termBind?, Nat.not_lt.mpr (Nat.le_add_right n i), Nat.add_comm,
      map_rename_eq_bind]
  rw [he, ← termBind_comp]
  simp [termBind, hobs]

private theorem termBind?_eq_termBind_of_total {σ : ObservationEnv}
    (hσ : ∀ i, (σ i).isSome) (t : Term) :
    termBind? σ t = some (termBind σ t) := by
  cases t with
  | var i =>
    cases h : σ i with
    | none =>
      have hi := hσ i
      simp [h] at hi
    | some v => simp [termBind?, termBind, h]
  | _ => rfl

private theorem termBind?_nonvar {ν : ObservationEnv} {t : Term}
    (h : ∀ i, t ≠ .var i) : termBind? ν t = some (termBind ν t) := by
  cases t with
  | var i => exact (h i rfl).elim
  | _ => rfl

theorem termBind?_eq_some_of_termBind {σ : ObservationEnv} {r r' : Term}
    (h : termBind σ r = r') (hne : r' ≠ .integer 0) :
    termBind? σ r = some r' := by
  by_cases hv : ∃ i, r = .var i
  · rcases hv with ⟨i, rfl⟩
    cases hi : σ i with
    | none =>
      simp [termBind, termBind?, hi] at h
      exact (hne h.symm).elim
    | some t =>
      have ht : t = r' := by simpa [termBind, termBind?, hi] using h
      subst ht
      simp [termBind?, hi]
  · have hnv : termBind? σ r = some (termBind σ r) :=
      termBind?_nonvar (fun i hh => hv ⟨i, hh⟩)
    rw [hnv, h]

private theorem termBind?_receiver_rename (n : Nat) (ξ : Nat → Nat) (t : Term) :
    termBind? (fun i => some (.var (upRen n ξ i))) (receiverTerm n t) =
      some (receiverTerm n (termBind (fun i => some (.var (ξ i))) t)) := by
  rw [termBind?_eq_termBind_of_total (fun i => rfl)]
  exact congrArg some (lift_receiver_rename n ξ t)

private theorem termBind?_upTerms_receiver {ν : ObservationEnv} (n : Nat) {t u : Term}
    (hobs : termBind? ν t = some u) :
    termBind? (upTerms n ν) (receiverTerm n t) = some (receiverTerm n u) := by
  by_cases ht : ∃ i, t = .var i
  · rcases ht with ⟨i, rfl⟩
    have hi : ν i = some u := hobs
    have hshift : termBind (fun j => some (.var (j + n))) u =
        termBind (fun j => some (.var (n + j))) u := by
      have hfun : (fun j : Nat => some (Term.var (j + n))) =
          (fun j : Nat => some (Term.var (n + j))) := by
        funext j
        rw [Nat.add_comm j n]
      rw [hfun]
    have hlt : ¬ (n + i < n) := Nat.not_lt.mpr (Nat.le_add_right n i)
    have hsub : n + i - n = i := by omega
    simp only [receiverTerm, termBind?, termBind, upTerms, hlt, ↓reduceIte, hsub, hi,
      Option.map_some, Option.getD_some]
    exact congrArg some hshift
  · have hnon : ∀ i, t ≠ .var i := fun i h => ht ⟨i, h⟩
    have hnr : termBind? ν t = some (termBind ν t) := termBind?_nonvar hnon
    have hu : termBind ν t = u := by
      rw [hnr] at hobs
      exact Option.some.inj hobs
    subst hu
    have hnrR : ∀ i, receiverTerm n t ≠ .var i := by
      intro i h
      apply ht
      cases t <;> simp_all [receiverTerm, termBind?, termBind]
    rw [termBind?_nonvar (t := receiverTerm n t) hnrR]
    congr 1
    exact lift_receiver_upTerms n ν (t := t) hobs

private theorem termBind?_stop_slot (ν : ObservationEnv) (r : Term) (after : Nat) :
    termBind? ν (.add (.measure .listLength r) (.neg (.integer (Int.ofNat after)))) =
      some (termBind ν (.add (.measure .listLength r) (.neg (.integer (Int.ofNat after))))) :=
  termBind?_nonvar (fun i h => by cases h)

private theorem listPredicate_rename (n : Nat) (ξ : Nat → Nat) (t : Term) (link : FieldLink)
    (hs : link.slot < n) :
    predBind (fun i => some (.var (upRen n ξ i))) (FieldLink.predicate n t link) =
      FieldLink.predicate n (termBind (fun i => some (.var (ξ i))) t) link := by
  have hb : n - 1 - link.slot < n := by omega
  have hvar : termBind (fun i => some (.var (upRen n ξ i))) (.var (n - 1 - link.slot)) =
      .var (n - 1 - link.slot) := by
    simp only [termBind, termBind?, upRen, hb, ↓reduceIte, Option.getD_some]
  have hr : termBind (fun i => some (.var (upRen n ξ i))) (receiverTerm n t) =
      receiverTerm n (termBind (fun i => some (.var (ξ i))) t) :=
    lift_receiver_rename n ξ t
  have hrecSlot := termBind?_receiver_rename n ξ t
  cases hk : link.listKind with
  | none =>
    simp only [FieldLink.predicate, hk, fieldRelation_bind, hvar, routeTerm_bind, hr]
  | some kind =>
    cases kind with
    | element idx =>
      have hidxSlot : termBind? (fun i => some (.var (upRen n ξ i)))
          (listIndexTerm (receiverTerm n t) idx) =
          some (termBind (fun i => some (.var (upRen n ξ i)))
            (listIndexTerm (receiverTerm n t) idx)) :=
        termBind?_nonvar (fun i h => by cases idx <;> simp [listIndexTerm] at h)
      simp only [FieldLink.predicate, hk, fieldRelation_bind, hvar]
      rw [termBind_listAtTerm_of (ν := fun i => some (.var (upRen n ξ i)))
        (s := link.sort) (r := receiverTerm n t)
        (i := listIndexTerm (receiverTerm n t) idx)
        (r' := receiverTerm n (termBind (fun i => some (.var (ξ i))) t))
        (i' := termBind (fun i => some (.var (upRen n ξ i)))
          (listIndexTerm (receiverTerm n t) idx)) hrecSlot hidxSlot link.elementData]
      rw [listIndexTerm_bind, hr]
    | rest before after =>
      have hstopSlot := termBind?_stop_slot (fun i => some (.var (upRen n ξ i)))
        (receiverTerm n t) after
      have hbefore : termBind? (fun i => some (.var (upRen n ξ i)))
          (.integer (Int.ofNat before)) = some (.integer (Int.ofNat before)) := rfl
      have hstopVal : termBind (fun i => some (.var (upRen n ξ i)))
          (.add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after)))) =
          .add (.measure .listLength (receiverTerm n (termBind (fun i => some (.var (ξ i))) t)))
            (.neg (.integer (Int.ofNat after))) := by
        simp [termBind_measure, termBind_add, termBind_neg, hr]
      simp only [FieldLink.predicate, hk, predBind, hvar]
      rw [termBind_listSliceTerm_of (ν := fun i => some (.var (upRen n ξ i)))
        (r := receiverTerm n t) (a := .integer (Int.ofNat before))
        (b := .add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after))))
        (r' := receiverTerm n (termBind (fun i => some (.var (ξ i))) t))
        (a' := .integer (Int.ofNat before))
        (b' := termBind (fun i => some (.var (upRen n ξ i)))
          (.add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after)))))
        hrecSlot hbefore hstopSlot, hstopVal]

private theorem listPredicate_upTerms (n : Nat) (ν : ObservationEnv) (t u : Term)
    (link : FieldLink) (hs : link.slot < n) (hobs : termBind? ν t = some u) :
    predBind (upTerms n ν) (FieldLink.predicate n t link) =
      FieldLink.predicate n u link := by
  have hb : n - 1 - link.slot < n := by omega
  have hvar : termBind (upTerms n ν) (.var (n - 1 - link.slot)) =
      .var (n - 1 - link.slot) := by
    simp only [termBind, termBind?, upTerms, hb, ↓reduceIte, Option.getD_some]
  have hr : termBind (upTerms n ν) (receiverTerm n t) = receiverTerm n u :=
    lift_receiver_upTerms n ν hobs
  have hrecSlot := termBind?_upTerms_receiver n hobs
  cases hk : link.listKind with
  | none =>
    simp only [FieldLink.predicate, hk, fieldRelation_bind, hvar, routeTerm_bind, hr]
  | some kind =>
    cases kind with
    | element idx =>
      have hidxSlot : termBind? (upTerms n ν) (listIndexTerm (receiverTerm n t) idx) =
          some (termBind (upTerms n ν) (listIndexTerm (receiverTerm n t) idx)) :=
        termBind?_nonvar (fun i h => by cases idx <;> simp [listIndexTerm] at h)
      simp only [FieldLink.predicate, hk, fieldRelation_bind, hvar]
      rw [termBind_listAtTerm_of (ν := upTerms n ν) (s := link.sort)
        (r := receiverTerm n t) (i := listIndexTerm (receiverTerm n t) idx)
        (r' := receiverTerm n u)
        (i' := termBind (upTerms n ν) (listIndexTerm (receiverTerm n t) idx))
        hrecSlot hidxSlot link.elementData]
      rw [listIndexTerm_bind, hr]
    | rest before after =>
      have hstopSlot := termBind?_stop_slot (upTerms n ν) (receiverTerm n t) after
      have hbefore : termBind? (upTerms n ν) (.integer (Int.ofNat before)) =
          some (.integer (Int.ofNat before)) := rfl
      have hstopVal : termBind (upTerms n ν)
          (.add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after)))) =
          .add (.measure .listLength (receiverTerm n u)) (.neg (.integer (Int.ofNat after))) := by
        simp [termBind_measure, termBind_add, termBind_neg, hr]
      simp only [FieldLink.predicate, hk, predBind, hvar]
      rw [termBind_listSliceTerm_of (ν := upTerms n ν)
        (r := receiverTerm n t) (a := .integer (Int.ofNat before))
        (b := .add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after))))
        (r' := receiverTerm n u) (a' := .integer (Int.ofNat before))
        (b' := termBind (upTerms n ν)
          (.add (.measure .listLength (receiverTerm n t)) (.neg (.integer (Int.ofNat after)))))
        hrecSlot hbefore hstopSlot, hstopVal]

theorem fieldFacts_rename {n obs alts links} (valid : LinksValid alts n links) (ξ : Nat → Nat) :
    (fieldFacts n obs links).map (predBind (fun i => some (.var (upRen n ξ i)))) =
      fieldFacts n (obs.map (termBind (fun i => some (.var (ξ i))))) links := by
  cases obs with
  | none => rfl
  | some t =>
    simp only [fieldFacts,List.map_map,Option.map_some]
    apply List.map_congr_left
    intro link hl
    have hs : link.slot < n := FieldLink.Valid.slot_lt (valid link hl)
    simp only [Function.comp_def]
    exact listPredicate_rename n ξ t link hs

/-- 改名後の事実の適格性を、観測と宣言の移送から導く。 -/
theorem FactsWF.rename_fields {P C Γ Δ n obs alts links ξ}
    (valid : LinksValid alts n links)
    (hw : FactsWF P C Γ (fieldFacts n obs links))
    (hs : Term.ImagesSorted Γ Δ (fun i => some (.var (upRen n ξ i))))
    (hr : Term.ImageReferences Γ Δ (fun i => some (.var (upRen n ξ i))))
    (hd : DeclarationImages P C Γ Δ (fun i => some (.var (upRen n ξ i)))) :
    FactsWF P C Δ (fieldFacts n (obs.map (termBind (fun i => some (.var (ξ i))))) links) := by
  rw [←fieldFacts_rename valid ξ]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (hw q hq).map hs hr hd

@[simp] theorem fieldFacts_empty (n : Nat) (obs : Option Term) : fieldFacts n obs [] = [] := by
  cases obs <;> rfl

theorem LinksValid.zero_eq_nil {alts links} (h : LinksValid alts 0 links) : links = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro link hl
  have hs := FieldLink.Valid.slot_lt (h link hl)
  omega

/-- 型付きの観測の置換が成功すれば、欄の事実も同じ置換と可換である。 -/
theorem fieldFacts_bind_of_some {n obs alts links ν u}
    (valid : LinksValid alts n links) (hobs : obs.bind (termBind? ν) = some u) :
    (fieldFacts n obs links).map (predBind (upTerms n ν)) =
      fieldFacts n (some u) links := by
  cases obs with
  | none => cases hobs
  | some t =>
    change termBind? ν t = some u at hobs
    simp only [fieldFacts,List.map_map,Option.some.injEq]
    apply List.map_congr_left
    intro link hl
    have hs : link.slot < n := FieldLink.Valid.slot_lt (valid link hl)
    simp only [Function.comp_def]
    exact listPredicate_upTerms n ν t u link hs hobs

/-- 非空の欄の経路があれば、根の構成子の観測も経路条件から型付けされる。 -/
theorem LinksValid.root_sorted {P C Γ obs alts n links link}
    (valid : LinksValid alts n links) (hl : link ∈ links)
    (hw : FactsWF P C Γ (pathFacts obs (matchedTests alts ++ excludedTests alts)))
    {t : Term} (ho : obs = some t) : ∃ s, t.HasSort Γ s := by
  have hvalid := valid link hl
  unfold FieldLink.Valid at hvalid
  cases hk : link.listKind with
  | none =>
    simp only [hk] at hvalid
    obtain ⟨alt,ha,⟨c,ps,hp⟩,_,_,_,_,_⟩ := hvalid
    subst alts
    cases alt with
    | mk pat slots =>
      change pat = .con c ps at hp
      subst pat
      subst obs
      exact ⟨.data, (hw (.constructorIs t c)
        (by simp [pathFacts,matchedTests,patternTest?,PathTest.predicate])).sorted⟩
  | some kind =>
    simp only [hk] at hvalid
    obtain ⟨alt,before,rest,after,ha,hp,_,_,hkind,_⟩ := hvalid
    subst alts
    cases alt with
    | mk pat slots =>
      change pat = .list before rest after at hp
      subst pat
      subst obs
      have hne : 0 < before.length + after.length := ListLinkKind.Valid.nonempty hkind
      have hpatt : patternTest? (.list before rest after) = some .nonempty := by
        cases before with
        | nil =>
          cases after with
          | nil => simp_all [nonemptyPattern]
          | cons _ _ => simp [patternTest?, nonemptyPattern]
        | cons _ _ =>
          cases after <;> simp [patternTest?, nonemptyPattern]
      have htest : PathTest.nonempty ∈
          matchedTests [Alt.mk (.list before rest after) slots] := by
        simp [matchedTests, hpatt]
      have hmem : (PathTest.nonempty.predicate t) ∈
          pathFacts (some t) (matchedTests [Alt.mk (.list before rest after) slots] ++
            excludedTests [Alt.mk (.list before rest after) slots]) := by
        simp only [pathFacts, List.map_append]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, htest, rfl⟩)
      exact PathTest.root_sorted (hw _ hmem).sorted

/-- 根の型付き観測から、部分的な値置換での事実の可換性を得る。 -/
theorem fieldFacts_bind {P C Γ Δ n obs alts links ν}
    (valid : LinksValid alts n links)
    (hw : FactsWF P C Γ (pathFacts obs (matchedTests alts ++ excludedTests alts)))
    (hs : Term.ImagesSorted Γ Δ ν) (hr : Term.ImageReferences Γ Δ ν) :
    (fieldFacts n obs links).map (predBind (upTerms n ν)) =
      fieldFacts n (obs.bind (termBind? ν)) links := by
  cases links with
  | nil =>
    have empty : ∀ o : Option Term, fieldFacts n o [] = [] := by intro o; cases o <;> rfl
    simp only [empty,List.map_nil]
  | cons link links =>
    cases obs with
    | none => rfl
    | some t =>
      obtain ⟨s, hsort⟩ := valid.root_sorted List.mem_cons_self hw rfl
      obtain ⟨u,hu,_⟩ := Term.hasSort_bind hsort ν hs hr
      exact (fieldFacts_bind_of_some (obs := some t) valid hu).trans (by rw [show (some t).bind (termBind? ν) = some u from hu])


end
end Benitoite.Release.Refinement
