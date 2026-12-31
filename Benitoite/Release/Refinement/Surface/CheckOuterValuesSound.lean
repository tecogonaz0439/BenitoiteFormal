import Benitoite.Release.Refinement.Surface.CheckOuterValuesFree
import Benitoite.Release.Refinement.ValueSlotStable

namespace Benitoite.Release.Refinement.Surface.CheckOuterValues
open CheckSubtyping

/-- 保持条件は元の層に対する全称判定であり、スロットの列挙順に依らない。 -/
theorem retainableLayer_perm {xs ys : List Slot} (h : xs.Perm ys) (p : Pred) :
    retainableLayer xs p = retainableLayer ys p := by
  apply Bool.eq_iff_iff.mpr
  simp only [retainableLayer, List.all_eq_true]
  exact ⟨fun hx s hs => hx s (h.mem_iff.mpr hs), fun hy s hs => hy s (h.mem_iff.mp hs)⟩

theorem transferLayer_source (a : Ty) (p : Pred) (xs : List Slot) :
    (transferLayer a p xs).2.source = .refined a p := by
  cases xs with
  | nil => rfl
  | cons s xs =>
      simp only [transferLayer, LeCertificate.source]
      split <;> rfl

theorem transferLayer_target (a : Ty) (p : Pred) (xs : List Slot) :
    (transferLayer a p xs).2.target = .refined a (transferLayer a p xs).1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons s xs ih => exact ih (transferred s p)

theorem closeLayers_source (xs : List Slot) (a : Ty) :
    (closeLayers xs a).2.source = a := by
  cases a <;> try rfl
  case refined a p =>
    simp only [closeLayers]
    split
    · exact congrArg (fun t => Ty.refined t p) (closeLayers_source xs a)
    · rfl
  termination_by a

theorem closeLayers_target (xs : List Slot) (a : Ty) :
    (closeLayers xs a).2.target = (closeLayers xs a).1 := by
  cases a <;> try rfl
  case refined a p =>
    simp only [closeLayers]
    split
    · rfl
    · exact closeLayers_target xs a
  termination_by a

theorem closeLayers_core (xs : List Slot) (a : Ty) :
    (closeLayers xs a).1.core = a.core := by
  cases a <;> try rfl
  case refined a p =>
    simp only [closeLayers]
    split <;> exact closeLayers_core xs a
  termination_by a

/-- 型と案内の両端は、同じ一つの成功の分岐から決まる。 -/
theorem outerValues_endpoints {D n types terms a result cert}
    (h : outerValues? D n types terms a = some (result,cert)) :
    cert.source = a ∧ cert.target = result.shiftV n 0 := by
  unfold outerValues? at h
  split at h
  · cases h
    exact ⟨closeLayers_source _ _,rfl⟩
  · split at h
    · split at h
      · cases h
        exact ⟨rfl,rfl⟩
      · cases h
    · cases h

/-- 独立した部分型の検査を通った案内だけを、既存の宣言的な判断へ接続する。 -/
theorem outerValues_sound {D n types terms a result cert atoms P Γ Φ limit}
    (h : outerValues? D n types terms a = some (result,cert))
    (support : cert.Supported atoms)
    (checked : cert.check atoms P Γ Φ limit = true) :
    Ty.LeQ P L A Γ Φ a (result.shiftV n 0) := by
  have ends := outerValues_endpoints h
  rw [← ends.1, ← ends.2]
  exact LeCertificate.sound support checked

/-- 実際のスロット列の番号は元の各位置に対して一意である。 -/
theorem slots_unique (D : Declarations) (n : Nat) (types : List Ty) (terms : List (Option Term))
    {a b : Slot} (ha : a ∈ slots D n types terms) (hb : b ∈ slots D n types terms)
    (hi : a.index = b.index) : a = b := by
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨y,j⟩,hy,rfl⟩ := List.mem_map.mp hb
  have hij : i = j := Nat.add_right_cancel hi
  subst j
  have hx := List.mem_zipIdx_iff_getElem?.mp hx
  have hy := List.mem_zipIdx_iff_getElem?.mp hy
  have hxy : x = y := Option.some.inj (hx.symm.trans hy)
  subst y
  rfl

/-- 実際のスロット列を並べ替えても、同時置換の像は変わらない。 -/
theorem simultaneousImage_perm {xs ys : List Slot} (h : xs.Perm ys)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, a.index = b.index → a = b) :
    simultaneousImage xs = simultaneousImage ys := by
  funext i
  cases hx : xs.find? (fun slot => slot.index == i) with
  | none =>
      have hy : ys.find? (fun slot => slot.index == i) = none := by
        apply List.find?_eq_none.mpr
        intro s hs
        exact List.find?_eq_none.mp hx s (h.mem_iff.mpr hs)
      simp only [simultaneousImage,hx,hy]
  | some a =>
      cases hy : ys.find? (fun slot => slot.index == i) with
      | none =>
          exact False.elim (List.find?_eq_none.mp hy a
            (h.mem_iff.mp (List.mem_of_find?_eq_some hx)) (List.find?_some (p := fun (slot : Slot) => slot.index == i) hx))
      | some b =>
          have hai : a.index = i := by simpa using (List.find?_some (p := fun (slot : Slot) => slot.index == i) hx)
          have hbi : b.index = i := by simpa using (List.find?_some (p := fun (slot : Slot) => slot.index == i) hy)
          have hab := unique a (List.mem_of_find?_eq_some hx) b
            (h.mem_iff.mpr (List.mem_of_find?_eq_some hy)) (hai.trans hbi.symm)
          simp only [simultaneousImage,hx,hy,hab]

theorem replaceLayer_slots_perm (D : Declarations) (n : Nat) (types : List Ty)
    (terms : List (Option Term)) {xs : List Slot} (h : (slots D n types terms).Perm xs) (p : Pred) :
    replaceLayer (slots D n types terms) p = replaceLayer xs p := by
  unfold replaceLayer
  rw [simultaneousImage_perm h (fun _ ha _ hb hi => slots_unique D n types terms ha hb hi)]

end Benitoite.Release.Refinement.Surface.CheckOuterValues

namespace Benitoite.Release.Refinement.ValueSlot

theorem replacePred_self (i : Nat) (p : Pred) : replacePred i (.var i) p = p := by
  unfold replacePred
  have hi : image i (.var i) = fun j => some (.var j) := by
    funext j
    unfold image
    split <;> simp_all
  rw [hi,predBind_id]

/-- 保持条件と二つの既存の前提から、生成した移送の葉を必ずraw検査できる。 -/
theorem transferCheck_complete {facts s cs i p u}
    (retained : retainableAt s cs i p = true)
    (source : hasPremise facts p = true)
    (relation : hasPremise facts (fieldRelation s cs none (.var i) u) = true) :
    transferCheck facts s cs i p u (replacePred i u p) = true := by
  unfold transferCheck
  split
  · next he =>
      have hu : u = .var i := (termEq_spec _ _).mp he
      subst u
      simp only [replacePred_self,source,(predEq_spec p p).mpr rfl,Bool.and_self]
  · simp only [retained,source,relation,(predEq_spec _ _).mpr rfl,Bool.and_self]

theorem hasPremise_mem {facts : List Pred} {p : Pred} (h : p ∈ facts) :
    hasPremise facts p = true := by
  simp only [hasPremise, List.all_eq_true, List.any_eq_true]
  intro atom ha
  exact ⟨atom, List.mem_flatMap.mpr ⟨p,h,ha⟩, (predEq_spec _ _).mpr rfl⟩

/-- 構文条件を満たす層の証明書の生成は、含意探索の成功を条件にしない。 -/
theorem transferLeaf_check {L A S facts s cs i p u}
    (retained : retainableAt s cs i p = true)
    (source : hasPremise facts p = true)
    (relation : hasPremise facts (fieldRelation s cs none (.var i) u) = true) :
    (Certificate.leaf ⟨replacePred i u p, .valueSlotTransfer s cs i p,[u],[]⟩).check L A S
      facts (replacePred i u p) = true := by
  simp only [Certificate.check, PreparedLeaf.checkRaw, List.isEmpty_nil, Bool.true_and, (predEq_spec _ _).mpr rfl]
  exact transferCheck_complete retained source relation

/-- 元の層とRが前提列にある全入力で、探索・外部証明書なしに葉を生成できる。 -/
theorem transferLeaf_complete {L A S} (facts : List Pred) (s : «Sort») (cs : List ConName)
    (i : Nat) (p : Pred) (u : Term) (retained : retainableAt s cs i p = true) :
    (Certificate.leaf ⟨replacePred i u p, .valueSlotTransfer s cs i p,[u],[]⟩).check L A S
      (p :: fieldRelation s cs none (.var i) u :: facts) (replacePred i u p) = true :=
  transferLeaf_check retained (hasPremise_mem (by simp)) (hasPremise_mem (by simp))

mutual
  private theorem term_varsTrue (t : Term) : t.VarsIn (fun _ => True) := by
    cases t <;> simp only [Term.VarsIn]
    all_goals first
      | trivial
      | exact term_varsTrue _
      | exact ⟨term_varsTrue _,term_varsTrue _⟩
      | exact slots_varsTrue _
      | exact ⟨slots_varsTrue _,slots_varsTrue _⟩
  private theorem slot_varsTrue (o : Option Term) : varsInSlot (fun _ => True) o := by
    cases o with
    | none => trivial
    | some t => exact term_varsTrue t
  private theorem slots_varsTrue (os : List (Option Term)) : varsInSlots (fun _ => True) os := by
    cases os with
    | nil => trivial
    | cons o os => exact ⟨slot_varsTrue o,slots_varsTrue os⟩
end

/-- 実際のslotの像はn+1だけ持ち上げるため、selfと他の元のslotを全て避ける。 -/
theorem lifted_image_free (n j : Nat) (t : Term) (hj : j ≤ n) :
    termFree j (termBind (fun i => some (.var (i+n+1))) t) = true := by
  apply decide_eq_true
  apply Term.varsIn_termBind (term_varsTrue t)
  intro i _ u hu
  cases hu
  change i+n+1 ≠ j
  omega

end Benitoite.Release.Refinement.ValueSlot
