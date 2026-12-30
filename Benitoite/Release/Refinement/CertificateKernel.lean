import Benitoite.Release.Refinement.CertificateData
import Benitoite.Release.Refinement.RefutationSound
import Benitoite.Release.Refinement.EqCertificate
import Benitoite.Release.Refinement.ConjunctionMeaning

/-! # 論理の導出や型付けに依存しない証明書の検査 -/
namespace Benitoite.Release.Refinement

private theorem predicates_eq {as bs : List Pred} : List.isEqv as bs predEq = true ↔ as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp only [List.isEqv_cons_cons, Bool.and_eq_true, predEq_spec, ih, List.cons.injEq]

def Certificate.check (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (Φ : List Pred) (goal : Pred) :
    Certificate → Bool
  | .use i => match Φ[i]? with | some p => predEq p goal | none => false
  | .leaf l => predEq l.predicate goal && l.checkRaw L A S Φ
  | .substitute p t u eq c mode => predEq goal (p.open u) && eq.checkRaw Φ mode t u &&
      rewritePosition p mode && c.check L A S Φ (p.open t)
  | .consume c => match Φ with
    | .and p q :: rest => c.check L A S (p::q::rest) goal | _ => false
  | .cases l r => match Φ with
    | .or p q :: rest => l.check L A S (p::rest) goal && r.check L A S (q::rest) goal | _ => false
  | .discard c => match Φ with | _::rest => c.check L A S rest goal | [] => false
  | .refute r =>
      let premise := Pred.ofConjuncts (Φ.flatMap Pred.conjuncts)
      let keys := (Certificate.refute r).keys premise goal
      match normalize keys (.and premise (.not goal)) false with
      | some q => CertificateKernel.refute L A S keys [q] [] r
      | none => false
  | .andGoal p q l r => predEq goal (.and p q) && l.check L A S Φ p && r.check L A S Φ q
  | .withProjection allow premises conclusion proof =>
      List.isEqv (Φ.flatMap Pred.conjuncts) (premises.flatMap Pred.conjuncts) predEq &&
        predEq goal conclusion &&
        (proof.check L A S premises conclusion ||
          proof.check L A S (premises.map (IntegerProjection.predicate allow))
            (IntegerProjection.predicate allow conclusion))

theorem Certificate.sound_at {L : LogicDefs} {A : ResultScope} {S : List SortSlot} {Φ : List Pred} {goal : Pred}
    {c : Certificate} (h : c.check L A S Φ goal = true) (ν : ObservationEnv) (η : ObservationEnvModel)
    (hK : ReflectLeavesHold L A S ι ν η) (facts : ∀ p ∈ Φ, (predBind ν p).interpret ι η = true) :
    (predBind ν goal).interpret ι η = true := by
  induction c generalizing Φ goal with
  | use i =>
    unfold check at h
    split at h
    · rename_i p hi
      rw [← (predEq_spec p goal).mp h]
      exact facts p (List.mem_of_getElem? hi)
    · cases h
  | leaf l =>
    simp only [check, Bool.and_eq_true] at h
    rw [← (predEq_spec l.predicate goal).mp h.1]
    exact PreparedLeaf.raw_sound_at h.2 ν η hK facts
  | substitute p t u eq c mode ih =>
    simp only [check, Bool.and_eq_true] at h
    rw [(predEq_spec goal (p.open u)).mp h.1.1.1]
    rw [← EqProof.substitute_sound_at h.1.1.2 h.1.2 ν η facts]
    exact ih h.2 facts
  | consume c ih =>
    cases Φ with
    | nil => simp [check] at h
    | cons p rest =>
      cases p <;> simp only [check, Bool.false_eq_true] at h
      rename_i p q
      apply ih h
      intro a ha
      have hh := facts (.and p q) List.mem_cons_self
      simp only [predBind, Pred.interpret, Bool.and_eq_true] at hh
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hh.1
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hh.2
      · exact facts a (List.mem_cons_of_mem _ ha)
  | cases l r ihl ihr =>
    cases Φ with
    | nil => simp [check] at h
    | cons p rest =>
      cases p <;> simp only [check, Bool.false_eq_true] at h
      rename_i p q
      simp only [Bool.and_eq_true] at h
      have hh := facts (.or p q) List.mem_cons_self
      simp only [predBind, Pred.interpret, Bool.or_eq_true] at hh
      have extend (a : Pred) (ha : (predBind ν a).interpret ι η = true) :
          ∀ b ∈ a::rest, (predBind ν b).interpret ι η = true := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact facts b (List.mem_cons_of_mem _ hb)
      rcases hh with hp | hq
      · exact ihl h.1 (extend p hp)
      · exact ihr h.2 (extend q hq)
  | discard c ih =>
    cases Φ with
    | nil => simp [check] at h
    | cons p rest => exact ih h (fun a ha => facts a (List.mem_cons_of_mem p ha))
  | refute r =>
    unfold check at h
    dsimp only at h
    split at h
    · rename_i q hn
      cases hg : (predBind ν goal).interpret ι η with
      | true => rfl
      | false =>
        have hp := (Pred.interpret_ofConjuncts_at (ι := ι) (Φ.flatMap Pred.conjuncts) ν η).mpr (by
          intro p hp
          obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
          exact (Pred.interpret_conjuncts_at a ν η).mp (facts a ha) p hp)
        have ha : (predBind ν (.and (Pred.ofConjuncts (Φ.flatMap Pred.conjuncts)) (.not goal))).interpret ι η = true := by
          simp only [predBind, Pred.interpret, hp, hg, Bool.not_false, Bool.and_self]
        have hq := (normalize_holds_at (ι := ι) hn ν η).mpr ha
        exact False.elim (CertificateKernel.refute_sound_at h ν η hK (by
          intro a ha
          simp only [List.append_nil, List.mem_singleton] at ha
          subst a
          exact hq))
    · cases h

  | _ =>
    first
    | rename_i p q l r ihl ihr
      simp only [check, predEq_spec, Bool.and_eq_true] at h
      rw [h.1.1]
      simp only [predBind, Pred.interpret, Bool.and_eq_true]
      exact ⟨ihl h.1.2 facts, ihr h.2 facts⟩
    | rename_i allow premises conclusion proof ih
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, predicates_eq, predEq_spec] at h
      have original (source : Pred) (hs : source ∈ premises) :
          (predBind ν source).interpret ι η = true := by
        apply (Pred.interpret_conjuncts_at source ν η).mpr
        intro atom ha
        have member : atom ∈ premises.flatMap Pred.conjuncts := List.mem_flatMap.mpr ⟨source, hs, ha⟩
        rw [← h.1.1] at member
        obtain ⟨source, hs, ha⟩ := List.mem_flatMap.mp member
        exact (Pred.interpret_conjuncts_at source ν η).mp (facts source hs) atom ha
      rw [h.1.2]
      rcases h.2 with raw | projected
      · exact ih raw original
      · rw [← IntegerProjection.predicate_sound allow conclusion ν η]
        apply ih projected
        intro normalized hm
        obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
        rw [IntegerProjection.predicate_sound]
        exact original source hs


namespace CertificateKernel

def check (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (premise goal : Pred) (c : Certificate) : Bool :=
  c.check L A S premise.conjuncts goal

theorem implication_sound_at {L A S} {p q : Pred} {c : Certificate} (h : check L A S p q c = true) :
    ∀ (ν : ObservationEnv) (η : ObservationEnvModel), ReflectLeavesHold L A S ι ν η →
      (predBind ν p).interpret ι η = true → (predBind ν q).interpret ι η = true := by
  intro ν η hK hp
  exact Certificate.sound_at h ν η hK ((Pred.interpret_conjuncts_at p ν η).mp hp)

theorem implication_sound {L A S} {p q : Pred} {c : Certificate} (h : check L A S p q c = true) :
    ∀ η : ObservationEnvModel, ReflectLeavesHold L A S ι (fun i => some (.var i)) η →
      p.interpret ι η = true → q.interpret ι η = true := by
  intro η hK
  simpa only [predBind_id] using implication_sound_at h (fun i => some (.var i)) η hK

theorem check_sound {L A S} {premise goal : Pred} {c : Certificate} (h : check L A S premise goal c = true) :
    ∀ η : ObservationEnvModel, ReflectLeavesHold L A S ι (fun i => some (.var i)) η →
      (Pred.and premise (.not goal)).interpret ι η ≠ true := by
  intro η hK ha
  simp only [Pred.interpret, Bool.and_eq_true] at ha
  have ht := implication_sound (ι := ι) h η hK ha.1
  simp [ht] at ha

end CertificateKernel

/-! ## 空の表では、検査は範囲に依らない -/

/-- 空の表では、葉の検査は範囲に依らない。 -/
theorem PreparedLeaf.checkRaw_scope_nil (A A' : ResultScope) (S : List SortSlot)
    (Φ : List Pred) (l : PreparedLeaf) : l.checkRaw [] A S Φ = l.checkRaw [] A' S Φ := by
  unfold PreparedLeaf.checkRaw
  split <;> first | rfl | rw [ReflectLeaf.check_nil, ReflectLeaf.check_nil]

/-- 空の表では、反証の検査は範囲に依らない。 -/
theorem CertificateKernel.refute_scope_nil (A A' : ResultScope) (S : List SortSlot) (keys : KeyTable)
    (r : Refutation) :
    ∀ todo facts, CertificateKernel.refute [] A S keys todo facts r =
      CertificateKernel.refute [] A' S keys todo facts r := by
  induction r with
  | consume c ih => intro todo facts; simp only [CertificateKernel.refute, ih]
  | cases l r ihl ihr => intro todo facts; simp only [CertificateKernel.refute, ihl, ihr]
  | derive step c ih => intro todo facts; simp only [CertificateKernel.refute, ih]
  | split key cut l r ihl ihr => intro todo facts; simp only [CertificateKernel.refute, ihl, ihr]
  | closeLinear i => intro todo facts; rfl
  | closeAtom p n => intro todo facts; rfl
  | discardTodo c ih => intro todo facts; simp only [CertificateKernel.refute, ih]
  | discardFact i c ih => intro todo facts; simp only [CertificateKernel.refute, ih]
  | builtin l c ih =>
    intro todo facts
    simp only [CertificateKernel.refute, PreparedLeaf.checkRaw_scope_nil A A' S, ih]

/-- 空の表では、証明書の検査は範囲に依らない。 -/
theorem Certificate.check_scope_nil (A A' : ResultScope) (S : List SortSlot) (c : Certificate) :
    ∀ Φ goal, c.check [] A S Φ goal = c.check [] A' S Φ goal := by
  induction c with
  | use i => intro Φ goal; rfl
  | leaf l => intro Φ goal; simp only [Certificate.check, PreparedLeaf.checkRaw_scope_nil A A' S]
  | substitute p t u eq c mode ih => intro Φ goal; simp only [Certificate.check, ih]
  | consume c ih => intro Φ goal; cases Φ with
    | nil => rfl
    | cons p rest => cases p <;> simp only [Certificate.check, ih]
  | cases l r ihl ihr => intro Φ goal; cases Φ with
    | nil => rfl
    | cons p rest => cases p <;> simp only [Certificate.check, ihl, ihr]
  | discard c ih => intro Φ goal; cases Φ with
    | nil => rfl
    | cons p rest => simp only [Certificate.check, ih]
  | refute r =>
    intro Φ goal
    unfold Certificate.check
    dsimp only
    split <;> simp only [CertificateKernel.refute_scope_nil A A' S]
  | _ =>
    first
    | rename_i p q l r ihl ihr
      intro Φ goal
      simp only [Certificate.check, ihl, ihr]
    | rename_i allow premises conclusion proof ih
      intro Φ goal
      simp only [Certificate.check, ih]

/-- 空の表では、含意の検査は範囲に依らない。 -/
theorem CertificateKernel.check_scope_nil (A A' : ResultScope) (S : List SortSlot) (p q : Pred) (c : Certificate) :
    CertificateKernel.check [] A S p q c = CertificateKernel.check [] A' S p q c :=
  Certificate.check_scope_nil A A' S c _ _

end Benitoite.Release.Refinement
