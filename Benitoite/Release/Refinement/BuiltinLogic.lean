import Benitoite.Release.Refinement.BuiltinLogicCandidates
import Benitoite.Release.Refinement.ReflectLeafCheck
import Benitoite.Release.Refinement.DataSizeLeaf

/-! # 有限な論理補題の検査と置換像での健全性 -/
namespace Benitoite.Release.Refinement

/-- 参照した事実の列で、始点から終点まで dataEq の等式をつなぐ。
各段の向きは、今の端点が事実の左辺と構造で一致すれば左から右、右辺と一致すれば右から左とする。 -/
def dataEqChainCheck (Φ : List Pred) : Term → List Nat → Term → Bool
  | a, [], b => termEq a b
  | a, i :: is, b =>
    match Φ[i]? with
    | some (.dataEq x y) =>
      if termEq a x then dataEqChainCheck Φ y is b
      else if termEq a y then dataEqChainCheck Φ x is b
      else false
    | _ => false

/-- 鎖の検査が通り、Φ の全ての事実が真なら、両端は深い見方で等しい。 -/
theorem dataEqChainCheck_sound_at {Φ : List Pred} {a b : Term} {is : List Nat}
    (h : dataEqChainCheck Φ a is b = true) (ν : ObservationEnv) (η : ObservationEnvModel)
    (facts : ∀ p ∈ Φ, (predBind ν p).interpret ι η = true) :
    dataSeeG ι η (termBind ν a) = dataSeeG ι η (termBind ν b) := by
  induction is generalizing a with
  | nil =>
    simp only [dataEqChainCheck] at h
    rw [(termEq_spec a b).mp h]
  | cons i is ih =>
    cases hi : Φ[i]? with
    | none => simp [dataEqChainCheck, hi] at h
    | some p =>
      cases p with
      | obsEq s x y =>
        cases s with
        | data =>
            simp only [dataEqChainCheck, hi] at h
            have hfact : (predBind ν (.dataEq x y)).interpret ι η = true :=
              facts _ (List.mem_of_getElem? hi)
            have hxy : dataSeeG ι η (termBind ν x) = dataSeeG ι η (termBind ν y) :=
              (Observation.structEq_spec _ _).mp (by
                simpa [predBind, Pred.interpret, Pred.atomValue] using hfact)
            by_cases hx : termEq a x = true
            · rw [if_pos hx] at h
              have hax : a = x := (termEq_spec a x).mp hx
              rw [hax]
              exact hxy.trans (ih h)
            · by_cases hy : termEq a y = true
              · rw [if_neg hx, if_pos hy] at h
                have hay : a = y := (termEq_spec a y).mp hy
                rw [hay]
                exact hxy.symm.trans (ih h)
              · rw [if_neg hx, if_neg hy] at h
                cases h
        | _ => simp [dataEqChainCheck, hi] at h
      | _ => simp [dataEqChainCheck, hi] at h

private theorem chainCheck_cons_map (x : Pred) (fs : List Pred) {a' : Term}
    {idxs : List Nat} {b : Term} :
    dataEqChainCheck (x :: fs) a' (idxs.map (· + 1)) b =
      dataEqChainCheck fs a' idxs b := by
  induction idxs generalizing fs a' with
  | nil => rfl
  | cons i idxs ih =>
    simp only [List.map_cons, dataEqChainCheck, List.getElem?_cons_succ]
    split
    · split
      · exact ih fs
      · split
        · exact ih fs
        · rfl
    · rfl

/-- 参照した事実だけを並べた列で、番号を振り直しても検査が通る。 -/
theorem dataEqChainCheck_reindex {Φ : List Pred} {a b : Term} {is : List Nat}
    (h : dataEqChainCheck Φ a is b = true) :
    ∃ (fs : List Pred) (idxs : List Nat),
      (∀ f ∈ fs, f ∈ Φ ∧ f.conjuncts = [f]) ∧ fs.length = is.length ∧
        idxs.length = is.length ∧ dataEqChainCheck fs a idxs b = true := by
  induction is generalizing a with
  | nil =>
    refine ⟨[], [], by simp, rfl, rfl, ?_⟩
    simpa [dataEqChainCheck] using h
  | cons i is ih =>
    cases hi : Φ[i]? with
    | none => simp [dataEqChainCheck, hi] at h
    | some p =>
      cases p with
      | obsEq s x y =>
        cases s with
        | data =>
            simp only [dataEqChainCheck, hi] at h
            have hmem : ∀ f ∈ ([.dataEq x y] : List Pred), f ∈ Φ ∧ f.conjuncts = [f] := by
              intro f hf
              simp only [List.mem_singleton] at hf
              subst hf
              exact ⟨List.mem_of_getElem? hi, by simp [Pred.conjuncts]⟩
            by_cases hx : termEq a x = true
            · rw [if_pos hx] at h
              obtain ⟨fs, idxs, hfs, hlen, hilen, hcheck⟩ := ih h
              refine ⟨.dataEq x y :: fs, 0 :: idxs.map (· + 1), ?_, by simp [hlen], ?_, ?_⟩
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hf
                · exact hmem _ (by simp)
                · exact hfs f hf
              · simp [hilen]
              · simp only [dataEqChainCheck, List.getElem?_cons_zero, hx, if_true]
                rw [chainCheck_cons_map]
                exact hcheck
            · by_cases hy : termEq a y = true
              · rw [if_neg hx, if_pos hy] at h
                obtain ⟨fs, idxs, hfs, hlen, hilen, hcheck⟩ := ih h
                refine ⟨.dataEq x y :: fs, 0 :: idxs.map (· + 1), ?_, by simp [hlen], ?_, ?_⟩
                · intro f hf
                  rcases List.mem_cons.mp hf with rfl | hf
                  · exact hmem _ (by simp)
                  · exact hfs f hf
                · simp [hilen]
                · simp only [dataEqChainCheck, List.getElem?_cons_zero]
                  rw [if_neg hx, if_pos hy, chainCheck_cons_map]
                  exact hcheck
              · rw [if_neg hx, if_neg hy] at h
                cases h
        | _ => simp [dataEqChainCheck, hi] at h
      | _ => simp [dataEqChainCheck, hi] at h

/-- 既存の閉じた二種類は、引数・参照の未使用欄を含む旧の成功を保つ。
開いた補題の参照は現在のΦの先行する原子だけを読む。 -/
def PreparedLeaf.checkRaw (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (Φ : List Pred)
    (l : PreparedLeaf) : Bool :=
  match l.lemma with
  | .closed => l.predicate.closedTrue
  | .lengthNonnegative => l.predicate.closedTrue && match l.predicate with
      | .le (.integer 0) (.measure .listLength _) => true | _ => false
  | .sameObservation =>
      match l.references with
      | [] => (BuiltinSchema.candidates l.lemma l.arguments).any (predEq l.predicate)
      | [i] => match Φ[i]?, l.arguments with
          | some p, [t,u] => termEq t u && predEq p l.predicate &&
              match p with | .and _ _ | .or _ _ | .not _ => false | _ => true
          | _, _ => false
      | _ => false
  | .valueSlotTransfer s cs i p =>
      l.references.isEmpty && match l.arguments with
      | [u] => ValueSlot.transferCheck Φ s cs i p u l.predicate
      | _ => false
  | .dataEqChain => l.arguments.isEmpty && !l.references.isEmpty &&
      match l.predicate with
      | .dataEq a b => dataEqChainCheck Φ a l.references b
      | _ => false
  | .reflect k => ReflectLeaf.check L A S Φ k l
  | .dataSize k => DataSizeLeaf.check k l
  | _ => l.references.isEmpty &&
      (BuiltinSchema.candidates l.lemma l.arguments).any (predEq l.predicate)

theorem PreparedLeaf.raw_sound_at {L : LogicDefs} {A : ResultScope} {S : List SortSlot} {Φ : List Pred}
    {l : PreparedLeaf} (h : PreparedLeaf.checkRaw L A S Φ l = true) (ν : ObservationEnv) (η : ObservationEnvModel)
    (hK : ReflectLeavesHold L A S ι ν η) (facts : ∀ p ∈ Φ, (predBind ν p).interpret ι η = true) :
    (predBind ν l.predicate).interpret ι η = true := by
  have candidates (hc : (BuiltinSchema.candidates l.lemma l.arguments).any (predEq l.predicate) = true) :
      (predBind ν l.predicate).interpret ι η = true := by
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hc
    have heq := (predEq_spec l.predicate p).mp he
    rw [heq]
    exact BuiltinSchema.candidates_sound_at hp ν η
  unfold PreparedLeaf.checkRaw at h
  split at h
  · exact Pred.closedTrue_sound_at h ν η
  · simp only [Bool.and_eq_true] at h
    exact Pred.closedTrue_sound_at h.1 ν η
  · split at h
    · exact candidates h
    · split at h
      · rename_i p t u hi hargs
        simp only [Bool.and_eq_true] at h
        have he := (predEq_spec p l.predicate).mp h.1.2
        rw [←he]
        exact facts p (List.mem_of_getElem? hi)
      · cases h
    · cases h
  · simp only [Bool.and_eq_true] at h
    split at h
    · exact ValueSlot.transferCheck_sound h.2 facts
    · simp at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, -⟩, hpred⟩ := h
    split at hpred
    · rename_i a b hp
      rw [hp]
      simp only [predBind, Pred.interpret, Pred.atomValue, ↓reduceIte, Observation.structEq_spec]
      exact dataEqChainCheck_sound_at hpred ν η facts
    · cases hpred
  · exact hK Φ _ l h facts
  · exact DataSizeLeaf.check_sound h ν
  · simp only [Bool.and_eq_true] at h
    exact candidates h.2

def PreparedLeaf.check (l : PreparedLeaf) : Bool :=
  l.predicate.closedTrue && match l.lemma, l.predicate with
    | .closed, _ => true
    | .lengthNonnegative, .le (.integer 0) (.measure .listLength _) => true
    | _,_ => false

end Benitoite.Release.Refinement
