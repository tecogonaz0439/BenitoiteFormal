import Benitoite.Release.Refinement.BuiltinLogicListSlices

/-! # 有限な論理補題の健全性: 正規表現と文字の範囲の補題 -/
namespace Benitoite.Release.Refinement
namespace BuiltinSchema

private theorem alignTo_string_observeAs (ι : SymbolModel) (η : ObservationEnvModel)
    (t : Term) :
    Observation.alignTo (some .string) (t.interpret ι η) =
      some (observeAs ι η .string t) := by
  unfold observeAs Observation.alignTo
  cases t.interpret ι η <;> simp [Observation.default]

private def regexStringSlotValue (ι : SymbolModel) (η : ObservationEnvModel)
    (slot : Option Term) : Observation :=
  match slot with
  | none => .string ""
  | some t => observeAs ι η .string t

private theorem regexStringSlotValue_string (ι : SymbolModel) (η : ObservationEnvModel)
    (slot : Option Term) :
    ∃ s : String, regexStringSlotValue ι η slot = .string s := by
  cases slot with
  | none => exact ⟨"", rfl⟩
  | some t =>
    generalize h : observeAs ι η .string t = o
    have ho := observeAs_sort (ι := ι) η .string t
    rw [h] at ho
    cases o <;> simp only [Observation.sort, reduceCtorEq] at ho <;> try contradiction
    rename_i s
    exact ⟨s, by rw [regexStringSlotValue, h]⟩

private theorem symArgs_regexMatch_two (ι : SymbolModel) (η : ObservationEnvModel)
    (x y : Option Term) :
    symArgs ι η [.fixed .string, .fixed .string] [x, y] =
      [some (regexStringSlotValue ι η x), some (regexStringSlotValue ι η y)] := by
  cases x <;> cases y <;>
    simp [symArgs, regexStringSlotValue, SortSlot.viewSort, alignTo_string_observeAs]

private theorem symArgs_regexPattern_one (ι : SymbolModel) (η : ObservationEnvModel)
    (x : Option Term) :
    symArgs ι η [.fixed .string] [x] =
      [some (regexStringSlotValue ι η x)] := by
  cases x <;>
    simp [symArgs, regexStringSlotValue, SortSlot.viewSort, alignTo_string_observeAs]

private theorem regexMatchAtomSlots_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (x y : Option Term) :
    (regexMatchAtomSlots x y).interpret ι η =
      match regexStringSlotValue ι η x, regexStringSlotValue ι η y with
      | .string text, .string pattern => Regex.matchesPattern pattern text
      | _,_ => false := by
  obtain ⟨sx, hsx⟩ := regexStringSlotValue_string ι η x
  obtain ⟨sy, hsy⟩ := regexStringSlotValue_string ι η y
  simp only [regexMatchAtomSlots, regexMatchAtomSlotsForm, regexMatchTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, Pred.interpret, Pred.atomValue,
    regexMatchSig, Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval,
    symArgs_regexMatch_two, hsx, hsy, SortSlot.resolve, Observation.alignTo,
    observeAs, Observation.compare, Comparison.fromEqLt, Observation.sort]
  by_cases hm : Regex.matchesPattern sy sx <;> simp [hm, Pred.interpret, Pred.atomValue,
    regexMatchAtomSlotsForm, RegexAtomForm.comparison, RegexAtomForm.constant,
    regexMatchTermSlots, regexMatchSig, Term.interpret, SymbolModel.applyRef,
    LogicBuiltin.eval, symArgs_regexMatch_two, hsx, hsy, SortSlot.resolve,
    Observation.alignTo, observeAs, Observation.compare, Comparison.fromEqLt,
    Observation.sort]

private theorem regexPatternAtomSlots_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (x : Option Term) :
    (regexPatternAtomSlots x).interpret ι η =
      match regexStringSlotValue ι η x with
      | .string pattern => Regex.isValidPattern pattern
      | _ => false := by
  obtain ⟨sx, hsx⟩ := regexStringSlotValue_string ι η x
  simp only [regexPatternAtomSlots, regexPatternAtomSlotsForm, regexPatternTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, Pred.interpret, Pred.atomValue,
    regexPatternSig, Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval,
    symArgs_regexPattern_one, hsx, SortSlot.resolve, Observation.alignTo,
    observeAs, Observation.compare, Comparison.fromEqLt, Observation.sort]
  by_cases hm : Regex.isValidPattern sx <;> simp [hm, Pred.interpret, Pred.atomValue,
    regexPatternAtomSlotsForm, RegexAtomForm.comparison, RegexAtomForm.constant,
    regexPatternTermSlots, regexPatternSig, Term.interpret, SymbolModel.applyRef,
    LogicBuiltin.eval, symArgs_regexPattern_one, hsx, SortSlot.resolve,
    Observation.alignTo, observeAs, Observation.compare, Comparison.fromEqLt,
    Observation.sort]

private theorem regexStringSlotValue_termBind (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (t : Term) :
    regexStringSlotValue ι η (termBind? ν t) =
      observeAs ι η .string (termBind ν t) := by
  cases ht : termBind? ν t with
  | none =>
    have hbind : termBind ν t = .integer 0 := by simp [termBind, ht]
    simp [regexStringSlotValue, ht, hbind, observeAs, Term.interpret,
      Observation.sort, Observation.default]
  | some v =>
    have hbind : termBind ν t = v := by simp [termBind, ht]
    simp [regexStringSlotValue, ht, hbind]

theorem predBind_regexMatchAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (text pattern : Term) :
    (predBind ν (regexMatchAtom text pattern)).interpret ι η =
      (regexMatchAtom (termBind ν text) (termBind ν pattern)).interpret ι η := by
  rw [regexMatchAtom_bind]
  rw [show regexMatchAtom (termBind ν text) (termBind ν pattern) =
      regexMatchAtomSlots (some (termBind ν text)) (some (termBind ν pattern)) from rfl]
  rw [regexMatchAtomSlots_interpret, regexMatchAtomSlots_interpret]
  rw [regexStringSlotValue_termBind, regexStringSlotValue_termBind]
  simp [regexStringSlotValue]

theorem predBind_regexPatternAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (pattern : Term) :
    (predBind ν (regexPatternAtom pattern)).interpret ι η =
      (regexPatternAtom (termBind ν pattern)).interpret ι η := by
  rw [regexPatternAtom_bind]
  rw [show regexPatternAtom (termBind ν pattern) =
      regexPatternAtomSlots (some (termBind ν pattern)) from rfl]
  rw [regexPatternAtomSlots_interpret, regexPatternAtomSlots_interpret]
  rw [regexStringSlotValue_termBind]
  simp [regexStringSlotValue]

theorem regexMatchAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (text pattern : Term) :
    (regexMatchAtom text pattern).interpret ι η =
      match observeAs ι η .string text, observeAs ι η .string pattern with
      | .string textValue, .string patternValue => Regex.matchesPattern patternValue textValue
      | _,_ => false := by
  have h := regexMatchAtomSlots_interpret ι η (some text) (some pattern)
  simpa [regexMatchAtom, regexMatchAtomForm, regexMatchAtomSlots,
    regexMatchAtomSlotsForm, regexMatchTerm, regexMatchTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, regexStringSlotValue] using h

theorem regexPatternAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (pattern : Term) :
    (regexPatternAtom pattern).interpret ι η =
      match observeAs ι η .string pattern with
      | .string patternValue => Regex.isValidPattern patternValue
      | _ => false := by
  have h := regexPatternAtomSlots_interpret ι η (some pattern)
  simpa [regexPatternAtom, regexPatternAtomForm, regexPatternAtomSlots,
    regexPatternAtomSlotsForm, regexPatternTerm, regexPatternTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, regexStringSlotValue] using h

theorem predBind_implies_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) {p q p' q' : Pred}
    (hp : (predBind ν p).interpret ι η = p'.interpret ι η)
    (hq : (predBind ν q).interpret ι η = q'.interpret ι η) :
    (predBind ν (implies p q)).interpret ι η = (implies p' q').interpret ι η := by
  unfold implies
  simp only [predBind, Pred.interpret]
  rw [hp, hq]

private theorem predBind_regexMatchAtom_interpret_bool (ι : SymbolModel)
    (η : ObservationEnvModel) (ν : ObservationEnv) (text pattern : Term) :
    (predBind ν (regexMatchAtom text pattern)).interpret ι η =
      match observeAs ι η .string (termBind ν text),
            observeAs ι η .string (termBind ν pattern) with
      | .string textValue, .string patternValue => Regex.matchesPattern patternValue textValue
      | _,_ => false := by
  rw [predBind_regexMatchAtom_interpret, regexMatchAtom_interpret]

private theorem predBind_regexPatternAtom_interpret_bool (ι : SymbolModel)
    (η : ObservationEnvModel) (ν : ObservationEnv) (pattern : Term) :
    (predBind ν (regexPatternAtom pattern)).interpret ι η =
      match observeAs ι η .string (termBind ν pattern) with
      | .string patternValue => Regex.isValidPattern patternValue
      | _ => false := by
  rw [predBind_regexPatternAtom_interpret, regexPatternAtom_interpret]

theorem predBind_regexLengthBoundPredicate (ν : ObservationEnv) (text : Term)
    (lo : Nat) (hi : Option Nat) :
    predBind ν (regexLengthBoundPredicate text lo hi) =
      regexLengthBoundPredicate (termBind ν text) lo hi := by
  unfold regexLengthBoundPredicate
  cases hi <;> simp [predBind, termBind_measure]

theorem predBind_regexConjunction_atoms (ν : ObservationEnv) (text : Term)
    (ps : List String) :
    (predBind ν (regexConjunction (ps.map fun p => regexMatchAtom text (.string p)))).interpret ι η =
      (regexConjunction (ps.map fun p => regexMatchAtom (termBind ν text) (.string p))).interpret ι η := by
  induction ps with
  | nil => simp [regexConjunction, predBind, Pred.interpret, Pred.atomValue]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simpa [regexConjunction] using
        predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
    | cons q qs =>
      have hp := predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
      have hp' : (predBind ν (regexMatchAtom text (.string p))).interpret ι η =
          (regexMatchAtom (termBind ν text) (.string p)).interpret ι η := by
        simpa using hp
      have hleft : regexConjunction
          ((p :: q :: qs).map fun s => regexMatchAtom text (.string s)) =
          .and (regexMatchAtom text (.string p))
            (regexConjunction ((q :: qs).map fun s => regexMatchAtom text (.string s))) := rfl
      have hright : regexConjunction
          ((p :: q :: qs).map fun s => regexMatchAtom (termBind ν text) (.string s)) =
          .and (regexMatchAtom (termBind ν text) (.string p))
            (regexConjunction ((q :: qs).map fun s =>
              regexMatchAtom (termBind ν text) (.string s))) := rfl
      rw [hleft, hright]
      change ((predBind ν (regexMatchAtom text (.string p))).interpret ι η &&
          (predBind ν (regexConjunction ((q :: qs).map fun s =>
            regexMatchAtom text (.string s)))).interpret ι η) =
        ((regexMatchAtom (termBind ν text) (.string p)).interpret ι η &&
          (regexConjunction ((q :: qs).map fun s =>
            regexMatchAtom (termBind ν text) (.string s))).interpret ι η)
      rw [hp', ih]

theorem predBind_regexDisjunction_atoms (ν : ObservationEnv) (text : Term)
    (ps : List String) :
    (predBind ν (regexDisjunction (ps.map fun p => regexMatchAtom text (.string p)))).interpret ι η =
      (regexDisjunction (ps.map fun p => regexMatchAtom (termBind ν text) (.string p))).interpret ι η := by
  induction ps with
  | nil => simp [regexDisjunction, predBind, Pred.interpret, Pred.atomValue]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simpa [regexDisjunction] using
        predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
    | cons q qs =>
      have hp := predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
      have hp' : (predBind ν (regexMatchAtom text (.string p))).interpret ι η =
          (regexMatchAtom (termBind ν text) (.string p)).interpret ι η := by
        simpa using hp
      have hleft : regexDisjunction
          ((p :: q :: qs).map fun s => regexMatchAtom text (.string s)) =
          .or (regexMatchAtom text (.string p))
            (regexDisjunction ((q :: qs).map fun s => regexMatchAtom text (.string s))) := rfl
      have hright : regexDisjunction
          ((p :: q :: qs).map fun s => regexMatchAtom (termBind ν text) (.string s)) =
          .or (regexMatchAtom (termBind ν text) (.string p))
            (regexDisjunction ((q :: qs).map fun s =>
              regexMatchAtom (termBind ν text) (.string s))) := rfl
      rw [hleft, hright]
      change ((predBind ν (regexMatchAtom text (.string p))).interpret ι η ||
          (predBind ν (regexDisjunction ((q :: qs).map fun s =>
            regexMatchAtom text (.string s)))).interpret ι η) =
        ((regexMatchAtom (termBind ν text) (.string p)).interpret ι η ||
          (regexDisjunction ((q :: qs).map fun s =>
            regexMatchAtom (termBind ν text) (.string s))).interpret ι η)
      rw [hp', ih]

theorem predBind_charactersBytesBoundPredicate (ν : ObservationEnv) (text : Term)
    (lo hi : Char) :
    predBind ν (charactersBytesBoundPredicate text lo hi) =
      charactersBytesBoundPredicate (termBind ν text) lo hi := by
  unfold charactersBytesBoundPredicate
  simp [predBind, termBind_measure, termBind_scale]

theorem regexConjunction_interpret_all (ι : SymbolModel) (η : ObservationEnvModel)
    {ps : List Pred} (h : (regexConjunction ps).interpret ι η = true) :
    ∀ p ∈ ps, p.interpret ι η = true := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    cases ps with
    | nil =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hnil
      · simpa [regexConjunction] using h
      · cases hnil
    | cons r rs =>
      simp only [regexConjunction, Pred.interpret, Bool.and_eq_true] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact h.1
      · exact ih h.2 q hmem

private theorem regexConjunction_interpret_of_all (ι : SymbolModel) (η : ObservationEnvModel)
    (ps : List Pred) (h : ∀ p ∈ ps, p.interpret ι η = true) :
    (regexConjunction ps).interpret ι η = true := by
  induction ps with
  | nil => simp [regexConjunction, Pred.interpret, Pred.atomValue]
  | cons p ps ih =>
    cases ps with
    | nil => simpa [regexConjunction] using h p (by simp)
    | cons q qs =>
      have hp := h p (by simp)
      have htail : ∀ r ∈ (q :: qs), r.interpret ι η = true := by
        intro r hr; exact h r (List.mem_cons_of_mem p hr)
      simp [regexConjunction, Pred.interpret, hp, ih htail]

private theorem regexDisjunction_interpret_true_mem (ι : SymbolModel) (η : ObservationEnvModel)
    {ps : List Pred} (h : (regexDisjunction ps).interpret ι η = true) :
    ∃ p ∈ ps, p.interpret ι η = true := by
  induction ps with
  | nil => simp [regexDisjunction, Pred.interpret, Pred.atomValue] at h
  | cons p ps ih =>
    cases ps with
    | nil =>
      refine ⟨p, by simp, ?_⟩
      simpa [regexDisjunction] using h
    | cons q qs =>
      simp only [regexDisjunction, Pred.interpret, Bool.or_eq_true] at h
      rcases h with hp | htail
      · exact ⟨p, by simp, hp⟩
      · obtain ⟨r, hr, htrue⟩ := ih htail
        exact ⟨r, List.mem_cons_of_mem p hr, htrue⟩

theorem regexDisjunction_interpret_of_mem (ι : SymbolModel) (η : ObservationEnvModel)
    {ps : List Pred} {p : Pred} (hp : p ∈ ps) (h : p.interpret ι η = true) :
    (regexDisjunction ps).interpret ι η = true := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    cases qs with
    | nil =>
      rcases List.mem_cons.mp hp with rfl | hnil
      · simpa [regexDisjunction] using h
      · cases hnil
    | cons r rs =>
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [regexDisjunction, Pred.interpret, h]
      · have htail := ih hmem
        simp [regexDisjunction, Pred.interpret, htail]

theorem observeAs_string_literal (ι : SymbolModel) (η : ObservationEnvModel)
    (s : String) : observeAs ι η .string (.string s) = .string s := by
  simp [observeAs, Term.interpret, Observation.sort]

theorem observeAs_string_exists (ι : SymbolModel) (η : ObservationEnvModel) (t : Term) :
    ∃ s : String, observeAs ι η .string t = .string s := by
  have h := regexStringSlotValue_string ι η (some t)
  simpa [regexStringSlotValue] using h

private theorem parsePatterns_forward {ps : List String} {rs : List Regex}
    (h : parsePatterns ps = some rs) :
    ∀ p ∈ ps, ∃ r ∈ rs, Regex.parse p = some r := by
  induction ps generalizing rs with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    cases hp : Regex.parse p with
    | none => simp [parsePatterns, hp] at h
    | some r0 =>
      cases ht : parsePatterns ps with
      | none => simp [parsePatterns, hp, ht] at h
      | some rtail =>
        simp only [parsePatterns, hp, ht, Option.some.injEq] at h
        subst h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact ⟨r0, by simp, hp⟩
        · obtain ⟨r, hr, hqr⟩ := ih ht q hmem
          exact ⟨r, List.mem_cons_of_mem r0 hr, hqr⟩

theorem parsePatterns_backward {ps : List String} {rs : List Regex}
    (h : parsePatterns ps = some rs) :
    ∀ r ∈ rs, ∃ p ∈ ps, Regex.parse p = some r := by
  induction ps generalizing rs with
  | nil =>
    simp only [parsePatterns, Option.some.injEq] at h
    subst h
    intro r hr; cases hr
  | cons p ps ih =>
    cases hp : Regex.parse p with
    | none => simp [parsePatterns, hp] at h
    | some r0 =>
      cases ht : parsePatterns ps with
      | none => simp [parsePatterns, hp, ht] at h
      | some rtail =>
        simp only [parsePatterns, hp, ht, Option.some.injEq] at h
        subst h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨p, by simp, hp⟩
        · obtain ⟨q, hq, hqr⟩ := ih ht r hmem
          exact ⟨q, List.mem_cons_of_mem p hq, hqr⟩

theorem matchesPattern_of_parse {pattern text : String} {r : Regex}
    (hp : Regex.parse pattern = some r) :
    Regex.matchesPattern pattern text = true ↔ Regex.Matches r text.toList := by
  unfold Regex.matchesPattern
  rw [hp, Regex.matchesString_spec]

private theorem matchesPattern_false_of_parse {pattern text : String} {r : Regex}
    (hp : Regex.parse pattern = some r) :
    Regex.matchesPattern pattern text = false ↔ ¬ Regex.Matches r text.toList := by
  have h := matchesPattern_of_parse (pattern := pattern) (text := text) hp
  cases hm : Regex.matchesPattern pattern text with
  | false =>
    constructor
    · intro _ hM; have := h.mpr hM; simp [hm] at this
    · intro _; rfl
  | true =>
    constructor
    · intro hfalse; simp at hfalse
    · intro hM; exact absurd (h.mp hm) hM

private theorem stringCharacters_projection (ι : SymbolModel) (η : ObservationEnvModel)
    (t : Term) :
    integerAs ι η (.measure .stringCharacters t) =
      match observeAs ι η .string t with
      | .string s => (s.toList.length : Int)
      | _ => 0 := by
  simp only [integerAs_eq_integerD, Term.interpret, observeAs]
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> rfl

private theorem stringBytes_projection (ι : SymbolModel) (η : ObservationEnvModel)
    (t : Term) :
    integerAs ι η (.measure .stringBytes t) =
      match observeAs ι η .string t with
      | .string s => (s.utf8ByteSize : Int)
      | _ => 0 := by
  simp only [integerAs_eq_integerD, Term.interpret, observeAs]
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> rfl

private theorem integerAs_scale_term (ι : SymbolModel) (η : ObservationEnvModel)
    (c : Int) (t : Term) :
    integerAs ι η (.scale c t) = c * integerAs ι η t := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

theorem regexMatchAtom_mem_map {text : Term} {p : String} {ps : List String}
    (hp : p ∈ ps) :
    regexMatchAtom text (.string p) ∈
      ps.map (fun s => regexMatchAtom text (.string s)) :=
  List.mem_map.mpr ⟨p, hp, rfl⟩

theorem implies_interpret_true (ι : SymbolModel) (η : ObservationEnvModel)
    {p q : Pred} (h : p.interpret ι η = true → q.interpret ι η = true) :
    (implies p q).interpret ι η = true := by
  unfold implies
  cases hp : p.interpret ι η with
  | false => simp [Pred.interpret, hp]
  | true => have hq := h hp; simp [Pred.interpret, hp, hq]

theorem charactersIn_interpret_eq_true (ι : SymbolModel) (η : ObservationEnvModel)
    (text : Term) (lo hi : Char) (s : String)
    (hobs : observeAs ι η .string text = .string s) :
    (Pred.interpret ι η (.charactersIn text lo hi) = true) ↔
      ∀ c ∈ s.toList, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
  simp [Pred.interpret, Pred.atomValue, hobs, List.all_eq_true, decide_eq_true_eq]

theorem regexLengthBoundPredicate_interpret_eq (ι : SymbolModel)
    (η : ObservationEnvModel) (text : Term) (lo : Nat) (hi : Option Nat)
    (s : String) (hobs : observeAs ι η .string text = .string s) :
    (regexLengthBoundPredicate text lo hi).interpret ι η = true ↔
      lo ≤ s.toList.length ∧ (∀ n, hi = some n → s.toList.length ≤ n) := by
  unfold regexLengthBoundPredicate
  cases hi with
  | none =>
    simp [Pred.interpret, Pred.atomValue, integerAs_integer_value,
      stringCharacters_projection, hobs]
  | some upper =>
    simp [Pred.interpret, Pred.atomValue, integerAs_integer_value,
      stringCharacters_projection, hobs]

theorem charactersBytesBoundPredicate_true (ι : SymbolModel)
    (η : ObservationEnvModel) (text : Term) (lo hi : Char) (s : String)
    (hobs : observeAs ι η .string text = .string s)
    (hchars : ∀ c ∈ s.toList, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat) :
    (charactersBytesBoundPredicate text lo hi).interpret ι η = true := by
  have hbytes := Regex.string_characters_utf8_bounds s hchars
  unfold charactersBytesBoundPredicate
  simp [Pred.interpret, Pred.atomValue, integerAs_scale_term, stringCharacters_projection,
    stringBytes_projection, hobs]
  constructor
  · exact_mod_cast hbytes.1
  · exact_mod_cast hbytes.2

end BuiltinSchema

end Benitoite.Release.Refinement
