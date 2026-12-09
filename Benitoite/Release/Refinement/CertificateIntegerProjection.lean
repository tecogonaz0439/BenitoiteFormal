import Benitoite.Release.Refinement.CertificateKernelBind

/-! 整数比較で読まれる構成値の欄を、宣言の照合で認めたときに簡約する。 -/
namespace Benitoite.Release.Refinement.IntegerProjection

private theorem bindSlots_lookup (ν : ObservationEnv) (xs : List (Option Term)) (i : Nat) :
    (bindSlots ν xs)[i]? = xs[i]?.map (slotBind ν) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [bindSlots, ih]

private theorem interpretFieldSlot_get (η : ObservationEnvModel)
    (xs : List (Option Term)) (i : Nat) :
    interpretFieldSlot η xs i = xs[i]?.join.map (Term.interpret η) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [interpretFieldSlot, ih]

/-- 整数を読む位置のための等式。値の像が欠けても元の整数射影を保持する。 -/
private theorem integerAs_constructed_field_at {c : ConName} {r : FieldRef}
    {xs : List (Option Term)} {a : Term}
    (hc : c = r.constructor) (hs : r.result = .integer)
    (hi : xs[r.position]? = some (some a)) (ν : ObservationEnv) (η : ObservationEnvModel) :
    integerAs η (termBind ν (.field r (.dataValue c xs))) = integerAs η (termBind ν a) := by
  simp only [termBind_field, termBind_dataValue, integerAs_eq_integerD, Term.interpret, hc,
    ↓reduceIte, interpretFieldSlot_get, bindSlots_lookup, hi, Option.map_some, slotBind, Option.join]
  cases h : termBind? ν a with
  | none => simp [termBind, h, hs, Observation.default, Term.interpret]
  | some t => simp [termBind, h]

/-- 測度は構成値の欄の値だけで決まる。像が欠けると両辺の整数の解釈は 0 になる。 -/
private theorem integerAs_constructed_measure_at {m : Measure} {c : ConName} {r : FieldRef}
    {xs : List (Option Term)} {a : Term}
    (hc : c = r.constructor) (hs : r.result = m.input)
    (hi : xs[r.position]? = some (some a)) (ν : ObservationEnv) (η : ObservationEnvModel) :
    integerAs η (termBind ν (.measure m (.field r (.dataValue c xs)))) =
      integerAs η (termBind ν (.measure m a)) := by
  simp only [termBind_measure, termBind_field, termBind_dataValue, integerAs_eq_integerD,
    Term.interpret, hc, ↓reduceIte, interpretFieldSlot_get, bindSlots_lookup, hi, Option.map_some,
    slotBind, Option.join]
  cases h : termBind? ν a with
  | none =>
    cases m <;>
      simp [termBind, h, hs, Measure.input, Observation.default, Term.interpret, Observation.measure,
        mapKeys, keySetCodes] <;>
      rfl
  | some t => simp [termBind, h]


-- 選んだ欄だけを整数の位置として読む。受け手とほかの欄は辿らない。
mutual
  private def projectInteger (approved : Term → Bool) : Term → Term
    | .add a b => .add (projectInteger approved a) (projectInteger approved b)
    | .neg a => .neg (projectInteger approved a)
    | .scale k a => .scale k (projectInteger approved a)
    | .measure m (.field r (.dataValue c xs)) =>
      let receiver := Term.field r (.dataValue c xs)
      if c = r.constructor ∧ r.result = m.input ∧ approved receiver = true then
        match xs[r.position]?.join with
        | some t => .measure m t
        | none => .measure m receiver
      else .measure m receiver
    | .field r (.dataValue c xs) =>
      let origin := Term.field r (.dataValue c xs)
      if c = r.constructor ∧ r.result = .integer then
        if approved origin then
          match projectSlot approved xs r.position with
          | some a => a
          | none => origin
        else origin
      else origin
    | t => t

  private def projectSlot (approved : Term → Bool) : List (Option Term) → Nat → Option Term
    | some t :: _, 0 => some (projectInteger approved t)
    | none :: _, 0 | [], _ => none
    | _ :: xs, i+1 => projectSlot approved xs i
end

mutual
  private theorem projectInteger_sound (approved : Term → Bool) (t : Term)
      (ν : ObservationEnv) (η : ObservationEnvModel) :
      integerAs η (termBind ν (projectInteger approved t)) =
        integerAs η (termBind ν t) := by
    cases t
    case' add a b =>
      simp only [projectInteger, integerAs_bind_add, projectInteger_sound approved a ν η,
        projectInteger_sound approved b ν η]
    case' neg a =>
      simp only [projectInteger, integerAs_bind_neg, projectInteger_sound approved a ν η]
    case' scale k a =>
      simp only [projectInteger, integerAs_bind_scale, projectInteger_sound approved a ν η]
    case' measure m t =>
      cases t <;> try rfl
      case field r t =>
        cases t <;> try rfl
        case dataValue c xs =>
          by_cases h : c = r.constructor ∧ r.result = m.input ∧
              approved (.field r (.dataValue c xs)) = true
          · rw [projectInteger, ite_eq_left h]
            cases hi : xs[r.position]? with
            | none => rfl
            | some x =>
              cases x with
              | none => rfl
              | some a => exact (integerAs_constructed_measure_at h.1 h.2.1 hi ν η).symm
          · rw [projectInteger, ite_eq_right h]
    case' field r t =>
      cases t
      case' dataValue c xs =>
        by_cases h : c = r.constructor ∧ r.result = .integer
        · rw [projectInteger, ite_eq_left h]
          cases hg : approved (.field r (.dataValue c xs))
          · simp
          · have he := projectSlot_sound approved xs r.position ν η
            cases hp : projectSlot approved xs r.position with
            | none => rfl
            | some b =>
              cases hi : xs[r.position]? with
              | none => simp [hp, hi] at he
              | some inRange =>
                cases inRange with
                | none => simp [hp, hi] at he
                | some a =>
                  rw [hp, hi] at he
                  exact (Option.some.inj he).trans (integerAs_constructed_field_at h.1 h.2 hi ν η).symm
        · simp only [projectInteger, ite_eq_right h]
      all_goals rfl
    all_goals rfl
  termination_by structural t

  private theorem projectSlot_sound (approved : Term → Bool) (xs : List (Option Term))
      (i : Nat) (ν : ObservationEnv) (η : ObservationEnvModel) :
      (projectSlot approved xs i).map (fun u => integerAs η (termBind ν u)) =
        xs[i]?.join.map (fun u => integerAs η (termBind ν u)) := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero =>
        cases x with
        | none => rfl
        | some u => exact congrArg some (projectInteger_sound approved u ν η)
      | succ i =>
        cases x <;> simpa only [projectSlot, List.getElem?_cons_succ] using
          projectSlot_sound approved xs i ν η
  termination_by structural xs

end

def predicate (approved : Term → Bool) : Pred → Pred
  | .eq a b => .eq (projectInteger approved a) (projectInteger approved b)
  | .le a b => .le (projectInteger approved a) (projectInteger approved b)
  | .lt a b => .lt (projectInteger approved a) (projectInteger approved b)
  | .and p q => .and (predicate approved p) (predicate approved q)
  | .or p q => .or (predicate approved p) (predicate approved q)
  | .not p => .not (predicate approved p)
  | p => p

theorem predicate_sound (approved : Term → Bool) (p : Pred)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (predicate approved p)).interpret η = (predBind ν p).interpret η := by
  induction p <;> simp only [predicate, predBind, Pred.interpret, Pred.atomValue,
    projectInteger_sound, *]

end Benitoite.Release.Refinement.IntegerProjection
