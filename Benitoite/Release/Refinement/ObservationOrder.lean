import Benitoite.Release.Refinement.ClosedEvaluation

/-! # 有限の観測の情報の順序 -/
namespace Benitoite.Release.Refinement

mutual
  theorem Term.observe_mono (t : Term) (η ξ : ObservationEnvModel)
      (h : ObservationEnvModel.InfoLE η ξ) :
      Observation.OptionInfoLE (t.observe η) (t.observe ξ) := by
    cases t with
    | var i => exact h i
    | field r t => exact optionInfo_field_mono (t.observe_mono η ξ h) r
    | measure m t => exact optionInfo_measure_mono (t.observe_mono η ξ h) m
    | listValue xs => exact .some (.list (observeSlots_mono xs η ξ h))
    | mapValue ks vs => exact .some (.map (observeSlots_mono ks η ξ h) (observeSlots_mono vs η ξ h))
    | setValue xs => exact .some (.set (observeSlots_mono xs η ξ h))
    | dataValue c xs => exact .some (.data (observeSlots_mono xs η ξ h))
    | add a b =>
      have ha := a.observe_mono η ξ h
      have hb := b.observe_mono η ξ h
      cases ha0 : a.observe η with
      | none => simp only [Term.observe,ha0]; exact .none _
      | some x =>
        cases x <;> simp only [Term.observe,ha0] <;> try exact .none _
        rename_i x
        have ha1 : a.observe ξ = some (.integer x) := Observation.OptionInfoLE.integer (n := x) (o := a.observe ξ) (by simpa only [ha0] using ha)
        rw [ha1]
        cases hb0 : b.observe η with
        | none => dsimp only [Bind.bind,Option.bind]; exact .none _
        | some y =>
          cases y <;> dsimp only [Bind.bind,Option.bind] <;> try exact .none _
          rename_i y
          rw [Observation.OptionInfoLE.integer (n := y) (o := b.observe ξ) (by simpa only [hb0] using hb)]
          exact .some (.refl _)
    | neg a | scale c a =>
      have ha := a.observe_mono η ξ h
      cases ha0 : a.observe η with
      | none => simp only [Term.observe,ha0]; exact .none _
      | some x =>
        cases x <;> simp only [Term.observe,ha0] <;> try exact .none _
        rename_i x
        rw [Observation.OptionInfoLE.integer (n := x) (o := a.observe ξ) (by simpa only [ha0] using ha)]
        exact .some (.refl _)
    | app f sig args =>
      rw [Term.observe_app, Term.observe_app]
      cases ho : observeApp η f sig args with
      | none => exact .none _
      | some o =>
        obtain ⟨o', ho', hle⟩ := observeApp_mono f sig args η ξ h o ho
        simp only [ho']
        exact .some hle
    | _ => exact .some (.refl _)
  theorem observeSlots_mono (xs : List (Option Term)) (η ξ : ObservationEnvModel)
      (h : ObservationEnvModel.InfoLE η ξ) :
      Observation.SlotsInfoLE (observeSlots η xs) (observeSlots ξ xs) := by
    cases xs with
    | nil => exact .nil
    | cons x xs =>
      cases x with
      | none => exact .cons (.none _) (observeSlots_mono xs η ξ h)
      | some t => exact .cons (t.observe_mono η ξ h) (observeSlots_mono xs η ξ h)
  private theorem observeAppArgs_mono (ss : List SortSlot) (xs : List (Option Term))
      (η ξ : ObservationEnvModel) (h : ObservationEnvModel.InfoLE η ξ) :
      ∀ vals, observeAppArgs η ss xs = some vals →
        ∃ vals', observeAppArgs ξ ss xs = some vals' ∧
          Observation.SlotsInfoLE vals vals' := by
    cases xs with
    | nil =>
      intro vals hv
      simp only [observeAppArgs, Option.some.injEq] at hv
      subst hv
      exact ⟨[], by simp [observeAppArgs], .nil⟩
    | cons x xs =>
      cases x with
      | none =>
        intro vals hv
        cases hcall : observeAppArgs η ss.tail xs with
        | none => simp [observeAppArgs, hcall] at hv
        | some rest =>
          simp [observeAppArgs, hcall] at hv
          have hvals : vals = none :: rest := hv.symm
          subst hvals
          obtain ⟨vals', hrec, hle⟩ :=
            observeAppArgs_mono ss.tail xs η ξ h rest hcall
          refine ⟨none :: vals', ?_, .cons (.none _) hle⟩
          simp [observeAppArgs, hrec]
      | some t =>
        intro vals hv
        cases hto : t.observe η with
        | none => simp [observeAppArgs, hto] at hv
        | some ob =>
          have hmono := t.observe_mono η ξ h
          rw [hto] at hmono
          cases hξ : t.observe ξ with
          | none => rw [hξ] at hmono; cases hmono
          | some ob' =>
            rw [hξ] at hmono
            cases hmono with
            | some hle_ob =>
              have hsorts : ob'.sort = ob.sort := hle_ob.sort.symm
              cases hview : ss.head?.bind SortSlot.viewSort with
              | none =>
                cases hcall : observeAppArgs η ss.tail xs with
                | none => simp [observeAppArgs, hto, hview, hcall] at hv
                | some rest =>
                  simp [observeAppArgs, hto, hview, hcall] at hv
                  have hvals : vals = some ob :: rest := hv.symm
                  subst hvals
                  obtain ⟨vals', hrec, hle⟩ :=
                    observeAppArgs_mono ss.tail xs η ξ h rest hcall
                  refine ⟨some ob' :: vals', ?_, .cons (.some hle_ob) hle⟩
                  simp [observeAppArgs, hξ, hview, hrec]
              | some s =>
                by_cases hs : ob.sort = s
                · cases hcall : observeAppArgs η ss.tail xs with
                  | none => simp [observeAppArgs, hto, hview, hs, hcall] at hv
                  | some rest =>
                    simp [observeAppArgs, hto, hview, hs, hcall] at hv
                    have hvals : vals = some ob :: rest := hv.symm
                    subst hvals
                    obtain ⟨vals', hrec, hle⟩ :=
                      observeAppArgs_mono ss.tail xs η ξ h rest hcall
                    have hs' : ob'.sort = s := hsorts.trans hs
                    refine ⟨some ob' :: vals', ?_, .cons (.some hle_ob) hle⟩
                    simp [observeAppArgs, hξ, hview, hs', hrec]
                · simp [observeAppArgs, hto, hview, hs] at hv
  private theorem observeApp_mono (f : SymbolRef) (sig : SymbolSig) (args : List (Option Term))
      (η ξ : ObservationEnvModel) (h : ObservationEnvModel.InfoLE η ξ)
      (o : Observation) (ho : observeApp η f sig args = some o) :
      ∃ o', observeApp ξ f sig args = some o' ∧ Observation.InfoLE o o' := by
    cases f with
    | defined name | param index => simp [observeApp] at ho
    | builtin b =>
      cases sig with
      | mk arguments result resultData typeArgs =>
        cases result with
        | tvar i | unobserved => simp [observeApp] at ho
        | fixed s =>
          simp only [observeApp] at ho
          cases hcall : observeAppArgs η arguments args with
          | none => simp [observeApp, hcall] at ho
          | some vals =>
            cases heval : b.eval vals with
            | none => simp [observeApp, hcall, heval] at ho
            | some eo =>
              obtain ⟨vals', hrec, hle_vals⟩ :=
                observeAppArgs_mono arguments args η ξ h vals hcall
              obtain ⟨eo', heval', hle_eo⟩ := LogicBuiltin.eval_infoLE hle_vals heval
              have hη : observeApp η (.builtin b)
                  (SymbolSig.mk arguments (.fixed s) resultData typeArgs) args =
                  some (if eo.sort = s then eo else Observation.default s) := by
                simp [observeApp, hcall, heval]
              have ho_eq : o = (if eo.sort = s then eo else Observation.default s) :=
                Option.some.inj (ho.symm.trans hη)
              have hξ : observeApp ξ (.builtin b)
                  (SymbolSig.mk arguments (.fixed s) resultData typeArgs) args =
                  some (if eo'.sort = s then eo' else Observation.default s) := by
                simp [observeApp, hrec, heval']
              refine ⟨if eo'.sort = s then eo' else Observation.default s, hξ, ?_⟩
              simpa only [ho_eq] using Observation.alignTo_fixed_infoLE (s := s) hle_eo
end


/-- 共通の下界を持つ二つの観測は、スカラーの sort では等しい。 -/
theorem Observation.InfoLE.common_scalar {o a b : Observation} (ha : InfoLE o a) (hb : InfoLE o b)
    (hs : o.sort ≠ .list ∧ o.sort ≠ .map ∧ o.sort ≠ .set ∧ o.sort ≠ .data) : a = b :=
  (ha.eq_of_scalar hs).symm.trans (hb.eq_of_scalar hs)

/-- 共通の下界を持つ二つの data の観測は、構成子の名前が等しい。 -/
theorem Observation.InfoLE.common_data {o : Observation} {c d : ConName}
    {xs ys : List (Option Observation)}
    (ha : InfoLE o (.dataValue c xs)) (hb : InfoLE o (.dataValue d ys)) : c = d := by
  cases ha <;> cases hb <;> rfl

/-- readyなら、広げた環境でもreadyで、二つの環境のモデルの射影は共通の下界（部分の観測）を持つ。
スカラーの sort では等号、data では構成子の名前の等しさを与える。 -/
theorem termReady_mono {η ξ s t} (h : ObservationEnvModel.InfoLE η ξ)
    (hr : termReady η s t = true) :
    termReady ξ s t = true ∧ ∃ o, o.sort = s ∧ Observation.InfoLE o (observeAs ι η s t) ∧
      Observation.InfoLE o (observeAs ι ξ s t) := by
  obtain ⟨o,o',ho,hs,_,hoo',he⟩ := termReady_observation (ι := ι) hr
  have hi := t.observe_mono η ξ h
  rw [ho] at hi
  cases hp : t.observe ξ with
  | none => rw [hp] at hi; cases hi
  | some p =>
    rw [hp] at hi
    have hh : o.InfoLE p := by cases hi; assumption
    have hps : p.sort = s := hh.sort.symm.trans hs
    have hpr : termReady ξ s t = true := by simp [termReady,hp,hps]
    obtain ⟨q,q',hq,_,_,hqq',he'⟩ := termReady_observation (ι := ι) hpr
    rw [hp] at hq
    cases hq
    exact ⟨hpr,o,hs,he ▸ hoo',he' ▸ hh.trans hqq'⟩

private theorem observeAs_scalar_mono {η ξ s t} (h : ObservationEnvModel.InfoLE η ξ)
    (hr : termReady η s t = true)
    (hs : s ≠ .list ∧ s ≠ .map ∧ s ≠ .set ∧ s ≠ .data) :
    observeAs ι η s t = observeAs ι ξ s t := by
  obtain ⟨_,o,ho,ha,hb⟩ := termReady_mono (ι := ι) h hr
  exact ha.common_scalar hb (ho ▸ hs)

private theorem memberReady_interpret_mono {η ξ k t r} (h : ObservationEnvModel.InfoLE η ξ)
    (hr : memberReady η k t r = true) : memberReady ξ k t r = true ∧
      t.interpret ι η = t.interpret ι ξ := by
  cases ht : t.observe η with
  | none => simp [memberReady,ht] at hr
  | some o =>
    cases o <;> simp only [memberReady,ht] at hr <;> try cases hr
    all_goals
      have hi := t.observe_mono η ξ h
      have hh : t.observe ξ = t.observe η := by
        exact (Observation.OptionInfoLE.scalar (by simpa only [ht] using hi)
          (by simp [Observation.sort])).trans ht.symm
      rw [ht] at hh
      exact ⟨by simpa only [memberReady,hh] using hr,
        (Term.observe_sound_scalar ht (by simp [Observation.sort])).trans
          (Term.observe_sound_scalar hh (by simp [Observation.sort])).symm⟩

private theorem memberReady_mono {η ξ k t r} (h : ObservationEnvModel.InfoLE η ξ) (hr : memberReady η k t r = true) :
    memberReady ξ k t r = true ∧ observeAs ι η (.target k) t = observeAs ι ξ (.target k) t := by
  obtain ⟨ready, same⟩ := memberReady_interpret_mono (ι := ι) h hr
  exact ⟨ready, by simp only [observeAs, same]⟩

private theorem Pred.atom_mono {p : Pred} {η ξ : ObservationEnvModel}
    (h : ObservationEnvModel.InfoLE η ξ) (ha : p.atomReady η = true) :
    p.atomReady ξ = true ∧ p.atomValue ι η = p.atomValue ι ξ := by
  cases p with
  | truth | falsity => exact ⟨rfl,rfl⟩
  | and _ _ | or _ _ | not _ => cases ha
  | eq a b | le a b | lt a b =>
    have hs : termReady η .integer a = true ∧ termReady η .integer b = true := by simpa only [Pred.atomReady,Bool.and_eq_true] using ha
    have ea := observeAs_scalar_mono (ι := ι) h hs.1 (by decide)
    have eb := observeAs_scalar_mono (ι := ι) h hs.2 (by decide)
    exact ⟨by simp [Pred.atomReady,(termReady_mono (ι := ι) h hs.1).1,(termReady_mono (ι := ι) h hs.2).1],
      by simp only [Pred.atomValue,integerAs,ea,eb]; rfl⟩
  | compare s o a b =>
    have hs : Comparison.Allowed s o ∧ termReady η s a = true ∧ termReady η s b = true := by
      simpa only [Pred.atomReady,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ha
    have scalar : s ≠ .list ∧ s ≠ .map ∧ s ≠ .set ∧ s ≠ .data := by
      cases s <;> cases o <;> simp_all [Comparison.Allowed]
    exact ⟨by simp [Pred.atomReady,show decide (Comparison.Allowed s o) = true from decide_eq_true hs.1,
        (termReady_mono (ι := ι) h hs.2.1).1,(termReady_mono (ι := ι) h hs.2.2).1],
      by simp only [Pred.atomValue,observeAs_scalar_mono h hs.2.1 scalar,observeAs_scalar_mono h hs.2.2 scalar]⟩
  | floatClass w c a =>
    cases w <;>
      exact ⟨(termReady_mono (ι := ι) h ha).1,by simp only [Pred.atomValue,observeAs_scalar_mono h ha (by decide)]⟩
  | decimalRepresented a | charactersIn a lo hi =>
    exact ⟨(termReady_mono (ι := ι) h ha).1,by simp only [Pred.atomValue,observeAs_scalar_mono h ha (by decide)]⟩
  | member k a r =>
    have hr := (memberReady_mono (ι := ι) h ha).1
    have he := (memberReady_interpret_mono (ι := ι) h ha).2
    exact ⟨hr,by simp only [Pred.atomValue,observeAs,he]⟩
  | obsEq _ a b => cases ha
  | constructorIs a c =>
    obtain ⟨hr,o,_,hi,hj⟩ := termReady_mono (ι := ι) h ha
    refine ⟨hr,?_⟩
    simp only [Pred.atomValue]
    generalize observeAs ι η .data a = x at hi ⊢
    generalize observeAs ι ξ .data a = y at hj ⊢
    cases hi <;> cases hj <;> rfl

theorem Pred.evalWith_mono (p : Pred) (η ξ : ObservationEnvModel) (b : Bool)
    (h : ObservationEnvModel.InfoLE η ξ)
    (hp : p.evalWith η = some b) : p.evalWith ξ = some b := by
  induction p generalizing b with
  | and p q ihp ihq | or p q ihp ihq =>
    cases ep : p.evalWith η <;> cases eq : q.evalWith η
    all_goals try (simp only [Pred.evalWith,ep,eq,reduceCtorEq] at hp)
    all_goals first
      | contradiction
      | (rename_i bq; cases bq <;> simp_all [Pred.evalWith])
      | (rename_i bp; cases bp <;> simp_all [Pred.evalWith])
      | (rename_i bp bq; cases bp <;> cases bq <;> simp_all [Pred.evalWith])
    all_goals cases p.evalWith ξ with
      | none => rfl
      | some c => cases c <;> rfl
  | not p ih =>
    change (p.evalWith η).map Bool.not = some b at hp
    cases ep : p.evalWith η with
    | none => simp [ep] at hp
    | some c =>
      have he := ih c ep
      simpa only [Pred.evalWith,he] using (by simpa only [ep] using hp)
  | _ =>
    simp only [Pred.evalWith] at hp ⊢
    split at hp
    · rename_i hr
      obtain ⟨hr',he⟩ := Pred.atom_mono (ι := SymbolModel.empty) h hr
      simpa only [hr',↓reduceIte,←he] using hp
    · cases hp

end Benitoite.Release.Refinement
