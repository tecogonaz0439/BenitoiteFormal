import Benitoite.Release.Refinement.Surface.CheckFormationBase
import Benitoite.Release.Refinement.Declared

/-! 欄の受け手の名目型を、有限の案内と宣言表で照合する。 -/
namespace Benitoite.Release.Refinement.Surface.CheckFormation
open CheckCompare

mutual
  def observationLe (q : Input) (P : Refinement.Program) : Ty → Ty → Bool
    | .data d as, .data e bs => decide (d = e) && observationArgsLe q P (P.varianceFor d as.length) as bs
    | .scoped o _ i, .opaque p j => decide (o = p) && decide (j.Covers i)
    | a, b => normTyEq q.atoms a b
  termination_by a b => sizeOf a + sizeOf b
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  def observationArgsLe (q : Input) (P : Refinement.Program) : List Variance → List Ty → List Ty → Bool
    | [], [], [] => true
    | .covariant :: vs, a :: as, b :: bs => observationLe q P a b && observationArgsLe q P vs as bs
    | .contravariant :: vs, a :: as, b :: bs => observationLe q P b a && observationArgsLe q P vs as bs
    | .invariant :: vs, a :: as, b :: bs => normTyEq q.atoms a b && observationArgsLe q P vs as bs
    | _, _, _ => false
  termination_by _ as bs => sizeOf as + sizeOf bs
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
end

mutual
  theorem observationLe_sound {q P a b} (ha : a.Support (· ∈ q.atoms)) (hb : b.Support (· ∈ q.atoms))
      (h : observationLe q P a b = true) : Ty.LeQ P [] [] a b := by
    unfold observationLe at h
    split at h
    · rename_i d as e bs
      have hh := Bool.and_eq_true_iff.mp h
      have he : d = e := of_decide_eq_true hh.1
      subst e
      exact .data (observationArgsLe_sound ha hb hh.2)
    · rename_i o k i p j
      have hh := Bool.and_eq_true_iff.mp h
      have he : o = p := of_decide_eq_true hh.1
      subst p
      exact .trans (.scoped (of_decide_eq_true hh.2)) .scoped_forget
    · exact .convert ((normTyEq_spec ha hb).mp h)
  termination_by sizeOf a + sizeOf b
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem observationArgsLe_sound {q P vs as bs} (ha : Ty.SupportList (· ∈ q.atoms) as)
      (hb : Ty.SupportList (· ∈ q.atoms) bs) (h : observationArgsLe q P vs as bs = true) :
      TypeArgsLe P [] [] vs as bs := by
    cases vs with
    | nil => cases as <;> cases bs <;> simp only [observationArgsLe, Bool.false_eq_true] at h; exact .nil
    | cons v vs =>
      cases as with
      | nil => simp [observationArgsLe] at h
      | cons a as => cases bs with
        | nil => simp [observationArgsLe] at h
        | cons b bs =>
          cases v with
          | covariant =>
            simp only [observationArgsLe, Bool.and_eq_true] at h
            have hh := h
            exact .covariant_cons (observationLe_sound ha.1 hb.1 hh.1) (observationArgsLe_sound ha.2 hb.2 hh.2)
          | contravariant =>
            simp only [observationArgsLe, Bool.and_eq_true] at h
            have hh := h
            exact .contravariant_cons (observationLe_sound hb.1 ha.1 hh.1) (observationArgsLe_sound ha.2 hb.2 hh.2)
          | invariant =>
            simp only [observationArgsLe, Bool.and_eq_true] at h
            have hh := h
            exact .invariant_cons ((normTyEq_spec ha.1 hb.1).mp hh.1) (observationArgsLe_sound ha.2 hb.2 hh.2)
  termination_by sizeOf as + sizeOf bs
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
end

mutual
  theorem observationType_support (s : List Atom) (a : Ty) : a.observationType.Support (· ∈ s) := by
    cases a <;> simp only [Ty.observationType, Ty.Support]
    case data | tapp => exact observationTypes_support s _
    case refined a p => exact observationType_support s a
    all_goals simp [Eff.Support, Ty.SupportList]
  theorem observationTypes_support (s : List Atom) (as : List Ty) :
      Ty.SupportList (· ∈ s) (observationTypes as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨observationType_support s a, observationTypes_support s as⟩
end

def observationArgs (q : Input) (P : Refinement.Program) (d : DataName) (as bs : List Ty) : Bool :=
  observationArgsLe q P (P.varianceFor d as.length) (observationTypes as) (observationTypes bs)

theorem observationArgs_sound {q P d as bs} (h : observationArgs q P d as bs = true) :
    DataObservationLe P d as bs :=
  observationArgsLe_sound (observationTypes_support _ _) (observationTypes_support _ _) h

def substTy (q : Input) (ts : List Ty) (es : List Eff) (a : Ty) : Ty :=
  (a.rawBind (typeEnvAt 0 ts es)).normWith q.atoms

theorem rawSubst_support {q : Input} {a : Ty} {ts : List Ty} {es : List Eff} (ha : a.Support (· ∈ q.atoms))
    (ht : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    (a.rawBind (typeEnvAt 0 ts es)).Support (· ∈ q.atoms) :=
  Ty.rawBind_support _ _ _ _ ha
    (typeEnvAt_support_of_imp 0 ts es (Ty.SupportList.iff.mp ht) he (fun _ h => h))

theorem substTy_eq {q : Input} {a : Ty} {ts : List Ty} {es : List Eff} (ha : a.Support (· ∈ q.atoms))
    (ht : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    substTy q ts es a = a.subst ts es :=
  Ty.normWith_eq_norm q.atoms _ (rawSubst_support ha ht he)

theorem substTy_support {q : Input} {a : Ty} {ts : List Ty} {es : List Eff} (ha : a.Support (· ∈ q.atoms))
    (ht : Ty.SupportList (· ∈ q.atoms) ts) (he : ∀ e ∈ es, e.Support (· ∈ q.atoms)) :
    (substTy q ts es a).Support (· ∈ q.atoms) :=
  Ty.normWith_support q.atoms _ (rawSubst_support ha ht he)

private theorem valueEnv_support (s : List Atom) (ν : ObservationEnv) :
    SupportTransport (· ∈ s) (· ∈ s) (SubstEnv.valuesOnly ν) := by
  constructor
  · intro i; trivial
  constructor
  · intro e he; cases he
  intro a ha
  simp only [Eff.rawBind, SubstEnv.valuesOnly, instAtoms_nil, substAtoms_nil,
    rawBindTys, rowFails, List.length_nil, List.range_zero, List.filter_nil,
    List.flatMap_nil, List.append_nil, Eff.Support, Ty.SupportList, and_true]
  intro b hb
  have he : b = a := of_decide_eq_true hb
  exact he ▸ ha

/-- 評価済みの一引数を依存列へ渡す、有限の正規化を用いた具体化。 -/
def bindValueTel (q : Input) (v : Val) (t : Tel) : Tel :=
  Tel.normWith q.atoms (Tel.rawBind (Tel.argumentsEnv v) t)

theorem bindValueTel_eq {q : Input} {v : Val} {t : Tel} (ht : t.Support (· ∈ q.atoms)) :
    bindValueTel q v t = Tel.bind (Tel.argumentsEnv v) t := by
  apply Tel.normWith_eq_norm
  exact Tel.rawBind_support _ _ _ _ ht (valueEnv_support q.atoms _)

theorem bindValueTel_support {q : Input} {v : Val} {t : Tel} (ht : t.Support (· ∈ q.atoms)) :
    (bindValueTel q v t).Support (· ∈ q.atoms) := by
  have hs := Tel.rawBind_support _ _ (Tel.argumentsEnv v) t ht (valueEnv_support q.atoms _)
  unfold bindValueTel
  rw [Tel.normWith_eq_norm q.atoms _ hs]
  exact Tel.norm_support _ hs

/-- 範囲の像を具体化した後の有限支持を用いる。 -/
def instRangeTel (q : Input) (rs : List RangeExpr) (t : Tel) : Tel :=
  Tel.normWith q.atoms (Tel.rawBind (SubstEnv.rangesOnly rs) t)

theorem instRangeTel_eq {q : Input} {rs : List RangeExpr} {t : Tel}
    (ht : (Tel.rawMapRanges (rangeAt 0 rs) t).Support (· ∈ q.atoms)) :
    instRangeTel q rs t = Tel.instR rs t := by
  rw [Tel.rawMapRanges_rangesOnly] at ht
  rw [Tel.instR_eq_bind]
  exact Tel.normWith_eq_norm q.atoms _ ht

theorem instRangeTel_support {q : Input} {rs : List RangeExpr} {t : Tel}
    (ht : (Tel.rawMapRanges (rangeAt 0 rs) t).Support (· ∈ q.atoms)) :
    (instRangeTel q rs t).Support (· ∈ q.atoms) := by
  rw [Tel.rawMapRanges_rangesOnly] at ht
  unfold instRangeTel
  rw [Tel.normWith_eq_norm q.atoms _ ht]
  exact Tel.norm_support _ ht

/-- 項の sort を文脈から計算する。`Term.Shape` の一意な sort を返す。 -/
def termSort? (Γ : Ctx) : Term → Option «Sort»
  | .var i => match Γ[i]? with
    | some (some a) => a.sort?
    | _ => none
  | .integer _ => some .integer
  | .character _ => some .character
  | .float64 _ => some .float64
  | .float32 _ => some .float32
  | .decimal _ _ => some .decimal
  | .boolean _ => some .boolean
  | .unitValue => some .unit
  | .string _ => some .string
  | .listValue _ => some .list
  | .bytesValue _ => some .bytes
  | .mapValue _ _ => some .map
  | .setValue _ => some .set
  | .dataValue _ _ => some .data
  | .targetValue _ t => some (.target t.kind)
  | .field r t => if termSort? Γ t = some .data then some r.result else none
  | .measure m t => if termSort? Γ t = some m.input then some m.output else none
  | .add a b => if termSort? Γ a = some .integer ∧ termSort? Γ b = some .integer then some .integer else none
  | .neg a => if termSort? Γ a = some .integer then some .integer else none
  | .scale _ a => if termSort? Γ a = some .integer then some .integer else none
  | .app _ sig _ => match sig.result with
    | .fixed s => some s
    | .tvar _ | .unobserved => none

theorem termSort?_sound {Γ : Ctx} : {t : Term} → {s : «Sort»} → termSort? Γ t = some s → t.Shape Γ s
  | .var i, s, h => by
    simp only [termSort?] at h
    cases hi : Γ[i]? with
    | none => simp [hi] at h
    | some x => cases x with
      | none => simp [hi] at h
      | some a => simp only [hi] at h; exact ⟨a, hi, h⟩
  | .field r t, s, h => by
    simp only [termSort?] at h
    split at h
    · rename_i ht; cases h; exact ⟨termSort?_sound ht, rfl⟩
    · cases h
  | .measure m t, s, h => by
    simp only [termSort?] at h
    split at h
    · rename_i ht; cases h; exact ⟨termSort?_sound ht, rfl⟩
    · cases h
  | .add a b, s, h => by
    simp only [termSort?] at h
    split at h
    · rename_i ht; cases h; exact ⟨termSort?_sound ht.1, termSort?_sound ht.2, rfl⟩
    · cases h
  | .neg a, s, h => by
    simp only [termSort?] at h
    split at h
    · rename_i ht; cases h; exact ⟨termSort?_sound ht, rfl⟩
    · cases h
  | .scale _ a, s, h => by
    simp only [termSort?] at h
    split at h
    · rename_i ht; cases h; exact ⟨termSort?_sound ht, rfl⟩
    · cases h
  | .integer _, s, h | .character _, s, h | .float64 _, s, h | .float32 _, s, h
  | .decimal _ _, s, h | .boolean _, s, h | .unitValue, s, h | .string _, s, h
  | .listValue _, s, h | .bytesValue _, s, h | .mapValue _ _, s, h | .setValue _, s, h
  | .dataValue _ _, s, h | .targetValue _ _, s, h => by
    simp only [termSort?, Option.some.injEq] at h; subst h; rfl
  | .app _ sig _, s, h => by
    unfold Term.Shape
    simp only [termSort?] at h
    cases hs : sig.result with
    | fixed t =>
        simp only [hs] at h
        cases h
        rfl
    | tvar i =>
        simp only [hs] at h
        cases h
    | unobserved =>
        simp only [hs] at h
        cases h

/-- 観測の型が型変数か型変数の適用であるかの計算。 -/
def obsFlexible (a : Ty) : Bool :=
  match a.observationType with
  | .tvar _ | .tapp _ _ => true
  | _ => false

theorem obsFlexible_iff (a : Ty) : obsFlexible a = true ↔ a.ObsFlexible := by
  unfold obsFlexible Ty.ObsFlexible
  cases a.observationType <;> simp

/-- 欄の項が、型引数を代入した宣言の欄型に合うかの計算。data の欄では、欄の案内の検査の結果 `r` を受ける。 -/
def fitWith (q : Input) (P : Refinement.Program) (Γ : Ctx) (t : Term) (a : Ty)
    (r : Option (DataName × List Ty)) : Bool :=
  match (a.normWith q.atoms).core with
  | .data d us => match r with
    | some (e, vs) => decide (e = d) &&
        (rawTyEq q.atoms (.data d vs) (.data d us) || observationArgs q P d vs us)
    | none => false
  | _ => match a.sort? with
    | some s => decide (s ≠ .data) && decide (termSort? Γ t = some s)
    | none =>
      if obsFlexible a then
        match t with
        | .var x => match Γ[x]? with
          | some (some b) => rawTyEq q.atoms b.observationType a.observationType
          | _ => false
        | _ => false
      else true

theorem fitWith_sound {q P Γ t a r} (ha : a.Support (· ∈ q.atoms))
    (hr : ∀ e vs, r = some (e, vs) → Term.HasData P Γ t e vs ∧ Ty.SupportList (· ∈ q.atoms) vs)
    (h : fitWith q P Γ t a r = true) : Term.SlotFits P Γ t a := by
  unfold fitWith at h
  split at h
  · rename_i d us hc
    have hcore : a.norm.core = .data d us := by simpa only [Ty.normWith_eq_norm q.atoms a ha] using hc
    split at h
    · rename_i e vs
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hle⟩ := h
      obtain ⟨hdv, hvs⟩ := hr e vs rfl
      rcases hle with heq | hle
      · have hus : Ty.SupportList (· ∈ q.atoms) us := by
          have hs := (Ty.support_core_iff (· ∈ q.atoms) (a.normWith q.atoms)).mpr
            (Ty.normWith_support q.atoms a ha)
          simpa only [hc, Ty.Support] using hs
        have he := (rawTyEq_spec (by simpa only [Ty.Support] using hvs)
          (by simpa only [Ty.Support] using hus)).mp heq
        cases he
        exact .data hcore hdv
      · exact .data hcore (.widen hdv (observationArgs_sound hle))
    · cases h
  · split at h
    · rename_i s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sorted hs h.1 (termSort?_sound h.2)
    · rename_i hs
      split at h
      · rename_i hf
        split at h
        · rename_i x
          split at h
          · rename_i b hx
            have he := (rawTyEq_spec (observationType_support _ _) (observationType_support _ _)).mp h
            exact .var hx he
          · cases h
        · cases h
      · rename_i hf
        exact .rigid hs (fun h' => hf ((obsFlexible_iff a).mpr h'))

def erasedTyFits (q : Input) : ErasedTy → Ty → Bool
  | .sort s, a => decide (a.HasSort s)
  | .data d _, a => match (a.normWith q.atoms).core with
    | .data e _ => decide (d = e)
    | _ => false
  | .list _, a => decide (a.HasSort .list)
  | .map _ _, a => decide (a.HasSort .map)
  | .set _, a => decide (a.HasSort .set)
  | .tvar _, _ | .other, _ => true

def erasedTyListFits (q : Input) : ErasedTyList → List Ty → Bool
  | .nil, [] => true
  | .cons e es, a :: as => erasedTyFits q e a && erasedTyListFits q es as
  | _, _ => false

theorem erasedTyFits_sound {q e a} (ha : a.Support (· ∈ q.atoms))
    (h : erasedTyFits q e a = true) : e.Fits a := by
  cases e with
  | sort s =>
      simp only [erasedTyFits, ErasedTy.Fits] at h ⊢
      exact of_decide_eq_true h
  | data d args =>
      simp only [erasedTyFits, ErasedTy.Fits] at h ⊢
      split at h
      · rename_i e' us he
        have hd : _ = _ := of_decide_eq_true h
        refine ⟨us, ?_⟩
        rw [Ty.normWith_eq_norm q.atoms a ha] at he
        subst hd
        exact he
      · cases h
  | list _ =>
      simp only [erasedTyFits, ErasedTy.Fits] at h ⊢
      exact of_decide_eq_true h
  | map _ _ =>
      simp only [erasedTyFits, ErasedTy.Fits] at h ⊢
      exact of_decide_eq_true h
  | set _ =>
      simp only [erasedTyFits, ErasedTy.Fits] at h ⊢
      exact of_decide_eq_true h
  | tvar _ => trivial
  | other => trivial

theorem erasedTyListFits_sound {q es ts} (ht : Ty.SupportList (· ∈ q.atoms) ts)
    (h : erasedTyListFits q es ts = true) : es.Fits ts := by
  match es, ts with
  | .nil, [] => simp [ErasedTyList.Fits]
  | .nil, _ :: _ => simp [erasedTyListFits] at h
  | .cons _ _, [] => simp [erasedTyListFits] at h
  | .cons e rest, a :: as =>
      simp only [erasedTyListFits, ErasedTyList.Fits, Bool.and_eq_true] at h ⊢
      exact ⟨erasedTyFits_sound ht.1 h.1, erasedTyListFits_sound ht.2 h.2⟩
termination_by sizeOf es
decreasing_by simp_wf; omega

mutual
  /-- 有限の案内をそのまま証拠とせず、各変数・構成子・欄・読み替えを検査する。 -/
  def dataCheck (q : Input) (P : Refinement.Program) (Γ : Ctx) (t : Term) : DataHint → Option (DataName × List Ty)
    | .var => match t with
      | .var i => match Γ[i]? with
        | some (some a) => match (a.normWith q.atoms).core with
          | .data d ts => some (d, ts)
          | _ => none
        | _ => none
      | _ => none
    | .value ts hs => match t with
      | .dataValue c slots => match P.cons c with
        | some cd =>
          if cd.ntys = ts.length ∧ slots.length = cd.args.length ∧
              slotsCheck q P Γ ts slots cd.args hs = true then some (cd.data, ts) else none
        | none => none
      | _ => none
    | .field h => match t with
      | .field ref receiver =>
        match dataCheck q P Γ receiver h, P.cons ref.constructor with
        | some (d, ts), some cd => match cd.args[ref.position]? with
          | some a =>
            if d = ref.owner ∧ cd.data = ref.owner ∧ cd.ntys = ts.length then
              if wfTy q 0 cd.ntys 0 a && decide ((substTy q ts [] a).HasSort ref.result) then
                match ((substTy q ts [] a).normWith q.atoms).core with
                | .data d us => some (d, us)
                | _ => none
              else none
            else none
          | none => none
        | _, _ => none
      | _ => none
    | .widen h ts => match dataCheck q P Γ t h with
      | some (d, as) => if observationArgs q P d as ts then some (d, ts) else none
      | none => none
    | .app ts => match t with
      | .app (.builtin .listAt) sig _ =>
          match sig.resultData with
          | some (d, ets) => if erasedTyListFits q ets ts then some (d, ts) else none
          | none => none
      | _ => none
  /-- 構成子の値の各欄を、欄ごとの案内で宣言の欄型（型引数を代入したもの）に照らす。 -/
  def slotsCheck (q : Input) (P : Refinement.Program) (Γ : Ctx) (ts : List Ty) :
      List (Option Term) → List Ty → List DataHint → Bool
    | [], [], _ => true
    | none :: xs, _ :: as, _ :: hs => slotsCheck q P Γ ts xs as hs
    | some t :: xs, a :: as, h :: hs =>
      wfTy q 0 ts.length 0 a && fitWith q P Γ t (substTy q ts [] a) (dataCheck q P Γ t h) &&
        slotsCheck q P Γ ts xs as hs
    | _, _, _ => false
end

mutual
  theorem dataCheck_sound {q P Γ t hint d ts} (hq : q.Sound P) (hΓ : CtxSupport q.atoms Γ)
      (hh : hint.Support q.atoms) (h : dataCheck q P Γ t hint = some (d, ts)) :
      Term.HasData P Γ t d ts ∧ Ty.SupportList (· ∈ q.atoms) ts := by
    match hint with
    | .var =>
      cases t <;> simp only [dataCheck, reduceCtorEq] at h
      rename_i i
      cases hi : Γ[i]? with
      | none => simp [hi] at h
      | some x => cases x with
        | none => simp [hi] at h
        | some a =>
          rw [hi] at h
          cases he : (a.normWith q.atoms).core <;> simp only [he, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          rename_i e us
          obtain ⟨rfl, rfl⟩ := h
          have ha := hΓ i a hi
          have hc : a.norm.core = .data e us := by simpa only [Ty.normWith_eq_norm q.atoms a ha] using he
          exact ⟨.var hi hc, by
            have hs := (Ty.support_core_iff (· ∈ q.atoms) (a.normWith q.atoms)).mpr
              (Ty.normWith_support q.atoms a ha)
            simpa only [he, Ty.Support] using hs⟩
    | .value us hs =>
      cases t <;> simp only [dataCheck, reduceCtorEq] at h
      rename_i c slots
      cases hc : P.cons c with
      | none => simp [hc] at h
      | some cd =>
        simp only [hc] at h
        split at h
        · rename_i hvalid
          cases h
          refine ⟨.value hc rfl hvalid.1 hvalid.2.1 ?_, hh.1⟩
          exact slotsCheck_sound hq hΓ hh.1 hh.2 (fun a ha => Ty.SupportList.iff.mp (hq.fields _ _ hc) a ha)
            hvalid.2.2
        · cases h
    | .field hint =>
      cases t <;> simp only [dataCheck, reduceCtorEq] at h
      rename_i ref receiver
      cases hr : dataCheck q P Γ receiver hint with
      | none => simp [hr] at h
      | some result =>
        obtain ⟨owner, us⟩ := result
        obtain ⟨hdata, hus⟩ := dataCheck_sound (hint := hint) hq hΓ hh hr
        cases hc : P.cons ref.constructor with
        | none => simp [hr, hc] at h
        | some cd =>
          cases ha : cd.args[ref.position]? with
          | none => simp [hr, hc, ha] at h
          | some a =>
            simp only [hr, hc, ha] at h
            split at h
            · rename_i hvalid
              have howner : owner = ref.owner := hvalid.1
              subst owner
              split at h
              · rename_i hforms
                have hforms' := Bool.and_eq_true_iff.mp hforms
                have hs := Ty.SupportList.iff.mp (hq.fields _ _ hc) a (List.mem_of_getElem? ha)
                have hsub := substTy_eq (q := q) (es := []) hs hus (by simp)
                have hsubsup := substTy_support (q := q) (es := []) hs hus (by simp)
                cases he : ((substTy q us [] a).normWith q.atoms).core <;>
                  simp only [he, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
                rename_i e vs
                obtain ⟨rfl, rfl⟩ := h
                have hn : (a.subst us []).norm.core = .data e vs := by
                  rw [Ty.normWith_eq_norm q.atoms _ hsubsup] at he
                  simpa only [hsub] using he
                exact ⟨.field hdata hc hvalid.2.1 hvalid.2.2 ha (wfTy_sound hs hforms'.1)
                  (by simpa only [hsub] using of_decide_eq_true hforms'.2) hn, by
                    have hsp := (Ty.support_core_iff (· ∈ q.atoms) ((substTy q us [] a).normWith q.atoms)).mpr
                      (Ty.normWith_support q.atoms _ hsubsup)
                    simpa only [he, Ty.Support] using hsp⟩
              · cases h
            · cases h
    | .widen hint us =>
      cases hr : dataCheck q P Γ t hint with
      | none => simp [dataCheck, hr] at h
      | some result =>
        obtain ⟨owner, vs⟩ := result
        simp only [dataCheck, hr] at h
        split at h
        · rename_i hle
          cases h
          exact ⟨.widen (dataCheck_sound hq hΓ hh.1 hr).1 (observationArgs_sound hle), hh.2⟩
        · cases h
    | .app us =>
      cases t with
      | app f sig xs =>
        cases f with
        | builtin b =>
          cases b with
          | intDiv => simp [dataCheck] at h
          | intMod => simp [dataCheck] at h
          | listSlice => simp [dataCheck] at h
          | listAt =>
            simp only [dataCheck] at h
            cases hdata : sig.resultData with
            | none => simp [hdata] at h
            | some pair =>
              obtain ⟨owner, erased⟩ := pair
              simp only [hdata] at h
              split at h
              · rename_i hfits
                cases h
                exact ⟨Term.HasData.app hdata (erasedTyListFits_sound hh hfits), hh⟩
              · cases h
        | defined _ => simp [dataCheck] at h
        | param _ => simp [dataCheck] at h
      | _ => simp [dataCheck] at h
  theorem slotsCheck_sound {q P Γ ts xs as hs} (hq : q.Sound P) (hΓ : CtxSupport q.atoms Γ)
      (hts : Ty.SupportList (· ∈ q.atoms) ts) (hhs : DataHint.SupportAll q.atoms hs)
      (has : ∀ a ∈ as, a.Support (· ∈ q.atoms))
      (h : slotsCheck q P Γ ts xs as hs = true) : Term.SlotsFit P Γ ts xs as := by
    match hs, xs, as with
    | _, [], [] => exact .nil
    | _ :: hs, none :: xs, a :: as =>
      simp only [slotsCheck] at h
      exact .none (slotsCheck_sound hq hΓ hts hhs.2 (fun b hb => has b (List.mem_cons_of_mem _ hb)) h)
    | hint :: hs, some t :: xs, a :: as =>
      simp only [slotsCheck, Bool.and_eq_true] at h
      obtain ⟨⟨hw, hf⟩, hrest⟩ := h
      have ha := has a List.mem_cons_self
      have hsub := substTy_eq (q := q) (es := []) ha hts (by simp)
      have hsubsup := substTy_support (q := q) (es := []) ha hts (by simp)
      refine .some (wfTy_sound ha hw) ?_
        (slotsCheck_sound hq hΓ hts hhs.2 (fun b hb => has b (List.mem_cons_of_mem _ hb)) hrest)
      rw [← hsub]
      exact fitWith_sound hsubsup (fun e vs he => dataCheck_sound hq hΓ hhs.1 he) hf
    | [], none :: _, _ :: _ | [], some _ :: _, _ :: _ => simp [slotsCheck] at h
    | _, [], _ :: _ | _, _ :: _, [] => simp [slotsCheck] at h
end

end Benitoite.Release.Refinement.Surface.CheckFormation
