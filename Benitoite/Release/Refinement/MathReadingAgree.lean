import Benitoite.Release.Refinement.MathReadingEval

/-!
# 束縛の下の数学の意味の戻しと、評価器の表と記号の意味の一致（試行）

値の番号をずらした型の数学の意味から、もとの型の意味へ戻す向き（`MathMeaning.unshiftV`）と、型付けの
`bindParams`（仮引数の列を一度に足す文脈）に合わせた環境の型の意味（`ObservationEnvModel.MathCtx.bindParams`）を置く。

燃料つきの評価器の表 `g` が記号の意味 `ι` と一致する（`FuelTable.Agrees`。`g` で値の出る定義した記号の適用で、`ι` が
同じ値を持つ）とき、燃料の尽きない項と述語の値は `ι` で読む値と同じである。この補題から、表の単調性と、値の出る適用で
標準のモデルが定義の式を満たすことが出る。

data の型引数の部分型を、宣言の分散の表で共変・反変・不変に分ける数学の読みの判断（`TypeArgsLeR`）と、依存の関数の
仮引数の列の判断（`TelLeR`・`TelClosureR`）も置く。どれも型付けの規則・論理の導出・主な定理にはつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 値の番号のずらしの逆の向き -/

theorem Ty.shiftV_eq_data {a : Ty} {k c : Nat} {d : DataName} {ts' : List Ty}
    (h : a.shiftV k c = .data d ts') : ∃ ts, a = .data d ts ∧ ts' = ts.map (Ty.shiftV k c) := by
  cases a <;> simp [Ty.shiftV] at h
  case data d' ts =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ts, rfl, rfl⟩

theorem Ty.shiftV_eq_list {a : Ty} {k c : Nat} {b' : Ty}
    (h : a.shiftV k c = .list b') : ∃ b, a = .list b ∧ b' = b.shiftV k c := by
  cases a <;> simp [Ty.shiftV] at h
  case list b =>
    exact ⟨b, rfl, h.symm⟩

mutual
  /-- 値の番号をずらした型の意味を、番号の対応する環境から、もとの型の意味へ戻す（`MathMeaning.shiftV` の逆）。
  data の形は構成子の欄の型の閉性を持つので、欄の型の代入とずらしが入れ替わる。 -/
  theorem MathMeaning.unshiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {a a' : Ty} {o : Option Observation}
      (h : MathMeaning cons ι η' a' o) (he : a' = a.shiftV k c) : MathMeaning cons ι η a o :=
    match h, he with
    | .mk hs hp, he => .mk (MathShape.unshiftV hη hs (by rw [he, Ty.norm_shiftV, Ty.core_shiftV])) (by
        subst he
        intro q hq
        have h' := hp (Pred.shiftV k (c + 1) q) (by
          rw [Ty.norm_shiftV, Ty.predicates_shiftV]
          exact List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [Pred.shiftV, Pred.interpret_rename_model, ObservationEnvModel.withSelf_shiftIndex hη] at h'
        exact h')
  theorem MathShape.unshiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {t t' : Ty} {o : Option Observation}
      (h : MathShape cons ι η' t' o) (he : t' = t.shiftV k c) : MathShape cons ι η t o :=
    match h, he with
    | .unobserved hs, he => .unobserved (by rw [he, Ty.sort?_shiftV] at hs; exact hs)
    | .sorted hs hd hl hob, he => .sorted (by rw [he, Ty.sort?_shiftV] at hs; exact hs) hd hl hob
    | @MathShape.data _ _ _ d ts' c' fs cd hc hd hn hw hf, he => by
      obtain ⟨ts, rfl, hts⟩ := Ty.shiftV_eq_data he.symm
      have he' : cd.args.map (Ty.subst ts' []) = (cd.args.map (Ty.subst ts [])).map (Ty.shiftV k c) := by
        rw [hts, List.map_map]
        exact List.map_congr_left (fun b hb => (Ty.subst_shiftV_closed (hw b hb) ts k c).symm)
      exact .data hc hd (by rw [hn, hts, List.length_map]) hw (MathMeanings.unshiftV hη hf he')
    | .list hx, he => by
      obtain ⟨b, rfl, hb⟩ := Ty.shiftV_eq_list he.symm
      exact .list (MathMeaningEach.unshiftV hη hx hb)
  theorem MathMeanings.unshiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {as bs : List Ty} {os : List (Option Observation)}
      (h : MathMeanings cons ι η' bs os) (he : bs = as.map (Ty.shiftV k c)) : MathMeanings cons ι η as os :=
    match h, he with
    | .nil, he => by
      cases as with
      | nil => exact .nil
      | cons _ _ => simp at he
    | .cons h hs, he => by
      cases as with
      | nil => simp at he
      | cons a as =>
        simp only [List.map_cons, List.cons.injEq] at he
        exact .cons (MathMeaning.unshiftV hη h he.1) (MathMeanings.unshiftV hη hs he.2)
  theorem MathMeaningEach.unshiftV {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
      (hη : ∀ i, η' (shiftIndex k c i) = η i) {a a' : Ty} {xs : List (Option Observation)}
      (h : MathMeaningEach cons ι η' a' xs) (he : a' = a.shiftV k c) : MathMeaningEach cons ι η a xs :=
    match h with
    | .nil => .nil
    | .cons h hs => .cons (MathMeaning.unshiftV hη h he) (MathMeaningEach.unshiftV hη hs he)
end

/-- 値の番号のずらしは、型の数学の意味を変えない（二つの向き）。 -/
theorem MathMeaning.shiftV_iff {cons ι} {η η' : ObservationEnvModel} {k c : Nat}
    (hη : ∀ i, η' (shiftIndex k c i) = η i) {a : Ty} {o : Option Observation} :
    MathMeaning cons ι η' (a.shiftV k c) o ↔ MathMeaning cons ι η a o :=
  ⟨fun h => h.unshiftV hη rfl, fun h => h.shiftV hη⟩

/-- 一つの束縛の下の型の意味を外へ戻す: 自己を置いた環境で一つずらした型の意味を満たす観測は、外の環境で型の意味を
満たす（`C_Let`・`C_Match` の結論を束縛の外へ戻す向き）。 -/
theorem MathMeaning.unshift_withSelf {cons ι η a o} (o' : Option Observation)
    (h : MathMeaning cons ι (η.withSelf o') (a.shiftV 1 0) o) : MathMeaning cons ι η a o :=
  h.unshiftV (ObservationEnvModel.withSelf_shift_one η o') rfl

/-! ## 仮引数の列を一度に足した文脈（`bindParams`） -/

/-- 仮引数の観測の列を先頭に置いた環境。番号の付け方は `bindParams` と `ObservationEnvModel.ofArgs` と同じく、
番号 0 が最後の仮引数である。外の変数は仮引数の数だけ後ろにずれる。 -/
def ObservationEnvModel.bindArgs (η : ObservationEnvModel) (os : List (Option Observation)) :
    ObservationEnvModel :=
  fun i => if i < os.length then (os.reverse[i]?).join else η (i - os.length)

theorem ObservationEnvModel.bindArgs_shift (η : ObservationEnvModel) (os : List (Option Observation)) :
    ∀ i, (η.bindArgs os) (shiftIndex os.length 0 i) = η i := by
  intro i
  have h : ¬ (i + os.length < os.length) := by omega
  simp [ObservationEnvModel.bindArgs, shiftIndex, h]

/-- 一つの仮引数を足した環境は、自己を置いた環境である。 -/
theorem ObservationEnvModel.bindArgs_single (η : ObservationEnvModel) (o : Option Observation) :
    η.bindArgs [o] = η.withSelf o := by
  funext i
  cases i with
  | zero => simp [ObservationEnvModel.bindArgs, ObservationEnvModel.withSelf]
  | succ i => simp [ObservationEnvModel.bindArgs, ObservationEnvModel.withSelf]

/-- 型の列の意味は、位置ごとの意味である。 -/
theorem MathMeanings.get? {cons ι η} :
    ∀ {as : List Ty} {os : List (Option Observation)}, MathMeanings cons ι η as os →
      ∀ {i : Nat} {a : Ty}, as[i]? = some a → ∃ o, os[i]? = some o ∧ MathMeaning cons ι η a o
  | [], _, _, i, a, hi => by simp at hi
  | _ :: _, _, .cons h hs, i, a, hi => by
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, h⟩
    | succ i => simpa using MathMeanings.get? hs (by simpa using hi)

theorem MathMeanings.length_eq {cons ι η} :
    ∀ {as : List Ty} {os : List (Option Observation)}, MathMeanings cons ι η as os → os.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [MathMeanings.length_eq hs]

/-- 仮引数の列を一度に足した文脈（型付けの `bindParams`。仮引数の型は外の文脈で読み、仮引数の数だけずらす）の
数学の意味: 外の環境が文脈の型の意味を満たし、仮引数の観測の列が仮引数の型の列の意味を満たせば、観測の列を先頭に
置いた環境は足した文脈の型の意味を満たす。 -/
theorem ObservationEnvModel.MathCtx.bindParams {cons ι} {η : ObservationEnvModel} {Γ : Ctx} {ps : List Ty}
    {os : List (Option Observation)} (hΓ : ObservationEnvModel.MathCtx cons ι η Γ)
    (hps : MathMeanings cons ι η ps os) :
    ObservationEnvModel.MathCtx cons ι (η.bindArgs os) (Benitoite.Release.Refinement.bindParams Γ ps) := by
  have hl : os.length = ps.length := hps.length_eq
  have hsh : ∀ i, (η.bindArgs os) (shiftIndex ps.length 0 i) = η i := by
    rw [← hl]; exact ObservationEnvModel.bindArgs_shift η os
  intro i b hb
  unfold Benitoite.Release.Refinement.bindParams at hb
  by_cases hi : i < ps.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_reverse hi] at hb
    cases hp : ps[ps.length - 1 - i]? with
    | none => simp [hp] at hb
    | some a =>
      simp only [hp, Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨o, ho, hm⟩ := MathMeanings.get? hps hp
      have hv : (η.bindArgs os) i = o := by
        have hi' : i < os.length := by omega
        unfold ObservationEnvModel.bindArgs
        rw [ite_eq_left hi', List.getElem?_reverse hi', hl, ho, Option.join_some]
      rw [hv]
      exact hm.shiftV hsh
  · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_reverse,
      List.getElem?_map] at hb
    cases hg : Γ[i - ps.length]? with
    | none => simp [hg] at hb
    | some x =>
      cases x with
      | none => simp [hg] at hb
      | some a' =>
        simp only [hg, Option.map_some, Option.some.injEq] at hb
        subst hb
        have hv : (η.bindArgs os) i = η (i - ps.length) := by
          have hi' : ¬ i < os.length := by omega
          unfold ObservationEnvModel.bindArgs
          rw [ite_eq_right hi', hl]
        rw [hv]
        exact (hΓ _ a' hg).shiftV hsh

/-- 一つの型を足した文脈（`Ctx.extend`）は、一つの仮引数の `bindParams` である。 -/
theorem Ctx.extend_eq_bindParams (Γ : Ctx) (a : Ty) :
    Γ.extend a = Benitoite.Release.Refinement.bindParams Γ [a] := by
  simp [Ctx.extend, Benitoite.Release.Refinement.bindParams]

/-- `MathCtx.extend` は `MathCtx.bindParams` の系である。 -/
theorem ObservationEnvModel.MathCtx.extend_of_bindParams {cons ι} {η : ObservationEnvModel} {Γ : Ctx} {a : Ty}
    {o : Option Observation} (hΓ : ObservationEnvModel.MathCtx cons ι η Γ) (ha : MathMeaning cons ι η a o) :
    ObservationEnvModel.MathCtx cons ι (η.withSelf o) (Γ.extend a) := by
  rw [Ctx.extend_eq_bindParams, ← ObservationEnvModel.bindArgs_single]
  exact hΓ.bindParams (.cons ha .nil)

/-- パターン `[h, ..t]` の束縛を `bindParams` で一度に足した形（`MathCtx.extend_list_cons` の `bindParams` の版）:
文脈の変数 `xs : List[a]` の値が `x :: rest` なら、仮引数の型の列 `[a, List[a]]` と観測の列 `[x, rest]` を足した文脈の
型の意味を、観測の列を先頭に置いた環境が満たす。 -/
theorem ObservationEnvModel.MathCtx.bindParams_list_cons {cons ι} {η : ObservationEnvModel} {Γ : Ctx} {a : Ty}
    {i : Nat} {x : Option Observation} {rest : List (Option Observation)}
    (hΓ : ObservationEnvModel.MathCtx cons ι η Γ) (hi : Γ[i]? = some (some (.list a)))
    (hv : η i = some (.listValue (x :: rest))) :
    ObservationEnvModel.MathCtx cons ι (η.bindArgs [x, some (.listValue rest)])
      (Benitoite.Release.Refinement.bindParams Γ [a, .list a]) := by
  have hm := hΓ i _ hi
  rw [hv] at hm
  obtain ⟨hx, hr⟩ := MathMeaning.list_head_tail hm
  exact hΓ.bindParams (.cons hx (.cons hr .nil))

/-! ## 評価器の表と記号の意味の一致 -/

/-- 表 `g` で値の出る定義した記号の適用で、記号の意味 `ι` が同じ値を持つ。 -/
def FuelTable.Agrees (g : FuelTable) (ι : SymbolModel) : Prop :=
  ∀ f τs os o, g f τs os = some o → ι.apply (.defined f) τs os = o

/-- 記号の意味 `ι` が、型変数の割当 `τs` の燃料の記号の意味と、表に依らない部分で同じである（引数の記号の適用は
値を持たず、型変数の割当は `τs`）。 -/
structure SymbolModel.FitsFuel (ι : SymbolModel) (τs : List (Option «Sort»)) : Prop where
  param : ∀ n τs' os, ι.apply (.param n) τs' os = none
  tvar : ∀ i, ι.tvarSort i = (τs[i]?).join

/-- 表の順序: `g` で値の出る適用は、`g'` で同じ値を持つ。 -/
def FuelTable.Le (g g' : FuelTable) : Prop :=
  ∀ f τs os o, g f τs os = some o → g' f τs os = some o

section FuelAgree

variable {g : FuelTable} {τs : List (Option «Sort»)} {ι : SymbolModel}

theorem SortSlot.resolve_ofFuel (hf : ι.FitsFuel τs) (s : SortSlot) :
    s.resolve (SymbolModel.ofFuel g τs) = s.resolve ι := by
  cases s <;> simp [SortSlot.resolve, SymbolModel.ofFuel, hf.tvar]

theorem SymbolSig.resolvedTypeArgs_ofFuel (hf : ι.FitsFuel τs) (sig : SymbolSig) :
    sig.resolvedTypeArgs (SymbolModel.ofFuel g τs) = sig.resolvedTypeArgs ι := by
  unfold SymbolSig.resolvedTypeArgs
  exact List.map_congr_left (fun s _ => SortSlot.resolve_ofFuel hf s)

theorem SymbolModel.applyRef_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {f : SymbolRef} {sig : SymbolSig}
    {vs : List (Option Observation)}
    (hok : (match f with
      | .defined n => (g n (sig.resolvedTypeArgs (SymbolModel.ofFuel g τs)) vs).isSome
      | _ => true) = true) :
    (SymbolModel.ofFuel g τs).applyRef f sig vs = ι.applyRef f sig vs := by
  cases f with
  | defined n =>
    simp only at hok
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hok
    show (g n (sig.resolvedTypeArgs (SymbolModel.ofFuel g τs)) vs).join =
      ι.apply (.defined n) (sig.resolvedTypeArgs ι) vs
    rw [ho, Option.join_some, ← SymbolSig.resolvedTypeArgs_ofFuel (g := g) hf sig]
    exact (hA _ _ _ _ ho).symm
  | param n => simp [SymbolModel.applyRef, SymbolModel.ofFuel, hf.param]
  | builtin b => rfl

mutual
  /-- 燃料の尽きない項の値は、表と一致する記号の意味で読む値と同じである。 -/
  theorem Term.interpret_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {t : Term} {η : ObservationEnvModel}
      (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
      t.interpret (SymbolModel.ofFuel g τs) η = t.interpret ι η := by
    cases t
    case field r t =>
      exact interpretPath_ofFuel hA hf (rs := [r]) (by simpa only [Term.fuelOk] using h)
    case app f sig args =>
      simp only [Term.fuelOk, Bool.and_eq_true] at h
      simp only [Term.interpret]
      rw [SymbolModel.applyRef_ofFuel hA hf h.2, symArgs_ofFuel hA hf h.1, SortSlot.resolve_ofFuel hf]
    all_goals
      simp only [Term.fuelOk, Bool.and_eq_true] at h
      simp only [Term.interpret] <;> first
      | rfl
      | rw [Term.interpret_ofFuel hA hf h]
      | rw [Term.interpret_ofFuel hA hf h.1, Term.interpret_ofFuel hA hf h.2]
      | rw [interpretSlots_ofFuel hA hf h]
      | rw [interpretSlots_ofFuel hA hf h.1, interpretSlots_ofFuel hA hf h.2]
  termination_by structural t

  theorem symArgs_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {ss : List SortSlot} {xs : List (Option Term)}
      {η : ObservationEnvModel} (h : Term.slotsFuelOk g (SymbolModel.ofFuel g τs) η xs = true) :
      symArgs (SymbolModel.ofFuel g τs) η ss xs = symArgs ι η ss xs := by
    cases xs with
    | nil => simp only [symArgs]
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.slotsFuelOk] at h
        simp only [symArgs]
        rw [symArgs_ofFuel hA hf h]
      | some t =>
        simp only [Term.slotsFuelOk, Bool.and_eq_true] at h
        simp only [symArgs]
        rw [Term.interpret_ofFuel hA hf h.1, symArgs_ofFuel hA hf h.2]
  termination_by structural xs

  theorem interpretSlots_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {xs : List (Option Term)}
      {η : ObservationEnvModel} (h : Term.slotsFuelOk g (SymbolModel.ofFuel g τs) η xs = true) :
      interpretSlots (SymbolModel.ofFuel g τs) η xs = interpretSlots ι η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.slotsFuelOk] at h
        exact congrArg (none :: ·) (interpretSlots_ofFuel hA hf h)
      | some t =>
        simp only [Term.slotsFuelOk, Bool.and_eq_true] at h
        simp only [interpretSlots]
        rw [Term.interpret_ofFuel hA hf h.1, interpretSlots_ofFuel hA hf h.2]
  termination_by structural xs

  theorem interpretPath_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {t : Term} {rs : List FieldRef}
      {η : ObservationEnvModel} (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
      interpretPath (SymbolModel.ofFuel g τs) η rs t = interpretPath ι η rs t := by
    cases t with
    | field r t => exact interpretPath_ofFuel hA hf (rs := r :: rs) (by simpa only [Term.fuelOk] using h)
    | dataValue c xs =>
      simp only [Term.fuelOk] at h
      cases rs with
      | nil =>
        exact congrArg (fun ys => some (Observation.dataValue c ys)) (interpretSlots_ofFuel hA hf h)
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [interpretPath, hc, ↓reduceIte]
          rw [interpretPathSlot_ofFuel hA hf h r.position]
        · simp [interpretPath, hc]
    | add a b =>
      simp only [Term.fuelOk, Bool.and_eq_true] at h
      simp only [interpretPath]
      rw [Term.interpret_ofFuel hA hf h.1, Term.interpret_ofFuel hA hf h.2]
    | measure m t =>
      simp only [Term.fuelOk] at h
      simp only [interpretPath]
      rw [Term.interpret_ofFuel hA hf h]
    | neg a =>
      simp only [Term.fuelOk] at h
      simp only [interpretPath]
      rw [Term.interpret_ofFuel hA hf h]
    | scale c a =>
      simp only [Term.fuelOk] at h
      simp only [interpretPath]
      rw [Term.interpret_ofFuel hA hf h]
    | listValue xs =>
      simp only [Term.fuelOk] at h
      simp only [interpretPath]
      rw [interpretSlots_ofFuel hA hf h]
    | setValue xs =>
      simp only [Term.fuelOk] at h
      simp only [interpretPath]
      rw [interpretSlots_ofFuel hA hf h]
    | mapValue ks vs =>
      simp only [Term.fuelOk, Bool.and_eq_true] at h
      simp only [interpretPath]
      rw [interpretSlots_ofFuel hA hf h.1, interpretSlots_ofFuel hA hf h.2]
    | app f sig args =>
      simp only [Term.fuelOk, Bool.and_eq_true] at h
      simp only [interpretPath]
      rw [SymbolModel.applyRef_ofFuel hA hf h.2, symArgs_ofFuel hA hf h.1, SortSlot.resolve_ofFuel hf]
    | _ => rfl
  termination_by structural t

  theorem interpretPathSlot_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {xs : List (Option Term)}
      {rs : List FieldRef} {η : ObservationEnvModel}
      (h : Term.slotsFuelOk g (SymbolModel.ofFuel g τs) η xs = true) (i : Nat) :
      interpretPathSlot (SymbolModel.ofFuel g τs) η rs xs i = interpretPathSlot ι η rs xs i := by
    cases xs with
    | nil => simp only [interpretPathSlot]
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.slotsFuelOk] at h
        cases i with
        | zero => simp only [interpretPathSlot]
        | succ i => simpa only [interpretPathSlot] using interpretPathSlot_ofFuel hA hf (rs := rs) h i
      | some a =>
        simp only [Term.slotsFuelOk, Bool.and_eq_true] at h
        cases i with
        | zero =>
          cases rs with
          | nil => exact congrArg some (Term.interpret_ofFuel hA hf h.1)
          | cons r rs =>
            simp only [interpretPathSlot]
            rw [Term.interpret_ofFuel hA hf h.1, interpretPath_ofFuel hA hf h.1]
        | succ i => simpa only [interpretPathSlot] using interpretPathSlot_ofFuel hA hf (rs := rs) h.2 i
  termination_by structural xs
end

mutual
  /-- data の深い見方の版。 -/
  theorem dataSeeView_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel}
      {rs : List FieldRef} {t : Term} (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
      dataSeeView (SymbolModel.ofFuel g τs) η rs t = dataSeeView ι η rs t := by
    cases t with
    | field r t => exact dataSeeView_ofFuel hA hf (rs := r :: rs) (by simpa only [Term.fuelOk] using h)
    | dataValue c xs =>
      simp only [Term.fuelOk] at h
      cases rs with
      | nil =>
        simp only [dataSeeView]
        rw [dataViewSlots_ofFuel hA hf h]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [dataSeeView, hc, ↓reduceIte]
          rw [dataViewSlot_ofFuel hA hf h r.position]
        · simp [dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  theorem dataViewSlots_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel}
      {xs : List (Option Term)} (h : Term.slotsFuelOk g (SymbolModel.ofFuel g τs) η xs = true) :
      dataViewSlots (SymbolModel.ofFuel g τs) η xs = dataViewSlots ι η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.slotsFuelOk] at h
        simp only [dataViewSlots]
        rw [dataViewSlots_ofFuel hA hf h]
      | some t =>
        simp only [Term.slotsFuelOk, Bool.and_eq_true] at h
        simp only [dataViewSlots]
        rw [dataSeeView_ofFuel hA hf h.1, Term.interpret_ofFuel hA hf h.1, dataViewSlots_ofFuel hA hf h.2]
  termination_by structural xs

  theorem dataViewSlot_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel}
      {rs : List FieldRef} {xs : List (Option Term)}
      (h : Term.slotsFuelOk g (SymbolModel.ofFuel g τs) η xs = true) (i : Nat) :
      dataViewSlot (SymbolModel.ofFuel g τs) η rs xs i = dataViewSlot ι η rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.slotsFuelOk] at h
        cases i with
        | zero => rfl
        | succ i => simpa only [dataViewSlot] using dataViewSlot_ofFuel hA hf h i
      | some a =>
        simp only [Term.slotsFuelOk, Bool.and_eq_true] at h
        cases i with
        | zero => exact dataSeeView_ofFuel hA hf h.1
        | succ i => simpa only [dataViewSlot] using dataViewSlot_ofFuel hA hf h.2 i
  termination_by structural xs
end

theorem dataSeeG_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} {t : Term}
    (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
    dataSeeG (SymbolModel.ofFuel g τs) η t = dataSeeG ι η t := by
  simp only [dataSeeG, dataViewG, dataSeeView_ofFuel hA hf h, Term.interpret_ofFuel hA hf h]

theorem observeAs_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} {s : «Sort»}
    {t : Term} (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
    observeAs (SymbolModel.ofFuel g τs) η s t = observeAs ι η s t := by
  simp only [observeAs, Term.interpret_ofFuel hA hf h]

theorem integerAs_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel}
    {t : Term} (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
    integerAs (SymbolModel.ofFuel g τs) η t = integerAs ι η t := by
  simp only [integerAs, observeAs_ofFuel hA hf h]

/-- 燃料の尽きない原子の述語の値は、表と一致する記号の意味で読む値と同じである。 -/
theorem Pred.atomValue_ofFuel (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} {p : Pred}
    (h : p.atomFuelOk g (SymbolModel.ofFuel g τs) η = true) :
    p.atomValue (SymbolModel.ofFuel g τs) η = p.atomValue ι η := by
  cases p <;> simp only [Pred.atomFuelOk, Bool.and_eq_true] at h <;> simp only [Pred.atomValue]
  case eq a b => rw [integerAs_ofFuel hA hf h.1, integerAs_ofFuel hA hf h.2]
  case le a b => rw [integerAs_ofFuel hA hf h.1, integerAs_ofFuel hA hf h.2]
  case lt a b => rw [integerAs_ofFuel hA hf h.1, integerAs_ofFuel hA hf h.2]
  case compare s o a b => rw [observeAs_ofFuel hA hf h.1, observeAs_ofFuel hA hf h.2]
  case floatClass w c a => rw [observeAs_ofFuel hA hf h]
  case decimalRepresented a => rw [observeAs_ofFuel hA hf h]
  case charactersIn a lo hi => rw [observeAs_ofFuel hA hf h]
  case member k a r => rw [Term.interpret_ofFuel hA hf h, observeAs_ofFuel hA hf h]
  case constructorIs a c => rw [observeAs_ofFuel hA hf h]
  case obsEq s a b =>
    rw [dataSeeG_ofFuel hA hf h.1, dataSeeG_ofFuel hA hf h.2, observeAs_ofFuel hA hf h.1,
      observeAs_ofFuel hA hf h.2]

/-- 燃料つきの述語の値は、表と一致する記号の意味で読む `Pred.interpret` の値である。 -/
theorem Pred.observeWith_agrees (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} (p : Pred) :
    ∀ {b : Bool}, p.observeWith g τs η = some b → p.interpret ι η = b := by
  induction p with
  | and p q ihp ihq =>
    intro b h
    simp only [Pred.observeWith] at h
    split at h
    · rename_i hp
      simp only [Pred.interpret, ihp hp, ihq h, Bool.true_and]
    · rename_i hp
      cases h
      simp only [Pred.interpret, ihp hp, Bool.false_and]
    · cases h
  | or p q ihp ihq =>
    intro b h
    simp only [Pred.observeWith] at h
    split at h
    · rename_i hp
      cases h
      simp only [Pred.interpret, ihp hp, Bool.true_or]
    · rename_i hp
      simp only [Pred.interpret, ihp hp, ihq h, Bool.false_or]
    · cases h
  | not p ih =>
    intro b h
    simp only [Pred.observeWith] at h
    cases hp : p.observeWith g τs η with
    | none => rw [hp] at h; cases h
    | some c =>
      rw [hp] at h
      cases h
      simp only [Pred.interpret, ih hp]
  | _ =>
    intro b h
    simp only [Pred.observeWith] at h
    split at h
    · rename_i hok
      cases h
      exact (Pred.atomValue_ofFuel hA hf hok).symm
    · cases h

/-- 燃料つきの項の値は、表と一致する記号の意味で読む `Term.interpret` の値である。 -/
theorem Term.observeWith_agrees (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} {t : Term}
    {o : Option Observation} (h : t.observeWith g τs η = some o) : t.interpret ι η = o := by
  unfold Term.observeWith at h
  split at h
  · rename_i hok
    rw [← Term.interpret_ofFuel hA hf hok]
    exact Option.some.inj h
  · cases h

/-- 節の読みの値（燃料を使わない形）: 最初に guard が真の節の結果の値。どの guard も真でなければ値が無い。 -/
def LogicDefs.clausesValue (ι : SymbolModel) (η : ObservationEnvModel) : List LogicClause → Option Observation
  | [] => none
  | cl :: cls => if cl.guard.interpret ι η then cl.result.interpret ι η else LogicDefs.clausesValue ι η cls

/-- 燃料つきの節の読みの値は、表と一致する記号の意味で読む節の値である。 -/
theorem LogicDefs.evalClauses_agrees (hA : g.Agrees ι) (hf : ι.FitsFuel τs) {η : ObservationEnvModel} :
    ∀ {cls : List LogicClause} {o : Option Observation}, LogicDefs.evalClauses g τs η cls = some o →
      LogicDefs.clausesValue ι η cls = o
  | [], o, h => by simp only [LogicDefs.evalClauses, Option.some.injEq] at h; subst h; rfl
  | cl :: cls, o, h => by
    simp only [LogicDefs.evalClauses] at h
    split at h
    · rename_i hg
      simp only [LogicDefs.clausesValue, Pred.observeWith_agrees hA hf _ hg, ↓reduceIte]
      exact Term.observeWith_agrees hA hf h
    · rename_i hg
      simp only [LogicDefs.clausesValue, Pred.observeWith_agrees hA hf _ hg, Bool.false_eq_true, ↓reduceIte]
      exact LogicDefs.evalClauses_agrees hA hf h
    · cases h

/-- 大きい表の燃料の記号の意味は、小さい表と一致する。 -/
theorem FuelTable.Le.agrees {g g' : FuelTable} (hle : g.Le g') (τs : List (Option «Sort»)) :
    g.Agrees (SymbolModel.ofFuel g' τs) := by
  intro f τs' os o h
  simp [SymbolModel.ofFuel, hle _ _ _ _ h]

theorem SymbolModel.fitsFuel_ofFuel (g' : FuelTable) (τs : List (Option «Sort»)) :
    (SymbolModel.ofFuel g' τs).FitsFuel τs :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

end FuelAgree

mutual
  /-- 燃料の判定は表の順序で保たれる（大きい表の記号の意味で読む引数は、小さい表で読む引数と同じである）。 -/
  theorem Term.fuelOk_mono {g g' : FuelTable} {τs : List (Option «Sort»)} (hle : g.Le g')
      {η : ObservationEnvModel} {t : Term} (h : t.fuelOk g (SymbolModel.ofFuel g τs) η = true) :
      t.fuelOk g' (SymbolModel.ofFuel g' τs) η = true := by
    have hA := hle.agrees τs
    have hf := SymbolModel.fitsFuel_ofFuel g' τs
    cases t
    case app f sig args =>
      simp only [Term.fuelOk, Bool.and_eq_true] at h ⊢
      refine ⟨Term.slotsFuelOk_mono hle h.1, ?_⟩
      cases f with
      | defined n =>
        simp only at h ⊢
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h.2
        rw [← SymbolSig.resolvedTypeArgs_ofFuel (g := g) hf sig, ← symArgs_ofFuel hA hf h.1, hle _ _ _ _ ho]
        rfl
      | param _ => rfl
      | builtin _ => rfl
    all_goals
      simp only [Term.fuelOk, Bool.and_eq_true] at h ⊢
      try first
        | exact Term.fuelOk_mono hle h
        | exact ⟨Term.fuelOk_mono hle h.1, Term.fuelOk_mono hle h.2⟩
        | exact Term.slotsFuelOk_mono hle h
        | exact ⟨Term.slotsFuelOk_mono hle h.1, Term.slotsFuelOk_mono hle h.2⟩
  termination_by structural t

  theorem Term.slotsFuelOk_mono {g g' : FuelTable} {τs : List (Option «Sort»)} (hle : g.Le g')
      {η : ObservationEnvModel} {xs : List (Option Term)}
      (h : Term.slotsFuelOk g (SymbolModel.ofFuel g τs) η xs = true) :
      Term.slotsFuelOk g' (SymbolModel.ofFuel g' τs) η xs = true := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.slotsFuelOk] at h ⊢
        exact Term.slotsFuelOk_mono hle h
      | some t =>
        simp only [Term.slotsFuelOk, Bool.and_eq_true] at h ⊢
        exact ⟨Term.fuelOk_mono hle h.1, Term.slotsFuelOk_mono hle h.2⟩
  termination_by structural xs
end

/-- 表の単調性（項）: 小さい表で燃料の尽きない項は、大きい表でも尽きず、同じ値を持つ。 -/
theorem Term.observeWith_mono {g g' : FuelTable} {τs : List (Option «Sort»)} (hle : g.Le g')
    {η : ObservationEnvModel} {t : Term} {o : Option Observation} (h : t.observeWith g τs η = some o) :
    t.observeWith g' τs η = some o := by
  have hv := Term.observeWith_agrees (hle.agrees τs) (SymbolModel.fitsFuel_ofFuel g' τs) h
  unfold Term.observeWith at h ⊢
  split at h
  · rename_i hok
    rw [ite_eq_left (Term.fuelOk_mono hle hok), hv]
  · cases h

theorem Pred.atomFuelOk_mono {g g' : FuelTable} {τs : List (Option «Sort»)} (hle : g.Le g')
    {η : ObservationEnvModel} {p : Pred} (h : p.atomFuelOk g (SymbolModel.ofFuel g τs) η = true) :
    p.atomFuelOk g' (SymbolModel.ofFuel g' τs) η = true := by
  cases p <;> simp only [Pred.atomFuelOk, Bool.and_eq_true] at h ⊢ <;>
    first
    | exact ⟨Term.fuelOk_mono hle h.1, Term.fuelOk_mono hle h.2⟩
    | exact Term.fuelOk_mono hle h

/-- 表の単調性（述語）: 小さい表で値の出る述語は、大きい表でも同じ値を持つ。 -/
theorem Pred.observeWith_mono {g g' : FuelTable} {τs : List (Option «Sort»)} (hle : g.Le g')
    {η : ObservationEnvModel} (p : Pred) :
    ∀ {b : Bool}, p.observeWith g τs η = some b → p.observeWith g' τs η = some b := by
  induction p with
  | and p q ihp ihq =>
    intro b h
    simp only [Pred.observeWith] at h ⊢
    split at h
    · rename_i hp
      rw [ihp hp]
      exact ihq h
    · rename_i hp
      rw [ihp hp]
      exact h
    · cases h
  | or p q ihp ihq =>
    intro b h
    simp only [Pred.observeWith] at h ⊢
    split at h
    · rename_i hp
      rw [ihp hp]
      exact h
    · rename_i hp
      rw [ihp hp]
      exact ihq h
    · cases h
  | not p ih =>
    intro b h
    simp only [Pred.observeWith] at h ⊢
    cases hp : p.observeWith g τs η with
    | none => rw [hp] at h; cases h
    | some c =>
      rw [hp] at h
      rw [ih hp]
      exact h
  | _ =>
    intro b h
    simp only [Pred.observeWith] at h ⊢
    split at h
    · rename_i hok
      cases h
      rw [ite_eq_left (Pred.atomFuelOk_mono hle hok),
        ← Pred.atomValue_ofFuel (hle.agrees τs) (SymbolModel.fitsFuel_ofFuel g' τs) hok]
    · cases h

/-- 燃料の評価器の表の順序: 燃料 `n ≤ m` なら、燃料 `n` の表は燃料 `m` の表以下である。 -/
theorem LogicDefs.evalFuel_le {L : LogicDefs} {n m : Nat} (h : n ≤ m) : (L.evalFuel n).Le (L.evalFuel m) :=
  fun _ _ _ _ ho => LogicDefs.evalFuel_mono h ho

/-! ## 標準のモデルと定義の式 -/

/-- 標準のモデルに型引数の割当を置いた記号の意味は、表に依らない部分で燃料の記号の意味と同じである。 -/
theorem LogicDefs.standardModel_fits (L : LogicDefs) (τs : List (Option «Sort»)) :
    (L.standardModel.withTypeArgs τs).FitsFuel τs :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

/-- 燃料の評価器の表は、標準のモデル（型引数の割当はどれでもよい）と一致する。 -/
theorem LogicDefs.evalFuel_agrees_standard (L : LogicDefs) (n : Nat) (τs : List (Option «Sort»)) :
    (L.evalFuel n).Agrees (L.standardModel.withTypeArgs τs) := by
  intro f τs' os o h
  show L.standard f τs' os = o
  exact LogicDefs.standard_eq h

/-- 値の出る適用の節の値: ある燃料で適用 `f(os)`（型引数の sort の列 `τs`）の値が `o` なら、標準のモデルに型引数の
割当 `τs` を置いた記号の意味で読む `f` の節の値も `o` である。 -/
theorem LogicDefs.clausesValue_standard {L : LogicDefs} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {o : Option Observation} {d : LogicDef} (hd : L.lookup f = some d) :
    ∀ n, L.evalFuel n f τs os = some o →
      LogicDefs.clausesValue (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os) d.clauses = o
  | 0, h => by simp [LogicDefs.evalFuel] at h
  | n + 1, h => by
    have h' : (match L.evalFuel n f τs os with
      | some o => some o
      | none => match L.lookup f with
        | none => some none
        | some d => LogicDefs.evalClauses (L.evalFuel n) τs (ObservationEnvModel.ofArgs os) d.clauses) = some o := h
    cases hn : L.evalFuel n f τs os with
    | some o' =>
      simp only [hn, Option.some.injEq] at h'
      subst h'
      exact LogicDefs.clausesValue_standard hd n hn
    | none =>
      simp only [hn, hd] at h'
      exact LogicDefs.evalClauses_agrees (LogicDefs.evalFuel_agrees_standard L n τs) (LogicDefs.standardModel_fits L τs) h'

/-- 標準のモデルの定義の式（値の出る適用に限る）: ある燃料で適用の値が出れば、標準のモデルの適用の値は、標準の
モデルに型引数の割当を置いて読む節の値に等しい。停止（全ての適用で値が出ること）は前提に置く。 -/
theorem LogicDefs.standardModel_defining {L : LogicDefs} {f : FunName} {τs : List (Option «Sort»)}
    {os : List (Option Observation)} {d : LogicDef} (hd : L.lookup f = some d)
    (hn : ∃ n o, L.evalFuel n f τs os = some o) :
    L.standardModel.apply (.defined f) τs os =
      LogicDefs.clausesValue (L.standardModel.withTypeArgs τs) (ObservationEnvModel.ofArgs os) d.clauses := by
  obtain ⟨n, o, h⟩ := hn
  show L.standard f τs os = _
  rw [LogicDefs.standard_eq h, LogicDefs.clausesValue_standard hd n h]

/-- 例: `seven(x) = 7` の表で、標準のモデルの適用の値は節の値 7 である。 -/
theorem EvalExample.seven_defining :
    EvalExample.table.standardModel.apply (.defined "seven") [] [none] = some (.integer 7) ∧
    LogicDefs.clausesValue (EvalExample.table.standardModel.withTypeArgs []) (ObservationEnvModel.ofArgs [none])
      EvalExample.sevenRow.clauses = some (.integer 7) := by
  have h1 := EvalExample.seven_eval.2.1
  exact ⟨LogicDefs.standard_eq h1, LogicDefs.clausesValue_standard rfl 1 h1⟩

/-! ## 入れ子の呼出しの型引数の割当 -/

/-- 型引数の割当を置き直した記号の意味は、適用の関数を変えない。 -/
@[simp] theorem SymbolModel.withTypeArgs_apply (ι : SymbolModel) (τs : List (Option «Sort»)) :
    (ι.withTypeArgs τs).apply = ι.apply := rfl

/-- 割当を二度置けば、後の割当だけが残る。 -/
@[simp] theorem SymbolModel.withTypeArgs_withTypeArgs (ι : SymbolModel) (τs τs' : List (Option «Sort»)) :
    (ι.withTypeArgs τs).withTypeArgs τs' = ι.withTypeArgs τs' := rfl

/-- 外の割当が型引数の sort の列と同じなら、割当を置き直しても記号の意味は変わらない。 -/
theorem SymbolModel.withTypeArgs_eq_self {ι : SymbolModel} {τs : List (Option «Sort»)}
    (h : ∀ i, ι.tvarSort i = (τs[i]?).join) : ι.withTypeArgs τs = ι := by
  cases ι with
  | mk ap tv =>
    simp only [SymbolModel.withTypeArgs, SymbolModel.mk.injEq, true_and]
    funext i
    exact (h i).symm

/-- 入れ子の呼出しの結果（外の割当が内の型引数の sort の列と同じ場合）: 内の割当で読む `ScopeHoldsAt.nested` の結論は、
外の記号の意味で読む結論である。割当が違う場合（多相の本体の開いた型変数の下の呼出しなど）は、結果の型と引数の型の
篩が割当を読まないことが別に要る。 -/
theorem ScopeHoldsAt.nested_outer {cons L ι η A g d ts os} (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary) (hτ : ∀ i, ι.tvarSort i = ((Ty.typeArgSorts ts)[i]?).join)
    (ha : MathArgs cons ι (d.params.map (·.subst ts [])) os)
    (hr : ∀ p ∈ d.argumentRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.subst ts [])
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) := by
  have he := SymbolModel.withTypeArgs_eq_self hτ
  have h := ScopeHoldsAt.nested hA hg hd hl hw ho (by rw [he]; exact ha) (by rw [he]; exact hr)
  rw [he] at h
  exact h

/-! ## data の型引数の部分型と依存の関数の仮引数の列（数学の読みの判断） -/

/-- data の型引数の部分型: 宣言の分散の表の位置ごとに、共変なら同じ向き、反変なら逆の向きの `Ty.LeQR`、不変なら
正規形の一致を求める（`TypeArgsLe` の `Ty.LeQR` の版）。 -/
inductive TypeArgsLeR (r : Reading) (P : Program) (L : LogicDefs) (A : ResultScope) (Γ : Ctx) (Φ : List Pred) :
    List Variance → List Ty → List Ty → Prop where
  | nil : TypeArgsLeR r P L A Γ Φ [] [] []
  | covariant_cons {vs a b as bs} : Ty.LeQR r P L A Γ Φ a b → TypeArgsLeR r P L A Γ Φ vs as bs →
      TypeArgsLeR r P L A Γ Φ (.covariant :: vs) (a :: as) (b :: bs)
  | contravariant_cons {vs a b as bs} : Ty.LeQR r P L A Γ Φ b a → TypeArgsLeR r P L A Γ Φ vs as bs →
      TypeArgsLeR r P L A Γ Φ (.contravariant :: vs) (a :: as) (b :: bs)
  | invariant_cons {vs a b as bs} : a.norm = b.norm → TypeArgsLeR r P L A Γ Φ vs as bs →
      TypeArgsLeR r P L A Γ Φ (.invariant :: vs) (a :: as) (b :: bs)

/-- 依存の関数の仮引数の列の部分型（`TelLe` の `Ty.LeQR` の版）。仮引数の下では範囲を一つずらし、文脈に仮引数の
型を足す。 -/
inductive TelLeR (r : Reading) (P : Program) (L : LogicDefs) : ResultScope → Ctx → List Pred → Tel → Tel → Prop where
  | done {A Γ Φ r' s e f} : Ty.LeQR r P L A Γ Φ r' s → Eff.Covers Γ Φ f e →
      TelLeR r P L A Γ Φ (.done r' e) (.done s f)
  | param {A Γ Φ n a b t u} : Ty.LeQR r P L A Γ Φ b a →
      TelLeR r P L (A.shiftV 1 0) (Γ.extend b) (Φ.map Pred.lift) t u →
      TelLeR r P L A Γ Φ (.param n a t) (.param n b u)

inductive TelClosureR (r : Reading) (P : Program) (L : LogicDefs) : ResultScope → Ctx → List Pred → Tel → Tel → Prop where
  | refl {A Γ Φ t} : TelClosureR r P L A Γ Φ t t
  | tail {A Γ Φ t u v} : TelClosureR r P L A Γ Φ t u → TelLeR r P L A Γ Φ u v → TelClosureR r P L A Γ Φ t v

theorem TypeArgsLeR.length {r P L A Γ Φ vs as bs} (h : TypeArgsLeR r P L A Γ Φ vs as bs) :
    as.length = vs.length ∧ bs.length = vs.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | covariant_cons _ _ ih | contravariant_cons _ _ ih | invariant_cons _ _ ih =>
    exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- 実行時の読みへ移す。 -/
theorem TypeArgsLeR.toRuntime {P L A Γ Φ vs as bs} (h : TypeArgsLeR .math P L A Γ Φ vs as bs) :
    TypeArgsLeR .runtime P L A Γ Φ vs as bs := by
  induction h with
  | nil => exact .nil
  | covariant_cons ha _ ih => exact .covariant_cons ha.toRuntime ih
  | contravariant_cons ha _ ih => exact .contravariant_cons ha.toRuntime ih
  | invariant_cons he _ ih => exact .invariant_cons he ih

namespace VarianceExample

/-- `Option` を一つの共変の型引数の data として宣言した小さなプログラム（構成子の表などは空）。 -/
def optionProgram : Program where
  defs _ := none
  cons _ := none
  ops _ := none
  effects _ := none
  classes _ := none
  impls _ := none
  dataInfo d := if d = "Option" then some ⟨1, [.covariant], [], []⟩ else none

theorem optionProgram_variance : optionProgram.varianceFor "Option" 1 = [.covariant] := by
  simp [Program.varianceFor, optionProgram]

/-- 分散の宣言の無い data は不変である。 -/
theorem optionProgram_box_invariant : optionProgram.varianceFor "Box" 1 = [.invariant] := by
  simp [Program.varianceFor, optionProgram]

def posInt : Ty := .refined (.base .integer) (.lt (.integer 0) (.var 0))
def nonNegInt : Ty := .refined (.base .integer) (.le (.integer 0) (.var 0))

/-- 共変の型引数の例（`Option[Integer{v | 0 < v}]` から `Option[Integer{v | 0 <= v}]`）: 要素の型の数学の読みの部分型の
導出があれば、分散の表の共変の位置で型引数の部分型が成り立つ。 -/
theorem option_pos_nonNeg {L A Γ Φ} (h : Ty.LeQR .math optionProgram L A Γ Φ posInt nonNegInt) :
    TypeArgsLeR .math optionProgram L A Γ Φ (optionProgram.varianceFor "Option" [posInt].length)
      [posInt] [nonNegInt] := by
  rw [show [posInt].length = 1 from rfl, optionProgram_variance]
  exact .covariant_cons h .nil

/-- 共変の型引数の例（篩を忘れる。`Option[Integer{v | 0 < v}]` から `Option[Integer]`）。 -/
theorem option_pos_forget (L : LogicDefs) (A : ResultScope) (Γ : Ctx) (Φ : List Pred) :
    TypeArgsLeR .math optionProgram L A Γ Φ (optionProgram.varianceFor "Option" 1) [posInt] [.base .integer] := by
  rw [optionProgram_variance]
  exact .covariant_cons .forget .nil

/-- 分散の宣言の無い data（不変）では、正規形の違う型引数の部分型は成り立たない。 -/
theorem box_not_forget (L : LogicDefs) (A : ResultScope) (Γ : Ctx) (Φ : List Pred) :
    ¬ TypeArgsLeR .math optionProgram L A Γ Φ (optionProgram.varianceFor "Box" 1) [posInt] [.base .integer] := by
  rw [optionProgram_box_invariant]
  intro h
  cases h with
  | invariant_cons he _ =>
    simp [posInt, Ty.norm, Ty.refineNorm, Ty.packRefinements, Ty.refinementPredicates, Pred.conjuncts] at he

end VarianceExample

end Benitoite.Release.Refinement
