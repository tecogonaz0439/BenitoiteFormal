import Benitoite.Release.Refinement.LogicDefs
import Benitoite.Release.Refinement.Observation
import Benitoite.Release.Refinement.TermTypeSubst
import Benitoite.Release.Refinement.TyMapPreds

/-!
# 導出の添字: 標準のモデル・sort の合う環境・sort を保つ置換

篩の論理の導出 `Entails L A S` は、定義の表 `L`、結果の篩を使える記号 `A`、文脈の sort の表 `S` を
添字に持つ（設計書 01-12「Refinement logic and its soundness」）。健全性は、定義の表の標準のモデルと
一致する記号の意味 `ι` と、`S` に合う環境 `η` について述べる。

- `SymbolModel.Standard L ι`: `ι` が `L` の定義の記号で標準のモデルと一致する。今の論理の表は空で、
  条件を置かない。利用者の関数を入れる単位が中身を足す。
- `ObservationEnvModel.WellSorted ι η S`: 位置 `i` の sort を割当の下で読んだ sort が `some s` なら、
  変数 `i` は sort `s` の観測を持つ。`unobserved` と割当の無い `tvar` の位置には条件を置かない。
- `ObservationEnv.SortPreserving ν S₀ S`: 置換 `ν` が、`S₀` で sort を持つ変数を、`S` で同じ sort を持つ
  項へ写す。`ι` に依らない構文の一致で定める。
- `ResultScope.Linked ν A₀ A`: 検査の `A₀` で使える結果の篩は導出の `A` でも使え、`A₀` の今の成分の関数が
  全て `A` で使えるか、`A₀` の measure の項の `ν` の像が `A` の measure の項である。`A₀` の型の主張の `ν` の像は、
  型を `Ty.ClaimInst` で写した主張として `A` にある。
-/
namespace Benitoite.Release.Refinement

/-- 記号の意味が、定義の表の記号で標準のモデルと一致する。今の論理の表は空で、条件を置かない。 -/
def SymbolModel.Standard (_L : LogicDefs) (_ι : SymbolModel) : Prop := True

theorem SymbolModel.standard_nil (ι : SymbolModel) : ι.Standard [] := trivial

/-- 環境が sort の表に合う。 -/
def ObservationEnvModel.WellSorted (ι : SymbolModel) (η : ObservationEnvModel) (S : List SortSlot) : Prop :=
  ∀ i σ s, S[i]? = some σ → σ.resolve ι = some s → ∃ o, η i = some o ∧ o.sort = s

@[simp] theorem ObservationEnvModel.wellSorted_nil (ι : SymbolModel) (η : ObservationEnvModel) :
    η.WellSorted ι [] := by
  intro i σ s h
  simp at h

/-- 表の位置の sort の既定の観測を置いた環境。 -/
def ObservationEnvModel.defaults (ι : SymbolModel) (S : List SortSlot) : ObservationEnvModel :=
  fun i => (S[i]?.bind (SortSlot.resolve ι)).map Observation.default

theorem ObservationEnvModel.wellSorted_defaults (ι : SymbolModel) (S : List SortSlot) :
    (ObservationEnvModel.defaults ι S).WellSorted ι S := by
  intro i σ s hi hr
  exact ⟨Observation.default s, by simp [ObservationEnvModel.defaults, hi, hr], Observation.default_sort s⟩

/-- 先頭の位置と残りの位置に分けて、表に合うことを示す。 -/
theorem ObservationEnvModel.wellSorted_cons {ι : SymbolModel} {η : ObservationEnvModel} {σ : SortSlot}
    {S : List SortSlot} (h0 : ∀ s, σ.resolve ι = some s → ∃ o, η 0 = some o ∧ o.sort = s)
    (hs : ObservationEnvModel.WellSorted ι (fun i => η (i+1)) S) : η.WellSorted ι (σ :: S) := by
  intro i τ s hi hr
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact h0 s hr
  | succ i => exact hs i τ s (by simpa using hi) hr

/-- 有限の表で、位置ごとに確かめる形。具体の環境では `decide` で示せる。 -/
theorem ObservationEnvModel.wellSorted_of_check {ι : SymbolModel} {η : ObservationEnvModel}
    {S : List SortSlot}
    (h : ∀ i, i < S.length →
      ((S[i]?.bind (SortSlot.resolve ι)).all fun s => (η i).map Observation.sort == some s) = true) :
    η.WellSorted ι S := by
  intro i σ s hi hr
  have hl : i < S.length := by
    rcases Nat.lt_or_ge i S.length with hl | hl
    · exact hl
    · simp [List.getElem?_eq_none hl] at hi
  have hc := h i hl
  cases ho : η i with
  | none => simp [hi, hr, ho] at hc
  | some o => exact ⟨o, rfl, by simpa [hi, hr, ho] using hc⟩

/-- sort の表の下で、項が sort `s` を持つ（`Term.Shape` を `SortSlot` の表に移したもの）。記号の適用は
署名の結果の sort を持つ。 -/
def Term.SortsAs (S : List SortSlot) : Term → «Sort» → Prop
  | .var i, s => S[i]? = some (.fixed s)
  | .integer _, s => s = .integer
  | .character _, s => s = .character
  | .float64 _, s => s = .float64
  | .float32 _, s => s = .float32
  | .decimal _ _, s => s = .decimal
  | .boolean _, s => s = .boolean
  | .unitValue, s => s = .unit
  | .string _, s => s = .string
  | .listValue _, s => s = .list
  | .bytesValue _, s => s = .bytes
  | .mapValue _ _, s => s = .map
  | .setValue _, s => s = .set
  | .dataValue _ _, s => s = .data
  | .targetValue _ t, s => s = .target t.kind
  | .field r t, s => t.SortsAs S .data ∧ s = r.result
  | .measure m t, s => t.SortsAs S m.input ∧ s = m.output
  | .add a b, s => a.SortsAs S .integer ∧ b.SortsAs S .integer ∧ s = .integer
  | .neg a, s | .scale _ a, s => a.SortsAs S .integer ∧ s = .integer
  | .app _ sig _, s => sig.result = .fixed s

/-- sort の表の下で、項が署名の位置 `σ` に合う。`fixed s` は sort `s` を持つ項、`tvar k` は同じ `tvar k` の
位置の変数か結果が `tvar k` の記号の適用。`unobserved` は条件を置かない。 -/
def Term.SlotIn (S : List SortSlot) (t : Term) : SortSlot → Prop
  | .fixed s => t.SortsAs S s
  | .tvar k => (∃ i, t = .var i ∧ S[i]? = some (.tvar k)) ∨
      (∃ f sig xs, t = .app f sig xs ∧ sig.result = .tvar k)
  | .unobserved => True

/-- 置換が sort を保つ。`S₀` で `unobserved` でない位置の変数は、像を持ち、像は `S` で同じ位置に合う。
`S₀` の外の位置には条件を置かない。 -/
def ObservationEnv.SortPreserving (ν : ObservationEnv) (S₀ S : List SortSlot) : Prop :=
  ∀ i σ, S₀[i]? = some σ → σ ≠ .unobserved → ∃ u, ν i = some u ∧ u.SlotIn S σ

theorem ObservationEnv.SortPreserving.nil (ν : ObservationEnv) (S : List SortSlot) :
    ν.SortPreserving [] S := by
  intro i σ h
  simp at h

theorem ObservationEnv.SortPreserving.id (S : List SortSlot) :
    ObservationEnv.SortPreserving (fun i => some (.var i)) S S := by
  intro i σ h hσ
  refine ⟨.var i, rfl, ?_⟩
  cases σ with
  | fixed s => exact h
  | tvar k => exact .inl ⟨i, rfl, h⟩
  | unobserved => exact hσ rfl |>.elim

theorem Term.sortsAs_bind {S S' : List SortSlot} {ν : ObservationEnv}
    (hν : ν.SortPreserving S S') {t : Term} {s : «Sort»} (h : t.SortsAs S s) :
    ∃ u, termBind? ν t = some u ∧ u.SortsAs S' s := by
  cases t with
  | var i =>
    obtain ⟨u, hu, hs⟩ := hν i (.fixed s) h (by simp)
    exact ⟨u, hu, hs⟩
  | field r a | measure r a | neg a | scale r a =>
    obtain ⟨u, hu, hs⟩ := Term.sortsAs_bind hν h.1
    exact ⟨_, rfl, by simpa only [Term.SortsAs, hu, Option.getD_some] using And.intro hs h.2⟩
  | add a b =>
    obtain ⟨u, hu, hs⟩ := Term.sortsAs_bind hν h.1
    obtain ⟨v, hv, ht⟩ := Term.sortsAs_bind hν h.2.1
    exact ⟨_, rfl, by
      simpa only [Term.SortsAs, hu, hv, Option.getD_some] using And.intro hs (And.intro ht h.2.2)⟩
  | app f sig xs => exact ⟨_, rfl, h⟩
  | integer _ | character _ | float64 _ | float32 _ | decimal _ _ | boolean _
  | unitValue | string _ | listValue _ | bytesValue _ | mapValue _ _ | setValue _
  | dataValue _ _ | targetValue _ _ => exact ⟨_, rfl, h⟩

theorem Term.slotIn_bind {S S' : List SortSlot} {ν : ObservationEnv}
    (hν : ν.SortPreserving S S') {t : Term} {σ : SortSlot} (h : t.SlotIn S σ) (hσ : σ ≠ .unobserved) :
    ∃ u, termBind? ν t = some u ∧ u.SlotIn S' σ := by
  cases σ with
  | fixed s => exact Term.sortsAs_bind hν h
  | tvar k =>
    rcases h with ⟨i, rfl, hi⟩ | ⟨f, sig, xs, rfl, hr⟩
    · exact hν i (.tvar k) hi hσ
    · exact ⟨_, rfl, .inr ⟨f, sig, _, rfl, hr⟩⟩
  | unobserved => exact (hσ rfl).elim

/-- sort を保つ置換の合成は sort を保つ。 -/
theorem ObservationEnv.SortPreserving.comp {S₀ S S' : List SortSlot} {ν σ : ObservationEnv}
    (hν : ν.SortPreserving S₀ S) (hσ : σ.SortPreserving S S') :
    ObservationEnv.SortPreserving (fun i => (ν i).bind (termBind? σ)) S₀ S' := by
  intro i τ hi hτ
  obtain ⟨u, hu, hs⟩ := hν i τ hi hτ
  obtain ⟨u', hu', hs'⟩ := Term.slotIn_bind hσ hs hτ
  exact ⟨u', by simp [hu, hu'], hs'⟩

/-- measure の項と型の主張を値の置換で写す（`Entails.bindSorted` が使う）。主張の型は、型変数を動かさない値だけの
生の代入（`SubstEnv.valuesOnly` と同じ形の環境）で写す。生の代入は正規化しないので計算できる。 -/
def ResultScope.bind (A : ResultScope) (ν : ObservationEnv) : ResultScope :=
  ⟨A.allowed, A.recursion.map (fun (fs, m) => (fs, termBind ν m)),
    A.typed.map (fun (t, a) => (termBind ν t, a.rawBind ⟨Ty.tvar, [], [], ν⟩))⟩

@[simp] theorem ResultScope.empty_bind (ν : ObservationEnv) : ResultScope.empty.bind ν = .empty := rfl
@[simp] theorem ResultScope.bind_allowed (A : ResultScope) (ν : ObservationEnv) : (A.bind ν).allowed = A.allowed := rfl

/-- measure の項と型の主張を、型・行・範囲と値の同時の生の代入で写す（主張の型は `Ty.rawBind θ`、項は `θ.values`）。 -/
def ResultScope.rawBind (A : ResultScope) (θ : SubstEnv) : ResultScope :=
  ⟨A.allowed, A.recursion.map (fun (fs, m) => (fs, termBind θ.values m)),
    A.typed.map (fun (t, a) => (termBind θ.values t, a.rawBind θ))⟩

@[simp] theorem ResultScope.rawBind_allowed (A : ResultScope) (θ : SubstEnv) : (A.rawBind θ).allowed = A.allowed :=
  rfl

/-- 型の主張の像の型: `b` は `a` に、型変数を動かさない生の代入 `Ty.rawBind`（値・行・範囲の代入）と、述語の署名への
型の代入を、0 回以上当てた型で、`ν` はその値の置換の合成である。型変数を替える代入は許さない（検査の範囲の主張の
型変数と導出の範囲の主張の型変数は、同じ記号の意味の型引数で読む）。 -/
inductive Ty.ClaimInst : ObservationEnv → Ty → Ty → Prop where
  | refl (a : Ty) : Ty.ClaimInst (fun i => some (.var i)) a a
  | step {ν : ObservationEnv} {a b : Ty} (θ : SubstEnv) : θ.types = Ty.tvar →
      Ty.ClaimInst ν a b → Ty.ClaimInst (fun i => (ν i).bind (termBind? θ.values)) a (b.rawBind θ)
  | sigs {ν : ObservationEnv} {a b : Ty} (c : Nat) (ts : List ErasedTy) :
      Ty.ClaimInst ν a b →
      Ty.ClaimInst (ν.mapSigs (SymbolSig.substTypeAt c ts)) (a.mapPreds (Pred.substTypeAt c ts))
        (b.mapPreds (Pred.substTypeAt c ts))

/-- 検査の `A₀` と導出の `A` を置換 `ν` で結ぶ。measure の項は、`A` の使える関数に今の成分の関数が全て入るか、
像が `A` の measure の項である。検査の型の主張の像は、像の型を `Ty.ClaimInst` で写した主張として `A` にある。 -/
def ResultScope.Linked (ν : ObservationEnv) (A₀ A : ResultScope) : Prop :=
  (∀ f ∈ A₀.allowed, f ∈ A.allowed) ∧
    (∀ fs m, A₀.recursion = some (fs, m) →
      (∀ f ∈ fs, f ∈ A.allowed) ∨ A.recursion = some (fs, termBind ν m)) ∧
    ∀ t a, (t, a) ∈ A₀.typed → ∃ b, Ty.ClaimInst ν a b ∧ (termBind ν t, b) ∈ A.typed

theorem ResultScope.Linked.empty (ν : ObservationEnv) (A : ResultScope) : ResultScope.empty.Linked ν A :=
  ⟨by simp [ResultScope.empty], by simp [ResultScope.empty], by simp [ResultScope.empty]⟩

theorem ResultScope.Linked.id (A : ResultScope) : A.Linked (fun i => some (.var i)) A :=
  ⟨fun _ h => h, fun fs m h => .inr (by simp [h]), fun t a h => ⟨a, .refl a, by simpa using h⟩⟩

theorem ResultScope.Linked.comp {A₀ A : ResultScope} {ν : ObservationEnv} (h : A₀.Linked ν A)
    (σ : ObservationEnv) : A₀.Linked (fun i => (ν i).bind (termBind? σ)) (A.bind σ) := by
  refine ⟨fun f hf => h.1 f hf, ?_, ?_⟩
  · intro fs m hm
    rcases h.2.1 fs m hm with hl | hr
    · exact .inl hl
    · exact .inr (by simp [ResultScope.bind, hr, termBind_comp])
  · intro t a ht
    obtain ⟨b, hb, hm⟩ := h.2.2 t a ht
    refine ⟨_, .step ⟨Ty.tvar, [], [], σ⟩ rfl hb, ?_⟩
    exact List.mem_map.mpr ⟨(termBind ν t, b), hm, by simp [termBind_comp]⟩

/-- 型変数を動かさない生の代入で導出の範囲を写しても、検査の範囲との結びは保たれる（`Ty.ClaimInst.step`）。 -/
theorem ResultScope.Linked.compRaw {A₀ A : ResultScope} {ν : ObservationEnv} (h : A₀.Linked ν A)
    (θ : SubstEnv) (hθ : θ.types = Ty.tvar) :
    A₀.Linked (fun i => (ν i).bind (termBind? θ.values)) (A.rawBind θ) := by
  refine ⟨fun f hf => h.1 f hf, ?_, ?_⟩
  · intro fs m hm
    rcases h.2.1 fs m hm with hl | hr
    · exact .inl hl
    · exact .inr (by simp [ResultScope.rawBind, hr, termBind_comp])
  · intro t a ht
    obtain ⟨b, hb, hm⟩ := h.2.2 t a ht
    refine ⟨_, .step θ hθ hb, ?_⟩
    exact List.mem_map.mpr ⟨(termBind ν t, b), hm, by simp [termBind_comp]⟩

/-- 型の sort の位置。sort を持つ型は `fixed`、観測の無い型と型変数は `unobserved`。型変数の位置に
`tvar` を置く形は、汎用の関数の論理を入れる単位で、型の代入の補題と一緒に入れる。 -/
def Ty.sortSlot (a : Ty) : SortSlot :=
  match a.sort? with
  | some s => .fixed s
  | none => .unobserved

theorem Ty.sort?_shiftV (a : Ty) (k c : Nat) : (a.shiftV k c).sort? = a.sort? := by
  cases a <;> simp only [Ty.shiftV, Ty.sort?]
  case refined a p => exact Ty.sort?_shiftV a k c

@[simp] theorem Ty.sortSlot_shiftV (a : Ty) (k c : Nat) : (a.shiftV k c).sortSlot = a.sortSlot := by
  simp only [Ty.sortSlot, Ty.sort?_shiftV]

@[simp] theorem Ty.sortSlot_refined (a : Ty) (p : Pred) : (Ty.refined a p).sortSlot = a.sortSlot := rfl

theorem Ty.sortSlot_of_sort {a : Ty} {s : «Sort»} (h : a.sort? = some s) : a.sortSlot = .fixed s := by
  simp only [Ty.sortSlot, h]

theorem Ty.sortSlot_ne_unobserved {a : Ty} (h : a.sortSlot ≠ .unobserved) :
    ∃ s, a.sort? = some s ∧ a.sortSlot = .fixed s := by
  unfold Ty.sortSlot at h ⊢
  cases hs : a.sort? with
  | none => simp [hs] at h
  | some s => exact ⟨s, rfl, rfl⟩

/-- 文脈の sort の表。値の無い位置は `unobserved`。 -/
def Ctx.sortTable (Γ : Ctx) : List SortSlot :=
  Γ.map fun | some a => a.sortSlot | none => .unobserved

theorem Ctx.sortTable_getElem? {Γ : Ctx} {i : Nat} {a : Ty} (h : Γ[i]? = some (some a)) :
    Γ.sortTable[i]? = some a.sortSlot := by
  simp [Ctx.sortTable, h]

@[simp] theorem Ctx.sortTable_nil : Ctx.sortTable [] = [] := rfl
@[simp] theorem Ctx.sortTable_cons_some (Γ : Ctx) (a : Ty) :
    Ctx.sortTable (some a :: Γ) = a.sortSlot :: Γ.sortTable := rfl
@[simp] theorem Ctx.sortTable_cons_none (Γ : Ctx) :
    Ctx.sortTable (none :: Γ) = .unobserved :: Γ.sortTable := rfl
@[simp] theorem Ctx.sortTable_append (Γ Δ : Ctx) :
    Ctx.sortTable (Γ ++ Δ) = Γ.sortTable ++ Δ.sortTable := by
  simp [Ctx.sortTable]
@[simp] theorem Ctx.sortTable_length (Γ : Ctx) : Γ.sortTable.length = Γ.length := by
  simp [Ctx.sortTable]

@[simp] theorem Ctx.sortTable_shiftV (Γ : Ctx) (k c : Nat) :
    Ctx.sortTable (Γ.map (Option.map (Ty.shiftV k c))) = Γ.sortTable := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => cases a <;> simp_all [Ctx.sortTable]

@[simp] theorem Ctx.sortTable_extend (Γ : Ctx) (a : Ty) :
    (Γ.extend a).sortTable = a.sortSlot :: Γ.sortTable := by
  simp [Ctx.extend]

@[simp] theorem Ctx.sortTable_extendNone (Γ : Ctx) :
    Γ.extendNone.sortTable = .unobserved :: Γ.sortTable := by
  simp [Ctx.extendNone]

/-- 文脈の sort の表で `unobserved` でない位置は、sort を持つ型の変数である。 -/
theorem Ctx.sortTable_fixed {Γ : Ctx} {i : Nat} {σ : SortSlot} (h : Γ.sortTable[i]? = some σ)
    (hσ : σ ≠ .unobserved) : ∃ a s, Γ[i]? = some (some a) ∧ a.HasSort s ∧ σ = .fixed s := by
  simp only [Ctx.sortTable, List.getElem?_map] at h
  cases hi : Γ[i]? with
  | none => simp [hi] at h
  | some o =>
    rw [hi] at h
    cases o with
    | none => simp at h; exact (hσ h.symm).elim
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨s, hs, he⟩ := Ty.sortSlot_ne_unobserved hσ
      exact ⟨a, s, rfl, hs, he⟩

/-- sort の表の細かさの順。`S` で `unobserved` でない位置は、`S'` でも同じ位置を持つ。 -/
def SortTable.Refines (S S' : List SortSlot) : Prop :=
  ∀ (i : Nat) (σ : SortSlot), S[i]? = some σ → σ ≠ SortSlot.unobserved → S'[i]? = some σ

theorem SortTable.Refines.refl (S : List SortSlot) : SortTable.Refines S S := fun _ _ h _ => h

theorem SortTable.Refines.trans {S S' S'' : List SortSlot} (h : SortTable.Refines S S')
    (h' : SortTable.Refines S' S'') : SortTable.Refines S S'' :=
  fun i σ hi hσ => h' i σ (h i σ hi hσ) hσ

theorem SortTable.Refines.nil (S : List SortSlot) : SortTable.Refines [] S := by
  intro i σ h
  simp at h

theorem SortTable.Refines.cons {S S' : List SortSlot} (h : SortTable.Refines S S') (σ : SortSlot) :
    SortTable.Refines (σ :: S) (σ :: S') := by
  intro i τ hi hτ
  cases i with
  | zero => exact hi
  | succ i => exact h i τ hi hτ

theorem SortTable.Refines.cons_unobserved {S S' : List SortSlot} (h : SortTable.Refines S S')
    (σ : SortSlot) : SortTable.Refines (.unobserved :: S) (σ :: S') := by
  intro i τ hi hτ
  cases i with
  | zero => simp at hi; exact (hτ hi.symm).elim
  | succ i => exact h i τ hi hτ

theorem SortTable.Refines.append {S S' T T' : List SortSlot} (hS : SortTable.Refines S S')
    (hl : S.length = S'.length) (hT : SortTable.Refines T T') : SortTable.Refines (S ++ T) (S' ++ T') := by
  intro i σ hi hσ
  by_cases hlt : i < S.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.getElem?_append_left (hl ▸ hlt)]
    exact hS i σ hi hσ
  · have hle : S.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hle] at hi
    rw [List.getElem?_append_right (hl ▸ hle), ← hl]
    exact hT _ σ hi hσ

/-- 文脈の位置ごとに sort を保てば、文脈の sort の表は細かくなる。 -/
theorem Ctx.sortTable_refines {Γ Δ : Ctx}
    (h : ∀ (i : Nat) (a : Ty) (s : «Sort»), Γ[i]? = some (some a) → a.HasSort s →
      ∃ b : Ty, Δ[i]? = some (some b) ∧ b.HasSort s) :
    SortTable.Refines Γ.sortTable Δ.sortTable := by
  intro i σ hi hσ
  obtain ⟨a, s, ha, hs, rfl⟩ := Ctx.sortTable_fixed hi hσ
  obtain ⟨b, hb, hbs⟩ := h i a s ha hs
  rw [Ctx.sortTable_getElem? hb, Ty.sortSlot_of_sort hbs]

theorem Term.SortsAs.mono {S S' : List SortSlot} (hS : SortTable.Refines S S') {t : Term} {s : «Sort»}
    (h : t.SortsAs S s) : t.SortsAs S' s := by
  cases t with
  | var i => exact hS i (.fixed s) h (by simp)
  | field r a | measure r a | neg a | scale r a => exact ⟨Term.SortsAs.mono hS h.1, h.2⟩
  | add a b => exact ⟨Term.SortsAs.mono hS h.1, Term.SortsAs.mono hS h.2.1, h.2.2⟩
  | app _ _ _ => exact h
  | integer _ | character _ | float64 _ | float32 _ | decimal _ _ | boolean _
  | unitValue | string _ | listValue _ | bytesValue _ | mapValue _ _ | setValue _
  | dataValue _ _ | targetValue _ _ => exact h

theorem Term.SlotIn.mono {S S' : List SortSlot} (hS : SortTable.Refines S S') {t : Term} {σ : SortSlot}
    (h : t.SlotIn S σ) : t.SlotIn S' σ := by
  cases σ with
  | fixed s => exact Term.SortsAs.mono hS h
  | tvar k =>
    rcases h with ⟨i, rfl, hi⟩ | h
    · exact .inl ⟨i, rfl, hS i _ hi (by simp)⟩
    · exact .inr h
  | unobserved => trivial

/-- 行き先の表を細かくしても、置換は sort を保つ。 -/
theorem ObservationEnv.SortPreserving.mono {ν : ObservationEnv} {S₀ S S' : List SortSlot}
    (h : ν.SortPreserving S₀ S) (hS : SortTable.Refines S S') : ν.SortPreserving S₀ S' := by
  intro i σ hi hσ
  obtain ⟨u, hu, hs⟩ := h i σ hi hσ
  exact ⟨u, hu, Term.SlotIn.mono hS hs⟩

/-- 元の表を粗くしても、置換は sort を保つ。 -/
theorem ObservationEnv.SortPreserving.anti {ν : ObservationEnv} {S₀ S₁ S : List SortSlot}
    (h : ν.SortPreserving S₀ S) (hS : SortTable.Refines S₁ S₀) : ν.SortPreserving S₁ S :=
  fun i σ hi hσ => h i σ (hS i σ hi hσ) hσ

/-- 改名は、位置の sort を写す先で保てば sort を保つ。 -/
theorem ObservationEnv.SortPreserving.renaming {S S' : List SortSlot} (ξ : Nat → Nat)
    (h : ∀ i σ, S[i]? = some σ → σ ≠ .unobserved → S'[ξ i]? = some σ) :
    ObservationEnv.SortPreserving (fun i => some (.var (ξ i))) S S' := by
  intro i σ hi hσ
  refine ⟨.var (ξ i), rfl, ?_⟩
  have h' := h i σ hi hσ
  cases σ with
  | fixed s => exact h'
  | tvar k => exact .inl ⟨ξ i, rfl, h'⟩
  | unobserved => exact (hσ rfl).elim

/-- 先頭に一つ足した表への、番号を一つずらす改名。 -/
theorem ObservationEnv.SortPreserving.succ (S : List SortSlot) (σ : SortSlot) :
    ObservationEnv.SortPreserving (fun i => some (.var (i+1))) S (σ :: S) :=
  .renaming (· + 1) (fun _ _ hi _ => hi)

/-- 先頭の変数を項で開き、残りの番号を一つ下げる置換。 -/
theorem ObservationEnv.SortPreserving.ofCons {ν : ObservationEnv} {S : List SortSlot} {σ : SortSlot}
    (h0 : σ ≠ .unobserved → ∃ u, ν 0 = some u ∧ u.SlotIn S σ)
    (hs : ∀ j, ν (j+1) = some (.var j)) : ν.SortPreserving (σ :: S) S := by
  intro i τ hi hτ
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact h0 hτ
  | succ j =>
    refine ⟨.var j, hs j, ?_⟩
    have hj : S[j]? = some τ := hi
    cases τ with
    | fixed s => exact hj
    | tvar k => exact .inl ⟨j, rfl, hj⟩
    | unobserved => exact (hτ rfl).elim

/-- 束縛の下へ入る置換は、新しい位置の sort を保てば sort を保つ。 -/
theorem ObservationEnv.SortPreserving.up {ν : ObservationEnv} {S S' : List SortSlot}
    (h : ν.SortPreserving S S') (σ σ' : SortSlot) (hσ : σ ≠ .unobserved → σ' = σ) :
    (upValues ν).SortPreserving (σ :: S) (σ' :: S') := by
  intro i τ hi hτ
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    refine ⟨.var 0, rfl, ?_⟩
    have h0 : (σ' :: S')[0]? = some σ := by simp [hσ hτ]
    cases σ with
    | fixed s => exact h0
    | tvar k => exact .inl ⟨0, rfl, h0⟩
    | unobserved => exact (hτ rfl).elim
  | succ i =>
    obtain ⟨u, hu, hs⟩ := h i τ hi hτ
    obtain ⟨u', hu', hs'⟩ := Term.slotIn_bind (.succ S' σ') hs hτ
    exact ⟨u', by simp [upValues, hu, termBind, hu'], hs'⟩

/-- 文脈の下で sort を持つ項は、文脈の sort の表の下でも同じ sort を持つ。 -/
theorem Term.Shape.sortsAs {Γ : Ctx} {t : Term} {s : «Sort»} (h : t.Shape Γ s) :
    t.SortsAs Γ.sortTable s := by
  cases t with
  | var i =>
    obtain ⟨a, ha, hs⟩ := h
    rw [Term.SortsAs, Ctx.sortTable_getElem? ha]
    simp only [Ty.sortSlot, show a.sort? = some s from hs]
  | field r a | measure r a | neg a | scale r a =>
    exact ⟨Term.Shape.sortsAs h.1, h.2⟩
  | add a b => exact ⟨Term.Shape.sortsAs h.1, Term.Shape.sortsAs h.2.1, h.2.2⟩
  | app _ _ _ => exact h
  | integer _ | character _ | float64 _ | float32 _ | decimal _ _ | boolean _
  | unitValue | string _ | listValue _ | bytesValue _ | mapValue _ _ | setValue _
  | dataValue _ _ | targetValue _ _ => exact h

end Benitoite.Release.Refinement
