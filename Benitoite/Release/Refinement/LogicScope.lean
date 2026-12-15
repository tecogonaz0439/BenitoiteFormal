import Benitoite.Release.Refinement.LogicDefs
import Benitoite.Release.Refinement.Observation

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
- `ResultScope.Linked ν A₀ A`: 検査の `A₀` で使える結果の篩は導出の `A` でも使え、`A₀` の measure の項の
  `ν` の像が `A` の measure の項である。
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

/-- 検査の `A₀` と導出の `A` を置換 `ν` で結ぶ。 -/
def ResultScope.Linked (ν : ObservationEnv) (A₀ A : ResultScope) : Prop :=
  (∀ f ∈ A₀.allowed, f ∈ A.allowed) ∧
    ∀ fs m, A₀.recursion = some (fs, m) → A.recursion = some (fs, termBind ν m)

theorem ResultScope.Linked.empty (ν : ObservationEnv) (A : ResultScope) : ResultScope.empty.Linked ν A :=
  ⟨by simp [ResultScope.empty], by simp [ResultScope.empty]⟩

theorem ResultScope.Linked.id (A : ResultScope) : A.Linked (fun i => some (.var i)) A :=
  ⟨fun _ h => h, by intro fs m h; simp [h]⟩

theorem ResultScope.Linked.comp {A₀ A : ResultScope} {ν : ObservationEnv} (h : A₀.Linked ν A)
    (σ : ObservationEnv) : A₀.Linked (fun i => (ν i).bind (termBind? σ)) (A.bind σ) := by
  refine ⟨fun f hf => by simpa [ResultScope.bind] using h.1 f hf, ?_⟩
  intro fs m hm
  simp [ResultScope.bind, h.2 fs m hm, termBind_comp]

/-- 型の sort の位置。sort を持つ型は `fixed`、型変数は `tvar`、観測の無い型は `unobserved`。 -/
def Ty.sortSlot (a : Ty) : SortSlot :=
  match a.sort? with
  | some s => .fixed s
  | none => match a.core with
    | .tvar i => .tvar i
    | _ => .unobserved

/-- 文脈の sort の表。値の無い位置は `unobserved`。 -/
def Ctx.sortTable (Γ : Ctx) : List SortSlot :=
  Γ.map fun | some a => a.sortSlot | none => .unobserved

theorem Ctx.sortTable_getElem? {Γ : Ctx} {i : Nat} {a : Ty} (h : Γ[i]? = some (some a)) :
    Γ.sortTable[i]? = some a.sortSlot := by
  simp [Ctx.sortTable, h]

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
  | app _ _ _ => exact h.elim
  | integer _ | character _ | float64 _ | float32 _ | decimal _ _ | boolean _
  | unitValue | string _ | listValue _ | bytesValue _ | mapValue _ _ | setValue _
  | dataValue _ _ | targetValue _ _ => exact h

end Benitoite.Release.Refinement
