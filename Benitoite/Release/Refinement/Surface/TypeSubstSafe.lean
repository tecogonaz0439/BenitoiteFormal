import Benitoite.Release.Refinement.Surface.ReflectDeclarations
import Benitoite.Release.Refinement.TermTypeSubstModel
import Benitoite.Release.Refinement.TypeFormation
import Benitoite.Release.Refinement.Logic

/-!
# 型変数を残す sort の表と、型変数の位置の構文の条件

型の代入で論理の項の意味を保つ前提を、生成した項の構文の条件として書くための土台である。既存の定義
（`Ctx.sortTable`、`Term.SlotIn`、`ObservationEnv.SortPreserving`、`ResultScope.Linked`、記号の意味）は変えない。

- 型変数を残す表 `Ctx.reflectSortTable`（`Ty.reflectSlot` で読む）は、今の表 `Ctx.sortTable`（型変数の位置を
  `unobserved` にする）より強い。前者に合う環境は後者に合う。
- 表の位置を代入した表に合うことは、代入の前の表に、代入から作った割当で合うことと同じである。
- `Term.SlotIn`・`ObservationEnv.SortPreserving`・`ResultScope.Linked` は、項と表と置換に同じ代入をすると保たれる
  （構文の上の保存。項の解釈は使わない）。
- 項の型変数の位置の条件 `Term.TypeArgsSafe`（項の中の各記号の適用で、署名の型変数の位置の実引数が、表の同じ型変数の
  位置の変数か、結果が同じ型変数の適用であること。子の項も調べる）と、写した値の条件 `ReflectValue.Safe`（項と篩を
  消した型の構文の上の対応）を分けて定める。値の解釈の sort が割当に合うことからは、どちらも出ない。
- 型変数の位置の実引数の観測は、代入の後の見方でそろえても変わらない。記号の適用の引数の観測の列（`symArgs`）は、
  型変数の位置の条件と各実引数の解釈の一致の下で、代入の前後で一致する。
- 篩を消した型が型変数であることと、観測の型が型変数であることは同じである（型変数の適用 `.tapp` はどちらでもない）。
-/

namespace Benitoite.Release.Refinement

/-! ## 型変数を残す sort の表 -/

/-- 型変数の位置を `unobserved` にする（今の文脈の sort の表の読み方）。 -/
def SortSlot.forgetTVar : SortSlot → SortSlot
  | .tvar _ => .unobserved
  | s => s

theorem SortSlot.forgetTVar_sortSlot (a : Ty) : a.sortSlot.forgetTVar = a.sortSlot := by
  unfold Ty.sortSlot
  split <;> rfl

/-- 型の sort の位置（`Ty.sortSlot`）は、型変数を残す位置（`Ty.reflectSlot`）の型変数を `unobserved` にしたものである。 -/
theorem Ty.sortSlot_eq_forgetTVar : (a : Ty) → a.sortSlot = a.reflectSlot.forgetTVar
  | .refined a _ => by rw [Ty.sortSlot_refined]; exact Ty.sortSlot_eq_forgetTVar a
  | .tvar _ => rfl
  | .base _ | .opaque .. | .data .. | .list .. | .fn .. | .reference .. | .lazy .. | .cont .. | .map .. | .set ..
  | .bytes | .dict .. | .tapp .. | .ctor .. | .dependentFn .. | .external .. | .scoped .. | .pathBases
  | .scopePattern .. => (SortSlot.forgetTVar_sortSlot _).symm

/-- 文脈の、型変数を残す sort の表。値の無い位置は `unobserved`。 -/
def Ctx.reflectSortTable (Γ : Ctx) : List SortSlot :=
  Γ.map fun | some a => a.reflectSlot | none => .unobserved

theorem Ctx.sortTable_eq_map_forgetTVar (Γ : Ctx) : Γ.sortTable = Γ.reflectSortTable.map SortSlot.forgetTVar := by
  simp only [Ctx.sortTable, Ctx.reflectSortTable, List.map_map]
  apply List.map_congr_left
  intro x _
  cases x with
  | none => rfl
  | some a => exact Ty.sortSlot_eq_forgetTVar a

/-- 型変数の位置を `unobserved` にした表は条件を弱めるだけなので、元の表に合う環境はそれにも合う。 -/
theorem ObservationEnvModel.WellSorted.forgetTVar {ι : SymbolModel} {η : ObservationEnvModel} {S : List SortSlot}
    (h : η.WellSorted ι S) : η.WellSorted ι (S.map SortSlot.forgetTVar) := by
  intro i σ s hi hr
  simp only [List.getElem?_map] at hi
  cases hS : S[i]? with
  | none => simp [hS] at hi
  | some τ =>
    simp only [hS, Option.map_some, Option.some.injEq] at hi
    subst hi
    cases τ with
    | fixed s' => exact h i _ s hS hr
    | tvar _ => simp [SortSlot.forgetTVar, SortSlot.resolve] at hr
    | unobserved => simp [SortSlot.forgetTVar, SortSlot.resolve] at hr

/-- 型変数を残す表に合う環境は、今の文脈の表にも合う（逆は成り立たない。`TypeSubstCounterexamples.lean`）。 -/
theorem ObservationEnvModel.WellSorted.sortTable_of_reflect {ι : SymbolModel} {η : ObservationEnvModel} {Γ : Ctx}
    (h : η.WellSorted ι Γ.reflectSortTable) : η.WellSorted ι Γ.sortTable := by
  rw [Ctx.sortTable_eq_map_forgetTVar]
  exact h.forgetTVar

/-- 位置を代入した表に合うことは、代入の前の表に、代入から作った割当で合うことと同じである。 -/
theorem ObservationEnvModel.wellSorted_substTypeAt_iff {ι : SymbolModel} {η : ObservationEnvModel} {S : List SortSlot}
    {c : Nat} {ts : List ErasedTy} :
    η.WellSorted ι (S.map (SortSlot.substTypeAt c ts)) ↔ η.WellSorted (ι.substTypeAt c ts) S := by
  constructor
  · intro h i σ s hi hr
    exact h i (σ.substTypeAt c ts) s (by simp [hi]) (by rw [SortSlot.resolve_substTypeAt]; exact hr)
  · intro h i σ s hi hr
    simp only [List.getElem?_map] at hi
    cases hS : S[i]? with
    | none => simp [hS] at hi
    | some τ =>
      simp only [hS, Option.map_some, Option.some.injEq] at hi
      subst hi
      exact h i τ s hS (by rw [← SortSlot.resolve_substTypeAt]; exact hr)

/-! ## `SlotIn`・`SortPreserving`・`Linked` の構文の上の保存 -/

/-- 表の sort の下で項が sort を持つことは、項と表に同じ代入をしても保たれる（固定の sort は代入で変わらない）。 -/
theorem Term.sortsAs_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot} :
    {t : Term} → {s : «Sort»} → t.SortsAs S s →
      (t.substTypeAt c ts).SortsAs (S.map (SortSlot.substTypeAt c ts)) s
  | .var i, s, h => by
      have h' : S[i]? = some (.fixed s) := h
      show (S.map (SortSlot.substTypeAt c ts))[i]? = some (.fixed s)
      simp only [List.getElem?_map, h', Option.map_some]
      rfl
  | .field _ t, _, h => by
      have ih := Term.sortsAs_substTypeAt c ts (t := t) h.1
      exact ⟨ih, h.2⟩
  | .measure _ t, _, h => by
      have ih := Term.sortsAs_substTypeAt c ts (t := t) h.1
      exact ⟨ih, h.2⟩
  | .add a b, _, h => by
      have iha := Term.sortsAs_substTypeAt c ts (t := a) h.1
      have ihb := Term.sortsAs_substTypeAt c ts (t := b) h.2.1
      exact ⟨iha, ihb, h.2.2⟩
  | .neg a, _, h => by
      have ih := Term.sortsAs_substTypeAt c ts (t := a) h.1
      exact ⟨ih, h.2⟩
  | .scale _ a, _, h => by
      have ih := Term.sortsAs_substTypeAt c ts (t := a) h.1
      exact ⟨ih, h.2⟩
  | .app _ sig _, s, h => by
      show (sig.result.substTypeAt c ts) = .fixed s
      rw [h]; rfl
  | .integer _, _, h | .character _, _, h | .float64 _, _, h | .float32 _, _, h | .decimal _ _, _, h
  | .boolean _, _, h | .unitValue, _, h | .string _, _, h | .listValue _, _, h | .bytesValue _, _, h
  | .mapValue _ _, _, h | .setValue _, _, h | .dataValue _ _, _, h | .targetValue _ _, _, h => h

/-- 項が署名の位置に合うこと（`Term.SlotIn`）は、項と表と位置に同じ代入をしても保たれる。型変数の位置が固定の sort に
なる場合も、変数の表の位置と適用の結果の署名を同じ代入で写すので合う。 -/
theorem Term.slotIn_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot} {t : Term} {σ : SortSlot}
    (h : t.SlotIn S σ) :
    (t.substTypeAt c ts).SlotIn (S.map (SortSlot.substTypeAt c ts)) (σ.substTypeAt c ts) := by
  cases σ with
  | fixed s => exact Term.sortsAs_substTypeAt c ts h
  | unobserved => trivial
  | tvar k =>
    show (t.substTypeAt c ts).SlotIn _ ((ErasedTy.typeEnvAt c ts k).reflectSlot)
    rcases h with ⟨i, rfl, hi⟩ | ⟨f, sig, xs, rfl, hr⟩
    · have hi' : (S.map (SortSlot.substTypeAt c ts))[i]? = some ((ErasedTy.typeEnvAt c ts k).reflectSlot) := by
        simp only [List.getElem?_map, hi, Option.map_some]
        rfl
      generalize (ErasedTy.typeEnvAt c ts k).reflectSlot = τ at hi' ⊢
      cases τ with
      | fixed s => exact hi'
      | tvar j => exact .inl ⟨i, rfl, hi'⟩
      | unobserved => trivial
    · have hr' : (sig.substTypeAt c ts).result = (ErasedTy.typeEnvAt c ts k).reflectSlot := by
        show sig.result.substTypeAt c ts = _
        rw [hr]; rfl
      generalize (ErasedTy.typeEnvAt c ts k).reflectSlot = τ at hr' ⊢
      cases τ with
      | fixed s => exact hr'
      | tvar j => exact .inr ⟨f, _, _, rfl, hr'⟩
      | unobserved => trivial

/-- sort を保つ置換は、置換の像と二つの表に同じ代入をしても sort を保つ。 -/
theorem ObservationEnv.SortPreserving.substTypeAt {ν : ObservationEnv} {S₀ S : List SortSlot}
    (h : ν.SortPreserving S₀ S) (c : Nat) (ts : List ErasedTy) :
    (ν.mapSigs (SymbolSig.substTypeAt c ts)).SortPreserving
      (S₀.map (SortSlot.substTypeAt c ts)) (S.map (SortSlot.substTypeAt c ts)) := by
  intro i σ hi hσ
  simp only [List.getElem?_map] at hi
  cases hS : S₀[i]? with
  | none => simp [hS] at hi
  | some τ =>
    simp only [hS, Option.map_some, Option.some.injEq] at hi
    subst hi
    have hτ : τ ≠ .unobserved := by
      rintro rfl
      exact hσ rfl
    obtain ⟨u, hu, hs⟩ := h i τ hS hτ
    exact ⟨u.substTypeAt c ts, by simp [ObservationEnv.mapSigs, hu, Term.substTypeAt], Term.slotIn_substTypeAt c ts hs⟩

/-- 結果の篩を使える範囲の、再帰の測度の項への型の代入（使える記号の名前は変えない）。 -/
def ResultScope.substTypeAt (c : Nat) (ts : List ErasedTy) (A : ResultScope) : ResultScope :=
  { A with recursion := A.recursion.map fun (fs, m) => (fs, m.substTypeAt c ts) }

/-- 検査の範囲と導出の範囲の結び付き（`ResultScope.Linked`）は、二つの範囲と置換の像に同じ代入をしても保たれる。 -/
theorem ResultScope.Linked.substTypeAt {A₀ A : ResultScope} {ν : ObservationEnv} (h : A₀.Linked ν A)
    (c : Nat) (ts : List ErasedTy) :
    (A₀.substTypeAt c ts).Linked (ν.mapSigs (SymbolSig.substTypeAt c ts)) (A.substTypeAt c ts) := by
  refine ⟨fun f hf => h.1 f hf, ?_⟩
  intro fs m hm
  cases h0 : A₀.recursion with
  | none => simp [ResultScope.substTypeAt, h0] at hm
  | some p =>
    obtain ⟨fs', m'⟩ := p
    simp only [ResultScope.substTypeAt, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [ResultScope.substTypeAt, h.2 fs' m' h0, Option.map_some, Term.substTypeAt, Term.termBind_mapSigs]

/-! ## 型変数の位置の構文の条件 -/

/-- 署名の引数の位置の列と実引数の列で、型変数の位置 `.tvar k` の実引数が項を持ち、表 `S` の下で `.tvar k` に合う
（`Term.SlotIn`。同じ型変数の位置の変数か、結果が同じ型変数の記号の適用）。ほかの位置には条件を置かない。署名と実引数の
列の対応する範囲を調べ、個数の一致は形成の検査（`argsAppsFormed?`）に委ねる（実引数の無い `[]` は条件を満たし、型変数の
位置に値の無い `[none]` は満たさない）。 -/
def Term.TVarArgsIn (S : List SortSlot) : List SortSlot → List (Option Term) → Prop
  | .tvar k :: σs, x :: xs => (∃ t, x = some t ∧ t.SlotIn S (.tvar k)) ∧ Term.TVarArgsIn S σs xs
  | _ :: σs, _ :: xs => Term.TVarArgsIn S σs xs
  | _, _ => True

mutual
  /-- 項の中の全ての記号の適用で、署名の型変数の位置の実引数が条件 `Term.TVarArgsIn` を満たす（子の項を全て調べる）。
  外側の署名が固定の sort だけでも、内側の適用の型変数の位置は調べる。 -/
  def Term.TypeArgsSafe (S : List SortSlot) : Term → Prop
    | .listValue xs => Term.TypeArgsSafeSlots S xs
    | .mapValue ks vs => Term.TypeArgsSafeSlots S ks ∧ Term.TypeArgsSafeSlots S vs
    | .setValue xs => Term.TypeArgsSafeSlots S xs
    | .dataValue _ xs => Term.TypeArgsSafeSlots S xs
    | .field _ t => t.TypeArgsSafe S
    | .measure _ t => t.TypeArgsSafe S
    | .add a b => a.TypeArgsSafe S ∧ b.TypeArgsSafe S
    | .neg a => a.TypeArgsSafe S
    | .scale _ a => a.TypeArgsSafe S
    | .app _ sig xs => Term.TVarArgsIn S sig.arguments xs ∧ Term.TypeArgsSafeSlots S xs
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => True
  /-- `Term.TypeArgsSafe` のスロットの列の版。 -/
  def Term.TypeArgsSafeSlots (S : List SortSlot) : List (Option Term) → Prop
    | [] => True
    | none :: xs => Term.TypeArgsSafeSlots S xs
    | some t :: xs => t.TypeArgsSafe S ∧ Term.TypeArgsSafeSlots S xs
end

/-- 述語の全ての項が `Term.TypeArgsSafe` を満たす。 -/
def Pred.TypeArgsSafe (S : List SortSlot) : Pred → Prop
  | .truth | .falsity => True
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.TypeArgsSafe S ∧ b.TypeArgsSafe S
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      a.TypeArgsSafe S
  | .and p q | .or p q => Pred.TypeArgsSafe S p ∧ Pred.TypeArgsSafe S q
  | .not p => Pred.TypeArgsSafe S p

namespace Surface

/-- 写した値の、項と篩を消した型の構文の上の対応。項を持たない値は観測を持たない型に限り、項を持つ値は、項が
`Term.TypeArgsSafe` を満たし、型の sort の位置に合う（`Term.SlotIn`）。`ReflectValue.Fits` より強い。 -/
def ReflectValue.Safe (S : List SortSlot) : ReflectValue → Prop
  | (none, a) => a.reflectSlot = .unobserved
  | (some t, a) => t.TypeArgsSafe S ∧ t.SlotIn S a.reflectSlot

/-- 写しの環境の局所の組が全て `ReflectValue.Safe` である。 -/
def ReflectTermEnv.Safe (S : List SortSlot) (E : ReflectTermEnv) : Prop :=
  ∀ x ∈ E.locals, ReflectValue.Safe S (x.1, x.2.erase)

/-- 引数の文脈の、型変数を残す sort の表（番号 `i` は後ろから `i` 番目の引数。`ReflectTermEnv.paramLocals` と同じ順）。 -/
def ReflectTermEnv.paramTable (params : List Ty) : List SortSlot := params.reverse.map Ty.reflectSlot

/-- 引数の局所の列（`ReflectTermEnv.paramLocals`）の組は、引数の表について `ReflectValue.Safe` である。 -/
theorem ReflectTermEnv.paramLocals_safe (params : List Ty) {x : Option Term × Ty}
    (hx : x ∈ ReflectTermEnv.paramLocals params) :
    ReflectValue.Safe (ReflectTermEnv.paramTable params) (x.1, x.2.erase) := by
  simp only [ReflectTermEnv.paramLocals, List.mem_map] at hx
  obtain ⟨⟨i, a⟩, hm, rfl⟩ := hx
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
  rw [List.getElem?_zip_eq_some] at hn
  obtain ⟨h1, h2⟩ := hn
  have hlt : n < params.reverse.length := by
    rcases Nat.lt_or_ge n params.reverse.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at h2
  have hi : i = n := by
    rw [List.getElem?_range (by simpa using hlt)] at h1
    exact (Option.some.inj h1).symm
  subst hi
  have hS : (ReflectTermEnv.paramTable params)[i]? = some a.reflectSlot := by
    simp only [ReflectTermEnv.paramTable, List.getElem?_map, h2, Option.map_some]
  dsimp only
  by_cases hu : a.reflectSlot = .unobserved
  · simp only [hu, beq_self_eq_true, ↓reduceIte]
    show a.erase.reflectSlot = .unobserved
    rw [ErasedTy.reflectSlot_erase, hu]
  · have hb : (a.reflectSlot == .unobserved) = false := by simpa using hu
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    show (Term.var i).SlotIn _ a.erase.reflectSlot
    rw [ErasedTy.reflectSlot_erase]
    revert hS hu
    generalize a.reflectSlot = σ
    intro hS hu
    cases σ with
    | fixed s => exact hS
    | tvar k => exact .inl ⟨i, rfl, hS⟩
    | unobserved => exact (hu rfl).elim

end Surface

/-! ## 型変数の位置の実引数の観測 -/

/-- 見方が sort を持つ位置は固定の sort の位置である。 -/
theorem SortSlot.eq_fixed_of_viewSort {r : SortSlot} {s : «Sort»} (h : r.viewSort = some s) : r = .fixed s := by
  cases r with
  | fixed s' => cases s' <;> simp_all [SortSlot.viewSort]
  | tvar _ => simp [SortSlot.viewSort] at h
  | unobserved => simp [SortSlot.viewSort] at h

/-- 型変数 `k` の位置に合う項（`Term.SlotIn`）の観測は、代入の後の位置の見方でそろえても変わらない。環境は代入の
前の表に、代入から作った割当で合う（`ObservationEnvModel.wellSorted_substTypeAt_iff` で代入した表から得られる）。 -/
theorem Term.alignTo_substTypeAt_of_slotIn_tvar {S : List SortSlot} {t : Term} {k c : Nat} {ts : List ErasedTy}
    {ι : SymbolModel} {η : ObservationEnvModel} (ht : t.SlotIn S (.tvar k))
    (hη : η.WellSorted (ι.substTypeAt c ts) S) :
    Observation.alignTo ((SortSlot.tvar k).substTypeAt c ts).viewSort (t.interpret (ι.substTypeAt c ts) η) =
      t.interpret (ι.substTypeAt c ts) η := by
  cases hv : ((SortSlot.tvar k).substTypeAt c ts).viewSort with
  | none => rfl
  | some s =>
    have hfix : (ErasedTy.typeEnvAt c ts k).reflectSlot = .fixed s := SortSlot.eq_fixed_of_viewSort hv
    have hk : (ι.substTypeAt c ts).tvarSort k = some s := by
      show (ErasedTy.typeEnvAt c ts k).reflectSlot.resolve ι = some s
      rw [hfix]; rfl
    obtain ⟨o, ho, hs⟩ := Term.interpret_sort_of_slotIn_tvar ht hη hk
    rw [ho]
    simp [Observation.alignTo, hs]

/-- 記号の適用の引数の観測の列は、型変数の位置の条件（`Term.TVarArgsIn`）と、各実引数の代入の前後の解釈の一致の下で、
署名の位置の代入の前後で一致する。型変数の位置に値の無い実引数を置く形（String への代入で空の文字列に替わる）は、
条件が除く。 -/
theorem symArgs_substTypeAt_of_tvarArgsIn {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
    {η : ObservationEnvModel} (hη : η.WellSorted (ι.substTypeAt c ts) S) :
    (σs : List SortSlot) → (xs : List (Option Term)) → Term.TVarArgsIn S σs xs →
    (∀ t, some t ∈ xs → (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η) →
    symArgs ι η (σs.map (SortSlot.substTypeAt c ts)) (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) =
      symArgs (ι.substTypeAt c ts) η σs xs
  | _, [], _, _ => by simp [Term.mapSigsSlots, symArgs]
  | [], none :: xs, _, hx => by
      have ih := symArgs_substTypeAt_of_tvarArgsIn hη [] xs trivial (fun t ht => hx t (List.mem_cons_of_mem _ ht))
      simp only [List.map_nil] at ih
      simp only [List.map_nil, Term.mapSigsSlots, symArgs, List.head?_nil, Option.bind_none, List.tail_nil, ih]
  | [], some t :: xs, _, hx => by
      have ih := symArgs_substTypeAt_of_tvarArgsIn hη [] xs trivial (fun t ht => hx t (List.mem_cons_of_mem _ ht))
      have h0 := hx t List.mem_cons_self
      simp only [Term.substTypeAt] at h0
      simp only [List.map_nil] at ih
      simp only [List.map_nil, Term.mapSigsSlots, symArgs, List.head?_nil, Option.bind_none, List.tail_nil, ih, h0]
  | σ :: σs, none :: xs, h, hx => by
      have hx' : ∀ t, some t ∈ xs → (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η :=
        fun t ht => hx t (List.mem_cons_of_mem _ ht)
      cases σ with
      | tvar k => obtain ⟨⟨t, ht, _⟩, _⟩ := h; cases ht
      | fixed s =>
        have ih := symArgs_substTypeAt_of_tvarArgsIn hη σs xs h hx'
        simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih]
        rfl
      | unobserved =>
        have ih := symArgs_substTypeAt_of_tvarArgsIn hη σs xs h hx'
        simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih]
        rfl
  | σ :: σs, some t :: xs, h, hx => by
      have hx' : ∀ t, some t ∈ xs → (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η :=
        fun t ht => hx t (List.mem_cons_of_mem _ ht)
      have h0 := hx t List.mem_cons_self
      simp only [Term.substTypeAt] at h0
      cases σ with
      | tvar k =>
        obtain ⟨⟨t', ht', hs⟩, hrest⟩ := h
        cases ht'
        have ih := symArgs_substTypeAt_of_tvarArgsIn hη σs xs hrest hx'
        simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih, h0]
        rw [Term.alignTo_substTypeAt_of_slotIn_tvar hs hη]
        rfl
      | fixed s =>
        have ih := symArgs_substTypeAt_of_tvarArgsIn hη σs xs h hx'
        simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih, h0]
        rfl
      | unobserved =>
        have ih := symArgs_substTypeAt_of_tvarArgsIn hη σs xs h hx'
        simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih, h0]
        rfl

/-! ## 型変数の位置の条件の下での代入の解釈の保存

項と述語が型変数の位置の条件（`Term.TypeArgsSafe`・`Pred.TypeArgsSafe`）を満たし、環境が代入の前の表に、代入から
作った割当で合うなら、代入した項と述語を `ι` で読むことは、元の項と述語を代入から作った割当で読むことと同じである。
射影（`interpretPath`）、data の観測（`dataSeeView`）、全ての述語を含む。記号の適用の結果の読みと適用の値は、代入から
作った割当との間で条件なしに一致し（`SortSlot.resolve_substTypeAt`・`SymbolSig.resolvedTypeArgs_substTypeAt`）、引数の
見方の違いは型変数の位置の条件で埋める（`Term.alignTo_substTypeAt_of_slotIn_tvar`）。 -/

/-- 記号の適用の値は、代入した署名を `ι` で読むことと、元の署名を代入から作った割当で読むことで同じである。 -/
theorem SymbolModel.applyRef_substTypeAt (ι : SymbolModel) (c : Nat) (ts : List ErasedTy) (g : SymbolRef)
    (sig : SymbolSig) (vs : List (Option Observation)) :
    ι.applyRef g (sig.substTypeAt c ts) vs = (ι.substTypeAt c ts).applyRef g sig vs := by
  cases g with
  | builtin b => simp only [SymbolModel.applyRef_builtin]
  | defined f => simp only [SymbolModel.applyRef, SymbolSig.resolvedTypeArgs_substTypeAt, SymbolModel.substTypeAt]
  | param i => simp only [SymbolModel.applyRef, SymbolSig.resolvedTypeArgs_substTypeAt, SymbolModel.substTypeAt]

section SafeSubst
variable {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel} {η : ObservationEnvModel}

mutual
  /-- 型変数の位置の条件を満たす項の代入の解釈。 -/
  theorem Term.interpret_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (t : Term)
      (hs : t.TypeArgsSafe S) :
      (t.mapSigs (SymbolSig.substTypeAt c ts)).interpret ι η = t.interpret (ι.substTypeAt c ts) η := by
    cases t
    case field r t =>
      simp only [Term.mapSigs, Term.interpret]
      exact interpretPath_substTypeAt_safe hη [r] t hs
    case app g sig xs =>
      simp only [Term.mapSigs, Term.interpret]
      have hr : (SymbolSig.substTypeAt c ts sig).result.resolve ι = sig.result.resolve (ι.substTypeAt c ts) :=
        SortSlot.resolve_substTypeAt ι c ts sig.result
      rw [symArgs_substTypeAt_safe hη (SymbolSig.substTypeAt c ts sig).arguments sig.arguments rfl xs hs.1 hs.2,
        SymbolModel.applyRef_substTypeAt, hr]
    case listValue xs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη xs hs]
    case setValue xs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη xs hs]
    case dataValue _ xs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη xs hs]
    case mapValue ks vs =>
      simp only [Term.mapSigs, Term.interpret, interpretSlots_substTypeAt_safe hη ks hs.1,
        interpretSlots_substTypeAt_safe hη vs hs.2]
    case measure _ a =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs]
    case add a b =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs.1,
        Term.interpret_substTypeAt_safe hη b hs.2]
    case neg a =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs]
    case scale _ a =>
      simp only [Term.mapSigs, Term.interpret, Term.interpret_substTypeAt_safe hη a hs]
    all_goals rfl
  termination_by structural t

  /-- 記号の適用の引数の観測（`ss` は代入した署名の位置の列）。 -/
  theorem symArgs_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (ss ss' : List SortSlot)
      (hss : ss = ss'.map (SortSlot.substTypeAt c ts)) (xs : List (Option Term)) (hT : Term.TVarArgsIn S ss' xs)
      (hs : Term.TypeArgsSafeSlots S xs) :
      symArgs ι η ss (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) = symArgs (ι.substTypeAt c ts) η ss' xs := by
    subst hss
    cases xs with
    | nil => simp [Term.mapSigsSlots, symArgs]
    | cons x xs =>
      cases ss' with
      | nil =>
        cases x with
        | none =>
          have ih := symArgs_substTypeAt_safe hη _ [] rfl xs trivial hs
          simp only [List.map_nil] at ih
          simp only [List.map_nil, Term.mapSigsSlots, symArgs, List.head?_nil, Option.bind_none, List.tail_nil, ih]
        | some t =>
          have ih := symArgs_substTypeAt_safe hη _ [] rfl xs trivial hs.2
          have h0 := Term.interpret_substTypeAt_safe hη t hs.1
          simp only [List.map_nil] at ih
          simp only [List.map_nil, Term.mapSigsSlots, symArgs, List.head?_nil, Option.bind_none, List.tail_nil, ih, h0]
      | cons σ σs =>
        cases x with
        | none =>
          cases σ with
          | tvar k => obtain ⟨⟨t, ht, _⟩, _⟩ := hT; cases ht
          | fixed s =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih]
            rfl
          | unobserved =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons, ih]
            rfl
        | some t =>
          have h0 := Term.interpret_substTypeAt_safe hη t hs.1
          cases σ with
          | tvar k =>
            obtain ⟨⟨t', ht', hsl⟩, hrest⟩ := hT
            cases ht'
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hrest hs.2
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons,
              ih, h0]
            rw [Term.alignTo_substTypeAt_of_slotIn_tvar hsl hη]
            rfl
          | fixed s =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs.2
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons,
              ih, h0]
            rfl
          | unobserved =>
            have ih := symArgs_substTypeAt_safe hη _ σs rfl xs hT hs.2
            simp only [List.map_cons, Term.mapSigsSlots, symArgs, List.head?_cons, Option.bind_some, List.tail_cons,
              ih, h0]
            rfl
  termination_by structural xs

  theorem interpretSlots_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (xs : List (Option Term))
      (hs : Term.TypeArgsSafeSlots S xs) :
      interpretSlots ι η (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) = interpretSlots (ι.substTypeAt c ts) η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, interpretSlots]
        rw [interpretSlots_substTypeAt_safe hη xs hs]
      | some t =>
        simp only [Term.mapSigsSlots, interpretSlots]
        rw [Term.interpret_substTypeAt_safe hη t hs.1, interpretSlots_substTypeAt_safe hη xs hs.2]
  termination_by structural xs

  theorem interpretPath_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef) (t : Term)
      (hs : t.TypeArgsSafe S) :
      interpretPath ι η rs (t.mapSigs (SymbolSig.substTypeAt c ts)) = interpretPath (ι.substTypeAt c ts) η rs t := by
    cases t with
    | field r t =>
      simp only [Term.mapSigs, interpretPath]
      exact interpretPath_substTypeAt_safe hη (r :: rs) t hs
    | dataValue c' xs =>
      cases rs with
      | nil =>
        simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη xs hs]
      | cons r rs =>
        by_cases hc : c' = r.constructor
        · simp only [Term.mapSigs, interpretPath, hc, ↓reduceIte, interpretPathSlot_substTypeAt_safe hη (r :: rs) xs hs]
        · simp [Term.mapSigs, interpretPath, hc]
    | add a b =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs.1, Term.interpret_substTypeAt_safe hη b hs.2]
    | measure m a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs]
    | neg a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs]
    | scale k a =>
      simp only [Term.mapSigs, interpretPath]
      rw [Term.interpret_substTypeAt_safe hη a hs]
    | listValue xs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη xs hs]
    | setValue xs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη xs hs]
    | mapValue ks vs =>
      simp only [Term.mapSigs, interpretPath, interpretSlots_substTypeAt_safe hη ks hs.1,
        interpretSlots_substTypeAt_safe hη vs hs.2]
    | app g sig xs =>
      simp only [Term.mapSigs, interpretPath]
      have hr : (SymbolSig.substTypeAt c ts sig).result.resolve ι = sig.result.resolve (ι.substTypeAt c ts) :=
        SortSlot.resolve_substTypeAt ι c ts sig.result
      rw [symArgs_substTypeAt_safe hη (SymbolSig.substTypeAt c ts sig).arguments sig.arguments rfl xs hs.1 hs.2,
        SymbolModel.applyRef_substTypeAt, hr]
    | _ => rfl
  termination_by structural t

  theorem interpretPathSlot_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef)
      (xs : List (Option Term)) (hs : Term.TypeArgsSafeSlots S xs) (i : Nat) :
      interpretPathSlot ι η rs (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) i =
        interpretPathSlot (ι.substTypeAt c ts) η rs xs i := by
    cases xs with
    | nil => simp only [Term.mapSigsSlots, interpretPathSlot]
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => simp only [Term.mapSigsSlots, interpretPathSlot]
        | succ i =>
          simpa only [Term.mapSigsSlots, interpretPathSlot] using interpretPathSlot_substTypeAt_safe hη rs xs hs i
      | some a =>
        cases i with
        | zero =>
          simp only [Term.mapSigsSlots]
          cases rs with
          | nil =>
            simp only [interpretPathSlot]
            exact congrArg some (Term.interpret_substTypeAt_safe hη a hs.1)
          | cons r rs =>
            have hplain := Term.interpret_substTypeAt_safe hη a hs.1
            have hpath := interpretPath_substTypeAt_safe hη rs a hs.1
            cases ha : (a.mapSigs (SymbolSig.substTypeAt c ts)).interpret ι η with
            | none =>
              have ha2 : a.interpret (ι.substTypeAt c ts) η = none := hplain.symm.trans ha
              simp [interpretPathSlot, ha, ha2]
            | some y =>
              have ha2 : a.interpret (ι.substTypeAt c ts) η = some y := hplain.symm.trans ha
              by_cases hy : y.sort = r.result <;> simp [interpretPathSlot, ha, ha2, hy, hpath]
        | succ i =>
          simpa only [Term.mapSigsSlots, interpretPathSlot] using interpretPathSlot_substTypeAt_safe hη rs xs hs.2 i
  termination_by structural xs
end

mutual
  theorem dataSeeView_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef) (t : Term)
      (hs : t.TypeArgsSafe S) :
      dataSeeView ι η rs (t.mapSigs (SymbolSig.substTypeAt c ts)) = dataSeeView (ι.substTypeAt c ts) η rs t := by
    cases t with
    | field r t =>
      simp only [Term.mapSigs, dataSeeView]
      exact dataSeeView_substTypeAt_safe hη (r :: rs) t hs
    | dataValue c' xs =>
      cases rs with
      | nil =>
        simp only [Term.mapSigs, dataSeeView, dataViewSlots_substTypeAt_safe hη xs hs]
      | cons r rs =>
        by_cases hc : c' = r.constructor
        · simp only [Term.mapSigs, dataSeeView, hc, ↓reduceIte, dataViewSlot_substTypeAt_safe hη rs xs hs]
        · simp [Term.mapSigs, dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  theorem dataViewSlots_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (xs : List (Option Term))
      (hs : Term.TypeArgsSafeSlots S xs) :
      dataViewSlots ι η (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) = dataViewSlots (ι.substTypeAt c ts) η xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [Term.mapSigsSlots, dataViewSlots]
        rw [dataViewSlots_substTypeAt_safe hη xs hs]
      | some t =>
        simp only [Term.mapSigsSlots, dataViewSlots]
        rw [dataSeeView_substTypeAt_safe hη [] t hs.1, Term.interpret_substTypeAt_safe hη t hs.1,
          dataViewSlots_substTypeAt_safe hη xs hs.2]
  termination_by structural xs

  theorem dataViewSlot_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (rs : List FieldRef)
      (xs : List (Option Term)) (hs : Term.TypeArgsSafeSlots S xs) (i : Nat) :
      dataViewSlot ι η rs (Term.mapSigsSlots (SymbolSig.substTypeAt c ts) xs) i =
        dataViewSlot (ι.substTypeAt c ts) η rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => rfl
        | succ i => simpa only [Term.mapSigsSlots, dataViewSlot] using dataViewSlot_substTypeAt_safe hη rs xs hs i
      | some a =>
        cases i with
        | zero =>
          simp only [Term.mapSigsSlots, dataViewSlot]
          exact dataSeeView_substTypeAt_safe hη rs a hs.1
        | succ i => simpa only [Term.mapSigsSlots, dataViewSlot] using dataViewSlot_substTypeAt_safe hη rs xs hs.2 i
  termination_by structural xs
end

theorem observeAs_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (s : «Sort») (t : Term)
    (hs : t.TypeArgsSafe S) :
    observeAs ι η s (t.mapSigs (SymbolSig.substTypeAt c ts)) = observeAs (ι.substTypeAt c ts) η s t := by
  unfold observeAs
  rw [Term.interpret_substTypeAt_safe hη t hs]

theorem integerAs_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (t : Term) (hs : t.TypeArgsSafe S) :
    integerAs ι η (t.mapSigs (SymbolSig.substTypeAt c ts)) = integerAs (ι.substTypeAt c ts) η t := by
  unfold integerAs
  rw [observeAs_substTypeAt_safe hη _ t hs]

theorem dataSeeG_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) (t : Term) (hs : t.TypeArgsSafe S) :
    dataSeeG ι η (t.mapSigs (SymbolSig.substTypeAt c ts)) = dataSeeG (ι.substTypeAt c ts) η t := by
  unfold dataSeeG dataViewG
  rw [dataSeeView_substTypeAt_safe hη [] t hs, Term.interpret_substTypeAt_safe hη t hs]

/-- 型変数の位置の条件を満たす述語の代入の解釈（data の観測の等しさ `obsEq .data` を含む）。 -/
theorem Pred.interpret_substTypeAt_safe (hη : η.WellSorted (ι.substTypeAt c ts) S) :
    (p : Pred) → p.TypeArgsSafe S →
      (p.mapSigs (SymbolSig.substTypeAt c ts)).interpret ι η = p.interpret (ι.substTypeAt c ts) η
  | .and p q, hs => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_substTypeAt_safe hη p hs.1,
      Pred.interpret_substTypeAt_safe hη q hs.2]
  | .or p q, hs => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_substTypeAt_safe hη p hs.1,
      Pred.interpret_substTypeAt_safe hη q hs.2]
  | .not p, hs => by
    simp only [Pred.mapSigs, Pred.interpret, Pred.interpret_substTypeAt_safe hη p hs]
  | .truth, _ => rfl
  | .falsity, _ => rfl
  | .eq a b, hs => by
    show Pred.atomValue ι η (.eq (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.eq a b)
    simp only [Pred.atomValue, integerAs_substTypeAt_safe hη a hs.1, integerAs_substTypeAt_safe hη b hs.2]
  | .le a b, hs => by
    show Pred.atomValue ι η (.le (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.le a b)
    simp only [Pred.atomValue, integerAs_substTypeAt_safe hη a hs.1, integerAs_substTypeAt_safe hη b hs.2]
  | .lt a b, hs => by
    show Pred.atomValue ι η (.lt (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.lt a b)
    simp only [Pred.atomValue, integerAs_substTypeAt_safe hη a hs.1, integerAs_substTypeAt_safe hη b hs.2]
  | .compare s o a b, hs => by
    show Pred.atomValue ι η (.compare s o (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.compare s o a b)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs.1, observeAs_substTypeAt_safe hη _ b hs.2]
  | .floatClass w k a, hs => by
    show Pred.atomValue ι η (.floatClass w k (a.mapSigs _)) = Pred.atomValue _ η (.floatClass w k a)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .decimalRepresented a, hs => by
    show Pred.atomValue ι η (.decimalRepresented (a.mapSigs _)) = Pred.atomValue _ η (.decimalRepresented a)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .charactersIn a l u, hs => by
    show Pred.atomValue ι η (.charactersIn (a.mapSigs _) l u) = Pred.atomValue _ η (.charactersIn a l u)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .member k a r, hs => by
    show Pred.atomValue ι η (.member k (a.mapSigs _) r) = Pred.atomValue _ η (.member k a r)
    simp only [Pred.atomValue, Term.interpret_substTypeAt_safe hη a hs, observeAs_substTypeAt_safe hη _ a hs]
  | .constructorIs a k, hs => by
    show Pred.atomValue ι η (.constructorIs (a.mapSigs _) k) = Pred.atomValue _ η (.constructorIs a k)
    simp only [Pred.atomValue, observeAs_substTypeAt_safe hη _ a hs]
  | .obsEq s a b, hs => by
    show Pred.atomValue ι η (.obsEq s (a.mapSigs _) (b.mapSigs _)) = Pred.atomValue _ η (.obsEq s a b)
    simp only [Pred.atomValue, dataSeeG_substTypeAt_safe hη a hs.1, dataSeeG_substTypeAt_safe hη b hs.2,
      observeAs_substTypeAt_safe hη _ a hs.1, observeAs_substTypeAt_safe hη _ b hs.2]

end SafeSubst

/-- 型変数の位置の条件を満たす項の代入（`Term.substTypeAt`）の解釈。環境は、位置を代入した表に元の割当で合う。 -/
theorem Term.interpret_substTypeAt_of_safe {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
    {η : ObservationEnvModel} (hη : η.WellSorted ι (S.map (SortSlot.substTypeAt c ts))) {t : Term}
    (hs : t.TypeArgsSafe S) : (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η :=
  Term.interpret_substTypeAt_safe (ObservationEnvModel.wellSorted_substTypeAt_iff.mp hη) t hs

/-- 述語の版。 -/
theorem Pred.interpret_substTypeAt_of_safe {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {ι : SymbolModel}
    {η : ObservationEnvModel} (hη : η.WellSorted ι (S.map (SortSlot.substTypeAt c ts))) {p : Pred}
    (hs : p.TypeArgsSafe S) : (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η :=
  Pred.interpret_substTypeAt_safe (ObservationEnvModel.wellSorted_substTypeAt_iff.mp hη) p hs

/-! ## 閉じた項と `measured` -/

/-- 閉じた項（変数を持たない）が型変数の位置に合うのは、結果が同じ型変数の適用としてであり、表に依らない。 -/
theorem Term.slotIn_tvar_of_closedVars {S S' : List SortSlot} {t : Term} {k : Nat} (h : t.SlotIn S (.tvar k))
    (hv : t.VarsIn (fun i => i < 0)) : t.SlotIn S' (.tvar k) := by
  rcases h with ⟨i, rfl, _⟩ | h
  · exact absurd (show i < 0 from hv) (Nat.not_lt_zero i)
  · exact .inr h

theorem Term.tvarArgsIn_of_closedVars {S S' : List SortSlot} :
    (σs : List SortSlot) → (xs : List (Option Term)) → Term.TVarArgsIn S σs xs →
      varsInSlots (fun i => i < 0) xs → Term.TVarArgsIn S' σs xs
  | .tvar _ :: σs, _ :: xs, h, hv => by
      obtain ⟨⟨t, rfl, ht⟩, hr⟩ := h
      exact ⟨⟨t, rfl, Term.slotIn_tvar_of_closedVars ht hv.1⟩, Term.tvarArgsIn_of_closedVars σs xs hr hv.2⟩
  | .fixed _ :: σs, _ :: xs, h, hv => Term.tvarArgsIn_of_closedVars σs xs h hv.2
  | .unobserved :: σs, _ :: xs, h, hv => Term.tvarArgsIn_of_closedVars σs xs h hv.2
  | [], _, _, _ => trivial
  | σ :: _, [], _, _ => by cases σ <;> trivial

mutual
  theorem Term.typeArgsSafe_of_closedVars {S S' : List SortSlot} :
      (t : Term) → t.TypeArgsSafe S → t.VarsIn (fun i => i < 0) → t.TypeArgsSafe S'
    | .listValue xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv
    | .setValue xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv
    | .dataValue _ xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv
    | .mapValue ks vs, h, hv =>
        ⟨Term.typeArgsSafeSlots_of_closedVars ks h.1 hv.1, Term.typeArgsSafeSlots_of_closedVars vs h.2 hv.2⟩
    | .field _ a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .measure _ a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .neg a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .scale _ a, h, hv => Term.typeArgsSafe_of_closedVars a h hv
    | .add a b, h, hv => ⟨Term.typeArgsSafe_of_closedVars a h.1 hv.1, Term.typeArgsSafe_of_closedVars b h.2 hv.2⟩
    | .app _ sig xs, h, hv => ⟨Term.tvarArgsIn_of_closedVars sig.arguments xs h.1 hv,
        Term.typeArgsSafeSlots_of_closedVars xs h.2 hv⟩
    | .var _, _, _ | .integer _, _, _ | .character _, _, _ | .float64 _, _, _ | .float32 _, _, _
    | .decimal _ _, _, _ | .boolean _, _, _ | .unitValue, _, _ | .string _, _, _ | .bytesValue _, _, _
    | .targetValue _ _, _, _ => trivial
  theorem Term.typeArgsSafeSlots_of_closedVars {S S' : List SortSlot} :
      (xs : List (Option Term)) → Term.TypeArgsSafeSlots S xs → varsInSlots (fun i => i < 0) xs →
        Term.TypeArgsSafeSlots S' xs
    | [], _, _ => trivial
    | none :: xs, h, hv => Term.typeArgsSafeSlots_of_closedVars xs h hv.2
    | some t :: xs, h, hv => ⟨Term.typeArgsSafe_of_closedVars t h.1 hv.1, Term.typeArgsSafeSlots_of_closedVars xs h.2 hv.2⟩
end

/-- 閉じた項の型変数の位置の条件は、表に依らない（空の表へ移せる）。 -/
theorem Term.TypeArgsSafe.of_closed {S S' : List SortSlot} {t : Term} (h : t.TypeArgsSafe S) (hc : t.Closed) :
    t.TypeArgsSafe S' :=
  Term.typeArgsSafe_of_closedVars t h hc

/-- 閉じた項の全てのモデルでの解釈の保存: 型変数の位置の条件を満たす閉じた項の代入を、どのモデル `ι` で読んでも、
元の項を代入から作った割当で読むことと同じである（空の環境は空の表に合う）。 -/
theorem Term.interpret_substTypeAt_closed {S : List SortSlot} {c : Nat} {ts : List ErasedTy} {t : Term}
    (hs : t.TypeArgsSafe S) (hc : t.Closed) (ι : SymbolModel) :
    (t.substTypeAt c ts).interpret ι (fun _ => none) = t.interpret (ι.substTypeAt c ts) (fun _ => none) :=
  Term.interpret_substTypeAt_safe (S := []) (ObservationEnvModel.wellSorted_nil _ _) t (hs.of_closed hc)

/-- `Entails.measured` の写し: 型変数の位置の条件を満たす閉じた二項の測度の等式は、代入の後も、今の規則
`Entails.measured` で導ける（全てのモデルの前提は変えず、代入から作った割当に当てる）。 -/
theorem Entails.measured_substTypeAt {L : LogicDefs} {A : ResultScope} {S₀ : List SortSlot} {Ξ : List Pred}
    {S : List SortSlot} {a b : Term} {m : Measure} {o : Observation} (c : Nat) (ts : List ErasedTy)
    (hac : a.Closed) (hbc : b.Closed) (has : a.TypeArgsSafe S) (hbs : b.TypeArgsSafe S)
    (ha : ∀ ι : SymbolModel, a.interpret ι (fun _ => none) = some o)
    (hb : ∀ ι : SymbolModel, b.interpret ι (fun _ => none) = some o) :
    Entails L A S₀ Ξ (Pred.substTypeAt c ts (.eq (.measure m a) (.measure m b))) := by
  show Entails L A S₀ Ξ (.eq (.measure m (a.substTypeAt c ts)) (.measure m (b.substTypeAt c ts)))
  exact .measured ((Term.closed_mapSigs _ a).mpr hac) ((Term.closed_mapSigs _ b).mpr hbc)
    (fun ι => (Term.interpret_substTypeAt_closed has hac ι).trans (ha _))
    (fun ι => (Term.interpret_substTypeAt_closed hbs hbc ι).trans (hb _))

/-! ## 篩を消した型と観測の型の型変数 -/

/-- 篩を消した型が型変数 `i` であることと、観測の型が型変数 `i` であることは同じである（どちらも篩を外し、型変数
そのものだけを同じ番号の型変数にする。型変数の適用 `.tapp` は、消すと `.other`、観測の型は `.tapp` である）。 -/
theorem Ty.erase_eq_tvar_iff (i : Nat) : (a : Ty) → (a.erase = .tvar i ↔ a.observationType = .tvar i)
  | .refined a _ => by simpa only [Ty.erase, Ty.observationType] using Ty.erase_eq_tvar_iff i a
  | .base ι => by cases ι <;> simp [Ty.erase, Ty.observationType]
  | .tvar j => by simp [Ty.erase, Ty.observationType]
  | .opaque .. | .data .. | .list .. | .fn .. | .reference .. | .lazy .. | .cont .. | .map .. | .set .. | .bytes
  | .dict .. | .tapp .. | .ctor .. | .dependentFn .. | .external .. | .scoped .. | .pathBases | .scopePattern .. => by
      simp [Ty.erase, Ty.observationType]

/-- 観測の型が型変数 `i` の型に、型だけの代入（`Ty.bind`、正規化を含む）をした型の観測の型は、`i` に置く型の観測の
型である（既存の `Ty.observationType_norm`・`Ty.observationType_rawBind_typesOnly` から）。 -/
theorem Ty.observationType_bind_typesOnly_of_tvar {a : Ty} {i : Nat} (f : Nat → Ty) (h : a.observationType = .tvar i) :
    (Ty.bind (.typesOnly f) a).observationType = (f i).observationType := by
  rw [Ty.bind, Ty.observationType_norm, Ty.observationType_rawBind_typesOnly, h]
  simp [Ty.rawBind, SubstEnv.typesOnly, Ty.observationType_idem]

/-- 篩を消した型が型変数 `i` の型でも同じ（`Ty.erase_eq_tvar_iff`）。 -/
theorem Ty.observationType_bind_typesOnly_of_erase {a : Ty} {i : Nat} (f : Nat → Ty) (h : a.erase = .tvar i) :
    (Ty.bind (.typesOnly f) a).observationType = (f i).observationType :=
  Ty.observationType_bind_typesOnly_of_tvar f ((Ty.erase_eq_tvar_iff i a).mp h)

end Benitoite.Release.Refinement
