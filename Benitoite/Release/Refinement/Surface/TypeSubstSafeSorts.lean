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

/-- 結果の篩を使える範囲の、再帰の測度の項と型の主張への型の代入（使える記号の名前は変えない）。主張の型は述語の署名を
写す（`Ty.substSigs` と同じ写し）。 -/
def ResultScope.substTypeAt (c : Nat) (ts : List ErasedTy) (A : ResultScope) : ResultScope :=
  ⟨A.allowed, A.recursion.map (fun (fs, m) => (fs, m.substTypeAt c ts)),
    A.typed.map (fun (t, a) => (t.substTypeAt c ts, a.mapPreds (Pred.substTypeAt c ts)))⟩

/-- 検査の範囲と導出の範囲の結び付き（`ResultScope.Linked`）は、二つの範囲と置換の像に同じ代入をしても保たれる。 -/
theorem ResultScope.Linked.substTypeAt {A₀ A : ResultScope} {ν : ObservationEnv} (h : A₀.Linked ν A)
    (c : Nat) (ts : List ErasedTy) :
    (A₀.substTypeAt c ts).Linked (ν.mapSigs (SymbolSig.substTypeAt c ts)) (A.substTypeAt c ts) := by
  refine ⟨fun f hf => h.1 f hf, ?_, ?_⟩
  · intro fs m hm
    cases h0 : A₀.recursion with
    | none => simp [ResultScope.substTypeAt, h0] at hm
    | some p =>
      obtain ⟨fs', m'⟩ := p
      simp only [ResultScope.substTypeAt, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rcases h.2.1 fs' m' h0 with hl | hr
      · exact .inl hl
      · exact .inr (by
          simp only [ResultScope.substTypeAt, hr, Option.map_some, Term.substTypeAt, Term.termBind_mapSigs])
  · intro t a ht
    obtain ⟨⟨t', a'⟩, hm, he⟩ := List.mem_map.mp ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨b, hb, hmb⟩ := h.2.2 t' a' hm
    refine ⟨_, .sigs c ts hb, List.mem_map.mpr ⟨(termBind ν t', b), hmb, ?_⟩⟩
    simp only [Term.substTypeAt, Term.termBind_mapSigs]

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

end Benitoite.Release.Refinement
