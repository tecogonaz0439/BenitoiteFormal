import Benitoite.Release.Refinement.MathReadingMatches
import Benitoite.Release.Refinement.MathReadingExprLists

/-! # 構成子の呼出しの、数学の意味の部品

構成子の呼出し（`E_ConCall`。`Some(f(x))`）の検査は、引数の列を案内の型の列 `as` で検査し（`Check.checkTypesAt`）、
引数を依存列に束縛した文脈（`bindParams Γ as`）で、束縛した変数の列（`boundVars`）が欄の型に型引数を代入した型の列を
満たすことを照らす（`valsTys`）。写しは、引数の写しの値の項を欄に並べた構成子の値の項である（`ReflectTermEnv.con?`）。

- 値の局所の変数: 検査が通った式の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す
  （`Check.checkExprAt_fieldValue_localsIn`。層を外した案内の検査の帰結を全ての案内に広げる `Check.checkExprAt_peel_induct`
  と、層を外した案内の局所の参照・構成子の呼出し・record・リストの検査の形を使う）。
- 値の条件: 欄の位置の値の条件（`Expr.FieldValueCases`）は、式が欄の位置の値を持ち、値の局所の変数が文脈を指せば、写しの
  guard が真の場合の値がその値の項の解釈であることを言う。篩の導入の層の値の条件（`hval`）はここから出る
  （`Expr.FieldValueCases.hval`）。値の局所の変数が文脈を指すことは、篩の導入の層の子の検査から出す
  （`Expr.reflectCases?_mathMeaning_of_peeled_locals`）。構成子の呼出しは、引数のこの条件から、この条件を得る
  （`Expr.FieldValueCases.conCall`）。
- 文脈の支持: 仮引数の型の列を足した文脈の支持（`CheckFormation.CtxSupport.bindParams`）。
- 検査の意味: 引数の観測の列が案内の型の列の意味を満たせば、構成子の値は検査の型の意味を満たす
  （`Check.checkExprAt_conCall_math`。欄の型の読みは、右辺が構成子のパイプと共に使う `Check.conValsTys_math` に
  置く）。`valsTys` の読み（`CheckArguments.valsTys_vars_math`）を、束縛の環境
  （`ObservationEnvModel.MathCtxSubst.bindParams`）で読み、`substTy` を `Ty.subst` に移し（`CheckFormation.substTy_eq`）、
  依存列の深さのずれを外し（`subst_shiftTs_eq_shiftV`・`MathMeaning.unshiftV`）、型引数の二段の代入を合成する
  （`Ty.subst_subst_typeArgs_of_support`。欄の型の支持から、効果の行を問わずに合成する）。
- 効果の行を問わない合成: 行の変数を自身へ写す有限の行の像の列（`Eff.idRows`）を置いても型引数の代入は変わらない
  （`Ty.subst_idRows`）。原子の有限の列に支持を持つ型の行の変数には上限があるので、行の上限を持つ型の合成
  （`Ty.subst_substAt`）に帰着して、二段の代入を合成する（`Ty.subst_subst_typeArgs_of_support`）。
- 腕: 構成子の呼出しの言明（`Expr.MathMeaningAtIn.conCall`）。 -/
namespace Benitoite.Release.Refinement

/-! ## 効果の行を恒等に写す代入 -/

/-- 行の像の列が、各位置 `i` で行の変数 `ρ_i` だけを持つ効果である（行の変数を自身へ写す）。 -/
def Eff.IdRows (rows : List Eff) : Prop :=
  ∀ i e, rows[i]? = some e → e = EffR.mk (fun x => decide (x = .rho i)) []

/-- 長さ `n` の、行の変数を自身へ写す行の像の列。 -/
def Eff.idRows (n : Nat) : List Eff :=
  (List.range n).map fun i => EffR.mk (fun x => decide (x = .rho i)) []

theorem Eff.idRows_idRows (n : Nat) : Eff.IdRows (Eff.idRows n) := by
  intro i e h
  simp only [Eff.idRows, List.getElem?_map] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, hj'⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_range] at hj'
  subst hj'
  rfl

theorem Eff.IdRows.map_shift {rows : List Eff} (h : Eff.IdRows rows) (f : Eff → Eff)
    (hf : ∀ g, f (EffR.mk g []) = EffR.mk g []) : Eff.IdRows (rows.map f) := by
  intro i e he
  rw [List.getElem?_map] at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  rw [h i e' he', hf]

theorem substAtoms_idRows {rows : List Eff} (h : Eff.IdRows rows) (a : Atom → Bool) :
    substAtoms rows a = substAtoms [] a := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [substAtoms, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.length_nil,
    Nat.not_lt_zero, false_and, exists_false, or_false]
  constructor
  · rintro (hk | ⟨i, hi, hai, hx⟩)
    · cases x with
      | name l r => exact hk
      | rho j =>
        simp only at hk ⊢
        split at hk
        · cases hk
        · simpa using hk
    · rw [List.getElem?_eq_getElem hi, h i _ (List.getElem?_eq_getElem hi)] at hx
      simp only [Eff.test, Eff.atoms, decide_eq_true_eq] at hx
      subst hx
      simpa using hai
  · intro hk
    cases x with
    | name l r => exact Or.inl hk
    | rho j =>
      simp only [↓reduceIte] at hk
      by_cases hj : j < rows.length
      · refine Or.inr ⟨j, hj, hk, ?_⟩
        rw [List.getElem?_eq_getElem hj, h j _ (List.getElem?_eq_getElem hj)]
        simp [Eff.test, Eff.atoms]
      · exact Or.inl (by simpa [hj] using hk)

theorem rowFails_idRows {rows : List Eff} (h : Eff.IdRows rows) (a : Atom → Bool) :
    rowFails rows a = rowFails [] a := by
  simp only [rowFails, List.length_nil, List.range_zero, List.filter_nil, List.flatMap_nil]
  rw [List.flatMap_eq_nil_iff]
  intro i hi
  have hi' : i < rows.length := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [List.getElem?_eq_getElem hi', h i _ (List.getElem?_eq_getElem hi')]
  rfl

theorem SubstEnv.up_rows_nil (θ : SubstEnv) :
    ({ θ with rows := [] } : SubstEnv).up = { θ.up with rows := [] } := rfl

mutual
  /-- 行の像の列が行の変数を自身へ写すなら、生の代入は行の像の列を空にした代入と同じである。 -/
  theorem Ty.rawBind_idRows (a : Ty) {θ : SubstEnv} (h : Eff.IdRows θ.rows) :
      a.rawBind θ = a.rawBind { θ with rows := [] } := by
    cases a <;> simp only [Ty.rawBind, Ty.rawBind_idRows _ h, Tel.rawBind_idRows _ h,
      rawBindTys_idRows _ h, Eff.rawBind_idRows _ h]
  theorem Tel.rawBind_idRows (t : Tel) {θ : SubstEnv} (h : Eff.IdRows θ.rows) :
      Tel.rawBind θ t = Tel.rawBind { θ with rows := [] } t := by
    cases t with
    | done r e => simp only [Tel.rawBind, Ty.rawBind_idRows r h, Eff.rawBind_idRows e h]
    | param n a t =>
      have hu : Eff.IdRows θ.up.rows := by
        rw [SubstEnv.up_rows]
        exact h.map_shift _ fun g => by simp [Eff.shiftV, shiftVTys]
      simp only [Tel.rawBind, Ty.rawBind_idRows a h, Tel.rawBind_idRows t hu, SubstEnv.up_rows_nil]
  theorem rawBindTys_idRows (as : List Ty) {θ : SubstEnv} (h : Eff.IdRows θ.rows) :
      rawBindTys θ as = rawBindTys { θ with rows := [] } as := by
    cases as with
    | nil => rfl
    | cons a as => simp only [rawBindTys, Ty.rawBind_idRows a h, rawBindTys_idRows as h]
  theorem Eff.rawBind_idRows (e : Eff) {θ : SubstEnv} (h : Eff.IdRows θ.rows) :
      Eff.rawBind θ e = Eff.rawBind { θ with rows := [] } e := by
    cases e with
    | mk a fs =>
      simp only [Eff.rawBind, rawBindTys_idRows fs h, substAtoms_idRows h, rowFails_idRows h]
end

/-- 型引数の代入は、行の像の列を行の変数を自身へ写す列にしても変わらない。 -/
theorem Ty.subst_idRows (a : Ty) (ts : List Ty) (n : Nat) : a.subst ts (Eff.idRows n) = a.subst ts [] := by
  have h : Eff.IdRows (typeEnvAt 0 ts (Eff.idRows n)).rows :=
    (Eff.idRows_idRows n).map_shift _ fun g => by simp [shiftRowsTypes, shiftTypesList]
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  rw [Ty.rawBind_idRows a h]
  rfl

/-- 行の変数を自身へ写す効果に型引数を代入しても、同じ効果である。 -/
theorem Eff.substAt_idRows (ts : List Ty) (n : Nat) :
    (Eff.idRows n).map (Eff.substAt 0 ts []) = Eff.idRows n := by
  simp only [Eff.idRows, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Eff.substAt, substRowAt, Eff.bind, Eff.rawBind, Eff.norm, rawBindTys,
    List.nil_append, rowFails, typeEnvAt, List.map_nil, List.length_nil, List.range_zero, List.filter_nil,
    List.flatMap_nil, Ty.normTys]
  congr 1
  · funext x
    cases x with
    | name l r =>
      cases r <;> simp [substAtoms, instAtoms]
    | rho j => simp [substAtoms, instAtoms]

/-- 原子の有限の列に収まる型の効果の行の変数は、ある上限より小さい。 -/
theorem Atom.rowBound (L : List Atom) : ∃ N, ∀ x ∈ L, rowCondition (· < N) x := by
  induction L with
  | nil => exact ⟨0, fun x hx => by cases hx⟩
  | cons y L ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + (match y with | .rho i => i + 1 | .name _ _ => 0), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · cases x with
      | rho i => simp only [rowCondition]; omega
      | name _ _ => trivial
    · have h := hN x hx
      cases x with
      | rho i => simp only [rowCondition] at h ⊢; omega
      | name _ _ => trivial

/-- 型引数の二段の代入の合成（効果の行を問わない形）: 原子の有限の列に支持を持つ型では、二段の代入は、型引数に外の代入を
施した一段の代入である。効果の行の変数は、どちらの代入でも自身に写る（行の像の列が空）。行の変数を自身へ写す有限の列
（`Eff.idRows`）を行の像に置いても代入は変わらない（`Ty.subst_idRows`）ので、行の上限を持つ型の合成
（`Ty.subst_substAt`）に帰着する。 -/
theorem Ty.subst_subst_typeArgs_of_support {nt : Nat} {a : Ty} (hw : a.WF 0 nt 0) {as : List Ty}
    (hn : nt ≤ as.length) {L : List Atom} (hs : a.Support (· ∈ L)) (ts : List Ty) :
    (a.subst as []).subst ts [] = a.subst (as.map (·.subst ts [])) [] := by
  obtain ⟨N, hN⟩ := Atom.rowBound L
  have hr : a.RowsIn (· < (Eff.idRows N).length) := by
    rw [Ty.rowsIn_iff_support]
    refine Ty.support_mono a hs fun x hx => ?_
    simpa [Eff.idRows] using hN x hx
  have h := Ty.subst_substAt hw as (Eff.idRows N) hn hr 0 ts []
  rw [Ty.subst_idRows, Eff.substAt_idRows, Ty.subst_idRows] at h
  exact h

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 層を外した案内での検査の帰結は、全ての案内での検査の帰結である（篩の導入と包摂の層は、同じ式を子の案内で検査する。
`B_Sub` の層では式の検査は通らない）。 -/
theorem Check.checkExprAt_peel_induct {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {e : Expr} {P : Prop}
    (hnode : ∀ (g : Check.Guide) p path a ε, g.reflectPeel = g →
      Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → P) :
    (g : Check.Guide) → ∀ p path a ε, Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → P
  | g, p, path, a, ε, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, -⟩
    · exact hnode g p path a ε he hc
    · rw [hgeq] at hc
      obtain ⟨a', ε', hc'⟩ := Check.checkExprAt_peelStep hr' hc
      exact Check.checkExprAt_peel_induct hnode g' p path a' ε' hc'
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 層を外した案内で局所の参照を検査に通せば、局所は文脈の型を持つ位置を指す。 -/
theorem Check.checkExprAt_local_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {i : Nat} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true) : ∃ t, Γ[i]? = some (some t) := by
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only at hc
            split at hc
            · rename_i t ht
              exact ⟨t, ht⟩
            · simp at hc
          | _ :: _ => simp at hc)
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)

/-- 並べた検査が通れば、並べた各検査が通る。 -/
theorem Check.allChecks_mem : {bs : List Bool} → Check.allChecks bs = true → ∀ b ∈ bs, b = true
  | [], _, _, hb => by cases hb
  | b :: bs, h, b', hb => by
    simp only [Check.allChecks, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact Check.allChecks_mem h.2 b' hb

set_option hygiene false in
local macro "peeled_args_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [Check.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [g'] =>
            first
              | (exfalso
                 simp only [Check.Guide.reflectPeel] at hp
                 have h1 := Check.Guide.reflectPeel_sizeOf g'
                 rw [hp] at h1
                 simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
                 omega)
              | (simp only at hc
                 first
                   | exact ⟨g', hh.tys 0, Check.allChecks_mem hc _ (by simp)⟩
                   | (split at hc
                      · exact ⟨g', hh.tys 0, Check.allChecks_mem hc _ (by simp)⟩
                      · simp at hc))
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 層を外した案内で構成子の呼出しを検査に通せば、引数の列はある型の列で検査に通る。 -/
theorem Check.checkExprAt_conCall_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε g = true) :
    ∃ ga as, Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true := by
  peeled_args_tac

/-- 層を外した案内で record の構成を検査に通せば、引数の列はある型の列で検査に通る。 -/
theorem Check.checkExprAt_record_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε g = true) :
    ∃ ga as, Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true := by
  peeled_args_tac

/-- 層を外した案内でリストのリテラルを検査に通せば、要素の列はある型の列で検査に通る。 -/
theorem Check.checkExprAt_list_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty}
    {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε g = true) :
    ∃ ga as, Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es as ε ga = true := by
  peeled_args_tac

theorem Val.localsInList_iff {Γ : Ctx} : {vs : List Val} → (Val.LocalsInList Γ vs ↔ ∀ v ∈ vs, v.LocalsIn Γ)
  | [] => by simp [Val.LocalsInList]
  | v :: vs => by simp [Val.LocalsInList, Val.localsInList_iff]

theorem fieldAt_mem_values {α : Type} {i : Nat} :
    {js : List Nat} → {vs : List α} → {v : α} → fieldAt i js vs = some v → v ∈ vs
  | [], _, _, h => by simp [fieldAt] at h
  | _ :: _, [], _, h => by simp [fieldAt] at h
  | j :: js, w :: vs, v, h => by
    simp only [fieldAt] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (fieldAt_mem_values h)

mutual
  /-- 検査が通った式の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem Check.checkExprAt_fieldValue_localsIn {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
      {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (e : Expr) → (g : Check.Guide) → (p : Position) → (path : List Nat) → (a : Ty) → (ε : Eff) → (v : Val) →
      Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → e.fieldValueOf? = some v → v.LocalsIn Γ
    | e, g, p, path, a, ε, v, hc, hv => by
      cases e
      case «local» i =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        exact Check.checkExprAt_peel_induct (fun g _ _ _ _ hp hc => Check.checkExprAt_local_peeled_inv hp hc)
          g p path a ε hc
      case paren x =>
        simp only [Expr.fieldValueOf?] at hv
        exact Check.checkExprAt_peel_induct (fun g _ _ _ _ hp hc => by
          obtain ⟨_, ge, -, hce⟩ := Check.checkExprAt_paren_peeled_inv hp hc
          exact Check.checkExprAt_fieldValue_localsIn x ge _ _ _ _ v hce hv) g p path a ε hc
      case conCall c us args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact Check.checkExprAt_peel_induct (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := Check.checkExprAt_conCall_peeled_args hp hc
          exact Check.checkTypesAt_fieldValues_localsIn args ga _ as _ vs hty hvs) g p path a ε hc
      case record c us positions args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact Check.checkExprAt_peel_induct (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := Check.checkExprAt_record_peeled_args hp hc
          have hl := Val.localsInList_iff.mp (Check.checkTypesAt_fieldValues_localsIn args ga _ as _ vs hty hvs)
          show Val.LocalsInList Γ _
          refine Val.localsInList_iff.mpr fun w hw => ?_
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
          cases hf : fieldAt j positions vs with
          | none => simp [Val.LocalsIn]
          | some w' => simpa using hl w' (fieldAt_mem_values hf)) g p path a ε hc
      case list t es =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact Check.checkExprAt_peel_induct (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := Check.checkExprAt_list_peeled_args hp hc
          exact Check.checkTypesAt_elementValues_localsIn es ga _ as _ vs hty hvs) g p path a ε hc
      all_goals first
        | (simp [Expr.fieldValueOf?] at hv; done)
        | (simp only [Expr.fieldValueOf?, Option.some.injEq] at hv; subst hv; simp [Val.LocalsIn, Val.LocalsInList])

  /-- 型の列で検査が通った式の列の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem Check.checkTypesAt_fieldValues_localsIn {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
      {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (es : Exprs) → (g : Check.Guide) → (path : List Nat) → (as : List Ty) → (ε : Eff) → (vs : List Val) →
      Check.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true → es.fieldValues? = some vs → Val.LocalsInList Γ vs
    | .nil, _, _, _, _, vs, _, hvs => by
      simp only [Exprs.fieldValues?, Option.some.injEq] at hvs
      subst hvs
      trivial
    | .cons e rest, g, path, as, ε, vs, hc, hvs => by
      obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := Check.checkTypesAt_cons hc
      simp only [Exprs.fieldValues?] at hvs
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
      obtain ⟨vs', hvs', hvs⟩ := Option.bind_eq_some_iff.mp hvs
      simp only [pure, Option.some.injEq] at hvs
      subst hvs
      exact ⟨Check.checkExprAt_fieldValue_localsIn e ge _ _ a ε v hce hv,
        Check.checkTypesAt_fieldValues_localsIn rest gs _ as' ε vs' hcs hvs'⟩

  /-- 型の列で検査が通ったリストの要素の列の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem Check.checkTypesAt_elementValues_localsIn {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
      {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (es : Exprs) → (g : Check.Guide) → (path : List Nat) → (as : List Ty) → (ε : Eff) → (vs : List Val) →
      Check.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true → es.elementValues? = some vs → Val.LocalsInList Γ vs
    | .nil, _, _, _, _, vs, _, hvs => by
      simp only [Exprs.elementValues?, Option.some.injEq] at hvs
      subst hvs
      trivial
    | .cons e rest, g, path, as, ε, vs, hc, hvs => by
      obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := Check.checkTypesAt_cons hc
      simp only [Exprs.elementValues?] at hvs
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
      obtain ⟨vs', hvs', hvs⟩ := Option.bind_eq_some_iff.mp hvs
      simp only [pure, Option.some.injEq] at hvs
      subst hvs
      exact ⟨Check.checkExprAt_fieldValue_localsIn e ge _ _ a ε v hce (Expr.fieldValueOf_of_valueOf hv),
        Check.checkTypesAt_elementValues_localsIn rest gs _ as' ε vs' hcs hvs'⟩
end

private theorem guideSupport_single_cons {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- `Expr.reflectCases?_mathMeaning_of_peeled` の、値の条件に「値の局所の変数は文脈の型を持つ位置を指す」
（`v.LocalsIn Γ`）を前提に置ける版。篩の導入の層の子の検査から、値の局所の変数が文脈を指すことを出す
（`Check.checkExprAt_fieldValue_localsIn`）。 -/
theorem Expr.reflectCases?_mathMeaning_of_peeled_locals {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.LocalsIn Γ → v.toTerm? = some t →
      e.reflectCases? B E path g = some o → ∀ c ∈ o.cases, c.1.interpret ι η = true →
        c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : e.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      obtain ⟨hh, hg'⟩ := guideSupport_single_cons hg
      rcases hr' with rfl | rfl | rfl
      · have hc0 := hc
        rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Expr.reflectCases?_mathMeaning_of_peeled_locals hr hD hη hΦ hread hval hnode g' (h.ty 0) ε o
              (hh.ty 0) hg' hc.2.1 ho' hObs (by rwa [Expr.reflectCoveredWith_refine] at hcvr)
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            have hv' := hval v t _ o hv
              (Check.checkExprAt_fieldValue_localsIn e g' _ _ _ _ v hc.2.1 (Expr.fieldValueOf_of_valueOf hv)) ht ho
            refine ⟨ih.1, ih.2.1, fun c hc' hgc => ?_⟩
            rw [hv' c hc' hgc]
            refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
            rw [← hv' c hc' hgc]
            exact ih.2.2 c hc' hgc
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact (Expr.reflectCases?_mathMeaning_of_peeled_locals hr hD hη hΦ hread hval hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_sub] at hcvr)).mono htr
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 欄の位置の値の条件: 式が欄の位置の値（`Expr.fieldValueOf?`）`v` を持ち、`v` の局所の変数が文脈 `Γ` の型を持つ位置を
指せば（`v.LocalsIn Γ`）、写しの場合のうち guard が真の場合の値は、その値の項の解釈である。局所の変数の値は文脈の型を
持つ位置でだけ局所の環境と結び付く（`ReflectTermEnv.MathLocals`）ので、`v.LocalsIn Γ` を前提に置く。篩の導入の層
（`E_Refine`）の値の条件（`Expr.reflectCases?_mathMeaning_of_peeled_locals` の `hval`）は、この条件から出る
（`Expr.FieldValueCases.hval`）。構成子の呼出しは、引数のこの条件から、この条件を得る（`Expr.FieldValueCases.conCall`）。 -/
def Expr.FieldValueCases (ι : SymbolModel) (η ηΓ : ObservationEnvModel) (B : ReflectBodyEnv) (E : ReflectTermEnv)
    (path : List Pred) (Γ : Ctx) (e : Expr) : Prop :=
  ∀ v t g o, e.fieldValueOf? = some v → v.LocalsIn Γ → v.toTerm? = some t → e.reflectCases? B E path g = some o →
    ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ

/-- 欄の位置の値の条件から、篩の導入の層の値の条件を得る（式の値は欄の位置の値でもある）。 -/
theorem Expr.FieldValueCases.hval {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {Γ : Ctx} {e : Expr}
    {η ηΓ : ObservationEnvModel} (h : Expr.FieldValueCases ι η ηΓ B E path Γ e) :
    ∀ v t g o, e.valueOf? = some v → v.LocalsIn Γ → v.toTerm? = some t → e.reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ :=
  fun v t g o hv hl ht ho => h v t g o (Expr.fieldValueOf_of_valueOf hv) hl ht ho

/-- 計画の無い写しの列（値の引数を飛ばさない）で、各要素が欄の位置の値の条件を満たし、列が欄の位置の値の列を持てば、
写しの結果の各要素の guard が真の場合の値は、値の項の解釈である。 -/
theorem Exprs.reflectCasesList?_fieldValues {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {Γ : Ctx}
    {η ηΓ : ObservationEnvModel} :
    (es : Exprs) → (∀ e ∈ es.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e) →
    ∀ (vs : List Val) (g : Check.Guide) (os : List ReflectSlotOut), es.fieldValues? = some vs →
    Val.LocalsInList Γ vs →
    es.reflectCasesList? B E path false [] g = some os →
    ListForall₂ (fun (o : ReflectSlotOut) (v : Val) => ∀ c ∈ o.cases, c.1.interpret ι η = true →
      c.2.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ)) os vs
  | .nil, _, vs, g, os, hv, _, h => by
    simp only [Exprs.fieldValues?, Option.some.injEq] at hv
    subst hv
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, hall, vs, g, os, hv, hlv, h => by
    simp only [Exprs.fieldValues?] at hv
    obtain ⟨v, hev, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨vs', hvs, hv⟩ := Option.bind_eq_some_iff.mp hv
    simp only [pure, Option.some.injEq] at hv
    subst hv
    unfold Exprs.reflectCasesList? at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ReflectArgPlan.headOf, List.tail_nil] at h
    obtain ⟨gs, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .cons ?_ (Exprs.reflectCasesList?_fieldValues rest
      (fun e' he' => hall e' (by simp [Exprs.reflectList, he'])) vs' _ os' hvs hlv.2 hos)
    intro c hc hcg
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hev)
    rw [ht, Option.bind_some]
    exact hall e (by simp [Exprs.reflectList]) v t _ o hev hlv.1 ht ho c hc hcg

/-- 直積の組の guard が真なら、組の各値は、対応する子の列の guard が真の場合の値である。 -/
theorem reflectProduct_mem_cases :
    (css : List (List ReflectSlotCase)) → ∀ x ∈ reflectProduct css, x.1.interpret ι η = true →
      ListForall₂ (fun (v : ReflectValue) (cs : List ReflectSlotCase) => ∃ c ∈ cs, c.1.interpret ι η = true ∧ c.2 = v)
        x.2 css
  | [], x, hx, _ => by
    simp only [reflectProduct, List.mem_singleton] at hx
    subst hx
    exact .nil
  | cs :: rest, x, hx, hxg => by
    simp only [reflectProduct] at hx
    obtain ⟨⟨g, t, a⟩, hcm, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨g', xs⟩, hr', rfl⟩ := List.mem_map.mp hx
    have hgg := reflectAnd_interpret hxg
    exact .cons ⟨(g, t, a), hcm, hgg.1, rfl⟩ (reflectProduct_mem_cases rest (g', xs) hr' hgg.2)

/-- 写しの値の列の各値の解釈が、欄の位置の値の列の各値の項の解釈と一致すれば、項の列の解釈も一致する。 -/
theorem interpretSlots_fst_eq_toTerm {ηΓ : ObservationEnvModel} :
    {xs : List ReflectValue} → {css : List (List ReflectSlotCase)} → {os : List ReflectSlotOut} → {vs : List Val} →
    ListForall₂ (fun (v : ReflectValue) (cs : List ReflectSlotCase) => ∃ c ∈ cs, c.1.interpret ι η = true ∧ c.2 = v)
      xs css →
    css = os.map (·.cases) →
    ListForall₂ (fun (o : ReflectSlotOut) (v : Val) => ∀ c ∈ o.cases, c.1.interpret ι η = true →
      c.2.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ)) os vs →
    interpretSlots ι η (xs.map Prod.fst) = interpretSlots ι ηΓ (Val.toTermSlots vs)
  | [], [], [], [], .nil, _, .nil => rfl
  | x :: xs, cs :: css, o :: os, v :: vs, .cons ⟨c, hc, hcg, hcx⟩ hx, hcss, .cons hov hos => by
    simp only [List.map_cons, List.cons.injEq] at hcss
    obtain ⟨rfl, hcss⟩ := hcss
    rw [interpretSlots_eq_map_bind, interpretSlots_eq_map_bind] at *
    have ih := interpretSlots_fst_eq_toTerm hx hcss hos
    rw [interpretSlots_eq_map_bind, interpretSlots_eq_map_bind] at ih
    simp only [List.map_cons, Val.toTermSlots, List.cons.injEq]
    refine ⟨?_, by simpa using ih⟩
    rw [← hcx]
    exact hov c hc hcg
  | [], _ :: _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, h, _, _ => by cases h
  | [], [], _ :: _, _, _, hcss, _ => by simp at hcss
  | [], [], [], _ :: _, _, _, h => by cases h
  | _ :: _, _ :: _, [], _, _, hcss, _ => by simp at hcss
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by cases h

/-- 構成子の呼出しの欄の位置の値の条件: 引数の各式が欄の位置の値の条件を満たせば、構成子の呼出しも満たす。写しの値は
引数の場合の値を欄に並べた構成子の値の項であり（真偽値の型でないので場合は分かれない）、値の項は引数の値の項を欄に
並べた構成子の値の項である。 -/
theorem Expr.FieldValueCases.conCall {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {η ηΓ : ObservationEnvModel} {c : ConName} {us : List Ty} {args : Exprs}
    (hargs : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e) :
    Expr.FieldValueCases ι η ηΓ B E path Γ (.conCall c us args) := by
  intro v t g o hv hlv ht ho k hk hkg
  simp only [Expr.fieldValueOf?] at hv
  obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
  simp only [Val.LocalsIn] at hlv
  simp only [Val.toTerm?, Option.some.injEq] at ht
  subst ht
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, -, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hlist := Exprs.reflectCasesList?_fieldValues args hargs vs _ os hvs hlv hos
  unfold reflectCombine reflectCombineProd at hcs
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp hcs
  obtain ⟨l, hl, hkl⟩ := List.mem_flatten.mp hk
  obtain ⟨⟨gp, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hnb := ReflectTermEnv.con?_snd_ne_boolean hw
  have hfst := ReflectTermEnv.con?_fst hw
  obtain ⟨w1, w2⟩ := w
  simp only at hfst hnb
  subst hfst
  have hk' : k = (gp, some (Term.dataValue c (xs.map Prod.fst)), w2) := by
    simpa [reflectTermCases, hnb] using hkl
  subst hk'
  have hpx := reflectProduct_mem_cases _ (gp, xs) hx hkg
  simp only [Option.bind_some, Term.interpret]
  rw [interpretSlots_fst_eq_toTerm hpx rfl hlist]

/-- 仮引数の型の列を足した文脈の支持。 -/
theorem CheckFormation.CtxSupport.bindParams {s : List Atom} {Γ : Ctx} {ps : List Ty}
    (hΓ : CheckFormation.CtxSupport s Γ) (hps : ∀ a ∈ ps, a.Support (· ∈ s)) :
    CheckFormation.CtxSupport s (bindParams Γ ps) := by
  intro i b hb
  unfold Benitoite.Release.Refinement.bindParams at hb
  by_cases hi : i < ps.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_reverse hi] at hb
    cases hp : ps[ps.length - 1 - i]? with
    | none => simp [hp] at hb
    | some a =>
      simp only [hp, Option.map_some, Option.some.injEq] at hb
      subst hb
      exact (Ty.support_shiftV_iff _ _ _ _).mpr (hps a (List.mem_of_getElem? hp))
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
        exact (Ty.support_shiftV_iff _ _ _ _).mpr (hΓ _ a' hg)

/-- 型の列の意味の、要素ごとの読み替え。 -/
theorem MathMeanings.map_imp {cons : ConName → Option ConDecl} {ι : SymbolModel} {η η' : ObservationEnvModel}
    {f g : Ty → Ty} :
    (as : List Ty) → {os : List (Option Observation)} → MathMeanings cons ι η (as.map f) os →
    (∀ a ∈ as, ∀ o, MathMeaning cons ι η (f a) o → MathMeaning cons ι η' (g a) o) →
    MathMeanings cons ι η' (as.map g) os
  | [], _, h, _ => by cases h; exact .nil
  | a :: as, _, h, himp => by
    cases h with
    | cons h1 hs =>
      exact .cons (himp a (by simp) _ h1) (MathMeanings.map_imp as hs (fun b hb => himp b (by simp [hb])))

/-- 構成子の値の検査の読み: 引数の型の列 `tys` を依存列に束縛した文脈で、束縛した変数の列（`boundVars`）が欄の型に型引数を
代入した型の列を満たせば（`valsTys`）、型の列の意味を満たす観測の列を欄に並べた構成子の値は、検査の型の意味を満たす。
構成子の呼出しと、右辺が構成子のパイプの検査に共通の部分である。 -/
theorem Check.conValsTys_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {c : ConName} {us : List Ty}
    {a : Ty} {hh : Check.Hints} {cd : ConDecl} {tys : List Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core) (hcd : q.D.cons c = some cd)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (htys : Ty.SupportList (· ∈ q.formation.atoms) tys)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (heqa : CheckCompare.rawTyEq q.formation.atoms (.data cd.data us) a = true) (hn : us.length = cd.ntys)
    (hwf : cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0) = true)
    (hvt : Check.valsTys q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path (boundVars tys.length)
      (cd.args.map (CheckFormation.substTy q.formation (shiftTs tys.length us) [])) hh 0 = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
      MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) (interpretSlots ι' η' xs) →
      MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  intro ι' η' xs hms
  have hdat : a = .data cd.data us :=
    ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp heqa).symm
  have hfsup := hsound.fields c cd hcd
  have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
    intro f hf
    have h1 := List.all_eq_true.mp hwf f hf
    exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
  have htys' : ∀ b ∈ tys, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp htys
  have hl : (interpretSlots ι' η' xs).length = tys.length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys'
  have hsh : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs tys.length us) := Check.types_support_shift hus _
  have hfs : ∀ f ∈ cd.args.map (CheckFormation.substTy q.formation (shiftTs tys.length us) []),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  unfold Check.valsTys boundVars at hvt
  have hm := CheckArguments.valsTys_vars_math (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range tys.length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  have hbv : (List.range tys.length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hbv, List.map_map] at hm
  have hm2 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
      (interpretSlots ι' η' xs) := by
    refine MathMeanings.map_imp cd.args hm (fun f hf o hmo => ?_)
    have hfS := Ty.SupportList.iff.mp hfsup f hf
    simp only [Function.comp] at hmo
    rw [CheckFormation.substTy_eq hfS hsh (by simp), subst_shiftTs_eq_shiftV (hw f hf),
      Ty.subst_shiftV_closed hη.1, ← hl] at hmo
    have hmo' := hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl
    rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
  rw [hdat, Ty.subst_data_map]
  exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm2

/-- 構成子の呼出しの規則（`E_ConCall`。層を外した案内）の検査の成功: 引数の列は案内の型の列で検査され、引数の観測の列が
その型の列の意味を満たせば、構成子の値は、型引数を代入した検査の型の意味を満たす。欄の型は、入力の形成の支持
（`hsound`）を前提に置く。 -/
theorem Check.checkExprAt_conCall_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε (.node .E_ConCall hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt⟩ := hc
    exact ⟨hty, Check.conValsTys_math hr hD hcons hsound hcd hctx hhs (hhs.tys 0) hus ha heqa hn hwf hvt
      hη hΦ⟩
  · simp at hc

/-- 要素ごとの式の言明の結果の列（`Exprs.reflectCasesList?_types_mathMeaning`）を、場合の列と意味の列の組の形にする。 -/
theorem ListForall₂.casesMeaning_map {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η ηΓ : ObservationEnvModel} {Q : CallCond} :
    {os : List ReflectSlotOut} → {as : List Ty} →
    ListForall₂ (fun (o : ReflectSlotOut) (a : Ty) =>
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) os as →
    ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) (os.map (·.cases))
      (as.map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (ListForall₂.casesMeaning_map hs)

/-- 写しの値の項の列の解釈。 -/
theorem interpretSlots_map_fst (ι : SymbolModel) (η : ObservationEnvModel) :
    (xs : List ReflectValue) →
    interpretSlots ι η (xs.map Prod.fst) = xs.map fun x => x.1.bind (Term.interpret ι η)
  | [] => rfl
  | ⟨none, _⟩ :: xs => by simp [interpretSlots, interpretSlots_map_fst ι η xs]
  | ⟨some t, _⟩ :: xs => by simp [interpretSlots, interpretSlots_map_fst ι η xs]

/-- 写しの値の列の解釈が、型の列の意味を要素ごとに満たせば、型の列の意味を満たす。 -/
theorem MathMeanings.of_forall₂ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η ηΓ : ObservationEnvModel} :
    {xs : List ReflectValue} → {as : List Ty} →
    ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η))) xs
      (as.map fun a => MathMeaning cons ι ηΓ (a.subst ts [])) →
    MathMeanings cons ι ηΓ (as.map (·.subst ts [])) (xs.map fun x => x.1.bind (Term.interpret ι η))
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, .cons h hs => .cons h (MathMeanings.of_forall₂ hs)

set_option maxHeartbeats 4000000 in
/-- 構成子の呼出し（`Some(f(x))` の形。`E_ConCall`）: 引数の式の言明から、構成子の呼出しの式の言明を得る。写しの値は
引数の写しの値の項を欄に並べた構成子の値の項であり、その解釈は、引数の観測が案内の型の列の意味を満たすことから、
検査の型の意味を満たす（`Check.checkExprAt_conCall_math`）。式が値を持つとき（全ての引数が欄の位置の値）の篩の導入の
層は、引数の欄の位置の値の条件（`hvals`）から得る値の条件で扱う（`Expr.FieldValueCases.conCall`）。 -/
theorem Expr.MathMeaningAtIn.conCall {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {args : Exprs} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.conCall c us args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hvals : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.conCall c us args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_locals hr hD hη hΦ (Expr.reflectReadsPeeled_conCall B c us args)
    (Expr.FieldValueCases.conCall hvals).hval ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ := Check.checkExprAt_conCall_math hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

end

end Benitoite.Release.Refinement.Surface
