import Benitoite.Release.Refinement.MathReadingOperators

/-!
# 値の引数の写しの解釈

呼出しの引数の位置の値（`Expr.argValueOf?`）と、構成子の欄の位置の値（`Expr.fieldValueOf?`）は、型付けでは束縛せずに
依存列に当てる（`Tel.argumentsEnv v` は値の項 `Val.toTerm?` を一つ目の仮引数の位置に置く）。一方で写しは、同じ式を
`Expr.reflectValue?` で項へ写す。この節は、二つの解釈が一致することを示す（`Expr.reflectValue?_fieldValue_interpret`）:
写しの値の項を局所の環境 `η` で解釈した値は、値の項を文脈の環境 `ηΓ` で解釈した値である。局所の参照は局所の列の対応
（`ReflectTermEnv.MathLocals`）で読み、値の中の局所の変数は文脈の型を持つ位置を指すとする（`Val.LocalsIn`）。

式の形は、局所の参照・定数の葉・引数の無い構成子・構成子の呼出し・record の構成（書いた順の値を宣言の順に並べる
`reflectArgsInOrder` と `recordFields` の対応）・リストのリテラルと、それらを括弧で包んだ式の全てである。組込みに限らず、
関数と構成子の呼出しの値の引数にも使う。

後半は、値の引数の呼出しの腕が使う補題である。欄の位置の値は値の項を持つ（`Expr.fieldValueOf_toTerm_isSome`）。写しの
値の型が真偽値なら、写しの値の項の解釈は真偽値である（`Expr.reflectValue?_fieldValue_boolean`）。依存列の深さ 0 の実引数の
検査（`E_CallDirectValues` の検査）が通れば、局所の変数か定数の値の項の解釈は案内の型の意味を満たし
（`CheckArguments.arg_value0_math`）、値の中の局所の変数は文脈の型を持つ位置を指す（`CheckArguments.arg_localsIn0`）。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 値の中の局所の変数が、全て文脈の型を持つ位置を指す。 -/
  def Val.LocalsIn (Γ : Ctx) : Val → Prop
    | .var i => ∃ a, Γ[i]? = some (some a)
    | .con _ _ vs => Val.LocalsInList Γ vs
    | .list vs => Val.LocalsInList Γ vs
    | _ => True
  def Val.LocalsInList (Γ : Ctx) : List Val → Prop
    | [] => True
    | v :: vs => v.LocalsIn Γ ∧ Val.LocalsInList Γ vs
end

namespace Surface

/-- 二つの列の要素ごとの関係。 -/
inductive ValueListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ValueListRel R [] []
  | cons {x y xs ys} : R x y → ValueListRel R xs ys → ValueListRel R (x :: xs) (y :: ys)

/-- 欄の列の解釈は、欄ごとの解釈の列である。 -/
theorem interpretSlots_eq_map_bind (ι : SymbolModel) (η : ObservationEnvModel) :
    (xs : List (Option Term)) → interpretSlots ι η xs = xs.map (·.bind (Term.interpret ι η))
  | [] => rfl
  | x :: xs => by rw [interpretSlots_cons, interpretSlots_eq_map_bind ι η xs, List.map_cons]

/-- 引数の位置の値は、欄の位置の値でもある（構成子の呼出しと record の構成は引数の位置の値でない）。 -/
theorem Expr.fieldValueOf_eq_of_argValueOf : (e : Expr) → {v : Val} → e.argValueOf? = some v → e.fieldValueOf? = some v
  | e, v, h => by
    cases e
    case paren e =>
      simp only [Expr.argValueOf?] at h
      simp only [Expr.fieldValueOf?]
      exact Expr.fieldValueOf_eq_of_argValueOf e h
    case list a es =>
      simp only [Expr.argValueOf?] at h
      exact h
    all_goals first
      | (simp [Expr.argValueOf?] at h; done)
      | (simp only [Expr.argValueOf?] at h; exact Expr.fieldValueOf_of_valueOf h)

/-- 構成子の写しの値の項は、欄の値の項を並べた構成子の値の項である。 -/
theorem ReflectTermEnv.con?_fst {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {xs : List ReflectValue}
    {x : ReflectValue} (h : E.con? c ts xs = some x) : x.1 = some (.dataValue c (xs.map Prod.fst)) := by
  unfold ReflectTermEnv.con? at h
  obtain ⟨⟨d, n, fields⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · obtain ⟨want, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; rfl
    · cases h
  · cases h

/-- 書いた順の位置の列で最初に `j` を指す値は、`fieldAt` の値である（要素ごとの関係を保つ）。 -/
theorem fieldAt_of_idxOf {α β : Type} {P : α → β → Prop} :
    ∀ {positions : List Nat} {xs : List α} {vs : List β}, ValueListRel P xs vs → ∀ {j : Nat} {x : α},
      (positions.idxOf? j).bind (xs[·]?) = some x → ∃ v, fieldAt j positions vs = some v ∧ P x v
  | [], _, _, _, j, x, h => by simp at h
  | p :: ps, xs, vs, hF, j, x, h => by
    cases hF with
    | nil => simp at h
    | cons hxv hF' =>
      by_cases hpj : p = j
      · subst hpj
        simp [List.idxOf?, List.findIdx?_cons] at h
        subst h
        exact ⟨_, by simp [fieldAt], hxv⟩
      · simp [List.idxOf?, List.findIdx?_cons, hpj] at h
        obtain ⟨v, hv, hP⟩ := fieldAt_of_idxOf (positions := ps) hF' (j := j) (x := x) (by simpa [List.idxOf?, Option.bind_map, Function.comp_def] using h)
        exact ⟨v, by simp [fieldAt, Ne.symm hpj, hv], hP⟩

/-- 全ての位置で値を持つ `mapM` の列は、既定の値で埋めた列と要素ごとに関係する。 -/
theorem mapM_valueListRel_getD {α β : Type} {P : α → β → Prop} {f : Nat → Option α} {g : Nat → Option β} (fb : β) :
    ∀ (L : List Nat) {ys : List α}, L.mapM f = some ys → (∀ j ∈ L, ∀ x, f j = some x → ∃ v, g j = some v ∧ P x v) →
      ValueListRel P ys (L.map fun j => (g j).getD fb)
  | [], ys, h, _ => by simp at h; subst h; exact .nil
  | j :: L, ys, h, hfg => by
    rw [List.mapM_cons] at h
    cases hx : f j <;> cases hxs : L.mapM f <;> simp [hx, hxs] at h
    rename_i x xs
    subst h
    obtain ⟨v, hv, hP⟩ := hfg j (by simp) x hx
    simp only [List.map_cons, hv, Option.getD_some]
    exact .cons hP (mapM_valueListRel_getD fb L hxs (fun j hj => hfg j (by simp [hj])))

/-- 写しの宣言の順の並べ替え（`reflectArgsInOrder`）は、型付けの宣言の順の並べ替え（`recordFields`）と要素ごとに関係する。 -/
theorem reflectArgsInOrder_valueListRel {α β : Type} {P : α → β → Prop} {n : Nat} {positions : List Nat}
    {xs : List α} {vs : List β} {ordered : List α} (fb : β) (h : reflectArgsInOrder n positions xs = some ordered)
    (hF : ValueListRel P xs vs) : ValueListRel P ordered (recordFields positions.length positions vs fb) := by
  unfold reflectArgsInOrder at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    unfold recordFields
    rw [hc.1]
    exact mapM_valueListRel_getD fb _ h (fun j _ x hx => fieldAt_of_idxOf hF hx)
  · cases h

/-- 要素ごとの解釈の一致から、欄の列の解釈の一致を得る。 -/
theorem slots_interpret_of_valueListRel {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx} :
    ∀ {xs : List ReflectValue} {vs : List Val},
      ValueListRel (fun x v => v.LocalsIn Γ → x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ))
        xs vs → Val.LocalsInList Γ vs →
      interpretSlots ι η (xs.map Prod.fst) = interpretSlots ι ηΓ (Val.toTermSlots vs)
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons h hF, hl => by
    simp only [Val.LocalsInList] at hl
    simp only [List.map_cons, Val.toTermSlots, interpretSlots_cons]
    rw [h hl.1, slots_interpret_of_valueListRel hF hl.2]

/-- 定数の葉の写しの値の解釈は、値の項の解釈である（環境によらない）。 -/
theorem Expr.reflectValue?_leafValue_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {E : ReflectTermEnv}
    {e : Expr} (he : e.reflectLeaf = true) {v : Val} {x : ReflectValue} (hv : e.fieldValueOf? = some v)
    (hx : e.reflectValue? E = some x) :
    x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ) := by
  obtain ⟨t, hx1, hvt, -, henv⟩ := Expr.reflectValue?_leaf_term he hx
  have hfv : e.fieldValueOf? = e.valueOf? := by
    cases e <;> first | (simp [Expr.reflectLeaf] at he; done) | rfl
  rw [hfv] at hv
  rw [hv, Option.bind_some] at hvt
  rw [hx1, hvt, Option.bind_some, Option.bind_some, henv ι η ηΓ]

mutual
  /-- 欄の位置の値の式（`Expr.fieldValueOf?`）の写しの値の解釈は、値の項（`Val.toTerm?`）を文脈の環境で解釈した値である。
  局所の参照は局所の列の対応で読み、値の中の局所の変数は文脈の型を持つ位置を指すとする。 -/
  theorem Expr.reflectValue?_fieldValue_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx}
      {E : ReflectTermEnv} (hL : E.MathLocals ι η ηΓ Γ) :
      (e : Expr) → {v : Val} → {x : ReflectValue} → e.fieldValueOf? = some v → e.reflectValue? E = some x →
        v.LocalsIn Γ → x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ)
    | e, v, x, hv, hx, hl => by
      cases e
      case paren e =>
        simp only [Expr.fieldValueOf?] at hv
        simp only [Expr.reflectValue?] at hx
        exact Expr.reflectValue?_fieldValue_interpret hL e hv hx hl
      case «local» i =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        obtain ⟨a, ha⟩ := hl
        obtain ⟨x', hx', -, hη⟩ := hL i a ha
        simp only [Expr.reflectValue?, hx', Option.bind_some] at hx
        split at hx
        · cases hx
          simp [Val.toTerm?, Term.interpret, hη]
        · cases hx
      case nullCon c ts =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        simp only [Expr.reflectValue?] at hx
        rw [ReflectTermEnv.con?_fst hx]
        simp [Val.toTerm?, Term.interpret, interpretSlots]
      case list a es =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        simp only [Expr.reflectValue?] at hx
        obtain ⟨xs, hxs, hx⟩ := Option.bind_eq_some_iff.mp hx
        split at hx
        · cases hx
          have h2 := Exprs.reflectValues?_elementValues_interpret hL es hvs hxs
          simp only [Val.LocalsIn] at hl
          simp only [Val.toTerm?, Option.bind_some, Term.interpret]
          rw [slots_interpret_of_valueListRel h2 hl]
        · cases hx
      case conCall c ts args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        simp only [Expr.reflectValue?] at hx
        obtain ⟨xs, hxs, hx⟩ := Option.bind_eq_some_iff.mp hx
        rw [ReflectTermEnv.con?_fst hx]
        have h2 := Exprs.reflectValues?_fieldValues_interpret hL args hvs hxs
        simp only [Val.LocalsIn] at hl
        simp only [Val.toTerm?, Option.bind_some, Term.interpret]
        rw [slots_interpret_of_valueListRel h2 hl]
      case record c ts positions args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        simp only [Expr.reflectValue?] at hx
        obtain ⟨xs, hxs, hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨⟨d, n, fields⟩, -, hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨ordered, hord, hx⟩ := Option.bind_eq_some_iff.mp hx
        rw [ReflectTermEnv.con?_fst hx]
        have h2 := reflectArgsInOrder_valueListRel (Val.const .unit) hord
          (Exprs.reflectValues?_fieldValues_interpret hL args hvs hxs)
        simp only [Val.LocalsIn] at hl
        simp only [Val.toTerm?, Option.bind_some, Term.interpret]
        rw [slots_interpret_of_valueListRel h2 hl]
      all_goals first
        | (simp [Expr.fieldValueOf?] at hv; done)
        | exact Expr.reflectValue?_leafValue_interpret rfl hv hx
  /-- 欄の位置の値の式の列の写しの値は、値の列と要素ごとに解釈が一致する（局所の変数の条件は要素ごとに置く）。 -/
  theorem Exprs.reflectValues?_fieldValues_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx}
      {E : ReflectTermEnv} (hL : E.MathLocals ι η ηΓ Γ) :
      (es : Exprs) → {vs : List Val} → {xs : List ReflectValue} → es.fieldValues? = some vs →
        es.reflectValues? E = some xs →
        ValueListRel (fun x v => v.LocalsIn Γ → x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ))
          xs vs
    | .nil, vs, xs, hv, hx => by
      simp only [Exprs.fieldValues?, Option.some.injEq] at hv
      simp only [Exprs.reflectValues?, Option.some.injEq] at hx
      subst hv; subst hx; exact .nil
    | .cons e es, vs, xs, hv, hx => by
      cases hv1 : e.fieldValueOf? <;> cases hws : es.fieldValues? <;> simp [Exprs.fieldValues?, hv1, hws] at hv
      rename_i v ws
      subst hv
      simp only [Exprs.reflectValues?] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact .cons (fun hl => Expr.reflectValue?_fieldValue_interpret hL e hv1 hy hl)
        (Exprs.reflectValues?_fieldValues_interpret hL es hws hys)
  /-- リストのリテラルの要素の値の式の列の写しの値は、値の列と要素ごとに解釈が一致する。 -/
  theorem Exprs.reflectValues?_elementValues_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx}
      {E : ReflectTermEnv} (hL : E.MathLocals ι η ηΓ Γ) :
      (es : Exprs) → {vs : List Val} → {xs : List ReflectValue} → es.elementValues? = some vs →
        es.reflectValues? E = some xs →
        ValueListRel (fun x v => v.LocalsIn Γ → x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ))
          xs vs
    | .nil, vs, xs, hv, hx => by
      simp only [Exprs.elementValues?, Option.some.injEq] at hv
      simp only [Exprs.reflectValues?, Option.some.injEq] at hx
      subst hv; subst hx; exact .nil
    | .cons e es, vs, xs, hv, hx => by
      cases hv1 : e.valueOf? <;> cases hws : es.elementValues? <;> simp [Exprs.elementValues?, hv1, hws] at hv
      rename_i v ws
      subst hv
      simp only [Exprs.reflectValues?] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact .cons (fun hl => Expr.reflectValue?_fieldValue_interpret hL e (Expr.fieldValueOf_of_valueOf hv1) hy hl)
        (Exprs.reflectValues?_elementValues_interpret hL es hws hys)
end

/-- 呼出しの引数の位置の値の式（`Expr.argValueOf?`）の写しの値の解釈は、値の項を文脈の環境で解釈した値である。 -/
theorem Expr.reflectValue?_argValue_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx}
    {E : ReflectTermEnv} (hL : E.MathLocals ι η ηΓ Γ) {e : Expr} {v : Val} {x : ReflectValue}
    (hv : e.argValueOf? = some v) (hx : e.reflectValue? E = some x) (hl : v.LocalsIn Γ) :
    x.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ) :=
  Expr.reflectValue?_fieldValue_interpret hL e (Expr.fieldValueOf_eq_of_argValueOf e hv) hx hl

/-- 構成子の写しの値の型は data の型であり、真偽値の型でない。 -/
theorem ReflectTermEnv.con?_snd_ne_boolean {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {xs : List ReflectValue}
    {x : ReflectValue} (h : E.con? c ts xs = some x) : x.2 ≠ ErasedTy.sort .boolean := by
  unfold ReflectTermEnv.con? at h
  obtain ⟨⟨d, n, fields⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · obtain ⟨want, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; simp
    · cases h
  · cases h

/-- 欄の位置の値は、値の項を持つ（定数の葉は不透明な定数にならない）。 -/
theorem Expr.fieldValueOf_toTerm_isSome : (e : Expr) → {v : Val} → e.fieldValueOf? = some v → v.toTerm?.isSome = true
  | e, v, h => by
    cases e
    case paren e =>
      simp only [Expr.fieldValueOf?] at h
      exact Expr.fieldValueOf_toTerm_isSome e h
    case literal l =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at h
      subst h
      cases l <;> rfl
    case list a es =>
      simp only [Expr.fieldValueOf?] at h
      obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    case conCall c ts args =>
      simp only [Expr.fieldValueOf?] at h
      obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    case record c ts positions args =>
      simp only [Expr.fieldValueOf?] at h
      obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    all_goals first
      | (simp [Expr.fieldValueOf?] at h; done)
      | (simp only [Expr.fieldValueOf?, Option.some.injEq] at h; subst h; rfl)

/-- 欄の位置の値の式の写しの値の型が真偽値なら、写しの値の項の解釈は真偽値の観測である（局所の参照は文脈の型の意味から、
定数の葉は真偽値の定数から。構成子とリストの値の型は真偽値でない）。 -/
theorem Expr.reflectValue?_fieldValue_boolean {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η ηΓ : ObservationEnvModel} {Γ : Ctx} {E : ReflectTermEnv}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ) :
    (e : Expr) → {v : Val} → {x : ReflectValue} → e.fieldValueOf? = some v → e.reflectValue? E = some x →
      v.LocalsIn Γ → x.2 = ErasedTy.sort .boolean → ∀ t, x.1 = some t → ∃ b, t.interpret ι η = some (.boolean b)
  | e, v, x, hv, hx, hl, hb, t, ht => by
    cases e
    case paren e =>
      simp only [Expr.fieldValueOf?] at hv
      simp only [Expr.reflectValue?] at hx
      exact Expr.reflectValue?_fieldValue_boolean hη hL e hv hx hl hb t ht
    case «local» i =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      obtain ⟨a, ha⟩ := hl
      obtain ⟨x', hx', hslot, hval⟩ := hL i a ha
      simp only [Expr.reflectValue?, hx', Option.bind_some] at hx
      split at hx
      · cases hx
        have hb' : x'.2.erase = ErasedTy.sort .boolean := by simpa using hb
        have hs : a.sort? = some .boolean := by
          rw [← Ty.reflectSlot_fixed_iff, ← hslot, ← ErasedTy.reflectSlot_erase, hb']
          rfl
        obtain ⟨ob, hob, hobs⟩ := (hη.2 i a ha).subst_observed hs
        rw [hval] at hob
        simp only at ht
        rw [ht, Option.bind_some] at hob
        cases ob <;> simp [Observation.sort] at hobs
        exact ⟨_, hob⟩
      · cases hx
    case nullCon c ts =>
      simp only [Expr.reflectValue?] at hx
      exact absurd hb (ReflectTermEnv.con?_snd_ne_boolean hx)
    case conCall c ts args =>
      simp only [Expr.reflectValue?] at hx
      obtain ⟨xs, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      exact absurd hb (ReflectTermEnv.con?_snd_ne_boolean hx)
    case record c ts positions args =>
      simp only [Expr.reflectValue?] at hx
      obtain ⟨xs, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨⟨d, n, fields⟩, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨ordered, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      exact absurd hb (ReflectTermEnv.con?_snd_ne_boolean hx)
    case list a es =>
      simp only [Expr.reflectValue?] at hx
      obtain ⟨xs, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      split at hx
      · cases hx; cases hb
      · cases hx
    all_goals first
      | (simp [Expr.fieldValueOf?] at hv; done)
      | (obtain ⟨t', hx1, -, hbool, -⟩ := Expr.reflectValue?_leaf_term (by rfl) hx
         obtain ⟨b, rfl⟩ := hbool hb
         rw [hx1] at ht
         cases ht
         exact ⟨b, rfl⟩)

/-- 依存列の深さ 0 の値の実引数（局所の変数か定数）の検査が数学の読みで通れば、値の項の解釈は案内の型の意味を満たす。
案内は変数（文脈の型と構造等号）・辞書（局所か節の辞書の変数で、文脈の辞書の型）・定数（定数の型）・篩の証明（中の案内の
型の意味と篩の証明）で、構成子とリストの案内は当たらない。 -/
theorem CheckArguments.arg_value0_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : CheckArguments.ArgGuide) → (path : List Nat) → (v : Val) → (b : Ty) →
    ((∃ j, v = .var j) ∨ (∃ c, v = .const c)) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckArguments.arg q D B sat C Γ 0 Γ Φ limit path v b g = true →
    ∀ u, v.toTerm? = some u → MathMeaning cons ι η (b.subst ts []) (u.interpret ι η)
  | .var, path, v, b, hv, hb, _, h, u, hu => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simp only [Val.toTerm?, Option.some.injEq] at hu
      subst hu
      simp only [CheckArguments.arg] at h
      split at h
      · rename_i b' hb'
        simp only [Bool.and_eq_true] at h
        have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
        subst heq
        simpa [Term.interpret] using hη.2 j b' hb'
      · cases h
    · simp [CheckArguments.arg] at h
  | .dictionary d b0 g0, path, v, b, hv, hb, hg, h, u, hu => by
    simp only [CheckArguments.arg, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [CheckArguments.ArgGuide.Support] at hg
    rw [Ty.shiftV_zero] at h2
    have hb0 := (CheckCompare.rawTyEq_spec hg.2.1 hb).mp h2
    subst hb0
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simp only [Val.toTerm?, Option.some.injEq] at hu
      subst hu
      cases d with
      | «local» j' =>
        simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
        subst h1
        cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
        split at h3
        · rename_i cl t' hj
          have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hj) hg.2.1).mp h3
          subst heq
          simpa [Term.interpret] using hη.2 _ _ hj
        · cases h3
      | clause s i depth =>
        simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
        subst h1
        cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
        split at h3
        · rename_i cl t' hj
          have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hj) hg.2.1).mp h3
          subst heq
          simpa [Term.interpret] using hη.2 _ _ hj
        · cases h3
      | impl => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
      | super => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
    · cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
  | .const, path, v, b, hv, hb, _, h, u, hu => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simp [CheckArguments.arg] at h
    · simp only [CheckArguments.arg, Bool.and_eq_true] at h
      cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
        (have heq := (CheckCompare.rawTyEq_spec (by simp [Const.type, Ty.Support]) hb).mp h.1
         subst heq
         simp only [Const.type, Ty.subst_base, Term.interpret]
         exact MathMeaning.base_value (by rfl) (by simp [Observation.sort]) (by simp [Observation.sort]))
  | .refine base pred s proof g, path, v, b, hv, hb, hg, h, u, hu => by
    simp only [CheckArguments.arg, hu, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckArguments.arg_value0_math hr hctx hη hΦ g (path ++ [0]) v base hv hg.1 hg.2 hin u hu
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .con, _, v, _, hv, _, _, h, _, _ => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩ <;> simp [CheckArguments.arg] at h
  | .list _, _, v, _, hv, _, _, h, _, _ => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩ <;> simp [CheckArguments.arg] at h
  | .conFields _ _, _, v, _, hv, _, _, h, _, _ => by
    rcases hv with ⟨j, rfl⟩ | ⟨c, rfl⟩ <;> simp [CheckArguments.arg] at h

mutual
  /-- 依存列の深さ 0 の実引数の検査が通れば、値の中の局所の変数は全て文脈の型を持つ位置を指す。 -/
  theorem CheckArguments.arg_localsIn0 {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
      {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
      (g : CheckArguments.ArgGuide) → (path : List Nat) → (v : Val) → (b : Ty) →
      CheckArguments.arg q D B sat C Γ 0 Γ Φ limit path v b g = true → v.LocalsIn Γ
    | .var, path, v, b, h => by
      cases v <;> simp [CheckArguments.arg] at h <;> try trivial
      rename_i j
      split at h
      · rename_i b' hb'
        exact ⟨b', hb'⟩
      · cases h
    | .dictionary d b0 g0, path, v, b, h => by
      simp only [CheckArguments.arg, Bool.and_eq_true] at h
      obtain ⟨h1, -, h3⟩ := h
      cases v
      case var j =>
        cases d with
        | «local» j' =>
          simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
          subst h1
          cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
          split at h3
          · rename_i cl t' hj
            exact ⟨_, hj⟩
          · cases h3
        | clause s i depth =>
          simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
          subst h1
          cases g0 <;> simp only [CheckArguments.dict] at h3 <;> try cases h3
          split at h3
          · rename_i cl t' hj
            exact ⟨_, hj⟩
          · cases h3
        | impl => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
        | super => simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
      case con => simp [CheckArguments.valueEq] at h1
      case list => cases d <;> simp [DictEv.toVal, Val.rename, CheckArguments.valueEq] at h1
      all_goals simp [Val.LocalsIn]
    | .const, path, v, b, h => by
      cases v <;> simp [CheckArguments.arg] at h <;> simp [Val.LocalsIn]
    | .con, path, v, b, h => by
      cases v
      case con c ts ws =>
        cases ws with
        | nil => simp [Val.LocalsIn, Val.LocalsInList]
        | cons => simp [CheckArguments.arg] at h
      all_goals first | (simp [CheckArguments.arg] at h; done) | simp [Val.LocalsIn]
    | .conFields record gs, path, v, b, h => by
      cases v
      case con c ts ws =>
        cases ws with
        | nil => simp [CheckArguments.arg] at h
        | cons w ws =>
          simp only [CheckArguments.arg] at h
          split at h
          · simp only [Bool.and_eq_true] at h
            simp only [Val.LocalsIn]
            exact CheckArguments.fields_localsIn0 _ _ _ _ h.2.2.2.2.2.1
          · cases h
      all_goals first | (simp [CheckArguments.arg] at h; done) | simp [Val.LocalsIn]
    | .list gs, path, v, b, h => by
      cases v
      case list vs =>
        cases b
        all_goals first | (simp [CheckArguments.arg] at h; done) | skip
        simp only [Val.LocalsIn]
        simp only [CheckArguments.arg, Bool.and_eq_true] at h
        exact CheckArguments.elems_localsIn0 _ _ _ _ h.2
      all_goals first | (simp [CheckArguments.arg] at h; done) | simp [Val.LocalsIn]
    | .refine base pred s proof g, path, v, b, h => by
      simp only [CheckArguments.arg] at h
      split at h
      · cases h
      · simp only [Bool.and_eq_true] at h
        exact CheckArguments.arg_localsIn0 g _ v base h.2.1
  theorem CheckArguments.elems_localsIn0 {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
      {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
      (path : List Nat) → (vs : List Val) → (a : Ty) → (gs : List CheckArguments.ElemGuide) →
      CheckArguments.elems q D B sat C Γ 0 Γ Φ limit path vs a gs = true → Val.LocalsInList Γ vs
    | _, [], _, _, _ => by simp [Val.LocalsInList]
    | path, v :: vs, a, .mk b g c :: gs, h => by
      simp only [CheckArguments.elems, Bool.and_eq_true] at h
      exact ⟨CheckArguments.arg_localsIn0 g _ v b h.1, CheckArguments.elems_localsIn0 _ vs a gs h.2.2⟩
    | _, _ :: _, _, [], h => by simp [CheckArguments.elems] at h
  theorem CheckArguments.fields_localsIn0 {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : SatDec}
      {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
      (path : List Nat) → (vs : List Val) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) →
      CheckArguments.fields q D B sat C Γ 0 Γ Φ limit path vs as gs = true → Val.LocalsInList Γ vs
    | _, [], _, _, _ => by simp [Val.LocalsInList]
    | path, v :: vs, a :: as, .mk b g c :: gs, h => by
      simp only [CheckArguments.fields, Bool.and_eq_true] at h
      exact ⟨CheckArguments.arg_localsIn0 g _ v b h.2.1, CheckArguments.fields_localsIn0 _ vs as gs h.2.2.2⟩
    | _, _ :: _, [], _, h => by simp [CheckArguments.fields] at h
    | _, _ :: _, _ :: _, [], h => by simp [CheckArguments.fields] at h
end

/-! ## 依存列に当てた値の解釈

値と式が混ざる直接の呼出し（`E_CallDirect`）は、評価した引数を依存列に束縛し、値の引数を束縛した数だけずらして当てる
（`argValues`）。値の名前を付け替えた項を付け替えの先の環境で解釈した値は、元の項の解釈である
（`Expr.fieldValue_rename_interpret`）。これから、写しの値の項の解釈は、ずらした値の項を評価した引数の観測を前に置いた環境
（`ObservationEnvModel.bindArgs`）で解釈した値である（`Expr.reflectValue?_argValue_bindArgs_interpret`）。 -/

/-- 宣言の順に並べた値の列の要素は、書いた値か既定の値である。 -/
theorem mem_recordFields_values {n : Nat} {ps : List Nat} {vs : List Val} {fb w : Val}
    (hw : w ∈ recordFields n ps vs fb) : w ∈ vs ∨ w = fb := by
  simp only [recordFields, List.mem_map, List.mem_range] at hw
  obtain ⟨i, _, rfl⟩ := hw
  cases hfa : fieldAt i ps vs with
  | none => simp
  | some v => exact .inl (by simpa using fieldAt_mem hfa)

/-- 名前を付け替えた値の列の欄の解釈は、要素ごとの付け替えの解釈の一致から一致する。 -/
theorem toTermSlots_renameList_interpret {ι : SymbolModel} {ηA ηΓ : ObservationEnvModel} {ξ : Nat → Nat} :
    (L : List Val) → (∀ w ∈ L, (w.rename ξ).toTerm?.bind (Term.interpret ι ηA) = w.toTerm?.bind (Term.interpret ι ηΓ)) →
      interpretSlots ι ηA (Val.toTermSlots (Val.renameList ξ L)) = interpretSlots ι ηΓ (Val.toTermSlots L)
  | [], _ => rfl
  | w :: L, h => by
    simp only [Val.renameList, Val.toTermSlots, interpretSlots_cons]
    rw [h w List.mem_cons_self, toTermSlots_renameList_interpret L (fun w hw => h w (List.mem_cons_of_mem _ hw))]

mutual
  /-- 欄の位置の値の変数の名前を `ξ` で付け替えた値の項を、付け替えの先の環境 `ηA`（`ηA (ξ i) = ηΓ i`）で解釈した値は、
  元の値の項を `ηΓ` で解釈した値である。依存列の深さ `k` で値の引数を `· + k` だけずらして当てる形（`argValues`）に使う。 -/
  theorem Expr.fieldValue_rename_interpret {ι : SymbolModel} {ηA ηΓ : ObservationEnvModel} {ξ : Nat → Nat}
      (hξ : ∀ i, ηA (ξ i) = ηΓ i) :
      (e : Expr) → {v : Val} → e.fieldValueOf? = some v →
        (v.rename ξ).toTerm?.bind (Term.interpret ι ηA) = v.toTerm?.bind (Term.interpret ι ηΓ)
    | e, v, hv => by
      cases e
      case paren e =>
        simp only [Expr.fieldValueOf?] at hv
        exact Expr.fieldValue_rename_interpret hξ e hv
      case «local» i =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        simp [Val.rename, Val.toTerm?, Term.interpret, hξ]
      case literal l =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        cases l <;> simp [Literal.toConst, Val.rename, Val.toTerm?, Term.interpret]
      case nullCon c ts =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        simp [Val.rename, Val.toTerm?, Val.renameList, Val.toTermSlots, Term.interpret, interpretSlots]
      case conCall c ts args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        simp only [Val.rename, Val.toTerm?, Option.bind_some, Term.interpret]
        rw [toTermSlots_renameList_interpret vs (Exprs.fieldValues_rename_interpret hξ args hvs)]
      case record c ts positions args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        simp only [Val.rename, Val.toTerm?, Option.bind_some, Term.interpret]
        rw [toTermSlots_renameList_interpret _ (fun w hw => by
          rcases mem_recordFields_values hw with hw | rfl
          · exact Exprs.fieldValues_rename_interpret hξ args hvs w hw
          · simp [Val.rename, Val.toTerm?, Term.interpret])]
      case list a es =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        simp only [Val.rename, Val.toTerm?, Option.bind_some, Term.interpret]
        rw [toTermSlots_renameList_interpret vs (Exprs.elementValues_rename_interpret hξ es hvs)]
      all_goals first
        | (simp [Expr.fieldValueOf?] at hv; done)
        | (simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
           subst hv
           simp [Val.rename, Val.toTerm?, Term.interpret])
  theorem Exprs.fieldValues_rename_interpret {ι : SymbolModel} {ηA ηΓ : ObservationEnvModel} {ξ : Nat → Nat}
      (hξ : ∀ i, ηA (ξ i) = ηΓ i) :
      (es : Exprs) → {vs : List Val} → es.fieldValues? = some vs →
        ∀ w ∈ vs, (w.rename ξ).toTerm?.bind (Term.interpret ι ηA) = w.toTerm?.bind (Term.interpret ι ηΓ)
    | .nil, vs, hv => by
      simp only [Exprs.fieldValues?, Option.some.injEq] at hv
      subst hv
      simp
    | .cons e es, vs, hv => by
      cases hv1 : e.fieldValueOf? <;> cases hws : es.fieldValues? <;> simp [Exprs.fieldValues?, hv1, hws] at hv
      rename_i v ws
      subst hv
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Expr.fieldValue_rename_interpret hξ e hv1
      · exact Exprs.fieldValues_rename_interpret hξ es hws w hw
  theorem Exprs.elementValues_rename_interpret {ι : SymbolModel} {ηA ηΓ : ObservationEnvModel} {ξ : Nat → Nat}
      (hξ : ∀ i, ηA (ξ i) = ηΓ i) :
      (es : Exprs) → {vs : List Val} → es.elementValues? = some vs →
        ∀ w ∈ vs, (w.rename ξ).toTerm?.bind (Term.interpret ι ηA) = w.toTerm?.bind (Term.interpret ι ηΓ)
    | .nil, vs, hv => by
      simp only [Exprs.elementValues?, Option.some.injEq] at hv
      subst hv
      simp
    | .cons e es, vs, hv => by
      cases hv1 : e.valueOf? <;> cases hws : es.elementValues? <;> simp [Exprs.elementValues?, hv1, hws] at hv
      rename_i v ws
      subst hv
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Expr.fieldValue_rename_interpret hξ e (Expr.fieldValueOf_of_valueOf hv1)
      · exact Exprs.elementValues_rename_interpret hξ es hws w hw
end

/-- 呼出しの引数の位置の値の式の写しの値の解釈は、依存列の深さ `k` で当てる値（`v.rename (· + k)`）の項を、評価した
`k` 個の引数の観測を前に置いた環境（`ηΓ.bindArgs os`）で解釈した値である（値と式が混ざる直接の呼出しの形）。 -/
theorem Expr.reflectValue?_argValue_bindArgs_interpret {ι : SymbolModel} {η ηΓ : ObservationEnvModel} {Γ : Ctx}
    {E : ReflectTermEnv} (hL : E.MathLocals ι η ηΓ Γ) {e : Expr} {v : Val} {x : ReflectValue}
    (hv : e.argValueOf? = some v) (hx : e.reflectValue? E = some x) (hl : v.LocalsIn Γ)
    (os : List (Option Observation)) :
    x.1.bind (Term.interpret ι η) =
      (v.rename (· + os.length)).toTerm?.bind (Term.interpret ι (ηΓ.bindArgs os)) := by
  rw [Expr.reflectValue?_argValue_interpret hL hv hx hl,
    Expr.fieldValue_rename_interpret (fun i => by simpa [shiftIndex] using ObservationEnvModel.bindArgs_shift ηΓ os i) e
      (Expr.fieldValueOf_eq_of_argValueOf e hv)]

end Benitoite.Release.Refinement.Surface
