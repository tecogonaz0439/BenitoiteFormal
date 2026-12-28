import Benitoite.Release.Refinement.MathReadingListsPipes

/-! # record の構成の検査の、数学の意味の部品

record の構成（`E_Record`・`E_RecordRefined`。`Point { y: 2, x: 1 }`）の検査は、書いた順の引数の列を案内の型の列 `as` で
検査し、引数を依存列に束縛した文脈で、束縛した変数の列を宣言の順に並べた列（`recordFields positions.length positions
(boundVars k) (.const .unit)`）が欄の型に型引数を代入した型の列を満たすことを照らす（`valsTys`）。位置の列は欄の位置の
並べ替えである（`recordBuildPositionsOkB`）。

- 並べ替えの fallback: 位置の列が欄の位置の並べ替えで、値の数が位置の数と同じなら、宣言の順に並べた列は fallback によらない
  （`recordFields_fallback`。`fieldAt_isSome_of_mem`）。これで値の列を変数の列の写像に直し、`CheckArguments.valsTys_vars_math`
  で読む。
- 検査の意味: 書いた順の観測の列が案内の型の列の意味を満たせば、宣言の順に並べた観測の列を欄に持つ構成子の値は検査の型の
  意味を満たす（`Check.recordValsTys_math`・`Check.checkExprAt_record_math`）。篩を持つ record は、束縛した変数を宣言の順に
  並べた構成子の値を自己に開いた述語の証明書を、束縛の環境で読む（`Check.checkExprAt_recordRefined_math`。
  `Pred.interpret_liftRef_bindArgs`・`interpretSlots_toTermSlots_vars`）。
- 写しの並べ替え: 写しは、書いた順の引数の写しの値を `reflectArgsInOrder` で宣言の順に並べて `ReflectTermEnv.con?` に渡す。
  並べ替えた値の項の解釈の列は、書いた順の解釈の列を `recordFields` で並べた列である（`interpretSlots_reflectArgsInOrder`。
  `reflectArgsInOrder_valueListRel`）。並べ替えが値を持てば、位置の列は欄の位置の並べ替えである（`reflectArgsInOrder_perm`）。
- 値の条件: record は値を持つ（`Expr.valueOf?` が欄の値を宣言の順に並べた構成子の値）ので、構成子の呼出しと同じく、引数の
  欄の位置の値の条件から record の条件を得る（`Expr.FieldValueCases.record`）。値の局所の変数の条件は、宣言の順の列から
  書いた順の列に戻す（位置の列が並べ替えなので、書いた値は全て宣言の順の列に現れる）。
- 腕: `Expr.MathMeaningAtIn.record`（`E_Record`・`E_RecordRefined` を `hr'` の場合分けで扱う）。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 位置の列の位置の欄は、値の数が位置の数と同じなら値を持つ。 -/
theorem fieldAt_isSome_of_mem {α : Type} {i : Nat} :
    {js : List Nat} → {vs : List α} → i ∈ js → vs.length = js.length → (fieldAt i js vs).isSome
  | [], _, h, _ => by cases h
  | j :: js, [], _, hl => by simp at hl
  | j :: js, v :: vs, h, hl => by
    simp only [fieldAt]
    split
    · rfl
    · rename_i hij
      exact fieldAt_isSome_of_mem ((List.mem_cons.mp h).resolve_left hij) (by simpa using hl)

/-- 値の列に写像を当てた列の位置の欄は、位置の欄に写像を当てた値である。 -/
theorem fieldAt_map_eq {α β : Type} (f : α → β) (i : Nat) :
    (js : List Nat) → (vs : List α) → fieldAt i js (vs.map f) = (fieldAt i js vs).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | j :: js, v :: vs => by
    simp only [List.map_cons, fieldAt]
    split
    · rfl
    · exact fieldAt_map_eq f i js vs

/-- 宣言の順に並べた列に写像を当てた列は、値の列と fallback に写像を当てて並べた列である。 -/
theorem recordFields_map_eq {α β : Type} (f : α → β) (n : Nat) (positions : List Nat) (vs : List α) (fb : α) :
    (recordFields n positions vs fb).map f = recordFields n positions (vs.map f) (f fb) := by
  simp only [recordFields, List.map_map, Function.comp_def, fieldAt_map_eq]
  apply List.map_congr_left
  intro i _
  cases fieldAt i positions vs <;> rfl

/-- 構築の位置の条件の下では、宣言の順に並べた列は fallback によらない。 -/
theorem recordFields_fallback {α : Type} {n : Nat} {positions : List Nat} {vs : List α}
    (hp : positions.Perm (List.range n)) (hl : vs.length = positions.length) (fb fb' : α) :
    recordFields n positions vs fb = recordFields n positions vs fb' := by
  unfold recordFields
  apply List.map_congr_left
  intro i hi
  have hs := fieldAt_isSome_of_mem (hp.mem_iff.mpr hi) hl
  cases h : fieldAt i positions vs with
  | none => simp [h] at hs
  | some v => rfl

/-- 対応で結ばれた二つの列は同じ長さである。 -/
theorem listForall₂_length_eq {α β : Type} {R : α → β → Prop} :
    {xs : List α} → {ys : List β} → ListForall₂ R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [listForall₂_length_eq h]

/-- 欄の位置の値の列の長さは、式の列の長さである。 -/
theorem Exprs.fieldValues?_length : (es : Exprs) → {vs : List Val} → es.fieldValues? = some vs →
    vs.length = es.reflectList.length
  | .nil, vs, h => by
    simp only [Exprs.fieldValues?, Option.some.injEq] at h
    subst h
    rfl
  | .cons e es, vs, h => by
    simp only [Exprs.fieldValues?] at h
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq] at h
    subst h
    simp [Exprs.reflectList, Exprs.fieldValues?_length es hvs]

/-- 列の各要素に部分関数を当てた列が値を持てば、各要素の値は値を持つ。 -/
theorem mapM_isSome_of_eq_some {α β : Type} {g : α → Option β} :
    {xs : List α} → {ys : List β} → xs.mapM g = some ys → ∀ x ∈ xs, (g x).isSome
  | [], _, _, x, hx => by cases hx
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hx : g x <;> cases hxs : xs.mapM g <;> simp [hx, hxs] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [hx]
    · exact mapM_isSome_of_eq_some hxs y hy

/-- 重複の無い列が別の列に含まれ、別の列の長さが重複の無い列の長さ以下なら、二つの列は並べ替えである。 -/
theorem perm_of_nodup_subset_length_le {α : Type} [DecidableEq α] :
    {l₁ l₂ : List α} → l₁.Nodup → l₁ ⊆ l₂ → l₂.length ≤ l₁.length → l₁.Perm l₂
  | [], l₂, _, _, hl => by
    have : l₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    exact List.Perm.refl _
  | a :: t, l₂, h₁, hsub, hl => by
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := hsub List.mem_cons_self
    have htsub : t ⊆ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => h₁.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hsub (List.mem_cons_of_mem _ hx))
    have hlen : (l₂.erase a).length = l₂.length - 1 := by rw [List.length_erase]; simp [ha]
    have ih := perm_of_nodup_subset_length_le h₁.2 htsub (by simp at hl; omega)
    exact (ih.cons a).trans (List.perm_cons_erase ha).symm

/-- 写しの並べ替え（`reflectArgsInOrder`）が値を持てば、位置の列と値の列は欄の数の長さで、位置の列は欄の位置の並べ替えで
ある。 -/
theorem reflectArgsInOrder_perm {α : Type} {n : Nat} {positions : List Nat} {xs ordered : List α}
    (h : reflectArgsInOrder n positions xs = some ordered) :
    positions.length = n ∧ xs.length = n ∧ positions.Perm (List.range n) := by
  unfold reflectArgsInOrder at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1, hc.2, ?_⟩
    have hsub : List.range n ⊆ positions := by
      intro j hj
      have hs := mapM_isSome_of_eq_some h j hj
      refine Classical.byContradiction fun hn => ?_
      rw [List.idxOf?_eq_none_iff.mpr hn] at hs
      simp at hs
    exact (perm_of_nodup_subset_length_le List.nodup_range hsub (by simp [hc.1])).symm
  · cases h

/-- 要素ごとに写像の値と等しい関係は、写像の列と等しい。 -/
theorem ValueListRel.map_self {α β : Type} (f : α → β) : (xs : List α) → ValueListRel (fun x o => f x = o) xs (xs.map f)
  | [] => .nil
  | _ :: xs => .cons rfl (ValueListRel.map_self f xs)

/-- 要素ごとに写像の値と等しい関係で結ばれた列は、写像の列である。 -/
theorem ValueListRel.map_eq {α β : Type} {f : α → β} :
    {xs : List α} → {ys : List β} → ValueListRel (fun x o => f x = o) xs ys → xs.map f = ys
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.map_cons, h, ValueListRel.map_eq hs]

/-- 写しの並べ替え（`reflectArgsInOrder`）の結果の値の項の解釈の列は、書いた順の値の項の解釈の列を宣言の順に並べた列である。 -/
theorem interpretSlots_reflectArgsInOrder (ι : SymbolModel) (η : ObservationEnvModel) {n : Nat} {positions : List Nat}
    {xs ordered : List ReflectValue} (h : reflectArgsInOrder n positions xs = some ordered) :
    interpretSlots ι η (ordered.map Prod.fst) =
      recordFields positions.length positions (xs.map fun x => x.1.bind (Term.interpret ι η)) none := by
  rw [interpretSlots_map_fst]
  exact ValueListRel.map_eq (reflectArgsInOrder_valueListRel none h (ValueListRel.map_self _ xs))

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 変数の列の項の欄は、環境の変数の観測の列に読める。 -/
theorem interpretSlots_toTermSlots_vars (ι : SymbolModel) (η : ObservationEnvModel) (js : List Nat) :
    interpretSlots ι η (Val.toTermSlots (js.map Val.var)) = js.map η := by
  rw [Val.toTermSlots_eq_map]
  induction js with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, Val.toTerm?, interpretSlots] at ih ⊢
    rw [ih]
    rfl

/-- record の構成の検査の読み: 書いた順の引数の型の列 `as` を依存列に束縛した文脈で、宣言の順に並べた束縛した変数の列が
欄の型に型引数を代入した型の列を満たせば（`valsTys`）、書いた順の観測の列 `os` が型の列の意味を満たすとき、宣言の順に
並べた観測の列を欄に持つ構成子の値は data の型の意味を満たす。束縛の環境で読んだ欄の列も返す（篩の証明書を読むため）。 -/
theorem Check.recordValsTys_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {c : ConName} {us : List Ty}
    {positions : List Nat} {hh : Check.Hints} {cd : ConDecl}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core) (hcd : q.D.cons c = some cd)
    (hrows : ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (hn : us.length = cd.ntys)
    (hwf : cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0) = true)
    (hvt : Check.valsTys q C Γ (hh.tys 0).length (bindParams Γ (hh.tys 0)) (liftMany (hh.tys 0).length Φ) path
      (recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit))
      (cd.args.map (CheckFormation.substTy q.formation (shiftTs (hh.tys 0).length us) [])) hh 0 = true)
    (hpos : recordBuildPositionsOkB cd.args.length positions (hh.tys 0).length = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term))
    (hms : MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os)
    (hxs : interpretSlots ι' η' xs = recordFields positions.length positions os none) :
    MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) ((Term.dataValue c xs).interpret ι' η') ∧
      interpretSlots ι (ηΓ.bindArgs os)
        (Val.toTermSlots (recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit))) =
        interpretSlots ι' η' xs := by
  obtain ⟨hpl, hperm⟩ := recordBuildPositionsOkB_iff.mp hpos
  have hfsup := hsound.fields c cd hcd
  have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
    intro f hf
    have h1 := List.all_eq_true.mp hwf f hf
    exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ os
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hsh : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (hh.tys 0).length us) :=
    Check.types_support_shift hus _
  have hfs : ∀ f ∈ cd.args.map (CheckFormation.substTy q.formation (shiftTs (hh.tys 0).length us) []),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  have hperm' : positions.Perm (List.range positions.length) := by
    rw [hperm.length_eq, List.length_range]
    exact hperm
  have hlenB : (boundVars (hh.tys 0).length).length = positions.length := by
    simp [boundVars, hpl]
  have hfields : recordFields positions.length positions (boundVars (hh.tys 0).length) (.const .unit) =
      (recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0).map Val.var := by
    rw [recordFields_fallback hperm' hlenB (.const .unit) (.var 0), recordFields_map_eq]
    rfl
  unfold Check.valsTys at hvt
  rw [hfields] at hvt
  have hjs : ∀ j ∈ recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0,
      j < (hh.tys 0).length := by
    intro j hj
    simp only [recordFields, List.mem_map, List.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hs := fieldAt_isSome_of_mem (hperm'.mem_iff.mpr (List.mem_range.mpr hi))
      (show ((List.range (hh.tys 0).length).reverse).length = positions.length by simp [hpl])
    cases h : fieldAt i positions (List.range (hh.tys 0).length).reverse with
    | none => simp [h] at hs
    | some v =>
      have hm := fieldAt_mem_values h
      simpa using hm
  have hm := CheckArguments.valsTys_vars_math (cons := cons) (ts := ts) hr hD hctx' hη' hΦ' _ _ _ _ hjs hfs hga hvt
  have hobs : (recordFields positions.length positions (List.range (hh.tys 0).length).reverse 0).map
      (ηΓ.bindArgs os) = interpretSlots ι' η' xs := by
    rw [recordFields_map_eq, ← hl, boundVars_bindArgs, hxs]
    exact recordFields_fallback hperm' (by rw [hl, hpl]) _ _
  refine ⟨?_, by rw [hfields, interpretSlots_toTermSlots_vars, hobs]⟩
  rw [hobs, List.map_map] at hm
  have hm2 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
      (interpretSlots ι' η' xs) := by
    refine MathMeanings.map_imp cd.args hm (fun f hf o hmo => ?_)
    have hfS := Ty.SupportList.iff.mp hfsup f hf
    simp only [Function.comp] at hmo
    rw [CheckFormation.substTy_eq hfS hsh (by simp), subst_shiftTs_eq_shiftV (hw f hf),
      Ty.subst_shiftV_closed hη.1, ← hl] at hmo
    have hmo' := hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl
    rwa [Ty.subst_subst_typeArgs (hw f hf) (by omega) (hrows f hf) ts] at hmo'
  rw [Ty.subst_data_map]
  exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm2

/-- record の構成（`E_Record`）の検査の意味: 引数の列の検査と、書いた順の観測の列 `os` が案内の型の列の意味を満たせば、
宣言の順に並べた観測の列（`recordFields`）を欄に持つ構成子の値が検査の型の意味を満たすこと。 -/
theorem Check.checkExprAt_record_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_Record hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt, hpos⟩ := hc
    refine ⟨hty, fun ι' η' os xs hms hxs => ?_⟩
    have hdat : a = .data cd.data us :=
      ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp heqa).symm
    rw [hdat]
    exact (Check.recordValsTys_math hr hD hcons hsound hcd (hrows cd hcd) hctx hhs hus hn hwf hvt hpos hη hΦ
      ι' η' os xs hms hxs).1
  · simp at hc

/-- 篩を持つ record の構成（`E_RecordRefined`）の検査の意味: `E_Record` と同じ形で、篩の述語は、束縛した変数を宣言の順に
並べた構成子の値を自己に開いた述語の証明書から得る。 -/
theorem Check.checkExprAt_recordRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty}
    {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε
      (.node .E_RecordRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordFields positions.length positions os none →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ rd cd hrd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt, hpf, hpos⟩ := hc
    refine ⟨hty, fun ι' η' os xs hms hxs => ?_⟩
    have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
    have hrs : (Ty.refined (.data cd.data us) (rd.refinement c)).Support (· ∈ q.formation.atoms) := by
      simpa [Ty.Support] using hus
    have hdat : a = .refined (.data cd.data us) (rd.refinement c) :=
      ((CheckCompare.rawTyEq_spec hrs ha).mp heqa).symm
    obtain ⟨hbase, hslots⟩ := Check.recordValsTys_math hr hD hcons hsound hcd (hrows cd hcd) hctx hhs hus hn hwf
      hvt hpos hη hΦ ι' η' os xs hms hxs
    have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
    have hΦ' := liftMany_interpret_bindArgs hΦ os
    rw [hl] at hΦ'
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη' hΦ'
    rw [Pred.interpret_open, ← hl, Pred.interpret_liftRef_bindArgs] at hgoal
    simp only [Term.interpret] at hgoal
    rw [hl, hslots] at hgoal
    rw [hdat]
    refine MathMeaning.subst_refined_iff.mpr ⟨hbase, (Pred.interpret_conjuncts _ _).mp ?_⟩
    simpa only [Term.interpret] using hgoal
  · simp at hc

/-- record の構成の欄の位置の値の条件: 引数の欄の位置の値の条件から、record の構成の条件を得る。写しの値は、書いた順の
引数の場合の値を宣言の順に並べて欄に置いた構成子の値の項であり、値の項は引数の値を宣言の順に並べた構成子の値の項である。
値の局所の変数の条件は、写しの並べ替えが値を持つこと（位置の列が欄の位置の並べ替え）から、書いた順の値の列に戻す。 -/
theorem Expr.FieldValueCases.record {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {η ηΓ : ObservationEnvModel} {Γ : Ctx} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs}
    (hargs : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e) :
    Expr.FieldValueCases ι η ηΓ B E path Γ (.record c us positions args) := by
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
  obtain ⟨⟨d, n, fields⟩, -, hout⟩ := Option.bind_eq_some_iff.mp hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  unfold reflectCombine reflectCombineProd at hcs
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp hcs
  obtain ⟨l, hl, hkl⟩ := List.mem_flatten.mp hk
  obtain ⟨⟨gp, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨ordered, hord, hw⟩ := Option.bind_eq_some_iff.mp hw
  have hnb := ReflectTermEnv.con?_snd_ne_boolean hw
  have hfst := ReflectTermEnv.con?_fst hw
  obtain ⟨w1, w2⟩ := w
  simp only at hfst hnb
  subst hfst
  have hk' : k = (gp, some (Term.dataValue c (ordered.map Prod.fst)), w2) := by
    simpa [reflectTermCases, hnb] using hkl
  subst hk'
  have hpx := reflectProduct_mem_cases _ (gp, xs) hx hkg
  obtain ⟨hpn, hxn, hperm⟩ := reflectArgsInOrder_perm hord
  have hperm' : positions.Perm (List.range positions.length) := by
    rw [hpn]
    exact hperm
  have hxo : xs.length = os.length := by
    have := listForall₂_length_eq hpx
    simpa using this
  have hvl : vs.length = positions.length := by
    rw [Exprs.fieldValues?_length args hvs, ← Exprs.reflectCasesList?_length args _ _ os hos, ← hxo, hxn, hpn]
  have hlvs : Val.LocalsInList Γ vs := by
    rw [Val.localsInList_iff] at hlv ⊢
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    have hget := recordFields_getElem (Val.const .unit) hperm' hvl (k := j) (by omega)
    exact hlv _ (List.mem_of_getElem? hget)
  have hlist := Exprs.reflectCasesList?_fieldValues args hargs vs _ os hvs hlvs hos
  have hsrc := interpretSlots_fst_eq_toTerm hpx rfl hlist
  simp only [Option.bind_some, Term.interpret]
  rw [interpretSlots_reflectArgsInOrder ι η hord, ← interpretSlots_map_fst, hsrc, Val.toTermSlots_eq_map,
    Val.toTermSlots_eq_map, interpretSlots_eq_map_bind, interpretSlots_eq_map_bind, List.map_map, List.map_map,
    recordFields_map_eq]
  congr 2
  exact recordFields_fallback hperm' (by simp [hvl]) _ _

set_option maxHeartbeats 4000000 in
/-- record の構成（`E_Record`・`E_RecordRefined`）: 引数の式の言明と欄の位置の値の条件から、record の式の言明を得る。写しは、
書いた順の引数の写しの値を宣言の順に並べ（`reflectArgsInOrder`）、欄に並べた構成子の値の項である。篩の導入の層の値の
条件は、引数の欄の位置の値の条件から得る（`Expr.FieldValueCases.record`）。 -/
theorem Expr.MathMeaningAtIn.record {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.record c us positions args))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hvals : ∀ e ∈ args.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.record c us positions args) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled_locals hr hD hη hΦ
    (Expr.reflectReadsPeeled_record B c us positions args) (Expr.FieldValueCases.record hvals).hval ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨⟨d, n, fields⟩, -, hout⟩ := Option.bind_eq_some_iff.mp hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ :
        Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) args (hh.tys 0) ε ga = true ∧
          ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (os : List (Option Observation)) (xs : List (Option Term)),
            MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
            interpretSlots ι' η' xs = recordFields positions.length positions os none →
            MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact Check.checkExprAt_record_math hr hD hcons hsound hrows hctx hhs hus ha hc hη hΦ
      · exact Check.checkExprAt_recordRefined_math hr hD hcons hsound hrows hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      obtain ⟨ordered, hord, hb⟩ := Option.bind_eq_some_iff.mp hb
      exact ReflectTermEnv.con?_callsAll (fun y hy => hx y (reflectArgsInOrder_mem hord y hy)) hb
    · intro xs w hx hb
      obtain ⟨ordered, hord, hb⟩ := Option.bind_eq_some_iff.mp hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ _ hms (interpretSlots_reflectArgsInOrder ι η hord)

end

end Benitoite.Release.Refinement.Surface
