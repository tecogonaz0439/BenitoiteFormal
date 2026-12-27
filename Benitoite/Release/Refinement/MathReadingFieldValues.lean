import Benitoite.Release.Refinement.MathReadingRecords

/-! # 欄の位置の値の条件の、全ての式についての証明

欄の位置の値の条件（`Expr.FieldValueCases`）は、式が欄の位置の値（`Expr.fieldValueOf?`）を持ち、値の局所の変数が文脈を
指せば、写しの guard が真の場合の値がその値の項の解釈であることを言う。構成子の呼出し（`Expr.FieldValueCases.conCall`）と
record の構成（`Expr.FieldValueCases.record`）に加えて、残りの場合をここに置き、全ての式について示す。

- 一つの項の写し: 局所の参照・定数の葉・引数の無い構成子の写しは、値の写し（`Expr.reflectValue?`）を一つの項の場合の列に
  した写しである。guard が真の場合の値は、値の写しの解釈（`Expr.reflectValue?_fieldValue_interpret`）であり、真偽値の値は
  真偽値の観測を持つ（`Expr.reflectValue?_fieldValue_boolean`）ので、真偽の場合に分けても同じ値である
  （`reflectTermCases_fieldValue`）。この場合には、局所の列の対応（`hL`）と文脈の環境の読み（`hη`）が要る。
- 括弧は中の式の条件であり、リストのリテラルは要素の条件から得る（要素の値は `Expr.valueOf?` で、
  `Exprs.reflectCasesList?_elementValues` で読む）。
- 全ての式: `Expr.fieldValueCases_all`（式の大きさの帰納。欄の位置の値を持たない式は自明）。 -/
namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}

/-- 値の写しを一つの項の場合の列にした写し（`reflectTermCases .truth x`）: 欄の位置の値の式の写しの値なら、guard が真の
場合の値は、値の項を文脈の環境で解釈した値である（真偽値の値は、真偽値の観測を持つ）。 -/
theorem reflectTermCases_fieldValue {cons : ConName → Option ConDecl} {E : ReflectTermEnv} {ηΓ : ObservationEnvModel}
    {Γ : Ctx} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ)
    {e : Expr} {v : Val} {t : Term} {x : ReflectValue} {cs : List ReflectSlotCase}
    (hv : e.fieldValueOf? = some v) (hl : v.LocalsIn Γ) (ht : v.toTerm? = some t) (hx : e.reflectValue? E = some x)
    (hcs : cs = reflectTermCases .truth x) :
    ∀ c ∈ cs, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ := by
  subst hcs
  refine (reflectTermCases_meaning (M := (· = t.interpret ι ηΓ)) (g := .truth) fun _ => ⟨?_, ?_⟩).2
  · rw [Expr.reflectValue?_fieldValue_interpret hL e hv hx hl, ht, Option.bind_some]
  · intro hb u hu
    exact Expr.reflectValue?_fieldValue_boolean hη hL e hv hx hl (by simpa using hb) u hu

/-- 局所の参照の欄の位置の値の条件。 -/
theorem Expr.FieldValueCases.local {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} {Γ : Ctx} {i : Nat}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ) :
    Expr.FieldValueCases ι η ηΓ B E path Γ (.local i) := by
  intro v t g o hv hl ht ho
  rw [Expr.reflectCases?] at ho
  obtain ⟨y, hy, ho⟩ := Option.bind_eq_some_iff.mp ho
  dsimp only at ho
  split at ho
  · rename_i hfit
    cases ho
    refine reflectTermCases_fieldValue hη hL hv hl ht (x := (y.1, y.2.erase)) ?_ rfl
    simp only [Expr.reflectValue?, hy, Option.bind_some]
    simp [hfit]
  · cases ho

/-- 定数の葉の欄の位置の値の条件。 -/
theorem Expr.FieldValueCases.leaf {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} {Γ : Ctx} {e : Expr} (he : e.reflectLeaf = true)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ) :
    Expr.FieldValueCases ι η ηΓ B E path Γ e := by
  intro v t g o hv hl ht ho
  rw [Expr.reflectCases?_leaf he] at ho
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  exact reflectTermCases_fieldValue hη hL hv hl ht hx rfl

/-- 引数の無い構成子の欄の位置の値の条件。 -/
theorem Expr.FieldValueCases.nullCon {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} {Γ : Ctx} {c : ConName} {us : List Ty}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ) :
    Expr.FieldValueCases ι η ηΓ B E path Γ (.nullCon c us) := by
  intro v t g o hv hl ht ho
  unfold Expr.reflectCases? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  exact reflectTermCases_fieldValue hη hL hv hl ht (by simpa [Expr.reflectValue?] using hx) rfl

/-- 括弧の欄の位置の値の条件は、中の式の条件である。 -/
theorem Expr.FieldValueCases.paren {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {ηΓ : ObservationEnvModel} {Γ : Ctx} {e : Expr} (h : Expr.FieldValueCases ι η ηΓ B E path Γ e) :
    Expr.FieldValueCases ι η ηΓ B E path Γ (.paren e) := by
  intro v t g o hv hl ht ho
  simp only [Expr.fieldValueOf?] at hv
  unfold Expr.reflectCases? at ho
  obtain ⟨cs, -, ho⟩ := Option.bind_eq_some_iff.mp ho
  exact h v t _ o hv hl ht ho

/-- 計画の無い写しの列で、各要素が欄の位置の値の条件を満たし、列がリストの要素の値の列（`Exprs.elementValues?`）を持てば、
写しの結果の各要素の guard が真の場合の値は、値の項の解釈である。 -/
theorem Exprs.reflectCasesList?_elementValues {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {Γ : Ctx}
    {ηΓ : ObservationEnvModel} :
    (es : Exprs) → (∀ e ∈ es.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e) →
    ∀ (vs : List Val) (g : Check.Guide) (os : List ReflectSlotOut), es.elementValues? = some vs →
    Val.LocalsInList Γ vs →
    es.reflectCasesList? B E path false [] g = some os →
    ListForall₂ (fun (o : ReflectSlotOut) (v : Val) => ∀ c ∈ o.cases, c.1.interpret ι η = true →
      c.2.1.bind (Term.interpret ι η) = v.toTerm?.bind (Term.interpret ι ηΓ)) os vs
  | .nil, _, vs, g, os, hv, _, h => by
    simp only [Exprs.elementValues?, Option.some.injEq] at hv
    subst hv
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, hall, vs, g, os, hv, hlv, h => by
    simp only [Exprs.elementValues?] at hv
    obtain ⟨v, hev, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨vs', hvs, hv⟩ := Option.bind_eq_some_iff.mp hv
    simp only [pure, Option.some.injEq] at hv
    subst hv
    unfold Exprs.reflectCasesList? at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ReflectArgPlan.headOf, List.tail_nil] at h
    obtain ⟨gs, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .cons ?_ (Exprs.reflectCasesList?_elementValues rest
      (fun e' he' => hall e' (by simp [Exprs.reflectList, he'])) vs' _ os' hvs hlv.2 hos)
    intro c hc hcg
    have hfv := Expr.fieldValueOf_of_valueOf hev
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
    rw [ht, Option.bind_some]
    exact hall e (by simp [Exprs.reflectList]) v t _ o hfv hlv.1 ht ho c hc hcg

/-- リストのリテラルの欄の位置の値の条件: 要素の欄の位置の値の条件から得る。写しの値は要素の場合の値を並べたリストの値の
項であり（リストの型は真偽値でないので場合は分かれない）、値の項は要素の値の項を並べたリストの値の項である。 -/
theorem Expr.FieldValueCases.list {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {ηΓ : ObservationEnvModel} {Γ : Ctx} {a : Ty} {es : Exprs}
    (hes : ∀ e ∈ es.reflectList, Expr.FieldValueCases ι η ηΓ B E path Γ e) :
    Expr.FieldValueCases ι η ηΓ B E path Γ (.list a es) := by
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
  have hlist := Exprs.reflectCasesList?_elementValues es hes vs _ os hvs hlv hos
  unfold reflectCombine reflectCombineProd at hcs
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp hcs
  obtain ⟨l, hl, hkl⟩ := List.mem_flatten.mp hk
  obtain ⟨⟨gp, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl
  rw [reflectListBuild_eq hw] at hkl
  have hk' : k = (gp, some (Term.listValue (xs.map Prod.fst)), ErasedTy.list a.erase) := by
    simpa [reflectTermCases] using hkl
  subst hk'
  have hpx := reflectProduct_mem_cases _ (gp, xs) hx hkg
  simp only [Option.bind_some, Term.interpret]
  rw [interpretSlots_fst_eq_toTerm hpx rfl hlist]

/-- 式の列の要素は、列より小さい。 -/
theorem Exprs.sizeOf_lt_of_mem_reflectList : (es : Exprs) → ∀ e ∈ es.reflectList, sizeOf e < sizeOf es
  | .nil, _, he => by simp [Exprs.reflectList] at he
  | .cons x rest, e, he => by
    simp only [Exprs.reflectList, List.mem_cons] at he
    rcases he with rfl | he
    · simp only [Exprs.cons.sizeOf_spec]
      omega
    · have := Exprs.sizeOf_lt_of_mem_reflectList rest e he
      simp only [Exprs.cons.sizeOf_spec]
      omega

/-- 全ての式は欄の位置の値の条件を満たす（局所の列の対応 `hL` と文脈の環境の読み `hη` の下で）。欄の位置の値を持つ式
（局所の参照・定数の葉・引数の無い構成子・括弧・リストのリテラル・構成子の呼出し・record の構成）は上の補題で、それ以外は
欄の位置の値を持たない（`Expr.fieldValueOf?` が none）ので自明に満たす。 -/
theorem Expr.fieldValueCases_all {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {ηΓ : ObservationEnvModel} {Γ : Ctx}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hL : E.MathLocals ι η ηΓ Γ) (e : Expr) :
    Expr.FieldValueCases ι η ηΓ B E path Γ e := by
  cases e
  case paren x => exact Expr.FieldValueCases.paren (Expr.fieldValueCases_all hη hL x)
  case list a es =>
    exact Expr.FieldValueCases.list fun e he =>
      have := Exprs.sizeOf_lt_of_mem_reflectList es e he
      Expr.fieldValueCases_all hη hL e
  case conCall c us args =>
    exact Expr.FieldValueCases.conCall fun e he =>
      have := Exprs.sizeOf_lt_of_mem_reflectList args e he
      Expr.fieldValueCases_all hη hL e
  case record c us positions args =>
    exact Expr.FieldValueCases.record fun e he =>
      have := Exprs.sizeOf_lt_of_mem_reflectList args e he
      Expr.fieldValueCases_all hη hL e
  case «local» i => exact Expr.FieldValueCases.local hη hL
  case nullCon c us => exact Expr.FieldValueCases.nullCon hη hL
  all_goals first
    | exact Expr.FieldValueCases.leaf rfl hη hL
    | (intro v t g o hv; simp [Expr.fieldValueOf?] at hv)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

end

end Benitoite.Release.Refinement.Surface
