import Benitoite.Release.Refinement.FieldRelationSyntax

/-! # 値の束縛で保存する観測関係と開いた項の反射性

整数以外の関係は既存の欄の観測関係を使う。閉じた部分評価の成功は仮定しない。
-/
namespace Benitoite.Release.Refinement

/-- 関係を自動生成するsort。dataは空でない構成子列を要する。 -/
def bindingRelationEnabled (s : «Sort») (cs : List ConName) : Bool :=
  match s with
  | .target _ => false
  | .data => !cs.isEmpty
  | _ => true

/-- 関数などsortを持たない型と、関係のないsortは強化しない。 -/
def valueBindingRelation? (a : Ty) (cs : List ConName) (x y : Term) : Option Pred :=
  a.sort?.bind fun s =>
    if bindingRelationEnabled s cs then some (fieldRelation s cs none x y) else none

/-- Rの正規形は既存の篩と関係を一層の連言にする。 -/
def valueBindingType (a : Ty) (cs : List ConName) (u : Term) : Ty :=
  match valueBindingRelation? a cs (.var 0) (termBind (fun i => some (.var (i+1))) u) with
  | some p => Ty.refineNorm a p
  | none => a

/-- 全解釈でのsort付き射影。欠けた観測も同じsortの既定値になる。 -/
theorem observeAs_hasSort (η : ObservationEnvModel) (s : «Sort») (t : Term) :
    (observeAs ι η s t).sort = s := by
  have hd (s : «Sort») : (Observation.default s).sort = s := by
    cases s <;> try rfl
    rename_i k
    cases k <;> rfl
  cases ho : t.interpret ι η with
  | none => simpa only [observeAs, ho] using hd s
  | some o =>
    simp only [observeAs, ho]
    split
    · assumption
    · exact hd s

/-- 同じ判定の同値は、部分評価でなく全解釈で真になる。 -/
theorem predicateIff_self_interpret (p : Pred) (η : ObservationEnvModel) :
    (predicateIff p p).interpret ι η = true := by
  simp only [predicateIff, Pred.interpret]
  cases p.interpret ι η <;> rfl

/-- NaNを含む同じIEEE値の反射性。 -/
private theorem ieee_binding_refl (f e bits : Nat) :
    ieeeCompare f e bits bits .eq || ieeeNaN f e bits = true := by
  cases h : ieeeNaN f e bits <;> simp [ieeeCompare, h, Comparison.fromEqLt]

/-- 開いたFloat項の反射性。±0の分類も同じ項同士なら一致する。 -/
theorem floatFieldRelation_refl_interpret (w : FloatWidth) (u : Term)
    (η : ObservationEnvModel) : (floatFieldRelation w u u).interpret ι η = true := by
  have hs := observeAs_hasSort (ι := ι) η (match w with | .binary32 => .float32 | .binary64 => .float64) u
  simp only [floatFieldRelation, List.foldr_cons, List.foldr_nil, Pred.interpret,
    predicateIff_self_interpret, Bool.true_and]
  cases w with
  | binary32 =>
    cases ho : observeAs ι η .float32 u <;>
      simp only [ho, Observation.sort, reduceCtorEq] at hs <;> try contradiction
    simp only [Pred.atomValue, ho, Observation.compare, ieeeClass]
    rename_i bits
    have hn := ieee_binding_refl 23 8 bits.toNat
    cases hnan : ieeeNaN 23 8 bits.toNat <;>
      cases heq : ieeeCompare 23 8 bits.toNat bits.toNat .eq <;> simp_all
  | binary64 =>
    cases ho : observeAs ι η .float64 u <;>
      simp only [ho, Observation.sort, reduceCtorEq] at hs <;> try contradiction
    simp only [Pred.atomValue, ho, Observation.compare, ieeeClass]
    rename_i bits
    have hn := ieee_binding_refl 52 11 bits.toNat
    cases hnan : ieeeNaN 52 11 bits.toNat <;>
      cases heq : ieeeCompare 52 11 bits.toNat bits.toNat .eq <;> simp_all

/-- 列挙した構成子の判定は、同じ項同士なら全て一致する。 -/
theorem constructorFieldRelation_refl_interpret (cs : List ConName) (u : Term)
    (η : ObservationEnvModel) : (constructorFieldRelation cs u u).interpret ι η = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [constructorFieldRelation, List.foldr_cons, Pred.interpret,
      predicateIff_self_interpret, Bool.true_and] at *
    exact ih

/-- 観測関係の反射性は全sortと全項で成立する。 -/
theorem fieldRelation_refl_interpret (s : «Sort») (cs : List ConName) (u : Term)
    (η : ObservationEnvModel) : (fieldRelation s cs none u u).interpret ι η = true := by
  have scalar (s : «Sort»)
      (hs : s = .character ∨ s = .decimal ∨ s = .boolean ∨ s = .string ∨ s = .unit) :
      (observeAs ι η s u).compare .eq (observeAs ι η s u) = true := by
    have ho := observeAs_hasSort (ι := ι) η s u
    have scalar_refl (o : Observation)
        (h : o.sort = .character ∨ o.sort = .decimal ∨ o.sort = .boolean ∨
          o.sort = .string ∨ o.sort = .unit) : o.compare .eq o = true := by
      cases o <;> simp_all [Observation.sort, Observation.compare, Comparison.fromEqLt]
    apply scalar_refl
    simpa only [ho] using hs
  cases s with
  | integer | bytes | map | set => simp [fieldRelation, Pred.interpret, Pred.atomValue]
  | list =>
    simp [fieldRelation, Pred.interpret, Pred.atomValue, Observation.structEq_refl]
  | character => simpa [fieldRelation, Pred.interpret, Pred.atomValue] using scalar .character (by simp)
  | decimal => exact scalar .decimal (by simp)
  | boolean => exact scalar .boolean (by simp)
  | string => simpa [fieldRelation, Pred.interpret, Pred.atomValue] using scalar .string (by simp)
  | unit => exact scalar .unit (by simp)
  | float64 => exact floatFieldRelation_refl_interpret .binary64 u η
  | float32 => exact floatFieldRelation_refl_interpret .binary32 u η
  | data =>
    simp [fieldRelation, Pred.interpret, Pred.atomValue, Observation.structEq_refl,
      constructorFieldRelation_refl_interpret cs u η]
  | target _ => rfl

theorem floatFieldRelation_of_observeAs_eq {w : FloatWidth} {t u : Term}
    {η : ObservationEnvModel}
    (h : observeAs ι η (match w with | .binary32 => .float32 | .binary64 => .float64) t =
      observeAs ι η (match w with | .binary32 => .float32 | .binary64 => .float64) u) :
    (floatFieldRelation w t u).interpret ι η = true := by
  cases w with
  | binary32 =>
    simpa [floatFieldRelation, predicateIff, Pred.interpret, Pred.atomValue,
      List.foldr_cons, List.foldr_nil, ← h] using
      floatFieldRelation_refl_interpret .binary32 t η
  | binary64 =>
    simpa [floatFieldRelation, predicateIff, Pred.interpret, Pred.atomValue,
      List.foldr_cons, List.foldr_nil, ← h] using
      floatFieldRelation_refl_interpret .binary64 t η

/-- 深い見方が等しい項の構成子の判定は一致する。 -/
theorem constructorFieldRelation_of_dataSeeG_eq {cs : List ConName} {t u : Term}
    {η : ObservationEnvModel} (h : dataSeeG ι η t = dataSeeG ι η u) :
    (constructorFieldRelation cs t u).interpret ι η = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have he := constructorIs_eq_of_dataSeeG_eq (ι := ι) h c
    simp only [constructorFieldRelation, List.foldr_cons, Pred.interpret, Pred.atomValue,
      Bool.and_eq_true]
    refine ⟨?_, ih⟩
    have he2 : (Pred.constructorIs t c).interpret ι η =
        (Pred.constructorIs u c).interpret ι η := he
    show (((Pred.constructorIs t c).interpret ι η && (Pred.constructorIs u c).interpret ι η) ||
      (!(Pred.constructorIs t c).interpret ι η && !(Pred.constructorIs u c).interpret ι η)) = true
    rw [he2]
    cases (Pred.constructorIs u c).interpret ι η <;> simp

/-- 観測の一致（`data` の場合は深い見方の一致）から欄の関係が成り立つ。 -/
theorem fieldRelation_of_observeAs_eq {s : «Sort»} {cs : List ConName} {t u : Term}
    {η : ObservationEnvModel}
    (hObs : s ≠ .data → observeAs ι η s t = observeAs ι η s u)
    (hMeas : ∀ m, m.input = s →
      integerAs ι η (.measure m t) = integerAs ι η (.measure m u))
    (hSee : s = .data → dataSeeG ι η t = dataSeeG ι η u) :
    (fieldRelation s cs none t u).interpret ι η = true := by
  have scalar_refl
      (hs : s = .character ∨ s = .decimal ∨ s = .boolean ∨ s = .string ∨ s = .unit) :
      (observeAs ι η s t).compare .eq (observeAs ι η s u) = true := by
    have hsc : ∀ o : Observation, o.sort = .character ∨ o.sort = .decimal ∨
        o.sort = .boolean ∨ o.sort = .string ∨ o.sort = .unit →
        o.compare .eq o = true := by
      intro o ho
      cases o <;> simp_all [Observation.sort, Observation.compare, Comparison.fromEqLt]
    have ho' := observeAs_hasSort (ι := ι) η s u
    have htu : observeAs ι η s t = observeAs ι η s u := hObs (by
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp)
    rw [htu]
    exact hsc _ (by rw [ho']; exact hs)
  cases s with
  | integer =>
    simp [fieldRelation, Pred.interpret, Pred.atomValue, integerAs, hObs (by decide)]
  | float64 =>
    exact floatFieldRelation_of_observeAs_eq (hObs (by decide))
  | float32 =>
    exact floatFieldRelation_of_observeAs_eq (hObs (by decide))
  | character =>
    have hc := observeAs_hasSort (ι := ι) η .character t
    simp only [fieldRelation, Pred.interpret, Pred.atomValue, Bool.and_eq_true]
    exact ⟨scalar_refl (by simp), by simp [hMeas .characterCode rfl]⟩
  | string =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue, Bool.and_eq_true]
    refine ⟨scalar_refl (by simp), ?_, ?_⟩ <;>
      simp [hMeas .stringBytes rfl, hMeas .stringCharacters rfl]
  | decimal =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue]
    exact scalar_refl (by simp)
  | boolean =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue]
    exact scalar_refl (by simp)
  | unit =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue]
    exact scalar_refl (by simp)
  | list =>
    simp [fieldRelation, Pred.interpret, Pred.atomValue, hMeas .listLength rfl,
      hObs (by decide), Observation.structEq_refl]
  | bytes =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue, hMeas .bytesLength rfl,
      decide_eq_true_eq]
  | map =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue, hMeas .mapSize rfl,
      decide_eq_true_eq]
  | set =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue, hMeas .setSize rfl,
      decide_eq_true_eq]
  | data =>
    simp only [fieldRelation, Pred.interpret, Pred.atomValue, Bool.and_eq_true]
    exact ⟨constructorFieldRelation_of_dataSeeG_eq (hSee rfl),
      by simp [Pred.atomValue, hSee rfl, Observation.structEq_refl]⟩
  | target _ => rfl

/-- 置換像についても反射性が成立する。 -/
theorem valueBindingRelation_refl_sound_at (s : «Sort») (cs : List ConName)
    (u : Term) (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (fieldRelation s cs none u u)).interpret ι η = true := by
  rw [fieldRelation_bind]
  exact fieldRelation_refl_interpret s cs (termBind ν u) η

/-- 関係を追加しても元のcoreを保つ。 -/
theorem valueBindingType_core (a : Ty) (cs : List ConName) (u : Term) :
    (valueBindingType a cs u).core = a.core := by
  unfold valueBindingType
  split
  · exact Ty.core_refineNorm _ _
  · rfl

/-- 項の自己束縛を開くと、外側の元の項との反射的な関係になる。 -/
theorem fieldRelation_open_binding (s : «Sort») (cs : List ConName) (u : Term) :
    (fieldRelation s cs none (.var 0) (termBind (fun i => some (.var (i+1))) u)).open u =
      fieldRelation s cs none u u := by
  simp only [Pred.open, fieldRelation_bind, termBind_var, Option.getD_some, termBind_comp]
  simp only [termBind?, Option.bind_some, termBind_id]

/-- 関係を加えてもsortを変えない。 -/
theorem valueBindingType_sort (a : Ty) (cs : List ConName) (u : Term) :
    (valueBindingType a cs u).sort? = a.sort? := by
  rw [← Ty.sort?_core, valueBindingType_core, Ty.sort?_core]

end Benitoite.Release.Refinement
