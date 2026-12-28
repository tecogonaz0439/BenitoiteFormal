import Benitoite.Release.Refinement.MathReadingCloseMeaning
import Benitoite.Release.Refinement.MathReadingTappMeaning
import Benitoite.Release.Refinement.MathReadingExprMeaning

/-!
# 型引数の篩の局所の値を項に置いて閉じる

`@reflect` の関数の呼出しの型引数の篩は、本体の値の変数（局所）を参照してよい（型付けは型引数に
`WF 0 C.length Γ.length` までを許す）。結果の篩の行の成り立ち（`LogicDefs.ResultHoldsAt`）と呼ばれる側の前提
（`LogicDefs.ArgsPre`）は閉じた型引数の列でしか言えないので、呼出しの型引数の列の証人を、局所の値を項に戻して置いた
閉じた列にする。篩を深く消した列（`Ty.closeRefinements`）と違い、篩の意味を保つので、引数の側と結果の側を同じ列で読める。

- `Observation.toTerm`: 観測を、同じ観測を表す値の項に戻す（観測の各構成子に同じ形の項の構成子がある）。解釈は元の観測で
  （`Observation.interpret_toTerm`）、変数を持たない。
- `Term.noValue`: 値を持たない局所の代わりの項。仮引数の記号の適用で、仮引数の記号が値を持たない記号の意味（表の標準の
  モデル）では解釈が `none` になる（`Term.interpret_noValue`）。値を持たない局所を参照する篩の形を断らずに済む。
- `ObservationEnvModel.closeEnv`: 局所の環境の値を項に置く置換。全ての番号が像を持つので `Pred.interpret_bind` の前提が
  要らず、像の値の環境は元の局所の環境である（`ObservationEnvModel.imageModel_closeEnv`）。
- `Ty.closeValues`: 型の読む位置（篩・リストの要素・data の型引数）の篩の述語の局所の値の変数を置換の項に置き、ほかの位置は
  篩を深く消す。閉じた型は値の変数と継続の型を持たず（`Ty.closeValues_wf`・`Ty.closeValues_ordinary`）、sort は変わらない
  （`Ty.sort?_closeValues`）。数学の意味は、同じ局所の環境で読めば元の型の意味と同じである（`MathMeaning.closeValues_iff`）。
  型引数の列を閉じた列に替えて代入しても、代入した型の意味は変わらない（`MathMeaning.subst_closeValues_iff`）。
- 呼出しの型引数の列の証人: 本体の型付けの呼出しから、閉じた列が閉じていて継続の型を持たず、sort が写しの署名の型引数の
  sort であること（`Surface.HasTypeQ.reflect_typeArgs_closeValues_witness` と開いた本体の型付けの版）。
- 値の置換と数学の意味: 全域の値の置換 `ν` で値の変数を置いた型の意味は、元の型を置換の像の値の環境で読む意味である
  （`MathMeaning.substV_iff`）。系として、値の変数を持たない型の意味は局所の環境によらず（`MathMeaning.env_iff_of_wf`）、
  閉じた型を呼ばれる側の引数の環境で読む意味は、元の型を呼ぶ側の局所の環境で読む意味である
  （`MathMeaning.closeValues_env_iff`）。依存列の最初の仮引数に値を当てた型の意味は、元の型を値の項の解釈を自己に置いた
  環境で読む意味である（`MathMeaning.rawBind_argumentsEnv_iff`・`MathMeaning.bind_argumentsEnv_iff`）。
-/

namespace Benitoite.Release.Refinement

/-! ## 観測を項に戻す -/

mutual
  /-- 観測を、同じ観測を表す値の項に戻す。 -/
  def Observation.toTerm : Observation → Term
    | .integer n => .integer n
    | .character c => .character c
    | .float64 b => .float64 b
    | .float32 b => .float32 b
    | .decimal c s => .decimal c s
    | .boolean b => .boolean b
    | .unitValue => .unitValue
    | .string s => .string s
    | .listValue xs => .listValue (Observation.slotsToTerm xs)
    | .bytesValue xs => .bytesValue xs
    | .mapValue ks vs => .mapValue (Observation.slotsToTerm ks) (Observation.slotsToTerm vs)
    | .setValue xs => .setValue (Observation.slotsToTerm xs)
    | .dataValue c xs => .dataValue c (Observation.slotsToTerm xs)
    | .targetValue bs t => .targetValue bs t
  /-- 観測の欄の列を項の欄の列に戻す（値の無い欄は値の無い欄）。 -/
  def Observation.slotsToTerm : List (Option Observation) → List (Option Term)
    | [] => []
    | none :: xs => none :: Observation.slotsToTerm xs
    | some o :: xs => some o.toTerm :: Observation.slotsToTerm xs
end

mutual
  /-- 戻した項の解釈は、元の観測である。 -/
  theorem Observation.interpret_toTerm (ι : SymbolModel) (η : ObservationEnvModel) :
      (o : Observation) → o.toTerm.interpret ι η = some o
    | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue | .string _
    | .bytesValue _ | .targetValue _ _ => by simp [Observation.toTerm, Term.interpret]
    | .listValue xs => by
      simp only [Observation.toTerm, Term.interpret, Observation.interpretSlots_slotsToTerm ι η xs]
    | .setValue xs => by
      simp only [Observation.toTerm, Term.interpret, Observation.interpretSlots_slotsToTerm ι η xs]
    | .dataValue c xs => by
      simp only [Observation.toTerm, Term.interpret, Observation.interpretSlots_slotsToTerm ι η xs]
    | .mapValue ks vs => by
      simp only [Observation.toTerm, Term.interpret, Observation.interpretSlots_slotsToTerm ι η ks,
        Observation.interpretSlots_slotsToTerm ι η vs]
  theorem Observation.interpretSlots_slotsToTerm (ι : SymbolModel) (η : ObservationEnvModel) :
      (xs : List (Option Observation)) → interpretSlots ι η (Observation.slotsToTerm xs) = xs
    | [] => rfl
    | none :: xs => by
      simp only [Observation.slotsToTerm, interpretSlots_cons, Option.bind_none,
        Observation.interpretSlots_slotsToTerm ι η xs]
    | some o :: xs => by
      simp only [Observation.slotsToTerm, interpretSlots_cons, Option.bind_some, Observation.interpret_toTerm ι η o,
        Observation.interpretSlots_slotsToTerm ι η xs]
end

mutual
  /-- 戻した項は変数を持たないので、値の置換で変わらない。 -/
  theorem Observation.termBind?_toTerm (ν : ObservationEnv) :
      (o : Observation) → termBind? ν o.toTerm = some o.toTerm
    | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue | .string _
    | .bytesValue _ | .targetValue _ _ => rfl
    | .listValue xs => by
      simp only [Observation.toTerm, termBind?, Observation.bindSlots_slotsToTerm ν xs]
    | .setValue xs => by
      simp only [Observation.toTerm, termBind?, Observation.bindSlots_slotsToTerm ν xs]
    | .dataValue c xs => by
      simp only [Observation.toTerm, termBind?, Observation.bindSlots_slotsToTerm ν xs]
    | .mapValue ks vs => by
      simp only [Observation.toTerm, termBind?, Observation.bindSlots_slotsToTerm ν ks,
        Observation.bindSlots_slotsToTerm ν vs]
  theorem Observation.bindSlots_slotsToTerm (ν : ObservationEnv) :
      (xs : List (Option Observation)) → bindSlots ν (Observation.slotsToTerm xs) = Observation.slotsToTerm xs
    | [] => rfl
    | none :: xs => by
      simp only [Observation.slotsToTerm, bindSlots, slotBind, Observation.bindSlots_slotsToTerm ν xs]
    | some o :: xs => by
      simp only [Observation.slotsToTerm, bindSlots, slotBind, Observation.termBind?_toTerm ν o,
        Observation.bindSlots_slotsToTerm ν xs]
end

mutual
  /-- 戻した項は変数を持たない。 -/
  theorem Observation.toTerm_closed {P : Nat → Prop} : (o : Observation) → o.toTerm.VarsIn P
    | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue | .string _
    | .bytesValue _ | .targetValue _ _ => trivial
    | .listValue xs | .setValue xs | .dataValue _ xs => Observation.slotsToTerm_closed xs
    | .mapValue ks vs => ⟨Observation.slotsToTerm_closed ks, Observation.slotsToTerm_closed vs⟩
  theorem Observation.slotsToTerm_closed {P : Nat → Prop} : (xs : List (Option Observation)) →
      varsInSlots P (Observation.slotsToTerm xs)
    | [] => trivial
    | none :: xs => ⟨trivial, Observation.slotsToTerm_closed xs⟩
    | some o :: xs => ⟨Observation.toTerm_closed o, Observation.slotsToTerm_closed xs⟩
end

/-! ## 値の無い局所の代わりの項 -/

/-- 値を持たない項: 仮引数の記号（`.param 0`）の、結果が観測を持たない引数の無い適用。仮引数の記号が値を持たない
記号の意味（`SymbolModel.FitsFuel.param` と同じ条件。表の標準のモデルが満たす）では、解釈は `none` である。 -/
def Term.noValue : Term := .app (.param 0) ⟨[], .unobserved, none, []⟩ []

theorem Term.interpret_noValue {ι : SymbolModel} (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (η : ObservationEnvModel) : Term.noValue.interpret ι η = none := by
  simp [Term.noValue, Term.interpret, SymbolModel.applyRef, SortSlot.resolve, Observation.alignTo, symArgs, hpar]

theorem Term.termBind?_noValue (ν : ObservationEnv) : termBind? ν Term.noValue = some Term.noValue := rfl

theorem Term.noValue_closed {P : Nat → Prop} : Term.noValue.VarsIn P := trivial

/-! ## 局所の値を項に置く置換 -/

/-- 観測の有無に応じた項: 観測は戻した項、値の無いものは `Term.noValue`。 -/
def Observation.termOf : Option Observation → Term
  | some o => o.toTerm
  | none => Term.noValue

theorem Observation.interpret_termOf {ι : SymbolModel} (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (η : ObservationEnvModel) : (x : Option Observation) → (Observation.termOf x).interpret ι η = x
  | some o => Observation.interpret_toTerm ι η o
  | none => Term.interpret_noValue hpar η

theorem Observation.termBind?_termOf (ν : ObservationEnv) :
    (x : Option Observation) → termBind? ν (Observation.termOf x) = some (Observation.termOf x)
  | some o => Observation.termBind?_toTerm ν o
  | none => Term.termBind?_noValue ν

theorem Observation.termOf_closed {P : Nat → Prop} : (x : Option Observation) → (Observation.termOf x).VarsIn P
  | some o => Observation.toTerm_closed o
  | none => Term.noValue_closed

/-- 局所の環境の値を項に置く置換（全ての番号が像を持つ）。 -/
def ObservationEnvModel.closeEnv (η : ObservationEnvModel) : ObservationEnv :=
  fun j => some (Observation.termOf (η j))

/-- 置換の像の値の環境は、元の局所の環境である。 -/
theorem ObservationEnvModel.imageModel_closeEnv {ι : SymbolModel} (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (η η' : ObservationEnvModel) : (η.closeEnv).imageModel ι η' = η := by
  funext j
  simp [ObservationEnv.imageModel, ObservationEnvModel.closeEnv, Observation.interpret_termOf hpar]

/-- 自己の束縛の下でも、像の値の環境は自己を置いた元の局所の環境である。 -/
theorem ObservationEnvModel.imageModel_upValues_closeEnv {ι : SymbolModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (η η' : ObservationEnvModel) (o : Option Observation) :
    (upValues η.closeEnv).imageModel ι (η'.withSelf o) = η.withSelf o := by
  funext j
  cases j with
  | zero => simp [ObservationEnv.imageModel, upValues, Term.interpret, ObservationEnvModel.withSelf]
  | succ j =>
    have hb : termBind (fun j => some (.var (j + 1))) (Observation.termOf (η j)) = Observation.termOf (η j) := by
      simp only [termBind, Observation.termBind?_termOf, Option.getD_some]
    simp [ObservationEnv.imageModel, upValues, ObservationEnvModel.closeEnv, hb, Observation.interpret_termOf hpar,
      ObservationEnvModel.withSelf]

theorem ObservationEnvModel.upValues_closeEnv_isSome (η : ObservationEnvModel) (i : Nat) :
    (upValues η.closeEnv i).isSome = true := by
  cases i <;> simp [upValues, ObservationEnvModel.closeEnv]

/-- 自己の束縛の下で局所の値を項に置いた述語は、自己を置いた元の局所の環境で読む述語と同じ値になる。 -/
theorem Pred.interpret_closeEnv {ι : SymbolModel} (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (η η' : ObservationEnvModel) (o : Option Observation) (p : Pred) :
    (predBind (upValues η.closeEnv) p).interpret ι (η'.withSelf o) = p.interpret ι (η.withSelf o) := by
  rw [Pred.interpret_bind (Pred.readVarsIn_all (ObservationEnvModel.upValues_closeEnv_isSome η) p),
    ObservationEnvModel.imageModel_upValues_closeEnv hpar]

/-! ## 型引数の篩の局所の値を項に置いて閉じる -/

theorem Pred.conjuncts_predBind (ν : ObservationEnv) (p : Pred) :
    (predBind ν p).conjuncts = p.conjuncts.map (predBind ν) := by
  induction p <;> simp [predBind, Pred.conjuncts, *]

mutual
  /-- 型の読む位置（篩・リストの要素・data の型引数）の篩の述語の局所の値の変数を置換 `ν` の項に置き、ほかの位置の
  型は篩を深く消す（`Ty.closeRefinements`）。 -/
  def Ty.closeValues (ν : ObservationEnv) : Ty → Ty
    | .refined a p => .refined (Ty.closeValues ν a) (predBind (upValues ν) p)
    | .list a => .list (Ty.closeValues ν a)
    | .data d as => .data d (Ty.closeValuesList ν as)
    | .base b => Ty.closeRefinements (.base b)
    | .opaque o ix => Ty.closeRefinements (.opaque o ix)
    | .fn ns ps r e => Ty.closeRefinements (.fn ns ps r e)
    | .tvar i => Ty.closeRefinements (.tvar i)
    | .reference a => Ty.closeRefinements (.reference a)
    | .lazy a => Ty.closeRefinements (.lazy a)
    | .cont b t e => Ty.closeRefinements (.cont b t e)
    | .map a b => Ty.closeRefinements (.map a b)
    | .set a => Ty.closeRefinements (.set a)
    | .bytes => Ty.closeRefinements .bytes
    | .dict cl a => Ty.closeRefinements (.dict cl a)
    | .tapp i as => Ty.closeRefinements (.tapp i as)
    | .ctor φ => Ty.closeRefinements (.ctor φ)
    | .dependentFn t => Ty.closeRefinements (.dependentFn t)
    | .external x as => Ty.closeRefinements (.external x as)
    | .scoped o k ix => Ty.closeRefinements (.scoped o k ix)
    | .pathBases => Ty.closeRefinements .pathBases
    | .scopePattern k => Ty.closeRefinements (.scopePattern k)
  def Ty.closeValuesList (ν : ObservationEnv) : List Ty → List Ty
    | [] => []
    | a :: as => Ty.closeValues ν a :: Ty.closeValuesList ν as
end

theorem Ty.closeValuesList_eq_map (ν : ObservationEnv) :
    (as : List Ty) → Ty.closeValuesList ν as = as.map (Ty.closeValues ν)
  | [] => rfl
  | a :: as => by simp [Ty.closeValuesList, Ty.closeValuesList_eq_map ν as]

/-- 閉じた型の sort は元の型の sort である。 -/
theorem Ty.sort?_closeValues (ν : ObservationEnv) : (a : Ty) → (a.closeValues ν).sort? = a.sort?
  | .refined a _ => by simp only [Ty.closeValues, Ty.sort?]; exact Ty.sort?_closeValues ν a
  | .list _ | .data .. => rfl
  | .base _ | .opaque .. | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _ | .bytes
  | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases | .scopePattern _ => by
    simp only [Ty.closeValues]; exact Ty.sort?_closeRefinements _

theorem Ty.typeArgSorts_closeValues (ν : ObservationEnv) (ts : List Ty) :
    Ty.typeArgSorts (ts.map (Ty.closeValues ν)) = Ty.typeArgSorts ts := by
  simp [Ty.typeArgSorts, Ty.sort?_closeValues]

/-- 閉じた型は継続の型を持たない。 -/
theorem Ty.closeValues_notContCore (ν : ObservationEnv) : (a : Ty) → (a.closeValues ν).NotContCore
  | .refined a _ => by
    intro b t e h
    simp only [Ty.closeValues, Ty.core] at h
    exact Ty.closeValues_notContCore ν a b t e h
  | .list _ | .data .. => by intro b t e h; simp [Ty.closeValues, Ty.core] at h
  | .base _ | .opaque .. | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _ | .bytes
  | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases | .scopePattern _ => by
    simp only [Ty.closeValues]; exact Ty.closeRefinements_ordinary _

theorem Ty.closeValues_ordinary (ν : ObservationEnv) (a : Ty) : (a.closeValues ν).Ordinary :=
  Ty.closeValues_notContCore ν a

/-- 自己の束縛の下で像が閉じた項なら、述語は自己だけを読む。 -/
theorem Pred.wf_upValues_closed {ν : ObservationEnv} (hν : ∀ i u, ν i = some u → termWF 0 u) {nv : Nat}
    {p : Pred} (h : p.WF (nv + 1)) : (predBind (upValues ν) p).WF 1 := by
  refine Pred.wf_bind h _ (fun i _ u hu => ?_)
  cases i with
  | zero => simp only [upValues, Option.some.injEq] at hu; subst hu; simp [termWF, Term.VarsIn]
  | succ i =>
    simp only [upValues, Option.map_eq_some_iff] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact termWF_bind (hν i t ht) _ (fun j hj => absurd hj (Nat.not_lt_zero j))

mutual
  /-- 像が閉じた項の置換で閉じた型は、値の変数を持たない。 -/
  theorem Ty.closeValues_wf {ν : ObservationEnv} (hν : ∀ i u, ν i = some u → termWF 0 u) {nr nt nv : Nat} :
      (a : Ty) → a.WF nr nt nv → (a.closeValues ν).WF nr nt 0
    | .refined a _, h => ⟨Ty.closeValues_wf hν a h.1, Pred.wf_upValues_closed hν h.2.1,
        Ty.closeValues_notContCore ν a⟩
    | .list a, h => by simp only [Ty.closeValues, Ty.WF] at h ⊢; exact Ty.closeValues_wf hν a h
    | .data _ as, h => by simp only [Ty.closeValues, Ty.WF] at h ⊢; exact Ty.closeValuesList_wf hν as h
    | .base _, h | .opaque .., h | .fn .., h | .tvar _, h | .reference _, h | .lazy _, h | .cont .., h | .map .., h
    | .set _, h | .bytes, h | .dict .., h | .tapp .., h | .ctor _, h | .dependentFn _, h | .external .., h
    | .scoped .., h | .pathBases, h | .scopePattern _, h => by
      simp only [Ty.closeValues]; exact Ty.closeRefinements_wf _ h
  theorem Ty.closeValuesList_wf {ν : ObservationEnv} (hν : ∀ i u, ν i = some u → termWF 0 u) {nr nt nv : Nat} :
      (as : List Ty) → Ty.WFList nr nt nv as → Ty.WFList nr nt 0 (Ty.closeValuesList ν as)
    | [], _ => trivial
    | a :: as, h => ⟨Ty.closeValues_wf hν a h.1, Ty.closeValuesList_wf hν as h.2⟩
end

theorem ObservationEnvModel.closeEnv_closed (η : ObservationEnvModel) :
    ∀ i u, η.closeEnv i = some u → termWF 0 u := by
  intro i u hu
  simp only [ObservationEnvModel.closeEnv, Option.some.injEq] at hu
  subst hu
  exact Observation.termOf_closed (η i)

mutual
  /-- 局所の値を項に置いて閉じた型の数学の意味は、元の型の意味と同じである（同じ局所の環境で読む）。 -/
  theorem MathMeaning.closeValues_eqUpTo {cons : ConName → Option ConDecl} {ι : SymbolModel}
      {η : ObservationEnvModel} (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
      (n : Nat) : (a : Ty) → MathMeaning.EqUpTo cons ι η n a (a.closeValues η.closeEnv)
    | .refined b p => fun o ho => by
      simp only [Ty.closeValues]
      rw [MathMeaning.refined_iff, MathMeaning.refined_iff, Pred.conjuncts_predBind]
      refine and_congr (MathMeaning.closeValues_eqUpTo hread hpar n b o ho) ?_
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Pred.interpret_closeEnv hpar]
    | .list b => by simp only [Ty.closeValues]; exact (MathMeaning.closeValues_eqUpTo hread hpar n b).list
    | .data d as => by
      simp only [Ty.closeValues]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.closeValuesList_eqUpTo hread hpar n as)
    | .base _ | .opaque .. | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _ | .bytes
    | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases | .scopePattern _ => by
      first
      | (cases ‹BaseTy› <;> exact MathMeaning.EqUpTo.of_sort (by simp [Ty.closeValues, Ty.closeRefinements])
          (by simp [Ty.sort?]) (by simp [Ty.sort?])
          (by simp [Ty.refinementPredicates]) (by simp [Ty.closeValues, Ty.closeRefinements, Ty.refinementPredicates]))
      | exact MathMeaning.EqUpTo.of_sort (by rw [Ty.sort?_closeValues]) (by simp [Ty.sort?]) (by simp [Ty.sort?])
          (by simp [Ty.refinementPredicates])
          (by simp [Ty.closeValues, Ty.closeRefinements, Ty.closedStandIn, Ty.refinementPredicates])
  theorem MathMeaning.closeValuesList_eqUpTo {cons : ConName → Option ConDecl} {ι : SymbolModel}
      {η : ObservationEnvModel} (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
      (n : Nat) : (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n as (Ty.closeValuesList η.closeEnv as)
    | [] => ⟨rfl, fun i A B hA _ => by simp at hA⟩
    | a :: as => by
      simp only [Ty.closeValuesList]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.closeValues_eqUpTo hread hpar n a)
        (MathMeaning.closeValuesList_eqUpTo hread hpar n as)
end

theorem MathMeaning.closeValues_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (a : Ty)
    (o : Option Observation) : MathMeaning cons ι η a o ↔ MathMeaning cons ι η (a.closeValues η.closeEnv) o :=
  MathMeaning.closeValues_eqUpTo hread hpar _ a o (Nat.le_refl _)

/-- 型引数の列の局所の値を項に置いて閉じた列で代入した型の数学の意味は、元の列で代入した型の意味と同じである（同じ
局所の環境で読む。代入される型は読む位置に型変数の適用を持たない）。 -/
theorem MathMeaning.subst_closeValues_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {As : List Ty} (f : Ty)
    (hf : f.ReadPredsAt (fun _ _ => True)) (o : Option Observation) :
    MathMeaning cons ι η (f.subst As []) o ↔ MathMeaning cons ι η (f.subst (As.map (Ty.closeValues η.closeEnv)) []) o := by
  have hl := MathMeaning.closeValuesList_eqUpTo (η := η) hread hpar (Observation.optSizeOpt o) As
  rw [Ty.closeValuesList_eq_map] at hl
  exact MathMeaning.subst_congr hread _ hl f hf o (Nat.le_refl _)

/-! ## 呼出しの型引数の列の証人 -/

/-- 呼ぶ側の閉じた型引数を代入した型引数の列の、局所の値を項に置いて閉じた列は、閉じていて、継続の型を持たない（型引数が
本体の値の変数を参照してよい）。 -/
theorem typeArgs_closeValues_closed {nt nv : Nat} {ts as : List Ty} (hl : ts.length = nt)
    (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary) (has : ∀ a ∈ as, a.WF 0 nt nv)
    (η : ObservationEnvModel) :
    (∀ t ∈ (as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv), t.WF 0 0 0) ∧
      (∀ t ∈ (as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv), t.Ordinary) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hw : (a.subst ts []).WF 0 0 nv :=
      Ty.subst_wf ts [] (fun t ht => (hts t ht).weaken (Nat.le_refl 0) (Nat.zero_le nv))
        (by intro e he; cases he) hto a (by rw [hl]; exact has a ha)
    exact Ty.closeValues_wf (ObservationEnvModel.closeEnv_closed η) _ hw
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeValues_ordinary _ b

/-- 本体の型付けの名前付き関数の呼出しから、読む位置の呼出しの前提 `CallArgsPre` の型引数の列の証人
`(as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv)` の三つの欄（閉じていること、継続の型を持たないこと、sort が
写しの署名の型引数の sort であること）を得る。 -/
theorem Surface.HasTypeQ.reflect_typeArgs_closeValues_witness {U : ReflectUniverse} {d : Surface.FunDecl}
    (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins} {opPrim : Surface.OpPrim}
    {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Surface.Position}
    {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.HasTypeQ D B opPrim Q Δ d.tparams Γ Φ R p (.call (.funName f as es xs) labels positions args) b ε)
    {ts : List Ty} (hl : ts.length = d.tparams.length) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (η : ObservationEnvModel) :
    (∀ t ∈ (as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv), t.WF 0 0 0) ∧
      (∀ t ∈ (as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv), t.Ordinary) ∧
      ∀ (ι : SymbolModel) (args : List ErasedTy) (res : ErasedTy),
        Ty.typeArgSorts ((as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv)) =
          (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) := by
  obtain ⟨_, hwf, hres⟩ := h.reflect_typeArgs_of_call hsig
  obtain ⟨hw, ho⟩ := typeArgs_closeValues_closed hl hts hto (fun a ha => (hwf a ha).1) η
  exact ⟨hw, ho, fun ι args res => by rw [Ty.typeArgSorts_closeValues, hres ι ts args res]⟩

/-- 開いた本体の型付けで範囲の文脈が空の版。 -/
theorem Surface.OpenSurface.HasTypeQ.reflect_typeArgs_closeValues_witness_nil {U : ReflectUniverse}
    {d : Surface.FunDecl} (hsig : d.reflectSignatureOk U = true) {D : Surface.Declarations} {B : Builtins}
    {opPrim : Surface.OpPrim} {Q : NoFailCtx} {Δ : Surface.BuilderCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Surface.Position} {f : FunName} {as : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Surface.Exprs} {b : Ty} {ε : Eff}
    (h : Surface.OpenSurface.HasTypeQ D B [] opPrim Q Δ d.tparams Γ Φ R p
      (.call (.funName f as es xs) labels positions args) b ε)
    {ts : List Ty} (hl : ts.length = d.tparams.length) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (η : ObservationEnvModel) :
    (∀ t ∈ (as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv), t.WF 0 0 0) ∧
      (∀ t ∈ (as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv), t.Ordinary) ∧
      ∀ (ι : SymbolModel) (args : List ErasedTy) (res : ErasedTy),
        Ty.typeArgSorts ((as.map (·.subst ts [])).map (Ty.closeValues η.closeEnv)) =
          (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) := by
  obtain ⟨_, hwf, hres⟩ := h.reflect_typeArgs_of_call_nil hsig
  obtain ⟨hw, ho⟩ := typeArgs_closeValues_closed hl hts hto (fun a ha => (hwf a ha).1) η
  exact ⟨hw, ho, fun ι args res => by rw [Ty.typeArgSorts_closeValues, hres ι ts args res]⟩

/-- 表の標準のモデルは、仮引数の記号に値を持たせない（型変数の割当を替えても同じ）。 -/
theorem LogicDefs.standardModel_withTypeArgs_param (L : LogicDefs) (τs : List (Option «Sort»)) :
    ∀ σs os, (L.standardModel.withTypeArgs τs).apply (.param 0) σs os = none := fun _ _ => rfl


/-! ## 値の置換と数学の意味 -/

/-- 自己の束縛の下の置換の像の値の環境は、自己を置いた像の値の環境である。 -/
theorem ObservationEnv.imageModel_upValues_withSelf (ι : SymbolModel) (ν : ObservationEnv) (η : ObservationEnvModel)
    (o : Option Observation) : (upValues ν).imageModel ι (η.withSelf o) = (ν.imageModel ι η).withSelf o := by
  funext j
  cases j with
  | zero => simp [ObservationEnv.imageModel, upValues, Term.interpret, ObservationEnvModel.withSelf]
  | succ j =>
    simp only [ObservationEnv.imageModel, upValues, ObservationEnvModel.withSelf]
    cases ν j with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.bind_some, termBind]
      rw [Term.interpret_rename_model t (fun i => i + 1) (η.withSelf o)]
      rfl

theorem upValues_isSome {ν : ObservationEnv} (hν : ∀ i, (ν i).isSome = true) : ∀ i, (upValues ν i).isSome = true
  | 0 => rfl
  | i + 1 => by simp only [upValues, Option.isSome_map]; exact hν i

/-- 篩の述語の列の値の置換。 -/
theorem Ty.predicates_rawSubstV (ν : ObservationEnv) :
    (a : Ty) → (a.rawSubstV ν).refinementPredicates = a.refinementPredicates.map (predBind (upValues ν))
  | .refined a p => by
    simp only [Ty.rawSubstV, Ty.refinementPredicates, List.map_append, Ty.predicates_rawSubstV ν a,
      Pred.conjuncts_predBind]
  | .base _ | .opaque .. | .data .. | .list _ | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map ..
  | .set _ | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => by simp [Ty.rawSubstV, Ty.refinementPredicates]

theorem Ty.sort?_rawSubstV (ν : ObservationEnv) (a : Ty) : (a.rawSubstV ν).sort? = a.sort? :=
  Ty.sort?_eq_of_observationType (Ty.observationType_rawSubstV a ν)

theorem Ty.sort?_norm_cv (a : Ty) : a.norm.sort? = a.sort? := by
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact Ty.sort?_norm_cv a
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

theorem MathMeaning.iff_mk {cons ι η a o} : MathMeaning cons ι η a o ↔
    MathShape cons ι η a.norm.core o ∧ ∀ p ∈ a.norm.refinementPredicates, p.interpret ι (η.withSelf o) = true :=
  ⟨fun h => by cases h with | mk hs hp => exact ⟨hs, hp⟩, fun ⟨hs, hp⟩ => .mk hs hp⟩

/-- data でもリストでもない sort の型の形は、sort だけを読む（環境によらない）。 -/
theorem MathShape.other_iff {cons ι η T o} (hd : T.sort? ≠ some .data) (hl : T.sort? ≠ some .list) :
    MathShape cons ι η T o ↔ (T.sort? = none ∨ ∃ ob s, o = some ob ∧ T.sort? = some s ∧ ob.sort = s) := by
  constructor
  · intro h
    cases h with
    | unobserved h0 => exact .inl h0
    | sorted h0 _ _ hob => exact .inr ⟨_, _, rfl, h0, hob⟩
    | data => simp [Ty.sort?] at hd
    | list => simp [Ty.sort?] at hl
  · rintro (h0 | ⟨ob, s, rfl, h0, hob⟩)
    · exact .unobserved h0
    · exact .sorted h0 (by rintro rfl; exact hd h0) (by rintro rfl; exact hl h0) hob

theorem MathShape.sort_iff {cons ι η₁ η₂ T U o} (hs : T.sort? = U.sort?) (hd : U.sort? ≠ some .data)
    (hl : U.sort? ≠ some .list) : MathShape cons ι η₁ T o ↔ MathShape cons ι η₂ U o := by
  rw [MathShape.other_iff (hs ▸ hd) (hs ▸ hl), MathShape.other_iff hd hl, hs]

theorem MathShape.list_iff {cons ι η X o} : MathShape cons ι η (.list X) o ↔
    ∃ xs, o = some (.listValue xs) ∧ MathMeaningEach cons ι η X xs := by
  constructor
  · intro h
    generalize he : Ty.list X = t at h
    cases h with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 _ hl _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hl
    | data => cases he
    | list hx => cases he; exact ⟨_, rfl, hx⟩
  · rintro ⟨xs, rfl, hx⟩
    exact .list hx

theorem MathShape.data_iff {cons ι η d ts o} : MathShape cons ι η (.data d ts) o ↔
    ∃ c fs cd, o = some (.dataValue c fs) ∧ cons c = some cd ∧ cd.data = d ∧ cd.ntys = ts.length ∧
      (∀ a ∈ cd.args, a.WF 0 cd.ntys 0) ∧ MathMeanings cons ι η (cd.args.map (Ty.subst ts [])) fs := by
  constructor
  · intro h
    generalize he : Ty.data d ts = t at h
    cases h with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hd
    | list => cases he
    | data hc hd hn hw hf => cases he; exact ⟨_, _, _, rfl, hc, hd, hn, hw, hf⟩
  · rintro ⟨c, fs, cd, rfl, hc, hd, hn, hw, hf⟩
    exact .data hc hd hn hw hf

theorem MathMeanings.map_iff {cons ι η₁ η₂} {F G : Ty → Ty} :
    (gs : List Ty) → (os : List (Option Observation)) →
      (∀ g ∈ gs, ∀ o ∈ os, (MathMeaning cons ι η₁ (F g) o ↔ MathMeaning cons ι η₂ (G g) o)) →
      (MathMeanings cons ι η₁ (gs.map F) os ↔ MathMeanings cons ι η₂ (gs.map G) os)
  | [], [], _ => ⟨fun _ => .nil, fun _ => .nil⟩
  | g :: gs, o :: os, f => by
    have ih := MathMeanings.map_iff gs os (fun g' hg o' ho => f g' (List.mem_cons_of_mem _ hg) o'
      (List.mem_cons_of_mem _ ho))
    have h0 := f g List.mem_cons_self o List.mem_cons_self
    constructor
    · intro h; cases h with | cons h hs => exact .cons (h0.mp h) (ih.mp hs)
    · intro h; cases h with | cons h hs => exact .cons (h0.mpr h) (ih.mpr hs)
  | [], _ :: _, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem MathMeaningEach.iff_of_mem {cons ι η₁ η₂ a b} :
    (xs : List (Option Observation)) → (∀ o ∈ xs, (MathMeaning cons ι η₁ a o ↔ MathMeaning cons ι η₂ b o)) →
      (MathMeaningEach cons ι η₁ a xs ↔ MathMeaningEach cons ι η₂ b xs)
  | [], _ => ⟨fun _ => .nil, fun _ => .nil⟩
  | o :: os, f => by
    have ih := MathMeaningEach.iff_of_mem os (fun o' ho' => f o' (List.mem_cons_of_mem _ ho'))
    have h0 := f o List.mem_cons_self
    constructor
    · intro h; cases h with | cons h hs => exact .cons (h0.mp h) (ih.mp hs)
    · intro h; cases h with | cons h hs => exact .cons (h0.mpr h) (ih.mpr hs)

/-- `MathMeaning.rawSubstV_iff` の言明（大きさ `n` の段）。 -/
def MathMeaning.RawSubstVAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (n : Nat) : Prop :=
  ∀ (a : Ty) (o : Option Observation), Observation.optSizeOpt o ≤ n →
    (MathMeaning cons ι η (a.rawSubstV ν) o ↔ MathMeaning cons ι (ν.imageModel ι η) a o)

/-- 型の値の変数を全域の置換 `ν` の項で置いた型の数学の意味は、元の型を置換の像の値の環境で読む意味である。 -/
theorem MathMeaning.rawSubstV_at {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ν : ObservationEnv} (hν : ∀ i, (ν i).isSome = true) : (n : Nat) → MathMeaning.RawSubstVAt cons ι η ν n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a o ho
  rw [MathMeaning.iff_mk, MathMeaning.iff_mk]
  have hp : (∀ p ∈ (a.rawSubstV ν).norm.refinementPredicates, p.interpret ι (η.withSelf o) = true) ↔
      ∀ p ∈ a.norm.refinementPredicates, p.interpret ι ((ν.imageModel ι η).withSelf o) = true := by
    rw [Ty.predicates_norm, Ty.predicates_norm, Ty.predicates_rawSubstV]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun q _ => ?_
    rw [Pred.interpret_bind (Pred.readVarsIn_all (upValues_isSome hν) q),
      ObservationEnv.imageModel_upValues_withSelf]
  refine and_congr ?_ hp
  rw [Ty.core_norm, Ty.core_norm, Ty.core_rawSubstV]
  have hnr := Ty.core_not_refined a
  generalize a.core = c at hnr
  cases c with
  | refined b p => exact absurd rfl (hnr b p)
  | list b =>
    simp only [Ty.rawSubstV, Ty.norm]
    rw [MathShape.list_iff, MathShape.list_iff]
    refine exists_congr fun xs => and_congr_right fun hxs => ?_
    subst hxs
    refine MathMeaningEach.iff_of_mem xs fun x hx => ?_
    rw [MathMeaning.norm_iff, MathMeaning.norm_iff]
    exact ih _ (Nat.lt_of_lt_of_le (Observation.optSizeOpt_lt_list hx) ho) b x (Nat.le_refl _)
  | data d ts =>
    simp only [Ty.rawSubstV, Ty.norm]
    rw [MathShape.data_iff, MathShape.data_iff]
    refine exists_congr fun c => exists_congr fun fs => exists_congr fun cd => ?_
    constructor
    · rintro ⟨rfl, hc, hd, hn, hw, hf⟩
      refine ⟨rfl, hc, hd, by simpa [Ty.normTys_eq_map, substVTys_eq_map] using hn, hw, ?_⟩
      refine (MathMeanings.map_iff cd.args fs fun g hg x hx => ?_).mp hf
      rw [← bindDataArgs_eq_norm, ← Ty.substV_subst_closed (hw g hg), Ty.subst_norm_images]
      simp only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind]
      rw [MathMeaning.norm_iff]
      exact ih _ (Nat.lt_of_lt_of_le (Observation.optSizeOpt_lt_data hx) ho) _ x (Nat.le_refl _)
    · rintro ⟨rfl, hc, hd, hn, hw, hf⟩
      refine ⟨rfl, hc, hd, by simpa [Ty.normTys_eq_map, substVTys_eq_map] using hn, hw, ?_⟩
      refine (MathMeanings.map_iff cd.args fs fun g hg x hx => ?_).mpr hf
      rw [← bindDataArgs_eq_norm, ← Ty.substV_subst_closed (hw g hg), Ty.subst_norm_images]
      simp only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind]
      rw [MathMeaning.norm_iff]
      exact ih _ (Nat.lt_of_lt_of_le (Observation.optSizeOpt_lt_data hx) ho) _ x (Nat.le_refl _)
  | _ =>
    refine MathShape.sort_iff (by rw [Ty.sort?_norm_cv, Ty.sort?_rawSubstV, Ty.sort?_norm_cv]) ?_ ?_ <;>
      rw [Ty.sort?_norm_cv] <;> (first | (rename_i b; cases b <;> simp [Ty.sort?]; done) | simp [Ty.sort?])

theorem MathMeaning.rawSubstV_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ν : ObservationEnv} (hν : ∀ i, (ν i).isSome = true) (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.rawSubstV ν) o ↔ MathMeaning cons ι (ν.imageModel ι η) a o :=
  MathMeaning.rawSubstV_at hν _ a o (Nat.le_refl _)

theorem MathMeaning.substV_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ν : ObservationEnv} (hν : ∀ i, (ν i).isSome = true) (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.substV ν) o ↔ MathMeaning cons ι (ν.imageModel ι η) a o := by
  have he : a.substV ν = (a.rawSubstV ν).norm := by
    simp only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind]
  rw [he, MathMeaning.norm_iff]
  exact MathMeaning.rawSubstV_iff hν a o

theorem ObservationEnvModel.closeEnv_isSome (η : ObservationEnvModel) : ∀ i, (η.closeEnv i).isSome = true :=
  fun _ => rfl

/-- 値の変数を持たない型の数学の意味は、局所の環境によらない（仮引数の記号が値を持たない記号の意味で）。 -/
theorem MathMeaning.env_iff_of_wf {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {nr nt : Nat} {a : Ty} (ha : a.WF nr nt 0)
    (η₁ η₂ : ObservationEnvModel) (o : Option Observation) :
    MathMeaning cons ι η₁ a o ↔ MathMeaning cons ι η₂ a o := by
  rw [← MathMeaning.norm_iff a o, ← Ty.substV_of_wf_zero ha η₂.closeEnv,
    MathMeaning.substV_iff (ObservationEnvModel.closeEnv_isSome η₂),
    ObservationEnvModel.imageModel_closeEnv hpar]

/-- 局所の値を項に置いて閉じた型を別の局所の環境（呼ばれる側の引数の環境など）で読む意味は、元の型を元の局所の環境で読む
意味である。 -/
theorem MathMeaning.closeValues_env_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {nr nt nv : Nat} {a : Ty}
    (ha : a.WF nr nt nv) (η η' : ObservationEnvModel) (o : Option Observation) :
    MathMeaning cons ι η a o ↔ MathMeaning cons ι η' (a.closeValues η.closeEnv) o := by
  rw [MathMeaning.closeValues_iff hread hpar a o]
  exact MathMeaning.env_iff_of_wf hpar (Ty.closeValues_wf (ObservationEnvModel.closeEnv_closed η) a ha) η η' o

/-- 値の列の置換で値の変数を置いた型（`valEnv` の生の代入）の数学の意味は、元の型を置換の像の値の環境で読む意味である
（全ての値が項に写る場合）。 -/
theorem MathMeaning.rawBind_valEnv_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {σ : Nat → Val} (hσ : ∀ i, ((σ i).toTerm?).isSome = true) (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.rawBind (valEnv σ)) o ↔
      MathMeaning cons ι (ObservationEnv.imageModel ι η (fun i => (σ i).toTerm?)) a o := by
  have he : a.rawBind (valEnv σ) = a.rawSubstV (fun i => (σ i).toTerm?) := by
    rw [Ty.rawSubstV_eq_rawBind]; rfl
  rw [he]
  exact MathMeaning.rawSubstV_iff hσ a o

/-- 依存列の最初の仮引数に値を当てる代入（`Tel.argumentsEnv`）をした型の数学の意味は、元の型を、値の項の解釈を自己に
置いた環境で読む意味である。 -/
theorem MathMeaning.rawBind_argumentsEnv_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {v : Val} {u : Term} (hv : v.toTerm? = some u) (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.rawBind (Tel.argumentsEnv v)) o ↔ MathMeaning cons ι (η.withSelf (u.interpret ι η)) a o := by
  unfold Tel.argumentsEnv
  refine (MathMeaning.rawBind_valEnv_iff ?_ a o).trans ?_
  · intro i
    cases i with
    | zero => simp [hv]
    | succ j => rfl
  · have hm : ∀ σ : Nat → Val, σ 0 = v → (∀ j, σ (j + 1) = .var j) →
        ObservationEnv.imageModel ι η (fun i => (σ i).toTerm?) = η.withSelf (u.interpret ι η) := by
      intro σ h0 hs
      funext i
      cases i with
      | zero => simp [ObservationEnv.imageModel, h0, hv, ObservationEnvModel.withSelf]
      | succ j => simp [ObservationEnv.imageModel, hs, Val.toTerm?, Term.interpret, ObservationEnvModel.withSelf]
    rw [hm _ rfl (fun _ => rfl)]

/-- 正規形を取る代入（`Ty.bind`）の版。 -/
theorem MathMeaning.bind_argumentsEnv_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {v : Val} {u : Term} (hv : v.toTerm? = some u) (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.bind (Tel.argumentsEnv v)) o ↔ MathMeaning cons ι (η.withSelf (u.interpret ι η)) a o := by
  rw [Ty.bind, MathMeaning.norm_iff]
  exact MathMeaning.rawBind_argumentsEnv_iff hv a o

end Benitoite.Release.Refinement
