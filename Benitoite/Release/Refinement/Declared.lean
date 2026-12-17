import Benitoite.Release.Refinement.Kinds
import Benitoite.Release.Refinement.ValueClosed
import Benitoite.Release.Refinement.ObservationType

/-!
# 観測する欄と名目の宣言の照合

有限の FieldRef 自身を証拠とせず、受け手の型と宣言表の欄型を読む。
欄の観測では型引数の変性による対応も読む。モジュールの可視性はこの表からは検査しない。
-/
namespace Benitoite.Release.Refinement

/-- 観測の型が型変数か型変数の適用である型。代入でほかの型になりうるので、構成子の値の欄では変数の型と照らす。 -/
def Ty.ObsFlexible (a : Ty) : Prop :=
  match a.observationType with
  | .tvar _ | .tapp _ _ => True
  | _ => False

instance (a : Ty) : Decidable a.ObsFlexible := by
  unfold Ty.ObsFlexible; split <;> infer_instance

/-- 記号の結果の型引数（消した型）が、`HasData` の型引数の sort と data の名前に合う。
型変数と sort の無い位置は照らさない（型の代入は署名を書き換えないため）。 -/
def ErasedTy.Fits : ErasedTy → Ty → Prop
  | .sort s, a => a.HasSort s
  | .data d _, a => ∃ us, a.norm.core = .data d us
  | .list _, a => a.HasSort .list
  | .map _ _, a => a.HasSort .map
  | .set _, a => a.HasSort .set
  | .tvar _, _ | .other, _ => True

/- 型から篩を外し、data の名前と型引数・列・対応・集合・型変数を残す。 -/
mutual
  def Ty.erase : Ty → ErasedTy
    | .refined a _ => Ty.erase a
    | .data d args => .data d (Ty.eraseList args)
    | .list a => .list (Ty.erase a)
    | .map k v => .map (Ty.erase k) (Ty.erase v)
    | .set a => .set (Ty.erase a)
    | .tvar i => .tvar i
    | .bytes => .sort .bytes
    | .scoped _ kind _ => .sort (.target kind)
    | .base .integer | .base .integer8 | .base .integer16 | .base .integer32
    | .base .unsignedInteger16 | .base .unsignedInteger32 | .base .unsignedInteger64
    | .base .byte => .sort .integer
    | .base .float => .sort .float64
    | .base .float32 => .sort .float32
    | .base .character => .sort .character
    | .base .decimal => .sort .decimal
    | .base .boolean => .sort .boolean
    | .base .string => .sort .string
    | .base .unit => .sort .unit
    | _ => .other
  termination_by a => sizeOf a

  def Ty.eraseList : List Ty → ErasedTyList
    | [] => .nil
    | a :: as => .cons (Ty.erase a) (Ty.eraseList as)
  termination_by as => sizeOf as
end

def ErasedTyList.Fits : ErasedTyList → List Ty → Prop
  | .nil, [] => True
  | .cons e es, a :: as => e.Fits a ∧ ErasedTyList.Fits es as
  | _, _ => False

mutual
  /-- data の受け手を観測するときの名目型と型引数。
  widen 後の引数は観測の射影で関係する引数であり、受け手の実の型引数とは限らない。
  欄の sort を元の引数へ反映するには Program.VarianceValid を用いる。
  内部 snapshot は元の構成子を保つ。
  構成子の値は、各欄の項が宣言の欄型（型引数を代入したもの）に合う（`Term.SlotsFit`）。 -/
  inductive Term.HasData (P : Program) (Γ : Ctx) : Term → DataName → List Ty → Prop where
    | var {i a d ts} : Γ[i]? = some (some a) → a.norm.core = .data d ts →
        Term.HasData P Γ (.var i) d ts
    | value {c slots d ts cd} : P.cons c = some cd → cd.data = d →
        cd.ntys = ts.length → slots.length = cd.args.length →
        Term.SlotsFit P Γ ts slots cd.args →
        Term.HasData P Γ (.dataValue c slots) d ts
    | field {ref t ts cd a d us} : Term.HasData P Γ t ref.owner ts →
        P.cons ref.constructor = some cd → cd.data = ref.owner → cd.ntys = ts.length →
        cd.args[ref.position]? = some a → a.WF 0 cd.ntys 0 → (a.subst ts []).HasSort ref.result →
        (a.subst ts []).norm.core = .data d us →
        Term.HasData P Γ (.field ref t) d us
    /-- 観測の範囲で引数を読み替える。完全な部分型や欄の型付けを結論しない。 -/
    | widen {t d as bs} : Term.HasData P Γ t d as → DataObservationLe P d as bs →
        Term.HasData P Γ t d bs
    /-- 記号の適用は、署名の `resultData` の data と、型引数の sort と data の名前で照らす。 -/
    | app {f sig xs d ets ts} : sig.resultData = some (d, ets) → ets.Fits ts →
        Term.HasData P Γ (.app f sig xs) d ts
  /-- 構成子の値の欄の列が、宣言の欄型の列（型引数 `ts` を代入する前）に合う。
  値の無い欄（`none`）と、宣言の欄型が sort も型変数も持たない欄（関数など）は照らさない。 -/
  inductive Term.SlotsFit (P : Program) (Γ : Ctx) : List Ty → List (Option Term) → List Ty → Prop where
    | nil {ts} : Term.SlotsFit P Γ ts [] []
    | none {ts xs a as} : Term.SlotsFit P Γ ts xs as → Term.SlotsFit P Γ ts (none :: xs) (a :: as)
    | some {ts t xs a as} : a.WF 0 ts.length 0 → Term.SlotFits P Γ t (a.subst ts []) →
        Term.SlotsFit P Γ ts xs as → Term.SlotsFit P Γ ts (some t :: xs) (a :: as)
  /-- 欄の項が（型引数を代入した）欄型に合う。data の欄は `HasData` を、sort を持つ基本の欄は項の sort を、
  型変数の欄は同じ観測の型の変数を求める。sort も型変数も持たない欄（関数など）は照らさない。 -/
  inductive Term.SlotFits (P : Program) (Γ : Ctx) : Term → Ty → Prop where
    | data {t a d us} : a.norm.core = .data d us → Term.HasData P Γ t d us → Term.SlotFits P Γ t a
    | sorted {t a s} : a.HasSort s → s ≠ .data → t.Shape Γ s → Term.SlotFits P Γ t a
    | var {x a b} : Γ[x]? = some (some b) → b.observationType = a.observationType →
        Term.SlotFits P Γ (.var x) a
    | rigid {t a} : a.sort? = none → ¬ a.ObsFlexible → Term.SlotFits P Γ t a
end

theorem Term.SlotsFit.length {P Γ ts xs as} (h : Term.SlotsFit P Γ ts xs as) : xs.length = as.length :=
  match h with
  | .nil => rfl
  | .none h | .some _ _ h => congrArg Nat.succ h.length
termination_by structural h

/-- 値の無い欄だけの列は、どの欄型の列にも合う。 -/
theorem Term.SlotsFit.replicate_none {P Γ ts} (as : List Ty) :
    Term.SlotsFit P Γ ts (List.replicate as.length Option.none) as := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .none ih

mutual
  theorem Ty.sort?_observationType (a : Ty) : a.observationType.sort? = a.sort? := by
    cases a <;> simp only [Ty.observationType, Ty.sort?]
    case refined a p => exact Ty.sort?_observationType a
end

theorem Ty.hasSort_observationType {a : Ty} {s : «Sort»} : a.observationType.HasSort s ↔ a.HasSort s := by
  simp only [Ty.HasSort, Ty.sort?_observationType]

/-- 観測の型が data なら、正規形の核も同じ名前の data で、型引数の観測の型が一致する。 -/
theorem Ty.dataCore_of_observationType {a : Ty} {d xs} (h : a.observationType = .data d xs) :
    ∃ us, a.norm.core = .data d us ∧ observationTypes us = xs := by
  cases a with
  | data e as =>
    simp only [Ty.observationType, Ty.data.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ty.normTys as, by simp [Ty.norm, Ty.core], observationTypes_norm as⟩
  | refined a p =>
    obtain ⟨us, hu, ho⟩ := Ty.dataCore_of_observationType (a := a) (by simpa only [Ty.observationType] using h)
    exact ⟨us, by simpa only [Ty.norm, Ty.core_refineNorm] using hu, ho⟩
  | dependentFn t => simp [Ty.observationType] at h
  | _ => simp [Ty.observationType] at h

theorem Term.HasData.not_integer {P Γ t d as n} (h : Term.HasData P Γ t d as)
    (he : t = .integer n) : False := by
  match h with
  | .widen h _ => exact h.not_integer he
  | .var .. | .value .. | .field .. | .app .. => cases he

def FieldRef.Declared (P : Program) (_C : TypeCtx) (Γ : Ctx) (receiver : Term) (ref : FieldRef) : Prop :=
  ∃ ts cd a, Term.HasData P Γ receiver ref.owner ts ∧
    P.cons ref.constructor = some cd ∧ cd.data = ref.owner ∧ cd.ntys = ts.length ∧
    cd.args[ref.position]? = some a ∧ a.WF 0 cd.ntys 0 ∧ (a.subst ts []).HasSort ref.result

mutual
  def Term.Declared (P : Program) (C : TypeCtx) (Γ : Ctx) : Term → Prop
    | .var i => Γ.Readable i
    | .field ref t => Term.Declared P C Γ t ∧ FieldRef.Declared P C Γ t ref
    | .measure _ t | .neg t | .scale _ t => Term.Declared P C Γ t
    | .add a b => Term.Declared P C Γ a ∧ Term.Declared P C Γ b
    | .listValue xs | .setValue xs | .app _ _ xs => declaredSlots P C Γ xs
    | .mapValue ks vs => declaredSlots P C Γ ks ∧ declaredSlots P C Γ vs
    | .dataValue c xs => declaredSlots P C Γ xs ∧ ∃ cd, P.cons c = some cd ∧ xs.length = cd.args.length
    | _ => True
  def declaredSlot (P : Program) (C : TypeCtx) (Γ : Ctx) : Option Term → Prop
    | none => True
    | some t => Term.Declared P C Γ t
  def declaredSlots (P : Program) (C : TypeCtx) (Γ : Ctx) : List (Option Term) → Prop
    | [] => True
    | x :: xs => declaredSlot P C Γ x ∧ declaredSlots P C Γ xs
end

def Ctx.declarationSelf (Γ : Ctx) : Option Ty → Ctx
  | none => Γ
  | some a => Γ.extend a

def Pred.Declared (P : Program) (C : TypeCtx) (Γ : Ctx) (self : Option Ty) : Pred → Prop
  | .truth | .falsity => True
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b =>
      let Δ := Γ.declarationSelf self
      a.Declared P C Δ ∧ b.Declared P C Δ
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ =>
      a.Declared P C (Γ.declarationSelf self)
  | .constructorIs a c =>
      let Δ := Γ.declarationSelf self
      a.Declared P C Δ ∧ ∃ d ts cd, Term.HasData P Δ a d ts ∧ P.cons c = some cd ∧ cd.data = d
  | .and p q | .or p q => Pred.Declared P C Γ self p ∧ Pred.Declared P C Γ self q
  | .not p => Pred.Declared P C Γ self p

mutual
  def Ty.Declared (P : Program) (C : TypeCtx) (Γ : Ctx) : Ty → Prop
    | .base _ | .bytes | .opaque _ _ | .scoped _ _ _ | .pathBases | .scopePattern _ | .tvar _ => True
    | .data d as => (∃ n, P.DataArity d n ∧ as.length = n) ∧ declaredTys P C Γ as
    | .external id as => (∃ td, P.externalType id = some td ∧ td.id = id ∧ as.length = td.arity) ∧
        declaredTys P C Γ as
    | .tapp i as => (TypeCtx.kinds C)[i]? = some (.constructor as.length) ∧ declaredTys P C Γ as
    | .ctor (.data d) => ∃ n, P.DataArity d n
    | .ctor _ => True
    | .list a | .reference a | .lazy a | .set a | .dict _ a => Ty.Declared P C Γ a
    | .fn _ ps r e => declaredTys P C Γ ps ∧ Ty.Declared P C Γ r ∧ declaredEff P C Γ e
    | .dependentFn t => Tel.Declared P C Γ t
    | .cont b t e => Ty.Declared P C Γ b ∧ Ty.Declared P C Γ t ∧ declaredEff P C Γ e
    | .map a b => Ty.Declared P C Γ a ∧ Ty.Declared P C Γ b
    | .refined a p => Ty.Declared P C Γ a ∧ Pred.Declared P C Γ (some a) p
  def Tel.Declared (P : Program) (C : TypeCtx) (Γ : Ctx) : Tel → Prop
    | .done r e => Ty.Declared P C Γ r ∧ declaredEff P C Γ e
    | .param _ a t => Ty.Declared P C Γ a ∧ Tel.Declared P C (Γ.extend a) t
  def declaredTys (P : Program) (C : TypeCtx) (Γ : Ctx) : List Ty → Prop
    | [] => True
    | a :: as => Ty.Declared P C Γ a ∧ declaredTys P C Γ as
  def declaredEff (P : Program) (C : TypeCtx) (Γ : Ctx) : Eff → Prop
    | .mk _ fs => declaredTys P C Γ fs
end

/-- 欄の名前・位置と、具体化後の型から結果 sort を取り出す。 -/
theorem FieldRef.Declared.witness {P C Γ receiver ref} (h : FieldRef.Declared P C Γ receiver ref) :
    ∃ ts cd a, Term.HasData P Γ receiver ref.owner ts ∧ P.cons ref.constructor = some cd ∧
      cd.data = ref.owner ∧ cd.ntys = ts.length ∧ cd.args[ref.position]? = some a ∧
      a.WF 0 cd.ntys 0 ∧ (a.subst ts []).HasSort ref.result := h

end Benitoite.Release.Refinement
