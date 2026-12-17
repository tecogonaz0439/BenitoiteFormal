import Benitoite.Release.Refinement.ValueBindingRelation
import Benitoite.Release.Refinement.Surface.CheckGuide
import Benitoite.Release.Refinement.Certificate
import Benitoite.Release.Refinement.Surface.Desugar

/-! # 値の束縛の反射性の証明書

型付けの証明を入力とせず、元の項から有限データを生成する。
両推論器の指定した束縛位置で使い、証明書は既存のkernelが再検査する。
-/
namespace Benitoite.Release.Refinement.Surface.CheckValueBinding
open CheckSubtyping

/-- 関係を付ける指定位置と、従来どおりの束縛を区別する。 -/
inductive BindingMode where
  | ordinary | related
  deriving DecidableEq, BEq

/-- 反射性の葉は元の項一つから決まる。 -/
def bindingReflLeaf (s : «Sort») (cs : List ConName) (u : Term) : PreparedLeaf :=
  ⟨fieldRelation s cs none u u, .valueBindingRefl s cs, [u], []⟩

def bindingReflCertificate (s : «Sort») (cs : List ConName) (u : Term) : Certificate :=
  .leaf (bindingReflLeaf s cs u)

/-- 全ての前提列と全ての項で、探索なしに作った葉をraw検査できる。 -/
theorem bindingReflCertificate_check {L A S} (s : «Sort») (cs : List ConName) (u : Term)
    (Φ : List Pred) :
    (bindingReflCertificate s cs u).check L A S Φ (fieldRelation s cs none u u) = true := by
  have he := (predEq_spec (fieldRelation s cs none u u) _).mpr rfl
  simp [bindingReflCertificate, bindingReflLeaf, Certificate.check,
    PreparedLeaf.checkRaw, BuiltinSchema.candidates, he]

/-- 自己束縛を開く問い合わせも、同じ葉で再検査できる。 -/
theorem bindingReflCertificate_open_check {L A S} (s : «Sort») (cs : List ConName) (u : Term)
    (Φ : List Pred) :
    (bindingReflCertificate s cs u).check L A S Φ
      ((fieldRelation s cs none (.var 0)
        (termBind (fun i => some (.var (i+1))) u)).open u) = true := by
  rw [fieldRelation_open_binding]
  exact bindingReflCertificate_check s cs u Φ

/-- 既存の判断へ接続し、宣言的な規則を追加しない。 -/
theorem bindingReflCertificate_entails (s : «Sort») (cs : List ConName) (u : Term)
    (Φ : List Pred) : Entails [] .empty S Φ (fieldRelation s cs none u u) :=
  Certificate.sound (bindingReflCertificate_check s cs u Φ)

/-- 会計用の操作列は呼出側が同じ実作業から供給する。外部の論理証明書は読まない。 -/
def bindingReflLogicCertificate (s : «Sort») (cs : List ConName) (u : Term)
    (actions : List StepAccounting.Action) : LogicCertificate :=
  { certificate := bindingReflCertificate s cs u, actions := actions }

/-- 演算子の被演算子が定数整数の式なら、その値。整数の商・余りと同じ範囲で計算する。 -/
def constantInt? : Expr → Option Int
  | .paren e => constantInt? e
  | .neg _ e => do
      let x ← constantInt? e
      let v := -x
      let lo : Int := -170141183460469231731687303715884105728
      let hi : Int := 170141183460469231731687303715884105727
      if lo ≤ v && v ≤ hi then some v else none
  | .binary op _ lhs rhs => do
      let x ← constantInt? lhs
      let y ← constantInt? rhs
      let lo : Int := -170141183460469231731687303715884105728
      let hi : Int := 170141183460469231731687303715884105727
      let inRange (v : Int) := lo ≤ v && v ≤ hi
      match op with
      | .add => let v := x + y; if inRange v then some v else none
      | .sub => let v := x - y; if inRange v then some v else none
      | .mul =>
          if x = 0 || y = 0 then some 0
          else
            let v := x * y
            if inRange v then some v else none
      | .intDiv =>
          if y = 0 || y = lo || (x = lo && y = -1) then none
          else if inRange (x.tdiv y) then some (x.tdiv y) else none
      | .mod =>
          if y = 0 || y = lo || (x = lo && y = -1) then none
          else if inRange (x.tmod y) then some (x.tmod y) else none
      | _ => none
  | e => (e.valueOf?.bind fun v => match v with
      | .const (.integer n) => some n.toInt
      | .const (.integer8 n) => some n
      | .const (.integer16 n) => some n
      | .const (.integer32 n) => some n
      | .const (.unsignedInteger16 n) => some n
      | .const (.unsignedInteger32 n) => some n
      | .const (.unsignedInteger64 n) => some n
      | .const (.byte n) => some (Int.ofNat n)
      | _ => none)

/-- 入れ子で導入した関係を既存の正規形の比較で一層へ移す。 -/
def bindingNormCertificate (a : Ty) (p : Pred) : LeCertificate :=
  .convert (.refined a p) (Ty.refineNorm a p)

/-- 元の型の有限支持だけから正規形の変換を独立検査できる。 -/
theorem bindingNormCertificate_check (atoms : List Atom) (P : Refinement.Program)
    (Γ : Ctx) (Φ : List Pred) (limit : Nat) (a : Ty) (p : Pred)
    (ha : a.Support (· ∈ atoms)) :
    (bindingNormCertificate a p).check atoms P Γ Φ limit = true := by
  change CheckCompare.normTyEq atoms (.refined a p) (Ty.refineNorm a p) = true
  apply (CheckCompare.normTyEq_spec (a := .refined a p) (by exact ha)
    ((Ty.support_refineNorm_iff _ a p).mpr ha)).mpr
  exact (Ty.norm_refineNorm a p).symm

/-- 元の子の型を保って関係を導入し、最後に一層のRへ変換する。
元の式のvalueOf?/toTerm?との一致、形成、両規則はcheckerが再検査する。 -/
def bindingValueGuide? (a : Ty) (cs : List ConName) (u : Term) (effect : Eff)
    (child : Check.Guide) (actions : List StepAccounting.Action) : Option Check.Guide :=
  a.sort?.bind fun s =>
    if bindingRelationEnabled s cs then
      let p := fieldRelation s cs none (.var 0) (termBind (fun i => some (.var (i+1))) u)
      let inner : Check.Guide := .node .E_Refine
        {types := [a], predicates := [p], proofs := [bindingReflLogicCertificate s cs u actions]} [child]
      some (.node .E_Sub
        {types := [.refined a p], effects := [effect], subtypes := [bindingNormCertificate a p]} [inner])
    else none

/-- 型と案内を同じ成功の分岐から返す。 -/
def bindingValue? (a : Ty) (cs : List ConName) (u : Term) (effect : Eff)
    (child : Check.Guide) (actions : List StepAccounting.Action) : Option (Ty × Check.Guide) :=
  (bindingValueGuide? a cs u effect child actions).map fun g => (valueBindingType a cs u, g)

theorem bindingValueGuide_isSome (a : Ty) (cs : List ConName) (u : Term) (effect : Eff)
    (child : Check.Guide) (actions : List StepAccounting.Action) :
    (bindingValueGuide? a cs u effect child actions).isSome =
      (valueBindingRelation? a cs (.var 0) (termBind (fun i => some (.var (i+1))) u)).isSome := by
  unfold bindingValueGuide? valueBindingRelation?
  cases a.sort? with
  | none => rfl
  | some s => cases hb : bindingRelationEnabled s cs <;> simp [hb]

theorem bindingValue_type {a cs u effect child actions t g}
    (h : bindingValue? a cs u effect child actions = some (t,g)) : t = valueBindingType a cs u := by
  unfold bindingValue? at h
  cases hg : bindingValueGuide? a cs u effect child actions <;> simp_all

/-- 従来候補は再検査が成功した場合だけ採る。不成功時は元の結果と診断を保つ。 -/
def preferChecked {ε α : Type} (test : α → Bool) (preferred : Except ε α)
    (legacy : Unit → Except ε α) : Except ε α :=
  let fallback := fun _ : Unit => match legacy () with
    | .ok value => if test value then .ok value else preferred
    | .error _ => preferred
  match preferred with
  | .ok value => if test value then preferred else fallback ()
  | .error _ => fallback ()

theorem preferChecked_legacy {ε α : Type} (test : α → Bool) (preferred : Except ε α)
    (legacy : Unit → Except ε α) (value : α)
    (hl : legacy () = .ok value) (ht : test value = true) :
    ∃ result, preferChecked test preferred legacy = .ok result ∧ test result = true := by
  cases hp : preferred with
  | error e => exact ⟨value, by simp [preferChecked, hl, ht], ht⟩
  | ok p =>
    cases hc : test p with
    | false => exact ⟨value, by simp [preferChecked, hc, hl, ht], ht⟩
    | true => exact ⟨p, by simp [preferChecked, hc], hc⟩

/-- 反射性の有限の節の根と各連言を生成・検査する操作列。
rawの再生と全実作業の会計の区別はProofContractと同じである。 -/
def bindingProofActions (s : «Sort») (cs : List ConName) (u : Term) : List StepAccounting.Action :=
  let n := 1 + (fieldRelation s cs none u u).conjuncts.length
  List.replicate n (.work .writeCertificate .node) ++
    List.replicate n (.work .checkCertificate .node)

/-- 元の式から得た項だけで型・案内・外側の項を一緒に作る。 -/
def bindingAt? (D : Declarations) (Γ : Ctx) (Φ : List Pred) (path : List Nat)
    (e : Expr) (a : Ty) (effect : Eff) (child : Check.Guide) (account : Bool := true)
    (limits : Option (Nat × Nat) := none) :
    Option (Ty × Check.Guide × Term) := do
  let u ← e.valueOf?.bind Val.toTerm?
  let s ← a.sort?
  let cs := match a.core with | .data d _ => D.dataConstructors d | _ => []
  let actions := if account then bindingProofActions s cs u else []
  let (t,g) ← bindingValue? a cs u effect child actions
  let g := match g with
    | .node .E_Sub h [.node .E_Refine rh children] =>
      .node .E_Sub h [.node .E_Refine
        {rh with proofs := rh.proofs.map fun c =>
          {c with query := some ⟨path, Γ.facts ++ Φ, fieldRelation s cs none u u⟩, constantLimits := limits}} children]
    | g => g
  pure (t,g,u)

/-- 補完された型も、元の式と同じRである場合にだけ自動導入する。 -/
def bindingPredicatesEq : List Pred → List Pred → Bool
  | [],[] => true
  | p::ps,q::qs => predEq p q && bindingPredicatesEq ps qs
  | _,_ => false

/-- Rの末尾の関係を構文で照合し、それ以前の篩を残した導入元を返す。 -/
def bindingSeed? (D : Declarations) (e : Expr) (target : Ty) : Option Ty := do
  let u ← e.valueOf?.bind Val.toTerm?
  let sort ← target.sort?
  let cs := match target.core with | .data d _ => D.dataConstructors d | _ => []
  if !bindingRelationEnabled sort cs then none else do
    let relation := fieldRelation sort cs none (.var 0) (termBind (fun i => some (.var (i+1))) u)
    let atoms := target.refinementPredicates
    let suffix := relation.conjuncts
    if suffix.length ≤ atoms.length && bindingPredicatesEq (atoms.drop (atoms.length-suffix.length)) suffix then
      some (Ty.packRefinements target.core (atoms.take (atoms.length-suffix.length)))
    else none

/-- 子を導入元で独立検査する案内を受け取り、その後で反射性を導入する。 -/
def bindingAs? (atoms : List Atom) (D : Declarations) (Γ : Ctx) (Φ : List Pred) (path : List Nat)
    (e : Expr) (effect : Eff) (target : Ty) (asType : Ty → Check.Guide) (account : Bool := true)
    (limits : Option (Nat × Nat) := none) : Option Check.Guide :=
  match target with
  | .refined .. => do
    let seed ← bindingSeed? D e target
    let (t,g,_) ← bindingAt? D Γ Φ path e seed effect (asType seed) account limits
    if CheckCompare.normTyEq atoms t target then
      pure (.node .E_Sub {types := [t], effects := [effect], subtypes := [.convert t target]} [g])
    else none
  | _ => none

/-- 関係の両辺のsortから述語のsortを構成する。 -/
theorem bindingRelation_sorted {Γ : Ctx} {s : «Sort»} {cs : List ConName} {x y : Term}
    (hx : x.HasSort Γ s) (hy : y.HasSort Γ s) :
    (fieldRelation s cs none x y).Sorted Γ none := by
  have measured (m : Measure) {u : Term} (h : u.HasSort Γ m.input) :
      (Term.measure m u).HasSort Γ .integer := by
    refine ⟨h.1, h.2, ?_⟩
    cases m <;> rfl
  have floated (w : FloatWidth)
      (hx : x.HasSort Γ (match w with | .binary32 => .float32 | .binary64 => .float64))
      (hy : y.HasSort Γ (match w with | .binary32 => .float32 | .binary64 => .float64)) :
      (floatFieldRelation w x y).Sorted Γ none := by
    cases w <;> simp [floatFieldRelation, predicateIff, Pred.Sorted, Comparison.Allowed, hx, hy]
  have data (hx : x.HasSort Γ .data) (hy : y.HasSort Γ .data) :
      (constructorFieldRelation cs x y).Sorted Γ none := by
    induction cs with
    | nil => trivial
    | cons c cs ih => exact ⟨⟨⟨hx,hy⟩,hx,hy⟩,ih⟩
  cases s with
  | integer => exact ⟨hx,hy⟩
  | character => exact ⟨⟨trivial,hx,hy⟩,measured .characterCode hx,measured .characterCode hy⟩
  | string => exact ⟨⟨trivial,hx,hy⟩,⟨measured .stringBytes hx,measured .stringBytes hy⟩,
      measured .stringCharacters hx,measured .stringCharacters hy⟩
  | decimal | boolean | unit => exact ⟨trivial,hx,hy⟩
  | float64 => exact floated .binary64 hx hy
  | float32 => exact floated .binary32 hx hy
  | list => exact ⟨⟨measured .listLength hx,measured .listLength hy⟩,⟨Or.inr rfl,hx,hy⟩⟩
  | bytes => exact ⟨measured .bytesLength hx,measured .bytesLength hy⟩
  | map => exact ⟨measured .mapSize hx,measured .mapSize hy⟩
  | set => exact ⟨measured .setSize hx,measured .setSize hy⟩
  | data => exact ⟨data hx hy, ⟨Or.inl rfl, hx, hy⟩⟩
  | target _ => trivial

/-- sortを構成すれば、自由な値番号も元の文脈内にある。 -/
theorem bindingRelation_wf {Γ : Ctx} {s : «Sort»} {cs : List ConName} {x y : Term}
    (hx : x.HasSort Γ s) (hy : y.HasSort Γ s) :
    (fieldRelation s cs none x y).WF Γ.length :=
  (bindingRelation_sorted (cs := cs) hx hy).wf_none

/-- dataの構成子は両項の所有元の宣言を個別に確認する。 -/
theorem bindingRelation_declared {P : Refinement.Program} {C : TypeCtx} {Γ : Ctx}
    (s : «Sort») (cs : List ConName) (x y : Term)
    (hx : x.Declared P C Γ) (hy : y.Declared P C Γ)
    (constructors : ∀ c ∈ cs, (Pred.constructorIs x c).Declared P C Γ none ∧
      (Pred.constructorIs y c).Declared P C Γ none) :
    (fieldRelation s cs none x y).Declared P C Γ none := by
  have data : (constructorFieldRelation cs x y).Declared P C Γ none := by
    induction cs with
    | nil => trivial
    | cons c cs ih =>
      have hc := constructors c (List.mem_cons_self)
      have rest := ih (fun d hd => constructors d (List.mem_cons_of_mem c hd))
      exact ⟨⟨hc,hc⟩,rest⟩
  cases s <;> simp_all [fieldRelation, floatFieldRelation, predicateIff, Pred.Declared, Term.Declared, Ctx.declarationSelf]

end Benitoite.Release.Refinement.Surface.CheckValueBinding
