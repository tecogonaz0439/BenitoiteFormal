import Benitoite.Release.Refinement.Surface.CheckGuide
import Benitoite.Release.Refinement.Surface.CheckBuiltinSource

/-! 検査器が読む宣言・組み込みの表と、論理の証明書。 -/
namespace Benitoite.Release.Refinement.Surface

/-- `decreases` を書かない再帰の `@reflect` の関数について、処理系が既定の規則で選んだ measure（引数の番号と種類）。
Lean は番号の範囲と引数の型の種類を確かめ、measure の項を自分で作る。非負と減少は停止の証明書で確かめる。 -/
inductive DefaultMeasureChoice where
  | integerArg (i : Nat)
  | listArg (i : Nat)
  | dataArg (i : Nat)
  deriving DecidableEq, Repr

namespace Check

structure Input where
  D : Declarations
  builtinSource : BuiltinSource
  opPrim : OpPrim
  formation : CheckFormation.Input
  satDec : CheckArguments.SatDec := fun _ _ _ => false
  admitsDec : CheckArguments.AdmitsDec := fun _ _ _ => false
  admitsRDec : CheckArguments.RangeAdmitsDec := fun _ _ => false
  proofSteps : Nat
  /-- 各論理の検査位置の証明書。規則の案内と中間の型・効果は含めない。 -/
  logicCertificates : List Nat → Nat → Option CheckSubtyping.ExchangeCertificate := fun _ _ => none
  defs : List FunName := []
  impls : List ImplName := []
  effects : List EffName := []
  ops : List OpName := []
  methods : List MethName := []
  supers : List ClassName := []
  dataNames : List DataName := []
  ctorNames : List ConName := []
  methodParamNames : ImplName → MethName → List String := fun _ _ => []
  functionSteps : FunName → Nat := fun _ => proofSteps
  methodSteps : ImplName → MethName → Nat := fun _ _ => proofSteps
  /-- カタログから取り込んだ標準本体の既定上限は、比較でもそのまま使う。 -/
  fixedProofFunctions : List FunName := []
  fixedProofImplementations : List ImplName := []
  /-- 交換で選択済みの値を持つ利用者本体。継承の指定では上書きしない
  （設計書 07-04「Exchange format versions」）。 -/
  selectedProofFunctions : List FunName := []
  selectedProofMethods : List (ImplName × MethName) := []
  /-- 展開位置ごとに、宣言元の上限を保持する。内側の none は独立材料の未指定を表す。 -/
  constantSteps : List Nat → Option (Option Nat) := fun _ => none
  constantStepDefault : Nat := proofSteps
  constantStepMultiplier : List Nat → Nat := fun _ => 1
  /-- `.ite`・`.elseIf` の経路ごとの結合の型の案内（設計書 02-05「Connecting refinement obligations to decision」）。 -/
  joinGuides : List Nat → Option Ty := fun _ => none
  /-- `@reflect` の関数ごとの既定の measure の選択（停止の証明書と同じく処理系から受け取る）。宣言の検査は、選択の
  番号の範囲と引数の型の種類を確かめてから measure を作る。選択の無い関数は `none`。 -/
  reflectMeasures : FunName → Option DefaultMeasureChoice := fun _ => none

/-- 証明の照会の前提を作る読み（形成の入力に置き、引数の検査器と共に読む）。 -/
abbrev Input.reading (q : Input) : Reading := q.formation.reading

def scaleProofSteps (steps multiplier : Nat) : Nat :=
  min (steps * multiplier) 18446744073709551615

def Input.constantProductionSteps (q : Input) (path : List Nat) : Option Nat :=
  (q.constantSteps path).map (·.getD q.constantStepDefault)

/-- 展開した初期値と宣言型への変換にだけ宣言元の上限を使う。 -/
def Input.forConstant (q : Input) (path : List Nat) : Input :=
  {q with proofSteps := ((q.constantProductionSteps path).map
    (fun n => scaleProofSteps n (q.constantStepMultiplier path))).getD q.proofSteps}

/-- 選択した構成元の実際の組込みの表。 -/
def Input.B (q : Input) : Builtins := q.builtinSource.builtins

mutual
  /-- 結合の案内の型に使える型か。効果の行を持つ型（関数・継続・依存関数）は
  `Ty.Support` の原子の判定を決められないため、案内には許さない。 -/
  def guideTypeSupported : Ty → Bool
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ | .opaque _ _ | .scoped _ _ _ | .tvar _ => true
    | .data _ ts | .external _ ts | .tapp _ ts => guideTysSupported ts
    | .list t | .reference t | .lazy t | .set t | .dict _ t | .refined t _ => guideTypeSupported t
    | .map a b => guideTypeSupported a && guideTypeSupported b
    | .fn _ _ _ _ | .cont _ _ _ | .dependentFn _ => false
  def guideTysSupported : List Ty → Bool
    | [] => true
    | t :: ts => guideTypeSupported t && guideTysSupported ts
end

/-- 材料の有限支持と既存の型クラス・組み込みの許容判定との対応。型付けや証明書の健全性は仮定しない。 -/
structure Input.Sound (q : Input) : Prop where
  formation : q.formation.Sound q.D.core
  tables : CheckArguments.HeadTableSupport q.formation.atoms q.D q.B
  sat : CheckArguments.SatSound q.B q.satDec
  admits : CheckArguments.AdmitsSound q.formation.atoms q.B q.admitsDec
  ranges : CheckArguments.RangeAdmitsSound q.B q.admitsRDec
  operators : ∀ o t b ts, q.opPrim o t = some (b, ts) →
    t.Support (· ∈ q.formation.atoms) → Ty.SupportList (· ∈ q.formation.atoms) ts

/-- 定義の読み: `@reflect` の関数の本体は数学の読み、ほかは実行時の読み。 -/
def defReading (isReflect : Bool) : Reading := if isReflect then .math else .runtime

theorem Input.Sound.withDefReading {q : Input} (h : q.Sound) (n : Nat) (r : Reading) :
    ({q with proofSteps := n, formation := {q.formation with reading := r}} : Input).Sound :=
  ⟨⟨h.formation.ctors, h.formation.fields⟩, h.tables, h.sat, h.admits, h.ranges, h.operators⟩

theorem Input.forConstant_sound {q : Input} (hq : q.Sound) (path : List Nat) :
    (q.forConstant path).Sound :=
  ⟨hq.formation, hq.tables, hq.sat, hq.admits, hq.ranges, hq.operators⟩

abbrev ExprSupport (q : Input) := CheckSource.ExprSupport q.formation q.B
abbrev BlockSupport (q : Input) := CheckSource.BlockSupport q.formation q.B
abbrev ExprsSupport (q : Input) := CheckSource.ExprsSupport q.formation q.B
abbrev HolesSupport (q : Input) := CheckSource.HolesSupport q.formation q.B
abbrev ArmsSupport (q : Input) := CheckSource.ArmsSupport q.formation q.B
abbrev ClausesSupport (q : Input) := CheckSource.ClausesSupport q.formation q.B

def ReturnSupport (s : List Atom) : Option Ty → Prop
  | none => True
  | some a => a.Support (· ∈ s)

inductive ErrorKind where
  | rejected
  | unknown
  deriving Repr, DecidableEq

structure Error where
  path : List Nat
  reason : String
  kind : ErrorKind := .rejected
  deriving Repr, DecidableEq

abbrev Result (α : Type) := Except Error α
abbrev Inferred := Ty × Eff

def child (path : List Nat) (i : Nat) : List Nat := path ++ [i]

def require (path : List Nat) (reason : String) (ok : Bool) : Result Unit :=
  if ok then .ok () else .error ⟨path, reason, .rejected⟩

def allChecks : List Bool → Bool
  | [] => true
  | b :: bs => b && allChecks bs

end Check

end Benitoite.Release.Refinement.Surface
