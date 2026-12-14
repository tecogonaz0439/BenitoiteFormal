import Benitoite.Release.Refinement.Surface.CheckInfer
import Benitoite.Release.Refinement.Surface.CheckOpenInfer

/-! 照会の走査では証明書の不足を別の結果で保持する。実入口の判定はこの型を読まない。 -/
namespace Benitoite.Release.Refinement.Surface.CertificateScan
open CheckSubtyping

structure Key where
  path : List Nat
  index : Nat
  deriving BEq, Repr

structure Query where
  key : Key
  premises : List Pred
  goal : Pred
  sorts : List (Option «Sort»)
  limit : Nat
  /-- 実際の前提とゴールの値スロットで、宣言と欄の sort を照合する。 -/
  projection : Term → Bool := fun _ => false
  productionLimit : Option Nat := none
  /-- 各スロットを参照できるか（`Ctx.Readable`）。`sorts` の `none` は、sort を持たない通常の値、
  継続、型のない位置を区別しないので、交換が sort のない参照を送るかどうかはこの列で決める。 -/
  readable : List Bool := sorts.map Option.isSome

inductive Evidence where
  | internal
  | supplied
  | pending
  /-- 検査済みの再走査で仮定しなかった枝の事実。元の照会の報告にだけ使う。 -/
  | unusedBranchFact
  | declined
  | rejected
  | stopped (reason : Option ProofStop)

structure Observation where
  query : Query
  evidence : Evidence
  dependsOn : List Key := []

inductive Obligation where
  | required | branchFact | andSubtype | andFalse | join
  deriving BEq

/-- フラグは形成・型付けの非論理の条件を表す。証明書の結果は出現ごとに保持する。 -/
structure Draft where
  formed : Bool
  observations : List Observation := []
  inconsistentQueries : List Key := []
  pendingJoins : List Key := []
  obligations : List (Key × Obligation) := []

instance : Coe Bool Draft where
  coe b := { formed := b }

def Draft.and (left right : Draft) : Draft :=
  ⟨left.formed && right.formed, left.observations ++ right.observations,
    left.inconsistentQueries ++ right.inconsistentQueries, left.pendingJoins ++ right.pendingJoins,
    left.obligations ++ right.obligations⟩

def Draft.all : List Draft → Draft
  | [] => true
  | first :: rest => first.and (all rest)

def Draft.pendingKeys (draft : Draft) : List Key :=
  draft.observations.foldr (fun o keys => match o.evidence with
    | .pending => o.query.key :: keys
    | .internal | .supplied | .unusedBranchFact | .declined | .rejected | .stopped _ => keys) []

private def Draft.withDependencies (draft : Draft) (keys : List Key) : Draft :=
  {draft with observations := draft.observations.map fun o =>
    {o with dependsOn := (keys ++ o.dependsOn).eraseDups}}

/-- 先行の保留を使って開いた文脈で、後続の照会に依存を記録する。 -/
def Draft.after (prior later : Draft) : Draft :=
  prior.and (later.withDependencies prior.pendingKeys)

/-- 合流で選んだ型を使う比較に、保留した向きの鍵を付ける。 -/
def Draft.afterJoins (prior later : Draft) : Draft :=
  prior.and (later.withDependencies prior.pendingJoins)

/-- 条件の位置の版を構造的な証明書で組めずに戻った照会（`andSubtype`・`andFalse`・版の事実の `branchFact`）の
保留の鍵。版の型と事実は、これらの答えで変わる。 -/
def Draft.versionKeys (draft : Draft) : List Key :=
  draft.pendingKeys.filter fun key => draft.obligations.any fun (k, o) =>
    k == key && (o == .andSubtype || o == .andFalse || o == .branchFact)

/-- 条件の版の事実を読む後続の照会に、条件の戻りの照会の鍵を付ける。 -/
def Draft.afterVersions (prior later : Draft) : Draft :=
  prior.and (later.withDependencies prior.versionKeys)

/-- 条件の合流の鍵と、条件の版の戻りの照会の鍵を、後続の照会に付ける。 -/
def Draft.afterCondition (prior later : Draft) : Draft :=
  prior.and (later.withDependencies (prior.pendingJoins ++ prior.versionKeys))

inductive Progress where
  | checked
  | pending
  | failed
  | stopped
  deriving BEq

def Draft.progress (draft : Draft) : Progress :=
  if !draft.formed then .failed
  else draft.observations.foldl (fun status row =>
    match status, row.evidence with
    | .failed, _ | _, .rejected | _, .declined => .failed
    | .stopped, _ | _, .stopped _ => .stopped
    | .pending, _ | _, .pending => .pending
    | _, _ => .checked) .checked

/-- 選択しなかった比較でも、拒否・打ち切り・照会の不整合を再検査する。 -/
def Draft.hasQueryFailure (draft : Draft) : Bool :=
  !draft.inconsistentQueries.isEmpty || draft.observations.any fun o =>
    match o.evidence with
    | .rejected | .stopped _ => true
    | .internal | .supplied | .pending | .unusedBranchFact | .declined => false

/-- 選択した枝の材料は収集にだけ使う。継続できる保留を証明済みに含めない。 -/
def Draft.canContinue (draft : Draft) : Bool :=
  match draft.progress with
  | .checked | .pending => true
  | .failed | .stopped => false

/-- 打ち切った選択肢も、案内に置いて停止の箇所を回収する。 -/
def Draft.canInspect (draft : Draft) : Bool :=
  match draft.progress with
  | .checked | .pending | .stopped => true
  | .failed => false

/-- 収集用の案内で、外部証明書の生成箇所と番号を同定する。問い合わせのパスには含めない。 -/
private def marker : Nat := 4294967296

structure Source extends CheckInfer.Certificates where
  answer : Key → List Pred → Pred → Option CheckSubtyping.ExchangeCertificate × Bool :=
    fun _ _ _ => (none, false)
  speculate : Bool := true
  obligation : Obligation := .required

instance : Coe Source CheckInfer.Certificates := ⟨Source.toCertificates⟩

private def Obligation.code : Obligation → Nat
  | .required => 0 | .branchFact => 1 | .andSubtype => 2 | .andFalse => 3 | .join => 4

private def readObligation (proof : LogicCertificate) : Obligation :=
  match proof.query.map (·.path) with
  | some (tag :: _ :: _ :: role :: _) =>
    if tag == marker then
      match role with
      | 1 => .branchFact | 2 => .andSubtype | 3 => .andFalse | 4 => .join | _ => .required
    else .required
  | _ => .required

def taggedProofWith (certs : Source) (premises : List Pred)
    (path : List Nat) (index : Nat) (goal : Pred) : LogicCertificate :=
  let (answer, declined) := certs.answer ⟨path, index⟩ premises goal
  let proof := answer.orElse fun _ => certs.logic path index
  let c := CheckInfer.logicProof {certs.toCertificates with logic := fun _ _ => proof}
    premises path index goal
  let state := if proof.isSome then 1 else if declined then 2 else 0
  { c with query := some ⟨marker :: index :: state :: certs.obligation.code :: path, premises, goal⟩ }

def taggedProof (certs : CheckInfer.Certificates) (premises : List Pred)
    (path : List Nat) (index : Nat) (goal : Pred) : LogicCertificate :=
  taggedProofWith {toCertificates := certs} premises path index goal

def taggedProofWithAt (certs : Source) (Γ : Ctx) (premises : List Pred)
    (path : List Nat) (index : Nat) (goal : Pred) : LogicCertificate :=
  (taggedProofWith certs premises path index goal).inContext Γ premises goal

private def readTag (path : List Nat) : Option (Key × Nat) :=
  match path with
  | tag :: index :: state :: _ :: rest =>
    if tag == marker then some (⟨rest, index⟩, state) else none
  | _ => none

inductive ExternalState where
  | absent | supplied | declined
  deriving BEq

def externalState (proof : LogicCertificate) : ExternalState :=
  match proof.query.bind (fun q => readTag q.path) with
  | some (_, 1) => .supplied
  | some (_, 2) => .declined
  | _ => .absent

/-- 生成箇所で記録した照会は、独立検査が同じ問いを使ったときだけ出力する。 -/
def proofDraft (Γ : Ctx) (proof : LogicCertificate) (limit : Nat)
    (premises : List Pred) (goal : Pred) : Draft :=
  let decision := (proof.inContext Γ premises goal).result limit premises goal
  match proof.query with
  | none => (decision.isProved : Bool)
  | some query => match readTag query.path with
    | none => (decision.isProved : Bool)
    | some (key, state) =>
      if !(predEq query.goal goal && List.isEqv query.premises premises predEq) then
        {formed := false, inconsistentQueries := [key]}
      else
        let evidence := match decision, state with
          | .proved, 1 => Evidence.supplied
          | .proved, _ => Evidence.internal
          | .rejected, 1 => Evidence.rejected
          | .rejected, 2 => Evidence.declined
          | .rejected, _ => Evidence.pending
          -- 内部探索の予算を使い切った位置も、同じ文脈と比較用の上限で照会する。
          | .unknown (some .stepsExhausted), 0 => Evidence.pending
          | .unknown (some .stepsExhausted), 2 => Evidence.declined
          | .unknown reason, _ => Evidence.stopped reason
        {formed := true, observations := [
          {query := ⟨key, premises, goal, Γ.map (·.bind Ty.sort?), limit, proof.projection Γ,
            proof.constantLimits.map Prod.fst, (List.range Γ.length).map (fun i => decide (Γ.Readable i))⟩,
            evidence}],
          obligations := [(key, readObligation proof)]}

end Benitoite.Release.Refinement.Surface.CertificateScan
