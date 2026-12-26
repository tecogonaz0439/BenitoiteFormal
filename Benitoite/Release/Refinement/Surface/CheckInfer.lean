import Benitoite.Release.Refinement.Surface.CheckOuterValues
import Benitoite.Release.Refinement.Surface.CheckFinite
import Benitoite.Release.Refinement.Surface.CheckNoRangeClauses
import Benitoite.Release.Refinement.Surface.CheckInferCertificates
import Benitoite.Release.Refinement.Surface.CheckInferRequests
import Benitoite.Release.Refinement.Surface.CheckInferResult
import Benitoite.Release.Refinement.Surface.CheckDiagnostics

/-!
# ソースから計算する型・効果と検査の案内

子の推論結果と宣言の署名から中間の型・効果を計算し、独立の規則の検査へ渡す有限な案内を作る。
証明書には論理の有限な証拠だけを読み、規則の木や中間の型を入力に要求しない。
-/
noncomputable section

namespace Benitoite.Release.Refinement.Surface.CheckInfer
open Check CheckArguments CheckSubtyping CheckCompare
open CheckValueBinding

structure Synth where
  type : Ty
  effect : Eff
  guide : Guide
  blockAs : Option (Ty → Eff → Guide) := none
  exprAs : Option (Ty → Eff → Guide) := none
  /-- 条件の位置で使う and の篩付きの版。型・効果・両辺の真の事実（外側の事実を除く）・案内の組
  （01-12「Surface checking and acceptance with refinements」）。 -/
  condAs : Option (Ty × Eff × List Pred × Guide) := none

structure Sequence where
  types : List Ty
  terms : List (Option Term)
  effect : Eff
  build : Eff → Guide

structure Branches where
  effect : Eff
  build : Eff → Guide

mutual
  private def guideFailure : Guide → Option Failure
    | .unknown => none
    | .failure failure => some failure
    | .node _ _ children => guidesFailure children
  private def guidesFailure : List Guide → Option Failure
    | [] => none
    | guide :: rest => (guideFailure guide).or (guidesFailure rest)
end

/-- 期待型の伝播中の再推論が失敗した場合も、同じ拒否又は停止を入口へ戻す。 -/
def finish (s : Synth) : CheckInfer.Result Synth :=
  match guideFailure s.guide with
  | none => .ok s
  | some failure => .error failure

private def fail (path : List Nat) (reason : String) : CheckInfer.Result α :=
  .error (.rejected path reason)

private def exhausted (path : List Nat) : CheckInfer.Result α :=
  .error (.stopped path .structural)

private def need (path : List Nat) (reason : String) (x : Option α) : CheckInfer.Result α :=
  match x with | some x => .ok x | none => fail path reason

private def node (a : Ty) (e : Eff) (r : Rule) (h : Hints := {}) (cs : List Guide := []) : Synth :=
  {type := a, effect := e, guide := .node r h cs}

private def effectUnion (q : Check.Input) (e f : Eff) : Eff := Check.union q e f
/-- 束縛した値を除いた外側の文脈の型。束縛した n 個の値を指す篩の層は、外側の文脈で
意味を持たないので、全体が正の位置なら除き、残る値の番号を n だけ戻す
（`CheckOuterValues.outerTypeAt`。呼出しの閉じ方とブロックの出口で同じ定義を使う）。 -/
private def outerType (q : Check.Input) (n : Nat) (t : Ty) : Ty :=
  CheckOuterValues.outerTypeAt q.D.core n t
private def outerEffect (n : Nat) (e : Eff) : Eff := e.renameValues (unshiftValue n 0)

local notation "resultPath!" root:arg => child root 19
local notation "coercionPath!" root:arg => child root 20
local notation "firstArgumentsPath!" root:arg => child root 22
local notation "secondArgumentsPath!" root:arg => child root 23

private theorem result_ne_coercion (path result comparison : List Nat) :
    (resultPath! path) ++ result ≠ (coercionPath! path) ++ comparison :=
  CheckInfer.certificateChildren_ne path (i := 19) (j := 20) (by decide) result comparison

private theorem callArgumentLists_ne (path first second : List Nat) :
    (firstArgumentsPath! path) ++ first ≠ (secondArgumentsPath! path) ++ second :=
  by simpa only [child, List.append_assoc,
    List.singleton_append] using CheckInfer.argumentLists_ne path first second

local notation "recordProof!" certs:arg env:arg premises:arg root:arg goal:arg =>
  logicProofAt certs env premises root 0 goal

private theorem recordProof_ne_coercion (q : Check.Input) (certs : Certificates)
    (Γ : Ctx) (Φ premises : List Pred) (path : List Nat) (goal : Pred) (a b : Ty)
    {c : LogicCertificate}
    (hc : c ∈ CheckDiagnostics.leQueries (inferLe q certs Γ Φ (coercionPath! path) 0 a b)) :
    (logicProof certs premises path 0 goal).query.map (·.path) ≠ c.query.map (·.path) := by
  obtain ⟨tail, _, hq⟩ := inferLe_binary_queries _ _ _ _ _ _ _ _ c hc
  rw [hq]
  change some path ≠ some (child path 20 ++ tail)
  exact fun h => CheckInfer.recordCertificate_ne_coercion path tail
    (by simpa only [child, List.append_assoc, List.singleton_append] using Option.some.inj h)

-- 結果の部分型は子 19、外側からの型の比較は子 20 に置く。式の子と実引数の列は
-- 別の位置から始まるため、部分型の内側の子 0・1 もそれらの証明書を読まない。
private def closeCallResult (q : Check.Input) (certs : Certificates) (env : Ctx)
    (facts : List Pred) (path : List Nat) (n : Nat) (types : List Ty)
    (terms : List (Option Term)) (r : Ty) : Ty × LeCertificate :=
  let legacy := fun _ : Unit =>
    let result := outerType q n r
    (result, inferLe q certs env facts (resultPath! path) 0 r (result.shiftV n 0))
  if certs.bindingMode == .ordinary || !certs.closeValues then legacy ()
  else match CheckOuterValues.outerValues? q.D n types terms r with
    | some (result,proof) =>
        (result, CheckOuterValues.certificateQueries env facts (path ++ [18]) proof
          (limits := certs.constantProductionLimit.map (·, certs.searchLimit)))
    | none => legacy ()


/-- record の構築の節は、自身の篩の証明を同じ `path` の番号 0 に置く。
値の項の代入の証明は、それと別の番号 1 に置いて鍵の衝突を避ける。 -/
private def substitutedIndex : Expr → Nat
  | .record .. => 1
  | _ => 0

/-- 値の篩の導入は、その値の項について論理の証明書を検査する規則を作る。 -/
def coerceExpr (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (e : Expr) (s : Synth) (target : Ty) (allowed : Eff)
    (binding : Bool := false) : Synth :=
  let sameType := rawTyEq q.formation.atoms s.type target
  if sameType && rawEffEq q.formation.atoms s.effect allowed then s
  else if certs.bindingMode == .related && certs.closeValues &&
      (match s.type with | .refined .. => true | _ => false) &&
      sameType then
    node target allowed .E_Sub
      {types := [s.type], effects := [s.effect], subtypes := [.refl s.type]} [s.guide]
  else
    -- 値の項を代入して篩を示す。
    let substituted (result b : Ty) (p : Pred) (t : Term) : Synth :=
      let child := if rawTyEq q.formation.atoms s.type b then s else
        node b s.effect .E_Sub {types := [s.type], effects := [s.effect], subtypes := [inferLe q certs Γ Φ (coercionPath! path) 0 s.type b]} [s.guide]
      node result s.effect .E_Refine {types := [b], predicates := [p], proofs := [logicProofAt certs Γ (Γ.factsWith q.reading ++ Φ) path (substitutedIndex e) (p.open t)]} [child.guide]
    -- 残りの型への部分型は値の項を使わないので、論理の証明を要するときは、分岐の事実と値の項を
    -- 合わせて示せるように、残りの型を値の項の代入で示す。関係は値の代入の後も反射性で足す。
    -- 束縛に限らず、括弧の中の値、戻り値、実引数、要素などの位置でも同じ順序で検査する。
    let bindingGuide (account : Bool) := bindingAs? q.formation.atoms q.D Γ Φ path e s.effect target
      (fun seed =>
        if rawTyEq q.formation.atoms s.type seed then s.guide else
          let coercion := inferLe q certs Γ Φ (coercionPath! path) 0 s.type seed
          let subsumed : Guide := .node .E_Sub {
            types := [s.type]
            effects := [s.effect]
            subtypes := [coercion] } [s.guide]
          match seed, e.valueOf?.bind Val.toTerm? with
          | .refined b p, some t =>
              if !(CheckDiagnostics.leQueries coercion).isEmpty then
                (substituted seed b p t).guide
              else subsumed
          | _, _ => subsumed)
      (account := account) (limits := certs.constantProductionLimit.map (·, certs.searchLimit))
    let widenEffect (base : Synth) :=
      if rawEffEq q.formation.atoms base.effect allowed then base
      else node target allowed .E_Sub {types := [target], effects := [base.effect], subtypes := [.refl target]} [base.guide]
    -- 束縛で、合成した型が右辺の関係を除いた残りの型と一致するときは、残りの型への変換に論理の
    -- 証明が要らないので、関係を反射性で導入して利用者の上限を使わない。一致しない束縛は、残りの型を
    -- 示せるとは限らないので、ほかの位置と同じ順序（従来の候補、E_Refine）で検査する。
    let reflexive := binding && !sameType && (match bindingSeed? q.D e target with
      | some seed => CheckCompare.normTyEq q.formation.atoms s.type seed
      | none => false)
    let related :=
      if reflexive then bindingGuide false
      else if !sameType && s.exprAs.isNone && certs.bindingMode == .related then bindingGuide true
      else none
    if let some g := related then
      widenEffect {type := target, effect := s.effect, guide := g}
    else if let some build := s.exprAs then {type := target,effect := allowed,guide := build target allowed}
    else
      let base := if sameType then s
        else match target, e.valueOf?.bind Val.toTerm? with
        | .refined b p, some t => substituted target b p t
        | _, _ => node target s.effect .E_Sub {types := [s.type], effects := [s.effect], subtypes := [inferLe q certs Γ Φ (coercionPath! path) 0 s.type target]} [s.guide]
      widenEffect base

/-- 選んだ束縛位置だけで元の値との関係を付ける。 -/
def bindValue (mode : BindingMode) (q : Check.Input) (certs : Certificates)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (e : Expr) (s : Synth) : Synth × Option Term :=
  if mode == .ordinary || certs.bindingMode == .ordinary then (s, none)
  else match bindingAt? q.D Γ Φ path e s.type s.effect s.guide
      (limits := certs.constantProductionLimit.map (·, certs.searchLimit)) with
    | none => (s, none)
    | some (t,g,u) => ({type := t, effect := s.effect, guide := g}, some u)

/-- 型と効果の拡張を、元の推論結果を子に持つ規則として生成する。 -/
def coerceBlock (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (s : Synth) (target : Ty) (allowed : Eff) : Synth :=
  if rawTyEq q.formation.atoms s.type target && rawEffEq q.formation.atoms s.effect allowed then s
  else if certs.bindingMode == .related && certs.closeValues &&
      (match s.type with | .refined .. => true | _ => false) &&
      rawTyEq q.formation.atoms s.type target then
    node target allowed .B_Sub
      {types := [s.type], effects := [s.effect], subtypes := [.refl s.type]} [s.guide]
  else if let some build := s.blockAs then {type := target,effect := allowed,guide := build target allowed}
  else node target allowed .B_Sub
    {types := [s.type], effects := [s.effect], subtypes := [inferLe q certs Γ Φ (coercionPath! path) 0 s.type target]} [s.guide]

private def headInfo (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx)
    (path : List Nat) (e : Expr) : CheckInfer.Result (Tel × List DictEv × HeadGuide) := do
  let hg ← need path "call head cannot be resolved" (inferHeadGuide q C Γ path e)
  let (t, ds) ← need path "call signature is invalid"
    (CheckArguments.head q.formation q.D q.B q.satDec q.admitsDec q.admitsRDec rows C Γ path e hg)
  pure (t, ds, hg)

private def fnTel (q : Check.Input) (path : List Nat) (t : Ty) : CheckInfer.Result Tel :=
  match t.normWith q.formation.atoms with
  | .dependentFn t => .ok t
  | .fn ns ps r e => .ok (Ty.toTel ns ps r e)
  | .refined (.dependentFn t) _ => .ok t
  | .refined (.fn ns ps r e) _ => .ok (Ty.toTel ns ps r e)
  | _ => fail path "expected a function type"

local notation "reverseJoinCertificate!" q:arg certs:arg env:arg facts:arg root:arg a:arg b:arg =>
  inferLe q certs env facts (resultPath! root) 1 b a

private theorem joinCertificates_ne (q : Check.Input) (certs : Certificates)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (a b : Ty) {forward reverse : LogicCertificate}
    (hf : forward ∈ CheckDiagnostics.leQueries (inferLe q certs Γ Φ path 0 a b))
    (hr : reverse ∈ CheckDiagnostics.leQueries (reverseJoinCertificate! q certs Γ Φ path a b)) :
    reverse.query.map (·.path) ≠ forward.query.map (·.path) := by
  obtain ⟨f, binary, hforward⟩ := inferLe_binary_queries _ _ _ _ _ _ _ _ forward hf
  obtain ⟨r, _, hreverse⟩ := inferLe_binary_queries _ _ _ _ _ _ _ _ reverse hr
  rw [hreverse, hforward]
  intro h
  exact CheckInfer.reverseJoin_ne_forward path f r binary
    (by simpa only [child, List.append_assoc, List.singleton_append] using Option.some.inj h)

/-- 型の結合の探索が両方向で失敗した場合、検査した論理の問い合わせも保持する。`if`・`else if` は、規則の位置の
番号 1 以上を条件の枝の事実が使うので、規則の位置の子 3 を渡して呼ぶ。逆方向はさらに子 19 へ進む。
型の比較が再帰中に index を 0 に戻す場合も、順方向の型の子 0・1 と位置が重ならない
（設計書 01-12「Finite guides and independent checking」）。 -/
private def joinType (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (a b : Ty) : CheckInfer.Result (Ty × List LogicCertificate) :=
  let ab := inferLe q certs Γ Φ path 0 a b
  if LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab then .ok (b, [])
  else
    let ba := reverseJoinCertificate! q certs Γ Φ path a b
    if LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps b a ba then .ok (a, [])
    else
      if certs.bindingMode == .related && rawTyEq q.formation.atoms a.core b.core then .ok (a.core, []) else
      let observed := CheckDiagnostics.leQueries ab ++ CheckDiagnostics.leQueries ba
      let joined := match a.normWith q.formation.atoms, b.normWith q.formation.atoms with
        | .fn ns ps r e, .fn ms qs t f =>
            if decide (ns = ms) && CheckArguments.tysEq q.formation.atoms ps qs && normTyEq q.formation.atoms r t then
              .fn ns ps r (effectUnion q e f) else a
        | _, _ => a
      .ok (joined, observed)

private def joinChoice (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (a b : Ty) : CheckInfer.Result (Ty × List LogicCertificate) :=
  match q.joinGuides path with
  | some guide => do
      unless Check.guideTypeSupported guide do fail path "join guide type is not supported"
      let guide := CheckFinite.ty q.formation.atoms guide
      if Check.annotation q C Γ path guide then .ok (guide, [])
      else fail path "join guide is not a valid type"
  | none => joinType q certs Γ Φ (child path 3) a b

private def valTelInfo (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (vs : List Val) (t : Tel) :
    CheckInfer.Result (Ty × Eff × List ElemGuide) :=
  need path "dependent argument signature mismatch" (inferValsTel q certs C Γ0 k Γ Φ path vs t)

private def valTysInfo (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx) (k : Nat)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (vs : List Val) (as : List Ty) :
    CheckInfer.Result (List ElemGuide) :=
  need path "argument type mismatch" (inferValsTys q certs C Γ0 k Γ Φ path vs as)

private abbrev BranchProofs := List (Pred × LogicCertificate)

local notation "branchCandidateIndex!" outer:arg width:arg value:arg i:arg =>
  factIndex outer width value i

private theorem branchCandidateIndex_spec (outer width : Nat) (extra : List Pred)
    (bound : extra.length ≤ width) (value : Bool) {entry : Pred × Nat}
    (h : entry ∈ extra.zipIdx outer) :
    ∃ i < width, entry.2 = outer + i ∧
      (branchCandidateIndex! outer width value entry.2) = factIndex outer width value (outer + i) := by
  have hlo := List.le_snd_of_mem_zipIdx h
  have hhi := List.snd_lt_add_of_mem_zipIdx h
  refine ⟨entry.2 - outer, by omega, by omega, ?_⟩
  rw [show outer + (entry.2 - outer) = entry.2 by omega]

private theorem branchCandidates_true_ne_false (outer width : Nat) (extra : List Pred)
    (bound : extra.length ≤ width) {entry : Pred × Nat}
    (h : entry ∈ extra.zipIdx outer) (j : Nat) :
    (branchCandidateIndex! outer width true entry.2) ≠ factIndex outer width false j := by
  obtain ⟨i, hi, _, key⟩ := branchCandidateIndex_spec outer width extra bound true h
  rw [key]
  exact CheckInfer.factIndex_candidate_true_ne_false hi j

/-- 採否を決める前の事実の列で鍵を振り、採用した証明を案内へそのまま渡す。 -/
private def branchProofs (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (t : Ty) (value : Bool) (width : Nat) (extra : List Pred) : BranchProofs :=
  let premise := (Γ.extend t).factsWith q.reading ++ boolCond (.var 0) value :: Φ.map Pred.lift
  let proof (goal : Pred) (index : Nat) :=
    logicProofAt certs (Γ.extend t) premise path index (goal.shiftV 1 0)
  let outer := Φ.zipIdx.map fun (goal, i) => (goal, proof goal (factIndex Φ.length width value i))
  (extra.zipIdx Φ.length).foldl (fun facts (goal, i) =>
    let index := branchCandidateIndex! Φ.length width value i
    let c := proof goal index
    match c.result q.proofSteps premise (goal.shiftV 1 0) with
    | .rejected | .unknown (some .stepsExhausted) => if (certs.logic path index).isSome then facts ++ [(goal, c)] else facts
    | .proved | .unknown _ => facts ++ [(goal, c)]) outer

/-- 採用済みの事実数にかかわらず、推論は採否前の列の位置を追加候補の鍵に使う。 -/
private theorem branchProofs_candidate_keys (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (t : Ty) (value : Bool) (width : Nat) (extra : List Pred) :
    branchProofs q certs Γ Φ path t value width extra =
      let premise := (Γ.extend t).factsWith q.reading ++ boolCond (.var 0) value :: Φ.map Pred.lift
      let proof (goal : Pred) (index : Nat) :=
        logicProofAt certs (Γ.extend t) premise path index (goal.shiftV 1 0)
      let outer := Φ.zipIdx.map fun (goal, i) => (goal, proof goal (factIndex Φ.length width value i))
      (extra.zipIdx Φ.length).foldl (fun facts (goal, i) =>
        let c := proof goal (factIndex Φ.length width value i)
        match c.result q.proofSteps premise (goal.shiftV 1 0) with
        | .rejected | .unknown (some .stepsExhausted) =>
            if (certs.logic path (factIndex Φ.length width value i)).isSome then
              facts ++ [(goal, c)] else facts
        | .proved | .unknown _ => facts ++ [(goal, c)]) outer := rfl

/-- 棄却で候補の番号に欠番が生じても、採用した事実の数は外側の事実と候補の幅の和を超えない。 -/
private theorem branchProofs_length (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (t : Ty) (value : Bool) (width : Nat)
    (extra : List Pred) (bound : extra.length ≤ width) :
    (branchProofs q certs Γ Φ path t value width extra).length ≤ Φ.length + width := by
  unfold branchProofs
  dsimp only
  refine Nat.le_trans (foldl_length_le_succ _ ?_ _ _) ?_
  · intro facts entry
    rcases entry with ⟨goal, i⟩
    dsimp only
    split <;> first | (split <;> simp) | simp
  · simpa only [List.length_zipIdx, List.length_map] using Nat.add_le_add_left bound Φ.length

/-- 葉の事実の候補の幅（旧候補は外側の篩一つ、関係を付ける候補は全ての篩の数）。 -/
private def branchWidth (certs : Certificates) (t : Ty) : Nat :=
  if certs.bindingMode == .ordinary then 1 else t.refinementPredicates.length

/-- 旧候補は外側の篩一つ、関係を付ける候補は全ての篩の連言を内側から読む。篩は値で開き、
比較の同値の篩は極性で簡約する（`CheckStructural.openFact`）。 -/
private def leafGoals (q : Check.Input) (certs : Certificates) (t : Ty) (value : Bool) : List Pred :=
  if certs.bindingMode == .ordinary then
    match t with | .refined (.base .boolean) p => [CheckStructural.openFact p value] | _ => []
  else if rawTyEq q.formation.atoms t.core (.base .boolean) then
    t.refinementPredicates.map (CheckStructural.openFact · value) else []

private theorem leafGoals_length (q : Check.Input) (certs : Certificates) (t : Ty) (value : Bool) :
    (leafGoals q certs t value).length ≤ branchWidth certs t := by
  unfold leafGoals branchWidth
  split
  · split <;> simp
  · split <;> simp

/-- 葉の事実。どの候補も、条件の値の自己の事実と `boolCond (var 0) value` だけを残す構造的な証明書
（`CheckStructural.leafFact`）で示せれば、外の照会を作らない。どれかを組めなければ、従来の照会に戻す。 -/
private def branchFacts (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (t : Ty) (value : Bool) : BranchProofs :=
  let goals := leafGoals q certs t value
  let width := branchWidth certs t
  let premise := (Γ.extend t).factsWith q.reading ++ boolCond (.var 0) value :: Φ.map Pred.lift
  let sources := ((t.shiftV 1 0).assumeWith q.reading).map (·.open (.var 0))
  let proof (goal : Pred) := CheckStructural.leafFact sources value premise (goal.shiftV 1 0)
  if goals.all fun goal => (proof goal).isSome then
    branchProofs q certs Γ Φ path t value width [] ++
      goals.map fun goal => (goal, (proof goal).getD (CheckStructural.structural (.use 0)))
  else branchProofs q certs Γ Φ path t value width goals

private theorem branchProofs_nil_length (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (t : Ty) (value : Bool) (width : Nat) :
    (branchProofs q certs Γ Φ path t value width []).length = Φ.length := by
  simp [branchProofs]

private theorem branchFacts_length (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (t : Ty) (value : Bool) :
    (branchFacts q certs Γ Φ path t value).length ≤ Φ.length + branchWidth certs t := by
  have bound := leafGoals_length q certs t value
  unfold branchFacts
  dsimp only
  split
  · simp only [List.length_append, branchProofs_nil_length, List.length_map]; omega
  · exact branchProofs_length q certs Γ Φ path t value _ _ bound


/-- 条件の版の事実。版の型の篩の項 `not (v = true) or Fi`（or の版は `v = true or Gi`）を、前提の探索をせずに
構造的な証明書で示す（`CheckStructural`）。どれかを組めなければ、従来の照会に戻す。 -/
private def versionProofs (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (t : Ty) (value : Bool) (width : Nat) (extra : List Pred) : BranchProofs :=
  let premise := (Γ.extend t).factsWith q.reading ++ boolCond (.var 0) value :: Φ.map Pred.lift
  let left := if value then CheckStructural.andLeft else CheckStructural.orLeft
  let proof (goal : Pred) := CheckStructural.versionFact left value premise (goal.shiftV 1 0)
  if extra.all fun goal => (proof goal).isSome then
    branchProofs q certs Γ Φ path t value width [] ++
      extra.map fun goal => (goal, (proof goal).getD (CheckStructural.structural (.use 0)))
  else branchProofs q certs Γ Φ path t value width extra

private theorem versionProofs_length (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (t : Ty) (value : Bool) (width : Nat)
    (extra : List Pred) (bound : extra.length ≤ width) :
    (versionProofs q certs Γ Φ path t value width extra).length ≤ Φ.length + width := by
  unfold versionProofs
  cases value <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split
  all_goals first
    | (simp only [List.length_append, branchProofs_nil_length, List.length_map]; omega)
    | exact branchProofs_length q certs Γ Φ path t _ width extra bound

private def factsHints (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (t : Ty) (facts : List BranchProofs) : Hints :=
  {types := [t], facts := facts.map (·.map Prod.fst),
   subtypes := [inferLe q certs (Γ.extend t) (Φ.map Pred.lift) path 0 (t.shiftV 1 0) (.base .boolean)],
   proofLists := facts.map (·.map Prod.snd)}

/-- 条件の位置の and の篩付きの結果の型
`Boolean{v | (not (v = true) or F1) and … and (not (v = true) or Fn)}`。
事実 Fi は外側の文脈の番号で書き、篩の束縛の下へ一つ移す（`CheckStructural.versionPred`）。 -/
private def andType (facts : List Pred) : Ty :=
  .refined (.base .boolean) (CheckStructural.versionPred CheckStructural.andLeft facts)

/-- 条件の位置の or の篩付きの結果の型 `Boolean{v | (v = true or G1) and … and (v = true or Gn)}`。
事実 Gi は両辺の偽の事実で、外側の文脈の番号で書き、篩の束縛の下へ一つ移す。 -/
private def orType (facts : List Pred) : Ty :=
  .refined (.base .boolean) (CheckStructural.versionPred CheckStructural.orLeft facts)

/-- 条件の版が or の型（偽の枝へ事実を渡す版）か。and の型は各項の左の選言肢が `not` なので区別できる。 -/
private def orCondTy : Ty → Bool
  | .refined (.base .boolean) p => match p.conjuncts with
    | .or (.compare .boolean .eq (.var 0) (.boolean true)) _ :: _ => true
    | _ => false
  | _ => false

/-- and の版だけを返す（or の版は and の左右の事実に使わない）。 -/
private def andCond? (s : Synth) : Option (Ty × Eff × List Pred × Guide) :=
  s.condAs.filter fun c => !orCondTy c.1

/-- or の版だけを返す。 -/
private def orCond? (s : Synth) : Option (Ty × Eff × List Pred × Guide) :=
  s.condAs.filter fun c => orCondTy c.1

/-- 条件に使う版。or の版は、偽の枝の事実を後ろの文へ渡す if だけの形（`orFalse`）でだけ使う。 -/
private def condShape (sc : Synth) (orFalse : Bool) : Option (Ty × Eff × List Pred × Guide) :=
  if orFalse then sc.condAs else andCond? sc

/-- 版の事実を渡す側の枝（and は真、or は偽）では事実の列を、もう一方では空の列を返す。 -/
private def condFacts (t : Ty) (value : Bool) (facts : List Pred) : List Pred :=
  if value == !orCondTy t then facts else []

private theorem condFacts_length (t : Ty) (value : Bool) (facts : List Pred) :
    (condFacts t value facts).length ≤ facts.length := by
  unfold condFacts; split <;> simp

/-- 条件が篩付きの and なら、真の枝へ両辺の事実を足し、偽の枝へは外側の事実だけを渡す
（設計書 01-12「Surface checking and acceptance with refinements」）。 -/
private def condition (q : Check.Input) (certs : Certificates) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (sc : Synth) (choices : List Bool) (orFalse : Bool := false) :
    Synth × List Pred × List Pred × Hints :=
  let (s, prove) := match condShape sc orFalse with
    | some (t, ef, facts, g) =>
        let s : Synth := {type := t, effect := ef, guide := g}
        (s, fun value => versionProofs q certs Γ Φ path t value facts.length (condFacts t value facts))
    | none => (sc, branchFacts q certs Γ Φ path sc.type)
  let fy := if choices.contains true then prove true else []
  let fn := if choices.contains false then prove false else []
  (s, (if choices.contains true then fy.map Prod.fst else Φ),
    (if choices.contains false then fn.map Prod.fst else Φ),
    factsHints q certs Γ Φ path s.type (choices.map fun value => if value then fy else fn))

private theorem condition_length (q : Check.Input) (certs : Certificates) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (sc : Synth) (choices : List Bool) (orFalse : Bool) :
    let width := match condShape sc orFalse with
      | some (_, _, facts, _) => facts.length
      | none => branchWidth certs sc.type
    let (_, fy, fn, _) := condition q certs Γ Φ path sc choices orFalse
    fy.length ≤ Φ.length + width ∧ fn.length ≤ Φ.length + width := by
  cases hcond : condShape sc orFalse with
  | none =>
    constructor
    · by_cases chosen : true ∈ choices
      · simpa [condition, hcond, chosen] using branchFacts_length q certs Γ Φ path sc.type true
      · simp [condition, hcond, chosen]
    · by_cases chosen : false ∈ choices
      · simpa [condition, hcond, chosen] using branchFacts_length q certs Γ Φ path sc.type false
      · simp [condition, hcond, chosen]
  | some c =>
    rcases c with ⟨t, ef, facts, guide⟩
    constructor
    · by_cases chosen : true ∈ choices
      · simpa [condition, hcond, chosen] using
          versionProofs_length q certs Γ Φ path t true facts.length _ (condFacts_length t true facts)
      · simp [condition, hcond, chosen]
    · by_cases chosen : false ∈ choices
      · simpa [condition, hcond, chosen] using
          versionProofs_length q certs Γ Φ path t false facts.length _ (condFacts_length t false facts)
      · simp [condition, hcond, chosen]

/-- ハンドラの効果の反復。最後に同じ案内を厳密な規則で再検査する。 -/
private def fixedEffects (q : Check.Input) (path : List Nat) (step : Eff → CheckInfer.Result Eff) :
    Nat → Eff → CheckInfer.Result Eff
  | 0, _ => .error (.stopped path .handlerIteration)
  | n+1, e => do
      let f ← step e
      let next := effectUnion q e f
      if rawEffEq q.formation.atoms e next then pure e else fixedEffects q path step n next

private def substEff (q : Check.Input) (ts : List Ty) (es : List Eff) (e : Eff) : Eff :=
  Eff.normWith q.formation.atoms (Eff.rawBind (typeEnvAt 0 ts es) e)

private def clauseRange (q : Check.Input) (e : Eff) (op : OpRef) : RangeExpr :=
  match op with
  | .prim b => match (q.B.sig b).bind PrimSig.opEff with
    | some l => match q.formation.atoms.find? (fun a => match a with
        | .name n (.fixed _) => decide (n = l) && e.test a | _ => false) with
      | some (.name _ (.fixed r)) => r
      | _ => .absolute .top
    | none => .absolute .top
  | _ => .absolute .top

private def inferJoinFuel (q : Check.Input) (certs : Certificates) (C : TypeCtx) (Γ0 : Ctx)
    (t : Tel) (k : Nat) (Γ : Ctx) (Φ : List Pred) (depth : Nat) (left : Val)
    (path : List Nat) : Nat → List Val → CheckInfer.Result (Eff × Guide)
  | 0, _ => exhausted path
  | fuel+1, right :: rest => do
      let (r,ec,gs) ← valTelInfo q certs C Γ0 k Γ Φ path [left,right.rename (· + depth)] (Tel.shiftV k 0 t)
      if rest.isEmpty then
        pure (ec,.node .Join_last {types := [r],effects := [ec],arguments := [gs],subtypes := [inferLe q certs Γ Φ (resultPath! path) 0 r (.base .string)]} [])
      else
        let (ef,g) ← inferJoinFuel q certs C Γ0 t (k+1) (Γ.extend r) (Φ.map Pred.lift) (depth+1) (.var 0)
          (child path 0) fuel rest
        pure (effectUnion q ec (outerEffect 1 ef),.node .Join_step {types := [r],effects := [ec],arguments := [gs]} [g])
  | _, [] => fail path "missing string join argument"

private def inferJoinParts (q : Check.Input) (certs : Certificates) (rows : List Bool) (C : TypeCtx)
    (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (path : List Nat) (values : List Val) : CheckInfer.Result (Eff × Guide) :=
  match values with
  | [] => pure (Eff.empty,.node .JoinParts_empty {} [])
  | [v] => do
      let gs ← valTysInfo q certs C Γ0 k Γ Φ path [v] [.base .string]
      pure (Eff.empty,.node .JoinParts_single {arguments := [gs]} [])
  | v::x::xs => do
      let (b,ts) ← need path "string concatenation operator is missing" (q.opPrim (.binary .add) (.base .string))
      let (t,_,hg) ← headInfo q rows C Γ0 path (.primName b ts [] [])
      let (ef,g) ← inferJoinFuel q certs C Γ0 t k Γ Φ 0 v (child path 0) (xs.length+2) (x::xs)
      pure (ef,.node .JoinParts_many {heads := [hg]} [g])

mutual
  private def exprNodes : Expr → Nat
    | .constE _ e | .paren e | .returnE _ e | .neg _ e | .not e | .resume _ e
    | .tryResult _ _ _ e | .tryOption _ _ _ e => 1 + exprNodes e
    | .block b | .lazyE b => 1 + blockNodes b
    | .builderOp _ _ es _ | .conCall _ _ es | .record _ _ _ es | .list _ es => 1 + exprsNodes es
    | .recordUpdate _ _ _ _ e es | .call e _ _ es => 1 + exprNodes e + exprsNodes es
    | .pipe e f | .binary _ _ e f | .and e f | .or e f => 1 + exprNodes e + exprNodes f
    | .partialCall e _ as _ _ => 1 + exprNodes e + holesNodes as
    | .partialCon _ _ as => 1 + holesNodes as
    | .lam _ _ _ _ b => 1 + blockNodes b
    | .ifOnly e b => 1 + exprNodes e + blockNodes b
    | .ite e y n => 1 + exprNodes e + blockNodes y + blockNodes n
    | .elseIf e y n => 1 + exprNodes e + blockNodes y + exprNodes n
    | .matchE _ e as => 1 + exprNodes e + armsNodes as
    | .withE _ e b => 1 + exprNodes e + blockNodes b
    | .handleE b cs => 1 + blockNodes b + clausesNodes cs
    | .handleFail _ _ b c => 1 + blockNodes b + blockNodes c
    | .tryResultDie _ _ _ _ _ _ e m | .tryOptionDie _ _ _ _ e m => 1 + exprNodes e + messageNodes m
    | .listSpread _ f bs e as => 1 + exprNodes f + exprsNodes bs + exprNodes e + exprsNodes as
    | .interpolation ps es fs => 1 + ps.length + exprsNodes es + exprsNodes fs
    | _ => 1
  private def exprsNodes : Exprs → Nat
    | .nil => 1
    | .cons e es => 1 + exprNodes e + exprsNodes es
  private def holesNodes : HoleArgs → Nat
    | .nil => 1
    | .hole _ _ _ rest => 1 + holesNodes rest
    | .expr _ _ e rest => 1 + exprNodes e + holesNodes rest
  private def armsNodes : Arms → Nat
    | .nil => 1
    | .cons _ g b rest => 1 + messageNodes g + blockNodes b + armsNodes rest
  private def clausesNodes : Clauses → Nat
    | .nil => 1
    | .cons _ _ _ b rest _ _ => 1 + blockNodes b + clausesNodes rest
  private def blockNodes : Block → Nat
    | .empty => 1
    | .builderBind _ rest => 1 + blockNodes rest
    | .last e | .lastBind _ _ e | .lastDiscard e | .lastPat _ _ _ e => 1 + exprNodes e
    | .bind _ _ e rest | .discard e rest | .seq e rest | .bindPat _ _ _ e rest => 1 + exprNodes e + blockNodes rest
  private def messageNodes : Option Expr → Nat
    | none => 1
    | some e => 1 + exprNodes e
end

mutual
  def inferExprFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
      (path : List Nat) (e : Expr) : CheckInfer.Result Synth :=
    (match fuel with
    | 0 => exhausted path
    | fuel+1 => match e with
      | .local i => do
          let a ← need path "local is missing or hidden" ((Γ[i]?).join)
          pure (node a Eff.empty .E_Local)
      | .literal l => pure (node l.toConst.type Eff.empty .E_Literal)
      | .negInt _ => pure (node (.base .integer) Eff.empty .E_NegInt)
      | .negFloat _ => pure (node (.base .float) Eff.empty .E_NegFloat)
      | .negDecimal _ _ => pure (node (.base .decimal) Eff.empty .E_NegDecimal)
      | .negInteger8 _ => pure (node (.base .integer8) Eff.empty .E_NegInteger8)
      | .negInteger16 _ => pure (node (.base .integer16) Eff.empty .E_NegInteger16)
      | .negInteger32 _ => pure (node (.base .integer32) Eff.empty .E_NegInteger32)
      | .negFloat32 _ => pure (node (.base .float32) Eff.empty .E_NegFloat32)
      | .unit => pure (node (.base .unit) Eff.empty .E_Unit)
      | .constE a body => do
          let (q, certs) := match q.constantProductionSteps path with
            | none => (q, certs)
            | some steps =>
              let limit := Check.scaleProofSteps steps (q.constantStepMultiplier path)
              ({q with proofSteps := limit},
                {certs with searchLimit := limit, constantProductionLimit := some steps})
          let s ← inferExprFuel fuel q certs rows [] C (Γ.map fun _ => none) [] R .other (child path 0) body
          let s := coerceExpr q certs (Γ.map fun _ => none) [] (child path 0) body s a Eff.empty
          pure (node a Eff.empty .E_Const {} [s.guide])
      | .funName _ _ _ _ | .primName _ _ _ _ | .opName _ _ _ => do
          let (t, _, hg) ← headInfo q rows C Γ path e
          let rule := match e with | .funName .. => Rule.E_Fun | .primName .. => .E_Prim | _ => .E_Op
          pure (node (.dependentFn t) Eff.empty rule {heads := [hg]})
      | .externalName _ _ => do
          let (t, _, _) ← headInfo q rows C Γ path e
          pure (node (.dependentFn t) Eff.empty .E_ExternalName)
      | .funDicts _ _ _ ds names ps ret eff _ | .opDicts _ _ ds names ps ret eff _
      | .methName _ _ _ _ ds names ps ret eff _ => do
          unless DictEv.inScopeList ds do fail path "clause dictionary scope mismatch"
          let (t, _, hg) ← headInfo q rows C Γ path e
          -- 仮引数の列は依存列として読む。先行する仮引数を参照しない列は、外側へ戻した列の関数型で型付ける
          -- （E_FunDicts）。参照する列は、依存列のまま束縛し、交換が与えた結果の型と潜在効果の依存する関数型で
          -- 型付ける（E_DictValueDep）。
          if paramsIndependent ps 0 then
            let qs := outerParams ps 0
            let k := qs.length
            let env := bindParams (hideConts Γ) qs
            let facts := liftMany k Φ
            let (r', ec', gs) ← valTelInfo q certs C (hideConts Γ) k env facts path
              (ds.map (fun d => d.toVal.rename (· + k)) ++ boundVars k) (Tel.shiftV k 0 t)
            let r := outerType q k r'; let ec := outerEffect k ec'
            let rule := match e with | .funDicts .. => Rule.E_FunDicts | .opDicts .. => .E_OpDicts | _ => .E_MethName
            pure (node (.fn names qs r ec) Eff.empty rule
              {types := [r, r'], effects := [ec, ec'], heads := [hg], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r' (r.shiftV k 0)]})
          else
            let k := ps.length
            let env := (hideConts Γ).extendMany ps
            let facts := liftMany k Φ
            let (r', ec', gs) ← valTelInfo q certs C Γ k env facts path
              (ds.map (fun d => d.toVal.rename (· + k)) ++ boundVars k) (Tel.shiftV k 0 t)
            pure (node (.dependentFn (signatureTel names ps ret eff)) Eff.empty .E_DictValueDep
              {types := [r'], effects := [ec'], heads := [hg], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r' ret]})
      | .raise t error => pure (node (.fn ["error"] [error] t (Check.singleFailure q error)) Eff.empty .E_Raise)
      | .nullCon c ts => do
          let cd ← need path "unknown constructor" (q.D.cons c)
          pure (node (.data cd.data ts) Eff.empty .E_NullCon)
      | .conValue c ts names ps => do
          let cd ← need path "unknown constructor" (q.D.cons c)
          let k := ps.length
          let gs ← valTysInfo q certs C Γ k (bindParams (hideConts Γ) ps) (liftMany k Φ) path
            (boundVars k) (cd.args.map (CheckFormation.substTy q.formation (shiftTs k ts) []))
          pure (node (.fn names ps (.data cd.data ts) Eff.empty) Eff.empty .E_ConValue {arguments := [gs]})
      | .paren e => do
          let s ← inferExprFuel fuel q certs rows Δ C Γ Φ R p (child path 0) e
          pure {node s.type s.effect .E_Paren {} [s.guide] with
            exprAs := some fun t ef => .node .E_Paren {} [(coerceExpr q certs Γ Φ (child path 0) e s t ef).guide]
            condAs := s.condAs.map fun (t, ef, facts, g) => (t, ef, facts, .node .E_Paren {} [g])}
      | .block b => do
          let s ← inferBlockFuel fuel q certs rows Δ C Γ Φ R p (child path 0) b
          pure {node s.type s.effect .E_Block {} [s.guide] with exprAs := some fun t ef => .node .E_Block {} [(coerceBlock q certs Γ Φ (child path 0) s t ef).guide]}
      | .builderOp op _ args kind => do
          let ss ← inferExprsFuel fuel .ordinary q certs rows Δ C Γ Φ R (child path 0) args
          let k := ss.types.length
          let gs ← valTysInfo q certs C Γ k (bindParams Γ ss.types) (liftMany k Φ) path
            (boundVars k) (op.parameters (renameKind (· + k) kind))
          pure (node (op.resultType kind) ss.effect .E_BuilderOp {typeLists := [ss.types], arguments := [gs]} [ss.build ss.effect])
      | .conCall c ts args | .record c ts _ args => do
          let cd ← need path "unknown constructor" (q.D.cons c)
          let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 0) args
          let k := ss.types.length
          let positions := match e with | .record _ _ positions _ => positions | _ => List.range k
          let values := recordFields positions.length positions (boundVars k) (.const .unit)
          let env := bindParams Γ ss.types; let facts := liftMany k Φ
          let gs ← valTysInfo q certs C Γ k env facts path values
            (cd.args.map (CheckFormation.substTy q.formation (shiftTs k ts) []))
          let base := Ty.data cd.data ts
          let h : Hints := {typeLists := [ss.types], arguments := [gs]}
          match e, q.D.records c with
          | .record .., some rd =>
              let pred := rd.refinement c
              pure (node (.refined base pred) ss.effect .E_RecordRefined
                {h with proofs := [recordProof! certs env (env.factsWith q.reading ++ facts) path
                  ((liftRef k pred).open (.dataValue c (Val.toTermSlots values)))]} [ss.build ss.effect])
          | .record .., none => pure (node base ss.effect .E_Record h [ss.build ss.effect])
          | _, _ => pure (node base ss.effect .E_ConCall h [ss.build ss.effect])
      | .recordUpdate c ts n positions base args => do
          let cd ← need path "unknown record constructor" (q.D.cons c)
          let sb ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) base
          let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 1) args
          let source := Ty.data cd.data ts; let k := ss.types.length + 1
          let δ ← need path "record update pattern is invalid" (CheckPatterns.altsTy q.formation q.D.core
            [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩] (source.shiftV k 0))
          let env := bindParams (bindParams Γ (source :: ss.types)) δ
          let facts := liftMany δ.length (liftMany k Φ)
          let values := recordUpdateValues c n positions (boundVars ss.types.length)
          let gs ← valTysInfo q certs C env 0 env facts (firstArgumentsPath! path) values
            (cd.args.map (CheckFormation.substTy q.formation (shiftTs (k + δ.length) ts) []))
          let ef := effectUnion q sb.effect ss.effect
          let sb := coerceExpr q certs Γ Φ (child path 0) base sb source ef
          let h : Hints := {typeLists := [ss.types], arguments := [gs]}
          match q.D.records c with
          | none => pure (node source ef .E_RecordUpdate h [sb.guide, ss.build ef])
          | some rd =>
              let pred := rd.refinement c
              pure (node (.refined source pred) ef .E_RecordUpdateRefined
                {h with proofs := [recordProof! certs env (env.factsWith q.reading ++ facts) path
                  ((liftRef (k + δ.length) pred).open (.dataValue c (Val.toTermSlots values)))]} [sb.guide, ss.build ef])
      | .call f _ positions args => do
          match directCallee f with
          | some _ =>
              let (t, ds, hg) ← headInfo q rows C Γ path f
              if let some values := callValues? f args then
                let (r, ec, gs) ← valTelInfo q certs C Γ 0 Γ Φ path
                  (DictEv.toValList ds ++ recordFields positions.length positions values (.const .unit)) t
                let rule := match f with | .externalName .. => Rule.E_CallExternalValues | _ => .E_CallDirectValues
                pure {node r ec rule
                  {types := [r], effects := [ec], arguments := [gs], heads := [hg], subtypes := [.refl r]} [] with
                  exprAs := some fun target allowed => .node rule
                    {types := [r], effects := [ec], arguments := [gs], heads := [hg],
                     subtypes := [inferLe q certs Γ Φ (resultPath! path) 0 r target]} []}
              else
               let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 0) args.evaluated
               let k := ss.types.length; let env := bindParams Γ ss.types; let facts := liftMany k Φ
               let vs := ds.map (fun d => d.toVal.rename (· + k)) ++ recordFields positions.length positions (argValues k args.argPlan) (.const .unit)
               let tx := match f with | .externalName .. => t | _ => Tel.shiftV k 0 t
               let (r, ec, gs) ← valTelInfo q certs C Γ k env facts path vs tx
               let (result,resultCert) := closeCallResult q certs env facts path k ss.types ss.terms r; let ef := effectUnion q ss.effect (outerEffect k ec)
               let rule := match f with | .externalName .. => Rule.E_CallExternal | _ => .E_CallDirect
               pure {node result ef rule {types := [r], typeLists := [ss.types], effects := [ec], arguments := [gs], heads := [hg], subtypes := [resultCert]} [ss.build ef] with exprAs := some fun target allowed => .node rule {types := [r], typeLists := [ss.types], effects := [ec], arguments := [gs], heads := [hg], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV k 0)]} [ss.build allowed]}
          | none =>
              let sf ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) f
              let t ← fnTel q path sf.type
              let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 1) args
              let k := ss.types.length+1; let env := bindParams Γ (.dependentFn t :: ss.types); let facts := liftMany k Φ
              let (r, ec, gs) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path)
                (recordFields ss.types.length positions (boundVars ss.types.length) (.const .unit)) (Tel.shiftV k 0 t)
              let (result,resultCert) := closeCallResult q certs env facts path k (.dependentFn t :: ss.types) (none :: ss.terms) r; let ef := effectUnion q sf.effect (effectUnion q ss.effect (outerEffect k ec))
              let gf := (coerceExpr q certs Γ Φ (child path 0) f sf (.dependentFn t) ef).guide
              pure {node result ef .E_Call {types := [r], typeLists := [ss.types], effects := [ec], signatures := [t], arguments := [gs], subtypes := [resultCert]} [gf, ss.build ef] with exprAs := some fun target allowed => .node .E_Call {types := [r], typeLists := [ss.types], effects := [ec], signatures := [t], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV k 0)]} [(coerceExpr q certs Γ Φ (child path 0) f sf (.dependentFn t) allowed).guide, ss.build allowed]}
      | .binary op t lhs rhs =>
          if certs.bindingMode == .ordinary || !certs.operatorRelations then do
            let (b, ts) ← need path "operator has no primitive" (q.opPrim (.binary op) t)
            let (sg, _, hg) ← headInfo q rows C Γ path (.primName b ts [] [])
            let sl ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) lhs
            let sr ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 1) rhs
            let env := bindParams Γ [t,t]; let facts := liftMany 2 Φ
            let (r, ec, gs) ← valTelInfo q certs C Γ 2 env facts (firstArgumentsPath! path) [.var 1, .var 0] (Tel.shiftV 2 0 sg)
            let result := outerType q 2 r; let ef := effectUnion q sl.effect (effectUnion q sr.effect (outerEffect 2 ec))
            pure {node result ef .E_Binary {types := [r], effects := [ec], arguments := [gs], heads := [hg], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (result.shiftV 2 0)]}
              [(coerceExpr q certs Γ Φ (child path 0) lhs sl t ef).guide, (coerceExpr q certs Γ Φ (child path 1) rhs sr t ef).guide] with exprAs := some fun target allowed => Guide.node .E_Binary {types := [r], effects := [ec], arguments := [gs], heads := [hg], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV 2 0)]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl t allowed).guide, (coerceExpr q certs Γ Φ (child path 1) rhs sr t allowed).guide]}
          else do
            let (b, ts) ← need path "operator has no primitive" (q.opPrim (.binary op) t)
            let (sg, _, hg) ← headInfo q rows C Γ path (.primName b ts [] [])
            let sl ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) lhs
            let sr ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 1) rhs
            let (sl, left0) := bindValue .related q certs Γ Φ (child path 0) lhs sl
            let (sr, right0) := bindValue .related q certs Γ Φ (child path 1) rhs sr
            let constOperand (pos : Nat) (o : BinOp) (e : Expr) (s : Synth) (bound : Option Term) : Synth × Option Term :=
              match bound, o, CheckValueBinding.constantInt? e with
              | none, .intDiv, some k =>
                  let u := Term.integer k
                  let t := Ty.refined s.type.core (.eq (.var 0) (termBind (fun i => some (.var (i+1))) u))
                  (coerceExpr q certs Γ Φ (child path pos) e s t s.effect, some u)
              | none, .mod, some k =>
                  let u := Term.integer k
                  let t := Ty.refined s.type.core (.eq (.var 0) (termBind (fun i => some (.var (i+1))) u))
                  (coerceExpr q certs Γ Φ (child path pos) e s t s.effect, some u)
              | _, _, _ => (s, bound)
            let (sl, left) := constOperand 0 op lhs sl left0
            let (sr, right) := constOperand 1 op rhs sr right0
            let types := [sl.type,sr.type]
            let env := bindParams Γ types; let facts := liftMany 2 Φ
            let (r, ec, gs) ← valTelInfo q certs C Γ 2 env facts (firstArgumentsPath! path) [.var 1,.var 0] (Tel.shiftV 2 0 sg)
            let terms := if left.isSome && right.isSome then [left,right] else [none,none]
            let (result,resultCert) := closeCallResult q certs env facts path 2 types terms r
            let ef := effectUnion q sl.effect (effectUnion q sr.effect (outerEffect 2 ec))
            let base := node result ef .E_Binary {types := [r],typeLists := [types],effects := [ec],arguments := [gs],heads := [hg],subtypes := [resultCert]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide,(coerceExpr q certs Γ Φ (child path 1) rhs sr sr.type ef).guide]
            let exprCert (target : Ty) :=
              if certs.closeValues then
                LeCertificate.trans resultCert
                  (inferLe q certs env facts (resultPath! path) 0 (result.shiftV 2 0) (target.shiftV 2 0))
              else inferLe q certs env facts (resultPath! path) 0 r (target.shiftV 2 0)
            pure {base with exprAs := some fun target allowed => Guide.node .E_Binary {types := [r],typeLists := [types],effects := [ec],arguments := [gs],heads := [hg],subtypes := [exprCert target]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type allowed).guide,(coerceExpr q certs Γ Φ (child path 1) rhs sr sr.type allowed).guide]}
      | .neg t e =>
          if certs.bindingMode == .ordinary || !certs.operatorRelations then do

            let (b, ts) ← need path "operator has no primitive" (q.opPrim .neg t)
            let (sg, _, hg) ← headInfo q rows C Γ path (.primName b ts [] [])
            let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
            let env := bindParams Γ [t]; let facts := liftMany 1 Φ
            let (r, ec, gs) ← valTelInfo q certs C Γ 1 env facts path [.var 0] (Tel.shiftV 1 0 sg)
            let ef := effectUnion q se.effect (outerEffect 1 ec)
            pure (node t ef .E_Neg {types := [r], effects := [ec], arguments := [gs], heads := [hg], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (t.shiftV 1 0)]}
              [(coerceExpr q certs Γ Φ (child path 0) e se t ef).guide])
          else do
            let (b, ts) ← need path "operator has no primitive" (q.opPrim .neg t)
            let (sg, _, hg) ← headInfo q rows C Γ path (.primName b ts [] [])
            let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
            let (se,term) := bindValue .related q certs Γ Φ (child path 0) e se
            let types := [se.type]
            let env := bindParams Γ types; let facts := liftMany 1 Φ
            let (r, ec, gs) ← valTelInfo q certs C Γ 1 env facts path [.var 0] (Tel.shiftV 1 0 sg)
            let (result,resultCert) := closeCallResult q certs env facts path 1 types [term] r
            let ef := effectUnion q se.effect (outerEffect 1 ec)
            let base := node result ef .E_Neg {types := [r],typeLists := [types],effects := [ec],arguments := [gs],heads := [hg],subtypes := [resultCert]} [(coerceExpr q certs Γ Φ (child path 0) e se se.type ef).guide]
            pure {base with exprAs := some fun target allowed => Guide.node .E_Neg {types := [r],typeLists := [types],effects := [ec],arguments := [gs],heads := [hg],subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV 1 0)]} [(coerceExpr q certs Γ Φ (child path 0) e se se.type allowed).guide]}
      | .not e => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          pure (node (.base .boolean) se.effect .E_Not (factsHints q certs Γ Φ path se.type []) [se.guide])
      | .and lhs rhs | .or lhs rhs => do
          let sl ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) lhs
          let isAnd := match e with | .and .. => true | _ => false
          let leftFacts := branchFacts q certs Γ Φ path sl.type isAnd
          let rf := leftFacts.map Prod.fst
          let sr ← inferExprFuel fuel q certs rows Δ C Γ rf R p (child path 1) rhs
          let ef := effectUnion q sl.effect sr.effect
          let r := if isAnd then Rule.E_And else .E_Or
          let base := node (.base .boolean) ef r (factsHints q certs Γ Φ path sl.type [leftFacts])
            [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide, (coerceExpr q certs Γ rf (child path 1) rhs sr (.base .boolean) ef).guide]
          if isAnd && certs.bindingMode == .related then do
            -- 条件の位置で使う篩付きの版。左辺が篩付きの and なら、その版の型と事実の下で右辺を推論し直す。
            let (lt, le, lg, leftFacts') := match andCond? sl with
              | some (t, f, facts, g) =>
                  (t, f, g, versionProofs q certs Γ Φ (child path 27) t true facts.length facts)
              | none => (sl.type, sl.effect, sl.guide, leftFacts)
            let rf' := leftFacts'.map Prod.fst
            let sr' ← if (andCond? sl).isSome then inferExprFuel fuel q certs rows Δ C Γ rf' R p (child path 26) rhs
              else pure sr
            -- 右辺の真の事実。右辺が篩付きの and なら、その版を使う。そのほかは右辺の型の各篩を真で開いた述語であり、
            -- 個別には検査せず、下の右辺から b への部分型の一つの問い合わせで検査する。
            let (rt, re, rg, rfs) := match andCond? sr' with
              | some (t, f, facts, g) => (t, f, g, facts)
              | none => (sr'.type, sr'.effect, sr'.guide,
                  sr'.type.refinementPredicates.map fun (pred : Pred) => CheckStructural.openFact pred true)
            let facts := rf'.drop Φ.length ++ rfs
            let b := andType facts
            let pred := CheckStructural.versionPred CheckStructural.andLeft facts
            let ef' := effectUnion q le re
            -- 右辺は左辺の事実の下で b へ広げる。b の篩の項ごとに構造的な証明書で示し、組めなければ
            -- 子の位置 3、番号 0 の照会に戻る。
            let sub := match CheckStructural.versionSubtype (rd := q.reading) q.formation.atoms Γ rf'
                (CheckStructural.versionConjuncts CheckStructural.andLeft facts) rt b with
              | some c => c
              | none => inferLe q certs Γ rf' (child path 3) 0 rt b
            let subOk := LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ rf' q.proofSteps rt b sub ||
              (certs.logic (child path 3) 0).isSome
            -- 偽の枝の false は b の篩を空虚に満たす。構造的な証明書で示し、組めなければ子の位置 2、番号 0 で読む。
            let falseGoal := pred.open (.boolean false)
            let falseProof := match CheckStructural.closedVersion (Γ.factsWith q.reading ++ Φ) falseGoal with
              | some c => c
              | none => logicProofAt certs Γ (Γ.factsWith q.reading ++ Φ) (child path 2) 0 falseGoal
            let falseOk := match falseProof.result q.proofSteps (Γ.factsWith q.reading ++ Φ) falseGoal with
              | .rejected | .unknown (some .stepsExhausted) => (certs.logic (child path 2) 0).isSome
              | .proved | .unknown _ => true
            let refineFalse := Guide.node .E_Refine {types := [.base .boolean], predicates := [pred], proofs := [falseProof]}
              [.node .E_Literal {} []]
            let gf := if rawEffEq q.formation.atoms Eff.empty ef' then refineFalse
              else .node .E_Sub {types := [b], effects := [Eff.empty], subtypes := [.refl b]} [refineFalse]
            let g := Guide.node .E_And (factsHints q certs Γ Φ path lt [leftFacts'])
              [(coerceExpr q certs Γ Φ (child path 0) lhs {type := lt, effect := le, guide := lg} lt ef').guide,
               .node .E_Sub {types := [rt], effects := [re], subtypes := [sub]} [rg], gf]
            let annotationOk := Check.annotation q C Γ path b
            pure {base with condAs :=
              if !facts.isEmpty && subOk && falseOk && annotationOk then some (b, ef', facts, g) else none}
          else if !isAnd && certs.bindingMode == .related then do
            -- 条件の位置で使う篩付きの or の版。偽の枝へ両辺の偽の事実を渡す（and の版と真偽を入れ替えた形）。
            -- 左辺が篩付きの or なら、その版の型と偽の事実の下で右辺を推論し直す。
            let (lt, le, lg, leftFalse) := match orCond? sl with
              | some (t, f, facts, g) =>
                  (t, f, g, versionProofs q certs Γ Φ (child path 27) t false facts.length facts)
              | none => (sl.type, sl.effect, sl.guide, leftFacts)
            let rn := leftFalse.map Prod.fst
            let sr2 ← if (orCond? sl).isSome then inferExprFuel fuel q certs rows Δ C Γ rn R p (child path 26) rhs
              else pure sr
            -- 右辺の偽の事実。右辺が篩付きの or なら、その版を使う。そのほかは右辺の型の各篩を偽で開いた述語である。
            let (rt, re, rg, rns) := match orCond? sr2 with
              | some (t, f, facts, g) => (t, f, g, facts)
              | none => (sr2.type, sr2.effect, sr2.guide,
                  sr2.type.refinementPredicates.map fun (r : Pred) => CheckStructural.openFact r false)
            let facts := rn.drop Φ.length ++ rns
            let b := orType facts
            let orPred := CheckStructural.versionPred CheckStructural.orLeft facts
            let ef' := effectUnion q le re
            -- 右辺は左辺の偽の事実の下で b へ広げる。b の篩の項ごとに構造的な証明書で示し、組めなければ
            -- 子の位置 3、番号 0 の照会に戻る。
            let orSub := match CheckStructural.versionSubtype (rd := q.reading) q.formation.atoms Γ rn
                (CheckStructural.versionConjuncts CheckStructural.orLeft facts) rt b with
              | some c => c
              | none => inferLe q certs Γ rn (child path 3) 0 rt b
            let orSubOk := LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ rn q.proofSteps rt b orSub ||
              Option.isSome (certs.logic (child path 3) 0)
            -- 真の枝の true は b の篩を各項の左の選言肢で満たす。構造的な証明書で示し、組めなければ
            -- 子の位置 2、番号 0 で読む。
            let trueGoal := orPred.open (.boolean true)
            let trueProof := match CheckStructural.closedVersion (Γ.factsWith q.reading ++ Φ) trueGoal with
              | some c => c
              | none => logicProofAt certs Γ (Γ.factsWith q.reading ++ Φ) (child path 2) 0 trueGoal
            let trueOk : Bool := match trueProof.result q.proofSteps (Γ.factsWith q.reading ++ Φ) trueGoal with
              | .rejected | .unknown (some .stepsExhausted) => Option.isSome (certs.logic (child path 2) 0)
              | .proved | .unknown _ => true
            let refineTrue := Guide.node .E_Refine {types := [.base .boolean], predicates := [orPred], proofs := [trueProof]}
              [.node .E_Literal {} []]
            let gt := if rawEffEq q.formation.atoms Eff.empty ef' then refineTrue
              else .node .E_Sub {types := [b], effects := [Eff.empty], subtypes := [.refl b]} [refineTrue]
            let g := Guide.node .E_Or (factsHints q certs Γ Φ path lt [leftFalse])
              [(coerceExpr q certs Γ Φ (child path 0) lhs {type := lt, effect := le, guide := lg} lt ef').guide,
               .node .E_Sub {types := [rt], effects := [re], subtypes := [orSub]} [rg], gt]
            let orAnnotationOk := Check.annotation q C Γ path b
            pure {base with condAs :=
              if !facts.isEmpty && orSubOk && trueOk && orAnnotationOk then some (b, ef', facts, g) else none}
          else pure base
      | .list t es => do
          let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 0) es
          let k := ss.types.length
          let gs ← valTysInfo q certs C Γ k (bindParams Γ ss.types) (liftMany k Φ) path (boundVars k)
            (List.replicate k (t.shiftV k 0))
          let base := node (.list t) ss.effect .E_List {typeLists := [ss.types], arguments := [gs]} [ss.build ss.effect]
          pure {base with exprAs := some fun target allowed => match target with
            | .refined (.list u) pred =>
                if rawTyEq q.formation.atoms t u then
                  .node .E_ListRefined {typeLists := [ss.types], arguments := [gs], predicates := [pred], proofs := [logicProofAt certs (bindParams Γ ss.types) ((bindParams Γ ss.types).factsWith q.reading ++ liftMany k Φ) path 0 ((liftRef k pred).open (.listValue (Val.toTermSlots (boundVars k))))]} [ss.build allowed]
                else .node .E_Sub {types := [base.type], effects := [base.effect], subtypes := [inferLe q certs Γ Φ (resultPath! path) 0 base.type target]} [base.guide]
            | _ => .node .E_Sub {types := [base.type], effects := [base.effect], subtypes := [inferLe q certs Γ Φ (resultPath! path) 0 base.type target]} [base.guide]}
      | .lam names ps r ec body => do
          let env := (hideConts Γ).extendMany ps; let facts := liftMany ps.length Φ
          let s ← inferBlockFuel fuel q certs rows [] C env facts (some r) .tail (child path 0) body
          pure (node (lambdaTy names ps r ec) Eff.empty .E_Lam {}
            [(coerceBlock q certs env facts (child path 0) s r ec).guide])
      | .ite cond yes no => do
          let sc0 ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) cond
          let (sc, fy, fn, hints) := condition q certs Γ Φ path sc0 [true,false]
          let sy ← inferBlockFuel fuel q certs rows Δ C Γ fy R p (child path 1) yes
          let sn ← inferBlockFuel fuel q certs rows Δ C Γ fn R p (child path 2) no
          let (a, observed) ← joinChoice q certs C Γ Φ path sy.type sn.type
          let hints := {hints with proofLists := hints.proofLists ++ [observed]}
          let ef := effectUnion q sc.effect (effectUnion q sy.effect sn.effect)
          pure {node a ef .E_If hints
            [(coerceExpr q certs Γ Φ (child path 0) cond sc sc.type ef).guide, (coerceBlock q certs Γ fy (child path 1) sy a ef).guide, (coerceBlock q certs Γ fn (child path 2) sn a ef).guide] with exprAs := some fun target allowed => .node .E_If hints [(coerceExpr q certs Γ Φ (child path 0) cond sc sc.type allowed).guide, (coerceBlock q certs Γ fy (child path 1) sy target allowed).guide, (coerceBlock q certs Γ fn (child path 2) sn target allowed).guide]}
      | .elseIf cond yes no => do
          let sc0 ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) cond
          let (sc, fy, fn, hints) := condition q certs Γ Φ path sc0 [true,false]
          let sy ← inferBlockFuel fuel q certs rows Δ C Γ fy R p (child path 1) yes
          let sn ← inferExprFuel fuel q certs rows Δ C Γ fn R p (child path 2) no
          let (a, observed) ← joinChoice q certs C Γ Φ path sy.type sn.type
          let hints := {hints with proofLists := hints.proofLists ++ [observed]}
          let ef := effectUnion q sc.effect (effectUnion q sy.effect sn.effect)
          pure {node a ef .E_ElseIf hints
            [(coerceExpr q certs Γ Φ (child path 0) cond sc sc.type ef).guide, (coerceBlock q certs Γ fy (child path 1) sy a ef).guide, (coerceExpr q certs Γ fn (child path 2) no sn a ef).guide] with exprAs := some fun target allowed => .node .E_ElseIf hints [(coerceExpr q certs Γ Φ (child path 0) cond sc sc.type allowed).guide, (coerceBlock q certs Γ fy (child path 1) sy target allowed).guide, (coerceExpr q certs Γ fn (child path 2) no sn target allowed).guide]}
      | .ifOnly cond yes => do
          let sc0 ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) cond
          -- 真の枝が必ず抜け、その型が自己を読まない篩付きの Unit なら、偽の枝の事実から q を示して後ろへ渡す。
          -- 条件が篩付きの or なら、偽の枝へ両辺の偽の事実を渡す（`orFalse`）。
          let exits := decide yes.Exits
          let (sc1, fy, _, hints1) := condition q certs Γ Φ path sc0 [true]
          let sy ← inferBlockFuel fuel q certs rows Δ C Γ fy R p (child path 1) yes
          let ef1 := effectUnion q sc1.effect sy.effect
          let plain := node (.base .unit) ef1 .E_IfOnly hints1
            [(coerceExpr q certs Γ Φ (child path 0) cond sc1 sc1.type ef1).guide, (coerceBlock q certs Γ fy (child path 1) sy (.base .unit) ef1).guide]
          match (if exits then unitFact? sy.type else none) with
          | some u =>
            let (sc, _, fn, hints) := condition q certs Γ Φ path sc0 [true,false] true
            let ef := effectUnion q sc.effect sy.effect
            let a := Ty.refined (.base .unit) (u.shiftV 1 0)
            let proof := logicProofAt certs Γ (Γ.factsWith q.reading ++ fn) (child path 2) 0 u
            -- 偽の枝の事実から q を示せない（事実が上限で示せず落ちたときを含む）なら、事実を渡さない形に戻す。
            -- 真の枝の終わりの return の型 `Unit{u | q}` は、`Unit` へ広げて型付ける。
            let factOk : Bool := match proof.result q.proofSteps (Γ.factsWith q.reading ++ fn) u with
              | .rejected | .unknown (some .stepsExhausted) => Option.isSome (certs.logic (child path 2) 0)
              | .proved | .unknown _ => true
            if factOk then
              pure (node a ef .E_IfOnlyFacts {hints with predicates := [u], proofLists := hints.proofLists ++ [[proof]]}
                [(coerceExpr q certs Γ Φ (child path 0) cond sc sc.type ef).guide, (coerceBlock q certs Γ fy (child path 1) sy a ef).guide])
            else pure plain
          | none => pure plain
      | .matchE b source arms => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) source
          -- 照合する値が（括弧を剥がした後で）局所の変数なら、元の値との関係を付け、腕の事実を
          -- 元の変数の事実へ写す。関係を持たない型では `bindingAt?` が `none` を返し、元の結果のままになる。
          let se := match source.valueOf? with
            | some (.var _) => (bindValue .related q certs Γ Φ (child path 0) source se).1
            | _ => se
          let env := Γ.extend se.type; let facts := Φ.map Pred.lift
          let sa ← inferArmsFuel fuel q certs rows (localExtend 1 Δ) C env facts (R.map (Ty.shiftV 1 0)) p
            (child path 1) arms (se.type.shiftV 1 0) (b.shiftV 1 0)
          let ef := effectUnion q se.effect (outerEffect 1 sa.effect)
          pure (node b ef .E_Match {types := [se.type]}
            [(coerceExpr q certs Γ Φ (child path 0) source se se.type ef).guide, sa.build (ef.shiftV 1 0)])
      | .returnE t e => do
          let r ← need path "return outside a function" R
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R p (child path 0) e
          let a := match p with | .tail => r | .other => t
          let rule := match p with | .tail => Rule.E_ReturnTail | .other => .E_ReturnOther
          pure (node a se.effect rule {} [(coerceExpr q certs Γ Φ (child path 0) e se r se.effect).guide])
      | .lazyE body => do
          let sb ← inferBlockFuel fuel q certs rows [] C (hideConts Γ) Φ none .other (child path 0) body
          pure (node (.lazy sb.type) Eff.empty .E_Lazy {types := [sb.type]}
            [(coerceBlock q certs (hideConts Γ) Φ (child path 0) sb sb.type Eff.empty).guide])
      | .resume k e => do
          let ct ← need path "continuation is missing or hidden" ((Γ[k]?).join)
          match ct with
          | .cont b t ec =>
              let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
              pure (node t ec .E_Resume {effects := [se.effect]} [(coerceExpr q certs Γ Φ (child path 0) e se b ec).guide])
          | _ => fail path "expected a continuation"
      | .withE o e body => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          let env := Γ.extend (.opaque o (.fixed .top)); let facts := Φ.map Pred.lift
          let sb ← inferBlockFuel fuel q certs rows (localExtend 1 Δ) C env facts (R.map (Ty.shiftV 1 0)) .other (child path 1) body
          let result := outerType q 1 sb.type
          let state : Eff := .mk (fun a => decide (a = .name stateEff (.fixed .top))) []
          let ef := effectUnion q se.effect (effectUnion q (outerEffect 1 sb.effect) state)
          pure (node result ef .E_With {} [(coerceExpr q certs Γ Φ (child path 0) e se (.opaque o (.fixed .top)) ef).guide, (coerceBlock q certs env facts (child path 1) sb (result.shiftV 1 0) (ef.shiftV 1 0)).guide])
      | .handleFail error t body clause => do
          let sb ← inferBlockFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) body
          let rest : Eff := .mk sb.effect.atoms []
          let env := failureContext Γ error; let facts := liftMany 2 Φ
          let sc ← inferBlockFuel fuel q certs rows [] (TypeCtx.valueParam :: C) env facts
            (R.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)) .other (child path 1) clause
          let ec := substEff q [.base .unit] [] (outerEffect 2 sc.effect)
          let ef := effectUnion q rest ec
          pure (node t ef .E_HandleFail {effects := [rest,ec,sb.effect]}
            [(coerceBlock q certs Γ Φ (child path 0) sb t sb.effect).guide, (coerceBlock q certs env facts (child path 1) sc ((shiftTypes 1 0 t).shiftV 2 0)
               ((shiftRowsTypes 1 0 ec).shiftV 2 0)).guide])
      | .handleE body cs => do
          let sb ← inferBlockFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) body
          let handled := Refinement.handled q.D.core q.B cs.skeleton
          let rest : Eff := Eff.normWith q.formation.atoms
            (.mk (fun a => sb.effect.test a && !handled.test a) sb.effect.fails)
          let (result, observed) ← inferClauseResultFuel fuel q certs rows C Γ Φ R sb.effect (child path 1) cs sb.type rest
          let ef ← fixedEffects q path (fun guess => do
            let sc ← inferClausesFuel fuel q certs rows Δ C Γ Φ R sb.effect (child path 1) cs result guess
            pure (effectUnion q rest sc.effect)) (q.formation.atoms.length + clausesNodes cs + 1) rest
          let sc ← inferClausesFuel fuel q certs rows Δ C Γ Φ R sb.effect (child path 1) cs result ef
          let fittedBody := coerceBlock q certs Γ Φ (child path 0) sb result sb.effect
          pure {node result ef .E_Handle {effects := [sb.effect], proofLists := [observed]} [fittedBody.guide, sc.build ef] with exprAs := some (fun target allowed =>
            let fitted := coerceBlock q certs Γ Φ (child path 0) sb target sb.effect
            let clauses := match inferClausesFuel fuel q certs rows Δ C Γ Φ R sb.effect (child path 1) cs target allowed with
              | .ok sc => sc.build allowed
              | .error failure => .failure failure
            Guide.node .E_Handle {effects := [sb.effect], proofLists := [observed]} [fitted.guide,clauses])}
      | .pipe lhs rhs => inferPipeFuel fuel q certs rows Δ C Γ Φ R path lhs rhs
      | .partialCall f@(.primName _ _ _ _) [] (.expr none 0 root (.expr none 1 source .nil)) ret eff => do
          let value ← need path "predicate receiver is not a value" root.valueOf?
          let original ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) source
          let (t, ds, hg) ← headInfo q rows C Γ path f
          if !ds.isEmpty then fail path "predicate primitive has dictionaries" else do
            let (r, ec, gs) ← valTelInfo q certs C Γ 0 Γ Φ path [value] t
            pure (node ret eff .E_PredicateProject
              {types := [r, original.type], effects := [ec], arguments := [gs], heads := [hg],
               subtypes := [inferLe q certs Γ Φ (resultPath! path) 0 r ret]}
              [(coerceExpr q certs Γ Φ (child path 0) source original original.type Eff.empty).guide])
      | .partialCall f@(.primName _ _ _ _) [] (.expr none 0 target .nil) ret eff => do
          let value ← need path "predicate target is not a value" target.valueOf?
          let (t, ds, hg) ← headInfo q rows C Γ path f
          if !ds.isEmpty then fail path "predicate primitive has dictionaries" else do
            let (r, ec, gs) ← valTelInfo q certs C Γ 0 Γ Φ path [value] t
            pure (node ret eff .E_PredicateCall
              {types := [r], effects := [ec], arguments := [gs], heads := [hg],
               subtypes := [inferLe q certs Γ Φ (resultPath! path) 0 r ret]})
      | .partialCall f names args ret eff => inferPartialFuel fuel q certs rows C Γ Φ path f names args ret eff
      | .partialCon c ts args => inferPartialConFuel fuel q certs rows C Γ Φ path c ts args
      | .tryResult _ _ _ source => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) source
          match se.type.core with
          | .data _ (a :: _) => pure (node a se.effect .E_TryResult {} [(coerceExpr q certs Γ Φ (child path 0) source se se.type.core se.effect).guide])
          | _ => fail path "try expects Result"
      | .tryOption _ _ _ source => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) source
          match se.type.core with
          | .data _ (a :: _) => pure (node a se.effect .E_TryOption {} [(coerceExpr q certs Γ Φ (child path 0) source se se.type.core se.effect).guide])
          | _ => fail path "try expects Option"
      | .tryResultDie .. | .tryOptionDie .. => inferDieFuel fuel q certs rows Δ C Γ Φ R path e
      | .listSpread t f before spread after => inferSpreadFuel fuel q certs rows Δ C Γ Φ R path t f before spread after
      | .interpolation parts es fs => inferInterpolationFuel fuel q certs rows Δ C Γ Φ R path parts es fs) >>= finish
  termination_by fuel

  def inferExprsFuel (fuel : Nat) (mode : BindingMode) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
      (path : List Nat) (es : Exprs) : CheckInfer.Result Sequence :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match es with
      | .nil => pure ⟨[], [], Eff.empty, fun _ => .node .Types_nil {} []⟩
      | .cons e rest => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          let ss ← inferExprsFuel fuel mode q certs rows Δ C Γ Φ R (child path 1) rest
          let (se,u) := bindValue mode q certs Γ Φ (child path 0) e se
          pure ⟨se.type :: ss.types, u :: ss.terms, effectUnion q se.effect ss.effect, fun ef => .node .Types_cons {} [(coerceExpr q certs Γ Φ (child path 0) e se se.type ef).guide, ss.build ef]⟩
  termination_by fuel

  def inferFixedFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
      (path : List Nat) (args : HoleArgs) : CheckInfer.Result Sequence :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match args with
      | .nil => pure ⟨[], [], Eff.empty, fun _ => .node .Fixed_nil {} []⟩
      | .hole _ _ _ rest => do
          let ss ← inferFixedFuel fuel q certs rows C Γ Φ R (child path 0) rest
          pure {ss with build := fun ef => .node .Fixed_hole {} [ss.build ef]}
      | .expr _ _ e rest => do
          let se ← inferExprFuel fuel q certs rows [] C Γ Φ R .other (child path 0) e
          let ss ← inferFixedFuel fuel q certs rows C Γ Φ R (child path 1) rest
          pure ⟨se.type :: ss.types, none :: ss.terms, effectUnion q se.effect ss.effect, fun ef => .node .Fixed_expr {} [(coerceExpr q certs Γ Φ (child path 0) e se se.type ef).guide, ss.build ef]⟩
  termination_by fuel

  def inferArmsFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
      (path : List Nat) (arms : Arms) (a b : Ty) : CheckInfer.Result Branches :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match arms with
      | .nil => pure ⟨Eff.empty, fun _ => .node .Arms_nil {} []⟩
      | .cons alts guard body rest => do
          let δ ← need path "pattern alternatives disagree" (CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a)
          let obs := CheckPatterns.scrutObservation Γ
          let matched := pathFacts obs (matchedTests (Alternative.toCoreList alts))
          let excluded := pathFacts obs (excludedTests (Alternative.toCoreList alts))
          let links := inferFieldLinks q (Alternative.toCoreList alts) a
          let env := bindParams Γ δ
          let facts := fieldFacts δ.length obs links ++ liftMany δ.length (matched ++ Φ)
          let builders := localExtend δ.length Δ
          match guard with
          | none =>
              let sb ← inferBlockFuel fuel q certs rows builders C env facts (R.map (Ty.shiftV δ.length 0)) p (child path 0) body
              let sr ← inferArmsFuel fuel q certs rows Δ C Γ (excluded ++ Φ) R p (child path 1) rest a b
              let ef := effectUnion q (outerEffect δ.length sb.effect) sr.effect
              pure ⟨ef, fun e => .node .Arms_plain {links := [links]} [
                (coerceBlock q certs env facts (child path 0) sb (b.shiftV δ.length 0) (e.shiftV δ.length 0)).guide, sr.build e]⟩
          | some guard =>
              let sg ← inferExprFuel fuel q certs rows builders C (hideConts env) facts none .other (child path 0) guard
              let pred := if certs.bindingMode == .ordinary then
                (match sg.type with | .refined (.base .boolean) p => p | _ => Pred.truth)
              else if rawTyEq q.formation.atoms sg.type.core (.base .boolean) then
                Pred.ofConjuncts sg.type.refinementPredicates else Pred.truth
              let bodyFacts := pred.open (.boolean true) :: facts
              let sb ← inferBlockFuel fuel q certs rows builders C env bodyFacts (R.map (Ty.shiftV δ.length 0)) p (child path 1) body
              let sr ← inferArmsFuel fuel q certs rows Δ C Γ Φ R p (child path 2) rest a b
              let ef := effectUnion q (outerEffect δ.length sb.effect) sr.effect
              pure ⟨ef, fun e => .node .Arms_guarded {predicates := [pred], links := [links]} [
                (coerceExpr q certs (hideConts env) facts (child path 0) guard sg (.refined (.base .boolean) pred) Eff.empty).guide, (coerceBlock q certs env bodyFacts (child path 1) sb (b.shiftV δ.length 0) (e.shiftV δ.length 0)).guide, sr.build e]⟩
  termination_by fuel

  def inferClausesFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (bodyEffect : Eff)
      (path : List Nat) (cs : Clauses) (a : Ty) (ef : Eff) : CheckInfer.Result Branches :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match cs with
      | .nil => pure ⟨Eff.empty, fun _ => .node .Clauses_nil {} []⟩
      | .cons _ _ _ _ _ _ (_ + 1) => fail path "range-binding clauses are not checked yet"
      | .cons op _ _ body rest _ 0 => do
          let ix := clauseRange q bodyEffect op
          let sg ← need path "handler operation signature is invalid" (CheckHandler.clauseSig q.formation q.D.core q.B bodyEffect op ix)
          let env := sg.context Γ a ef; let facts := liftMany (sg.params.length+1) Φ
          let rr := R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)
          let target := (shiftTypes sg.tparams.length 0 a).shiftV (sg.params.length+1) 0
          let se ← inferBlockFuel fuel q certs rows [] (sg.tparams ++ C) env facts rr .other (child path 0) body
          let sr ← inferClausesFuel fuel q certs rows Δ C Γ Φ R bodyEffect (child path 1) rest a ef
          let demand := requestedEffect q (Γ.length + sg.params.length) (blockRequests q.formation.atoms env.length body se.guide)
          let actual := substEff q (List.replicate sg.tparams.length (.base .unit)) []
            (outerEffect (sg.params.length+1) (effectUnion q se.effect demand))
          pure ⟨effectUnion q actual sr.effect, fun final => .node .Clauses_cons {ranges := [ix]} [
              (coerceBlock q certs env facts (child path 0) se target
                ((shiftRowsTypes sg.tparams.length 0 final).shiftV (sg.params.length+1) 0)).guide, sr.build final]⟩
  termination_by fuel

  def inferClauseResultFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (bodyEffect : Eff)
      (path : List Nat) (cs : Clauses) (a : Ty) (ef : Eff) : CheckInfer.Result (Ty × List LogicCertificate) :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match cs with
      | .nil => pure (a, [])
      | .cons _ _ _ _ _ _ (_ + 1) => fail path "range-binding clauses are not checked yet"
      | .cons op _ _ body rest _ 0 => do
          let ix := clauseRange q bodyEffect op
          let sg ← need path "handler operation signature is invalid" (CheckHandler.clauseSig q.formation q.D.core q.B bodyEffect op ix)
          let env := sg.context Γ a ef; let facts := liftMany (sg.params.length+1) Φ
          let rr := R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)
          let sb ← inferBlockFuel fuel q certs rows [] (sg.tparams ++ C) env facts rr .other (child path 0) body
          let projected := CheckFormation.substTy q.formation (List.replicate sg.tparams.length (.base .unit)) []
            (outerType q (sg.params.length+1) sb.type)
          let (result, observed) ← joinType q certs Γ Φ (child path 21) a projected
          let (result, following) ← inferClauseResultFuel fuel q certs rows C Γ Φ R bodyEffect (child path 1) rest result ef
          pure (result, observed ++ following)
  termination_by fuel

  def inferBlockFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
      (path : List Nat) (body : Block) : CheckInfer.Result Synth :=
    (match fuel with
    | 0 => exhausted path
    | fuel+1 => match body with
      | .empty => pure (node (.base .unit) Eff.empty .B_Empty)
      | .last e => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R p (child path 0) e
          pure {node se.type se.effect .B_Last {} [se.guide] with blockAs := some fun t ef => .node .B_Last {} [(coerceExpr q certs Γ Φ (child path 0) e se t ef).guide]}
      | .lastBind _ t e => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          pure (node (.base .unit) se.effect .B_LastBind {} [(coerceExpr q certs Γ Φ (child path 0) e se t se.effect (binding := true)).guide])
      | .lastDiscard e => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          pure (node (.base .unit) se.effect .B_LastDiscard {types := [se.type]} [se.guide])
      | .builderBind kind rest => do
          let builders := LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ
          let env := Γ.extendNone; let facts := Φ.map Pred.lift
          let sr ← inferBlockFuel fuel q certs rows builders C env facts (R.map (Ty.shiftV 1 0)) p (child path 0) rest
          let a := outerType q 1 sr.type; let ef := outerEffect 1 sr.effect
          pure {node a ef .B_BuilderBind {} [(coerceBlock q certs env facts (child path 0) sr (a.shiftV 1 0) (ef.shiftV 1 0)).guide] with blockAs := some fun t e => .node .B_BuilderBind {} [(coerceBlock q certs env facts (child path 0) sr (t.shiftV 1 0) (e.shiftV 1 0)).guide]}
      | .bind _ t e rest => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          let env := Γ.extend t; let facts := Φ.map Pred.lift
          let sr ← inferBlockFuel fuel q certs rows (localExtend 1 Δ) C env facts (R.map (Ty.shiftV 1 0)) p (child path 1) rest
          let a := outerType q 1 sr.type; let ef := effectUnion q se.effect (outerEffect 1 sr.effect)
          pure {node a ef .B_Bind {} [(coerceExpr q certs Γ Φ (child path 0) e se t ef (binding := true)).guide, (coerceBlock q certs env facts (child path 1) sr (a.shiftV 1 0) (ef.shiftV 1 0)).guide] with blockAs := some fun result allowed => .node .B_Bind {} [(coerceExpr q certs Γ Φ (child path 0) e se t allowed (binding := true)).guide, (coerceBlock q certs env facts (child path 1) sr (result.shiftV 1 0) (allowed.shiftV 1 0)).guide]}
      | .discard e rest | .seq e rest => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          let fact := match body with
            | .seq .. => if decide e.Exits || !e.passesFacts then none else unitFact? se.type
            | _ => none
          match fact with
          | some u =>
            -- 文の型が自己を読まない篩付きの Unit なら、その事実 q を外側の事実の後ろに置く。
            let facts := Φ ++ [u]; let target := Ty.refined (.base .unit) (u.shiftV 1 0)
            let sr ← inferBlockFuel fuel q certs rows Δ C Γ facts R p (child path 1) rest
            let ef := effectUnion q se.effect sr.effect
            pure {node sr.type ef .B_SeqFacts {predicates := [u]} [
              (coerceExpr q certs Γ Φ (child path 0) e se target ef).guide, (coerceBlock q certs Γ facts (child path 1) sr sr.type ef).guide] with blockAs := some fun result allowed => .node .B_SeqFacts {predicates := [u]} [(coerceExpr q certs Γ Φ (child path 0) e se target allowed).guide, (coerceBlock q certs Γ facts (child path 1) sr result allowed).guide]}
          | none =>
            let sr ← inferBlockFuel fuel q certs rows Δ C Γ Φ R p (child path 1) rest
            let ef := effectUnion q se.effect sr.effect
            let isSeq := match body with | .seq .. => true | _ => false
            let target := if isSeq then Ty.base .unit else se.type
            pure {node sr.type ef (if isSeq then .B_Seq else .B_Discard) {types := [se.type]} [
              (coerceExpr q certs Γ Φ (child path 0) e se target ef).guide, (coerceBlock q certs Γ Φ (child path 1) sr sr.type ef).guide] with blockAs := some fun result allowed => .node (if isSeq then .B_Seq else .B_Discard) {types := [se.type]} [(coerceExpr q certs Γ Φ (child path 0) e se target allowed).guide, (coerceBlock q certs Γ Φ (child path 1) sr result allowed).guide]}
      | .lastPat _ _ t e => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          pure (node (.base .unit) se.effect .B_LastPat {} [(coerceExpr q certs Γ Φ (child path 0) e se t se.effect).guide])
      | .bindPat _ pat t e rest => do
          let δ ← need path "binding pattern is invalid" (CheckPatterns.surfacePatTy q.formation q.D pat t)
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          let env := bindParams Γ δ; let facts := liftMany δ.length Φ
          let sr ← inferBlockFuel fuel q certs rows (localExtend δ.length Δ) C env facts
            (R.map (Ty.shiftV δ.length 0)) p (child path 1) rest
          let a := outerType q δ.length sr.type; let ef := effectUnion q se.effect (outerEffect δ.length sr.effect)
          pure {node a ef .B_BindPat {} [(coerceExpr q certs Γ Φ (child path 0) e se t ef).guide, (coerceBlock q certs env facts (child path 1) sr (a.shiftV δ.length 0) (ef.shiftV δ.length 0)).guide] with blockAs := some fun result allowed => .node .B_BindPat {} [(coerceExpr q certs Γ Φ (child path 0) e se t allowed).guide, (coerceBlock q certs env facts (child path 1) sr (result.shiftV δ.length 0) (allowed.shiftV δ.length 0)).guide]}) >>= finish
  termination_by fuel

  def inferPipeFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
      (path : List Nat) (lhs rhs : Expr) : CheckInfer.Result Synth :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => do
      let sl ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) lhs
      let (sl,lhsTerm) := bindValue .related q certs Γ Φ (child path 0) lhs sl
      match rhs with
      | .conCall c ts args =>
          let cd ← need path "unknown constructor" (q.D.cons c)
          let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 1) args
          let k := ss.types.length+1; let env := bindParams Γ (sl.type :: ss.types); let facts := liftMany k Φ
          let gs ← valTysInfo q certs C Γ k env facts (firstArgumentsPath! path) (.var ss.types.length :: boundVars ss.types.length)
            (cd.args.map (CheckFormation.substTy q.formation (shiftTs k ts) []))
          let ef := effectUnion q sl.effect ss.effect
          pure (node (.data cd.data ts) ef .E_PipeConCall {types := [sl.type], typeLists := [ss.types], arguments := [gs]}
            [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide, ss.build ef])
      | .conValue c ts _ _ =>
          let cd ← need path "unknown constructor" (q.D.cons c)
          let gs ← valTysInfo q certs C Γ 1 (bindParams Γ [sl.type]) (liftMany 1 Φ) path [.var 0]
            (cd.args.map (CheckFormation.substTy q.formation (shiftTs 1 ts) []))
          pure (node (.data cd.data ts) sl.effect .E_PipeConValue {types := [sl.type], arguments := [gs]} [sl.guide])
      | .call f _ positions args =>
          match directCallee f with
          | some _ =>
              let (t, ds, hg) ← headInfo q rows C Γ path f
              let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 1) args
              let k := ss.types.length+1; let env := bindParams Γ (sl.type :: ss.types); let facts := liftMany k Φ
              let vs := ds.map (fun d => d.toVal.rename (· + k)) ++
                recordFields k (0 :: positions) (.var ss.types.length :: boundVars ss.types.length) (.const .unit)
              let (r, ec, gs) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path) vs (Tel.shiftV k 0 t)
              let (result,resultCert) := closeCallResult q certs env facts path k (sl.type :: ss.types) (lhsTerm :: ss.terms) r; let ef := effectUnion q sl.effect (effectUnion q ss.effect (outerEffect k ec))
              pure {node result ef .E_PipeCallDirect {types := [sl.type,r], typeLists := [ss.types], effects := [ec], heads := [hg], arguments := [gs], subtypes := [resultCert]}
                [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide, ss.build ef] with exprAs := some fun target allowed => Guide.node .E_PipeCallDirect {types := [sl.type,r], typeLists := [ss.types], effects := [ec], heads := [hg], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV k 0)]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type allowed).guide, ss.build allowed]}
          | none =>
              let sf ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 1) f
              let t ← fnTel q path sf.type
              let ss ← inferExprsFuel fuel .related q certs rows Δ C Γ Φ R (child path 2) args
              let k := ss.types.length+2; let env := bindParams Γ (sl.type :: .dependentFn t :: ss.types); let facts := liftMany k Φ
              let vs := recordFields (ss.types.length+1) (0 :: positions) (.var (ss.types.length+1) :: boundVars ss.types.length) (.const .unit)
              let (r, ec, gs) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path) vs (Tel.shiftV k 0 t)
              let (result,resultCert) := closeCallResult q certs env facts path k (sl.type :: .dependentFn t :: ss.types) (lhsTerm :: none :: ss.terms) r; let ef := effectUnion q sl.effect (effectUnion q sf.effect (effectUnion q ss.effect (outerEffect k ec)))
              pure {node result ef .E_PipeCall {types := [sl.type,r], typeLists := [ss.types], effects := [ec], signatures := [t], arguments := [gs], subtypes := [resultCert]}
                [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide, (coerceExpr q certs Γ Φ (child path 1) f sf (.dependentFn t) ef).guide, ss.build ef] with exprAs := some fun target allowed => Guide.node .E_PipeCall {types := [sl.type,r], typeLists := [ss.types], effects := [ec], signatures := [t], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV k 0)]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type allowed).guide, (coerceExpr q certs Γ Φ (child path 1) f sf (.dependentFn t) allowed).guide, ss.build allowed]}
      | rhs =>
          match directCallee rhs with
          | some _ =>
              let (t, ds, hg) ← headInfo q rows C Γ path rhs
              let env := bindParams Γ [sl.type]; let facts := liftMany 1 Φ
              let (r, ec, gs) ← valTelInfo q certs C Γ 1 env facts path
                (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t)
              let (result,resultCert) := closeCallResult q certs env facts path 1 [sl.type] [lhsTerm] r; let ef := effectUnion q sl.effect (outerEffect 1 ec)
              pure {node result ef .E_PipeApplyDirect {types := [sl.type,r], effects := [ec], heads := [hg], arguments := [gs], subtypes := [resultCert]}
                [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide] with exprAs := some fun target allowed => Guide.node .E_PipeApplyDirect {types := [sl.type,r], effects := [ec], heads := [hg], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV 1 0)]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type allowed).guide]}
          | none =>
              let sr ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 1) rhs
              let t ← fnTel q path sr.type
              let env := bindParams Γ [sl.type,.dependentFn t]; let facts := liftMany 2 Φ
              let (r, ec, gs) ← valTelInfo q certs C Γ 2 env facts (firstArgumentsPath! path) [.var 1] (Tel.shiftV 2 0 t)
              let (result,resultCert) := closeCallResult q certs env facts path 2 [sl.type,.dependentFn t] [lhsTerm,none] r; let ef := effectUnion q sl.effect (effectUnion q sr.effect (outerEffect 2 ec))
              pure {node result ef .E_PipeApply {types := [sl.type,r], effects := [ec], signatures := [t], arguments := [gs], subtypes := [resultCert]}
                [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type ef).guide, (coerceExpr q certs Γ Φ (child path 1) rhs sr (.dependentFn t) ef).guide] with exprAs := some fun target allowed => Guide.node .E_PipeApply {types := [sl.type,r], effects := [ec], signatures := [t], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r (target.shiftV 2 0)]} [(coerceExpr q certs Γ Φ (child path 0) lhs sl sl.type allowed).guide, (coerceExpr q certs Γ Φ (child path 1) rhs sr (.dependentFn t) allowed).guide]}
  termination_by fuel

  def inferPartialFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat) (f : Expr) (names : List String)
      (args : HoleArgs) (ret : Ty) (eff : Eff) : CheckInfer.Result Synth :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => do
      let ps := args.holeTypes; let m := ps.length; let gh := hideConts Γ
      let dependent := !lambdaIndependent ps ret eff
      let r := ret.renameValues (unshiftValue m 0); let ec := outerEffect m eff
      let direct := (directCallee f).isSome
      let argPath := child path (if direct then 0 else 1)
      let ss ← inferFixedFuel fuel q certs rows C gh Φ (if dependent then none else some r) argPath args
      let n := ss.types.length + (if direct then 0 else 1)
      let k := m+n; let facts := liftMany n (liftMany m Φ)
      let (t, ds, hg, sf) ← if direct then do
        let (t, ds, hg) ← headInfo q rows C Γ path f
        pure (t, ds, hg, none)
      else do
        let sf ← inferExprFuel fuel q certs rows [] C gh Φ (if dependent then none else some r) .other (child path 0) f
        let t ← fnTel q path sf.type
        pure (t, [], .plain, some sf)
      let as := if direct then ss.types else .dependentFn t :: ss.types
      let env := bindParams (gh.extendMany ps) (as.map (Ty.shiftV m 0))
      let values := ds.map (fun d => d.toVal.rename (· + k)) ++
        recordFields args.positions.length args.positions (args.argVals n) (.const .unit)
      let (r',e',gs) ← valTelInfo q certs C Γ k env facts (if direct then path else (firstArgumentsPath! path)) values (Tel.shiftV k 0 t)
      let actual := effectUnion q ss.effect (match sf with | none => Eff.empty | some sf => sf.effect)
      let h : Hints :=
        if dependent then {types := [r'], typeLists := [ss.types], effects := [actual,e'], signatures := [t], heads := [hg], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r' (ret.shiftV n 0)]}
        else {types := [r,r'], typeLists := [ss.types], effects := [ec,e'], signatures := [t], heads := [hg], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 r' (r.shiftV k 0)]}
      let ef := if dependent then actual else ec
      let children := match sf with
        | none => [ss.build ef]
        | some sf => [(coerceExpr q certs gh Φ (child path 0) f sf (.dependentFn t) ef).guide, ss.build ef]
      let rule := if direct then (if dependent then Rule.E_PartialCallDirectDep else .E_PartialCallDirect)
        else if dependent then .E_PartialCallDep else .E_PartialCall
      let result := if dependent then Ty.dependentFn (signatureTel (args.holeNames names) ps ret eff)
        else .fn (args.holeNames names) (outerParams ps 0) r ec
      pure (node result Eff.empty rule h children)
  termination_by fuel

  def inferPartialConFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat) (c : ConName) (ts : List Ty)
      (args : HoleArgs) : CheckInfer.Result Synth :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => do
      let cd ← need path "unknown partial constructor" (q.D.cons c)
      let r := Ty.data cd.data ts; let ps := args.holeTypes; let m := ps.length
      unless paramsIndependent ps 0 do
        fail path "partial constructor hole depends on an earlier hole"
      let outer := outerParams ps 0
      let ss ← inferFixedFuel fuel q certs rows C (hideConts Γ) Φ (some r) (child path 0) args
      let n := ss.types.length; let k := m+n
      let env := bindParams (bindParams (hideConts Γ) outer) (ss.types.map (Ty.shiftV m 0))
      let facts := liftMany n (liftMany m Φ)
      let gs ← valTysInfo q certs C Γ k env facts path (args.argVals n)
        (cd.args.map (CheckFormation.substTy q.formation (shiftTs k ts) []))
      pure (node (.fn (args.holeNames (positionalNames args.positions.length)) outer r ss.effect) Eff.empty .E_PartialCon
        {types := [r], typeLists := [ss.types], effects := [ss.effect], arguments := [gs], subtypes := [inferLe q certs env facts (resultPath! path) 0 (.data cd.data (shiftTs k ts)) (r.shiftV k 0)]} [ss.build ss.effect])
  termination_by fuel

  def inferDieFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
      (path : List Nat) (e : Expr) : CheckInfer.Result Synth :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match e with
      | .tryResultDie t ok err dict showMethod exit source message => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) source
          let et ← match se.type.core with | .data _ [_,et] => pure et | _ => fail path "die expects Result"
          let (d,_,e1) ← need path "Result constructors are invalid" (CheckTry.resultParts q C Γ path ok err t et)
          let st := Ty.data d [t,et]
          let (ts,_,hs) ← headInfo q rows C Γ path (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty)
          let (tx,_,hx) ← headInfo q rows C Γ path (.primName exit [t] [] [])
          let extra := if message.isSome then 1 else 0
          let k := 2+extra
          let gsEnv := bindParams Γ ([st,e1] ++ (if message.isSome then [.base .string] else []))
          let gxEnv := bindParams Γ ([st,e1,.base .string] ++ (if message.isSome then [.base .string] else []))
          let (rs,es,gs) ← valTelInfo q certs C Γ k gsEnv (liftMany k Φ) (firstArgumentsPath! path) [.var extra] (Tel.shiftV k 0 ts)
          let (rx,ex,gx) ← valTelInfo q certs C Γ (k+1) gxEnv (liftMany (k+1) Φ) (secondArgumentsPath! path)
            [.const (.integer ⟨1, by decide⟩)] (Tel.shiftV (k+1) 0 tx)
          let ef := effectUnion q se.effect (effectUnion q (outerEffect k es) (outerEffect (k+1) ex))
          let mut children := [(coerceExpr q certs Γ Φ (child path 0) source se st ef).guide]
          match message with
          | none => pure ()
          | some msg =>
              let sm ← inferExprFuel fuel q certs rows Δ C (hideConts Γ) Φ none .other (child path 1) msg
              children := children ++ [(coerceExpr q certs (hideConts Γ) Φ (child path 1) msg sm (.base .string) Eff.empty).guide]
          pure (node t ef (if message.isSome then .E_TryResultDieMessage else .E_TryResultDie)
            {types := [et,rs,rx], effects := [es,ex], heads := [hs,hx], arguments := [gs,gx], subtypes := [inferLe q certs gsEnv (liftMany k Φ) (resultPath! path) 0 rs (.base .string), inferLe q certs gxEnv (liftMany (k+1) Φ) (child path 25) 1 rx (t.shiftV (k+1) 0)]} children)
      | .tryOptionDie t someCon noneCon exit source message => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) source
          let (d,_) ← need path "Option constructors are invalid" (CheckTry.optionParts q C Γ path someCon noneCon t)
          let st := Ty.data d [t]
          let (tx,_,hx) ← headInfo q rows C Γ path (.primName exit [t] [] [])
          let k := if message.isSome then 3 else 2
          let env := bindParams Γ ([st,.base .string] ++ (if message.isSome then [.base .string] else []))
          let facts := liftMany k Φ
          let (rx,ex,gx) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path) [.const (.integer ⟨1, by decide⟩)] (Tel.shiftV k 0 tx)
          let ef := effectUnion q se.effect (outerEffect k ex)
          let mut children := [(coerceExpr q certs Γ Φ (child path 0) source se st ef).guide]
          match message with
          | none => pure ()
          | some msg =>
              let sm ← inferExprFuel fuel q certs rows Δ C (hideConts Γ) Φ none .other (child path 1) msg
              children := children ++ [(coerceExpr q certs (hideConts Γ) Φ (child path 1) msg sm (.base .string) Eff.empty).guide]
          pure (node t ef (if message.isSome then .E_TryOptionDieMessage else .E_TryOptionDie)
            {types := [.base .unit,rx], effects := [ex], heads := [hx], arguments := [gx], subtypes := [inferLe q certs env facts (resultPath! path) 0 rx (t.shiftV k 0)]} children)
      | _ => fail path "expected die expression"
  termination_by fuel

  def inferSpreadFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (path : List Nat)
      (t : Ty) (f : Expr) (before : Exprs) (spread : Expr) (after : Exprs) : CheckInfer.Result Synth :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => do
      let (sg,ds,hg) ← headInfo q rows C Γ path f
      let sb ← inferExprsFuel fuel .ordinary q certs rows Δ C Γ Φ R (child path 0) before
      let ss ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 1) spread
      let sa ← inferExprsFuel fuel .ordinary q certs rows Δ C Γ Φ R (child path 2) after
      let k := sb.types.length + (sa.types.length+1)
      let env := bindParams Γ (sb.types ++ ss.type :: sa.types); let facts := liftMany k Φ
      let bs := Val.renameList (· + (sa.types.length+1)) (boundVars sb.types.length)
      let sv := Val.var sa.types.length; let av := boundVars sa.types.length
      let result := (Ty.list t).shiftV k 0
      let (extra,gu) ← match bs,av with
        | [],[] => do
            let gs ← valTysInfo q certs C Γ k env facts (firstArgumentsPath! path) [sv] [result]
            pure (Eff.empty, Guide.node .Spread_only {arguments := [gs]} [])
        | [], _::_ => do
            let (r,ec,gs) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path)
              (ds.map (fun d => d.toVal.rename (· + k)) ++ [sv,.list av]) (Tel.shiftV k 0 sg)
            pure (outerEffect k ec, Guide.node .Spread_front
              {types := [r],effects := [ec],arguments := [gs],subtypes := [inferLe q certs env facts (resultPath! path) 0 r result]} [])
        | _::_,[] => do
            let (r,ec,gs) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path)
              (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list bs,sv]) (Tel.shiftV k 0 sg)
            pure (outerEffect k ec, Guide.node .Spread_back
              {types := [r],effects := [ec],arguments := [gs],subtypes := [inferLe q certs env facts (resultPath! path) 0 r result]} [])
        | _::_,_::_ => do
            let (r,ec,gs) ← valTelInfo q certs C Γ k env facts (firstArgumentsPath! path)
              (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list bs,sv]) (Tel.shiftV k 0 sg)
            let env' := env.extend r; let facts' := facts.map Pred.lift
            let (r',ec',gs') ← valTelInfo q certs C Γ (k+1) env' facts' (secondArgumentsPath! path)
              (ds.map (fun d => d.toVal.rename (· + (k+1))) ++ [.var 0,.list (Val.renameList (· + 1) av)]) (Tel.shiftV (k+1) 0 sg)
            pure (effectUnion q (outerEffect k ec) (outerEffect (k+1) ec'), Guide.node .Spread_middle
              {types := [r,r'],effects := [ec,ec'],arguments := [gs,gs'],subtypes := [inferLe q certs env' facts' (resultPath! path) 0 r' (result.shiftV 1 0)]} [])
      let ef := effectUnion q sb.effect (effectUnion q ss.effect (effectUnion q sa.effect extra))
      pure (node (.list t) ef .E_ListSpread {types := [ss.type],typeLists := [sb.types,sa.types],heads := [hg]}
        [sb.build ef,(coerceExpr q certs Γ Φ (child path 1) spread ss ss.type ef).guide,sa.build ef,gu])
  termination_by fuel

  def inferInterpolationFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (path : List Nat)
      (parts : List InterpPart) (es fs : Exprs) : CheckInfer.Result Synth :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => do
      let ss ← inferExprsFuel fuel .ordinary q certs rows Δ C Γ Φ R (child path 0) es
      let as := InterpPart.exprTypes parts; let k := as.length
      let (extra,gi) ← inferInterpPartsFuel fuel q certs rows C Γ k (bindParams Γ as) (liftMany k Φ)
        (child path 24) parts (boundVars k) fs []
      let ef := effectUnion q ss.effect (outerEffect k extra)
      let ges ← inferExprsExpectedFuel fuel q certs rows Δ C Γ Φ R (child path 0) es as ef
      pure (node (.base .string) ef .E_Interpolation {} [ges,gi])
  termination_by fuel

  def inferExprsExpectedFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (path : List Nat)
      (es : Exprs) (as : List Ty) (ef : Eff) : CheckInfer.Result Guide :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match es,as with
      | .nil,[] => pure (.node .Types_nil {} [])
      | .cons e es,a::as => do
          let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
          let gr ← inferExprsExpectedFuel fuel q certs rows Δ C Γ Φ R (child path 1) es as ef
          pure (.node .Types_cons {} [(coerceExpr q certs Γ Φ (child path 0) e se a ef).guide,gr])
      | _,_ => fail path "expression list arity mismatch"
  termination_by fuel

  def inferInterpPartsFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (path : List Nat)
      (parts : List InterpPart) (values : List Val) (fs : Exprs) (acc : List Val) : CheckInfer.Result (Eff × Guide) :=
    match fuel with
    | 0 => exhausted path
    | fuel+1 => match parts with
      | [] => do
          let (ef,g) ← inferJoinParts q certs rows C Γ0 k Γ Φ (child path 0) acc
          pure (ef,.node .Interp_done {} [g])
      | .text text :: ps => do
          let (ef,g) ← inferInterpPartsFuel fuel q certs rows C Γ0 k Γ Φ (child path 0) ps values fs
            (if text = "" then acc else acc ++ [.const (.string text)])
          pure (ef,.node .Interp_text {} [g])
      | .stringExpr :: ps => do
          let (v,vs) ← need path "interpolation value is missing" ((values.head?).map (fun v => (v,values.tail)))
          let (ef,g) ← inferInterpPartsFuel fuel q certs rows C Γ0 k Γ Φ (child path 0) ps vs fs (acc ++ [v])
          pure (ef,.node .Interp_stringExpr {} [g])
      | .converted _ :: ps | .formatted _ _ :: ps => do
          let (v,vs) ← need path "interpolation value is missing" ((values.head?).map (fun v => (v,values.tail)))
          let (f,rest) ← match fs with | .cons f fs => pure (f,fs) | .nil => fail path "interpolation converter is missing"
          let (t,ds,hg) ← headInfo q rows C Γ0 path f
          let parameters := match parts with | .formatted _ spec :: _ => v :: spec.arguments | _ => [v]
          let (r,ec,gs) ← valTelInfo q certs C Γ0 k Γ Φ path
            (ds.map (fun d => d.toVal.rename (· + k)) ++ parameters) (Tel.shiftV k 0 t)
          let (more,g) ← inferInterpPartsFuel fuel q certs rows C Γ0 (k+1) (Γ.extend r) (Φ.map Pred.lift) (child path 0)
            ps (Val.renameList (· + 1) vs) rest (Val.renameList (· + 1) acc ++ [.var 0])
          let rule := match parts with | .formatted .. :: _ => Rule.Interp_formatted | _ => .Interp_converted
          pure (effectUnion q ec (outerEffect 1 more), .node rule {types := [r],effects := [ec],arguments := [gs],heads := [hg]} [g])
  termination_by fuel
end

/-- 式の構文の節数から再帰の深さを求める。型や効果の関数を列挙しない。 -/
private def inferExprCandidates (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (e : Expr) : CheckInfer.Result Synth :=
  let preferred := inferExprFuel (4 * exprNodes e + 4) q certs rows Δ C Γ Φ R p path e
  if certs.bindingMode == .ordinary then preferred
  else CheckOuterValues.preferClosing (fun s => Check.checkExprAt q rows Δ C Γ Φ R p path e (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect) (CheckFinite.guide q.formation.atoms s.guide)) preferred
    (fun _ => inferExprFuel (4 * exprNodes e + 4) q {certs with closeValues := false} rows Δ C Γ Φ R p path e)
    (fun _ => inferExprFuel (4 * exprNodes e + 4) q {certs with bindingMode := .ordinary} rows Δ C Γ Φ R p path e)

def inferExpr (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (e : Expr) : CheckInfer.Result Synth :=
  let certs := certs.forInput q
  let preferred := inferExprCandidates q certs rows Δ C Γ Φ R p path e
  if certs.bindingMode == .ordinary || !certs.operatorRelations then preferred
  else CheckValueBinding.preferChecked (fun s => Check.checkExprAt q rows Δ C Γ Φ R p path e (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect) (CheckFinite.guide q.formation.atoms s.guide)) preferred
    (fun _ => inferExprCandidates q {certs with operatorRelations := false} rows Δ C Γ Φ R p path e)

/-- ブロックの型と効果を、書かれた順に計算する。 -/
private def inferBlockCandidates (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) : CheckInfer.Result Synth :=
  let preferred := inferBlockFuel (4 * blockNodes body + 4) q certs rows Δ C Γ Φ R p path body
  if certs.bindingMode == .ordinary then preferred
  else CheckOuterValues.preferClosing (fun s => Check.checkBlockAt q rows Δ C Γ Φ R p path body (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect) (CheckFinite.guide q.formation.atoms s.guide)) preferred
    (fun _ => inferBlockFuel (4 * blockNodes body + 4) q {certs with closeValues := false} rows Δ C Γ Φ R p path body)
    (fun _ => inferBlockFuel (4 * blockNodes body + 4) q {certs with bindingMode := .ordinary} rows Δ C Γ Φ R p path body)

def inferBlock (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) : CheckInfer.Result Synth :=
  let certs := certs.forInput q
  let preferred := inferBlockCandidates q certs rows Δ C Γ Φ R p path body
  if certs.bindingMode == .ordinary || !certs.operatorRelations then preferred
  else CheckValueBinding.preferChecked (fun s => Check.checkBlockAt q rows Δ C Γ Φ R p path body (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect) (CheckFinite.guide q.formation.atoms s.guide)) preferred
    (fun _ => inferBlockCandidates q {certs with operatorRelations := false} rows Δ C Γ Φ R p path body)

private def inferBlockExpectedFuel (fuel : Nat) (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) (target : Ty) (allowed : Eff) : CheckInfer.Result Synth :=
  (match fuel with
  | 0 => exhausted path
  | fuel+1 => match body with
    | .last e => do
        let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R p (child path 0) e
        pure (node target allowed .B_Last {} [(coerceExpr q certs Γ Φ (child path 0) e se target allowed).guide])
    | .bind _ t e rest => do
        let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
        let sr ← inferBlockExpectedFuel fuel q certs rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift)
          (R.map (Ty.shiftV 1 0)) p (child path 1) rest (target.shiftV 1 0) (allowed.shiftV 1 0)
        pure (node target allowed .B_Bind {} [(coerceExpr q certs Γ Φ (child path 0) e se t allowed (binding := true)).guide,sr.guide])
    | .discard e rest | .seq e rest => do
        let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
        let fact := match body with
          | .seq .. => if decide e.Exits || !e.passesFacts then none else unitFact? se.type
          | _ => none
        match fact with
        | some u =>
          -- 文の型が自己を読まない篩付きの Unit なら、その事実 q を外側の事実の後ろに置く（`B_SeqFacts`）。
          let facts := Φ ++ [u]
          let sr ← inferBlockExpectedFuel fuel q certs rows Δ C Γ facts R p (child path 1) rest target allowed
          pure (node target allowed .B_SeqFacts {predicates := [u]}
            [(coerceExpr q certs Γ Φ (child path 0) e se (Ty.refined (.base .unit) (u.shiftV 1 0)) allowed).guide,sr.guide])
        | none =>
          let sr ← inferBlockExpectedFuel fuel q certs rows Δ C Γ Φ R p (child path 1) rest target allowed
          let isSeq := match body with | .seq .. => true | _ => false
          let a := if isSeq then Ty.base .unit else se.type
          pure (node target allowed (if isSeq then .B_Seq else .B_Discard) {types := [se.type]}
            [(coerceExpr q certs Γ Φ (child path 0) e se a allowed).guide,sr.guide])
    | .builderBind kind rest => do
        let sr ← inferBlockExpectedFuel fuel q certs rows (LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ)
          C Γ.extendNone (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p (child path 0) rest
          (target.shiftV 1 0) (allowed.shiftV 1 0)
        pure (node target allowed .B_BuilderBind {} [sr.guide])
    | .bindPat _ pat t e rest => do
        let δ ← need path "binding pattern is invalid" (CheckPatterns.surfacePatTy q.formation q.D pat t)
        let se ← inferExprFuel fuel q certs rows Δ C Γ Φ R .other (child path 0) e
        let sr ← inferBlockExpectedFuel fuel q certs rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
          (R.map (Ty.shiftV δ.length 0)) p (child path 1) rest (target.shiftV δ.length 0) (allowed.shiftV δ.length 0)
        pure (node target allowed .B_BindPat {} [(coerceExpr q certs Γ Φ (child path 0) e se t allowed).guide,sr.guide])
    | body => do
        let s ← inferBlockFuel fuel q certs rows Δ C Γ Φ R p path body
        pure (coerceBlock q certs Γ Φ path s target allowed)) >>= finish

/-- 宣言の期待する結果を、最後の式と各束縛の続きへ渡す。 -/
private def inferBlockExpectedCandidates (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) (target : Ty) (allowed : Eff) : CheckInfer.Result Synth :=
  let preferred := inferBlockExpectedFuel (4 * blockNodes body + 4) q certs rows Δ C Γ Φ R p path body target allowed
  if certs.bindingMode == .ordinary then preferred
  else CheckOuterValues.preferClosing (fun s => Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed (CheckFinite.guide q.formation.atoms s.guide)) preferred
    (fun _ => inferBlockExpectedFuel (4 * blockNodes body + 4) q {certs with closeValues := false} rows Δ C Γ Φ R p path body target allowed)
    (fun _ => inferBlockExpectedFuel (4 * blockNodes body + 4) q {certs with bindingMode := .ordinary} rows Δ C Γ Φ R p path body target allowed)

def inferBlockExpected (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) (target : Ty) (allowed : Eff) : CheckInfer.Result Synth :=
  let certs := certs.forInput q
  let preferred := inferBlockExpectedCandidates q certs rows Δ C Γ Φ R p path body target allowed
  if certs.bindingMode == .ordinary || !certs.operatorRelations then preferred
  else CheckValueBinding.preferChecked (fun s => Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed (CheckFinite.guide q.formation.atoms s.guide)) preferred
    (fun _ => inferBlockExpectedCandidates q {certs with operatorRelations := false} rows Δ C Γ Φ R p path body target allowed)

/-- 従来の候補が独立検査を通る入力の受理を保つ。 -/
theorem inferBlockExpected_legacy (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) (target : Ty) (allowed : Eff) (legacy : Synth)
    (hl : inferBlockExpected q {certs with bindingMode := .ordinary} rows Δ C Γ Φ R p path body target allowed = .ok legacy)
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
      (CheckFinite.guide q.formation.atoms legacy.guide) = true) :
    ∃ s, inferBlockExpected q certs rows Δ C Γ Φ R p path body target allowed = .ok s ∧
      Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
        (CheckFinite.guide q.formation.atoms s.guide) = true := by
  cases certs with
  | mk logic mode close operators _ _ constantLimit =>
    cases mode with
    | ordinary => exact ⟨legacy, hl, hc⟩
    | related =>
      have hom : (BindingMode.ordinary == BindingMode.ordinary) = true := rfl
      have hrel : (BindingMode.related == BindingMode.ordinary) = false := rfl
      have hl0 : inferBlockExpectedFuel (4 * blockNodes body + 4) q
          {
            logic := logic
            bindingMode := .ordinary
            closeValues := close
            operatorRelations := operators
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
          rows Δ C Γ Φ R p path body target allowed = .ok legacy := by
        simpa [inferBlockExpected,Certificates.forInput,inferBlockExpectedCandidates,hom,hrel] using hl
      have inner : ∃ s, inferBlockExpectedCandidates q
          {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := operators
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
          rows Δ C Γ Φ R p path body target allowed = .ok s ∧
          Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
            (CheckFinite.guide q.formation.atoms s.guide) = true := by
        exact CheckOuterValues.preferClosing_legacy (fun (s : Synth) => Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
          (CheckFinite.guide q.formation.atoms s.guide)) _
          (fun _ => inferBlockExpectedFuel (4 * blockNodes body + 4) q
            {
              logic := logic
              bindingMode := .related
              closeValues := false
              operatorRelations := operators
              formation := some (q.formation, q.D.core)
              searchLimit := q.proofSteps
              constantProductionLimit := constantLimit } rows Δ C Γ Φ R p path body target allowed)
          (fun _ => inferBlockExpectedFuel (4 * blockNodes body + 4) q
            {
              logic := logic
              bindingMode := .ordinary
              closeValues := close
              operatorRelations := operators
              formation := some (q.formation, q.D.core)
              searchLimit := q.proofSteps
              constantProductionLimit := constantLimit } rows Δ C Γ Φ R p path body target allowed)
          legacy hl0 hc
      obtain ⟨s,hs,ht⟩ := inner
      refine ⟨s,?_,ht⟩
      cases operators <;> simp [inferBlockExpected,Certificates.forInput,hs,ht,hom,hrel,CheckValueBinding.preferChecked]

/-- 演算子だけを旧計算へ戻した候補が通るブロックの受理を保つ。 -/
theorem inferBlockExpected_operatorLegacy (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) (target : Ty) (allowed : Eff) (legacy : Synth)
    (hm : certs.bindingMode = .related)
    (hl : inferBlockExpected q {certs with operatorRelations := false,formation := some (q.formation, q.D.core), searchLimit := q.proofSteps} rows Δ C Γ Φ R p path body target allowed = .ok legacy)
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
      (CheckFinite.guide q.formation.atoms legacy.guide) = true) :
    ∃ s, inferBlockExpected q certs rows Δ C Γ Φ R p path body target allowed = .ok s ∧
      Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
        (CheckFinite.guide q.formation.atoms s.guide) = true := by
  cases certs with
  | mk logic mode close operators _ _ constantLimit =>
    cases mode with
    | ordinary => cases hm
    | related =>
      have hr : (BindingMode.related == BindingMode.ordinary) = false := rfl
      cases operators with
      | false => exact ⟨legacy,hl,hc⟩
      | true =>
        simp only [inferBlockExpected,Certificates.forInput,hr,Bool.false_or,Bool.not_false,Bool.not_true,ite_true,ite_false] at hl ⊢
        exact CheckValueBinding.preferChecked_legacy
          (fun (s : Synth) => Check.checkBlockAt q rows Δ C Γ Φ R p path body target allowed
            (CheckFinite.guide q.formation.atoms s.guide))
          (inferBlockExpectedCandidates q {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := true
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
            rows Δ C Γ Φ R p path body target allowed)
          (fun _ => inferBlockExpectedCandidates q {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := false
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
            rows Δ C Γ Φ R p path body target allowed) legacy hl hc

/-- 演算子だけを旧計算へ戻した候補が通る式・ブロックの受理を保つ。 -/
theorem inferExpr_operatorLegacy (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (e : Expr) (legacy : Synth)
    (hm : certs.bindingMode = .related)
    (hl : inferExpr q {certs with operatorRelations := false,formation := some (q.formation, q.D.core), searchLimit := q.proofSteps} rows Δ C Γ Φ R p path e = .ok legacy)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e
      (CheckFinite.ty q.formation.atoms legacy.type) (CheckFinite.eff q.formation.atoms legacy.effect)
      (CheckFinite.guide q.formation.atoms legacy.guide) = true) :
    ∃ s, inferExpr q certs rows Δ C Γ Φ R p path e = .ok s ∧
      Check.checkExprAt q rows Δ C Γ Φ R p path e
        (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
        (CheckFinite.guide q.formation.atoms s.guide) = true := by
  cases certs with
  | mk logic mode close operators _ _ constantLimit =>
    cases mode with
    | ordinary => cases hm
    | related =>
      have hr : (BindingMode.related == BindingMode.ordinary) = false := rfl
      cases operators with
      | false => exact ⟨legacy,hl,hc⟩
      | true =>
        simp only [inferExpr,Certificates.forInput,hr,Bool.false_or,Bool.not_false,Bool.not_true,ite_true] at hl ⊢
        exact CheckValueBinding.preferChecked_legacy
          (fun (s : Synth) => Check.checkExprAt q rows Δ C Γ Φ R p path e
            (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
            (CheckFinite.guide q.formation.atoms s.guide))
          (inferExprCandidates q {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := true
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
            rows Δ C Γ Φ R p path e)
          (fun _ => inferExprCandidates q {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := false
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
            rows Δ C Γ Φ R p path e) legacy hl hc

/-- 演算子だけを旧計算へ戻した候補が通る式・ブロックの受理を保つ。 -/
theorem inferBlock_operatorLegacy (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position)
    (path : List Nat) (body : Block) (legacy : Synth)
    (hm : certs.bindingMode = .related)
    (hl : inferBlock q {certs with operatorRelations := false,formation := some (q.formation, q.D.core), searchLimit := q.proofSteps} rows Δ C Γ Φ R p path body = .ok legacy)
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path body
      (CheckFinite.ty q.formation.atoms legacy.type) (CheckFinite.eff q.formation.atoms legacy.effect)
      (CheckFinite.guide q.formation.atoms legacy.guide) = true) :
    ∃ s, inferBlock q certs rows Δ C Γ Φ R p path body = .ok s ∧
      Check.checkBlockAt q rows Δ C Γ Φ R p path body
        (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
        (CheckFinite.guide q.formation.atoms s.guide) = true := by
  cases certs with
  | mk logic mode close operators _ _ constantLimit =>
    cases mode with
    | ordinary => cases hm
    | related =>
      have hr : (BindingMode.related == BindingMode.ordinary) = false := rfl
      cases operators with
      | false => exact ⟨legacy,hl,hc⟩
      | true =>
        simp only [inferBlock,Certificates.forInput,hr,Bool.false_or,Bool.not_false,Bool.not_true,ite_true] at hl ⊢
        exact CheckValueBinding.preferChecked_legacy
          (fun (s : Synth) => Check.checkBlockAt q rows Δ C Γ Φ R p path body
            (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
            (CheckFinite.guide q.formation.atoms s.guide))
          (inferBlockCandidates q {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := true
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
            rows Δ C Γ Φ R p path body)
          (fun _ => inferBlockCandidates q {
            logic := logic
            bindingMode := .related
            closeValues := close
            operatorRelations := false
            formation := some (q.formation, q.D.core)
            searchLimit := q.proofSteps
            constantProductionLimit := constantLimit }
            rows Δ C Γ Φ R p path body) legacy hl hc

end Benitoite.Release.Refinement.Surface.CheckInfer
