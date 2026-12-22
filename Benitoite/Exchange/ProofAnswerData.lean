import Benitoite.Exchange.ProofQueries
import Benitoite.Exchange.Version

namespace Benitoite.Exchange.ProofAnswerData
open Lean hiding Term
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface
open CertificateScan ProofQueries

private def renameTerm (slots : Array Nat) (t : Term) : Except String Term := do
  unless decide (t.VarsIn (· < slots.size)) do throw "certificate term refers to a missing value slot"
  return termBind (fun i => slots[i]?.map Term.var) t

private def renamePred (slots : Array Nat) (p : Pred) : Except String Pred := do
  unless decide (p.WF slots.size) do throw "certificate predicate refers to a missing value slot"
  return predBind (fun i => slots[i]?.map Term.var) p

private def renameEq (slots : Array Nat) : EqProof → Except String EqProof
  | .refl => pure .refl
  | .symm p => .symm <$> renameEq slots p
  | .trans m l r => return .trans (← renameTerm slots m) (← renameEq slots l) (← renameEq slots r)
  | .add l r => return .add (← renameEq slots l) (← renameEq slots r)
  | .neg p => .neg <$> renameEq slots p
  | .scale k p => .scale k <$> renameEq slots p
  | .hyp i => pure (.hyp i)
  | .field p => .field <$> renameEq slots p
  | .measure p => .measure <$> renameEq slots p

private def renameLeaf (slots : Array Nat) (l : PreparedLeaf) : Except String PreparedLeaf := do
  let lemma ← match l.lemma with
    | .valueSlotTransfer s cs i p => do
      let some original := slots[i]? | throw "valueSlotTransfer refers to a missing value slot"
      pure (.valueSlotTransfer s cs original (← renamePred slots p))
    | lemma => pure lemma
  return {l with
    lemma
    predicate := ← renamePred slots l.predicate
    arguments := ← l.arguments.mapM (renameTerm slots)}

-- 線形式と split の番号は、述語と葉を出現順に辿る鍵表を参照する。
-- 単射の改番でその出現順は変わらない。変換後の鍵表でも再生する。
private def renameRefutation (slots : Array Nat) : Refutation → Except String Refutation
  | .consume p => .consume <$> renameRefutation slots p
  | .cases l r => return .cases (← renameRefutation slots l) (← renameRefutation slots r)
  | .derive s p => .derive s <$> renameRefutation slots p
  | .closeLinear i => pure (.closeLinear i)
  | .closeAtom p n => pure (.closeAtom p n)
  | .split k c l r => return .split k c (← renameRefutation slots l) (← renameRefutation slots r)
  | .discardTodo p => .discardTodo <$> renameRefutation slots p
  | .discardFact i p => .discardFact i <$> renameRefutation slots p
  | .builtin l p => return .builtin (← renameLeaf slots l) (← renameRefutation slots p)

private def renameCertificate (slots : Array Nat) : Certificate → Except String Certificate
  | .use i => pure (.use i)
  | .leaf l => .leaf <$> renameLeaf slots l
  | .substitute p t u eq proof mode => do
    let underBinder := #[0] ++ slots.map (· + 1)
    return .substitute (← renamePred underBinder p) (← renameTerm slots t)
      (← renameTerm slots u) (← renameEq slots eq) (← renameCertificate slots proof) mode
  | .consume p => .consume <$> renameCertificate slots p
  | .cases l r => return .cases (← renameCertificate slots l) (← renameCertificate slots r)
  | .discard p => .discard <$> renameCertificate slots p
  | .refute p => .refute <$> renameRefutation slots p
  | .andGoal .. => throw "certificate contains an internal conjunction check"
  | .withProjection .. => throw "certificate contains an internal projection check"

private def checkProof (limit : Nat) (premises : List Pred) (goal : Pred)
    (actions : List StepAccounting.Action) (certificate : Certificate) : Except String Unit :=
  match checkAccounted limit actions (Pred.ofConjuncts premises) goal certificate with
  | .proved _ => .ok ()
  | .unproved => .error "certificate could not be proved"
  | .stopped .malformed => .error "malformed certificate or actions"
  | .stopped .stepsExhausted => .error "comparisonStepsExhausted"
  | .stopped .coefficientRepresentation => .error "coefficientRepresentation"

def replay (entry : Entry) (actions : List StepAccounting.Action) (certificate : Certificate) :
    Except String LogicCertificateEntry := do
  let some original := entry.original | throw "original context of certificate query is missing"
  let some approve := entry.compactProjection | throw "projection context of certificate query is missing"
  let premises ← entry.query.getObjValAs? (List Pred) "premises"
  let goal ← entry.query.getObjValAs? Pred "goal"
  -- 残すスロットと sort は送信と同じ `ProofQueries.keptSlots` で求める（参照できない位置を参照する
  -- 照会は、ここでも断る）。
  let sorts ← entry.query.getObjValAs? (List (Option «Sort»)) "sorts"
  let limit ← entry.query.getObjValAs? Nat "comparisonLimit"
  let encoded := encodedQuery original
  let omitted := omittedSortSlots encoded
  let kept ← keptSlots encoded
  let slots := (kept.map Prod.fst).toArray
  unless omitted == entry.omitted && toJson (kept.map Prod.snd) == toJson sorts &&
      limit == original.limit do
    throw "certificate query slot map, sorts or limit differs from the original query"
  unless (← premises.mapM (renamePred slots)) == encoded.premises &&
      (← renamePred slots goal) == encoded.goal do
    throw "certificate query premises or goal differ from the original query"
  checkProof limit premises goal actions (certificate.prepareProjection approve premises goal)
  let restored ← renameCertificate slots certificate
  checkProof limit original.premises original.goal actions
    (restored.prepareProjection original.projection original.premises original.goal)
  return ⟨entry.key.path, entry.key.index, restored, actions⟩

private def fieldNat (name : String) (max : Nat) (j : Json) : Except String Nat := do
  let n ← j.getObjValAs? Nat name
  unless n ≤ max do throw s!"{name} is out of range"
  return n

structure Answer where
  entry : Entry
  status : String
  reason : Option String
  used : Option Nat
  certified : Except String (Option LogicCertificateEntry)

private def reportedComparisonStop (a : Answer) : Bool :=
  a.status == "stopped" && a.reason.any (fun reason =>
    ["comparisonStepsExhausted", "stepsExhausted", "the step limit was exhausted"].contains reason)

/-- 不正な使用数や証明書付きの上限超過も報告に残すため、例外の適用条件とは分ける
（設計書 07-04「Properties proved」）。 -/
def comparisonExceeded (a : Answer) : Bool :=
  (a.certified matches .error "comparisonStepsExhausted") || reportedComparisonStop a

/-- 任意の義務と別候補の例外は、証明書がなく、後始末の予約を含む使用数が上限かその 1 手前の場合に限る
（設計書 07-04「Properties proved」）。 -/
def validComparisonStop (a : Answer) : Bool :=
  reportedComparisonStop a && (a.certified matches .ok none) &&
    match a.entry.query.getObjValAs? Nat "comparisonLimit" with
    | .ok limit => a.used.any fun used => decide (limit ≤ used + 1 ∧ used ≤ limit)
    | .error _ => false

/-- 再検査の観測には照会が残らないことがあるため、義務は発行時の観測から読む
（設計書 07-04「Properties proved」）。 -/
def optionalComparisonStop (report : Report) (a : Answer) : Bool :=
  if validComparisonStop a then
    let rows := report.observations.filter fun observation =>
      match observation.getObjVal? "query" with
      | .ok query => query == a.entry.query
      | .error _ => false
    !rows.isEmpty && rows.all fun observation =>
      observation.getObjValAs? String "obligation" matches
        .ok "branchFact" | .ok "andSubtype" | .ok "andFalse" | .ok "join"
  else false

private def answerKey (row : Json) : Except String (Key × Json) := do
  let path ← row.getObjValAs? (List Nat) "path"
  let index ← fieldNat "index" 4294967295 row
  unless path.all (· ≤ 4294967295) do throw "path is outside u32"
  return (⟨path, index⟩, ← row.getObjVal? "candidate")

private def decodeAnswer (entry : Entry) (row : Json) : Except String Answer := do
  let status ← row.getObjValAs? String "status"
  let reason ← row.getObjValAs? (Option String) "reason"
  let used ← row.getObjValAs? (Option Nat) "usedOperations"
  unless used.all (· ≤ 18446744073709551615) do throw "usedOperations is outside u64"
  let certificate ← row.getObjVal? "certificate"
  let actions ← row.getObjVal? "actions"
  let limit ← entry.query.getObjValAs? Nat "comparisonLimit"
  let certified ← match status with
    | "proved" =>
      unless reason.isNone && used.isSome && certificate != .null do throw "invalid proved response fields"
      pure do
        let steps ← fromJson? (α := List StepAccounting.Action) actions
        let cert ← fromJson? (α := Certificate) certificate
        let some claimed := used | throw "missing usedOperations"
        unless claimed ≤ limit do throw "comparisonStepsExhausted"
        unless claimed == steps.length do throw "usedOperations does not match the action count"
        some <$> replay entry steps cert
    | "unproved" | "unsupported" | "stopped" =>
      let some why := reason | throw "missing reason for unsuccessful response"
      unless !why.trimAscii.isEmpty && certificate == .null && actions == Json.arr #[] do
        throw "invalid unsuccessful response fields"
      if used.any (· > limit) then pure (.error "comparisonStepsExhausted")
      else pure (.ok none)
    | _ => throw s!"unknown certificate response status: {status}"
  return ⟨entry, status, reason, used, certified⟩

def decode (basis : Basis) (round : Nat) (queryDigest : String) (report : Report)
    (document : Json) : Except String (Array Answer) := do
  unless (← document.getObjValAs? Nat "version") == 5 &&
      (← document.getObjVal? "basis") == toJson basis &&
      (← document.getObjValAs? Nat "round") == round &&
      (← document.getObjValAs? String "queriesSha256") == queryDigest do
    throw "response version, basis, round or query SHA-256 does not match"
  -- 記号の署名の型引数の列は交換しない。行の採否に回さず、文書の全体を断る。
  rejectUnexchangedTypeArgs document
  let rows ← document.getObjValAs? (Array Json) "responses"
  let keyed ← rows.mapM fun row => return ((← answerKey row), row)
  unless !report.rows.isEmpty && rows.size == report.rows.size do
    throw "response key set differs from the nonempty query key set"
  report.rows.mapM fun entry => do
    let matching := keyed.filter fun ((key, candidate), _) =>
      key == entry.key && candidate == candidateJson entry.candidate
    let #[(_, row)] := matching
      | throw s!"missing or duplicate response for {repr entry.key} in {(candidateJson entry.candidate).compress}"
    decodeAnswer entry row

structure AnswerRound where
  queries : Json
  queryDigest : String
  responses : Json

def maxRounds : Nat := 2

private def readArtifact (directory : System.FilePath) (ref : Json) : IO (Json × String) := do
  let name ← IO.ofExcept (ref.getObjValAs? String "path")
  let bytes ← IO.ofExcept (ref.getObjValAs? Nat "bytes")
  let sha256 ← IO.ofExcept (ref.getObjValAs? String "sha256")
  let parts := name.splitOn "/"
  unless !parts.isEmpty && parts.all (fun p => p != "" && p != "." && p != "..") do
    throw (IO.userError s!"invalid relative artifact path: {name}")
  let file ← IO.FS.realPath (directory / name)
  unless file.toString.startsWith (directory.toString ++ "/") do
    throw (IO.userError s!"artifact escapes the answer index directory: {name}")
  let content ← IO.FS.readBinFile file
  let some source := String.fromUTF8? content | throw (IO.userError s!"artifact is not UTF-8: {name}")
  let hash ← digest source
  unless content.size == bytes && hash == sha256 do
    throw (IO.userError s!"artifact length or SHA-256 differs: {name}")
  return (← IO.ofExcept (Json.parse source), hash)

def read (basis : Basis) (index : System.FilePath) : IO (List AnswerRound) := do
  let index ← IO.FS.realPath index
  let some directory := index.parent | throw (IO.userError "answer index has no parent directory")
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile index))
  -- 答案の索引は応答の文書とは別の包み形式であり、版 1 のままである。
  unless (← IO.ofExcept (doc.getObjValAs? Nat "version")) == 1 do
    throw (IO.userError "invalid answer index version")
  let runs ← IO.ofExcept (doc.getObjValAs? (List Json) "runs")
  let keyed ← IO.ofExcept (runs.mapM fun run => return ((← run.getObjVal? "basis"), run))
  let [(_, run)] := keyed.filter (fun (key, _) => key == toJson basis)
    | throw (IO.userError "missing or duplicate answer run for the input and basis")
  let rounds ← IO.ofExcept (run.getObjValAs? (List Json) "rounds")
  unless rounds.length ≤ maxRounds do throw (IO.userError "proof response round limit exceeded")
  rounds.zipIdx.mapM fun (row, i) => do
    unless (← IO.ofExcept (row.getObjValAs? Nat "round")) == i + 1 do
      throw (IO.userError "answer index rounds must be contiguous and start at 1")
    let (queries, queryDigest) ← readArtifact directory (← IO.ofExcept (row.getObjVal? "queries"))
    let (responses, _) ← readArtifact directory (← IO.ofExcept (row.getObjVal? "responses"))
    return ⟨queries, queryDigest, responses⟩

end Benitoite.Exchange.ProofAnswerData
