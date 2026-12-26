/-
Generates `CertificateDraftCheck.lean` and `CertificateDraftInfer.lean`
from the 10 strict checker and inference `.lean` sources, supporting both `--check` (exact byte
comparison) and generation/write mode.
-/
import FormalCore.Repo.Roots
import FormalCore.CliArgs

namespace FormalPlan.CertScanGen
open FormalCore.CliArgs
open FormalCore.Repo.Roots

private def headerComment : String :=
  "\n\n/-! 証明書の照会専用の走査。元の検査・推論の関数は別のモジュールに保持する。\n対応する関数から生成する。formalPlan gen-cert-scan で生成する。 -/"

private def countSubstr (haystack needle : String) : Nat :=
  if needle.isEmpty then 0
  else (haystack.splitOn needle).length - 1

private def rstripStr (s : String) : String :=
  let chars := s.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  String.ofList chars.reverse

private def rstripLine (s : String) : String :=
  let chars := s.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r')
  String.ofList chars.reverse

private def lstripLine (s : String) : String :=
  String.ofList (s.toList.dropWhile (fun c => c == ' ' || c == '\t'))

private def leadingSpaces (s : String) : String :=
  String.ofList (s.toList.takeWhile (· == ' '))

private def replaceExact (expected : Nat) (src old new : String) (firstOnly : Bool := false) : Except String String := do
  let actual := countSubstr src old
  if actual != expected then
    throw s!"replaceExact '{old}': expected {expected} matches, found {actual}"
  if firstOnly then
    match src.splitOn old with
    | [] | [_] => pure src
    | h :: t => pure (h ++ new ++ String.intercalate old t)
  else
    pure (src.replace old new)

private def extractBetween (src start stop : String) : Except String String := do
  match src.splitOn start with
  | [] | [_] => throw s!"extractBetween: start marker not found: {start}"
  | _ :: afterStartParts =>
    let rest := String.intercalate start afterStartParts
    match rest.splitOn stop with
    | [] | [_] => throw s!"extractBetween: stop marker not found: {stop}"
    | body :: _ => pure (rstripStr (start ++ body))

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Replace word-bounded occurrences of any `old` in `pairs`, asserting total `expected` matches. -/
private def replaceWords (expected : Nat) (src : String) (pairs : List (String × String))
    (forbidDotBefore : Bool := false) (requireAfter : Option String := none) : Except String String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let req := (requireAfter.getD "").toList.toArray
  let pairArr := pairs.map (fun (o, r) => (o.toList.toArray, r.toList))
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut count : Nat := 0
  while i < n do
    let prevOk := if i == 0 then true else
      let p := cs[i - 1]!
      !isIdentChar p && (!forbidDotBefore || p != '.')
    let mut hit : Option (Nat × List Char) := none
    if prevOk then
      for (os, rep) in pairArr do
        let m := os.size
        if i + m <= n then
          let mut eq := true
          for j in [:m] do
            if cs[i + j]! != os[j]! then eq := false
          if eq then
            let nextOk := if i + m >= n then true else !isIdentChar cs[i + m]!
            let afterOk := if req.isEmpty then true else
              if i + m + req.size > n then false else Id.run do
                let mut ok := true
                for j in [:req.size] do
                  if cs[i + m + j]! != req[j]! then ok := false
                return ok
            if nextOk && afterOk then
              hit := some (m, rep)
              break
    match hit with
    | some (m, rep) =>
      count := count + 1
      for c in rep do out := out.push c
      i := i + m
    | none =>
      out := out.push cs[i]!
      i := i + 1
  if count != expected then
    return .error s!"replaceWords {pairs.map Prod.fst}: expected {expected} matches, found {count}"
  return .ok (String.ofList out.toList)

/-- Replace `([→:] )Bool(?=\s*[:=\n])` with `\1Draft`. -/
private def replaceBoolToDraft (expected : Nat) (src : String) : Except String String := Id.run do
  let mut count : Nat := 0
  let mut outLines : Array String := #[]
  for line in src.splitOn "\n" do
    let mut s := line
    for pfx in ["→ ", ": "] do
      let pat := pfx ++ "Bool"
      let parts := s.splitOn pat
      if parts.length > 1 then
        let mut rebuilt := parts.head!
        for tail in parts.tail! do
          let tTrim := tail.trimAsciiStart.toString
          let ok := tail.isEmpty || tTrim.startsWith ":" || tTrim.startsWith "=" || tTrim.isEmpty
          if ok then
            count := count + 1
            rebuilt := rebuilt ++ pfx ++ "Draft" ++ tail
          else
            rebuilt := rebuilt ++ pat ++ tail
        s := rebuilt
    outLines := outLines.push s
  if count != expected then
    return .error s!"replaceBoolToDraft: expected {expected}, found {count}"
  return .ok (String.intercalate "\n" outLines.toList)

private def draftChecks (src : String) (boolCount allCount : Nat) : Except String String := do
  let s ← replaceBoolToDraft boolCount src
  replaceExact allCount s "allChecks" "Draft.all"

/-- Replace `(\(h.proof 0\)|proof).checkAt (Γ'?|\(bindParams Γ as\)) (q.proofSteps|limit)`. -/
private def proofDraftSub (expected : Nat) (src : String) : Except String String := do
  let mut s := src
  let mut total : Nat := 0
  for p in ["(h.proof 0)", "proof"] do
    for g in ["Γ'", "Γ", "(bindParams Γ as)"] do
      for lim in ["q.proofSteps", "limit"] do
        let old := s!"{p}.checkAt {g} {lim}"
        let c := countSubstr s old
        if c > 0 then
          total := total + c
          s := s.replace old s!"proofDraft {g} {p} {lim}"
  if total != expected then
    throw s!"proofDraftSub: expected {expected}, found {total}"
  return s

/-- Replace `\(h\.le 0\)\.checkAs ([^,\]]+)` -> `subtypeDraftAs \1 (h.le 0)`. -/
private def replaceHLe0CheckAs (expected : Nat) (src : String) : Except String String := Id.run do
  let needle := "(h.le 0).checkAs "
  let parts := src.splitOn needle
  if parts.length - 1 != expected then
    return .error s!"replaceHLe0CheckAs: expected {expected}, found {parts.length - 1}"
  let mut out := parts.head!
  for seg in parts.tail! do
    let cs := seg.toList
    let body := cs.takeWhile (fun c => c != ',' && c != ']')
    let rest := cs.drop body.length
    out := out ++ "subtypeDraftAs " ++ String.ofList body ++ " (h.le 0)" ++ String.ofList rest
  return .ok out

/-- Transform `Spread_middle` block in `Check*Interpolation`. -/
private def transformSpreadMiddle (interp : String) : Except String String := do
  let spread ← extractBetween interp "  | .node .Spread_middle" "/-- 中間の結果"
  let scanned1 ← replaceExact 1 spread "=> allChecks [" "=> Draft.after (allChecks [" (firstOnly := true)
  -- Line-level: `effCovers q.formation.atoms e (h.eff 0),` followed by `\n<indent><word>.valsTel...`
  let lines := (scanned1.splitOn "\n").toArray
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut hit1 : Nat := 0
  let mut hit2 : Nat := 0
  while i < lines.size do
    let ln := lines[i]!
    if ln.endsWith "effCovers q.formation.atoms e (h.eff 0)," && i + 1 < lines.size then
      let nxt := lines[i + 1]!
      if (nxt.splitOn ".valsTel").length > 1 then
        let prefixLn := (ln.dropEnd 1).toString -- drop trailing ','
        out := out.push (prefixLn ++ "]) (allChecks [")
        out := out.push nxt
        hit1 := hit1 + 1
        i := i + 2
        continue
    if ln.endsWith "result]" && i + 1 < lines.size && (lstripLine lines[i + 1]!).startsWith "|" then
      out := out.push (ln ++ ")")
      hit2 := hit2 + 1
      i := i + 1
      continue
    out := out.push ln
    i := i + 1
  if hit1 != 1 || hit2 != 1 then
    throw s!"transformSpreadMiddle: expected (1,1), got ({hit1},{hit2})"
  let scanned := String.intercalate "\n" out.toList
  replaceExact 1 interp spread scanned

/-- Replace `def valsTys (` / `def valsTel (` at start of line -> `def hintedvals... (`. -/
private def renameTopDefsHinted (expected : Nat) (src : String) : Except String String := Id.run do
  let mut count : Nat := 0
  let mut out : Array String := #[]
  for ln in src.splitOn "\n" do
    if ln.startsWith "def valsTys (" then
      count := count + 1
      out := out.push ("def hintedvalsTys (" ++ (ln.drop "def valsTys (".length).toString)
    else if ln.startsWith "def valsTel (" then
      count := count + 1
      out := out.push ("def hintedvalsTel (" ++ (ln.drop "def valsTel (".length).toString)
    else
      out := out.push ln
  if count != expected then
    return .error s!"renameTopDefsHinted: expected {expected}, found {count}"
  return .ok (String.intercalate "\n" out.toList)

/-- Apply the 2-branch, 1-branch, and 4-expr+block `Draft.after` rewrites on `Check*`. -/
private def rewriteCheckBranches (src : String) : Except String String := do
  -- 1. 2-branch factsEntailed (2 matches)
  let ls1 := (src.splitOn "\n").toArray
  let mut out1 : Array String := #[]
  let mut i : Nat := 0
  let mut c1 : Nat := 0
  while i < ls1.size do
    if i + 3 < ls1.size then
      let a := lstripLine ls1[i]!
      let b := lstripLine ls1[i + 1]!
      let c := lstripLine ls1[i + 2]!
      let d := lstripLine ls1[i + 3]!
      if a.startsWith "CertificateScan.factsEntailed " && a.endsWith "(h.proofsAt 0)," &&
         b.startsWith "CertificateScan.factsEntailed " && b.endsWith "(h.proofsAt 1)," &&
         c.startsWith "checkBlockAt " && c.endsWith " gy," &&
         (d.startsWith "checkBlockAt " || d.startsWith "checkExprAt ") && d.endsWith " gn," then
        let indent := leadingSpaces ls1[i]!
        let yes := (a.dropEnd 1).toString
        let no := (b.dropEnd 1).toString
        let yesBody := (c.dropEnd 1).toString
        let noBody := (d.dropEnd 1).toString
        out1 := out1.push s!"{indent}Draft.after ({yes})"
        out1 := out1.push s!"              ({yesBody}),"
        out1 := out1.push s!"            Draft.after ({no})"
        out1 := out1.push s!"              ({noBody}),"
        c1 := c1 + 1
        i := i + 4
        continue
    out1 := out1.push ls1[i]!
    i := i + 1
  if c1 != 2 then throw s!"rewriteCheckBranches (2-branch): expected 2, found {c1}"
  -- 2. 1-branch factsEntailed (1 match): preserves trailing `,` or `]`
  let mut out2 : Array String := #[]
  i := 0
  let mut c2 : Nat := 0
  while i < out1.size do
    if i + 1 < out1.size then
      let a := lstripLine out1[i]!
      let b := lstripLine out1[i + 1]!
      let (bCore, trail) :=
        if b.endsWith "," then ((b.dropEnd 1).toString, ",")
        else if b.endsWith "]" then ((b.dropEnd 1).toString, "]")
        else (b, "")
      if a.startsWith "CertificateScan.factsEntailed " && a.endsWith "(h.proofsAt 0)," &&
         (bCore.startsWith "checkBlockAt " || bCore.startsWith "checkExprAt ") &&
         (bCore.endsWith " gy" || bCore.endsWith " gr") then
        let indent := leadingSpaces out1[i]!
        let m1 := (a.dropEnd 1).toString
        out2 := out2.push s!"{indent}Draft.after ({m1})"
        out2 := out2.push s!"              ({bCore}){trail}"
        c2 := c2 + 1
        i := i + 2
        continue
    out2 := out2.push out1[i]!
    i := i + 1
  if c2 != 1 then throw s!"rewriteCheckBranches (1-branch): expected 1, found {c2}"
  -- 3. expr + block Draft.after (4 matches)
  let mut out3 : Array String := #[]
  i := 0
  let mut c3 : Nat := 0
  while i < out2.size do
    let l0 := out2[i]!
    match l0.splitOn "checkExprAt " with
    | pfx :: tail :: more =>
      let exprPart := "checkExprAt " ++ String.intercalate "checkExprAt " (tail :: more)
      if (exprPart.splitOn "(child path 0) e ").length > 1 && exprPart.endsWith " ε ge," && i + 1 < out2.size then
        let bStart := lstripLine out2[i + 1]!
        if bStart.startsWith "checkBlockAt q rows " then
          -- Find first occurrence of " gr," or " gb," in lines starting at i+1
          let mut j := i + 1
          let mut hit? : Option (Nat × String × String) := none
          while j < out2.size do
            let lj := out2[j]!
            if j > i + 1 && (lstripLine lj).startsWith "|" then break
            let foundTok :=
              if (lj.splitOn " gr,").length > 1 then some " gr,"
              else if (lj.splitOn " gb,").length > 1 then some " gb,"
              else none
            if let some tok := foundTok then
              let ps := lj.splitOn tok
              let beforeTok := ps.head! ++ (tok.dropEnd 1).toString
              let afterTok := String.intercalate tok ps.tail!
              hit? := some (j, beforeTok, afterTok)
              break
            j := j + 1
          if let some (endIdx, beforeTok, afterTok) := hit? then
            let m1 := (exprPart.dropEnd 1).toString
            let m2 :=
              if endIdx == i + 1 then
                lstripLine beforeTok
              else Id.run do
                let mut m2Lines : Array String := #[bStart]
                for k in [i + 2 : endIdx] do m2Lines := m2Lines.push out2[k]!
                m2Lines := m2Lines.push beforeTok
                return String.intercalate "\n" m2Lines.toList
            out3 := out3.push s!"{pfx}Draft.after ({m1})"
            out3 := out3.push s!"          ({m2}),{afterTok}"
            c3 := c3 + 1
            i := endIdx + 1
            continue
    | _ => pure ()
    out3 := out3.push l0
    i := i + 1
  if c3 != 4 then throw s!"rewriteCheckBranches (expr+block): expected 4, found {c3}"
  return String.intercalate "\n" out3.toList

/-- Split at the first occurrence of `tok`. -/
private def splitFirst (s tok : String) : Option (String × String) :=
  match s.splitOn tok with
  | [] | [_] => none
  | h :: t => some (h, String.intercalate tok t)

/-- Split at the last occurrence of `tok`. -/
private def splitLast (s tok : String) : Option (String × String) :=
  let parts := s.splitOn tok
  if parts.length < 2 then none
  else some (String.intercalate tok parts.dropLast, parts.getLast!)

private def leadingWs (s : String) : String :=
  String.ofList (s.toList.takeWhile (fun c => c == ' ' || c == '\t'))

/--
An `if` without `else` that passes its fact: the yes branch uses its facts, and q uses the facts
of the false branch (1 match).
-/
private def rewriteIfFact (src : String) : Except String String := do
  let ls := (src.splitOn "\n").toArray
  let factLine := "factsEntailedAt Γ q.proofSteps (Γ.factsWith q.reading ++ fn) [u] (h.proofsAt 2), annotation q C Γ path b,"
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut c : Nat := 0
  while i < ls.size do
    if i + 3 < ls.size then
      if let some (pfx, rest0) := splitFirst ls[i]! "CertificateScan.factsEntailed " then
        let a := "CertificateScan.factsEntailed " ++ rest0
        let b := lstripLine ls[i + 1]!
        let d := lstripLine ls[i + 3]!
        if a.endsWith "(h.proofsAt 0)," && b.startsWith "CertificateScan.factsEntailed " &&
           b.endsWith "(h.proofsAt 1)," && lstripLine ls[i + 2]! == factLine && d.startsWith "checkBlockAt " then
          if let some (body, rest) := splitLast d " gy]" then
            out := out.push s!"{pfx}Draft.after ({(a.dropEnd 1).toString})"
            out := out.push s!"              ({body} gy),"
            out := out.push s!"            Draft.after ({(b.dropEnd 1).toString})"
            out := out.push ("              (CertificateScan.factsEntailed Γ q.proofSteps (Γ.factsWith q.reading ++ fn) [u] (h.proofsAt 2)), " ++
              "annotation q C Γ path b]" ++ rest)
            c := c + 1
            i := i + 4
            continue
    out := out.push ls[i]!
    i := i + 1
  if c != 1 then throw s!"rewriteIfFact: expected 1, found {c}"
  return String.intercalate "\n" out.toList

/--
The statements after an `if` that passes its fact use q only when its query and the branch facts
hold, so their queries depend on the pending queries of that statement (1 match).
-/
private def rewriteAfterIfFact (src : String) : Except String String := do
  let ls := (src.splitOn "\n").toArray
  let exprEnd := "(child path 0) e (.refined (.base .unit) ((h.pred 0).shiftV 1 0)) ε ge,"
  let declTok := "decide (¬ e.Exits), "
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut c : Nat := 0
  while i < ls.size do
    if i + 1 < ls.size then
      if let some (pfx, rest0) := splitFirst ls[i]! "checkExprAt " then
        let m1 := "checkExprAt " ++ rest0
        let ind := leadingWs ls[i + 1]!
        let t := (ls[i + 1]!.drop ind.length).toString
        if m1.endsWith exprEnd && !ind.isEmpty && t.startsWith (declTok ++ "checkBlockAt q rows ") then
          if let some (body, tail) := splitLast (t.drop declTok.length).toString " gr," then
            out := out.push s!"{pfx}Draft.after ({(m1.dropEnd 1).toString})"
            out := out.push s!"{ind}  ({body} gr),"
            out := out.push s!"{ind}decide (¬ e.Exits),{tail}"
            c := c + 1
            i := i + 2
            continue
    out := out.push ls[i]!
    i := i + 1
  if c != 1 then throw s!"rewriteAfterIfFact: expected 1, found {c}"
  return String.intercalate "\n" out.toList

/--
The branches of an `if` read the facts of the condition's refined versions, and the right operand of
a refined version or of an ordinary `and`/`or` reads the left facts. When a version or a fact falls
back to its query, the dependent queries wait for that pending query.
-/
private def rewriteConditionVersions (src0 : String) : Except String String := do
  -- 1. `Draft.afterJoins (checkExprAt ... cond t ε gc)` becomes `Draft.afterCondition` (2 matches)
  let src ← replaceExact 2 src0
    "Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all ["
    "Draft.afterCondition (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all ["
  -- 2. `Draft.all [rawTyEq ... a,\n checkExprAt ... cond t ε gc, decide (Ordinary t),\n ...]` before `| _, _ => false` (2 matches)
  let condLine := "checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc, decide (Ordinary t),"
  let ls := (src.splitOn "\n").toArray
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut c2 : Nat := 0
  while i < ls.size do
    if i + 2 < ls.size then
      if let some (pfx, rest0) := splitFirst ls[i]! "Draft.all [rawTyEq q.formation.atoms " then
        let m1 := "rawTyEq q.formation.atoms " ++ rest0
        let ind := leadingWs ls[i + 1]!
        if m1.endsWith " a," && m1.length > "rawTyEq q.formation.atoms  a,".length && !ind.isEmpty &&
           (ls[i + 1]!.drop ind.length).toString == condLine then
          -- the first later line ending with `]` whose next non-blank line is `<ws>| _, _ => false`
          let mut j := i + 2
          let mut hit? : Option Nat := none
          while j < ls.size do
            if ls[j]!.endsWith "]" then
              let mut k := j + 1
              let mut wsSeen := false
              while k < ls.size && ls[k]!.trimAscii.toString.isEmpty do
                wsSeen := true
                k := k + 1
              if k < ls.size then
                let lk := ls[k]!
                let lead := leadingWs lk
                if (wsSeen || !lead.isEmpty) && (lk.drop lead.length).toString.startsWith "| _, _ => false" then
                  hit? := some j
                  break
            j := j + 1
          if let some endIdx := hit? then
            out := out.push s!"{pfx}Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc)"
            out := out.push s!"{ind}(Draft.all [{(m1.dropEnd 1).toString}, decide (Ordinary t),"
            for k in [i + 2 : endIdx] do out := out.push ls[k]!
            out := out.push ((ls[endIdx]!.dropEnd 1).toString ++ "])")
            c2 := c2 + 1
            i := endIdx + 1
            continue
    out := out.push ls[i]!
    i := i + 1
  if c2 != 2 then throw s!"rewriteConditionVersions (versions): expected 2, found {c2}"
  -- 3. A refined version: the right operand reads the left facts (2 matches)
  let lhsLine := "Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl, decide (Ordinary t),"
  let factsTail := "(facts.map (Pred.shiftV 1 0)) (h.proofsAt 0),"
  let rhsLine := "checkExprAt q rows Δ C Γ facts R p (child path 1) rhs a ε gr,"
  let child2 := "checkExprAt q rows Δ C Γ Φ R p (child path 2) "
  let declLine := "CheckFormation.declaredTy q.formation q.D.core C Γ path a]"
  let ls3 := out
  let mut out3 : Array String := #[]
  i := 0
  let mut c3 : Nat := 0
  while i < ls3.size do
    if i + 6 < ls3.size then
      if let some (pfx, rest0) := splitFirst ls3[i]! "Draft.all [checkExprAt " then
        let l1 := ls3[i + 1]!
        let ind := leadingWs l1
        let t1 := (l1.drop ind.length).toString
        let t2 := lstripLine ls3[i + 2]!
        let ws3 := leadingWs ls3[i + 3]!
        let t3 := (ls3[i + 3]!.drop ws3.length).toString
        let t5 := lstripLine ls3[i + 5]!
        let t6 := lstripLine ls3[i + 6]!
        if "Draft.all [checkExprAt " ++ rest0 == lhsLine && !ind.isEmpty &&
           t1.startsWith "CertificateScan.subtype " && t1.endsWith "," &&
           t2.startsWith "CertificateScan.factsEntailed " && t2.length > "CertificateScan.factsEntailed ".length &&
           !ws3.isEmpty && t3 == factsTail && lstripLine ls3[i + 4]! == rhsLine &&
           t5.startsWith child2 && t5.endsWith "," && t5.length > child2.length + 1 && t6.startsWith declLine then
          let rest := (t6.drop declLine.length).toString
          out3 := out3.push s!"{pfx}Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl)"
          out3 := out3.push s!"{ind}(Draft.all [decide (Ordinary t), {(t1.dropEnd 1).toString},"
          out3 := out3.push s!"{ind}Draft.after ({t2}"
          out3 := out3.push s!"{ws3}{(t3.dropEnd 1).toString})"
          out3 := out3.push s!"{ind}  ({(rhsLine.dropEnd 1).toString}),"
          out3 := out3.push s!"{ind}{t5}"
          out3 := out3.push (s!"{ind}{(declLine.dropEnd 1).toString}])" ++ rest)
          c3 := c3 + 1
          i := i + 7
          continue
    out3 := out3.push ls3[i]!
    i := i + 1
  if c3 != 2 then throw s!"rewriteConditionVersions (refined version): expected 2, found {c3}"
  -- 4. An ordinary `and`/`or`: the right operand reads the left facts (2 matches)
  let boolRhs := "checkExprAt q rows Δ C Γ facts R p (child path 1) rhs (.base .boolean) ε gr]"
  let ls4 := out3
  let mut out4 : Array String := #[]
  i := 0
  let mut c4 : Nat := 0
  while i < ls4.size do
    if i + 2 < ls4.size then
      if let some (pfx, rest0) := splitFirst ls4[i]! "CertificateScan.factsEntailed " then
        let ws1 := leadingWs ls4[i + 1]!
        let t1 := (ls4[i + 1]!.drop ws1.length).toString
        let t2 := lstripLine ls4[i + 2]!
        if !rest0.isEmpty && !ws1.isEmpty && t1 == factsTail && t2.startsWith boolRhs then
          let rest := (t2.drop boolRhs.length).toString
          out4 := out4.push s!"{pfx}Draft.after (CertificateScan.factsEntailed {rest0}"
          out4 := out4.push s!"{ws1}{(t1.dropEnd 1).toString})"
          out4 := out4.push (s!"              ({(boolRhs.dropEnd 1).toString})]" ++ rest)
          c4 := c4 + 1
          i := i + 3
          continue
    out4 := out4.push ls4[i]!
    i := i + 1
  if c4 != 2 then throw s!"rewriteConditionVersions (and/or): expected 2, found {c4}"
  return String.intercalate "\n" out4.toList

/-- Apply the 3 `Draft.afterJoins` rewrites + 29 argument-check rewrites on `Check*`. -/
private def rewriteAfterJoinsAndArgs (src : String) : Except String String := do
  -- 1. `Draft.all [joins q Γ Φ (h.subtypes.drop 1),\n  checkExprAt... ε gc, decide (Ordinary t),\n  CertificateScan.subtype...,\n  Draft.after ...\n  CheckFormation.declaredTy...]` (2 matches)
  let ls0 := (src.splitOn "\n").toArray
  let mut out1 : Array String := #[]
  let mut i : Nat := 0
  let mut c1 : Nat := 0
  while i < ls0.size do
    let l0 := ls0[i]!
    let marker := "Draft.all [joins q Γ Φ (h.subtypes.drop 1),"
    if (l0.splitOn marker).length > 1 && i + 3 < ls0.size then
      let l1 := lstripLine ls0[i + 1]!
      let l2 := ls0[i + 2]!
      let subTok := ", decide (Ordinary t),"
      if l1.startsWith "checkExprAt" && l1.endsWith (" ε gc" ++ subTok) &&
         (lstripLine l2).startsWith "CertificateScan.subtype" && l2.endsWith "," then
        -- Find line containing `CheckFormation.declaredTy` ending with `]`
        let mut j := i + 3
        let mut found := false
        while j < ls0.size && j <= i + 25 do
          if (lstripLine ls0[j]!).startsWith "CheckFormation.declaredTy" && ls0[j]!.endsWith "]" then
            found := true
            break
          j := j + 1
        if found then
          let pfx := (l0.splitOn marker).head!
          let g1 := (l1.dropEnd subTok.length).toString
          let g2 := "decide (Ordinary t)"
          let g3 := (l2.dropEnd 1).toString
          let mut g4Lines : Array String := #[]
          for k in [i + 3 : j] do g4Lines := g4Lines.push ls0[k]!
          g4Lines := g4Lines.push ((ls0[j]!.dropEnd 1).toString) -- strip trailing ']'
          let g4 := String.intercalate "\n" g4Lines.toList
          out1 := out1.push s!"{pfx}Draft.afterJoins ({g1}) (Draft.all [{g2},{g3},"
          out1 := out1.push s!"            Draft.afterJoins (joins q Γ Φ (h.subtypes.drop 1)) (Draft.all ["
          out1 := out1.push s!"{g4}])])"
          c1 := c1 + 1
          i := j + 1
          continue
    out1 := out1.push ls0[i]!
    i := i + 1
  if c1 != 2 then throw s!"rewriteAfterJoins (1): expected 2, found {c1}"
  out1 := ((← rewriteConditionVersions (String.intercalate "\n" out1.toList)).splitOn "\n").toArray

  -- 2. `Draft.all [joins q Γ Φ h.subtypes,\n  checkBlockAt...\n  ...]` (1 match)
  let mut out2 : Array String := #[]
  i := 0
  let mut c2 : Nat := 0
  while i < out1.size do
    let l0 := out1[i]!
    let marker := "Draft.all [joins q Γ Φ h.subtypes,"
    if (l0.splitOn marker).length > 1 && i + 1 < out1.size && (lstripLine out1[i + 1]!).startsWith "checkBlockAt" then
      let mut j := i + 1
      let mut found := false
      while j < out1.size do
        if (out1[j]!.splitOn "]").length > 1 then
          found := true
          break
        j := j + 1
      if found then
        let pfx := (l0.splitOn marker).head!
        let mut innerLines : Array String := #[]
        for k in [i + 1 : j] do innerLines := innerLines.push out1[k]!
        let lastParts := out1[j]!.splitOn "]"
        innerLines := innerLines.push lastParts.head!
        let tailAfter := String.intercalate "]" lastParts.tail!
        out2 := out2.push s!"{pfx}Draft.afterJoins (joins q Γ Φ h.subtypes) (Draft.all ["
        for k in [:innerLines.size - 1] do out2 := out2.push innerLines[k]!
        out2 := out2.push (innerLines[innerLines.size - 1]! ++ "])" ++ tailAfter)
        c2 := c2 + 1
        i := j + 1
        continue
    out2 := out2.push out1[i]!
    i := i + 1
  if c2 != 1 then throw s!"rewriteAfterJoins (2): expected 1, found {c2}"

  -- 3. `Draft.all [(check(?:Expr|Block)At ... (h.ty 0) (h.eff 0) g[eb]),\n(\s+)(CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a...)]` (2 matches)
  let mut out3 : Array String := #[]
  i := 0
  let mut c3 : Nat := 0
  while i < out2.size do
    let l0 := out2[i]!
    if (l0.splitOn "Draft.all [check").length > 1 && i + 1 < out2.size then
      let parts := l0.splitOn "Draft.all ["
      let pfx := parts.head!
      let rest0 := String.intercalate "Draft.all [" parts.tail!
      let l1 := out2[i + 1]!
      let ind := leadingSpaces l1
      let t1 := lstripLine l1
      if (rest0.startsWith "checkExprAt " || rest0.startsWith "checkBlockAt ") &&
         (rest0.endsWith "(h.ty 0) (h.eff 0) ge," || rest0.endsWith "(h.ty 0) (h.eff 0) gb,") &&
         t1.startsWith "CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a" && t1.endsWith "]" then
        let g1 := (rest0.dropEnd 1).toString
        let g3 := (t1.dropEnd 1).toString
        out3 := out3.push s!"{pfx}Draft.afterJoins ({g1})"
        out3 := out3.push s!"{ind}(Draft.all [{g3}])"
        c3 := c3 + 1
        i := i + 2
        continue
    out3 := out3.push out2[i]!
    i := i + 1
  if c3 != 2 then throw s!"rewriteAfterJoins (3): expected 2, found {c3}"

  -- 4. Argument-check calls (29 matches):
  -- ((?:check(?:Expr|Types|Fixed)At [^\n]+,\n[ ]+)+)((?:hintedvals(?:Tys|Tel)|\w+Interpolation\.check\w+) .*?)\](?=\n[ ]*\|)
  let isCheckStart (s : String) : Bool :=
    s.startsWith "checkExprAt " || s.startsWith "checkTypesAt " || s.startsWith "checkFixedAt "
  let isValOrInterp (s : String) : Bool :=
    s.startsWith "hintedvalsTys " || s.startsWith "hintedvalsTel " ||
    s.startsWith "ClosedInterpolation.check" || s.startsWith "OpenedInterpolation.check"
  let mut out4 : Array String := #[]
  i := 0
  let mut c4 : Nat := 0
  while i < out3.size do
    -- Does line `i` end with `check(Expr|Types|Fixed)At ...,` (possibly preceded by `Draft.all [` or spaces)?
    let l0 := out3[i]!
    let startTok? : Option (String × String) :=
      let rec findTok : List String → Option (String × String)
        | [] => none
        | tok :: rest =>
          match l0.splitOn tok with
          | pfx :: tail :: more =>
            -- Must be either spaces-only or end with `[` before tok
            if (pfx.trimAscii.toString.isEmpty || pfx.endsWith "[" || pfx.endsWith ", ") && l0.endsWith "," then
              some (pfx, tok ++ String.intercalate tok (tail :: more))
            else findTok rest
          | _ => findTok rest
      findTok ["checkExprAt ", "checkTypesAt ", "checkFixedAt "]
    if let some (pfx, firstCheck) := startTok? then
      -- Collect consecutive check(Expr|Types|Fixed)At lines
      let mut j := i + 1
      let mut checkLines : Array String := #[firstCheck]
      while j < out3.size do
        let tj := lstripLine out3[j]!
        if isCheckStart tj && out3[j]!.endsWith "," then
          checkLines := checkLines.push out3[j]!
          j := j + 1
        else
          break
      if j < out3.size && isValOrInterp (lstripLine out3[j]!) then
        let indentOfJ := leadingSpaces out3[j]!
        -- Find closing `]` followed by next line starting with `|`
        let mut k := j
        let mut foundClose := false
        while k < out3.size do
          if out3[k]!.endsWith "]" && k + 1 < out3.size && (lstripLine out3[k + 1]!).startsWith "|" then
            foundClose := true
            break
          if k > j && (lstripLine out3[k]!).startsWith "|" then break
          k := k + 1
        if foundClose then
          let childrenRaw := String.intercalate "\n" checkLines.toList
          let childrenTrim := (childrenRaw.trimAscii.toString.dropEnd 1).toString
          let prior := if checkLines.size > 1 then s!"Draft.all [{childrenTrim}]" else childrenTrim
          let mut g2Lines : Array String := #[lstripLine out3[j]!]
          for m in [j + 1 : k + 1] do g2Lines := g2Lines.push out3[m]!
          let g2Full := String.intercalate "\n" g2Lines.toList
          let g2 := (g2Full.dropEnd 1).toString -- drop trailing ']'
          out4 := out4.push s!"{pfx}Draft.afterJoins ({prior})"
          out4 := out4.push s!"{indentOfJ}  (Draft.all [{g2}])]"
          c4 := c4 + 1
          i := k + 1
          continue
    out4 := out4.push out3[i]!
    i := i + 1
  if c4 != 29 then throw s!"rewriteArgumentChecks: expected 29, found {c4}"
  return String.intercalate "\n" out4.toList

/-- Replace ` &&(?=\s)` with ` AND`, asserting exact match count. -/
private def replaceAndOps (expected : Nat) (src : String) : Except String String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut count : Nat := 0
  while i < n do
    if i + 3 < n && cs[i]! == ' ' && cs[i + 1]! == '&' && cs[i + 2]! == '&' &&
       (cs[i + 3]! == ' ' || cs[i + 3]! == '\n' || cs[i + 3]! == '\t' || cs[i + 3]! == '\r') then
      count := count + 1
      out := out.push ' ' |>.push 'A' |>.push 'N' |>.push 'D'
      i := i + 3
    else
      out := out.push cs[i]!
      i := i + 1
  if count != expected then
    return .error s!"replaceAndOps: expected {expected}, found {count}"
  return .ok (String.ofList out.toList)

/-- Drop top-level `(private )?theorem ...` blocks (until next top-level keyword or EOF). -/
private def dropTheorems (expected : Nat) (src : String) : Except String String := Id.run do
  let lines := src.splitOn "\n"
  let mut out : Array String := #[]
  let mut skipping := false
  let mut count : Nat := 0
  let isBoundary (l : String) : Bool :=
    l.startsWith "private " || l.startsWith "def " || l.startsWith "theorem " ||
    l.startsWith "local " || l.startsWith "mutual" || l.startsWith "end" ||
    l.startsWith "/--" || l.startsWith "--"
  for l in lines do
    if skipping then
      if isBoundary l then
        skipping := false
      else
        continue
    if l.startsWith "theorem " || l.startsWith "private theorem " then
      skipping := true
      count := count + 1
      continue
    out := out.push l
  if count != expected then
    return .error s!"dropTheorems: expected {expected}, found {count}"
  return .ok (String.intercalate "\n" out.toList)

/-- Drop specific top-level candidate/wrapper `def` blocks in `CheckInfer`/`CheckOpenInfer`. -/
private def dropInferWrappers (expected : Nat) (src : String) : Except String String := Id.run do
  let prefixes := [
    "private def inferExprCandidates (",
    "def inferExpr (",
    "private def inferBlockCandidates (",
    "def inferBlock (",
    "private def inferBlockExpectedCandidates (",
    "def inferBlockExpected ("
  ]
  let isStop (l : String) : Bool :=
    let t := lstripLine l
    t.startsWith "/--" || t.startsWith "def " || t.startsWith "private def " || t.startsWith "end"
  let lines := src.splitOn "\n"
  let mut out : Array String := #[]
  let mut pendingBlanks : Array String := #[]
  let mut skipping := false
  let mut count : Nat := 0
  for l in lines do
    if skipping then
      if l.trimAscii.toString.isEmpty then
        pendingBlanks := pendingBlanks.push l
        continue
      if isStop l then
        skipping := false
        for b in pendingBlanks do out := out.push b
        pendingBlanks := #[]
      else
        pendingBlanks := #[]
        continue
    if prefixes.any (fun p => l.startsWith p) then
      skipping := true
      pendingBlanks := #[]
      count := count + 1
      continue
    out := out.push l
  if skipping then
    for b in pendingBlanks do out := out.push b
  if count != expected then
    return .error s!"dropInferWrappers: expected {expected}, found {count}"
  return .ok (String.intercalate "\n" out.toList)

/-- Strip doc comments immediately before another doc comment, `end`, or EOF, asserting exact count. -/
private def stripDanglingDocsExact (expected : Nat) (src : String) (onlyAtEof : Bool := false) : Except String String := Id.run do
  let arr := (src.splitOn "\n").toArray
  let n := arr.size
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut count : Nat := 0
  while i < n do
    if arr[i]!.startsWith "/--" then
      let mut j := i
      while j < n && (arr[j]!.splitOn "-/").length < 2 do
        j := j + 1
      let mut k := j + 1
      while k < n && arr[k]!.trimAscii.toString.isEmpty do
        k := k + 1
      let isEof := k >= n
      let nextIsTarget := !isEof && (arr[k]!.startsWith "/--" || arr[k]!.startsWith "end")
      if (onlyAtEof && isEof) || (!onlyAtEof && (isEof || nextIsTarget)) then
        count := count + 1
        if isEof then out := out.push ""
        i := k
        continue
    out := out.push arr[i]!
    i := i + 1
  if count != expected then
    return .error s!"stripDanglingDocsExact: expected {expected}, found {count}"
  return .ok (String.intercalate "\n" out.toList)

/-- Rewrite `let subOk := LeCertificate.checkAs <args> ||\n <spaces>(certs.logic (child path 3) 0).isSome`. -/
private def rewriteSubOk (src : String) : Except String String := Id.run do
  let arr := (src.splitOn "\n").toArray
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut count : Nat := 0
  while i < arr.size do
    let l0 := arr[i]!
    let tok := "let subOk := LeCertificate.checkAs "
    if (l0.splitOn tok).length > 1 && l0.endsWith " ||" && i + 1 < arr.size then
      let l1 := lstripLine arr[i + 1]!
      if l1 == "(certs.logic (child path 3) 0).isSome" then
        let pfx := (l0.splitOn tok).head!
        let mid := String.intercalate tok (l0.splitOn tok).tail!
        let g1 := (mid.dropEnd 3).toString -- strip " ||"
        out := out.push s!"{pfx}let subDraft := subtypeDraftAs {g1}"
        out := out.push s!"            let subOk := if certs.speculate then subDraft.canInspect else subDraft.progress == Progress.checked || {l1}"
        count := count + 1
        i := i + 2
        continue
    out := out.push l0
    i := i + 1
  if count != 1 then
    return .error s!"rewriteSubOk: expected 1, found {count}"
  return .ok (String.intercalate "\n" out.toList)

/-- Rewrite `let orSubOk := LeCertificate.checkAs <args> ||\n <spaces>Option.isSome (certs.logic (child path 3) 0)`. -/
private def rewriteOrSubOk (src : String) : Except String String := Id.run do
  let arr := (src.splitOn "\n").toArray
  let tok := "let orSubOk := LeCertificate.checkAs "
  let nextTok := "Option.isSome (certs.logic (child path 3) 0)"
  let mut out : Array String := #[]
  let mut i : Nat := 0
  let mut count : Nat := 0
  while i < arr.size do
    let l0 := arr[i]!
    if (l0.splitOn tok).length > 1 && l0.endsWith " ||" && i + 1 < arr.size then
      let l1 := arr[i + 1]!
      let sp := String.ofList (l1.toList.takeWhile (· == ' '))
      let t1 := (l1.drop sp.length).toString
      if !sp.isEmpty && t1.startsWith nextTok then
        let pfx := (l0.splitOn tok).head!
        let mid := String.intercalate tok (l0.splitOn tok).tail!
        let g1 := (mid.dropEnd 3).toString -- strip " ||"
        out := out.push s!"{pfx}let orSubDraft := subtypeDraftAs {g1}"
        out := out.push ("            let orSubOk := if certs.speculate then orSubDraft.canInspect else " ++
          "orSubDraft.progress == Progress.checked || (certs.logic (child path 3) 0).isSome" ++
          (t1.drop nextTok.length).toString)
        count := count + 1
        i := i + 2
        continue
    out := out.push l0
    i := i + 1
  if count != 1 then
    return .error s!"rewriteOrSubOk: expected 1, found {count}"
  return .ok (String.intercalate "\n" out.toList)

private def generateDraftCheck (readSrc : String → IO String) : IO String := do
  let mut lean :=
    "import Benitoite.Release.Refinement.Surface.CertificateScanBase\n" ++
    "import Benitoite.Release.Refinement.Surface.CheckOpen\n\n" ++
    "namespace Benitoite.Release.Refinement.Surface.CertificateScan\n" ++
    "open CheckSubtyping CheckCompare\n\n" ++
    "noncomputable section\n" ++
    "local infixr:35 \" AND \" => Draft.and\n\n"
  let subSrc ← readSrc "CheckSubtyping"
  let mut subtypes ← IO.ofExcept (extractBetween subSrc "mutual\n  def LeCertificate.check (" "theorem LeCertificate.source_supported")
  subtypes ← IO.ofExcept (replaceWords 4 subtypes [
    ("LeCertificate.check", "LeCertificateDraft"),
    ("TelCertificate.check", "TelCertificateDraft"),
    ("TelClosureCertificate.check", "TelClosureCertificateDraft"),
    ("TypeArgsCertificate.check", "TypeArgsCertificateDraft")
  ])
  for (v, fn, exp) in [("c", "LeCertificateDraft", 8), ("d", "LeCertificateDraft", 1),
                       ("t", "TelCertificateDraft", 2), ("cs", "TypeArgsCertificateDraft", 3)] do
    let mut hits : Nat := 0
    for ctx in ["Γ Φ", "(Γ.extend c.source) (Φ.map Pred.lift)"] do
      let old := s!"{v}.check s P {ctx} limit r"
      let c := countSubstr subtypes old
      if c > 0 then
        hits := hits + c
        subtypes := subtypes.replace old s!"{fn} s P {ctx} limit r {v}"
    if hits != exp then
      throw (IO.userError s!"subtypes rewrite for '{v}': expected {exp}, found {hits}")
  subtypes ← IO.ofExcept (replaceExact 1 subtypes "| .dependentFn c => LeCertificateDraft" "| .dependentFn c => TelClosureCertificateDraft")
  subtypes ← IO.ofExcept (replaceExact 1 subtypes
    "rawTelEq s c.target t.source && LeCertificateDraft s P Γ Φ limit r c"
    "rawTelEq s c.target t.source && TelClosureCertificateDraft s P Γ Φ limit r c")
  subtypes ← IO.ofExcept (replaceExact 1 subtypes "proof.checkAt (Γ.extend a) limit" "proofDraft (Γ.extend a) proof limit")
  subtypes ← IO.ofExcept (replaceExact 1 subtypes "proof.checkAt (Γ.extend c.source) limit" "proofDraft (Γ.extend c.source) proof limit")
  lean := lean ++ (← IO.ofExcept (draftChecks subtypes 4 0)) ++
    "\ndef subtypeDraftAs (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)\n" ++
    "    (limit : Nat) (a b : Ty) (c : LeCertificate) (r : Reading := .runtime) : Draft :=\n" ++
    "  rawTyEq s a c.source AND rawTyEq s b c.target AND LeCertificateDraft s P Γ Φ limit r c\n\n" ++
    "def subtype (q : Check.Input) (Γ : Ctx) (Φ : List Pred) (h : Check.Hints) (i : Nat) (a b : Ty) : Draft :=\n" ++
    "  subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps a b (h.le i)\n\n" ++
    "def joins (q : Check.Input) (Γ : Ctx) (Φ : List Pred) (cs : List LeCertificate) : Draft :=\n" ++
    "  Draft.all (cs.map fun c =>\n" ++
    "    let draft := LeCertificateDraft q.formation.atoms q.D.core Γ Φ q.proofSteps q.reading c\n" ++
    "    let draft := {draft with obligations := draft.observations.map (·.query.key, .join)}\n" ++
    "    if draft.progress == .pending then {draft with pendingJoins := draft.pendingKeys} else draft)\n\n" ++
    "def factsEntailed (Γ : Ctx) (limit : Nat) (premise goals : List Pred) : List LogicCertificate → Draft\n" ++
    "  | [] => (goals.isEmpty : Bool)\n" ++
    "  | c :: cs => match goals with\n" ++
    "    | [] => (false : Bool)\n" ++
    "    | p :: ps => proofDraft Γ c limit premise p AND factsEntailed Γ limit premise ps cs\n\n"
  for (pfx, target) in [("", "Closed"), ("Open", "Opened")] do
    let base := "Check" ++ pfx
    let argBase := base ++ "Arguments"
    let interpBase := base ++ "Interpolation"
    let checkBase := if pfx.isEmpty then "CheckNoRangeClauses" else base
    -- 1. Arguments
    let argsSrc ← readSrc argBase
    lean := lean ++ s!"namespace {target}\nopen Check CheckArguments {argBase}\n\n"
    let gs1 ← IO.ofExcept (extractBetween argsSrc "mutual\n  def arg (" "mutual\n  theorem arg_sound")
    let gs2 ← IO.ofExcept (extractBetween argsSrc "def valsTys (" "theorem valsTys_sound")
    let gs3 ← IO.ofExcept (extractBetween argsSrc "def valsTel (" "theorem valsTel_sound")
    let mut gs := gs1 ++ "\n\n" ++ gs2 ++ "\n\n" ++ gs3
    gs ← IO.ofExcept (proofDraftSub 2 gs)
    gs ← IO.ofExcept (replaceExact 4 gs "LeCertificate.checkAs" "subtypeDraftAs")
    lean := lean ++ (← IO.ofExcept (draftChecks gs 5 0)) ++ s!"\n\nend {target}\n\n"
    -- 2. Interpolation
    lean := lean ++ s!"namespace {target}Interpolation\nopen Check CheckArguments\n\n"
    let intsSrc ← readSrc interpBase
    let mut interp ← IO.ofExcept (extractBetween intsSrc "def checkSpreadAt (" "theorem checkSpreadAt_sound")
    interp ← IO.ofExcept (replaceHLe0CheckAs 4 interp)
    if !pfx.isEmpty then
      interp ← IO.ofExcept (replaceWords 10 interp [
        (s!"{argBase}.valsTys", s!"{target}.valsTys"),
        (s!"{argBase}.valsTel", s!"{target}.valsTel"),
        (s!"{argBase}.elems", s!"{target}.elems")
      ])
      interp ← IO.ofExcept (replaceWords 8 interp [("annotation", "CheckOpen.annotation")] (forbidDotBefore := true) (requireAfter := some " "))
    else
      interp ← IO.ofExcept (replaceWords 10 interp [
        ("valsTys", s!"{target}.valsTys"),
        ("valsTel", s!"{target}.valsTel"),
        ("elems", s!"{target}.elems")
      ] (forbidDotBefore := true) (requireAfter := some " q.formation"))
    interp ← IO.ofExcept (transformSpreadMiddle interp)
    interp ← IO.ofExcept (draftChecks interp 4 9)
    interp ← IO.ofExcept (replaceExact 4 interp "(q : Input)" "(q : Check.Input)")
    lean := lean ++ interp ++ s!"\n\nend {target}Interpolation\n\n"
    -- 3. Check
    lean := lean ++ s!"namespace {target}\nopen Check {base}Try\n\n"
    let checkText ← readSrc checkBase
    let mut check ← IO.ofExcept (extractBetween checkText "def valsTys (" "mutual\n  def checkExprAt")
    if pfx.isEmpty then
      check ← IO.ofExcept (extractBetween check "def valsTys (" "def covers (")
    check ← IO.ofExcept (renameTopDefsHinted 2 check)
    check ← IO.ofExcept (replaceWords 2 check [
      (s!"{argBase}.valsTys", s!"{target}.valsTys"),
      (s!"{argBase}.valsTel", s!"{target}.valsTel"),
      (s!"{argBase}.elems", s!"{target}.elems")
    ])
    check := check ++ "\n\n" ++ (← IO.ofExcept (extractBetween checkText "mutual\n  def checkExprAt" "\nattribute [local simp]"))
    check ← IO.ofExcept (replaceWords 39 check [
      ("valsTys", "hintedvalsTys"), ("valsTel", "hintedvalsTel")
    ] (forbidDotBefore := true) (requireAfter := some " "))
    check ← IO.ofExcept (replaceWords 2 check [
      ("checkSpreadAt", s!"{target}Interpolation.checkSpreadAt"),
      ("checkJoinAt", s!"{target}Interpolation.checkJoinAt"),
      ("checkJoinPartsAt", s!"{target}Interpolation.checkJoinPartsAt"),
      ("checkInterpAt", s!"{target}Interpolation.checkInterpAt")
    ] (forbidDotBefore := true) (requireAfter := some " "))
    check ← IO.ofExcept (replaceExact 11 check "factsEntailedAt (Γ.extend t)" "CertificateScan.factsEntailed (Γ.extend t)")
    check ← IO.ofExcept (rewriteIfFact check)
    if !pfx.isEmpty then
      check ← IO.ofExcept (replaceWords 88 check [
        ("annotation", "CheckOpen.annotation"), ("head", "CheckOpen.head")
      ] (forbidDotBefore := true) (requireAfter := some " q "))
    check ← IO.ofExcept (replaceWords 39 check [("subtype", "CertificateScan.subtype")] (forbidDotBefore := true) (requireAfter := some " q "))
    check ← IO.ofExcept (proofDraftSub 4 check)
    check ← IO.ofExcept (rewriteCheckBranches check)
    check ← IO.ofExcept (rewriteAfterIfFact check)
    check ← IO.ofExcept (replaceExact 2 check
      "allChecks [checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc"
      ("allChecks [joins q Γ Φ (h.subtypes.drop 1),\n" ++
       "            checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc"))
    check ← IO.ofExcept (replaceExact 1 check
      "allChecks [checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body a eb gb"
      ("allChecks [joins q Γ Φ h.subtypes,\n" ++
       "            checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body a eb gb"))
    check ← IO.ofExcept (draftChecks check 9 (if pfx.isEmpty then 74 else 75))
    check ← IO.ofExcept (replaceExact 9 check "(q : Input)" "(q : Check.Input)")
    check ← IO.ofExcept (rewriteAfterJoinsAndArgs check)
    lean := lean ++ check ++ s!"\n\nend {target}\n\n"
  lean ← IO.ofExcept (replaceAndOps 143 lean)
  lean := lean ++ "end\nend Benitoite.Release.Refinement.Surface.CertificateScan\n"
  return lean

private def generateDraftInfer (readSrc : String → IO String) : IO String := do
  let mut lean :=
    "import Benitoite.Release.Refinement.Surface.CertificateDraftCheck\n\n" ++
    "namespace Benitoite.Release.Refinement.Surface.CertificateScan\n\n" ++
    "noncomputable section\n" ++
    "namespace Inference\n" ++
    "open CheckInfer CheckArguments CheckSubtyping CheckCompare\n"
  let certSrc ← readSrc "CheckInferCertificates"
  let s1 ← IO.ofExcept (extractBetween certSrc "mutual\n  private def tyNodes" "private def BinaryQueries")
  lean := lean ++ (← IO.ofExcept (replaceExact 2 s1 "logicProofAt certs" "taggedProofWithAt certs")) ++ "\n\n"
  let s2 ← IO.ofExcept (extractBetween certSrc "mutual\n  private def valueDictionary" "/-- 位置ごとの期待型")
  lean := lean ++ (← IO.ofExcept (replaceExact 2 s2 "logicProofAt certs" "taggedProofWithAt certs")) ++ "\n\n"
  lean := lean ++ (← IO.ofExcept (extractBetween certSrc "def inferValsTys (" "def argumentValuePath"))
  lean ← IO.ofExcept (stripDanglingDocsExact 1 lean (onlyAtEof := true))
  lean ← IO.ofExcept (replaceExact 10 lean "(certs : Certificates)" "(certs : Source)")
  lean := lean ++ "\n\nend Inference\n\n"
  for (name, ns) in [("CheckInfer", "Closed"), ("CheckOpenInfer", "Opened")] do
    let src ← readSrc name
    let stopMarker := if ns == "Closed" then "/-- 従来の候補が独立検査を通る" else "theorem inferBlockExpected_legacy"
    let mut contents ← IO.ofExcept (extractBetween src "open Check " stopMarker)
    contents ← IO.ofExcept (dropTheorems 14 contents)
    -- Replace first line `open Check ...`
    match contents.splitOn "\n" with
    | _ :: rest => contents := "open Check CheckArguments CheckSubtyping CheckCompare\n" ++ String.intercalate "\n" rest
    | [] => throw (IO.userError s!"empty contents for {name}")
    -- Replace line `open CheckValueBinding`
    let mut foundOvb : Nat := 0
    let mut linesOvb : Array String := #[]
    for ln in contents.splitOn "\n" do
      if ln == "open CheckValueBinding" then
        foundOvb := foundOvb + 1
        linesOvb := linesOvb.push "open CheckValueBinding"
        linesOvb := linesOvb.push "open CheckInfer hiding inferLe inferArg inferElems inferValsTys inferValsTel coerceExpr coerceBlock bindValue"
        linesOvb := linesOvb.push "open Inference"
      else
        linesOvb := linesOvb.push ln
    if foundOvb != 1 then throw (IO.userError s!"open CheckValueBinding in {name}: expected 1, found {foundOvb}")
    contents := String.intercalate "\n" linesOvb.toList
    contents ← IO.ofExcept (dropInferWrappers (if ns == "Closed" then 6 else 2) contents)
    -- `private def inferBlockExpectedFuel ` -> `def inferBlockExpectedFuel `
    let mut foundFuel : Nat := 0
    let mut linesFuel : Array String := #[]
    for ln in contents.splitOn "\n" do
      if ln.startsWith "private def inferBlockExpectedFuel " then
        foundFuel := foundFuel + 1
        linesFuel := linesFuel.push ((ln.drop "private ".length).toString)
      else
        linesFuel := linesFuel.push ln
    if foundFuel != 1 then throw (IO.userError s!"inferBlockExpectedFuel in {name}: expected 1, found {foundFuel}")
    contents := String.intercalate "\n" linesFuel.toList
    contents ← IO.ofExcept (replaceExact 7 contents "logicProofAt certs" "taggedProofWithAt certs")
    contents ← IO.ofExcept (replaceExact 3 contents
      "CheckInfer.Result (Ty × List LogicCertificate)"
      "CheckInfer.Result (Ty × List LeCertificate)")
    contents ← IO.ofExcept (replaceExact 1 contents
      "if LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab then .ok (b, [])"
      ("let forward := subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab\n" ++
       "  if forward.progress == .checked then .ok (b, [ab])"))
    contents ← IO.ofExcept (replaceExact 1 contents
      "if LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps b a ba then .ok (a, [])"
      ("let reverse := subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps b a ba\n" ++
       "    let observedForward := if certs.speculate && forward.hasQueryFailure then [ab] else []\n" ++
       "    if reverse.progress == .checked then .ok (a, observedForward ++ [ba])"))
    contents ← IO.ofExcept (replaceExact 1 contents
      "if certs.bindingMode == .related && rawTyEq q.formation.atoms a.core b.core then .ok (a.core, []) else"
      ("let observedReverse := if certs.speculate && reverse.hasQueryFailure then [ba] else []\n" ++
       "      if certs.speculate && forward.progress == .pending then .ok (b, ab :: observedReverse)\n" ++
       "      else if certs.speculate && reverse.progress == .pending then .ok (a, observedForward ++ [ba])\n" ++
       "      else\n" ++
       "      let observed := observedForward ++ observedReverse\n" ++
       "      if certs.bindingMode == .related && rawTyEq q.formation.atoms a.core b.core then .ok (a.core, observed) else"))
    contents ← IO.ofExcept (replaceExact 1 contents "let observed := CheckDiagnostics.leQueries ab ++ CheckDiagnostics.leQueries ba" "")
    contents ← IO.ofExcept (replaceExact 2 contents "proofLists := hints.proofLists ++ [observed]" "subtypes := hints.subtypes ++ observed")
    contents ← IO.ofExcept (replaceExact 2 contents "proofLists := [observed]" "subtypes := observed")
    contents ← IO.ofExcept (replaceExact 1 contents "let c := proof goal index"
      "let c := taggedProofWithAt {certs with obligation := .branchFact} (Γ.extend t) premise path index (goal.shiftV 1 0)")
    contents ← IO.ofExcept (replaceExact 1 contents
      "| .rejected | .unknown (some .stepsExhausted) => if (certs.logic path index).isSome then facts ++ [(goal, c)] else facts"
      "| .rejected | .unknown (some .stepsExhausted) => if externalState c == .supplied || (certs.speculate && externalState c == .absent) then facts ++ [(goal, c)] else facts")
    contents ← IO.ofExcept (replaceExact 1 contents "| none => inferLe q certs Γ rf' (child path 3)"
      "| none => inferLe q ({certs with obligation := .andSubtype} : Source) Γ rf' (child path 3)")
    contents ← IO.ofExcept (rewriteSubOk contents)
    contents ← IO.ofExcept (replaceExact 1 contents
      "| none => taggedProofWithAt certs Γ (Γ.factsWith q.reading ++ Φ) (child path 2) 0 falseGoal"
      "| none => taggedProofWithAt {certs with obligation := .andFalse} Γ (Γ.factsWith q.reading ++ Φ) (child path 2) 0 falseGoal")
    contents ← IO.ofExcept (replaceExact 1 contents
      "| .rejected | .unknown (some .stepsExhausted) => (certs.logic (child path 2) 0).isSome"
      "| .rejected | .unknown (some .stepsExhausted) => externalState falseProof == .supplied || (certs.speculate && externalState falseProof == .absent)")
    -- The refined `or` version in a condition records its queries with the same marks as the `and` version.
    contents ← IO.ofExcept (replaceExact 1 contents "| none => inferLe q certs Γ rn (child path 3)"
      "| none => inferLe q ({certs with obligation := .andSubtype} : Source) Γ rn (child path 3)")
    contents ← IO.ofExcept (rewriteOrSubOk contents)
    contents ← IO.ofExcept (replaceExact 1 contents
      "| none => taggedProofWithAt certs Γ (Γ.factsWith q.reading ++ Φ) (child path 2) 0 trueGoal"
      "| none => taggedProofWithAt {certs with obligation := .andFalse} Γ (Γ.factsWith q.reading ++ Φ) (child path 2) 0 trueGoal")
    contents ← IO.ofExcept (replaceExact 1 contents
      ("let trueOk : Bool := match trueProof.result q.proofSteps (Γ.factsWith q.reading ++ Φ) trueGoal with\n" ++
       "              | .rejected | .unknown (some .stepsExhausted) => Option.isSome (certs.logic (child path 2) 0)")
      ("let trueOk : Bool := match trueProof.result q.proofSteps (Γ.factsWith q.reading ++ Φ) trueGoal with\n" ++
       "              | .rejected | .unknown (some .stepsExhausted) => externalState trueProof == .supplied || (certs.speculate && externalState trueProof == .absent)"))
    -- The query of q in an `if` without `else` falls back to passing no fact; the scan records it speculatively.
    contents ← IO.ofExcept (replaceExact 1 contents
      ("let factOk : Bool := match proof.result q.proofSteps (Γ.factsWith q.reading ++ fn) u with\n" ++
       "              | .rejected | .unknown (some .stepsExhausted) => Option.isSome (certs.logic (child path 2) 0)")
      ("let factOk : Bool := match proof.result q.proofSteps (Γ.factsWith q.reading ++ fn) u with\n" ++
       "              | .rejected | .unknown (some .stepsExhausted) => externalState proof == .supplied || (certs.speculate && externalState proof == .absent)"))
    contents ← IO.ofExcept (replaceExact 1 contents "fun target allowed => .node rule\n"
      "fun target _allowed => .node rule\n" (firstOnly := true))
    contents ← IO.ofExcept (stripDanglingDocsExact 4 contents (onlyAtEof := false))
    contents := contents ++
      "\n\ndef draftWith (q : Check.Input) (certs : Certificates) (rows : List Bool)\n" ++
      "    (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat)\n" ++
      "    (body : Block) (a : Ty) (e : Eff) : CheckInfer.Result Draft := do\n" ++
      "  let synth ← inferBlockExpectedFuel (4 * blockNodes body + 4) q certs rows [] C Γ Φ (some a) .tail path body a e\n" ++
      s!"  return {ns}.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e\n" ++
      "    (CheckFinite.guide q.formation.atoms synth.guide)\n"
    contents ← IO.ofExcept (replaceExact 34 contents "(certs : Certificates)" "(certs : Source)")
    contents := contents ++
      "\n\ndef draft (q : Check.Input) (certs : Certificates) (rows : List Bool)\n" ++
      "    (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat)\n" ++
      "    (body : Block) (a : Ty) (e : Eff) : CheckInfer.Result Draft :=\n" ++
      "  draftWith q {toCertificates := certs} rows C Γ Φ path body a e\n"
    lean := lean ++ s!"namespace {ns}Infer\n\n" ++ rstripStr contents ++ s!"\n\nend {ns}Infer\n\n"
  lean := lean ++ "end\nend Benitoite.Release.Refinement.Surface.CertificateScan\n"
  return lean

private def finalizeGenerated (source : String) : Except String String := do
  match source.splitOn "\n\n" with
  | [] | [_] => throw "missing header insertion boundary"
  | head :: rest =>
    let withHeader := head ++ headerComment ++ "\n\n" ++ String.intercalate "\n\n" rest
    let lines := withHeader.splitOn "\n"
    -- drop trailing empty element if source ended with '\n'
    let trimmed := match lines.reverse with
      | "" :: r => r.reverse
      | _ => lines
    return String.intercalate "\n" (trimmed.map rstripLine) ++ "\n"

/--
Generate or verify (`--check`) `CertificateDraftCheck.lean` and `CertificateDraftInfer.lean`
with exact byte-for-byte comparison against the checked-in files.
Optional `surfaceDirOverride?` overrides the surface source directory (used to verify that
mutations to `CheckInfer.lean` are rejected by replacement count).
-/
def runGenCertScan (roots : RepoRoots) (checkOnly : Bool)
    (surfaceDirOverride? : Option System.FilePath := none) : IO UInt32 := do
  let surfaceDir := surfaceDirOverride?.getD (roots.formal / "Benitoite" / "Release" / "Refinement" / "Surface")
  let readSrc (name : String) : IO String :=
    IO.FS.readFile (surfaceDir / s!"{name}.lean")
  try
    let checkRaw ← generateDraftCheck readSrc
    let inferRaw ← generateDraftInfer readSrc
    let files := [
      ("CertificateDraftCheck.lean", ← IO.ofExcept (finalizeGenerated checkRaw)),
      ("CertificateDraftInfer.lean", ← IO.ofExcept (finalizeGenerated inferRaw))
    ]
    for (name, generated) in files do
      let path := surfaceDir / name
      if checkOnly then
        let existing ← IO.FS.readFile path
        if existing != generated then
          let eLines := (existing.splitOn "\n").toArray
          let gLines := (generated.splitOn "\n").toArray
          let mut diffLine : Nat := 0
          while diffLine < min eLines.size gLines.size && eLines[diffLine]! == gLines[diffLine]! do
            diffLine := diffLine + 1
          let ePreview := if diffLine < eLines.size then eLines[diffLine]! else "<EOF>"
          let gPreview := if diffLine < gLines.size then gLines[diffLine]! else "<EOF>"
          throw (IO.userError s!"{name} differs from generated rules at line {diffLine + 1}:\n  existing:  {ePreview}\n  generated: {gPreview}")
      else
        IO.FS.writeFile path generated
    if checkOnly then
      IO.println "certificate scan rules: byte-for-byte identical to generated rules (CertificateDraftCheck.lean, CertificateDraftInfer.lean)"
    else
      IO.println "certificate scan rules: regenerated CertificateDraftCheck.lean and CertificateDraftInfer.lean"
    return 0
  catch e =>
    if checkOnly then
      (← IO.getStderr).putStrLn s!"gen-cert-scan: {e}"
      return 1
    else
      throw e


/-- `gen-cert-scan` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveFormalOnlyRoots
  let surfOv ← cliOptAbsOpt args "--surface-dir"
  runGenCertScan roots (cliHasFlag args "--check") surfOv

end FormalPlan.CertScanGen
