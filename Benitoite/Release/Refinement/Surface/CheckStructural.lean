import Benitoite.Release.Refinement.Surface.CheckPropositional
import Benitoite.Release.Refinement.ReadingFacts

/-!
# 条件の位置の版の構造的な証明書

条件の位置の篩付きの `and`・`or` の版の型は、事実ごとの選言の連言
`Boolean{v | (not A or F1) and … and (not A or Fn)}`（`A` は `v = true`。`or` の版は `A or Gi`）である。
版の事実、右辺から版の型への部分型、`false`・`true` の篩を、前提の探索をせずに既存の構成子で組む。
関係の無い前提は `discard`・`discardTodo` で一つずつ捨て、残す前提と結論の否定だけを否定標準形の順に開く。
証明書の操作列は空であり、利用者の上限を使わない（反射的な束縛の `account := false` と同じ扱い）。
組めないときは `none` を返し、呼出側は従来の照会に戻る。検査は既存の証明書の検査器が行う
（設計書 01-12「Surface checking and acceptance with refinements」）。
-/
namespace Benitoite.Release.Refinement.Surface.CheckStructural
open CheckSubtyping CheckCompare

/-- 版の型の篩の項。事実 `Fi` は外側の文脈の番号で書き、篩の束縛の下へ一つ移す。 -/
def versionConjuncts (left : Pred) (facts : List Pred) : List Pred :=
  facts.map fun fact => .or left (fact.shiftV 1 0)

/-- 版の型の篩。`left` は and の版で `not (v = true)`、or の版で `v = true` である。 -/
def versionPred (left : Pred) (facts : List Pred) : Pred :=
  Pred.ofConjuncts (versionConjuncts left facts)

def andLeft : Pred := .not (boolCond (.var 0) true)
def orLeft : Pred := boolCond (.var 0) true

/-- 否定。`not Q` の否定は `Q` にする。 -/
def negateFact : Pred → Pred
  | .not q => q
  | q => .not q

/-- 篩 `p` を値 `value` で開いた事実。比較の型付けの規則が付ける同値の篩
`(v = true and P) or (not (v = true) and not P)`（`predicateIff (boolCond (var 0) true) P`）は、
極性で簡約して真なら `P`、偽なら `P` の否定（`negateFact`）にする。そのほかは `p.open value` である。
事実の列の形は規則が縛らず、簡約した事実も前提から導けることを証明書で示す。 -/
def openFact (p : Pred) (value : Bool) : Pred :=
  match p with
  | .or (.and a body) (.and (.not a') (.not body')) =>
      if predEq a orLeft && predEq a' orLeft && predEq body body' then
        let opened := body.open (.boolean value)
        if value then opened else negateFact opened
      else p.open (.boolean value)
  | _ => p.open (.boolean value)

-- 偽の枝の事実の形を固定する。整数の `<>` の偽の枝は `a = b`（`not Q` の否定は `Q`）、
-- 文字列の `=` の偽の枝は `not (a = b)` である（篩の束縛の下の `var 1` は開いた後の `var 0`）。
#guard predEq (openFact (.or (.and orLeft (.not (.eq (.var 1) (.integer 0))))
    (.and (.not orLeft) (.not (.not (.eq (.var 1) (.integer 0)))))) false)
  (.eq (.var 0) (.integer 0))
#guard predEq (openFact (.or (.and orLeft (.compare .string .eq (.var 1) (.var 2)))
    (.and (.not orLeft) (.not (.compare .string .eq (.var 1) (.var 2))))) false)
  (.not (.compare .string .eq (.var 0) (.var 1)))

/-- 反証の作業の項目。`spine` は平らにした前提の残り（`Pred.ofConjuncts` の右に入れ子の連言）である。 -/
private inductive Item where
  | node (formula : NNF) (keep : Bool)
  | spine (premises : List Pred)

private def predNodes : Pred → Nat
  | .and p q | .or p q => 1 + predNodes p + predNodes q
  | .not p => 1 + predNodes p
  | _ => 1

private def discards : Nat → Certificate → Certificate
  | 0, c => c
  | n+1, c => .discard (discards n c)

/-- 同じ真偽の項の `t = b` と `t = c`（`b ≠ c`）を登録済みの補題で閉じる（`CheckPropositional` と同じ形）。 -/
private def booleanApart (p q : Pred) (i j count : Nat) : Option Refutation :=
  match p, q with
  | .compare .boolean .eq t (.boolean b), .compare .boolean .eq u (.boolean c) =>
      if termEq t u && b != c then
        some (.builtin ⟨.not (.and p q), .booleanApart, [t], []⟩
          (.cases (.consume (.closeAtom i count)) (.consume (.closeAtom j count))))
      else none
  | _, _ => none

private def boolEq? : NNF → Option (Term × Term × Bool)
  | .literal (.compare .boolean .eq a b) negative => some (a, b, negative)
  | _ => none

private def eqB (a b : Term) : Pred := .compare .boolean .eq a b

/-- 正の事実 `i`（`x = y`）を `target` を左に置く向きで次へ渡す。逆向きなら登録済みの補題
`scalarOrder` の `eqSymm` で向きを替える。`k` は事実の位置と、次に足す事実の位置を受ける。 -/
private def orient (i : Nat) (x y target : Term) (count : Nat)
    (k : Nat → Nat → Option Refutation) : Option Refutation :=
  if termEq x target then k i count
  else if termEq y target then do
    let r ← k count (count + 1)
    pure (.builtin ⟨BuiltinSchema.implies (eqB x y) (eqB y x), .scalarOrder, [x, y, y], []⟩
      (.cases (.consume (.closeAtom i count)) (.consume r)))
  else none

/-- 否定の事実 `n`（`s = u`）を、`a` と `s` を結ぶ正の事実 `i1` と `a` と `u` を結ぶ正の事実 `i2` から
`eqTrans` で閉じる（`v = t` の前提と `v = true` から `true = t` を出す形）。 -/
private def chain (count n : Nat) (s u a : Term) (i1 : Nat) (x1 y1 : Term) (i2 : Nat) (x2 y2 : Term) :
    Option Refutation :=
  orient i1 x1 y1 s count fun j1 c1 =>
    orient i2 x2 y2 a c1 fun j2 c2 =>
      some (.builtin ⟨BuiltinSchema.implies (.and (eqB s a) (eqB a u)) (eqB s u), .scalarOrder, [s, a, u], []⟩
        (.cases (.cases (.consume (.closeAtom j1 c2)) (.consume (.closeAtom j2 c2)))
          (.consume (.closeAtom c2 n))))

private def other (x y t : Term) : Option Term :=
  if termEq x t then some y else if termEq y t then some x else none

private def isConstant : Term → Bool
  | .boolean _ => true
  | _ => false

/-- 真偽の等号だけで閉じる。否定の事実 `s = u` を、共通の項を持つ二つの正の事実の `eqTrans` で閉じるか、
否定の事実 `a = d`（`d` は定数）があれば、`a` の網羅（`booleanApart` の候補 `a = true or a = false`）で
場合を分け、`a = d` の枝はその否定の事実で、`a = !d` の枝はその事実を足した `eqTrans` で閉じる。
探索は一段だけである。 -/
private def booleanChain (facts : List NNF) : Option Refutation :=
  let count := facts.length
  let eqs := facts.zipIdx.filterMap fun (f, i) => (boolEq? f).map fun (a, b, neg) => (i, a, b, neg)
  let negs := eqs.filter fun e => e.2.2.2
  let direct (pos : List (Nat × Term × Term × Bool)) (next n : Nat) (s u : Term) : Option Refutation :=
    pos.findSome? fun (i1, x1, y1, _) => (other x1 y1 s).bind fun a =>
      if isConstant a && isConstant s then none else
      pos.findSome? fun (i2, x2, y2, _) =>
        if i2 == i1 then none else
        match other x2 y2 a with
        | some w => if termEq w u then chain next n s u a i1 x1 y1 i2 x2 y2 else none
        | none => none
  let pos := eqs.filter fun e => !e.2.2.2
  let plain := negs.findSome? fun (n, s, u, _) => direct pos count n s u
  plain.orElse fun _ => negs.findSome? fun (m, a, d, _) =>
    match d with
    | .boolean d =>
      if isConstant a then none else
      let c := !d
      let pos' := pos ++ [(count, a, .boolean c, false)]
      (negs.findSome? fun (n, s, u, _) => if n == m then none else direct pos' (count + 1) n s u).map
        fun close =>
          let hit := Refutation.consume (.closeAtom count m)
          .builtin ⟨.or (eqB a (.boolean true)) (eqB a (.boolean false)), .booleanApart, [a], []⟩
            (if c then .cases (.consume close) hit else .cases hit (.consume close))
    | _ => none

private def neB (a b : Term) : Pred := .compare .boolean .ne a b

/-- 真偽の `<>` の事実を、登録済みの補題 `compareComplement` で等号の形に替えてから `booleanChain` で閉じる。
正の `a <> b` には否定の `a = b` を、否定の `a <> b` には正の `a = b` を足す（補題の葉の `cases` の
片方は元の事実で閉じる）。 -/
private def booleanNe (facts : List NNF) : Option Refutation :=
  let nes := facts.zipIdx.filterMap fun (f, i) => match f with
    | .literal (.compare .boolean .ne a b) negative => some (i, a, b, negative)
    | _ => none
  go nes facts
where
  go : List (Nat × Term × Term × Bool) → List NNF → Option Refutation
    | [], facts => booleanChain facts
    | (i, a, b, false) :: rest, facts =>
        let count := facts.length
        (go rest (facts ++ [.literal (eqB a b) true])).map fun r =>
          .builtin ⟨BuiltinSchema.implies (neB a b) (.not (eqB a b)), .compareComplement, [a, b], []⟩
            (.cases (.consume (.closeAtom i count)) (.consume r))
    | (i, a, b, true) :: rest, facts =>
        let count := facts.length
        (go rest (facts ++ [.literal (eqB a b) false])).map fun r =>
          .builtin ⟨BuiltinSchema.implies (.not (eqB a b)) (neB a b), .compareComplement, [a, b], []⟩
            (.cases (.consume r) (.consume (.closeAtom count i)))

/-- 位置 `j` に足した事実で枝を閉じる。同じ原子の肯定と否定、閉じた原子、真偽の相異、
真偽の等号の一段の連鎖（`booleanChain`。真偽の `<>` は `booleanNe` で等号に替える）、
一つの一次の事実の矛盾、符号の逆の二つの一次の事実の和だけを調べる。 -/
private def closeWith (n : Nat) (facts : List NNF) (j : Nat) : Option Refutation :=
  let count := facts.length
  match facts[j]? with
  | some (.literal p negative) =>
    let pair := facts.zipIdx.findSome? fun (f, i) => match f with
      | .literal q other =>
          if i != j && other != negative && predEq p q then
            some (if negative then .closeAtom i j else .closeAtom j i)
          else none
      | _ => none
    let goal := if negative then p else .not p
    let closed : Option Refutation := if goal.closedTrue then
        some (.builtin ⟨goal, .closed, [], []⟩
          (.consume (if negative then .closeAtom count j else .closeAtom j count)))
      else none
    let boolean := if negative then none else facts.zipIdx.findSome? fun (f, i) => match f with
      | .literal q false => if i != j then booleanApart q p i j count else none
      | _ => none
    pair.orElse fun _ => closed.orElse fun _ => boolean.orElse fun _ => booleanNe facts
  | some (.linear _) =>
    if CertificateKernel.closeLinear facts j then some (.closeLinear j) else
    facts.zipIdx.findSome? fun (f, i) => match f with
      | .linear _ =>
          if i == j then none else
          match linearCombination n facts [(i, 1), (j, 1)] with
          | some sum =>
              if CertificateKernel.closeLinear [.linear sum] 0 then
                some (.derive (.combine [(i, 1), (j, 1)] sum) (.closeLinear count))
              else none
          | none => none
      | _ => none
  | _ => none

/-- 核の `refute` と同じ順で作業の列を処理する。残さない前提は `discardTodo` で捨てる。 -/
private def run (keys : KeyTable) (select : Pred → Bool) :
    Nat → List Item → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel+1, todo, facts => match todo with
    | [] => none
    | .spine [] :: rest => (run keys select fuel rest facts).map .consume
    | .spine [p] :: rest => do
        let q ← if select p then normalize keys p false else some .truth
        run keys select fuel (.node q (select p) :: rest) facts
    | .spine (p :: ps) :: rest => do
        let q ← if select p then normalize keys p false else some .truth
        (run keys select fuel (.node q (select p) :: .spine ps :: rest) facts).map .consume
    | .node f keep :: rest =>
      if !keep then (run keys select fuel rest facts).map .discardTodo else
      match f with
      | .truth => (run keys select fuel rest facts).map .consume
      | .falsity => some (.consume (.closeLinear 0))
      | .and a b => (run keys select fuel (.node a true :: .node b true :: rest) facts).map .consume
      | .or a b => do
          let l ← run keys select fuel (.node a true :: rest) facts
          let r ← run keys select fuel (.node b true :: rest) facts
          pure (.cases l r)
      | .linear _ | .literal _ _ =>
          let next := facts ++ [f]
          match closeWith keys.length next facts.length with
          | some c => some (.consume c)
          | none => (run keys select fuel rest next).map .consume

/-- 前提の列 `Φ`（検査が読む平らな列）のうち `select` の前提と結論の否定だけを開く反証。
検査に通るものだけを返す。 -/
def refuteWith (select : Pred → Bool) (Φ : List Pred) (goal : Pred) : Option Certificate := do
  let ps := Φ.flatMap Pred.conjuncts
  let keys := (Pred.ofConjuncts ps).linearKeys ++ goal.linearKeys
  let ng ← normalize keys goal true
  let kept := (ps.filter select).foldl (fun n p => n + predNodes p) 0
  let fuel := 2 * ps.length + 3 * (kept + predNodes goal) + 8
  let r ← run keys select fuel [.spine ps, .node ng true] []
  let c := Certificate.refute (.consume r)
  if c.check [] .empty [] Φ goal then some c else none

/-- 操作列の無い論理の証明書。利用者の上限を使わず、照会の鍵を持たない。診断の分類が読む印
`structural` を付ける。 -/
def structural (c : Certificate) : LogicCertificate := {certificate := c, actions := [], structural := true}

/-- 版の事実。前提の版の篩の項 `left or goal` を `cases` で開き、右は `use`、
左は `left` と前提の `boolCond (var 0) value` を反証で閉じる。 -/
def versionFact (left : Pred) (value : Bool) (premises : List Pred) (goal : Pred) :
    Option LogicCertificate := do
  let ps := (Pred.ofConjuncts premises).conjuncts
  let i ← ps.findIdx? (predEq · (.or left goal))
  let cond := boolCond (.var 0) value
  let refutation ← refuteWith (fun p => predEq p left || predEq p cond) (left :: ps.drop (i+1)) goal
  let c := discards i (.cases refutation (.use 0))
  if CertificateKernel.check [] .empty [] (Pred.ofConjuncts premises) goal c then some (structural c) else none

/-- 葉の事実（条件の篩を値で開いた事実）。前提のうち条件の値の自己の事実 `sources` の項と
`boolCond (var 0) value` だけを残す反証で閉じる。 -/
def leafFact (sources : List Pred) (value : Bool) (premises : List Pred) (goal : Pred) :
    Option LogicCertificate :=
  let cond := boolCond (.var 0) value
  let kept := sources.flatMap Pred.conjuncts
  (refuteWith (fun p => predEq p cond || kept.any (predEq p)) premises goal).map structural

/-- 前提を使わずに閉じる結論（`false`・`true` を版の篩で開いた述語）。 -/
def closedVersion (premises : List Pred) (goal : Pred) : Option LogicCertificate :=
  (refuteWith (fun _ => false) (Pred.ofConjuncts premises).conjuncts goal).map structural

/-- 版の篩の一つの項 `left or C`。同じ項が前提にあれば `use`、なければ `C` の元の前提
（`C` の連言の各項、又は右辺の型の篩 `sources`）だけを残す反証で閉じる。 -/
private def conjunctProof (ps sources : List Pred) (c : Pred) : Option Certificate :=
  match ps.findIdx? (predEq · c) with
  | some i => some (.use i)
  | none =>
    let inner := match c with | .or _ inner => inner.conjuncts | _ => []
    (refuteWith (fun p => inner.any (predEq p)) ps c).orElse fun _ =>
      refuteWith (fun p => sources.any (predEq p)) ps c

/-- 連言の結論を項ごとに分けて `andGoal` で結ぶ。 -/
private def conjunctsProof (prove : Pred → Option Certificate) : List Pred → Option Certificate
  | [] => none
  | [c] => prove c
  | c :: d :: more => do
      let l ← prove c
      let r ← conjunctsProof prove (d :: more)
      pure (Certificate.andGoal c (Pred.ofConjuncts (d :: more)) l r)

private def toBoolean : Ty → Option LeCertificate
  | .base .boolean => some (.refl (.base .boolean))
  | .refined a p => (toBoolean a).map (.trans (.forget a p))
  | _ => none

/-- 右辺の型 `rt` から版の型 `b`（篩は `versionConjuncts left facts` の連言）への部分型。
`inferLe` と同じく同じ型は反射、正規形で同じ型は変換とし、そのほかは右辺の篩と左辺の事実の下で
項ごとに示す。 -/
def versionSubtype (atoms : List Atom) (Γ : Ctx) (Φ : List Pred) (conjuncts : List Pred)
    (rt b : Ty) (rd : Reading := .runtime) : Option LeCertificate :=
  if rawTyEq atoms rt b then some (.refl rt)
  else if normTyEq atoms rt b then some (.convert rt b)
  else match b with
    | .refined (.base .boolean) r => match rt with
      | .refined x p => do
          let base ← toBoolean x
          let premises := p :: assumptionsWith rd Γ Φ x
          let ps := (Pred.ofConjuncts premises).conjuncts
          let sources := (p :: x.assumeWith rd).flatMap Pred.conjuncts
          let proof ← conjunctsProof (conjunctProof ps sources) conjuncts
          if predEq r (Pred.ofConjuncts conjuncts) &&
              CertificateKernel.check [] .empty [] (Pred.ofConjuncts premises) r proof then
            some (.refine base p r (structural proof))
          else none
      | .base .boolean => do
          let premises := assumptionsWith rd Γ Φ (.base .boolean)
          let ps := (Pred.ofConjuncts premises).conjuncts
          let proof ← conjunctsProof (conjunctProof ps []) conjuncts
          if predEq r (Pred.ofConjuncts conjuncts) &&
              CertificateKernel.check [] .empty [] (Pred.ofConjuncts premises) r proof then
            some (.trans (.refl rt) (.introduce (.base .boolean) r (structural proof)))
          else none
      | _ => none
    | _ => none

end Benitoite.Release.Refinement.Surface.CheckStructural
