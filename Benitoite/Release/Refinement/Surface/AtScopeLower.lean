import Benitoite.Release.Refinement.Surface.AtScopeRun

/-! # At の表層の走査

中間の木の read は使用地点、act は新しい局所の束縛、restore は同じ外側から始まる分岐、
enter は由来を忘れる本体の境界である。交換入力からこの木を受け取らず、表層の構文からだけ作る。
-/
namespace Benitoite.Release.Refinement.Surface.AtScopeLower
open Benitoite.Scope.Inference (Key ScopeTable)
open AtScopeState
open ScopeState (Limits Resolved LimitFailure)
open ScopeLower (advance argsKey blockSize guardSize freshN lowerArgs contractOrder scrutIndex firstSlots conArm?)

/-- pipe はパイプの左辺が直接の局所のときだけ位置0を補う。式自身の番号は変えない。 -/
structure Site where
  key : Key
  expression : Expr
  pipe : Option Nat := none

structure Call where
  name : String
  ranges : List RangeIx
  args : List ScopeState.Arg
  deriving DecidableEq

abbrev Resolve := Key → Option Resolved

def head? : Expr → Option (String × List RangeIx)
  | .primName n [] [] rs | .funName n [] [] rs => some (n,rs)
  | _ => none

/-- 全引数、解決先の標準所有元、完全な契約位置を照合する。 -/
def call? (resolve : Resolve) (s : Site) : Option Call := do
  let .call callee labels positions args := s.expression | none
  let (name,rs) ← head? callee
  let some ⟨.standard,decl⟩ := resolve s.key | none
  if name ≠ decl then none else do
    match s.pipe with
    | some i =>
        if (name = "Scope.pathInValue" ∨ name = "Scope.widenPathIn") ∧
            labels = [] ∧ positions = [] ∧ args.length = 0 then
          some ⟨name,rs,[.loc i]⟩
        else none
    | none =>
        let arity := if name = "Scope.checkPathInAt" then 3 else 1
        if positions.Perm (List.range arity) ∧ args.length = arity ∧ labels.length = arity then do
          let xs ← contractOrder positions (lowerArgs (argsKey s.key callee) args)
          some ⟨name,rs,xs⟩
        else none

/-- 直接の At と一局所の明示拡大だけが bind の由来を作る。 -/
def bindAction (resolve : Resolve) (key : Key) (e : Expr) : Action :=
  match call? resolve ⟨key,e,none⟩ with
  | some ⟨"Scope.checkPathInAt",[ix],args⟩ => .check key ix args
  | some ⟨"Scope.widenPathIn",[_,destination],[.loc i]⟩ => .widen key destination i
  | _ => .unknown

inductive Plan where
  | skip
  | read (site : Site)
  | act (action : Action)
  | seq (first rest : Plan)
  | restore (body : Plan)
  /-- 節の範囲束縛は prefix を前置する。外側の事実は境界で消える。 -/
  | enter (nlocals nranges : Nat) (body : Plan)

infixr:65 " +++ " => Plan.seq

/-- 同じ値の番号を持つ保存 Result の、一変数の Ok 腕だけを特別扱いする。 -/
def armAction (ok : ConName) (scrut : Option Nat) (alts : List Alternative) : Plan :=
  match conArm? scrut alts with
  | some (i,c) => .act (if c = ok then .okArm i else .unknown)
  | none => (List.replicate (firstSlots alts) (Plan.act .unknown)).foldr Plan.seq .skip

/-- normal は旧の文からの走査、at は式内の走査、atBind は式内ラムダの本体である。 -/
inductive Mode where
  | normal | at | atBind
  deriving DecidableEq

mutual
  /-- 全ての式の使用地点を記録し、子は Identity と同じ順に辿る。定数の埋め込み本体へ入らない。 -/
  def lowerExpr (ok : ConName) (resolve : Resolve) (key : Key) (e : Expr) (ordinary : Bool := false) (pipe : Option Nat := none) : Plan :=
    .read ⟨key,e,pipe⟩ +++ (match e with
    | .constE _ _ => .skip
    | .paren e | .returnE _ e => lowerExpr ok resolve (advance key 1) e ordinary
    | .neg _ e | .not e | .resume _ e
    | .tryResult _ _ _ e | .tryOption _ _ _ e => lowerExpr ok resolve (advance key 1) e
    | .builderOp _ _ es _ | .conCall _ _ es | .record _ _ _ es | .list _ es =>
        lowerExprs ok resolve (advance key 1) es
    | .recordUpdate _ _ _ _ base es =>
        lowerExpr ok resolve (advance key 1) base +++
          lowerExprs ok resolve (advance key (1 + Identity.surfaceSize base)) es
    | .call callee _ _ es =>
        lowerExpr ok resolve (advance key 1) callee ordinary +++ lowerExprs ok resolve (argsKey key callee) es ordinary
    | .pipe lhs rhs =>
        lowerExpr ok resolve (advance key 1) lhs +++
          lowerExpr ok resolve (advance key (1 + Identity.surfaceSize lhs)) rhs false
            (match lhs with | .local i => some i | _ => none)
    | .binary _ _ lhs rhs | .and lhs rhs | .or lhs rhs =>
        lowerExpr ok resolve (advance key 1) lhs +++
          lowerExpr ok resolve (advance key (1 + Identity.surfaceSize lhs)) rhs
    | .partialCall callee _ args _ _ =>
        lowerExpr ok resolve (advance key 1) callee +++
          lowerHoles ok resolve (advance key (1 + Identity.surfaceSize callee)) args
    | .partialCon _ _ args => lowerHoles ok resolve (advance key 1) args
    | .listSpread _ concat before spread after =>
        lowerExpr ok resolve (advance key 1) concat +++
        lowerExprs ok resolve (advance key (1 + Identity.surfaceSize concat)) before +++
        lowerExpr ok resolve (advance key (1 + Identity.surfaceSize concat + (Identity.preorderExprs before).length)) spread +++
        lowerExprs ok resolve (advance key (1 + Identity.surfaceSize concat + (Identity.preorderExprs before).length +
          Identity.surfaceSize spread)) after
    | .interpolation _ es converters =>
        lowerExprs ok resolve (advance key 1) es +++
        lowerExprs ok resolve (advance key (1 + (Identity.preorderExprs es).length)) converters
    | .block b => .restore (lowerBlock ok resolve (if ordinary then .normal else .at) (advance key 1) b)
    | .ite c yes no =>
        lowerExpr ok resolve (advance key 1) c ordinary +++
        .restore (lowerBlock ok resolve (if ordinary then .normal else .at) (advance key (1 + Identity.surfaceSize c)) yes) +++
        .restore (lowerBlock ok resolve (if ordinary then .normal else .at) (advance key (1 + Identity.surfaceSize c + blockSize yes)) no)
    | .elseIf c yes no =>
        lowerExpr ok resolve (advance key 1) c ordinary +++
        .restore (lowerBlock ok resolve (if ordinary then .normal else .at) (advance key (1 + Identity.surfaceSize c)) yes) +++
        lowerExpr ok resolve (advance key (1 + Identity.surfaceSize c + blockSize yes)) no ordinary
    | .ifOnly c yes =>
        lowerExpr ok resolve (advance key 1) c ordinary +++
        .restore (lowerBlock ok resolve (if ordinary then .normal else .at) (advance key (1 + Identity.surfaceSize c)) yes)
    | .matchE _ s arms =>
        lowerExpr ok resolve (advance key 1) s ordinary +++ .restore
          (.act .unknown +++ lowerArms ok resolve (if ordinary then .normal else .at) (scrutIndex s) (advance key (1 + Identity.surfaceSize s)) arms)
    | .lam _ params _ _ body => .enter params.length 0 (lowerBlock ok resolve (if ordinary then .normal else .atBind) (advance key 1) body)
    | .lazyE body => .enter 0 0 (lowerBlock ok resolve (if ordinary then .normal else .atBind) (advance key 1) body)
    | .handleE body clauses =>
        .enter 0 0 (lowerBlock ok resolve (if ordinary then .normal else .atBind) (advance key 1) body) +++
        lowerClauses ok resolve (advance key (1 + blockSize body)) clauses
    | .handleFail _ _ body clause =>
        .enter 0 0 (lowerBlock ok resolve (if ordinary then .normal else .atBind) (advance key 1) body) +++
        .enter 2 0 (lowerBlock ok resolve .normal (advance key (1 + blockSize body)) clause)
    | .withE _ e body =>
        lowerExpr ok resolve (advance key 1) e ordinary +++ .restore
          (.act .unknown +++ lowerBlock ok resolve .normal (advance key (1 + Identity.surfaceSize e)) body)
    | .tryResultDie _ _ _ _ _ _ e msg | .tryOptionDie _ _ _ _ e msg =>
        lowerExpr ok resolve (advance key 1) e +++
          (match msg with
           | none => .skip
           | some m => lowerExpr ok resolve (advance key (1 + Identity.surfaceSize e)) m)
    | _ => .skip)

  def lowerExprs (ok : ConName) (resolve : Resolve) (key : Key) (es : Exprs) (ordinary : Bool := false) : Plan :=
    match es with
    | .nil => .skip
    | .cons e es => lowerExpr ok resolve key e ordinary +++ lowerExprs ok resolve (advance key (Identity.surfaceSize e)) es ordinary

  def lowerHoles (ok : ConName) (resolve : Resolve) (key : Key) : HoleArgs → Plan
    | .nil => .skip
    | .hole _ _ _ rest => lowerHoles ok resolve key rest
    | .expr _ _ e rest => lowerExpr ok resolve key e +++ lowerHoles ok resolve (advance key (Identity.surfaceSize e)) rest

  /-- bindAt=false の式内本体では、束縛位置だけを作り At の転送を増やさない。 -/
  def lowerBlock (ok : ConName) (resolve : Resolve) (mode : Mode) (key : Key) : Block → Plan
    | .empty => .skip
    | .builderBind _ rest => .act .unknown +++ lowerBlock ok resolve mode key rest
    | .last e | .lastBind _ _ e | .lastDiscard e | .lastPat _ _ _ e => lowerExpr ok resolve key e (mode == .normal)
    | .bind _ _ e rest =>
        lowerExpr ok resolve key e (mode == .normal) +++ .act (if mode ≠ .at then bindAction resolve key e else .unknown) +++
          lowerBlock ok resolve mode (advance key (Identity.surfaceSize e)) rest
    | .discard e rest | .seq e rest =>
        lowerExpr ok resolve key e (mode == .normal) +++ lowerBlock ok resolve mode (advance key (Identity.surfaceSize e)) rest
    | .bindPat _ pat _ e rest =>
        lowerExpr ok resolve key e (mode == .normal) +++
        (List.replicate pat.binders (Plan.act .unknown)).foldr Plan.seq .skip +++
        lowerBlock ok resolve mode (advance key (Identity.surfaceSize e)) rest

  def lowerArms (ok : ConName) (resolve : Resolve) (mode : Mode) (scrut : Option Nat) (key : Key) : Arms → Plan
    | .nil => .skip
    | .cons alts guard body rest =>
        .restore (armAction ok scrut alts +++
          (match guard with | none => .skip | some g => lowerExpr ok resolve key g (mode == .normal)) +++
          lowerBlock ok resolve mode (advance key (guardSize guard)) body) +++
        lowerArms ok resolve mode scrut (advance key (guardSize guard + blockSize body)) rest

  def lowerClauses (ok : ConName) (resolve : Resolve) (key : Key) : Clauses → Plan
    | .nil => .skip
    | .cons _ arity _ body rest dictCount nranges =>
        .enter (1 + arity + dictCount) nranges (lowerBlock ok resolve .normal key body) +++
          lowerClauses ok resolve (advance key (blockSize body)) rest
end

structure Record where
  site : Site
  state : State
  exceeded : Option LimitFailure

abbrev Records := List Record

/-- 木の解析。復帰と本体の出口では内側の消費した予算を引き継ぐ。 -/
def analyze (L : Limits) : Plan → Run → Run × Records
  | .skip, r => (r,[])
  | .read s, r => (r,[⟨s,r.state,r.exceeded⟩])
  | .act a, r => (r.step L a,[])
  | .seq p q, r =>
      let a := analyze L p r
      let b := analyze L q a.1
      (b.1,a.2 ++ b.2)
  | .restore p, r =>
      let a := analyze L p r
      (rejoin r a.1,a.2)
  | .enter n _ p, r =>
      let a := analyze L p (r.enter (freshN n r.state.scope))
      (r.leave a.1,a.2)

def analyzeBody (ok : ConName) (resolve : Resolve) (L : Limits) (key : Key)
    (scope : Interval.BindingScope) (body : Block) : Run × Records :=
  analyze L (lowerBlock ok resolve .normal key body) (.running (State.empty scope) .initial)

/-- 与えた表 T での旧解析と、At の解析を対にする。実入口は振り分け後の表を渡す。 -/
def analyzeBoth (ok : ConName) (T : ScopeTable Refinement.Val) (resolve : Resolve) (L : Limits)
    (key : Key) (scope : Interval.BindingScope) (body : Block) :=
  (ScopeLower.analyzeBody ok T L key scope body, analyzeBody ok resolve L key scope body)

/-- analyzeBoth の第1成分は、定義を展開すると同じ表 T での旧解析に等しい。
振り分け前後の異なる表での費用・番号・記録の一致を述べる定理ではない。 -/
theorem legacy_preserved (ok T resolve L key scope body) :
    (analyzeBoth ok T resolve L key scope body).1 = ScopeLower.analyzeBody ok T L key scope body := rfl

end Benitoite.Release.Refinement.Surface.AtScopeLower
