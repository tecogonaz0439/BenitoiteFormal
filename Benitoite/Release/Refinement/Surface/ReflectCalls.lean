import Benitoite.Release.Refinement.Surface.ReflectFragment

/-!
# `@reflect` の関数の呼出しの辺と成分

`@reflect` の関数の間の、呼出しと篩の依存関係を表す辺を、表層の宣言から集める。辺は本体の呼出しのほか、篩の中の記号の適用
（`Term.app (.defined f)`）を、引数と結果の型、本体に書いた型（束縛の注釈、`match`・`return` の結果の型、
リストの要素の型、呼出しと構成子の型引数）、構成・更新する構成子の欄の型、それらに現れる data の欄の型
（訪問済みの列を持って推移的に辿る）、`decreases` の式から集める。表層の型は別名を展開済みなので、別名は辿らない。

成分は互いに届く関数の集まりで、辺の先の成分ほど番号が小さい。`decreases` の式は同じ成分の関数を呼べない。
`unfold` してよい範囲は目的ごとに三つの定義で書く（本体の結果の証明は前か同じ成分、停止の義務は前の成分だけ、
実行時の読みは全ての成分）。

辿りは有限の名前の列（関数は `reflectNames`、data は `ReflectUniverse.dataNames`）の上で行い、結果が燃料に
依らないことを補題にする。辿るべき data の名前が名前の列に無ければ辿りは失敗し（`Program.reflectCallsComplete` が偽）、
宣言の検査が断る。辺と成分は、宣言の検査（`decreases` の式と既定の measure）と、評価の guard と停止の義務の前提の
作り方が読む。
-/

namespace Benitoite.Release.Refinement

mutual
  /-- 項の中の利用者の関数の記号。 -/
  def Term.reflectCalls : Term → List FunName
    | .app (.defined f) _ xs => f :: Term.reflectCallsSlots xs
    | .app _ _ xs | .listValue xs | .setValue xs | .dataValue _ xs => Term.reflectCallsSlots xs
    | .mapValue ks vs => Term.reflectCallsSlots ks ++ Term.reflectCallsSlots vs
    | .field _ t | .measure _ t | .neg t | .scale _ t => t.reflectCalls
    | .add a b => a.reflectCalls ++ b.reflectCalls
    | _ => []
  def Term.reflectCallsSlot : Option Term → List FunName
    | none => []
    | some t => t.reflectCalls
  def Term.reflectCallsSlots : List (Option Term) → List FunName
    | [] => []
    | x :: xs => Term.reflectCallsSlot x ++ Term.reflectCallsSlots xs
end

def Pred.reflectCalls : Pred → List FunName
  | .truth | .falsity => []
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.reflectCalls ++ b.reflectCalls
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _
  | .constructorIs a _ => a.reflectCalls
  | .and p q | .or p q => p.reflectCalls ++ q.reflectCalls
  | .not p => p.reflectCalls

mutual
  /-- 型の篩の中の利用者の関数の記号（入れ子の篩を含む）。 -/
  def Ty.reflectCalls : Ty → List FunName
    | .refined a p => a.reflectCalls ++ p.reflectCalls
    | .data _ as | .external _ as | .tapp _ as => Ty.reflectCallsList as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => a.reflectCalls
    | .fn _ ps r e => Ty.reflectCallsList ps ++ r.reflectCalls ++ EffR.reflectCalls e
    | .cont b t e => b.reflectCalls ++ t.reflectCalls ++ EffR.reflectCalls e
    | .map a b => a.reflectCalls ++ b.reflectCalls
    | .dependentFn t => Tel.reflectCalls t
    | _ => []
  def Ty.reflectCallsList : List Ty → List FunName
    | [] => []
    | a :: as => a.reflectCalls ++ Ty.reflectCallsList as
  def Tel.reflectCalls : Tel → List FunName
    | .done a e => a.reflectCalls ++ EffR.reflectCalls e
    | .param _ a t => a.reflectCalls ++ Tel.reflectCalls t
  def EffR.reflectCalls : EffR → List FunName
    | .mk _ fs => Ty.reflectCallsList fs
end

namespace Surface

/-- 本体から集めるもの: 呼ぶ関数の名前、本体に書いた型、構成・更新する構成子の名前。 -/
structure ReflectUses where
  funs : List FunName := []
  tys : List Ty := []
  cons : List ConName := []

def ReflectUses.append (a b : ReflectUses) : ReflectUses :=
  ⟨a.funs ++ b.funs, a.tys ++ b.tys, a.cons ++ b.cons⟩

instance : Append ReflectUses := ⟨ReflectUses.append⟩

mutual
  /-- 式の中の呼出し・型・構成子。 -/
  def Expr.reflectUses : Expr → ReflectUses
    | .funName f ts es _ => ⟨[f], ts ++ es.flatMap Eff.fails, []⟩
    | .funDicts f ts _ _ _ ps r _ _ => ⟨[f], ts ++ ps ++ [r], []⟩
    | .primName _ ts es _ => ⟨[], ts ++ es.flatMap Eff.fails, []⟩
    | .opName _ ts _ | .externalName _ ts => ⟨[], ts, []⟩
    | .nullCon c ts => ⟨[], ts, [c]⟩
    | .conValue c ts _ ps => ⟨[], ts ++ ps, [c]⟩
    | .constE t e => ⟨[], [t], []⟩ ++ e.reflectUses
    | .paren e | .not e | .lazyE (.last e) => e.reflectUses
    | .block b | .lazyE b => b.reflectUses
    | .conCall c ts es | .record c ts _ es => ⟨[], ts, [c]⟩ ++ es.reflectUses
    | .recordUpdate c ts _ _ base es => ⟨[], ts, [c]⟩ ++ base.reflectUses ++ es.reflectUses
    | .call f _ _ es => f.reflectUses ++ es.reflectUses
    | .pipe l r | .and l r | .or l r => l.reflectUses ++ r.reflectUses
    | .partialCall f _ args r _ => f.reflectUses ++ args.reflectUses ++ ⟨[], [r], []⟩
    | .partialCon c ts args => ⟨[], ts, [c]⟩ ++ args.reflectUses
    | .binary _ t l r => ⟨[], [t], []⟩ ++ l.reflectUses ++ r.reflectUses
    | .neg t e => ⟨[], [t], []⟩ ++ e.reflectUses
    | .list t es => ⟨[], [t], []⟩ ++ es.reflectUses
    | .listSpread t c before s after =>
        ⟨[], [t], []⟩ ++ c.reflectUses ++ before.reflectUses ++ s.reflectUses ++ after.reflectUses
    | .interpolation _ es fs => es.reflectUses ++ fs.reflectUses
    | .lam _ ps r _ body => ⟨[], ps ++ [r], []⟩ ++ body.reflectUses
    | .ite c y n => c.reflectUses ++ y.reflectUses ++ n.reflectUses
    | .elseIf c y n => c.reflectUses ++ y.reflectUses ++ n.reflectUses
    | .ifOnly c y => c.reflectUses ++ y.reflectUses
    | .matchE t e arms => ⟨[], [t], []⟩ ++ e.reflectUses ++ arms.reflectUses
    | .returnE t e => ⟨[], [t], []⟩ ++ e.reflectUses
    | .tryResult ts _ _ e | .tryOption ts _ _ e => ⟨[], ts, []⟩ ++ e.reflectUses
    | .withE _ e body => e.reflectUses ++ body.reflectUses
    | .handleE body cs => body.reflectUses ++ cs.reflectUses
    | .resume _ e => e.reflectUses
    | _ => {}
  def Exprs.reflectUses : Exprs → ReflectUses
    | .nil => {}
    | .cons e es => e.reflectUses ++ es.reflectUses
  def HoleArgs.reflectUses : HoleArgs → ReflectUses
    | .nil => {}
    | .expr _ _ e rest => e.reflectUses ++ rest.reflectUses
    | .hole _ _ t rest => ⟨[], [t], []⟩ ++ rest.reflectUses
  def Arms.reflectUses : Arms → ReflectUses
    | .nil => {}
    | .cons _ none body rest => body.reflectUses ++ rest.reflectUses
    | .cons _ (some g) body rest => g.reflectUses ++ body.reflectUses ++ rest.reflectUses
  def Clauses.reflectUses : Clauses → ReflectUses
    | .nil => {}
    | .cons _ _ _ body rest _ _ => body.reflectUses ++ rest.reflectUses
  def Block.reflectUses : Block → ReflectUses
    | .builderBind _ rest => rest.reflectUses
    | .empty => {}
    | .last e | .lastDiscard e => e.reflectUses
    | .lastBind _ t e | .lastPat _ _ t e => ⟨[], [t], []⟩ ++ e.reflectUses
    | .bind _ t e rest | .bindPat _ _ t e rest => ⟨[], [t], []⟩ ++ e.reflectUses ++ rest.reflectUses
    | .discard e rest | .seq e rest => e.reflectUses ++ rest.reflectUses
end

/-- 構成子の欄の型。record は宣言の欄の型を読む（宣言の欄の篩の中の呼出しを辺に集めるため）。本体の写しが値の型として
読む欄の型は、構成子の宣言の欄（`Program.reflectValueFieldTys`）である。 -/
def Program.conFieldTys (p : Program) (c : ConName) : List Ty :=
  match p.records c with
  | some r => r.fields.map Prod.snd
  | none => match p.cons c with
    | some k => k.args
    | none => []

/-- data の宣言を辿り、欄の型の篩の中の呼出しを集める。`reflectNestedData` と同じく訪問済みの列を持つ。辿るべき
名前が `dataNames` に無ければ `none`（辺を黙って落とさない。辺が欠けると成分が分かれ、自分の成分を呼ぶ `decreases`
や、除くべき引数の篩を通してしまう）。燃料が尽きても `none` である。 -/
def Program.reflectDataCalls (p : Program) (U : ReflectUniverse) :
    Nat → List DataName → List DataName → Option (List FunName)
  | 0, _, _ => none
  | fuel + 1, visited, frontier =>
    let fresh := (frontier.filter (fun d => !visited.contains d)).eraseDups
    if fresh.isEmpty then some []
    else if fresh.any (fun d => !U.dataNames.contains d) then none
    else
      let tys := fresh.flatMap (p.dataFieldTys U)
      (p.reflectDataCalls U fuel (visited ++ fresh) (tys.flatMap Ty.reflectDataRefs)).map (Ty.reflectCallsList tys ++ ·)

/-- `dataNames` のうち辿っていない名前の数より燃料が多ければ、燃料を一つ増やしても結果は変わらない。 -/
theorem Program.reflectDataCalls_succ (p : Program) (U : ReflectUniverse) :
    ∀ (fuel : Nat) (visited frontier : List DataName),
      (U.dataNames.filter (fun d => !visited.contains d)).length < fuel →
      p.reflectDataCalls U (fuel + 1) visited frontier = p.reflectDataCalls U fuel visited frontier
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, visited, frontier, h => by
    simp only [Program.reflectDataCalls]
    split
    · rfl
    · rename_i hne
      split
      · rfl
      · rename_i hall
        congr 1
        apply Program.reflectDataCalls_succ p U fuel
        obtain ⟨x, hx, _, hxp⟩ := reflectFresh_mem hne
        have hxU : x ∈ U.dataNames := by
          cases hc : U.dataNames.contains x with
          | true => simpa using hc
          | false => exact absurd (List.any_eq_true.mpr ⟨x, hx, by simpa using hc⟩) hall
        have := reflectUnvisited_lt (U := U.dataNames) hx hxU (by simpa using hxp)
        omega

/-- 集める呼出しは、燃料が `dataNames.length + 1` を超えても変わらない。 -/
theorem Program.reflectDataCalls_fuel (p : Program) (U : ReflectUniverse) (frontier : List DataName) :
    ∀ k, p.reflectDataCalls U (U.dataNames.length + 1 + k) [] frontier =
      p.reflectDataCalls U (U.dataNames.length + 1) [] frontier
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, Program.reflectDataCalls_succ p U _ [] frontier
      (by have := List.length_filter_le (fun d => !([] : List DataName).contains d) U.dataNames; omega)]
    exact Program.reflectDataCalls_fuel p U frontier k

/-- 一つの関数の辺を集める型: 引数と結果の型、本体と `decreases` の式に書いた型、構成・更新する構成子の欄の型。 -/
def Program.reflectTys (p : Program) (d : Def) : ReflectUses × List Ty :=
  let body := d.body.reflectUses
  let dec := match d.reflect with
    | some { decreases := some e } => e.reflectUses
    | _ => {}
  let uses := body ++ dec
  let conTys := uses.cons.flatMap p.conFieldTys
  (uses, d.params ++ [d.ret] ++ uses.tys ++ conTys)

/-- 一つの関数の辺を集める data の辿りが、名前の列の外の data に出会わずに終わるか。 -/
def Program.reflectCallsComplete (p : Program) (U : ReflectUniverse) (d : Def) : Bool :=
  (p.reflectDataCalls U (U.dataNames.length + 1) [] ((p.reflectTys d).2.flatMap Ty.reflectDataRefs)).isSome

/-- 一つの関数の辺（`@reflect` の関数に限る）。引数と結果の型、本体の型と呼出し、構成・更新する構成子の欄の型、
それらに現れる data の欄の型（推移的）、`decreases` の式を辿る。表層の型は別名を展開済みなので、別名は辿らない。
data の辿りが名前の列の外に出会えば、この関数の宣言は `Program.reflectCallsComplete` で断る。 -/
def Program.reflectCalls (p : Program) (U : ReflectUniverse) (d : Def) : List FunName :=
  let (uses, tys) := p.reflectTys d
  let calls := uses.funs ++ Ty.reflectCallsList tys ++
    (p.reflectDataCalls U (U.dataNames.length + 1) [] (tys.flatMap Ty.reflectDataRefs)).getD []
  (calls.filter p.isReflectFun).eraseDups

/-- `decreases` の式が呼ぶ関数。 -/
def Def.decreasesCalls (d : Def) : List FunName :=
  match d.reflect with
  | some { decreases := some e } => e.reflectUses.funs
  | _ => []

/-- 辺を辿って届く関数（自分は、辺で戻るときだけ含む）。 -/
def reflectReach (names : List FunName) (edges : FunName → List FunName) :
    Nat → List FunName → List FunName → List FunName
  | 0, visited, _ => visited
  | fuel + 1, visited, frontier =>
    let fresh := (frontier.filter (fun f => !visited.contains f && names.contains f)).eraseDups
    if fresh.isEmpty then visited
    else reflectReach names edges fuel (visited ++ fresh) (fresh.flatMap edges)

/-- `names` のうち辿っていない名前の数より燃料が多ければ、燃料を一つ増やしても結果は変わらない。 -/
theorem reflectReach_succ (names : List FunName) (edges : FunName → List FunName) :
    ∀ (fuel : Nat) (visited frontier : List FunName),
      (names.filter (fun d => !visited.contains d)).length < fuel →
      reflectReach names edges (fuel + 1) visited frontier = reflectReach names edges fuel visited frontier
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, visited, frontier, h => by
    simp only [reflectReach]
    split
    · rfl
    · rename_i hne
      apply reflectReach_succ names edges fuel
      obtain ⟨x, hx, _, hxp⟩ := reflectFresh_mem hne
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxp
      have := reflectUnvisited_lt (U := names) hx (by simpa using hxp.2) hxp.1
      omega

/-- 届く関数は、燃料が `names.length + 1` を超えても変わらない。 -/
theorem reflectReach_fuel (names : List FunName) (edges : FunName → List FunName) (frontier : List FunName) :
    ∀ k, reflectReach names edges (names.length + 1 + k) [] frontier =
      reflectReach names edges (names.length + 1) [] frontier
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, reflectReach_succ names edges _ [] frontier
      (by have := List.length_filter_le (fun d => !([] : List FunName).contains d) names; omega)]
    exact reflectReach_fuel names edges frontier k

def Program.reflectEdges (p : Program) (U : ReflectUniverse) (f : FunName) : List FunName :=
  match p.defs f with
  | some d => p.reflectCalls U d
  | none => []

def Program.reflectReachable (p : Program) (U : ReflectUniverse) (f : FunName) : List FunName :=
  reflectReach p.reflectNames (p.reflectEdges U) (p.reflectNames.length + 1) [] (p.reflectEdges U f)

/-- 同じ成分か（互いに届くか、同じ関数）。 -/
def Program.reflectSameComponent (p : Program) (U : ReflectUniverse) (f g : FunName) : Bool :=
  f == g || ((p.reflectReachable U f).contains g && (p.reflectReachable U g).contains f)

/-- 成分の代表（宣言の順で最初の、同じ成分の関数）。 -/
def Program.reflectRepresentative (p : Program) (U : ReflectUniverse) (f : FunName) : FunName :=
  (p.reflectNames.find? (p.reflectSameComponent U f)).getD f

/-- 成分の順の鍵: 届く関数の代表の数（辺の先の成分ほど小さい）と、代表の宣言の順の位置。 -/
def Program.reflectComponentKey (p : Program) (U : ReflectUniverse) (f : FunName) : Nat × Nat :=
  let r := p.reflectRepresentative U f
  (((p.reflectReachable U r).map (p.reflectRepresentative U)).eraseDups.filter (· != r) |>.length,
   p.reflectNames.idxOf r)

/-- 成分の代表を、前の成分ほど前に並べた列。 -/
def Program.reflectComponents (p : Program) (U : ReflectUniverse) : List FunName :=
  let reps := (p.reflectNames.map (p.reflectRepresentative U)).eraseDups
  reps.mergeSort fun a b =>
    let ka := p.reflectComponentKey U a
    let kb := p.reflectComponentKey U b
    ka.1 < kb.1 || (ka.1 == kb.1 && ka.2 <= kb.2)

/-- 成分の番号（前の成分ほど小さい）。 -/
def Program.reflectComponent (p : Program) (U : ReflectUniverse) (f : FunName) : Nat :=
  (p.reflectComponents U).idxOf (p.reflectRepresentative U f)

/-- `decreases` の式が同じ成分の関数を呼ばない。 -/
def Program.reflectDecreasesOk (p : Program) (U : ReflectUniverse) (f : FunName) (d : Def) : Bool :=
  d.decreasesCalls.all fun g => !p.reflectSameComponent U f g

/-! ## 評価の guard と停止の義務の前提 -/

/-- 引数の型の最上位の篩の連言の項のうち、`f` と同じ成分の関数を呼ばないもの（全ての引数の範囲へ写した列）。
除くのは連言の項ごとである（`0 <= v and 0 <= g(n: v)` で `g` が同じ成分なら、後の項だけを除く）。定義の表の評価の
guard（`LogicDef.evalGuard`）と、停止の義務の前提の `argGuard` は、この同じ列の連言である。 -/
def Program.reflectArgumentConjuncts (p : Program) (U : ReflectUniverse) (f : FunName) (d : FunDecl) : List Pred :=
  let n := d.params.length
  (List.range n).zip d.params |>.flatMap fun (i, a) =>
    (a.refinementPredicates.filter fun q => q.reflectCalls.all fun g => !p.reflectSameComponent U f g).map
      (predBind (argumentRefinementEnv n i))

/-- 定義の表の評価の guard。 -/
def Program.reflectArgumentGuard (p : Program) (U : ReflectUniverse) (f : FunName) (d : FunDecl) : Pred :=
  Pred.ofConjuncts (p.reflectArgumentConjuncts U f d)

/-! ## `unfold` してよい範囲（目的ごと） -/

/-- 本体の結果の証明（`ResultsHold`）: 前の成分か同じ成分。 -/
def Program.reflectUnfoldForResults (p : Program) (U : ReflectUniverse) (f g : FunName) : Bool :=
  p.reflectComponent U g ≤ p.reflectComponent U f

/-- 停止の義務: 前の成分だけ。 -/
def Program.reflectUnfoldForTermination (p : Program) (U : ReflectUniverse) (f g : FunName) : Bool :=
  p.reflectComponent U g < p.reflectComponent U f

/-- 実行時の読み: 全ての成分。 -/
def Program.reflectUnfoldForRuntime (_p : Program) (_U : ReflectUniverse) (_f _g : FunName) : Bool := true

/-! ## 例 -/

namespace ReflectCallsExamples

private def int : Ty := .base .integer
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def noEff : Eff := .mk (fun _ => false) []
private def nonNegative : Pred := .le (.integer 0) (.var 0)
private def one (e : Expr) : Exprs := .cons e .nil
private def intSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }
private def callTerm (f : FunName) (t : Term) : Term := .app (.defined f) intSig [some t]
private def call (f : FunName) (label : String) (e : Expr) : Expr :=
  .call (.funName f [] []) [some label] [0] (one e)
private def decl (name : String) (param ret : Ty) (body : Block) (reflect : Option ReflectDecl := some {}) : Def :=
  { tparams := [], neffs := 0, names := [name], params := [param], ret := ret, eff := noEff, reflect := reflect,
    body := body }

/-- 構成する record の欄の篩だけが循環の辺になる形（`Pair` の `right: Integer{v | v = g(n: left)}`）。 -/
private def recordEdge : Program where
  defs := fun f =>
    if f = "f" then some (decl "n" (.refined int nonNegative) int
      (.last (.returnE int (call "Pair.left" "pair"
        (.record "Pair" [] [0, 1] (.cons (.local 0) (.cons (.local 0) .nil)))))))
    else if f = "g" then some (decl "n" (.refined int nonNegative) int (.last (.returnE int (call "f" "n" (.local 0)))))
    else none
  cons := fun c => if c = "Pair" then some ⟨"Pair", 0, [int, int]⟩ else none
  records := fun c => if c = "Pair" then
      some ⟨"Pair", 0, [("left", int), ("right", .refined int (.eq (.var 0) (callTerm "g" (.var 1))))]⟩
    else none
  accessors := fun f => if f = "Pair.left" then some ("Pair", 0) else none
  reflectNames := ["f", "g"]

#guard recordEdge.reflectSameComponent {} "f" "g"

/-- 束縛の注釈の篩だけが循環の辺になる形。 -/
private def bindEdge : Program where
  defs := fun f =>
    if f = "f" then some (decl "n" (.refined int nonNegative) int
      (.bind .bind (.refined int (.eq (.var 0) (callTerm "g" (.var 1)))) (.local 0) (.last (.returnE int (lit 0)))))
    else if f = "g" then some (decl "n" (.refined int nonNegative) int (.last (.returnE int (call "f" "n" (.local 0)))))
    else none
  cons := fun _ => none
  reflectNames := ["f", "g"]

#guard bindEdge.reflectSameComponent {} "f" "g"

/-- 辺の無い対照（注釈の篩に呼出しが無い）。 -/
private def bindControl : Program where
  defs := fun f =>
    if f = "f" then some (decl "n" (.refined int nonNegative) int
      (.bind .bind (.refined int nonNegative) (.local 0) (.last (.returnE int (lit 0)))))
    else if f = "g" then some (decl "n" (.refined int nonNegative) int (.last (.returnE int (call "f" "n" (.local 0)))))
    else none
  cons := fun _ => none
  reflectNames := ["f", "g"]

#guard !bindControl.reflectSameComponent {} "f" "g"
#guard bindControl.reflectComponent {} "f" < bindControl.reflectComponent {} "g"

/-- `decreases loop(n: n)` は同じ成分の関数を呼ぶので断る。 -/
private def loopDecl : Def :=
  decl "n" (.refined int nonNegative) int
    (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (call "loop" "n" (.binary .sub int (.local 0) (lit 1)))))))
    (some { decreases := some (call "loop" "n" (.local 0)) })

private def decreasesCycle : Program where
  defs := fun f => if f = "loop" then some loopDecl else none
  cons := fun _ => none
  reflectNames := ["loop"]

#guard !decreasesCycle.reflectDecreasesOk {} "loop" loopDecl

/-- `g(n: Integer{v | h(x: v)})` と `h(x) = g(n: x) >= 0` は同じ成分、`f` の結果の篩が `k` を呼び、`k` が `f` を呼ぶ形も同じ成分。 -/
private def boolSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .boolean, resultData := none }

private def mutualCallsProgram : Program where
  defs := fun f =>
    if f = "g" then some (decl "n" (.refined int (.eq (.app (.defined "h") boolSig [some (.var 0)]) (.boolean true))) int
      (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
        (.last (call "g" "n" (.binary .sub int (.local 0) (lit 1))))))) (some { decreases := some (.local 0) }))
    else if f = "h" then some (decl "x" int (.base .boolean)
      (.last (.returnE (.base .boolean) (.binary .ge int (call "g" "n" (.local 0)) (lit 0)))))
    else if f = "f" then some (decl "n" (.refined int nonNegative)
      (.refined int (.and nonNegative (.le (.integer 0) (callTerm "k" (.var 0)))))
      (.last (.returnE int (.local 0))))
    else if f = "k" then some (decl "m" int int
      (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
        (.last (call "f" "n" (.local 0)))))))
    else none
  cons := fun _ => none
  reflectNames := ["g", "h", "f", "k"]

#guard mutualCallsProgram.reflectSameComponent {} "g" "h"
#guard mutualCallsProgram.reflectSameComponent {} "f" "k"
#guard !mutualCallsProgram.reflectSameComponent {} "g" "f"
#guard (mutualCallsProgram.reflectComponents {}).length = 2
#guard mutualCallsProgram.reflectDecreasesOk {} "g" (decl "n" int int .empty (some { decreases := some (.local 0) }))

/-- 評価の guard は、同じ成分の関数を呼ぶ連言の項だけを除く（`f(n: Integer{v | 0 <= v and 0 <= g(n: v)})`）。 -/
private def guardPred : Pred := .and nonNegative (.le (.integer 0) (callTerm "g" (.var 0)))

private def guardProgram (gCallsF : Bool) : Program where
  defs := fun f =>
    if f = "f" then some (decl "n" (.refined int guardPred) int (.last (.returnE int (lit 0))))
    else if f = "g" then some (decl "n" int int
      (.last (.returnE int (if gCallsF then call "f" "n" (.local 0) else lit 0))))
    else none
  cons := fun _ => none
  reflectNames := ["f", "g"]

private def guardDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["n"], params := [.refined int guardPred], ret := int, eff := noEff }

-- `g` が `f` を呼ぶ（同じ成分）なら後の項だけを除き、呼ばないなら両方の項を残す。
#guard ((guardProgram true).reflectArgumentConjuncts {} "f" guardDecl).length = 1
#guard (((guardProgram true).reflectArgumentConjuncts {} "f" guardDecl).flatMap Pred.reflectCalls).isEmpty
#guard ((guardProgram false).reflectArgumentConjuncts {} "f" guardDecl).length = 2

/-! ### 辺の完全性 -/

/-- data `D` の欄の篩が `g` を呼び、`f` の署名に `D` があり、`g` の `decreases` が `f` を呼ぶ形。 -/
private def dataEdgeF : Def := decl "d" (.data "D" []) int (.last (.returnE int (lit 0)))
private def dataEdgeG : Def :=
  decl "n" (.refined int nonNegative) int (.last (.returnE int (lit 0)))
    (some { decreases := some (call "f" "d" (.conCall "D.Make" [] (one (lit 0)))) })

private def dataEdge : Program where
  defs := fun f => if f = "f" then some dataEdgeF else if f = "g" then some dataEdgeG else none
  cons := fun c => if c = "D.Make" then some ⟨"D", 0, [.refined int (.eq (.var 0) (callTerm "g" (.var 0)))]⟩ else none
  dataConstructors := fun d => if d = "D" then ["D.Make"] else []
  reflectNames := ["f", "g"]

private def withD : ReflectUniverse := { dataNames := ["D"], ctors := fun d => if d = "D" then ["D.Make"] else [] }

-- 名前の列に `D` が無ければ辿りは失敗する（辺を黙って落とさない）。
#guard !dataEdge.reflectCallsComplete {} dataEdgeF
#guard dataEdge.reflectCallsComplete withD dataEdgeF
-- `D` があれば `f` から `g` への辺が出て、`g` の `decreases` は同じ成分の `f` を呼ぶので断る。
#guard dataEdge.reflectSameComponent withD "f" "g"
#guard !dataEdge.reflectDecreasesOk withD "g" dataEdgeG

-- 構成子の列は型付けの一覧（`ReflectUniverse.ctors`）から読む。プログラムの `dataConstructors` が空でも、一覧に
-- `D.Make` があれば同じ辺が出て、`g` の `decreases` を断る。
private def missingCtors : Program := { dataEdge with dataConstructors := fun _ => [] }
#guard missingCtors.reflectCallsComplete withD dataEdgeF
#guard (missingCtors.reflectEdges withD "f").contains "g"
#guard missingCtors.reflectSameComponent withD "f" "g"
#guard !missingCtors.reflectDecreasesOk withD "g" dataEdgeG
-- 一覧に構成子が無ければ欄を辿れないので、辺は出ない（一覧の完全性は型付けの入力の健全性 `CtorsComplete` が与える）。
#guard !(missingCtors.reflectEdges { dataNames := ["D"] } "f").contains "g"

-- 型構成子 `.ctor (.data "D")` は data の名前を持ち、型の適用の後の名前も同じである。
#guard Ty.reflectDataRefs (.ctor (.data "D")) = ["D"]
#guard (rawApply (.ctor (.data "D")) [int]).reflectDataRefs = ["D"]
#guard ((Ty.tapp 0 [int]).reflectDataRefs ++ Ty.reflectDataRefs (.ctor (.data "D"))).contains "D"

-- 呼出しの効果引数の失敗の型の篩の中の呼出しも辺になる（`h` は組込みの呼出しの効果引数だけで `f` を参照する）。
-- この例は呼出しの辺の集め方だけを確かめる構文の例で、型付けに通るプログラムの例ではない（標準の `List.length` は
-- 型パラメータを一つ持ち、効果パラメータを持たないので、型引数の無い呼出しと効果引数を渡す呼出しは型付けに通らない）。
private def failEff (useEffect : Bool) : List Eff :=
  if useEffect then [.mk (fun _ => false) [.refined int (.eq (.var 0) (callTerm "f" (.var 0)))]] else []
private def effectEdge (useEffect : Bool) : Program where
  defs := fun f => if f = "f" then some (decl "n" int int (.last (.returnE int (lit 0))))
    else if f = "h" then some (decl "xs" (.list int) int (.last (.returnE int
      (.call (.primName "List.length" [] (failEff useEffect) []) [some "list"] [0] (one (.local 0))))))
    else none
  cons := fun _ => none
  reflectNames := ["f", "h"]

#guard ((effectEdge true).reflectEdges {} "h").contains "f"
#guard !((effectEdge false).reflectEdges {} "h").contains "f"

end ReflectCallsExamples

end Surface

end Benitoite.Release.Refinement
