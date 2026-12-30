import Benitoite.Release.Refinement.LogicScope
import Benitoite.Release.Refinement.TermTypeSubst

/-!
# 型変数の位置の条件の計算できる判定と、定義の表の行の表と具体化

`@reflect` の宣言の検査が読む型の sort の位置 `Ty.reflectSlot` と、`@reflect` の宣言の篩（引数の篩・評価の guard・
結果の篩）を型変数の位置の条件で照らすための計算できる判定である。命題の版（`Term.TypeArgsSafe`）との同値は
`Surface/ReflectTypeArgsSafe.lean` で示す。

- `Term.sortsAs?`・`Term.slotIn?`: `Term.SortsAs`・`Term.SlotIn` の判定。
- `Term.tvarArgsIn?`: 署名の引数の位置の列と実引数の列の対応する範囲で、型変数の位置 `.tvar k` の実引数が項を持ち、
  表の下で `.tvar k` に合うかを調べる。列の個数の一致は調べない（個数の一致は形成の検査 `argsAppsFormed?` が調べる）。
  従って、型変数の位置に `none` を置いた `[none]` は断り、実引数の無い `[]` は断らない。
- `Term.tvarArgsSafe?`・`Pred.tvarArgsSafe?`: 項と述語の中の全ての記号の適用で `Term.tvarArgsIn?` を調べる。
- 定義の表の行の表: 引数の表 `LogicDef.argTable`（最後の引数が番号 0）と結果の表 `LogicDef.resultTable`（結果自身が
  番号 0 で、引数が番号 1 から）。引数の篩・評価の guard・節・measure の項・停止の義務の項は引数の表で、結果の篩は結果の表で
  読む。
- 行の具体化: 型変数の番号 `c` から先に篩を消した型の列を代入する、節・篩・measure・停止の義務の項の写し。
- 本体の検査の範囲の measure の項 `LogicDef.measureTerm?`: 行の measure から、仮引数の変数で読む整数の項を作る。
-/
namespace Benitoite.Release.Refinement

/-- `@reflect` の宣言の検査が読む型の sort の位置。型変数は `tvar i` に読み、ほかは `Ty.sortSlot` と同じ。 -/
def Ty.reflectSlot : Ty → SortSlot
  | .tvar i => .tvar i
  | .refined a _ => a.reflectSlot
  | a => a.sortSlot

/-! ## 計算できる判定 -/

/-- `Term.SortsAs` の判定。 -/
def Term.sortsAs? (S : List SortSlot) : Term → «Sort» → Bool
  | .var i, s => S[i]? == some (.fixed s)
  | .integer _, s => s == .integer
  | .character _, s => s == .character
  | .float64 _, s => s == .float64
  | .float32 _, s => s == .float32
  | .decimal _ _, s => s == .decimal
  | .boolean _, s => s == .boolean
  | .unitValue, s => s == .unit
  | .string _, s => s == .string
  | .listValue _, s => s == .list
  | .bytesValue _, s => s == .bytes
  | .mapValue _ _, s => s == .map
  | .setValue _, s => s == .set
  | .dataValue _ _, s => s == .data
  | .targetValue _ t, s => s == .target t.kind
  | .field r t, s => t.sortsAs? S .data && s == r.result
  | .measure m t, s => t.sortsAs? S m.input && s == m.output
  | .add a b, s => a.sortsAs? S .integer && b.sortsAs? S .integer && s == .integer
  | .neg a, s | .scale _ a, s => a.sortsAs? S .integer && s == .integer
  | .app _ sig _, s => sig.result == .fixed s

/-- `Term.SlotIn` の判定。 -/
def Term.slotIn? (S : List SortSlot) (t : Term) : SortSlot → Bool
  | .fixed s => t.sortsAs? S s
  | .tvar k => match t with
    | .var i => S[i]? == some (.tvar k)
    | .app _ sig _ => sig.result == .tvar k
    | _ => false
  | .unobserved => true

/-- `Term.TVarArgsIn` の判定。署名と実引数の列の対応する範囲を調べ、列の個数の一致は調べない（形成の検査に委ねる）。 -/
def Term.tvarArgsIn? (S : List SortSlot) : List SortSlot → List (Option Term) → Bool
  | .tvar k :: σs, x :: xs =>
      (match x with | some t => t.slotIn? S (.tvar k) | none => false) && Term.tvarArgsIn? S σs xs
  | _ :: σs, _ :: xs => Term.tvarArgsIn? S σs xs
  | _, _ => true

mutual
  /-- `Term.TypeArgsSafe` の判定（子の項を全て調べる）。 -/
  def Term.tvarArgsSafe? (S : List SortSlot) : Term → Bool
    | .listValue xs => Term.tvarArgsSafeSlots? S xs
    | .mapValue ks vs => Term.tvarArgsSafeSlots? S ks && Term.tvarArgsSafeSlots? S vs
    | .setValue xs => Term.tvarArgsSafeSlots? S xs
    | .dataValue _ xs => Term.tvarArgsSafeSlots? S xs
    | .field _ t => t.tvarArgsSafe? S
    | .measure _ t => t.tvarArgsSafe? S
    | .add a b => a.tvarArgsSafe? S && b.tvarArgsSafe? S
    | .neg a => a.tvarArgsSafe? S
    | .scale _ a => a.tvarArgsSafe? S
    | .app _ sig xs => Term.tvarArgsIn? S sig.arguments xs && Term.tvarArgsSafeSlots? S xs
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => true
  /-- `Term.TypeArgsSafeSlots` の判定。 -/
  def Term.tvarArgsSafeSlots? (S : List SortSlot) : List (Option Term) → Bool
    | [] => true
    | none :: xs => Term.tvarArgsSafeSlots? S xs
    | some t :: xs => t.tvarArgsSafe? S && Term.tvarArgsSafeSlots? S xs
end

/-- `Pred.TypeArgsSafe` の判定。 -/
def Pred.tvarArgsSafe? (S : List SortSlot) : Pred → Bool
  | .truth | .falsity => true
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.tvarArgsSafe? S && b.tvarArgsSafe? S
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      a.tvarArgsSafe? S
  | .and p q | .or p q => Pred.tvarArgsSafe? S p && Pred.tvarArgsSafe? S q
  | .not p => Pred.tvarArgsSafe? S p

/-! ## 定義の表の行の表 -/

/-- 行の引数の表（最後の引数が番号 0。`Ty.reflectSlot` で読み、型変数を残す）。引数の篩・評価の guard・節の guard と
結果・measure の項・停止の義務の引数と経路の条件はこの表で読む（停止の義務は呼出し元の行の表）。 -/
def LogicDef.argTable (r : LogicDef) : List SortSlot := r.params.reverse.map Ty.reflectSlot

/-- 行の結果の表（結果自身が番号 0、引数が番号 1 から）。結果の篩だけがこの表で読む。 -/
def LogicDef.resultTable (r : LogicDef) : List SortSlot := r.ret.reflectSlot :: r.argTable

/-- 宣言の篩の型変数の位置の照合: 引数の篩の全てと評価の guard を引数の表で、結果の篩を結果の表で調べる。評価の guard は
引数の篩から同じ成分の関数を呼ぶ連言の項を除いたものなので、評価の guard の照合で引数の篩の照合を代用しない。 -/
def LogicDef.declTVarArgsSafe? (r : LogicDef) : Bool :=
  r.argumentRefinements.all (Pred.tvarArgsSafe? r.argTable) && r.evalGuard.tvarArgsSafe? r.argTable &&
    r.resultRefinement.tvarArgsSafe? r.resultTable

/-! ## 宣言の篩の署名の型変数の番号

宣言の引数の篩の記号の適用の署名（結果・型引数・引数の位置と、結果の data の消した型引数）の型変数の番号が、行の型
パラメータの数より小さいかを調べる。表層の宣言の篩の署名は名前の解決で宣言の型パラメータから作るので、この条件に
合わない署名は表層の文法からは作れない。命題の版（`SymbolSig.TVarsBelow`・`Pred.AllSigs`）との対応は
`MathReadingTVarsBelow.lean` で示す。 -/

/-- 位置の型変数の番号が `n` より小さい（型変数でない位置は条件を置かない）。 -/
def SortSlot.tvarBelow? (n : Nat) : SortSlot → Bool
  | .tvar i => decide (i < n)
  | _ => true

mutual
  /-- 消した型の中の型変数の番号が全て `n` より小さい。 -/
  def ErasedTy.tvarsBelow? (n : Nat) : ErasedTy → Bool
    | .data _ args => ErasedTyList.tvarsBelow? n args
    | .list a => a.tvarsBelow? n
    | .map k v => k.tvarsBelow? n && v.tvarsBelow? n
    | .set a => a.tvarsBelow? n
    | .tvar i => decide (i < n)
    | .sort _ | .other => true
  /-- 消した型の列の中の型変数の番号が全て `n` より小さい。 -/
  def ErasedTyList.tvarsBelow? (n : Nat) : ErasedTyList → Bool
    | .nil => true
    | .cons h t => h.tvarsBelow? n && ErasedTyList.tvarsBelow? n t
end

/-- 署名の結果・型引数・引数の位置と、結果の data の消した型引数の型変数の番号が全て `n` より小さい。 -/
def SymbolSig.tvarsBelow? (n : Nat) (sig : SymbolSig) : Bool :=
  sig.result.tvarBelow? n && sig.typeArgs.all (SortSlot.tvarBelow? n) && sig.arguments.all (SortSlot.tvarBelow? n) &&
    (match sig.resultData with
     | some (_, es) => es.tvarsBelow? n
     | none => true)

mutual
  /-- 項の中の全ての記号の適用の署名が `P` を満たすかの判定。 -/
  def Term.allSigs? (P : SymbolSig → Bool) : Term → Bool
    | .listValue xs => Term.allSigsSlots? P xs
    | .mapValue ks vs => Term.allSigsSlots? P ks && Term.allSigsSlots? P vs
    | .setValue xs => Term.allSigsSlots? P xs
    | .dataValue _ xs => Term.allSigsSlots? P xs
    | .field _ a => a.allSigs? P
    | .measure _ a => a.allSigs? P
    | .add a b => a.allSigs? P && b.allSigs? P
    | .neg a => a.allSigs? P
    | .scale _ a => a.allSigs? P
    | .app _ sig xs => P sig && Term.allSigsSlots? P xs
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _ | .unitValue
    | .string _ | .bytesValue _ | .targetValue _ _ => true
  /-- 項のスロットの列の判定。 -/
  def Term.allSigsSlots? (P : SymbolSig → Bool) : List (Option Term) → Bool
    | [] => true
    | none :: xs => Term.allSigsSlots? P xs
    | some t :: xs => t.allSigs? P && Term.allSigsSlots? P xs
end

/-- 述語の中の全ての記号の適用の署名が `P` を満たすかの判定。 -/
def Pred.allSigs? (P : SymbolSig → Bool) : Pred → Bool
  | .truth | .falsity => true
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.allSigs? P && b.allSigs? P
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
      a.allSigs? P
  | .and p q | .or p q => Pred.allSigs? P p && Pred.allSigs? P q
  | .not p => Pred.allSigs? P p

/-- 宣言の引数の篩の全ての署名の型変数の番号が、行の型パラメータの数より小さい。 -/
def LogicDef.declTVarsBelow? (r : LogicDef) : Bool :=
  r.argumentRefinements.all (Pred.allSigs? (SymbolSig.tvarsBelow? r.tparams))

/-! ## 行の具体化

型変数の番号 `c` から先に、篩を消した型の列 `ts` を代入する（`Term.substTypeAt`・`Pred.substTypeAt` と同じ境界の規則）。
核の型の代入（`Ty.rawBind`）は使わず、宣言の型（`params`・`ret`）と停止の義務の型引数（`MetricObligation.typeArgs`）は
写さない。表は sort の位置ごとに `SortSlot.substTypeAt` で写す。 -/

/-- 節の具体化。 -/
def LogicClause.substTypeAt (c : Nat) (ts : List ErasedTy) (cl : LogicClause) : LogicClause :=
  ⟨cl.guard.substTypeAt c ts, cl.result.substTypeAt c ts⟩

/-- measure の具体化（明示した measure の項だけを写す。既定の measure は引数の位置だけを持つ）。 -/
def MeasureKind.substTypeAt (c : Nat) (ts : List ErasedTy) : MeasureKind → MeasureKind
  | .metric e => .metric (e.substTypeAt c ts)
  | .listLength i => .listLength i
  | .dataSize i => .dataSize i

/-- 停止の義務の項（引数と経路の条件）の具体化。型引数 `typeArgs` は呼出しの位置の文脈の型のまま残す（呼ばれる側の
measure の具体化に使う型で、項の置換済みの型として扱わない）。 -/
def MetricObligation.substTermsAt (c : Nat) (ts : List ErasedTy) (o : MetricObligation) : MetricObligation :=
  { o with arguments := o.arguments.map (Option.map (Term.substTypeAt c ts)),
           path := o.path.map (Pred.substTypeAt c ts) }

/-- 具体化した行の節。 -/
def LogicDef.instClauses (c : Nat) (ts : List ErasedTy) (r : LogicDef) : List LogicClause :=
  r.clauses.map (LogicClause.substTypeAt c ts)

/-- 具体化した行の引数の篩。 -/
def LogicDef.instArgumentRefinements (c : Nat) (ts : List ErasedTy) (r : LogicDef) : List Pred :=
  r.argumentRefinements.map (Pred.substTypeAt c ts)

/-- 具体化した行の評価の guard。 -/
def LogicDef.instEvalGuard (c : Nat) (ts : List ErasedTy) (r : LogicDef) : Pred := r.evalGuard.substTypeAt c ts

/-- 具体化した行の結果の篩。 -/
def LogicDef.instResultRefinement (c : Nat) (ts : List ErasedTy) (r : LogicDef) : Pred :=
  r.resultRefinement.substTypeAt c ts

/-- 具体化した行の measure。 -/
def LogicDef.instMeasure (c : Nat) (ts : List ErasedTy) (r : LogicDef) : MeasureKind := r.measure.substTypeAt c ts

/-- 具体化した行の停止の義務の項（義務の項の具体化）。各義務の型引数 `typeArgs` は具体化せず、呼出しの位置の文脈の型の
まま残す（`MetricObligation.substTermsAt`）。 -/
def LogicDef.instObligations (c : Nat) (ts : List ErasedTy) (r : LogicDef) : List MetricObligation :=
  r.obligations.map (MetricObligation.substTermsAt c ts)

/-- 具体化した行の引数の表。 -/
def LogicDef.instArgTable (c : Nat) (ts : List ErasedTy) (r : LogicDef) : List SortSlot :=
  r.argTable.map (SortSlot.substTypeAt c ts)

/-- 具体化した行の結果の表。 -/
def LogicDef.instResultTable (c : Nat) (ts : List ErasedTy) (r : LogicDef) : List SortSlot :=
  r.resultTable.map (SortSlot.substTypeAt c ts)

/-! ## 本体の検査の範囲の measure の項 -/

/-- 行の measure から、本体の検査の範囲（`ResultScope.recursion`）の measure の項を作る。`n` は仮引数の数、`params` は
仮引数の型。`decreases` の項はそのまま、既定のリストの長さは仮引数の型の位置（`Ty.reflectSlot`）が `.fixed .list` の
ときの長さの項、既定の値の大きさは位置が `.fixed .data` か `.fixed .list` のときの、その位置から選んだ署名の大きさの項
（`DefaultMeasureChoice.fits` が受ける場合と同じ）。仮引数の変数の番号は、最後の仮引数が 0。 -/
def LogicDef.measureTerm? (n : Nat) (params : List Ty) : MeasureKind → Option Term
  | .metric e => some e
  | .listLength i =>
    match params[i]? with
    | some a =>
      match a.reflectSlot with
      | .fixed .list => some (.measure .listLength (.var (n - 1 - i)))
      | _ => none
    | none => none
  | .dataSize i =>
    match params[i]? with
    | some a =>
      match a.reflectSlot with
      | .fixed .data => some (.app (.builtin .dataSize) (dataSizeSig .data) [some (.var (n - 1 - i))])
      | .fixed .list => some (.app (.builtin .dataSize) (dataSizeSig .list) [some (.var (n - 1 - i))])
      | _ => none
    | none => none

end Benitoite.Release.Refinement
