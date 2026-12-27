import Benitoite.Release.Refinement.Surface.ReflectCalls
import Benitoite.Release.Refinement.Surface.CheckInput
import Benitoite.Release.Refinement.Surface.CheckFormationBase
import Benitoite.Release.Refinement.StandardStatic
import Benitoite.Release.Refinement.SymbolSigSubst

/-!
# `@reflect` の宣言の検査

`@reflect` の宣言の検査の成功の条件 `Program.reflectDeclsOk` を、定義の表に入れる条件（`Program.reflectAdmitted`）と
別に書く。表から除かれた宣言を黙って通常の関数として型付けないため、実入口 `checkProgramAccepted` は、この条件が
偽なら断る。判定が辿る有限の名前の列（潜在効果の原子、data の名前、関数の名前）は実入口の `Check.Input` から作る。

measure は、`decreases e` を書いた関数ではその式（引数の文脈で sort が整数の論理の項に写せること。`Expr.reflectTerm?`）、書かない再帰の関数では処理系が既定の
規則で選んだ引数（`DefaultMeasureChoice`。停止の証明書と同じく処理系から受け取る）である。Lean は選んだ引数の番号の
範囲と型の種類を確かめ、measure の項を自分で作る。非負と減少は、停止の義務と停止の証明書の検査で確かめる。Lean は
選択の順（最初に示せた候補か）までは再現しない。
-/

namespace Benitoite.Release.Refinement

/-- 実入口の入力から作る有限の名前の列。原子は `formation.atoms`、data の名前は `dataNames`、data ごとの構成子の列は
型付けが使う一覧 `formation.ctors` である。 -/
def ReflectUniverse.ofInput (q : Surface.Check.Input) : ReflectUniverse :=
  { atoms := q.formation.atoms, dataNames := q.dataNames, ctors := q.formation.ctors }

/-- 型の sort の位置は、篩を消した型の sort の位置と等しい。 -/
theorem ErasedTy.reflectSlot_erase : (a : Ty) → a.erase.reflectSlot = a.reflectSlot
  | .refined a _ => by
      have ih := ErasedTy.reflectSlot_erase a
      simpa only [Ty.erase, Ty.reflectSlot] using ih
  | .base ι => by cases ι <;> simp [Ty.erase, Ty.reflectSlot, Ty.sortSlot, Ty.sort?, ErasedTy.reflectSlot]
  | .tvar i => by simp [Ty.erase, Ty.reflectSlot, ErasedTy.reflectSlot]
  | .opaque .. | .data .. | .list .. | .fn .. | .reference .. | .lazy .. | .cont .. | .map .. | .set .. | .bytes
  | .dict .. | .tapp .. | .ctor .. | .dependentFn .. | .external .. | .scoped .. | .pathBases | .scopePattern .. => by
      simp [Ty.erase, Ty.reflectSlot, Ty.sortSlot, Ty.sort?, ErasedTy.reflectSlot]

mutual
  /-- 篩を消した型の型変数 `tvar i` を型引数 `ts[i]` に替える（範囲の外は `none`）。`Ty.substAt` と違い計算できる。 -/
  def ErasedTy.inst (ts : List ErasedTy) : ErasedTy → Option ErasedTy
    | .tvar i => ts[i]?
    | .sort s => some (.sort s)
    | .data d args => (ErasedTyList.inst ts args).map (.data d)
    | .list a => (a.inst ts).map .list
    | .map k v => (k.inst ts).bind fun k' => (v.inst ts).map (.map k')
    | .set a => (a.inst ts).map .set
    | .other => some .other
  def ErasedTyList.inst (ts : List ErasedTy) : ErasedTyList → Option ErasedTyList
    | .nil => some .nil
    | .cons a as => (a.inst ts).bind fun a' => (ErasedTyList.inst ts as).map (.cons a')
end

mutual
  /-- 型に現れる型変数（`tvar i`・`tapp i _`）の番号が全て `nt` より小さいか（篩の述語は型変数を持たない）。 -/
  def Ty.reflectTVarsLt (nt : Nat) : Ty → Bool
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ | .opaque _ _ | .scoped _ _ _ => true
    | .data _ as | .external _ as => Ty.reflectTVarsLtList nt as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => a.reflectTVarsLt nt
    | .fn _ ps r e => Ty.reflectTVarsLtList nt ps && (r.reflectTVarsLt nt && EffR.reflectTVarsLt nt e)
    | .tvar i => decide (i < nt)
    | .cont b t e => b.reflectTVarsLt nt && (t.reflectTVarsLt nt && EffR.reflectTVarsLt nt e)
    | .map a b => a.reflectTVarsLt nt && b.reflectTVarsLt nt
    | .tapp i as => decide (i < nt) && Ty.reflectTVarsLtList nt as
    | .refined a _ => a.reflectTVarsLt nt
    | .dependentFn t => Tel.reflectTVarsLt nt t
  def Tel.reflectTVarsLt (nt : Nat) : Tel → Bool
    | .done r e => r.reflectTVarsLt nt && EffR.reflectTVarsLt nt e
    | .param _ a t => a.reflectTVarsLt nt && Tel.reflectTVarsLt nt t
  def Ty.reflectTVarsLtList (nt : Nat) : List Ty → Bool
    | [] => true
    | a :: as => a.reflectTVarsLt nt && Ty.reflectTVarsLtList nt as
  def EffR.reflectTVarsLt (nt : Nat) : EffR → Bool
    | .mk _ fs => Ty.reflectTVarsLtList nt fs
end

/-- 定数の項の sort。 -/
def Term.reflectConstSort? : Term → Option «Sort»
  | .integer _ => some .integer
  | .character _ => some .character
  | .float64 _ => some .float64
  | .float32 _ => some .float32
  | .decimal _ _ => some .decimal
  | .boolean _ => some .boolean
  | .unitValue => some .unit
  | .string _ => some .string
  | _ => none

namespace Surface

/-- 選んだ引数の番号が範囲にあり、型の種類（`Ty.reflectSlot`）が選択の種類と合うか。data の構造の measure
（`dataArg`）は data の引数とリストの引数に選べる（data の構造の再帰を含む成分では、リストの関数の measure も
`dataSize` にして、data の関数の measure と比べる）。 -/
def DefaultMeasureChoice.fits (d : FunDecl) : DefaultMeasureChoice → Bool
  | .integerArg i => match d.params[i]? with
    | some a => a.reflectInteger
    | none => false
  | .listArg i => match d.params[i]? with
    | some a => match a.reflectSlot with
      | .fixed .list => true
      | _ => false
    | none => false
  | .dataArg i => match d.params[i]? with
    | some a => match a.reflectSlot with
      | .fixed .data | .fixed .list => true
      | _ => false
    | none => false

/-- 選択から measure を作る。整数の引数は引数の変数（`n` 個の引数の `i` 番目は番号 `n-1-i`）で書く。 -/
def DefaultMeasureChoice.toMeasure (n : Nat) : DefaultMeasureChoice → MeasureKind
  | .integerArg i => .metric (.var (n - 1 - i))
  | .listArg i => .listLength i
  | .dataArg i => .dataSize i

/-- 整数の値の組込みの measure。 -/
def reflectMeasurePrim : PrimName → Option Measure
  | "List.length" => some .listLength
  | "Bytes.length" => some .bytesLength
  | "Map.size" => some .mapSize
  | "Set.size" => some .setSize
  | "String.byteLength" => some .stringBytes
  | "String.characterCount" => some .stringCharacters
  | "Character.toInteger" => some .characterCode
  | _ => none

/-- 本体が幅を広げる変換である標準の関数の束縛の名前。処理系は `UnsignedInteger8.toInteger(x)` を標準の関数の束縛
（`fn:n`）の呼出しとして出し、交換はそれを本体の鍵（正規名）の呼出しに写す。この名前の本体は核の本体の表
（`StandardStatic.coreFunctions`）が持ち、その本体は `Byte.toInteger.refined` の組込みを呼ぶだけである
（`reflectWideningNames_core`）。プログラムが同じ名前の定義を持つときは、幅を広げる変換として扱わない。 -/
def reflectWideningNames : List FunName :=
  [StandardAliasBodies.API.UnsignedInteger8_toInteger.name]

theorem reflectWideningNames_core :
    StandardStatic.coreFunctions.lookup "UnsignedInteger8.toInteger" = some (.core .b068) ∧
      StandardModel.Body.b068.original = StandardAliasBodies.API.UnsignedInteger8_toInteger.definition ∧
      StandardAliasBodies.API.UnsignedInteger8_toInteger.name = "UnsignedInteger8.toInteger" :=
  ⟨by rfl, rfl, rfl⟩

/-- `@reflect` の関数の呼出しを照らす宣言の型。型パラメータの数、仮引数の型（左から）、結果の型。 -/
structure ReflectCallSig where
  ntys : Nat
  params : List Ty
  ret : Ty

/-- 式から論理の項への写しが読む宣言。
- `locals`: 局所の番号 `i` の項と型。項を持たない（`none`）局所は、型が観測を持たない（`reflectSlot` が `.unobserved`）
  局所に限る。観測を持たない型の局所でも、多相の記号の適用などを束縛したものは項を保持する。観測の無い局所も
  番号を持つ。引数だけの文脈では、`i` 番目には `n-1-i` 番目の引数の型と、観測を持つ型なら `some (.var i)`、持たない型
  なら `none` を置く（`ReflectTermEnv.paramLocals`）。本体の束縛は、束縛する式の項を先頭に積む（項へ代入してから保存する）。
- `sigOf`: `@reflect` の関数の宣言の型。
- `conOf`: 構成子の data の名前、型パラメータの数、欄の型（宣言の順）。
- `accessorOf`: 欄の参照の関数の欄の参照、data の名前、型パラメータの数、欄の型。
- `widening`: 幅を広げる変換の名前（`ReflectEnv.widening`）。
- `ctorsOf`: data の構成子の名前の列（`Program.dataConstructors`）。record の更新の先が構成子一つの data であることを読む。
- `ntys`: 呼出し元の関数の型パラメータの数。式に書いた型引数と型の注釈の型変数の番号は、これより小さい。 -/
structure ReflectTermEnv where
  locals : List (Option Term × Ty)
  sigOf : FunName → Option ReflectCallSig
  conOf : ConName → Option (DataName × Nat × List Ty) := fun _ => none
  accessorOf : FunName → Option (FieldRef × DataName × Nat × Ty) := fun _ => none
  widening : FunName → Bool := fun _ => false
  ctorsOf : DataName → List ConName := fun _ => []
  ntys : Nat := 0

/-- 式に書いた型（型引数・注釈）の型変数が、呼出し元の型パラメータの範囲にあるか。 -/
def ReflectTermEnv.tysScoped (E : ReflectTermEnv) (ts : List Ty) : Bool := Ty.reflectTVarsLtList E.ntys ts

/-- 引数の型（左から）の局所の列。番号 `i` は `n-1-i` 番目の引数の変数 `.var i`（型が観測を持たない引数は `none`）。 -/
def ReflectTermEnv.paramLocals (params : List Ty) : List (Option Term × Ty) :=
  ((List.range params.length).zip params.reverse).map fun (i, a) =>
    (if a.reflectSlot == .unobserved then none else some (.var i), a)

/-- 局所の束縛を積む。 -/
def ReflectTermEnv.push (E : ReflectTermEnv) (t : Option Term) (a : Ty) : ReflectTermEnv :=
  { E with locals := (t, a) :: E.locals }

/-- 写した値: 項（項を持たない値は `none`）と、項の篩を消した型。項を持たない値は、型の `reflectSlot` が
`.unobserved` の値に限る（`ReflectValue.Fits`）。観測を持たない型でも、多相の記号の適用など、項を保持する場合がある。 -/
abbrev ReflectValue := Option Term × ErasedTy

/-- 値の項と型の組み合わせが写しの約束に合うか: 項を持たない値は観測を持たない型に限る（逆は求めない。観測を持たない
型でも、多相の記号の適用など、項を保持する場合がある）。型変数の位置（`.tvar`）には項を持たない値を置かない。 -/
def ReflectValue.Fits (x : ReflectValue) : Bool := x.1.isSome || x.2.reflectSlot == .unobserved

/-- 項を持つ値から項と型を取り出す（項を持たない値は `none`）。 -/
def ReflectValue.observed? : ReflectValue → Option (Term × ErasedTy)
  | (some t, a) => some (t, a)
  | (none, _) => none

/-- 構成子 `c` の位置 `k` の欄の値（欄の参照の関数、構成子のパターンの欄、record の更新で書かない欄が共有する）。
具体化した欄の型 `a` の sort の位置が固定の sort なら欄の参照の項、観測が無ければ観測を持たない欄の射影の項
（`fieldProjTerm`。設計書 4.11 節の決定で、定数の `none` に替えない）、型変数のままなら写さない。 -/
def reflectFieldValue? (d : DataName) (c : ConName) (k : Nat) (a : ErasedTy) (s : Term) : Option (Option Term) :=
  match a.reflectSlot with
  | .fixed so => some (some (.field ⟨d, c, k, so⟩ s))
  | .unobserved => some (some (fieldProjTerm d c k s))
  | .tvar _ => none

private def reflectIntTy : ErasedTy := .sort .integer

/-- 定数の項と、その型。 -/
private def reflectConstTerm (t : Term) : Option (Term × ErasedTy) :=
  t.reflectConstSort?.map fun s => (t, .sort s)

/-- 篩を消した型から記号の署名を作る。`typeArgs` は呼出しに書いた型引数の列（`ts`）の篩を消した型を位置ごとに
`reflectSlot` で読んだ列（型引数の sort の列）で、値の引数や結果の型からは作らない（値の引数と結果の sort が同じでも、
型引数の `SortSlot` の列が違う適用は区別できる）。`resultData` は具体化した結果の型から作る
（`ErasedTy.reflectResultData`。型引数の列の写しではない）。 -/
def reflectInstSig (ts : List ErasedTy) (args : List ErasedTy) (res : ErasedTy) : SymbolSig :=
  { arguments := args.map ErasedTy.reflectSlot, result := res.reflectSlot, resultData := res.reflectResultData,
    typeArgs := ts.map ErasedTy.reflectSlot }

/-- `@reflect` の関数 `f` の呼出し。型引数の数が宣言の型パラメータの数と等しく、引数を仮引数の順に並べられ
（`reflectArgsInOrder`）、各引数の型が、仮引数の型の篩を消して型引数で具体化した型と等しいこと。項の署名と結果の型は
具体化した後のもの。引数が呼ばれる側の引数の篩を満たすかは確かめない（篩の外の適用は展開しない）。 -/
def ReflectTermEnv.call? (E : ReflectTermEnv) (f : FunName) (ts : List Ty) (positions : List Nat)
    (xs : List ReflectValue) : Option ReflectValue :=
  (E.sigOf f).bind fun sig =>
    if ts.length == sig.ntys && E.tysScoped ts then
      let es := ts.map Ty.erase
      (reflectArgsInOrder sig.params.length positions xs).bind fun ordered =>
      (sig.params.mapM fun (a : Ty) => a.erase.inst es).bind fun want =>
      (sig.ret.erase.inst es).bind fun res =>
        if ordered.map Prod.snd == want && ordered.all ReflectValue.Fits then
          some (some (.app (.defined f) (reflectInstSig es want res) (ordered.map Prod.fst)), res)
        else none
    else none

/-- 構成子 `c` の構成（欄は宣言の順）。型引数の数が data の型パラメータの数と等しく、各欄の型が具体化した欄の型と
等しいこと。結果は `.data d (型引数の消した型)`。 -/
def ReflectTermEnv.con? (E : ReflectTermEnv) (c : ConName) (ts : List Ty) (xs : List ReflectValue) :
    Option ReflectValue :=
  (E.conOf c).bind fun (d, n, fields) =>
    if ts.length == n && E.tysScoped ts then
      let es := ts.map Ty.erase
      (fields.mapM fun (a : Ty) => a.erase.inst es).bind fun want =>
        if xs.map Prod.snd == want && xs.all ReflectValue.Fits then
          some (some (.dataValue c (xs.map Prod.fst)), .data d (.ofList es))
        else none
    else none

/-- 欄の参照の関数 `f` の呼出し（引数は受け手ちょうど一つで位置 `0`）。受け手の型が data の型引数で具体化した型と
等しいこと。項の欄の参照の結果の sort（`FieldRef.result`）は、具体化した欄の型の sort にする。観測を持たない欄は
`none` の値にし、具体化した後も型変数の欄は写さない（整数を代わりに置かない）。 -/
def ReflectTermEnv.accessor? (E : ReflectTermEnv) (f : FunName) (ts : List Ty) (positions : List Nat)
    (xs : List ReflectValue) : Option ReflectValue :=
  match E.accessorOf f, positions, xs with
  | some (r, d, n, fty), [0], [(some b, bty)] =>
    if ts.length == n && E.tysScoped ts then
      let es := ts.map Ty.erase
      if bty == .data d (.ofList es) then
        (fty.erase.inst es).bind fun res =>
          (reflectFieldValue? r.owner r.constructor r.position res b).map fun v => (v, res)
      else none
    else none
  | _, _, _ => none

/-- record の更新（書いた欄は新しい値、書かない欄は元の値の欄の参照。欄は宣言の順）。`n` は欄の数、`positions` は
書いた欄の位置、`b` は元の値（型が具体化した data の型であること）。更新の先は構成子が一つの data（record）の構成子で、
位置の数と値の数が等しく、位置に重複が無く、全ての位置が欄の数より小さいこと（範囲の外の位置・重複した位置・余りの値を
黙って捨てない）。位置と数の検査は、観測の有無に依らず書いた値の全体の列 `xs` で行う。書かない欄は、具体化した欄の型で
分ける（`reflectFieldValue?`: 固定の sort は欄の参照、観測が無ければ `none` の値、型変数のままなら写さない）。結果は
構成子の構成（`con?`）。 -/
def ReflectTermEnv.recordUpdate? (E : ReflectTermEnv) (c : ConName) (ts : List Ty) (n : Nat) (positions : List Nat)
    (b : ReflectValue) (xs : List ReflectValue) : Option ReflectValue :=
  if !(positions.length == xs.length && positions.eraseDups.length == positions.length && positions.all (· < n)) then none
  else
  match b with
  | (none, _) => none
  | (some base, bty) =>
  (E.conOf c).bind fun (d, _, fields) =>
    let es := ts.map Ty.erase
    if fields.length != n || bty != .data d (.ofList es) || E.ctorsOf d != [c] then none else
    (((List.range n).zip fields).mapM fun ((k, fty) : Nat × Ty) =>
      match positions.idxOf? k with
      | some j => xs[j]?
      | none => (fty.erase.inst es).bind fun (a : ErasedTy) =>
          (reflectFieldValue? d c k a base).map fun v => ((v, a) : ReflectValue)).bind (E.con? c ts)

/-- 幅を広げる変換の名前の組込み（数学の整数の読みでは引数そのもの）。 -/
def reflectWideningPrims : List PrimName :=
  ["Byte.toInteger.refined", "Integer8.toInteger.refined", "Integer16.toInteger.refined",
   "Integer32.toInteger.refined", "UnsignedInteger16.toInteger.refined", "UnsignedInteger32.toInteger.refined"]

/-- 幅を広げる変換の呼出し（引数ちょうど一つで位置 `0`、引数の型が整数）。項は引数の項そのもの。 -/
def reflectWidenTerm? (positions : List Nat) (xs : List (Term × ErasedTy)) : Option (Term × ErasedTy) :=
  match positions, xs with
  | [0], [x] => if x.2 == reflectIntTy then some (x.1, reflectIntTy) else none
  | _, _ => none

/-- 長さ・大きさの measure の組込みの呼出し（引数ちょうど一つで位置 `0`）。引数の型が、組込みの型引数で具体化した
入力の型と等しいこと。`List.length<A>` は `List<A>`、`Set.size<A>` は `Set<A>`、`Map.size<K, V>` は `Map<K, V>`、
`Bytes.length` は `Bytes`、`String.byteLength`・`String.characterCount` は `String`、`Character.toInteger` は `Character`。 -/
def reflectMeasureTerm? (b : PrimName) (ts : List Ty) (positions : List Nat) (xs : List (Term × ErasedTy)) :
    Option (Term × ErasedTy) :=
  match reflectMeasurePrim b, positions, xs with
  | some m, [0], [x] =>
    let want : Option ErasedTy := match m, ts with
      | .listLength, [a] => some (.list a.erase)
      | .setSize, [a] => some (.set a.erase)
      | .mapSize, [k, v] => some (.map k.erase v.erase)
      | .bytesLength, [] => some (.sort .bytes)
      | .stringBytes, [] | .stringCharacters, [] => some (.sort .string)
      | .characterCode, [] => some (.sort .character)
      | _, _ => none
    if want == some x.2 then some (.measure m x.1, reflectIntTy) else none
  | _, _, _ => none

/-- 組込みの呼出しの項（`decreases` と本体で共有する）。`positions`・`xs` は書いた順の引数の位置と項、`srcs` は書いた順の
引数の元の式である。型引数の型変数は呼出し元の型パラメータの範囲にあること（`tysScoped`）。
- 幅を広げる変換（`reflectWideningPrims`）: 型引数が空で、項は引数の項そのもの。
- 長さ・大きさの measure（`reflectMeasureTerm?`）。
- `String.matches(text, pattern)`: 型引数が空で、二つの引数が文字列、パターンの元の式が定数の式（`reflectPrimArgsOk`。
  写した後の項がリテラルかで決めない）。項は真偽値の `regexMatchTerm text pattern`。
- `String.isPattern(text)`: 型引数が空で、引数が文字列。項は真偽値の `regexPatternTerm text`。
`String.charactersIn` は述語になるので、本体の写しの `reflectCharactersIn?` が扱う（項は作らない）。 -/
def ReflectTermEnv.primCallObserved? (E : ReflectTermEnv) (b : PrimName) (ts : List Ty) (positions : List Nat)
    (srcs : List Expr) (xs : List (Term × ErasedTy)) : Option (Term × ErasedTy) :=
  if !E.tysScoped ts then none
  else if reflectWideningPrims.contains b then
    if ts.isEmpty then reflectWidenTerm? positions xs else none
  else if b == "String.matches" then
    if ts.isEmpty && reflectPrimArgsOk b positions srcs then
      match reflectArgsInOrder 2 positions xs with
      | some [t, p] => if t.2 == .sort .string && p.2 == .sort .string then
          some (regexMatchTerm t.1 p.1, .sort .boolean) else none
      | _ => none
    else none
  else if b == "String.isPattern" then
    match ts, positions, xs with
    | [], [0], [p] => if p.2 == .sort .string then some (regexPatternTerm p.1, .sort .boolean) else none
    | _, _, _ => none
  else reflectMeasureTerm? b ts positions xs

/-- 組込みの呼出しの値。組込みの引数は全て観測を持つこと（`primCallObserved?`）。 -/
def ReflectTermEnv.primCall? (E : ReflectTermEnv) (b : PrimName) (ts : List Ty) (positions : List Nat) (srcs : List Expr)
    (xs : List ReflectValue) : Option ReflectValue :=
  (xs.mapM ReflectValue.observed?).bind fun ys => (E.primCallObserved? b ts positions srcs ys).map fun (t, a) => (some t, a)

/-- `String.charactersIn(text, minimum, maximum)` の述語（本体の写しが使う）。型引数が空で、`text` が文字列、二つの端の
元の式が文字のリテラル（括弧で包んだ形を含む。`reflectPrimArgsOk`）であること。述語は `Pred.charactersIn text lo hi`。 -/
def reflectCharactersIn? (ts : List Ty) (positions : List Nat) (srcs : List Expr) (xs : List ReflectValue) :
    Option Pred :=
  if !ts.isEmpty then none else
  match reflectArgsInOrder 3 positions xs, reflectArgsInOrder 3 positions srcs with
  | some [(some t, ty), _, _], some [_, lo, hi] =>
    match lo.reflectCharLiteral?, hi.reflectCharLiteral? with
    | some l, some h => if ty == .sort .string then some (.charactersIn t l h) else none
    | _, _ => none
  | _, _ => none

/-- 名前の呼出しの項（`decreases` と本体で共有する）: `@reflect` の関数の呼出し、欄の参照、幅を広げる変換の順に試す。 -/
def ReflectTermEnv.funCall? (E : ReflectTermEnv) (f : FunName) (ts : List Ty) (positions : List Nat)
    (xs : List ReflectValue) : Option ReflectValue :=
  match E.call? f ts positions xs with
  | some x => some x
  | none => match E.accessor? f ts positions xs with
    | some x => some x
    | none =>
      if E.widening f && ts.isEmpty then
        (xs.mapM ReflectValue.observed?).bind fun ys => (reflectWidenTerm? positions ys).map fun (t, a) => (some t, a)
      else none

/-- 書いた順の引数の一つの扱い。`translate` は元の式を写し（分岐と停止の義務を集める）、`fixed` は写す代わりに確かめた
定数の項とその型を置く。 -/
inductive ReflectArgPlan where
  | translate
  | fixed (term : Term) (ty : ErasedTy)

/-- 書いた順の引数ごとの扱い（`decreases` と本体の写しで共有する）。`String.matches` のパターン（仮引数の位置 `1`）が
定数の式（`Expr.reflectPatternConstant?`）なら、その文字列のリテラルの項を置く（交換と処理系が定数のパターンの値を
計算して文字列の項にするのと同じ）。パターンでない引数とほかの呼出しの引数は写す（その義務を落とさない）。 -/
def reflectArgPlans (f : Expr) (positions : List Nat) (srcs : List Expr) : List ReflectArgPlan :=
  match f with
  | .primName b _ _ _ =>
    if b == "String.matches" then
      (positions.zip srcs).map fun (k, e) =>
        if k == 1 then
          match e.reflectPatternConstant? with
          | some str => .fixed (.string str) (.sort .string)
          | none => .translate
        else .translate
    else srcs.map fun _ => .translate
  | _ => srcs.map fun _ => .translate

/-- 扱いの列の先頭（列が尽きれば写す）。 -/
def ReflectArgPlan.headOf : List ReflectArgPlan → ReflectArgPlan
  | p :: _ => p
  | [] => .translate

/-- 整数の値（観測を持つ整数）の項。 -/
private def reflectIntOf? : ReflectValue → Option Term
  | (some t, a) => if a == reflectIntTy then some t else none
  | (none, _) => none

mutual
  /-- 式を論理の値（`ReflectValue`。項の有無と、項の篩を消した型）へ写す。式の構造の再帰で、燃料を使わない。項を
  持たない値は観測の無い型に限る。観測の無い型でも、多相の記号の適用などは項を保持する。
  - 局所の変数: `locals` に保存した値。
  - 定数: 整数の定数（`Expr.reflectIntegerConstant?`）と、そのほかのスカラーのリテラル。定数の参照は本体を写し、
    型が注釈の型の篩を消した型と等しいこと。
  - 整数の加減・符号の反転・定数倍・定数の除数の `div`・`mod`: 演算子の型が整数で、子が整数の項であること。
  - 長さ・大きさの measure の組込み（`reflectMeasureTerm?`）、幅を広げる変換（`reflectWidenTerm?`）。組込みの引数は
    観測を持つこと。
  - `@reflect` の関数の呼出し（`ReflectTermEnv.call?`）、欄の参照（`ReflectTermEnv.accessor?`）。
  - 構成子の構成、record の構成（位置を宣言の順に並べる）、リストのリテラル（各要素の型が要素の型と等しい）。構成子の
    欄・リストの要素・`@reflect` の関数の引数には、観測の無い位置に `none` の値を置く（位置と長さを保つ）。
  - 直接の呼出しになるパイプ: 左辺を位置 `0` の引数にした呼出し（型付けの `E_PipeCallDirect` と同じ並べ方）。
  それ以外の形は `none`。 -/
  def Expr.reflectValue? (E : ReflectTermEnv) : Expr → Option ReflectValue
    | .local i => (E.locals[i]?).bind fun (t, a) =>
        let x : ReflectValue := (t, a.erase)
        if x.Fits then some x else none
    | .literal l => match (Expr.literal l).reflectIntegerConstant? with
      | some k => some (some (.integer k), reflectIntTy)
      | none => (((Expr.literal l).valueOf?.bind Val.toTerm?).bind reflectConstTerm).map fun (t, a) => (some t, a)
    | .negInt m => (Expr.negInt m).reflectIntegerConstant?.map fun k => (some (.integer k), reflectIntTy)
    | .negInteger8 n => (Expr.negInteger8 n).reflectIntegerConstant?.map fun k => (some (.integer k), reflectIntTy)
    | .negInteger16 n => (Expr.negInteger16 n).reflectIntegerConstant?.map fun k => (some (.integer k), reflectIntTy)
    | .negInteger32 n => (Expr.negInteger32 n).reflectIntegerConstant?.map fun k => (some (.integer k), reflectIntTy)
    | .negFloat x => (((Expr.negFloat x).valueOf?.bind Val.toTerm?).bind reflectConstTerm).map fun (t, a) => (some t, a)
    | .negFloat32 x => (((Expr.negFloat32 x).valueOf?.bind Val.toTerm?).bind reflectConstTerm).map fun (t, a) => (some t, a)
    | .negDecimal n k => (((Expr.negDecimal n k).valueOf?.bind Val.toTerm?).bind reflectConstTerm).map fun (t, a) => (some t, a)
    | .unit => some (some .unitValue, .sort .unit)
    | .paren e => e.reflectValue? E
    | .constE t body => (body.reflectValue? E).bind fun x => if x.2 == t.erase && E.tysScoped [t] then some x else none
    | .neg t e =>
      if !t.reflectInteger then none
      else match e.reflectIntegerConstant? with
        | some k => some (some (.integer (-k)), reflectIntTy)
        | none => (e.reflectValue? E).bind fun x => (reflectIntOf? x).map fun a => (some (.neg a), reflectIntTy)
    | .binary .add t l r =>
      if !t.reflectInteger then none
      else (l.reflectValue? E).bind fun x => (r.reflectValue? E).bind fun y =>
        (reflectIntOf? x).bind fun a => (reflectIntOf? y).map fun b => (some (.add a b), reflectIntTy)
    | .binary .sub t l r =>
      if !t.reflectInteger then none
      else (l.reflectValue? E).bind fun x => (r.reflectValue? E).bind fun y =>
        (reflectIntOf? x).bind fun a => (reflectIntOf? y).map fun b => (some (.add a (.neg b)), reflectIntTy)
    | .binary .mul t l r =>
      if !t.reflectInteger then none
      else match l.reflectIntegerConstant?, r.reflectIntegerConstant? with
        | some k, _ => (r.reflectValue? E).bind fun y => (reflectIntOf? y).map fun b => (some (.scale k b), reflectIntTy)
        | none, some k => (l.reflectValue? E).bind fun x => (reflectIntOf? x).map fun a => (some (.scale k a), reflectIntTy)
        | none, none => none
    | .binary .intDiv t l r =>
      if !t.reflectInteger then none
      else match r.reflectIntegerConstant? with
        | some k => if k == 0 then none else (l.reflectValue? E).bind fun x => (reflectIntOf? x).map fun a =>
            (some (.app (.builtin .intDiv) LogicBuiltin.intDiv.signature [some a, some (.integer k)]), reflectIntTy)
        | none => none
    | .binary .mod t l r =>
      if !t.reflectInteger then none
      else match r.reflectIntegerConstant? with
        | some k => if k == 0 then none else (l.reflectValue? E).bind fun x => (reflectIntOf? x).map fun a =>
            (some (.app (.builtin .intMod) LogicBuiltin.intMod.signature [some a, some (.integer k)]), reflectIntTy)
        | none => none
    | .call (.primName b ts es rs) _ positions args =>
      (args.reflectValuesPlanned? E (reflectArgPlans (.primName b ts es rs) positions args.reflectList)).bind fun xs =>
      E.primCall? b ts positions args.reflectList xs
    | .call (.funName f ts _ _) _ positions args => (args.reflectValues? E).bind fun xs => E.funCall? f ts positions xs
    | .pipe l (.funName f ts _ _) => (l.reflectValue? E).bind fun x => E.funCall? f ts [0] [x]
    | .pipe l (.primName b ts _ _) => (l.reflectValue? E).bind fun x => E.primCall? b ts [0] [l] [x]
    | .pipe l (.call (.funName f ts _ _) _ positions args) => (l.reflectValue? E).bind fun x =>
      (args.reflectValues? E).bind fun xs => E.funCall? f ts (0 :: positions) (x :: xs)
    | .pipe l (.call (.primName b ts es rs) _ positions args) => (l.reflectValue? E).bind fun x =>
      (args.reflectValuesPlanned? E (reflectArgPlans (.primName b ts es rs) positions args.reflectList)).bind fun xs =>
      E.primCall? b ts (0 :: positions) (l :: args.reflectList) (x :: xs)
    | .pipe l (.conCall c ts args) => (l.reflectValue? E).bind fun x =>
      (args.reflectValues? E).bind fun xs => E.con? c ts (x :: xs)
    | .pipe l (.conValue c ts _ _) => (l.reflectValue? E).bind fun x => E.con? c ts [x]
    | .nullCon c ts => E.con? c ts []
    | .conCall c ts args => (args.reflectValues? E).bind fun xs => E.con? c ts xs
    | .record c ts positions args => (args.reflectValues? E).bind fun xs =>
      (E.conOf c).bind fun (_, _, fields) =>
        (reflectArgsInOrder fields.length positions xs).bind fun ordered => E.con? c ts ordered
    | .list a es => (es.reflectValues? E).bind fun xs =>
      if xs.all (·.2 == a.erase) && xs.all ReflectValue.Fits && E.tysScoped [a] then
        some (some (.listValue (xs.map Prod.fst)), .list a.erase)
      else none
    | .recordUpdate c ts n positions base args => (base.reflectValue? E).bind fun b =>
      (args.reflectValues? E).bind fun xs => E.recordUpdate? c ts n positions b xs
    | _ => none
  def Exprs.reflectValues? (E : ReflectTermEnv) : Exprs → Option (List ReflectValue)
    | .nil => some []
    | .cons e es => (e.reflectValue? E).bind fun x => (es.reflectValues? E).map (x :: ·)
  /-- 書いた順の引数の扱い（`reflectArgPlans`）に従う引数の列の写し。`fixed` の位置は元の式を写さず、置く項を使う。 -/
  def Exprs.reflectValuesPlanned? (E : ReflectTermEnv) (plans : List ReflectArgPlan) : Exprs → Option (List ReflectValue)
    | .nil => some []
    | .cons e es =>
      (match ReflectArgPlan.headOf plans with
        | .fixed t a => some (some t, a)
        | .translate => e.reflectValue? E : Option ReflectValue).bind fun x =>
      (es.reflectValuesPlanned? E plans.tail).map (x :: ·)
end

/-- 式を観測のある論理の項へ写す（`Expr.reflectValue?` の値が項を持つときだけ）。 -/
def Expr.reflectTerm? (E : ReflectTermEnv) (e : Expr) : Option (Term × ErasedTy) :=
  (e.reflectValue? E).bind ReflectValue.observed?

/-- 宣言の型パラメータの数 `n` に対応する型引数の列 `[.tvar 0, …, .tvar (n-1)]`。`ErasedTy.inst` が `.tvar i` を
呼出しの `i` 番目の型引数で読むのと同じ順である。 -/
def reflectDeclTypeArgs (n : Nat) : List SortSlot := (List.range n).map SortSlot.tvar

/-- `decreases` の式から呼ぶ、`@reflect` の関数の記号の署名（宣言の署名。引数と結果の sort の位置で、型変数の位置は
`tvar i`）。定義の表の記号の署名はこれで、呼出しの項の署名はこれを一つの型の代入で具体化したものである。
`typeArgs` は宣言の型パラメータの番号の列（`reflectDeclTypeArgs`）、`resultData` は結果の型が data のときの data の
名前と消した型引数（型変数を含みうる）である。 -/
def Program.reflectSymbolSig (p : Program) (f : FunName) : Option SymbolSig :=
  match p.defs f with
  | some d => if p.isReflectFun f then
      some { arguments := d.params.map Ty.reflectSlot, result := d.ret.reflectSlot,
             resultData := d.ret.erase.reflectResultData, typeArgs := reflectDeclTypeArgs d.tparams.length }
    else none
  | none => none

/-- `@reflect` の関数の宣言の型。 -/
def Program.reflectCallSig (p : Program) (f : FunName) : Option ReflectCallSig :=
  match p.defs f with
  | some d => if p.isReflectFun f then some { ntys := d.tparams.length, params := d.params, ret := d.ret } else none
  | none => none

/-- 欄の参照の関数の欄の参照と型（`Program.lookupFun` と同じく、通常の定義の無い名前だけ）。 -/
def Program.reflectAccessorOf (p : Program) (f : FunName) : Option (FieldRef × DataName × Nat × Ty) :=
  match p.defs f with
  | some _ => none
  | none => match p.accessors f with
    | some (c, k) => (p.cons c).bind fun cd =>
        (cd.args[k]?).map fun a => (accessorRef c cd k, cd.data, cd.ntys, a)
    | none => none

/-- 本体の写しが値の型として読む構成子の欄の型: 構成子の宣言の欄（`ConDecl.args`、宣言の順）。型付けの構成子と record
のパターン・構築・更新が読む欄と同じである。record の宣言の欄の篩の中の呼出しは、別に `Program.conFieldTys` で辿る。 -/
def Program.reflectValueFieldTys (p : Program) (c : ConName) : List Ty :=
  match p.cons c with
  | some cd => cd.args
  | none => []

/-- 式を論理の項へ写す環境の宣言の部分（局所の列は空）。幅を広げる変換は、断片の判定
（`ReflectEnv.ofProgramWithWidening`）と同じく、プログラムの関数の検索（通常の定義、欄の参照、構成子の判定。
`Program.reflectFunKind`）が何も見つけない幅を広げる変換の名前である。 -/
def Program.reflectTermDecls (p : Program) (locals : List (Option Term × Ty)) : ReflectTermEnv where
  locals := locals
  sigOf := p.reflectCallSig
  conOf c := (p.cons c).map fun cd => (cd.data, cd.ntys, cd.args)
  accessorOf := p.reflectAccessorOf
  widening f := reflectWideningNames.contains f && (p.reflectFunKind f).isNone
  ctorsOf := p.dataConstructors

/-- 定義 `d` の引数の文脈で、式を論理の項へ写す環境。 -/
def Program.reflectTermEnv (p : Program) (d : Def) : ReflectTermEnv :=
  { p.reflectTermDecls (ReflectTermEnv.paramLocals d.params) with ntys := d.tparams.length }

/-- `decreases e` の式の measure の項。式を論理の項へ写し、その型が整数のときだけ受ける（リストの引数を書いた
`decreases xs` は断り、`List.length` などの組込みに渡した形だけを受ける。既定の measure に置き換えない）。さらに、
作った項の sort が引数の文脈（最後の引数が番号 0）で整数で、記号の適用が署名に合うこと（`termSortCheck?`・
`termAppsFormed?`）を確かめる。分岐する形（`if`・`match`・比較）は一つの整数の項にならないので書けない。 -/
def Program.reflectDecreasesTerm? (p : Program) (d : Def) (e : Expr) : Option Term :=
  match e.reflectTerm? (p.reflectTermEnv d) with
  | some (t, .sort .integer) =>
    let Γ : Ctx := d.params.reverse.map some
    if CheckFormation.termSortCheck? Γ t == some .integer && CheckFormation.termAppsFormed? Γ t then some t else none
  | _ => none

/-- 本体が同じ成分の関数を呼ぶか（停止の義務がある関数か）。 -/
def Program.reflectRecursive (p : Program) (U : ReflectUniverse) (f : FunName) (d : Def) : Bool :=
  d.body.reflectUses.funs.any fun g => p.isReflectFun g && p.reflectSameComponent U f g

/-- 関数の measure。`decreases e` を書いた関数はその式の項（写せなければ `none`）。書かない関数のうち、再帰しない
関数は `.metric (.integer 0)`（停止の義務の列は空）、再帰する関数は処理系の選択 `choice f`（無いか、引数に合わなければ
`none`）。`decreases` を書いた関数では、選択があっても使わない。 -/
def Program.reflectMeasure (p : Program) (U : ReflectUniverse) (choice : FunName → Option DefaultMeasureChoice)
    (f : FunName) (d : Def) : Option MeasureKind :=
  match d.reflect with
  | some { decreases := some e } => (p.reflectDecreasesTerm? d e).map .metric
  | _ =>
    if p.reflectRecursive U f d then
      match choice f with
      | some c => if c.fits d.toFunDecl then some (c.toMeasure d.params.length) else none
      | none => none
    else some (.metric (.integer 0))

/-- 定義の表に入れる条件。`@reflect` の関数で、断片の判定に通り、呼出しの辺を集める data の宣言の名前が全て名前の列に
あり、`decreases` の式が同じ成分の関数を呼ばず、measure がある。 -/
def Program.reflectAdmitted (p : Program) (U : ReflectUniverse) (R : ReflectEnv)
    (choice : FunName → Option DefaultMeasureChoice) (f : FunName) : Bool :=
  match p.defs f with
  | some d =>
      p.isReflectFun f && d.reflectOk U R && p.reflectCallsComplete U d && p.reflectDecreasesOk U f d &&
        (p.reflectMeasure U choice f d).isSome
  | none => false

/-- 断片の判定の環境: プログラムから読み、幅を広げる変換の名前のうち、プログラムの関数の検索（通常の定義、欄の参照、
構成子の判定。`Program.reflectFunKind`）が何も見つけない名前を加える。`@reflect` の関数・欄の参照・判定の関数・幅を広げる
変換の四つの分類は、互いに排他である。 -/
def ReflectEnv.ofProgramWithWidening (p : Program) : ReflectEnv :=
  .ofProgram p (reflectWideningNames.filter fun f => (p.reflectFunKind f).isNone)

/-- `@reflect` の宣言の検査の成功の条件。`defNames` は通常の定義の名前の全体（実入口では `Check.Input.defs`）。
- `reflectNames` に重複が無い。
- `reflectNames` の全ての関数が存在して `reflect` を持ち、定義の表に入れる条件に通る。
- `reflect` を持つ全ての定義が `reflectNames` にある。

節が本体から得た節と一致することと、停止の義務の列が本体の全ての同じ成分の呼出しを覆うことは、表を本体から
作るので構成で成り立つ（交換から表を受け取る形にするときに、ここで照らす）。 -/
def Program.reflectDeclsOk (p : Program) (U : ReflectUniverse) (R : ReflectEnv)
    (choice : FunName → Option DefaultMeasureChoice) (defNames : List FunName) : Bool :=
  p.reflectNames.eraseDups.length == p.reflectNames.length &&
    p.reflectNames.all (p.reflectAdmitted U R choice) &&
    defNames.all fun f => match p.defs f with
      | some d => !d.reflect.isSome || p.reflectNames.contains f
      | none => true

/-- 実入口の宣言の検査。有限の名前の列と既定の measure の選択を入力から取り、幅を広げる変換の名前を標準の宣言から
作る（`ReflectEnv.ofProgramWithWidening`）。 -/
def Program.reflectDeclsOkFor (q : Check.Input) (p : Program) : Bool :=
  p.reflectDeclsOk (.ofInput q) (.ofProgramWithWidening p) q.reflectMeasures q.defs

/-- `reflectNames` の関数が表に入れる条件に通らなければ、宣言の検査は失敗する。 -/
theorem Program.reflectDeclsOk_of_not_admitted {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {defNames : List FunName} {f : FunName}
    (hf : f ∈ p.reflectNames) (ha : p.reflectAdmitted U R choice f = false) :
    p.reflectDeclsOk U R choice defNames = false := by
  have hall : p.reflectNames.all (p.reflectAdmitted U R choice) = false := by
    cases h : p.reflectNames.all (p.reflectAdmitted U R choice) with
    | false => rfl
    | true => rw [List.all_eq_true.mp h f hf] at ha; cases ha
  simp only [Program.reflectDeclsOk, hall, Bool.and_false, Bool.false_and]

namespace ReflectDeclarationsExamples

private def int : Ty := .base .integer
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def noEff : Eff := .mk (fun _ => false) []
private def nonNegative : Pred := .le (.integer 0) (.var 0)
private def one (e : Expr) : Exprs := .cons e .nil
private def call (f : FunName) (label : String) (e : Expr) : Expr :=
  .call (.funName f [] []) [some label] [0] (one e)
private def decl (name : String) (param ret : Ty) (body : Block) (reflect : Option ReflectDecl := some {}) : Def :=
  { tparams := [], neffs := 0, names := [name], params := [param], ret := ret, eff := noEff, reflect := reflect,
    body := body }

/-- `@reflect function spin(n: Integer) -> Integer` の `return spin(n: n)`。非負と分かる引数が無く、measure が無い。 -/
private def spin : Def := decl "n" int int (.last (.returnE int (call "spin" "n" (.local 0))))

/-- `sumTo(n: Integer{v | 0 <= v})`。 -/
private def sumTo : Def := decl "n" (.refined int nonNegative) int
  (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
    (.last (.binary .add int (.local 0) (call "sumTo" "n" (.binary .sub int (.local 0) (lit 1))))))))

/-- `three() -> Integer`（`@reflect`、再帰しない）。 -/
private def three : Def :=
  { tparams := [], neffs := 0, names := [], params := [], ret := int, eff := noEff, reflect := some {},
    body := .last (.returnE int (lit 3)) }

/-- `plain(n: Integer) -> Integer`（`@reflect` でない）。 -/
private def plain : Def := decl "n" int int (.last (.returnE int (.local 0))) none

private def program (names : List FunName) : Program where
  defs := fun f =>
    if f = "spin" then some spin else if f = "sumTo" then some sumTo
    else if f = "three" then some three else if f = "plain" then some plain else none
  cons := fun _ => none
  reflectNames := names

/-- 処理系の既定の選択（`sumTo` は引数 `n`）。 -/
private def choice : FunName → Option DefaultMeasureChoice := fun f => if f = "sumTo" then some (.integerArg 0) else none

private def ok (names : List FunName) (defs : List FunName := ["sumTo", "three", "plain"]) : Bool :=
  (program names).reflectDeclsOk {} (.ofProgram (program names)) choice defs

-- 正の例: 再帰の `sumTo`（処理系の選択 `n`）と再帰しない `three`。
#guard ok ["sumTo", "three"]
-- `spin` は `decreases` も処理系の選択も無いので断る。
#guard !ok ["sumTo", "three", "spin"] ["sumTo", "three", "spin"]
-- `reflectNames` の重複を断る。
#guard !ok ["sumTo", "sumTo", "three"]
-- `reflect` を持つが `reflectNames` に無い関数を断る。
#guard !ok ["sumTo"]
-- `reflect` を持たない関数を `reflectNames` に書けば断る。
#guard !ok ["sumTo", "three", "plain"]
-- 宣言の無い名前を `reflectNames` に書けば断る。
#guard !ok ["sumTo", "three", "missing"]
-- `@reflect` の無いプログラム（今の交換の入力の全て）は通る。
#guard (program []).reflectDeclsOk {} (.ofProgram (program [])) (fun _ => none) ["plain"]
#guard ({ defs := fun _ => none, cons := fun _ => none } : Program).reflectDeclsOk {} {
  reflect := fun _ => false, accessor := fun _ => false } (fun _ => none) []

-- measure: `sumTo` は処理系の選択の引数 `n`（番号 0）の整数の measure、`three` は再帰しないので `0`、`spin` は無い。
#guard match (program ["sumTo"]).reflectMeasure {} choice "sumTo" sumTo with
  | some (.metric (.var 0)) => true | _ => false
#guard match (program ["three"]).reflectMeasure {} choice "three" three with
  | some (.metric (.integer 0)) => true | _ => false
#guard ((program ["spin"]).reflectMeasure {} choice "spin" spin).isNone

/-! ### 処理系の既定の選択 -/

/-- `down(x: Integer{v | 0 <= v}, n: Integer{v | 0 <= v})` の `return if n <= 0 then 0 else down(x: x, n: n - 1) end if`。
二つ目の引数だけが減る。 -/
private def down : Def :=
  { tparams := [], neffs := 0, names := ["x", "n"], params := [.refined int nonNegative, .refined int nonNegative],
    ret := int, eff := noEff, reflect := some {},
    body := .last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (.call (.funName "down" [] []) [some "x", some "n"] [0, 1]
        (.cons (.local 1) (.cons (.binary .sub int (.local 0) (lit 1)) .nil)))))) }

/-- `repeat(xs: List[Integer], n: Integer{v | 0 <= v})`。リストは変わらず、整数が減る。 -/
private def repeatDef : Def :=
  { tparams := [], neffs := 0, names := ["xs", "n"], params := [.list int, .refined int nonNegative],
    ret := int, eff := noEff, reflect := some {},
    body := .last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (.call (.funName "repeat" [] []) [some "xs", some "n"] [0, 1]
        (.cons (.local 1) (.cons (.binary .sub int (.local 0) (lit 1)) .nil)))))) }

/-- `down1(n: Integer{v | 1 <= v + 1})`（構文では非負と読めない篩）。 -/
private def down1 : Def :=
  decl "n" (.refined int (.le (.integer 1) (.add (.var 0) (.integer 1)))) int
    (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (call "down1" "n" (.binary .sub int (.local 0) (lit 1)))))))

private def chosen : Program where
  defs := fun f => if f = "down" then some down else if f = "repeat" then some repeatDef
    else if f = "down1" then some down1 else none
  cons := fun _ => none
  reflectNames := ["down", "repeat", "down1"]

private def pick (c : Option DefaultMeasureChoice) : FunName → Option DefaultMeasureChoice := fun _ => c

-- 選んだ引数の measure が表に入る: `down` と `repeat` の二つ目の引数 `n`（番号 0）。
#guard match chosen.reflectMeasure {} (pick (some (.integerArg 1))) "down" down with
  | some (.metric (.var 0)) => true | _ => false
#guard match chosen.reflectMeasure {} (pick (some (.integerArg 1))) "repeat" repeatDef with
  | some (.metric (.var 0)) => true | _ => false
-- リストの引数の選択は構造の measure になる。
#guard match chosen.reflectMeasure {} (pick (some (.listArg 0))) "repeat" repeatDef with
  | some (.listLength 0) => true | _ => false
-- 範囲の外と種類の違いは断る。
#guard (chosen.reflectMeasure {} (pick (some (.integerArg 2))) "down" down).isNone
#guard (chosen.reflectMeasure {} (pick (some (.listArg 1))) "repeat" repeatDef).isNone
#guard (chosen.reflectMeasure {} (pick (some (.dataArg 0))) "down" down).isNone
-- data の構造の measure はリストの引数にも選べる（`repeat` の引数 0 はリスト）。
#guard match chosen.reflectMeasure {} (pick (some (.dataArg 0))) "repeat" repeatDef with
  | some (.dataSize 0) => true | _ => false
-- 構文では非負と読めない篩の引数も、処理系の選択があれば宣言の検査に通る（非負は停止の義務で確かめる）。
#guard chosen.reflectAdmitted {} (.ofProgram chosen) (pick (some (.integerArg 0))) "down1"
#guard !chosen.reflectAdmitted {} (.ofProgram chosen) (pick none) "down1"

/-! ### `decreases` の式 -/

private def withDecreases (e : Expr) : Def := { down1 with reflect := some { decreases := some e } }

-- 整数の項に写せる式は受け、写せない式（`()`）は断る。処理系の選択があっても `decreases` の式を使う。
#guard match chosen.reflectMeasure {} (pick (some (.integerArg 0))) "down1" (withDecreases (.local 0)) with
  | some (.metric (.var 0)) => true | _ => false
#guard (chosen.reflectMeasure {} (pick (some (.integerArg 0))) "down1" (withDecreases .unit)).isNone
#guard match chosen.reflectMeasure {} (pick none) "down1"
    (withDecreases (.binary .add int (.local 0) (lit 1))) with
  | some (.metric (.add (.var 0) (.integer 1))) => true | _ => false
-- リストの長さの measure の組込み。
private def lengthDecreases : Def :=
  { repeatDef with
    reflect := some { decreases := some (.call (.primName "List.length" [int] [] []) [some "list"] [0] (one (.local 1))) } }
#guard match chosen.reflectMeasure {} (pick none) "repeat" lengthDecreases with
  | some (.metric (.measure .listLength (.var 1))) => true | _ => false

/-! ### 式から論理の項への写し -/

-- 仮引数の順に並べる: 位置の数と引数の数が仮引数の数と等しく、全ての位置が埋まるときだけ。
#guard (reflectArgsInOrder 1 [0, 0] [10, 20]).isNone
#guard (reflectArgsInOrder 1 [0, 8] [10, 20]).isNone
#guard (reflectArgsInOrder 0 [0] [10]).isNone
#guard reflectArgsInOrder 3 [2, 0, 1] [10, 20, 30] = some [20, 30, 10]
#guard (reflectArgsInOrder 2 [0, 0] [10, 20]).isNone
#guard reflectArgsInOrder 0 [] ([] : List Nat) = some []

private def listLengthOf (e : Expr) : Expr := .call (.primName "List.length" [int] [] []) [some "list"] [0] (one e)
private def parens : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => .paren (parens k e)

-- 整数の引数への `List.length`、範囲の外の局所の変数、整数を受ける関数への真偽値の引数は、項にしない。
#guard (chosen.reflectDecreasesTerm? down1 (listLengthOf (.local 0))).isNone
#guard (chosen.reflectDecreasesTerm? down1 (listLengthOf (.local 99))).isNone
#guard (chosen.reflectDecreasesTerm? down1 (.local 99)).isNone
#guard (chosen.reflectDecreasesTerm? down1 (call "down1" "n" (.literal (.boolean true)))).isNone
-- 整数の引数の呼出しは項にする（`decreases` が同じ成分を呼ぶことは別の判定 `reflectDecreasesOk` が断る）。
#guard match chosen.reflectDecreasesTerm? down1 (call "down1" "n" (lit 0)) with
  | some (.app (.defined "down1") _ [some (.integer 0)]) => true | _ => false
-- 引数の位置の重複・余りのある呼出しは項にしない。
#guard (chosen.reflectDecreasesTerm? down1
  (.call (.funName "down1" [] []) [some "n", some "n"] [0, 0] (.cons (lit 0) (one (lit 1))))).isNone
#guard (chosen.reflectDecreasesTerm? down1
  (.call (.funName "down1" [] []) [some "n", none] [0, 1] (.cons (lit 0) (one (lit 1))))).isNone
-- 組込みの measure は引数がちょうど一つで位置が `0`。
#guard (chosen.reflectDecreasesTerm? repeatDef
  (.call (.primName "List.length" [int] [] []) [some "list"] [1] (one (.local 1)))).isNone
-- 式の深さに依らない: 括弧 64 重と 200 重の局所の変数。
#guard match chosen.reflectDecreasesTerm? down1 (parens 64 (.local 0)) with | some (.var 0) => true | _ => false
#guard match chosen.reflectDecreasesTerm? down1 (parens 200 (.local 0)) with | some (.var 0) => true | _ => false
-- 幅のあるリテラルと、符号の反転した定数の積。
#guard match chosen.reflectDecreasesTerm? down1 (.literal (.integer8 2)) with
  | some (.integer 2) => true | _ => false
#guard match chosen.reflectDecreasesTerm? down1 (.binary .mul int (.neg int (lit 2)) (.local 0)) with
  | some (.scale (-2) (.var 0)) => true | _ => false
#guard match chosen.reflectDecreasesTerm? down1 (.binary .mul int (.local 0) (.negInteger8 3)) with
  | some (.scale (-3) (.var 0)) => true | _ => false
#guard (chosen.reflectDecreasesTerm? down1 (.binary .mul int (.local 0) (.local 0))).isNone
-- 整数の定数の判定と値は同じ関数を読む。
#guard (Expr.literal (.integer8 2)).reflectIntegerConstant
#guard (Expr.neg int (lit 2)).reflectIntegerConstant? = some (-2)
#guard (Expr.constE int (.negInt ⟨5, by decide⟩)).reflectIntegerConstant? = some (-5)
-- リストの引数そのものは整数の項でないので断り、`List.length` に渡した形は受ける。
#guard (chosen.reflectDecreasesTerm? repeatDef (.local 1)).isNone
#guard match chosen.reflectDecreasesTerm? repeatDef (listLengthOf (.local 1)) with
  | some (.measure .listLength (.var 1)) => true | _ => false
-- 真偽値の式は整数の項でない。
#guard (chosen.reflectDecreasesTerm? down1 (.literal (.boolean true))).isNone

/-- 構成子を引数に取る `decreases f(d: D.Make(0))`（`D.Make` は整数の欄を一つ持つ）。 -/
private def dataArgF : Def := decl "d" (.data "D" []) int (.last (.returnE int (lit 0)))
private def dataArgG (e : Expr) : Def :=
  decl "n" (.refined int nonNegative) int (.last (.returnE int (lit 0))) (some { decreases := some e })
private def dataArg : Program where
  defs := fun f => if f = "f" then some dataArgF else if f = "g" then some (dataArgG (lit 0)) else none
  cons := fun c =>
    if c = "D.Make" then some ⟨"D", 0, [int]⟩ else if c = "D2.Make" then some ⟨"D2", 0, []⟩ else none
  reflectNames := ["f", "g"]

#guard match dataArg.reflectDecreasesTerm? (dataArgG (lit 0)) (call "f" "d" (.conCall "D.Make" [] (one (lit 0)))) with
  | some (.app (.defined "f") _ [some (.dataValue "D.Make" [some (.integer 0)])]) => true | _ => false
-- 欄の数か sort が合わない構成は項にしない。
#guard (dataArg.reflectDecreasesTerm? (dataArgG (lit 0)) (call "f" "d" (.nullCon "D.Make" []))).isNone
#guard (dataArg.reflectDecreasesTerm? (dataArgG (lit 0))
  (call "f" "d" (.conCall "D.Make" [] (one (.literal (.boolean true)))))).isNone

-- 別の data の構成子（`D2.Make`）を `D` の引数に渡す形は項にしない。
#guard (dataArg.reflectDecreasesTerm? (dataArgG (lit 0)) (call "f" "d" (.nullCon "D2.Make" []))).isNone

/-! ### 型の確かめ -/

-- 篩を消した型の sort の位置と `Ty.reflectSlot` の一致（`ErasedTy.reflectSlot_erase`）の例。
#guard [int, .refined int nonNegative, .list int, .tvar 1, .data "D" [int], .base .byte, .map int int,
  .fn [] [] int noEff].all fun a => a.erase.reflectSlot == a.reflectSlot
-- 型の代入: 範囲の外の型変数は `none`。
#guard (ErasedTy.list (.tvar 0)).inst [.sort .boolean] = some (.list (.sort .boolean))
#guard ((ErasedTy.list (.tvar 1)).inst [.sort .boolean]).isNone

/-- `@reflect function idT<A>(x: A) -> A`。 -/
private def idT : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := .tvar 0, eff := noEff,
    reflect := some {}, body := .last (.returnE (.tvar 0) (.local 0)) }
/-- `g(n: Integer{v | 0 <= v}, xs: List[Integer], r: R)`（`R` は整数の欄 `v` を一つ持つ record）。 -/
private def polyG : Def :=
  { tparams := [], neffs := 0, names := ["n", "xs", "r"], params := [.refined int nonNegative, .list int, .data "R" []],
    ret := int, eff := noEff, reflect := some {}, body := .last (.returnE int (lit 0)) }
/-- `fr(r: R)`・`fl(d: DL)`（`DL.Make` の欄は `List[Integer]`）・`wb(x: UnsignedInteger8)`。 -/
private def frDef : Def := decl "r" (.data "R" []) int (.last (.returnE int (lit 0)))
private def flDef : Def := decl "d" (.data "DL" []) int (.last (.returnE int (lit 0)))
private def wbDef : Def := decl "x" (.base .byte) int (.last (.returnE int (lit 0)))
private def poly : Program where
  defs := fun f => if f = "idT" then some idT else if f = "g" then some polyG else if f = "fr" then some frDef
    else if f = "fl" then some flDef else if f = "wb" then some wbDef else none
  cons := fun c => if c = "R" then some ⟨"R", 0, [int]⟩ else if c = "DL.Make" then some ⟨"DL", 0, [.list int]⟩ else none
  records := fun c => if c = "R" then some ⟨"R", 0, [("v", int)]⟩ else none
  accessors := fun f => if f = "v" then some ("R", 0) else none
  reflectNames := ["idT", "g", "fr", "fl", "wb"]

private def callT (ts : List Ty) (e : Expr) : Expr := .call (.funName "idT" ts []) [some "x"] [0] (one e)
private def gTerm (e : Expr) : Option Term := poly.reflectDecreasesTerm? polyG e

-- 項の署名は呼出しの型引数で具体化した署名で、項の sort は整数（引数 `n` は番号 2）。
#guard match gTerm (callT [int] (.local 2)) with
  | some t@(.app (.defined "idT") { arguments := [.fixed .integer], result := .fixed .integer, resultData := none,
                                      typeArgs := [.fixed .integer] }
      [some (.var 2)]) => CheckFormation.termSortCheck? (polyG.params.reverse.map some) t == some .integer
  | _ => false
-- 型引数の余り・不足は項にしない。
#guard (gTerm (callT [int, .base .boolean] (.local 2))).isNone
#guard (gTerm (callT [] (.local 2))).isNone
-- 型引数と引数の型が合わない呼出し、結果が整数でない呼出しは項にしない。
#guard (gTerm (callT [.base .boolean] (.local 2))).isNone
#guard (gTerm (.binary .add int (callT [.base .boolean] (.literal (.boolean true))) (lit 1))).isNone
-- 組込みの measure の型引数: `List.length<Integer>(xs)` は受け、`List.length<Boolean>(xs)` と型引数の無い形は断る。
#guard match gTerm (.call (.primName "List.length" [int] [] []) [some "list"] [0] (one (.local 1))) with
  | some (.measure .listLength (.var 1)) => true | _ => false
#guard (gTerm (.call (.primName "List.length" [.base .boolean] [] []) [some "list"] [0] (one (.local 1)))).isNone
#guard (gTerm (.call (.primName "List.length" [] [] []) [some "list"] [0] (one (.local 1)))).isNone

-- 定数の畳み込みは、符号の反転と定数の参照の型が整数のときだけ。
#guard (gTerm (.neg int (.neg (.base .boolean) (lit 2)))).isNone
#guard (gTerm (.binary .mul int (.neg (.base .boolean) (lit 2)) (.local 2))).isNone
#guard (gTerm (.constE (.base .boolean) (lit 2))).isNone
#guard (Expr.neg (.base .boolean) (lit 2)).reflectIntegerConstant?.isNone
#guard match gTerm (.neg int (.neg int (lit 2))) with | some (.integer 2) => true | _ => false
#guard match gTerm (.constE int (.negInt ⟨5, by decide⟩)) with | some (.integer (-5)) => true | _ => false

/-! ### 写しの範囲 -/

-- record の構成 `fr(r: R(2))`。
#guard match gTerm (call "fr" "r" (.record "R" [] [0] (one (lit 2)))) with
  | some (.app (.defined "fr") _ [some (.dataValue "R" [some (.integer 2)])]) => true | _ => false
-- 欄が `List[Integer]` の構成子 `DL.Make([2])`。
#guard match gTerm (call "fl" "d" (.conCall "DL.Make" [] (one (.list int (one (lit 2)))))) with
  | some (.app (.defined "fl") _ [some (.dataValue "DL.Make" [some (.listValue [some (.integer 2)])])]) => true
  | _ => false
-- 要素の型の違うリストは項にしない。
#guard (gTerm (call "fl" "d" (.conCall "DL.Make" [] (one (.list (.base .boolean) (one (.literal (.boolean true)))))))).isNone
-- 欄の参照 `r.v`（`r` は番号 0）。
#guard match gTerm (.call (.funName "v" [] []) [some "value"] [0] (one (.local 0))) with
  | some (.field ⟨"R", "R", 0, .integer⟩ (.var 0)) => true | _ => false
-- 幅を広げる変換 `UnsignedInteger8.toInteger(x)` を `decreases` で受ける（項は引数そのもの）。
#guard match poly.reflectDecreasesTerm? wbDef
    (.call (.funName "UnsignedInteger8.toInteger" [] []) [none] [0] (one (.local 0))) with
  | some (.var 0) => true | _ => false
-- 定数の除数の整数の除算と剰余。除数が局所か 0 なら項にしない。
#guard match gTerm (.binary .intDiv int (.local 2) (lit 2)) with
  | some (.app (.builtin .intDiv) _ [some (.var 2), some (.integer 2)]) => true | _ => false
#guard match gTerm (.binary .mod int (.local 2) (lit 3)) with
  | some (.app (.builtin .intMod) _ [some (.var 2), some (.integer 3)]) => true | _ => false
#guard (gTerm (.binary .intDiv int (.local 2) (.local 2))).isNone
#guard (gTerm (.binary .intDiv int (.local 2) (lit 0))).isNone
#guard (gTerm (.binary .div int (.local 2) (lit 2))).isNone
-- 直接の呼出しになるパイプ `n |> idT<Integer>`。
#guard match gTerm (.pipe (.local 2) (.funName "idT" [int] [])) with
  | some (.app (.defined "idT") _ [some (.var 2)]) => true | _ => false

/-! ### 幅を広げる変換 -/

/-- `@reflect function widen(x: UnsignedInteger8) -> Integer` の `return UnsignedInteger8.toInteger(x)`（交換の写した後の
形: 本体の鍵の名前の呼出し）。 -/
private def widen : Def :=
  decl "x" (.base .byte) int (.last (.returnE int
    (.call (.funName "UnsignedInteger8.toInteger" [] []) [none] [0] (one (.local 0)))))

private def widenProgram (shadow : Bool) : Program where
  defs := fun f => if f = "widen" then some widen
    else if shadow && f = "UnsignedInteger8.toInteger" then some { three with reflect := none } else none
  cons := fun _ => none
  reflectNames := ["widen"]

#guard (widenProgram false).reflectDeclsOk {} (.ofProgramWithWidening (widenProgram false)) (fun _ => none) ["widen"]
-- 同じ名前の利用者の定義（`@reflect` でない）は幅を広げる変換でないので断る。
#guard !(widenProgram true).reflectDeclsOk {} (.ofProgramWithWidening (widenProgram true)) (fun _ => none)
  ["widen", "UnsignedInteger8.toInteger"]
-- 幅を広げる変換の名前を渡さない環境では断る。
#guard !(widenProgram false).reflectDeclsOk {} (.ofProgram (widenProgram false)) (fun _ => none) ["widen"]

/-- `spin` だけを `@reflect` にしたプログラム。処理系の選択が無ければ、どの名前の列の下でも表に入れる条件に通らない。 -/
def spinProgram : Program where
  defs := fun f => if f = "spin" then some spin else none
  cons := fun _ => none
  reflectNames := ["spin"]

theorem spin_not_admitted (U : ReflectUniverse) (R : ReflectEnv) (choice : FunName → Option DefaultMeasureChoice)
    (hc : choice "spin" = none) :
    spinProgram.reflectAdmitted U R choice "spin" = false := by
  have hfuns : spin.body.reflectUses.funs = ["spin"] := by decide
  have hfun : spinProgram.isReflectFun "spin" = true := by decide
  have hrec : spinProgram.reflectRecursive U "spin" spin = true := by
    unfold Program.reflectRecursive
    rw [hfuns]
    simp [hfun, Program.reflectSameComponent]
  have hr : spin.reflect = some {} := rfl
  have hm : spinProgram.reflectMeasure U choice "spin" spin = none := by
    unfold Program.reflectMeasure
    rw [hr]
    simp only [hrec, hc, ↓reduceIte]
  have hd : spinProgram.defs "spin" = some spin := rfl
  unfold Program.reflectAdmitted
  rw [hd]
  simp only [hm, Option.isSome_none, Bool.and_false]

theorem spin_declarations_fail (U : ReflectUniverse) (R : ReflectEnv) (choice : FunName → Option DefaultMeasureChoice)
    (hc : choice "spin" = none) (defNames : List FunName) :
    spinProgram.reflectDeclsOk U R choice defNames = false :=
  Program.reflectDeclsOk_of_not_admitted (by simp [spinProgram]) (spin_not_admitted U R choice hc)

end ReflectDeclarationsExamples

end Surface

end Benitoite.Release.Refinement
