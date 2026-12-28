import Benitoite.Release.Refinement.Surface.ReflectCoverage
import Benitoite.Release.Refinement.Surface.ReflectTypeArgsCheck
import Benitoite.Release.Refinement.Surface.ReflectEraseRanges

/-!
# `@reflect` の関数の本体から定義の表へ

`@reflect` の関数の本体を、節（guard と結果の項）の列と停止の義務の列へ写し、定義の表 `Program.reflectDefs` を作る。
式は「guard と項と型の組」の列（`ReflectSlotCase`）へ写す。一つの項になる式は guard が真の一つの組、真偽値の式 `P` は
`(P, true)` と `(¬P, false)` の二つの組、子が複数ある式は子の組の列の直積（guard は連言）である。`if`・`match`・束縛の
列は、枝ごとの組の列を経路の条件で包んで連ねる。束縛は、束縛する式の項を局所の列に積んでから続きを写す（項へ代入して
から保存する）。節の順と停止の義務の順は、左から右の辿りで決める。停止の義務は、外の呼出しを先に、その引数の中の
呼出しを左から後に並べる。

`match` の腕のパターンの変数の型は、網羅の判定と同じく型付けの案内（`E_Match` の照合する値の型）から読み、構成子の
欄の型をその型引数で具体化する。通常の束縛は構文の注釈の型を使う。写せない形は `none` で、その関数は定義の表に
入らない（実入口の宣言の検査が断る）。
-/

namespace Benitoite.Release.Refinement.Surface
open Check CheckAdmissible

/-- 写しの中の一つの場合: guard、値の項（項を持たない値は `none`。`ReflectValue`）、項の篩を消した型。 -/
abbrev ReflectSlotCase := Pred × Option Term × ErasedTy

/-- 写しの中の結果: 場合の列と停止の義務の列。観測の無い式の場合と義務も全て集める。 -/
structure ReflectSlotOut where
  cases : List ReflectSlotCase
  obligations : List MetricObligation := []

/-- 本体の写しの一つの場合: guard、項、項の篩を消した型。 -/
abbrev ReflectCase := Pred × Term × ErasedTy

/-- 本体の写しの結果: 場合の列と停止の義務の列。 -/
structure ReflectOut where
  cases : List ReflectCase
  obligations : List MetricObligation := []

/-- 本体の写しの結果。全ての場合の値が項を持つこと（結果の型が観測を持たない `@reflect` の関数は、宣言の署名の条件と
`Program.reflectBodyOut?` の入口で断る）。 -/
def ReflectSlotOut.observed? (o : ReflectSlotOut) : Option ReflectOut :=
  (o.cases.mapM fun ((g, t, a) : ReflectSlotCase) => t.map fun t => ((g, t, a) : ReflectCase)).map fun cs =>
    { cases := cs, obligations := o.obligations }

/-- 真を省き、偽を吸収する連言。 -/
def reflectAnd : Pred → Pred → Pred
  | .truth, q => q
  | p, .truth => p
  | .falsity, _ => .falsity
  | _, .falsity => .falsity
  | p, q => .and p q

/-- 真と偽を入れ替える否定。 -/
def reflectNot : Pred → Pred
  | .truth => .falsity
  | .falsity => .truth
  | p => .not p

/-- 選言（空なら偽）。 -/
def reflectOrList : List Pred → Pred
  | [] => .falsity
  | [p] => p
  | p :: ps => .or p (reflectOrList ps)

/-- 経路に条件を足す（真は足さない）。 -/
def reflectPathWith (path : List Pred) : Pred → List Pred
  | .truth => path
  | g => path ++ [g]

/-- 場合の guard を条件で包む。 -/
def ReflectSlotCase.guarded (p : Pred) (c : ReflectSlotCase) : ReflectSlotCase := (reflectAnd p c.1, c.2)

/-- 真偽値の項の述語（真偽値の等号 `.compare .boolean .eq`。`Pred.eq` は整数の等号）。 -/
def reflectBoolAtom : Term → Pred
  | .boolean true => .truth
  | .boolean false => .falsity
  | t => .compare .boolean .eq t (.boolean true)

/-- 真偽値の場合の列が真になる条件（真の場合の guard の選言）。真偽値でない場合があれば `none`。 -/
def reflectCasesPred? (cs : List ReflectSlotCase) : Option Pred :=
  (cs.mapM fun (c : ReflectSlotCase) =>
    if c.2.2 == ErasedTy.sort .boolean then c.2.1.map fun t => (c.1, t) else (none : Option (Pred × Term))).map
    fun (bs : List (Pred × Term)) =>
    reflectOrList (bs.filterMap fun (g, t) =>
      match reflectBoolAtom t with
      | .falsity => none
      | a => some (reflectAnd g a))

/-- guard が偽の場合を除く。 -/
def reflectLive (cs : List ReflectSlotCase) : List ReflectSlotCase :=
  cs.filter fun c => match c.1 with | .falsity => false | _ => true

/-- 述語 `P` の二つの場合（guard が偽になる場合は除く）。 -/
def reflectPredCases (g P : Pred) : List ReflectSlotCase :=
  reflectLive [(reflectAnd g P, some (.boolean true), .sort .boolean),
    (reflectAnd g (reflectNot P), some (.boolean false), .sort .boolean)]

/-- 真偽値の項は述語の二つの場合に分け、ほかの項は一つの場合にする。 -/
def reflectTermCases (g : Pred) (x : ReflectValue) : List ReflectSlotCase :=
  match x with
  | (some t, a) => if a == .sort .boolean then reflectPredCases g (reflectBoolAtom t) else [(g, some t, a)]
  | (none, a) => [(g, none, a)]

/-- 子の場合の列の直積。guard は連言。 -/
def reflectProduct : List (List ReflectSlotCase) → List (Pred × List ReflectValue)
  | [] => [(.truth, [])]
  | cs :: rest => cs.flatMap fun (g, t, a) => (reflectProduct rest).map fun (g', xs) => (reflectAnd g g', (t, a) :: xs)

/-- 直積の各組から、節点の項を作る（一つでも作れなければ `none`）。 -/
def reflectCombineProd (prod : List (Pred × List ReflectValue))
    (build : List ReflectValue → Option ReflectValue) : Option (List ReflectSlotCase) :=
  (prod.mapM fun (g, xs) => (build xs).map (reflectTermCases g)).map List.flatten

/-- 子の場合の直積の各組から、節点の項を作る（一つでも作れなければ `none`）。 -/
def reflectCombine (children : List (List ReflectSlotCase)) (build : List ReflectValue → Option ReflectValue) :
    Option (List ReflectSlotCase) :=
  reflectCombineProd (reflectProduct children) build

/-- 子の場合の直積の各組から、節点の述語を作る。 -/
def reflectCombinePred (children : List (List ReflectSlotCase)) (build : List ReflectValue → Option Pred) :
    Option (List ReflectSlotCase) :=
  ((reflectProduct children).mapM fun (g, xs) => (build xs).map (reflectPredCases g)).map List.flatten

/-- 子の結果を並べる（場合の列と、左から右の義務）。 -/
def reflectOuts (os : List ReflectSlotOut) : List (List ReflectSlotCase) × List MetricObligation :=
  (os.map (·.cases), os.flatMap (·.obligations))

/-- 比較の演算子。 -/
def reflectComparison? : BinOp → Option Comparison
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | _ => none

/-- 比較の述語。整数は `.le`・`.lt`・`.eq`、ほかの等号と順序を書けるスカラーは `.compare`。 -/
def reflectCompare (op : BinOp) (s : ErasedTy) (a b : Term) : Option Pred :=
  match op, s with
  | .eq, .sort .integer => some (.eq a b)
  | .ne, .sort .integer => some (.not (.eq a b))
  | .lt, .sort .integer => some (.lt a b)
  | .le, .sort .integer => some (.le a b)
  | .gt, .sort .integer => some (.lt b a)
  | .ge, .sort .integer => some (.le b a)
  | op, .sort s => if reflectScalarSort s then (reflectComparison? op).map fun c => .compare s c a b else none
  | _, _ => none

/-- 値の範囲のパターンの端の整数。 -/
def _root_.Benitoite.Release.Refinement.Const.reflectInt? : Const → Option Int
  | .integer n => some n.val
  | .byte n => some (Int.ofNat n)
  | .integer8 n | .integer16 n | .integer32 n | .unsignedInteger16 n | .unsignedInteger32 n
  | .unsignedInteger64 n => some n
  | _ => none

/-- 型付けの案内の、同じ式・ブロックに掛かる篩と包摂の層を外す。 -/
def Check.Guide.reflectPeel : Guide → Guide
  | .node .E_Refine _ [g] | .node .E_Sub _ [g] | .node .B_Sub _ [g] => g.reflectPeel
  | g => g

/-- 本体の写しが読む宣言。`same` は停止の義務を作る呼出しの相手（同じ成分の `@reflect` の関数）、`testerOf` は
構成子の判定の関数の構成子、`cons`・`fieldTys` は構成子の宣言と欄の型（実入口では構成子の宣言の欄。
`Program.reflectValueFieldTys`）、`formation` は欄の型を
型引数で具体化する型付けの入力である。 -/
structure ReflectBodyEnv where
  same : FunName → Bool
  testerOf : FunName → Option ConName := fun _ => none
  cons : ConName → Option ConDecl := fun _ => none
  fieldTys : ConName → List Ty := fun _ => []
  formation : CheckFormation.Input

/-- 照合する値の型（篩を外した data の型）で具体化した構成子の欄の型。 -/
def ReflectBodyEnv.conFields? (B : ReflectBodyEnv) (c : ConName) (a : Ty) : Option (DataName × List Ty) :=
  match a.stripTopRefinements with
  | .data d ts => (B.cons c).bind fun cd =>
      if cd.data == d && ts.length == cd.ntys then
        some (d, (B.fieldTys c).map (CheckFormation.substTy B.formation ts []))
      else none
  | _ => none

/-- 構成子の欄の値（`reflectFieldValue?` を具体化した欄の型で読む）。欄の型が観測を持たなければ欄の射影の項、型変数の
ままなら写さない。照合する値が項を持たなければ写さない。 -/
def reflectFieldTerm? (d : DataName) (c : ConName) (k : Nat) (fty : Ty) (s : Option Term) : Option (Option Term) :=
  s.bind fun s => reflectFieldValue? d c k fty.erase s

/-- 要素の値（要素の型の sort の位置で分ける）。固定の sort は `listAt` の項、観測が無ければ結果の位置が `unobserved` の
`listAt` の項、型変数のままなら写さない。 -/
def reflectElemValue? (e : Ty) (s : Term) (k : Term) (rd : Option (DataName × ErasedTyList)) : Option (Option Term) :=
  match e.erase.reflectSlot with
  | .fixed so => some (some (listAtTerm so s k rd))
  | .unobserved => some (some (listAtUnobservedTerm s k))
  | .tvar _ => none

mutual
  /-- パターンの照合の条件と、束縛（左から。値の項と型）。照合する値の項 `s`（観測の無い値は `none`）とその型 `a`。
  観測の無い値に置けるパターンは `_` と変数だけである（ほかのパターンは値の項を読む）。 -/
  def Pattern.reflectMatch? (B : ReflectBodyEnv) (s : Option Term) (a : Ty) :
      Pattern → Option (Pred × List (Option Term × Ty))
    | .wild => some (.truth, [])
    | .var => some (.truth, [(s, a)])
    | .unit => s.map fun _ => (.truth, [])
    | .integer n => s.map fun s => (.eq s (.integer (Int.ofNat n.val)), [])
    | .negInt m => s.map fun s => (.eq s (.integer (-Int.ofNat m.val)), [])
    | .boolean b => s.map fun s => (.compare .boolean .eq s (.boolean b), [])
    | .character c => s.map fun s => (.compare .character .eq s (.character c), [])
    | .string t => s.map fun s => (.compare .string .eq s (.string t), [])
    | .range lo hi => s.bind fun s => match lo.reflectInt?, hi.reflectInt?, lo, hi with
      | some l, some h, _, _ => some (.and (.le (.integer l) s) (.le s (.integer h)), [])
      | _, _, .character l, .character h =>
          some (.and (.compare .character .le (.character l) s) (.compare .character .le s (.character h)), [])
      | _, _, _, _ => none
    | .con _ c args => s.bind fun st => (B.conFields? c a).bind fun (d, fs) =>
        (Pattern.reflectMatchFields? B st d c 0 fs args).map fun (p, bs) => (reflectAnd (.constructorIs st c) p, bs)
    | .record c n positions args => s.bind fun st => (B.conFields? c a).bind fun (d, fs) =>
        -- 位置の条件は `Pattern.Valid` と同じ判定（数の一致・空でない・重複しない・範囲の中）。型付けを経ずに呼ばれても、
        -- 同じ欄を二度書いたパターンの束縛を積まない。
        if fs.length == n && recordPatPositionsOkB n positions args.length then
          (Pattern.reflectMatchRecord? B st d c fs positions args).map fun (p, bs) =>
            -- 束縛の順は宣言の順。
            (reflectAnd (.constructorIs st c) p, ((bs.mergeSort fun x y => x.1 ≤ y.1).flatMap (·.2)))
        else none
    | .list before rest after => s.bind fun s => match a.stripTopRefinements with
      | .list e =>
        let n := before.length
        let m := after.length
        let len := Term.measure .listLength s
        let lenCond : Pred := match rest with
          | none => .eq len (.integer (n + m))
          | some _ => .le (.integer (n + m)) len
        -- 残りの束縛は `listSlice s n (len - m)`（前の要素の後、後の要素の前に並ぶ）。
        let restBind : List (Option Term × Ty) := match rest with
          | some .bind => [(some (listSliceTerm s (.integer n) (.add len (.integer (-(m : Int))))), .list e)]
          | _ => []
        -- 要素の項の署名の data の情報: 要素の型が data なら、その名前と消した型引数（`Term.HasData.app` が読む）。
        -- 型変数の要素は持たない。
        let rd : Option (DataName × ErasedTyList) := match e.erase with
          | .data d es => some (d, es)
          | _ => none
        -- 要素の値は、要素の項を作る位置（要素のパターンが `_` でない位置）でだけ求める。
        (Pattern.reflectMatchElems? B e (fun k => reflectElemValue? e s (.integer k) rd) 0 before).bind
          fun (p1, b1) =>
        (Pattern.reflectMatchElems? B e
            (fun j => reflectElemValue? e s (.add len (.integer ((j : Int) - m))) rd) 0 after).map
          fun (p2, b2) => (reflectAnd lenCond (reflectAnd p1 p2), b1 ++ restBind ++ b2)
      | _ => none
  /-- 構成子の欄の列のパターン（宣言の順）。 -/
  def Pattern.reflectMatchFields? (B : ReflectBodyEnv) (s : Term) (d : DataName) (c : ConName) :
      Nat → List Ty → List Pattern → Option (Pred × List (Option Term × Ty))
    | _, [], [] => some (.truth, [])
    | k, fty :: ftys, q :: qs =>
      ((match q with
        | .wild => some (.truth, [])
        | q => (reflectFieldTerm? d c k fty (some s)).bind fun t => q.reflectMatch? B t fty :
          Option (Pred × List (Option Term × Ty)))).bind fun (p1, b1) =>
      (Pattern.reflectMatchFields? B s d c (k + 1) ftys qs).map fun (p2, b2) => (reflectAnd p1 p2, b1 ++ b2)
    | _, _, _ => none
  /-- record のパターンの書いた欄（位置と束縛の組を返す）。 -/
  def Pattern.reflectMatchRecord? (B : ReflectBodyEnv) (s : Term) (d : DataName) (c : ConName) (fs : List Ty) :
      List Nat → List Pattern → Option (Pred × List (Nat × List (Option Term × Ty)))
    | [], [] => some (.truth, [])
    | k :: ks, q :: qs => (fs[k]?).bind fun fty =>
      ((match q with
        | .wild => some (.truth, [])
        | q => (reflectFieldTerm? d c k fty (some s)).bind fun t => q.reflectMatch? B t fty :
          Option (Pred × List (Option Term × Ty)))).bind fun (p1, b1) =>
      (Pattern.reflectMatchRecord? B s d c fs ks qs).map fun (p2, b2) => (reflectAnd p1 p2, (k, b1) :: b2)
    | _, _ => none
  /-- リストの要素のパターン（`atK k` が `k` 番目の要素の項。要素の sort が無ければ `none`）。`_` は要素の項を作らない。 -/
  def Pattern.reflectMatchElems? (B : ReflectBodyEnv) (e : Ty) (atK : Nat → Option (Option Term)) :
      Nat → List Pattern → Option (Pred × List (Option Term × Ty))
    | _, [] => some (.truth, [])
    | k, q :: qs => ((match q with
        | .wild => some (.truth, [])
        | q => (atK k).bind fun t => q.reflectMatch? B t e : Option (Pred × List (Option Term × Ty)))).bind fun (p1, b1) =>
      (Pattern.reflectMatchElems? B e atK (k + 1) qs).map fun (p2, b2) => (reflectAnd p1 p2, b1 ++ b2)
end

/-- record のパターンの写しが成り立てば、位置は `Pattern.Valid` と同じ条件を満たす（数の一致・空でない・重複しない・
範囲の中）。 -/
theorem Pattern.reflectMatch?_record_positions {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {c : ConName}
    {n : Nat} {positions : List Nat} {args : List Pattern} {r : Pred × List (Option Term × Ty)}
    (h : Pattern.reflectMatch? B s a (.record c n positions args) = some r) :
    RecordPatPositionsOk n positions args.length := by
  rw [Pattern.reflectMatch?] at h
  obtain ⟨st, _, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, fs⟩, _, hb⟩ := Option.bind_eq_some_iff.mp hb
  try dsimp only at hb
  split at hb
  · next hc =>
      simp only [Bool.and_eq_true] at hc
      exact recordPatPositionsOkB_iff.mp hc.2
  · cases hb

/-- 腕の選択肢の照合。選択肢が一つなら、その条件と束縛。複数なら、どれも変数を束縛しないときだけ条件の選言。 -/
def reflectAlternatives? (B : ReflectBodyEnv) (s : Option Term) (a : Ty) : List Alternative → Option (Pred × List (Option Term × Ty))
  | [alt] => alt.pat.reflectMatch? B s a
  | alts => (alts.mapM fun (alt : Alternative) => alt.pat.reflectMatch? B s a).bind fun (rs : List (Pred × List (Option Term × Ty))) =>
      if rs.all (·.2.isEmpty) then some (reflectOrList (rs.map (·.1)), []) else none

/-- 選択肢を選ぶ条件。`i` 番目の選択肢の照合の条件を `Mᵢ` として、`Sᵢ = Mᵢ ∧ ¬M₁ ∧ … ∧ ¬Mᵢ₋₁`（`notPrev` は前の
選択肢の条件の否定の連言）。 -/
def reflectSelectConds {β : Type} : Pred → List (Pred × β) → List (Pred × β)
  | _, [] => []
  | notPrev, (m, b) :: rest => (reflectAnd m notPrev, b) :: reflectSelectConds (reflectAnd notPrev (reflectNot m)) rest

/-- 変数を束縛する選択肢を複数持つ腕の、選択肢ごとの選ぶ条件 `Sᵢ` と束縛。束縛は実行の `firstAlt` と同じく
`selectSlots` で腕の変数の順に並べる（並べられなければ `none`）。 -/
def reflectAltSelections? (B : ReflectBodyEnv) (s : Option Term) (a : Ty) (alts : List Alternative) :
    Option (List (Pred × List (Option Term × Ty))) :=
  (alts.mapM fun (alt : Alternative) => (alt.pat.reflectMatch? B s a).bind fun ((m, bs) : Pred × List (Option Term × Ty)) =>
    (selectSlots bs alt.slots).map fun bs' => (m, bs')).map (reflectSelectConds .truth)

/-- 局所の束縛を左から積む（最後の変数が番号 0）。 -/
def ReflectTermEnv.pushAll (E : ReflectTermEnv) (bs : List (Option Term × Ty)) : ReflectTermEnv :=
  bs.foldl (fun E (t, a) => E.push t a) E

/-- 子を持たない定数の式（リテラル・負のリテラル・`()`）。 -/
def Expr.reflectLeaf : Expr → Bool
  | .literal _ | .negInt _ | .negFloat _ | .negDecimal _ _ | .negInteger8 _ | .negInteger16 _ | .negInteger32 _
  | .negFloat32 _ | .unit => true
  | _ => false

/-- 一つの項の式（値の引数）を一つの結果にする。 -/
def reflectTermOut? (E : ReflectTermEnv) (e : Expr) : Option ReflectSlotOut :=
  (e.reflectValue? E).map fun x => { cases := reflectTermCases .truth x }

/-- 呼出しの写し（呼ぶ値は `@reflect` の関数・欄の参照・構成子の判定・幅を広げる変換・組込み）。`positions`・`srcs`・`os`
は書いた順の引数の位置・元の式・写し。同じ成分の `@reflect` の関数の呼出しは、引数の場合の組ごとに停止の義務を作り、
引数の中の義務より前に並べる（節と義務は同じ直積から作る）。組込みの項は `decreases` と同じ `primCall?`、
`String.charactersIn` は述語 `reflectCharactersIn?` である。 -/
def reflectCallOut? (B : ReflectBodyEnv) (E : ReflectTermEnv) (path : List Pred) (f : Expr)
    (positions : List Nat) (srcs : List Expr) (os : List ReflectSlotOut) : Option ReflectSlotOut :=
  let (cs, obs) := reflectOuts os
  match f with
  | .funName fn ts _ _ =>
    match B.testerOf fn, E.sigOf fn with
    | some c, none =>
      (reflectCombinePred cs fun
        | [(some t, _)] => if positions == [0] then some (.constructorIs t c) else none
        | _ => none).map fun cs => { cases := cs, obligations := obs }
    | _, some sig =>
      let prod := reflectProduct cs
      (reflectCombineProd prod (E.call? fn ts positions)).bind fun out =>
      let here : Option (List MetricObligation) :=
        if B.same fn then
          prod.mapM fun (g, xs) =>
            (reflectArgsInOrder sig.params.length positions xs).map fun ordered =>
              { callee := fn, arguments := ordered.map Prod.fst, path := reflectPathWith path g, typeArgs := ts }
        else some []
      here.map fun hs => { cases := out, obligations := hs ++ obs }
    | none, none =>
      (reflectCombine cs (E.funCall? fn ts positions)).map fun cs => { cases := cs, obligations := obs }
  | .primName b ts _ _ =>
    if b == "String.charactersIn" then
      (reflectCombinePred cs (reflectCharactersIn? ts positions srcs)).map fun cs => { cases := cs, obligations := obs }
    else (reflectCombine cs (E.primCall? b ts positions srcs)).map fun cs => { cases := cs, obligations := obs }
  | _ => none


/-- 案内の子。案内が無い（`.unknown`）なら子も `.unknown` で、型を読む `match` だけが失敗する。節点の規則が
`rules` に無いか、子の数が `n` でなければ `none`（型付けと違う形の案内で型を読まない）。 -/
def Check.Guide.reflectChildren (g : Guide) (rules : List Rule) (n : Nat) : Option (List Guide) :=
  match g.reflectPeel with
  | .unknown => some (List.replicate n .unknown)
  | .node r _ cs => if rules.contains r && cs.length == n then some cs else none
  | .failure _ => none

/-- 子の案内を一つ（範囲の外は `.unknown`）。 -/
def reflectChild (cs : List Guide) (i : Nat) : Guide := cs[i]?.getD .unknown

/-- 括弧の層の数だけ `E_Paren` の案内で包む（型付けの準備は対象の式の括弧を外して型付けする）。 -/
def Expr.reflectParenGuide : Expr → Guide → Guide
  | .paren e, g => .node .E_Paren {} [e.reflectParenGuide g]
  | _, g => g

/-- 内部の述語に替わった `String.charactersIn` の、元の引数の列の案内（`Exprs.reflectCasesList?` を値の引数を飛ばして
読む形）。値でない引数のうち、対象（仮引数の位置 `0`）には対象の式の案内 `target` を括弧の層で包んで置き、ほかは
`.unknown` にする。 -/
def Exprs.reflectPredicateArgsGuide (target : Guide) : List Nat → Exprs → Guide
  | _, .nil => .node .Types_nil {} []
  | k :: ks, .cons e rest =>
    if e.argValueOf?.isSome then Exprs.reflectPredicateArgsGuide target ks rest
    else .node .Types_cons {} [if k == 0 then e.reflectParenGuide target else .unknown,
      Exprs.reflectPredicateArgsGuide target ks rest]
  | [], .cons e rest =>
    if e.argValueOf?.isSome then Exprs.reflectPredicateArgsGuide target [] rest
    else .node .Types_cons {} [.unknown, Exprs.reflectPredicateArgsGuide target [] rest]

/-- 呼出しの案内（子は引数の列の案内一つ）。型付けの準備は、端が文字のリテラルの `String.charactersIn` を内部の述語の
呼出しに替える（`PredicateCalls.resolvedCall`・`PredicateProjectionCalls.encodedCall`）。その案内は、括弧を外した対象が
値なら子の無い `E_PredicateCall`、欄の経路なら対象の式の案内を子に持つ `E_PredicateProject` である。この二つは
`String.charactersIn` に限って受け、元の公開の式の引数の列の案内に読み替える。ほかの呼出しは直接の呼出しの規則だけを
受ける。 -/
def reflectCallGuide? (f : Expr) (positions : List Nat) (args : Exprs) (g : Guide) : Option (List Guide) :=
  let direct : Unit → Option (List Guide) := fun _ =>
    (g.reflectChildren [.E_CallDirect, .E_CallExternal] 1).orElse fun _ =>
      (g.reflectChildren [.E_CallDirectValues, .E_CallExternalValues] 0).map fun _ => [.node .Types_nil {} []]
  match f, g.reflectPeel with
  | .primName b _ _ _, .node .E_PredicateCall _ [] =>
    if b == "String.charactersIn" then
      match reflectArgsInOrder 3 positions args.reflectList with
      | some (t :: _) => if t.valueOf?.isSome then some [args.reflectPredicateArgsGuide .unknown positions] else none
      | _ => none
    else none
  | .primName b _ _ _, .node .E_PredicateProject _ [gt] =>
    if b == "String.charactersIn" then some [args.reflectPredicateArgsGuide gt positions] else none
  | _, _ => direct ()

mutual
  /-- 式を場合の列と停止の義務の列へ写す。`path` は経路の条件、`g` は式を型付けした案内である（`match` の照合する
  値の型だけを案内から読む）。 -/
  def Expr.reflectCases? (B : ReflectBodyEnv) (E : ReflectTermEnv) (path : List Pred) (e : Expr) (g : Guide) :
      Option ReflectSlotOut :=
    match e with
    | .local i => (E.locals[i]?).bind fun (t, a) =>
        let x : ReflectValue := (t, a.erase)
        if x.Fits then some { cases := reflectTermCases .truth x } else none
    | .paren x => (g.reflectChildren [.E_Paren] 1).bind fun cs => x.reflectCases? B E path (reflectChild cs 0)
    | .returnE _ x => (g.reflectChildren [.E_ReturnTail, .E_ReturnOther] 1).bind fun cs =>
        x.reflectCases? B E path (reflectChild cs 0)
    | .block b => (g.reflectChildren [.E_Block] 1).bind fun cs => b.reflectCases? B E path (reflectChild cs 0)
    | .constE t body => (g.reflectChildren [.E_Const] 1).bind fun cs =>
        (body.reflectCases? B E path (reflectChild cs 0)).bind fun o =>
          if o.cases.all (·.2.2 == t.erase) && E.tysScoped [t] then some o else none
    | .neg t x => (g.reflectChildren [.E_Neg] 1).bind fun cs =>
        if !t.reflectInteger then none
        else match x.reflectIntegerConstant? with
          | some k => some { cases := [(.truth, some (.integer (-k)), .sort .integer)] }
          | none => (x.reflectCases? B E path (reflectChild cs 0)).bind fun o =>
              (reflectCombine [o.cases] fun
                | [(some b, sb)] => if sb == .sort .integer then some (some (.neg b), .sort .integer) else none
                | _ => none).map fun cs => { cases := cs, obligations := o.obligations }
    | .binary op t l r => (g.reflectChildren [.E_Binary] 2).bind fun gs =>
        let gl := reflectChild gs 0
        let gr := reflectChild gs 1
        match op, reflectComparison? op with
        | _, some _ => (l.reflectCases? B E path gl).bind fun ol => (r.reflectCases? B E path gr).bind fun or =>
            (reflectCombinePred [ol.cases, or.cases] fun
              | [(some a, sa), (some b, sb)] => if sa == t.erase && sb == t.erase then reflectCompare op t.erase a b else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }
        | .add, _ | .sub, _ =>
            if !t.reflectInteger then none
            else (l.reflectCases? B E path gl).bind fun ol => (r.reflectCases? B E path gr).bind fun or =>
              (reflectCombine [ol.cases, or.cases] fun
                | [(some a, sa), (some b, sb)] => if sa == .sort .integer && sb == .sort .integer then
                    some (some (if op == .add then .add a b else .add a (.neg b)), .sort .integer) else none
                | _ => none).map fun cs => { cases := cs, obligations := ol.obligations ++ or.obligations }
        | .mul, _ =>
            if !t.reflectInteger then none
            else match l.reflectIntegerConstant?, r.reflectIntegerConstant? with
              | some k, _ => (r.reflectCases? B E path gr).bind fun or =>
                  (reflectCombine [or.cases] fun
                    | [(some b, sb)] => if sb == .sort .integer then some (some (.scale k b), .sort .integer) else none
                    | _ => none).map fun cs => { cases := cs, obligations := or.obligations }
              | none, some k => (l.reflectCases? B E path gl).bind fun ol =>
                  (reflectCombine [ol.cases] fun
                    | [(some a, sa)] => if sa == .sort .integer then some (some (.scale k a), .sort .integer) else none
                    | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
              | none, none => none
        | .intDiv, _ | .mod, _ =>
            if !t.reflectInteger then none
            else match r.reflectIntegerConstant? with
              | some k => if k == 0 then none else (l.reflectCases? B E path gl).bind fun ol =>
                  let b : LogicBuiltin := if op == .intDiv then .intDiv else .intMod
                  (reflectCombine [ol.cases] fun
                    | [(some a, sa)] => if sa == .sort .integer then
                        some (some (.app (.builtin b) b.signature [some a, some (.integer k)]), .sort .integer) else none
                    | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
              | none => none
        | _, _ => none
    | .not x => (g.reflectChildren [.E_Not] 1).bind fun cs => (x.reflectCases? B E path (reflectChild cs 0)).bind fun o =>
        (reflectCasesPred? o.cases).map fun p => { cases := reflectPredCases .truth (reflectNot p), obligations := o.obligations }
    | .and l r => ((g.reflectChildren [.E_And] 2).orElse fun _ => g.reflectChildren [.E_And] 3).bind fun gs =>
        (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
        (reflectCasesPred? ol.cases).bind fun pl =>
        -- 右辺は左辺が真の経路でだけ評価する。
        (r.reflectCases? B E (reflectPathWith path pl) (reflectChild gs 1)).bind fun or =>
        (reflectCasesPred? or.cases).map fun pr =>
          { cases := reflectPredCases .truth (.and pl pr), obligations := ol.obligations ++ or.obligations }
    | .or l r => ((g.reflectChildren [.E_Or] 2).orElse fun _ => g.reflectChildren [.E_Or] 3).bind fun gs =>
        (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
        (reflectCasesPred? ol.cases).bind fun pl =>
        -- 右辺は左辺が偽の経路でだけ評価する。
        (r.reflectCases? B E (reflectPathWith path (reflectNot pl)) (reflectChild gs 1)).bind fun or =>
        (reflectCasesPred? or.cases).map fun pr =>
          { cases := reflectPredCases .truth (.or pl pr), obligations := ol.obligations ++ or.obligations }
    | .ite c yes no => (g.reflectChildren [.E_If] 3).bind fun gs =>
        (c.reflectCases? B E path (reflectChild gs 0)).bind fun oc =>
        (reflectCasesPred? oc.cases).bind fun p =>
        (yes.reflectCases? B E (reflectPathWith path p) (reflectChild gs 1)).bind fun oy =>
        (no.reflectCases? B E (reflectPathWith path (reflectNot p)) (reflectChild gs 2)).map fun on =>
          { cases := reflectLive (oy.cases.map (ReflectSlotCase.guarded p) ++ on.cases.map (ReflectSlotCase.guarded (reflectNot p))),
            obligations := oc.obligations ++ oy.obligations ++ on.obligations }
    | .elseIf c yes no => (g.reflectChildren [.E_ElseIf] 3).bind fun gs =>
        (c.reflectCases? B E path (reflectChild gs 0)).bind fun oc =>
        (reflectCasesPred? oc.cases).bind fun p =>
        (yes.reflectCases? B E (reflectPathWith path p) (reflectChild gs 1)).bind fun oy =>
        (no.reflectCases? B E (reflectPathWith path (reflectNot p)) (reflectChild gs 2)).map fun on =>
          { cases := reflectLive (oy.cases.map (ReflectSlotCase.guarded p) ++ on.cases.map (ReflectSlotCase.guarded (reflectNot p))),
            obligations := oc.obligations ++ oy.obligations ++ on.obligations }
    | .ifOnly c yes => (g.reflectChildren [.E_IfOnly, .E_IfOnlyFacts] 2).bind fun gs =>
        (c.reflectCases? B E path (reflectChild gs 0)).bind fun oc =>
        (reflectCasesPred? oc.cases).bind fun p =>
        (yes.reflectCases? B E (reflectPathWith path p) (reflectChild gs 1)).map fun oy =>
          { cases := reflectLive (oy.cases.map (ReflectSlotCase.guarded p)) ++ reflectLive [(reflectNot p, some .unitValue, .sort .unit)],
            obligations := oc.obligations ++ oy.obligations }
    | .matchE _ s arms => match g.reflectPeel with
      | .node .E_Match h [gs, ga] => (s.reflectCases? B E path gs).bind fun os =>
        -- 照合する値の場合ごとに、腕の列を写す（腕の変数の型は照合する値の型 `h.ty 0` から読む）。型付け
        -- （`Γ.extend se.type`）と同じく、腕の前に照合する値の項と型を局所の列に積み、パターンの変数はその上に積む。
        (os.cases.mapM fun ((gsc, ts, _) : ReflectSlotCase) =>
          (arms.reflectCases? B (E.push ts (h.ty 0)) (reflectPathWith path gsc) ts (h.ty 0) .truth ga).map
            fun (oa : ReflectSlotOut) =>
            ((reflectLive (oa.cases.map (ReflectSlotCase.guarded gsc)), oa.obligations) :
              List ReflectSlotCase × List MetricObligation)).map fun (rs : List (List ReflectSlotCase × List MetricObligation)) =>
          { cases := rs.flatMap Prod.fst, obligations := os.obligations ++ rs.flatMap Prod.snd }
      | _ => none
    | .nullCon c ts => (E.con? c ts []).map fun x => { cases := reflectTermCases .truth x }
    | .conCall c ts args => (g.reflectChildren [.E_ConCall] 1).bind fun gs =>
        (args.reflectCasesList? B E path false [] (reflectChild gs 0)).bind fun os =>
        let (cs, obs) := reflectOuts os
        (reflectCombine cs (E.con? c ts)).map fun cs => { cases := cs, obligations := obs }
    | .record c ts positions args => (g.reflectChildren [.E_Record, .E_RecordRefined] 1).bind fun gs =>
        (args.reflectCasesList? B E path false [] (reflectChild gs 0)).bind fun os =>
        let (cs, obs) := reflectOuts os
        (E.conOf c).bind fun (_, _, fields) =>
        (reflectCombine cs fun xs => (reflectArgsInOrder fields.length positions xs).bind (E.con? c ts)).map fun cs =>
          { cases := cs, obligations := obs }
    | .recordUpdate c ts n positions base args =>
        (g.reflectChildren [.E_RecordUpdate, .E_RecordUpdateRefined] 2).bind fun gs =>
        (base.reflectCases? B E path (reflectChild gs 0)).bind fun ob =>
        (args.reflectCasesList? B E path false [] (reflectChild gs 1)).bind fun os =>
        let (cs, obs) := reflectOuts os
        -- 書いた欄は新しい値、書かない欄は元の値の欄の参照（`decreases` と同じ `recordUpdate?`）。
        (reflectCombine (ob.cases :: cs) fun
          | b :: xs => E.recordUpdate? c ts n positions b xs
          | [] => none).map fun cs => { cases := cs, obligations := ob.obligations ++ obs }
    | .list a es => (g.reflectChildren [.E_List, .E_ListRefined] 1).bind fun gs =>
        (es.reflectCasesList? B E path false [] (reflectChild gs 0)).bind fun os =>
        let (cs, obs) := reflectOuts os
        (reflectCombine cs fun xs =>
          if xs.all (·.2 == a.erase) && xs.all ReflectValue.Fits && E.tysScoped [a] then
            some (some (.listValue (xs.map Prod.fst)), .list a.erase)
          else none).map
          fun cs => { cases := cs, obligations := obs }
    | .call f _ positions args =>
        -- 値の引数は案内を持たない（`E_CallDirect` の案内は `Exprs.evaluated` に並ぶ。`E_CallDirectValues` は全て値）。
        -- 内部の述語に替わった `String.charactersIn` の案内は `reflectCallGuide?` が読み替える。
        (reflectCallGuide? f positions args g).bind fun gs =>
          (args.reflectCasesList? B E path true (reflectArgPlans f positions args.reflectList) (reflectChild gs 0)).bind
            fun os => reflectCallOut? B E path f positions args.reflectList os
    | .pipe l rhs => match rhs with
      | .funName _ _ _ _ | .primName _ _ _ _ => (g.reflectChildren [.E_PipeApplyDirect] 1).bind fun gs =>
          (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol => reflectCallOut? B E path rhs [0] [l] [ol]
      | .call f _ positions args => (g.reflectChildren [.E_PipeCallDirect] 2).bind fun gs =>
          (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
          (args.reflectCasesList? B E path false (reflectArgPlans f positions args.reflectList) (reflectChild gs 1)).bind
            fun os => reflectCallOut? B E path f (0 :: positions) (l :: args.reflectList) (ol :: os)
      | .conCall c ts args => (g.reflectChildren [.E_PipeConCall] 2).bind fun gs =>
          (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
          (args.reflectCasesList? B E path false [] (reflectChild gs 1)).bind fun os =>
          let (cs, obs) := reflectOuts (ol :: os)
          (reflectCombine cs (E.con? c ts)).map fun cs => { cases := cs, obligations := obs }
      | .conValue c ts _ _ => (g.reflectChildren [.E_PipeConValue] 1).bind fun gs =>
          (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
          (reflectCombine [ol.cases] (E.con? c ts)).map fun cs => { cases := cs, obligations := ol.obligations }
      | _ => none
    | e => if e.reflectLeaf then reflectTermOut? E e else none
  termination_by structural e

  /-- 式の列（呼出しの引数・構成子の欄・リストの要素）。`skipValues` なら、値の引数（`argValueOf?`）は案内を持たない。
  `plans` は書いた順の引数ごとの扱い（`reflectArgPlans`。足りない位置は写す）で、置く引数（`fixed`）も案内の位置を
  読み進める。 -/
  def Exprs.reflectCasesList? (B : ReflectBodyEnv) (E : ReflectTermEnv) (path : List Pred) (skipValues : Bool)
      (plans : List ReflectArgPlan) (es : Exprs) (g : Guide) : Option (List ReflectSlotOut) :=
    match es with
    | .nil => (g.reflectChildren [.Types_nil, .Each_nil] 0).map fun _ => []
    | .cons e rest =>
      let here : ReflectArgPlan := ReflectArgPlan.headOf plans
      if skipValues && e.argValueOf?.isSome then
        ((match here with
          | .fixed t a => some { cases := reflectTermCases .truth (some t, a) }
          | .translate => reflectTermOut? E e : Option ReflectSlotOut)).bind fun o =>
          (rest.reflectCasesList? B E path skipValues plans.tail g).map (o :: ·)
      else (g.reflectChildren [.Types_cons, .Each_cons] 2).bind fun gs =>
        ((match here with
          | .fixed t a => some { cases := reflectTermCases .truth (some t, a) }
          | .translate => e.reflectCases? B E path (reflectChild gs 0) : Option ReflectSlotOut)).bind fun o =>
          (rest.reflectCasesList? B E path skipValues plans.tail (reflectChild gs 1)).map (o :: ·)
  termination_by structural es

  /-- `match` の腕の列。`s`・`a` は照合する値の項と型、`excl` は前の腕の除外（前の腕の条件の否定の連言）。 -/
  def Arms.reflectCases? (B : ReflectBodyEnv) (E : ReflectTermEnv) (path : List Pred) (s : Option Term) (a : Ty)
      (excl : Pred) (arms : Arms) (g : Guide) : Option ReflectSlotOut :=
    match arms with
    | .nil => (g.reflectChildren [.Arms_nil] 0).map fun _ => { cases := [] }
    | .cons alts none body rest => (g.reflectChildren [.Arms_plain] 2).bind fun gs =>
      match reflectAlternatives? B s a alts with
      | some (c, bs) =>
        let here := reflectAnd excl c
        (body.reflectCases? B (E.pushAll bs) (reflectPathWith path here) (reflectChild gs 0)).bind fun ob =>
        (rest.reflectCases? B E path s a (reflectAnd excl (reflectNot c)) (reflectChild gs 1)).map fun orest =>
          { cases := reflectLive (ob.cases.map (ReflectSlotCase.guarded here)) ++ orest.cases,
            obligations := ob.obligations ++ orest.obligations }
      | none =>
        -- 変数を束縛する選択肢が複数: 選択肢 `i` の本体を、選ぶ条件 `Sᵢ` とその束縛で写す。
        (reflectAltSelections? B s a alts).bind fun (sel : List (Pred × List (Option Term × Ty))) =>
        (sel.mapM fun ((si, bs) : Pred × List (Option Term × Ty)) =>
          let here := reflectAnd excl si
          (body.reflectCases? B (E.pushAll bs) (reflectPathWith path here) (reflectChild gs 0)).map fun (ob : ReflectSlotOut) =>
            ((reflectLive (ob.cases.map (ReflectSlotCase.guarded here)), ob.obligations) :
              List ReflectSlotCase × List MetricObligation)).bind fun (rs : List (List ReflectSlotCase × List MetricObligation)) =>
        (rest.reflectCases? B E path s a (reflectAnd excl (reflectNot (reflectOrList (sel.map Prod.fst))))
            (reflectChild gs 1)).map fun (orest : ReflectSlotOut) =>
          { cases := rs.flatMap Prod.fst ++ orest.cases, obligations := rs.flatMap Prod.snd ++ orest.obligations }
    | .cons alts (some ge) body rest => (g.reflectChildren [.Arms_guarded] 3).bind fun gs =>
      match reflectAlternatives? B s a alts with
      | some (c, bs) =>
        let E' := E.pushAll bs
        (ge.reflectCases? B E' (reflectPathWith path (reflectAnd excl c)) (reflectChild gs 0)).bind fun og =>
        (reflectCasesPred? og.cases).bind fun pg =>
        let here := reflectAnd excl (reflectAnd c pg)
        (body.reflectCases? B E' (reflectPathWith path here) (reflectChild gs 1)).bind fun ob =>
        (rest.reflectCases? B E path s a (reflectAnd excl (reflectNot (reflectAnd c pg))) (reflectChild gs 2)).map
          fun orest =>
          { cases := reflectLive (ob.cases.map (ReflectSlotCase.guarded here)) ++ orest.cases,
            obligations := og.obligations ++ ob.obligations ++ orest.obligations }
      | none =>
        -- 変数を束縛する選択肢が複数: 実行は最初に照合した選択肢の束縛で guard を評価し、偽なら同じ腕の次の選択肢で
        -- なく次の腕へ進む。guard の経路は `excl ∧ Sᵢ`、本体は `excl ∧ Sᵢ ∧ Gᵢ`、次の腕の除外は `¬⋁ᵢ (Sᵢ ∧ Gᵢ)`。
        (reflectAltSelections? B s a alts).bind fun (sel : List (Pred × List (Option Term × Ty))) =>
        (sel.mapM fun ((si, bs) : Pred × List (Option Term × Ty)) =>
          let E' := E.pushAll bs
          (ge.reflectCases? B E' (reflectPathWith path (reflectAnd excl si)) (reflectChild gs 0)).bind fun og =>
          (reflectCasesPred? og.cases).bind fun pg =>
          let sg := reflectAnd si pg
          let here := reflectAnd excl sg
          (body.reflectCases? B E' (reflectPathWith path here) (reflectChild gs 1)).map fun (ob : ReflectSlotOut) =>
            ((sg, reflectLive (ob.cases.map (ReflectSlotCase.guarded here)), og.obligations ++ ob.obligations) :
              Pred × List ReflectSlotCase × List MetricObligation)).bind
          fun (rs : List (Pred × List ReflectSlotCase × List MetricObligation)) =>
        (rest.reflectCases? B E path s a (reflectAnd excl (reflectNot (reflectOrList (rs.map Prod.fst))))
            (reflectChild gs 2)).map fun (orest : ReflectSlotOut) =>
          { cases := rs.flatMap (fun (r : Pred × List ReflectSlotCase × List MetricObligation) => r.2.1) ++ orest.cases,
            obligations := rs.flatMap (fun (r : Pred × List ReflectSlotCase × List MetricObligation) => r.2.2) ++ orest.obligations }
  termination_by structural arms

  /-- ブロック。束縛は、束縛する式の場合ごとに、その項を局所の列に積んで続きを写す。 -/
  def Block.reflectCases? (B : ReflectBodyEnv) (E : ReflectTermEnv) (path : List Pred) (body : Block) (g : Guide) :
      Option ReflectSlotOut :=
    match body with
    | .empty => (g.reflectChildren [.B_Empty] 0).map fun _ => { cases := [(.truth, some .unitValue, .sort .unit)] }
    | .last e => (g.reflectChildren [.B_Last] 1).bind fun gs => e.reflectCases? B E path (reflectChild gs 0)
    | .lastBind _ _ e => (g.reflectChildren [.B_LastBind] 1).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).map fun o =>
        { cases := o.cases.map fun (g, _, _) => (g, some .unitValue, .sort .unit), obligations := o.obligations }
    | .lastDiscard e => (g.reflectChildren [.B_LastDiscard] 1).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).map fun o =>
        { cases := o.cases.map fun (g, _, _) => (g, some .unitValue, .sort .unit), obligations := o.obligations }
    | .bind _ t e rest => (g.reflectChildren [.B_Bind] 2).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).bind fun oe =>
      (oe.cases.mapM fun ((gc, te, _) : ReflectSlotCase) =>
        (rest.reflectCases? B (E.push te t) (reflectPathWith path gc) (reflectChild gs 1)).map fun (o : ReflectSlotOut) =>
          ((reflectLive (o.cases.map (ReflectSlotCase.guarded gc)), o.obligations) :
            List ReflectSlotCase × List MetricObligation)).map fun (rs : List (List ReflectSlotCase × List MetricObligation)) =>
        { cases := rs.flatMap Prod.fst, obligations := oe.obligations ++ rs.flatMap Prod.snd }
    | .discard e rest => (g.reflectChildren [.B_Discard] 2).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).bind fun oe =>
      (rest.reflectCases? B E path (reflectChild gs 1)).map fun o =>
        { cases := o.cases, obligations := oe.obligations ++ o.obligations }
    | .seq e rest => (g.reflectChildren [.B_Seq, .B_SeqFacts] 2).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).bind fun oe =>
      (rest.reflectCases? B E path (reflectChild gs 1)).map fun o =>
        { cases := o.cases, obligations := oe.obligations ++ o.obligations }
    | .lastPat _ pat t e => (g.reflectChildren [.B_LastPat] 1).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).bind fun oe =>
      (oe.cases.mapM fun ((gc, te, _) : ReflectSlotCase) => (pat.reflectMatch? B te t).map fun ((c, _) : Pred × List (Option Term × Ty)) =>
        (reflectAnd gc c, some Term.unitValue, ErasedTy.sort .unit)).map fun cs =>
        { cases := cs, obligations := oe.obligations }
    | .bindPat _ pat t e rest => (g.reflectChildren [.B_BindPat] 2).bind fun gs =>
      (e.reflectCases? B E path (reflectChild gs 0)).bind fun oe =>
      (oe.cases.mapM fun ((gc, te, _) : ReflectSlotCase) => (pat.reflectMatch? B te t).bind fun ((c, bs) : Pred × List (Option Term × Ty)) =>
        let here := reflectAnd gc c
        (rest.reflectCases? B (E.pushAll bs) (reflectPathWith path here) (reflectChild gs 1)).map fun (o : ReflectSlotOut) =>
          ((reflectLive (o.cases.map (ReflectSlotCase.guarded here)), o.obligations) :
            List ReflectSlotCase × List MetricObligation)).map fun (rs : List (List ReflectSlotCase × List MetricObligation)) =>
        { cases := rs.flatMap Prod.fst, obligations := oe.obligations ++ rs.flatMap Prod.snd }
    | .builderBind _ _ => none
  termination_by structural body
end

/-! ## 案内と定義の表 -/

/-- 依存列の引数を宣言順に束縛し、結果の位置で案内を作る（`CheckDeclarations.checkBodyTel` と同じ束縛）。 -/
def reflectGuideTel
    (guide : Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Option Guide)
    (q : Check.Input) (rows : List Bool) (C : TypeCtx) : Ctx → List Pred → List Nat → Tel → Block → Option Guide
  | Γ, Φ, path, .done a e, body => guide q rows C Γ Φ path body a e
  | Γ, Φ, path, .param _ a rest, body => reflectGuideTel guide q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

/-- 一つの定義の本体の案内。範囲の型付けを選ぶ条件と入力は `Def.reflectCoverageOk` と同じである。 -/
def Def.reflectGuide? (q : Check.Input) (path : List Nat) (d : Def) : Option Guide :=
  if d.rangeParams = [] ∧ RangeClauseSource.block d.body = false then
    reflectGuideTel reflectClosedGuide (CheckDeclarations.definitionInput q d) (telQ d.neffs d.toFunDecl.tel)
      d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body
  else
    reflectGuideTel reflectOpenGuide (CheckOpenDeclarations.definitionInput q d) (telQ d.neffs d.toFunDecl.tel)
      d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body

/-- 関数 `f` の本体の案内。型付けと同じ準備（`CheckPreparation.prepare`）の後の入力で、`reflectCoverageNamed` と同じ
位置・view・証明の上限を使う。 -/
def Program.reflectGuideFor? (q : Check.Input) (p : Program) (f : FunName) : Option Guide :=
  let ready := CheckPreparation.prepare q p
  (ready.input.defs.idxOf? f).bind fun i => (ready.program.defs f).bind fun d =>
    let q' : Check.Input := { ready.input with D := ready.input.D.withView (ready.program.functionViews f), proofSteps := ready.input.functionSteps f }
    d.reflectGuide? q' ([0] ++ [i])

/-- 本体の写しが読む宣言（関数 `f` の成分）。判定の関数の構成子（`testerOf`）は、型付けの関数の検索
（`Program.lookupFun`）と断片の判定（`Program.reflectFunKind`）と同じく、通常の定義と欄の参照の無い名前で、判定の
関数の表が指す構成子の宣言があるときだけ返す。 -/
def Program.reflectBodyEnv (formation : CheckFormation.Input) (p : Program) (U : ReflectUniverse) (f : FunName) :
    ReflectBodyEnv where
  same g := p.isReflectFun g && p.reflectSameComponent U f g
  testerOf g := match p.defs g with
    | some _ => none
    | none => match p.accessors g with
      | some _ => none
      | none => (p.testers g).bind fun c => (p.cons c).map fun _ => c
  cons := p.cons
  fieldTys := p.reflectValueFieldTys
  formation := formation

/-- 本体の写し（節の場合の列と停止の義務の列）。`g` は本体を型付けした案内である。観測の無い式の中の分岐と停止の義務も
集め、節の結果は項を持つこと（`ReflectSlotOut.observed?`）。結果の型が観測を持たない関数は、宣言の署名の条件
（`FunDecl.reflectSignatureOk`）と同じく、本体の項によらずここでも断る（観測を持たない型でも、多相の記号の適用などは
項を保持するので、項の有無だけでは断れない）。 -/
def Program.reflectBodyOut? (formation : CheckFormation.Input) (p : Program) (U : ReflectUniverse) (f : FunName)
    (d : Def) (g : Guide) : Option ReflectOut :=
  if d.ret.reflectSlot == .unobserved then none else
  (d.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) [] g).bind ReflectSlotOut.observed?

/-- `reflectBody`: 宣言から節の列へ。節の順は左から右の辿りで、前の腕の除外を guard に含める。 -/
def Program.reflectBody (formation : CheckFormation.Input) (p : Program) (U : ReflectUniverse) (f : FunName)
    (d : Def) (g : Guide) : Option (List LogicClause) :=
  (p.reflectBodyOut? formation U f d g).map fun o => o.cases.map fun (g, t, _) => ⟨g, t⟩

/-- 一つの関数の定義の表の行。表に入れる条件（`reflectAdmitted`）に通り、本体を写せ、measure があるときだけ。
行の引数・結果の型と停止の義務の型引数は、範囲の変数を消した型（`Ty.eraseRanges`）にする。写しは呼出しの範囲の
実引数を捨てるので、表の中に束縛の無い範囲の変数を残さないためである。範囲の変数の無い型では恒等である。 -/
def Program.reflectDefRow? (formation : CheckFormation.Input) (guideOf : FunName → Option Guide) (p : Program)
    (U : ReflectUniverse) (R : ReflectEnv) (choice : FunName → Option DefaultMeasureChoice) (f : FunName) :
    Option LogicDef :=
  if !p.reflectAdmitted U R choice f then none else
  (p.defs f).bind fun d =>
  (p.reflectSymbolSig f).bind fun sig =>
  (p.reflectMeasure U choice f d).bind fun m =>
  (guideOf f).bind fun g =>
  (p.reflectBodyOut? formation U f d g).map fun o =>
    { sig := sig, tparams := d.tparams.length, params := d.params.map Ty.eraseRanges, ret := d.ret.eraseRanges,
      argumentRefinements := d.toFunDecl.argumentRefinements,
      evalGuard := p.reflectArgumentGuard U f d.toFunDecl,
      resultRefinement := Pred.ofConjuncts d.ret.refinementPredicates,
      clauses := o.cases.map fun (g, t, _) => ⟨g, t⟩,
      component := p.reflectComponent U f, measure := m, obligations := o.obligations.map MetricObligation.eraseRanges }

/-- 定義の表。`reflectNames` の関数のうち、同じ成分の全ての関数の行が作れる関数だけを入れる（成分の全ての関数で
表に入れる条件、すなわち `reflectCallsComplete` を求める）。相互再帰では、成分の全ての関数の measure を先に決め、
停止の義務の呼ばれる側の measure は表の行から読む。停止の証明書の検査はまだつながない。 -/
def Program.reflectDefsWith (formation : CheckFormation.Input) (guideOf : FunName → Option Guide) (p : Program)
    (U : ReflectUniverse) (R : ReflectEnv) (choice : FunName → Option DefaultMeasureChoice) : LogicDefs :=
  let rows := p.reflectNames.map fun f => (f, p.reflectDefRow? formation guideOf U R choice f)
  rows.filterMap fun (f, row) => row.bind fun r =>
    if rows.all (fun (g, rg) => !p.reflectSameComponent U f g || rg.isSome) then some (f, r) else none

/-- 実入口の定義の表（有限の名前の列と既定の measure の選択を入力から取る）。`Surface.Program` だけでなく型付けの
入力 `q` を取るのは、`match` の腕の変数の型を型付けの案内から読み、欄の型の具体化に型付けの入力を使うためである。 -/
def Program.reflectDefs (q : Check.Input) (p : Program) : LogicDefs :=
  p.reflectDefsWith q.formation (p.reflectGuideFor? q) (.ofInput q) (.ofProgramWithWidening p) q.reflectMeasures

/-- 行の仮引数と結果の型の全ての篩（入れ子の型の篩を含む）で、記号の適用の署名が型変数を持たない。呼出しの型の具体化は
篩の記号の署名の型変数に型引数を当てないので、署名に型変数を持つ適用の読みは、呼ぶ側と呼ばれる側で型変数の割当が
食い違う（構成子の欄の篩の `CheckVariance.fieldSigs` と同じ条件）。多相の測度の定義、単相の関数の篩の中の多相の
記号の適用（型引数が型変数でない）、組込みの measure は通る。引数の篩（仮引数の型の篩を全ての引数の範囲へ写した
述語）も同じ条件を満たすことを求める（仮引数の型が条件を満たせば、写した述語も満たす）。 -/
def _root_.Benitoite.Release.Refinement.LogicDef.declSigsClosed? (r : LogicDef) : Bool :=
  r.params.all CheckVariance.tySigsClosed && CheckVariance.tySigsClosed r.ret &&
    r.argumentRefinements.all CheckVariance.predSigsClosed

/-- 定義の表の構文の整形式（`WellFormedTable` の構文の部分）。
- 名前に重複が無い。
- 停止の義務の呼ばれる側は表にあり、同じ成分で、引数の数が呼ばれる側の仮引数の数と等しく、型引数の数が呼ばれる側の
  型パラメータの数と等しい。義務の引数と経路の条件が呼ぶ関数は表にあり、成分が前か同じである。
- 節の guard と結果、評価の guard、measure の項が呼ぶ関数は表にあり、成分が前か同じである（measure は前だけ）。
- 宣言の篩（引数の篩・評価の guard・結果の篩）の型変数の位置の実引数が、その型変数の値である
  （`LogicDef.declTVarArgsSafe?`。引数の篩と評価の guard は行の引数の表で、結果の篩は結果の表で読む）。
- 宣言の引数の篩の記号の適用の署名の型変数の番号が、行の型パラメータの数より小さい（`LogicDef.declTVarsBelow?`）。 -/
def LogicDefs.reflectWellFormedOk (L : LogicDefs) : Bool :=
  let comp (g : FunName) : Option Nat := (L.lookup g).map (·.component)
  let earlierOrSame (c : Nat) (g : FunName) : Bool := match comp g with | some c' => c' ≤ c | none => false
  (L.map Prod.fst).eraseDups.length == L.length &&
  L.all fun (_, r) =>
    r.declTVarArgsSafe? &&
    r.obligations.all (fun o => match L.lookup o.callee with
      | some r' => r'.component == r.component && o.arguments.length == r'.params.length &&
          o.typeArgs.length == r'.tparams &&
          o.arguments.all (fun a => match a with
            | some t => t.reflectCalls.all (earlierOrSame r.component)
            | none => true) &&
          o.path.all (fun p => p.reflectCalls.all (earlierOrSame r.component))
      | none => false) &&
    r.clauses.all (fun c => (c.guard.reflectCalls ++ c.result.reflectCalls).all (earlierOrSame r.component)) &&
    r.evalGuard.reflectCalls.all (earlierOrSame r.component) &&
    (match r.measure with
      | .metric t => t.reflectCalls.all fun g => match comp g with | some c' => c' < r.component | none => false
      | _ => true) &&
    r.declTVarsBelow? && r.declSigsClosed?

/-- `ReflectTableOf p L`（構文の部分）: 表は実入口の定義の表で、構文の整形式に通る。 -/
def Program.ReflectTableOf (q : Check.Input) (p : Program) (L : LogicDefs) : Prop :=
  L = p.reflectDefs q ∧ LogicDefs.reflectWellFormedOk L = true

/-- 実入口の表の検査: `reflectNames` の全ての関数が表に入り、表が構文の整形式に通る。 -/
def Program.reflectTableOk (q : Check.Input) (p : Program) : Bool :=
  let L := p.reflectDefs q
  p.reflectNames.all (fun f => (L.lookup f).isSome) && LogicDefs.reflectWellFormedOk L

/-- 実入口の `@reflect` の検査: 宣言の検査と網羅（`reflectEntryOk`）と、表の検査。 -/
def Program.reflectAcceptOk (q : Check.Input) (p : Program) : Bool :=
  p.reflectEntryOk q && p.reflectTableOk q

/-- `@reflect` の関数の無いプログラムの表の検査は通る（表は空）。 -/
theorem Program.reflectTableOk_of_nil {q : Check.Input} {p : Program} (h : p.reflectNames = []) :
    p.reflectTableOk q = true := by
  simp [Program.reflectTableOk, Program.reflectDefs, Program.reflectDefsWith, h, LogicDefs.reflectWellFormedOk]

/-- 実入口の検査の成功は、`reflectEntryOk` の成功を含む。 -/
theorem Program.reflectEntryOk_of_accept {q : Check.Input} {p : Program} (h : p.reflectAcceptOk q = true) :
    p.reflectEntryOk q = true := (Bool.and_eq_true_iff.mp h).1

end Benitoite.Release.Refinement.Surface
