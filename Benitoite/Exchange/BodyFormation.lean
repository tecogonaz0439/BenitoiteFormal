import Benitoite.Exchange.CheckSupport
import Benitoite.Release.Refinement.Surface.CheckRangeShift
import Benitoite.Release.Refinement.Surface.PatternValuesCore

/-!
# 交換の本体を支持の証拠とともに形成する

交換の本体・定数・辞書を表層の構文へ変換し、同時に型の情報を付けたソースの有限支持
（`CheckSource.BlockSupport`）の証拠を組み立てる。本体・式・引数の列などの形成は、交換の構文の大きさ（`sizeOf`）を
測度とする整礎再帰で定義する。照合の腕とパターンの束縛が呼ぶパターンの変換 `Pattern.toSurface` もパターンの
大きさの整礎再帰で定義し、形成が呼ぶほかの関数も全て `partial def` でないので、形成は全ての入力で止まる。
定数の表を作る `constantTables` の定数の展開（`expandConstant`）は `partial def` のままであり、形成はその結果の表を
受け取る。従来の変換 `Block.toSurface` は `partial def` のままであり、結果の一致は未証明である。
型と効果は `FormationTypes` の形成器で作り、有限の原子の一覧にない原子を持つ入力は断る。範囲の列で
具体化した関数と組み込みの呼出しは、具体化後の原子も一覧にあることを確かめる（設計書 07-04「Scope of the formalization with refinements」）。
正規名の準備（`CheckInput.prepareCanonical`）が、定義と実装のメソッドの本体にこの形成を使う。
-/
namespace Benitoite.Exchange.BodyFormation

open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface (directCallee)
open Benitoite.Release.Refinement.Surface.CheckSource
open Benitoite.Release.Refinement.Surface.CheckArguments

local macro "convert_checkIntegerWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Exchange.Convert `Benitoite.Exchange.checkIntegerWidth))

local macro "convert_float32Bits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Exchange.Convert `Benitoite.Exchange.float32Bits))

local macro "convert_formatHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Exchange.Convert `Benitoite.Exchange.formatHead))

local macro "convert_checkIntegerBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Exchange.Convert `Benitoite.Exchange.checkIntegerBounds))

local macro "convert_unsignedValue" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Exchange.Convert `Benitoite.Exchange.unsignedValue))

/-- 形成の文脈。ソースの有限支持は原子の一覧と組み込みの表の署名だけを読む。 -/
structure Context where
  formation : Benitoite.Release.Refinement.Surface.CheckFormation.Input
  builtins : Builtins
  prims : ∀ name signature, builtins.sig name = some signature →
    signature.tel.Support (· ∈ formation.atoms)

mutual
  /-- 辞書の参照を `DictEv.toSurface` と同じ形に変換し、型の引数の支持を返す。 -/
  def formedDict (atoms : List Benitoite.Release.Refinement.Atom) (d : Benitoite.Exchange.DictEv) :
      Except String {v : Benitoite.Release.Refinement.Surface.DictEv // DictSupport atoms v} := do
    match d with
    | .impl key ts ds =>
      let ts ← FormationTypes.formedTys atoms ts
      let ds ← formedDicts atoms ds
      return ⟨.impl key ts.val ds.val, ts.property, ds.property⟩
    | .implRanges key ts ds rs =>
      if rs.isEmpty then throw "implementation dictionary ranges must be nonempty"
      let ts ← FormationTypes.formedTys atoms ts
      let ds ← formedDicts atoms ds
      return ⟨.impl key ts.val ds.val rs, ts.property, ds.property⟩
    | .local i => return ⟨.local i, trivial⟩
    | .clause outer arity count i depth => return ⟨.clause ⟨outer, arity, count⟩ i depth, trivial⟩
    | .super d cls =>
      let d ← formedDict atoms d
      return ⟨.super d.val cls, d.property⟩
  termination_by sizeOf d
  decreasing_by all_goals simp_wf <;> omega

  def formedDicts (atoms : List Benitoite.Release.Refinement.Atom) (ds : List Benitoite.Exchange.DictEv) :
      Except String {vs : List Benitoite.Release.Refinement.Surface.DictEv // DictsSupport atoms vs} := do
    match ds with
    | [] => return ⟨[], trivial⟩
    | d :: ds =>
      let d ← formedDict atoms d
      let ds ← formedDicts atoms ds
      return ⟨d.val :: ds.val, d.property, ds.property⟩
  termination_by sizeOf ds
  decreasing_by all_goals simp_wf <;> omega
end

/-- 閉じた範囲の列による関数の具体化の像が、原子の一覧に含まれることを確かめる。空の列は原子を変えない。 -/
private def checkRanges (atoms : List Benitoite.Release.Refinement.Atom) (xs : List RangeIx) :
    Except String (PLift (RangeSupport atoms xs)) :=
  if hx : xs = [] then .ok ⟨by subst hx; exact rangeSupport_nil atoms⟩
  else match hc : closedRanges xs with
  | none => .ok ⟨fun rs h => by rw [hc] at h; cases h⟩
  | some rs =>
    if h : atoms.all (fun a => atoms.contains (a.instR rs)) = true then
      .ok ⟨fun other found a ha => by
        rw [hc] at found
        cases found
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)⟩
    else .error "function range image is absent from the formation atoms"

/-- 閉じた範囲の列による組み込みの署名の具体化の像が、原子の一覧に含まれることを確かめる。 -/
private def checkPrimRanges (q : Context) (name : String) (xs : List RangeIx) :
    Except String (PLift (∀ rs, closedRanges xs = some rs → ∀ s, q.builtins.sig name = some s →
      (Tel.rawMapRanges (rangeAt 0 rs) s.tel).Support (· ∈ q.formation.atoms))) :=
  match hc : closedRanges xs with
  | none => .ok ⟨fun rs h => by cases h⟩
  | some rs =>
    match hs : q.builtins.sig name with
    | none => .ok ⟨fun _ _ _ h => by cases h⟩
    | some sig =>
      let atoms := q.formation.atoms
      let image := fun a => atoms.contains (mapAtomRanges (rangeAt 0 rs) a)
      if h : Benitoite.Release.Refinement.Surface.CheckRangeShift.tel atoms image sig.tel = true then
        .ok ⟨fun other found sg foundSig => by
          cases found
          cases foundSig
          apply Tel.rawMapRanges_support (fun _ atom => List.contains_iff_mem.mp atom)
          exact Benitoite.Release.Refinement.Surface.CheckRangeShift.tel_sound sig.tel (q.prims name sig hs) h⟩
      else .error "primitive range image is absent from the formation atoms"

private def formedEffects (atoms : List Benitoite.Release.Refinement.Atom) :
    (es : List Benitoite.Exchange.Eff) → Except String
      {es : List Benitoite.Release.Refinement.Eff // ∀ e ∈ es, e.Support (· ∈ atoms)}
  | [] => .ok ⟨[], by simp⟩
  | e :: es => do
    let e ← FormationTypes.formedEff atoms e
    let es ← formedEffects atoms es
    return ⟨e.val :: es.val, List.forall_mem_cons.mpr ⟨e.property, es.property⟩⟩

private def formedBuilder (atoms : List Benitoite.Release.Refinement.Atom) :
    Benitoite.Exchange.BuilderKind → Except String {k : Benitoite.Release.Refinement.BuilderKind //
      k.contents.Support (· ∈ atoms)}
  | .string => .ok ⟨.string, trivial⟩
  | .bytes => .ok ⟨.bytes, trivial⟩
  | .list a => do
    let a ← FormationTypes.formedTy atoms a
    return ⟨.list a.val, a.property⟩

/-- 支持の証拠付きの表層の式。 -/
abbrev ExprOf (q : Context) :=
  {e : Benitoite.Release.Refinement.Surface.Expr // ExprSupport q.formation q.builtins e}


/-- リテラルを `Convert` の `signedLiteral`・`unsignedLiteral` と同じ検査の順で変換する。 -/
private def formedLiteral (q : Context) : Benitoite.Exchange.Const → Except String (ExprOf q)
  | .integer n =>
    if n < 0 then return ⟨.negInt (← integer64Magnitude n.natAbs), trivial⟩
    else return ⟨.literal (.integer (← integer64Literal n.toNat)), trivial⟩
  | .decimal n scale => do
    if n < 0 then throw "negative Decimal literal coefficient"
    return ⟨.literal (.decimal n scale), trivial⟩
  | .float bits => return ⟨.literal (.float (← floatFromBits bits)), trivial⟩
  | .string s => pure ⟨.literal (.string s), trivial⟩
  | c@(.character _) => do
    let .character c ← c.toRelease | throw "expected character"
    return ⟨.literal (.character c), trivial⟩
  | .boolean b => pure ⟨.literal (.boolean b), trivial⟩
  | .unit => pure ⟨.unit, trivial⟩
  | .byte n => do
    convert_checkIntegerBounds n 0 255
    return ⟨.literal (.byte n), trivial⟩
  | .integer8 n => do
    convert_checkIntegerWidth .integer8 n
    if n < 0 then return ⟨.negInteger8 n.natAbs, trivial⟩
    else return ⟨.literal (.integer8 n.natAbs), trivial⟩
  | .integer16 n => do
    convert_checkIntegerWidth .integer16 n
    if n < 0 then return ⟨.negInteger16 n.natAbs, trivial⟩
    else return ⟨.literal (.integer16 n.natAbs), trivial⟩
  | .integer32 n => do
    convert_checkIntegerWidth .integer32 n
    if n < 0 then return ⟨.negInteger32 n.natAbs, trivial⟩
    else return ⟨.literal (.integer32 n.natAbs), trivial⟩
  | .unsignedInteger16 n => do
    let value ← convert_unsignedValue n
    convert_checkIntegerWidth .unsignedInteger16 n
    return ⟨.literal (.unsignedInteger16 value), trivial⟩
  | .unsignedInteger32 n => do
    let value ← convert_unsignedValue n
    convert_checkIntegerWidth .unsignedInteger32 n
    return ⟨.literal (.unsignedInteger32 value), trivial⟩
  | .unsignedInteger64 n => do
    let value ← convert_unsignedValue n
    convert_checkIntegerWidth .unsignedInteger64 n
    return ⟨.literal (.unsignedInteger64 value), trivial⟩
  | .float32 bits => return ⟨.literal (.float32 (← convert_float32Bits bits)), trivial⟩

/-- 展開済みの定数の表。値は支持の証拠付きの定数の式である。 -/
abbrev Cache (q : Context) :=
  List (String × ExprOf q)

/-- 定数の共有した本体の表と、参照を値のリテラルに置き換えた表。 -/
structure FormedTables (q : Context) where
  cache : Cache q := []
  values : Cache q := []

/-- `valueExpr` が返す式はリテラルと直接の負号だけなので支持する。 -/
private theorem valueExpr_support (q : Context)
    {v : Benitoite.Release.Refinement.Surface.PatternValues.ConstantValue}
    {e : Benitoite.Release.Refinement.Surface.Expr}
    (h : Benitoite.Release.Refinement.Surface.PatternValues.valueExpr v = some e) :
    Benitoite.Release.Refinement.Surface.CheckSource.ExprSupport q.formation q.builtins e := by
  cases v with
  | string s =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      simp only [Option.some.injEq] at h
      cases h
      trivial
  | integer n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 9223372036854775807
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        by_cases h2 : -9223372036854775808 ≤ n ∧ n < 0
        · simp only [dif_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [dif_neg h2] at h
          cases h
  | integer8 n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 127
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        by_cases h2 : -128 ≤ n ∧ n < 0
        · simp only [dif_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [dif_neg h2] at h
          cases h
  | integer16 n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 32767
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        by_cases h2 : -32768 ≤ n ∧ n < 0
        · simp only [dif_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [dif_neg h2] at h
          cases h
  | integer32 n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 2147483647
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        by_cases h2 : -2147483648 ≤ n ∧ n < 0
        · simp only [dif_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [dif_neg h2] at h
          cases h
  | byte n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 255
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        cases h
  | unsignedInteger16 n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 65535
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        cases h
  | unsignedInteger32 n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 4294967295
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        cases h
  | unsignedInteger64 n =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : 0 ≤ n ∧ n ≤ 18446744073709551615
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        cases h
  | boolean b =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      simp only [Option.some.injEq] at h
      cases h
      trivial
  | character c =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      simp only [Option.some.injEq] at h
      cases h
      trivial
  | decimal coefficient scale =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : scale ≤ 28 ∧ 0 ≤ coefficient ∧ coefficient ≤ 79228162514264337593543950335
      · simp only [dif_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [dif_neg h1] at h
        by_cases h2 : scale ≤ 28 ∧ -79228162514264337593543950335 ≤ coefficient ∧ coefficient < 0
        · simp only [dif_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [dif_neg h2] at h
          cases h
  | float64 bits =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : bits < (0x8000000000000000 : UInt64)
      · simp only [if_pos h1] at h
        by_cases h2 : (Float.ofBits bits).isFinite
        · simp only [if_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [if_neg h2] at h
          cases h
      · simp only [if_neg h1] at h
        by_cases h2 : (Float.ofBits (bits ^^^ (0x8000000000000000 : UInt64))).isFinite
        · simp only [if_pos h2, Option.some.injEq] at h
          cases h
          trivial
        · simp only [if_neg h2] at h
          cases h
  | float32 bits =>
      unfold Benitoite.Release.Refinement.Surface.PatternValues.valueExpr at h
      by_cases h1 : bits < (0x80000000 : UInt32)
      · simp only [if_pos h1, Option.some.injEq] at h
        cases h
        trivial
      · simp only [if_neg h1, Option.some.injEq] at h
        cases h
        trivial

/-- 支持の証拠付きの表層の本体。 -/
abbrev BlockOf (q : Context) :=
  {b : Benitoite.Release.Refinement.Surface.Block // BlockSupport q.formation q.builtins b}



/-- 照合の腕の束縛の改名は、式の支持を保つ。 -/
private def renameExpr {q : Context} (xi : Nat → Nat) (e : ExprOf q) : ExprOf q :=
  ⟨Benitoite.Release.Refinement.Surface.SourceRename.expr xi e.val,
    (Benitoite.Release.Refinement.Surface.SourceRename.expr_support_preserved _ _ xi e.val).mpr e.property⟩

/-- 照合の腕の束縛の改名は、本体の支持を保つ。 -/
private def renameBlock {q : Context} (xi : Nat → Nat) (b : BlockOf q) : BlockOf q :=
  ⟨Benitoite.Release.Refinement.Surface.SourceRename.block xi b.val,
    (Benitoite.Release.Refinement.Surface.SourceRename.block_support_preserved _ _ xi b.val).mpr b.property⟩

private def formedParts (atoms : List Benitoite.Release.Refinement.Atom) :
    (ps : List Benitoite.Exchange.InterpPart) →
      Except String {ps : List Benitoite.Release.Refinement.Surface.InterpPart // PartsSupport atoms ps}
  | [] => pure ⟨[], trivial⟩
  | .text s :: ps => do
    let ps ← formedParts atoms ps
    return ⟨.text s :: ps.val, ps.property⟩
  | .stringExpr :: ps => do
    let ps ← formedParts atoms ps
    return ⟨.stringExpr :: ps.val, ps.property⟩
  | .converted t :: ps => do
    let .base name := t | throw "non-basic converted interpolation type"
    let a ← baseTy name
    if a == .string || a == .unit then throw "invalid converted interpolation type"
    let ps ← formedParts atoms ps
    return ⟨.converted (.base a) :: ps.val, trivial, ps.property⟩
  | .formatted t spec :: ps => do
    let t ← FormationTypes.formedTy atoms t
    let spec ← spec.toSurface
    if !(decide spec.SyntaxValid && decide (spec.Compatible t.val)) then
      throw "invalid formatted interpolation type or spec"
    let ps ← formedParts atoms ps
    return ⟨.formatted t.val spec :: ps.val, t.property, ps.property⟩

private def packExprs (q : Context) :
    List (ExprOf q) → {es : Benitoite.Release.Refinement.Surface.Exprs // ExprsSupport q.formation q.builtins es}
  | [] => ⟨.nil, trivial⟩
  | e :: es =>
    let es := packExprs q es
    ⟨.cons e.val es.val, e.property, es.property⟩

mutual
private def formedExpr (q : Context) (constants : FormedTables q) :
    Benitoite.Exchange.Expr → Except String (ExprOf q)
  | .local i => pure ⟨.local i, trivial⟩
  | .unit => pure ⟨.unit, trivial⟩
  | .builderOp op i args kind => do
    let args ← formedExprs q constants args
    let kind ← formedBuilder q.formation.atoms kind
    return ⟨.builderOp op.toSurface i args.val kind.val, kind.property, args.property⟩
  | .raise ret err => do
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let err ← FormationTypes.formedTy q.formation.atoms err
    return ⟨.raise ret.val err.val, ret.property, err.property⟩
  | .handleFail err ret body clause => do
    let err ← FormationTypes.formedTy q.formation.atoms err
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let body ← formedBlock q constants body
    let clause ← formedBlock q constants clause
    return ⟨.handleFail err.val ret.val body.val clause.val, err.property, ret.property, body.property, clause.property⟩
  | .nullCon name ts => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    return ⟨.nullCon name ts.val, ts.property⟩
  | .externalName name ts => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    return ⟨.externalName (.mk name) ts.val, ts.property⟩
  | .opName name ts rs => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    return ⟨.opName name ts.val rs, ts.property⟩
  | .conValue name ts names ps => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    let ps ← FormationTypes.formedTys q.formation.atoms ps
    return ⟨.conValue name ts.val names ps.val, ts.property, ps.property⟩
  | .paren e => do
    let e ← formedExpr q constants e
    return ⟨.paren e.val, e.property⟩
  | .constantString inner => do
    let inner ← formedExpr q { cache := constants.values, values := constants.values } inner
    let some s := Benitoite.Release.Refinement.Surface.PatternValues.constantString? inner.val
      | throw "constant string value is not computable"
    return ⟨.literal (.string s), trivial⟩
  | .block b => do
    let b ← formedBlock q constants b
    return ⟨.block b.val, b.property⟩
  | .conCall name ts args => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    let args ← formedExprs q constants args
    return ⟨.conCall name ts.val args.val, ts.property, args.property⟩
  | .call fn labels positions args => do
    let fn ← formedExpr q constants fn
    let args ← formedExprs q constants args
    return ⟨.call fn.val labels positions args.val, fn.property, args.property⟩
  | .pipe lhs rhs => do
    let lhs ← formedExpr q constants lhs
    let rhs ← formedExpr q constants rhs
    return ⟨.pipe lhs.val rhs.val, lhs.property, rhs.property⟩
  | .partialCall fn names args ret eff => do
    let fn ← formedExpr q constants fn
    let args ← formedHoles q constants args
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let eff ← FormationTypes.formedEff q.formation.atoms eff
    return ⟨.partialCall fn.val names args.val ret.val eff.val, fn.property, args.property, ret.property, eff.property⟩
  | .not e => do
    let e ← formedExpr q constants e
    return ⟨.not e.val, e.property⟩
  | .neg ty e => do
    let ty ← FormationTypes.formedTy q.formation.atoms ty
    let e ← formedExpr q constants e
    return ⟨.neg ty.val e.val, ty.property, e.property⟩
  | .and lhs rhs => do
    let lhs ← formedExpr q constants lhs
    let rhs ← formedExpr q constants rhs
    return ⟨.and lhs.val rhs.val, lhs.property, rhs.property⟩
  | .or lhs rhs => do
    let lhs ← formedExpr q constants lhs
    let rhs ← formedExpr q constants rhs
    return ⟨.or lhs.val rhs.val, lhs.property, rhs.property⟩
  | .list ty args => do
    let ty ← FormationTypes.formedTy q.formation.atoms ty
    let args ← formedExprs q constants args
    return ⟨.list ty.val args.val, ty.property, args.property⟩
  | .lam names ps ret eff body => do
    let ps ← FormationTypes.formedTys q.formation.atoms ps
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let eff ← FormationTypes.formedEff q.formation.atoms eff
    let body ← formedBlock q constants body
    return ⟨.lam names ps.val ret.val eff.val body.val, ps.property, ret.property, eff.property, body.property⟩
  | .ite c yes no _ => do
    let c ← formedExpr q constants c
    let yes ← formedBlock q constants yes
    let no ← formedBlock q constants no
    return ⟨.ite c.val yes.val no.val, c.property, yes.property, no.property⟩
  | .elseIf c yes no _ => do
    let c ← formedExpr q constants c
    let yes ← formedBlock q constants yes
    let no ← formedExpr q constants no
    return ⟨.elseIf c.val yes.val no.val, c.property, yes.property, no.property⟩
  | .ifOnly c yes => do
    let c ← formedExpr q constants c
    let yes ← formedBlock q constants yes
    return ⟨.ifOnly c.val yes.val, c.property, yes.property⟩
  | .matchE ret e arms => do
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let e ← formedExpr q constants e
    let arms ← formedArms q constants arms
    return ⟨.matchE ret.val e.val arms.val, ret.property, e.property, arms.property⟩
  | .returnE ret e => do
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let e ← formedExpr q constants e
    return ⟨.returnE ret.val e.val, ret.property, e.property⟩
  | .tryResult ts ok err e | .tryResultReturn ts ok err e => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    let e ← formedExpr q constants e
    return ⟨.tryResult ts.val ok err e.val, ts.property, e.property⟩
  | .tryOption ts someCon noneCon e | .tryOptionReturn ts someCon noneCon e => do
    let ts ← FormationTypes.formedTys q.formation.atoms ts
    let e ← formedExpr q constants e
    return ⟨.tryOption ts.val someCon noneCon e.val, ts.property, e.property⟩
  | .tryResultDie ret ok err dict method exit e message => do
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let dict ← formedDict q.formation.atoms dict
    let e ← formedExpr q constants e
    let message ← formedMessage q constants message
    return ⟨.tryResultDie ret.val ok err dict.val method exit e.val message.val, ret.property, dict.property, e.property, message.property⟩
  | .tryOptionDie ret someCon noneCon exit e message => do
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let e ← formedExpr q constants e
    let message ← formedMessage q constants message
    return ⟨.tryOptionDie ret.val someCon noneCon exit e.val message.val, ret.property, e.property, message.property⟩
  | .withE op e b => do
    let e ← formedExpr q constants e
    let b ← formedBlock q constants b
    return ⟨.withE op e.val b.val, e.property, b.property⟩
  | .lazyE b => do
    let b ← formedBlock q constants b
    return ⟨.lazyE b.val, b.property⟩
  | .handleE b cs => do
    let b ← formedBlock q constants b
    let cs ← formedClauses q constants cs
    return ⟨.handleE b.val cs.val, b.property, cs.property⟩
  | .resume k e => do
    let e ← formedExpr q constants e
    return ⟨.resume k e.val, e.property⟩

  | .literal c => formedLiteral q c
  | .negFloat bits => return ⟨.negFloat (-(← floatFromBits bits)), trivial⟩
  | .negInteger8 n => do
    convert_checkIntegerWidth .integer8 (-Int.ofNat n)
    return ⟨.negInteger8 n, trivial⟩
  | .negInteger16 n => do
    convert_checkIntegerWidth .integer16 (-Int.ofNat n)
    return ⟨.negInteger16 n, trivial⟩
  | .negInteger32 n => do
    convert_checkIntegerWidth .integer32 (-Int.ofNat n)
    return ⟨.negInteger32 n, trivial⟩
  | .negFloat32 bits => do
    let bits ← convert_float32Bits bits
    return ⟨.negFloat32 (bits ^^^ 0x80000000), trivial⟩
  | .negDecimal n scale => do
    if n < 0 then throw "negative negDecimal coefficient"
    return ⟨.negDecimal n scale, trivial⟩
  | .interpolation ps es fs => do
    let ps ← formedParts q.formation.atoms ps
    let count := ps.val.countP fun part => match part with
      | .converted _ | .formatted _ _ => true
      | .stringExpr | .text _ => false
    if es.length != (Benitoite.Release.Refinement.Surface.InterpPart.exprTypes ps.val).length || fs.length != count then
      throw "interpolation part/expression/converter count mismatch"
    let converters ← fs.mapM (formedExpr q constants)
    if converters.any (fun f => (Benitoite.Release.Refinement.Surface.directCallee f.val).isNone) then
      throw "indirect interpolation converter"
    let mut heads := converters
    for part in ps.val do
      match part with
      | .converted _ => heads := heads.drop 1
      | .formatted t _ =>
        let some name := convert_formatHead t
          | throw "missing format head name"
        match heads.head?.map Subtype.val with
        | some (.primName n [] [] _) =>
          if n != name then throw "formatted interpolation head name mismatch"
        | _ => throw "formatted interpolation requires direct primitive head"
        heads := heads.drop 1
      | .stringExpr | .text _ => pure ()
    let es ← formedExprs q constants es
    let converters := packExprs q converters
    return ⟨.interpolation ps.val es.val converters.val, ps.property, es.property, converters.property⟩
  | .constName name => do
    let some e := (constants.cache.find? (fun row => row.1 == name)).map Prod.snd
      | throw s!"missing expanded constant: {name}"
    return e
  | .funName name tys effects rs => do
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let effects ← formedEffects q.formation.atoms effects
    let range ← checkRanges q.formation.atoms rs
    return ⟨.funName name tys.val effects.val rs, tys.property, effects.property, range.down⟩
  | .primName name tys effects rs => do
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let effects ← formedEffects q.formation.atoms effects
    let range ← checkPrimRanges q name rs
    return ⟨.primName name tys.val effects.val rs, tys.property, effects.property, range.down⟩
  | .funDicts name tys effects dicts names params ret eff rs => do
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let effects ← formedEffects q.formation.atoms effects
    let dicts ← formedDicts q.formation.atoms dicts
    let params ← FormationTypes.formedTys q.formation.atoms params
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let eff ← FormationTypes.formedEff q.formation.atoms eff
    let range ← checkRanges q.formation.atoms rs
    return ⟨.funDicts name tys.val effects.val dicts.val names params.val ret.val eff.val rs,
      ⟨tys.property, effects.property, range.down⟩, dicts.property, params.property, ret.property, eff.property⟩
  | .methName dict name tys effects dicts names params ret eff rs => do
    let dict ← formedDict q.formation.atoms dict
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let effects ← formedEffects q.formation.atoms effects
    let dicts ← formedDicts q.formation.atoms dicts
    let params ← FormationTypes.formedTys q.formation.atoms params
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let eff ← FormationTypes.formedEff q.formation.atoms eff
    return ⟨.methName dict.val name tys.val effects.val dicts.val names params.val ret.val eff.val rs,
      ⟨dict.property, tys.property, effects.property⟩, dicts.property, params.property, ret.property, eff.property⟩
  | .opDicts name tys dicts names params ret eff rs => do
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let dicts ← formedDicts q.formation.atoms dicts
    let params ← FormationTypes.formedTys q.formation.atoms params
    let ret ← FormationTypes.formedTy q.formation.atoms ret
    let eff ← FormationTypes.formedEff q.formation.atoms eff
    return ⟨.opDicts name tys.val dicts.val names params.val ret.val eff.val rs, tys.property, dicts.property,
      params.property, ret.property, eff.property⟩
  | .record name tys positions es => do
    -- 前の書き方と同じ判定（`recordBuild_reader_eq`）。
    if !Benitoite.Release.Refinement.Surface.recordBuildPositionsOkB es.length positions es.length then
      throw "invalid record construction positions"
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let es ← formedExprs q constants es
    return ⟨.record name tys.val positions es.val, tys.property, es.property⟩
  | .recordUpdate name tys count positions base es => do
    -- 前の書き方と同じ判定（`recordUpdate_reader_eq`）。
    if !Benitoite.Release.Refinement.Surface.recordUpdatePositionsOkB count positions es.length then
      throw "invalid record update positions"
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    let base ← formedExpr q constants base
    let es ← formedExprs q constants es
    return ⟨.recordUpdate name tys.val count positions base.val es.val, tys.property, base.property, es.property⟩
  | .partialCon name tys args => do
    let args ← formedHoles q constants args
    unless Benitoite.Release.Refinement.Surface.paramsIndependent args.val.holeTypes 0 do
      throw "partial constructor hole depends on an earlier hole"
    let tys ← FormationTypes.formedTys q.formation.atoms tys
    return ⟨.partialCon name tys.val args.val, tys.property, args.property⟩
  | .binary op ty lhs rhs => do
    let op ← binOp op
    let ty ← FormationTypes.formedTy q.formation.atoms ty
    let lhs ← formedExpr q constants lhs
    let rhs ← formedExpr q constants rhs
    return ⟨.binary op ty.val lhs.val rhs.val, ty.property, lhs.property, rhs.property⟩
  | .listSpread ty concat before spread after => do
    let concat ← formedExpr q constants concat
    if (Benitoite.Release.Refinement.Surface.directCallee concat.val).isNone then throw "indirect list concat"
    let ty ← FormationTypes.formedTy q.formation.atoms ty
    let before ← formedExprs q constants before
    let spread ← formedExpr q constants spread
    let after ← formedExprs q constants after
    return ⟨.listSpread ty.val concat.val before.val spread.val after.val,
      ty.property, concat.property, before.property, spread.property, after.property⟩
termination_by e => sizeOf e

private def formedExprs (q : Context) (constants : FormedTables q) :
    List Benitoite.Exchange.Expr → Except String {es : Benitoite.Release.Refinement.Surface.Exprs //
      ExprsSupport q.formation q.builtins es}
  | [] => pure ⟨.nil, trivial⟩
  | e :: es => do
    let e ← formedExpr q constants e
    let es ← formedExprs q constants es
    return ⟨.cons e.val es.val, e.property, es.property⟩
termination_by es => sizeOf es

private def formedMessage (q : Context) (constants : FormedTables q) :
    Option Benitoite.Exchange.Expr → Except String {e : Option Benitoite.Release.Refinement.Surface.Expr //
      MessageSupport q.formation q.builtins e}
  | none => pure ⟨none, trivial⟩
  | some e => do
    let e ← formedExpr q constants e
    return ⟨some e.val, e.property⟩
termination_by e => sizeOf e

private def formedHoles (q : Context) (constants : FormedTables q) :
    List Benitoite.Exchange.HoleArg → Except String {es : Benitoite.Release.Refinement.Surface.HoleArgs //
      HolesSupport q.formation q.builtins es}
  | [] => pure ⟨.nil, trivial⟩
  | .expr label position e :: es => do
    let e ← formedExpr q constants e
    let es ← formedHoles q constants es
    return ⟨.expr label position e.val es.val, e.property, es.property⟩
  | .hole label position t :: es => do
    let t ← FormationTypes.formedTy q.formation.atoms t
    let es ← formedHoles q constants es
    return ⟨.hole label position t.val es.val, t.property, es.property⟩
termination_by es => sizeOf es

private def formedArms (q : Context) (constants : FormedTables q) :
    List Benitoite.Exchange.Arm → Except String {as : Benitoite.Release.Refinement.Surface.Arms //
      ArmsSupport q.formation q.builtins as}
  | [] => pure ⟨.nil, trivial⟩
  | .mk alts g b :: arms => do
    let alts ← alts.mapM fun a => do
      let pat ← a.pat.toSurface
      if a.slots.mergeSort (· ≤ ·) != List.range pat.binders then throw "invalid alternative slots"
      pure ({pat, slots := a.slots} : Benitoite.Release.Refinement.Surface.Alternative)
    let some first := alts.head? | throw "empty alternatives"
    if first.slots != List.range first.pat.binders then throw "nonidentity first alternative"
    if alts.any (fun a => a.slots.length != first.slots.length) then throw "alternative binder counts differ"
    let xi := Benitoite.Release.upRen first.slots.length (· + 1)
    -- `Option.mapM` と同じ値を返す。停止の証明のために、ガードの有無で場合を分ける。
    let guard ← match hg : g with
      | none => pure none
      | some e => do
        let e ← formedExpr q constants e
        pure (some e)
    let guard := guard.map (renameExpr xi)
    let body := renameBlock xi (← formedBlock q constants b)
    let rest ← formedArms q constants arms
    have guardSupported : MessageSupport q.formation q.builtins (guard.map Subtype.val) := by
      cases guard with
      | none => trivial
      | some e => exact e.property
    return ⟨.cons alts (guard.map Subtype.val) body.val rest.val, guardSupported, body.property, rest.property⟩
termination_by as => sizeOf as
decreasing_by all_goals (try subst_vars) <;> (simp_wf; omega)

private def formedClauses (q : Context) (constants : FormedTables q) :
    List Benitoite.Exchange.SurfaceClause → Except String {cs : Benitoite.Release.Refinement.Surface.Clauses //
      ClausesSupport q.formation q.builtins cs}
  | [] => pure ⟨.nil, trivial⟩
  | .mk op arity ntys b count failure nranges :: cs => do
    if failure.isSome || op == .fail then throw "Fail requires handleFail"
    let b ← formedBlock q constants b
    let cs ← formedClauses q constants cs
    return ⟨.cons op.toRelease arity ntys b.val cs.val count nranges, b.property, cs.property⟩
termination_by cs => sizeOf cs

/-- 本体を表層の構文へ変換し、支持の証拠を返す。 -/
def formedBlock (q : Context) (constants : FormedTables q) :
    Benitoite.Exchange.Block → Except String (BlockOf q)
  | .empty => pure ⟨.empty, trivial⟩
  | .builderBind k b => do
    let k ← formedBuilder q.formation.atoms k
    let b ← formedBlock q constants b
    return ⟨.builderBind k.val b.val, k.property, b.property⟩
  | .last e => do
    let e ← formedExpr q constants e
    return ⟨.last e.val, e.property⟩
  | .lastDiscard e => do
    let e ← formedExpr q constants e
    return ⟨.lastDiscard e.val, e.property⟩
  | .lastBind k t e => do
    let t ← FormationTypes.formedTy q.formation.atoms t
    let e ← formedExpr q constants e
    return ⟨.lastBind (if k then .shadow else .bind) t.val e.val, t.property, e.property⟩
  | .bind k t e b => do
    let t ← FormationTypes.formedTy q.formation.atoms t
    let e ← formedExpr q constants e
    let b ← formedBlock q constants b
    return ⟨.bind (if k then .shadow else .bind) t.val e.val b.val, t.property, e.property, b.property⟩
  | .discard e b => do
    let e ← formedExpr q constants e
    let b ← formedBlock q constants b
    return ⟨.discard e.val b.val, e.property, b.property⟩
  | .seq e b => do
    let e ← formedExpr q constants e
    let b ← formedBlock q constants b
    return ⟨.seq e.val b.val, e.property, b.property⟩
  | .lastPat k p t e => do
    let t ← FormationTypes.formedTy q.formation.atoms t
    let e ← formedExpr q constants e
    return ⟨.lastPat (if k then .shadow else .bind) (← p.toSurface) t.val e.val, t.property, e.property⟩
  | .bindPat k p t e b => do
    let t ← FormationTypes.formedTy q.formation.atoms t
    let e ← formedExpr q constants e
    let b ← formedBlock q constants b
    return ⟨.bindPat (if k then .shadow else .bind) (← p.toSurface) t.val e.val b.val, t.property, e.property, b.property⟩
termination_by b => sizeOf b

end


private structure ConstantState (q : Context) where
  cache : Cache q := []
  values : Cache q := []
  active : List String := []

private partial def expandConstant (q : Context) (table : List ConstantEntry) (name : String) :
    StateT (ConstantState q) (Except String) Unit := do
  let state ← get
  if state.cache.any (fun row => row.1 == name) then return
  if state.active.contains name then throw s!"cyclic constant: {name}"
  let some entry := table.find? (fun e => e.name == name) | throw s!"missing constant: {name}"
  modify fun s => {s with active := name :: s.active}
  for dependency in (constantNames (Lean.toJson entry.body)).eraseDups do
    expandConstant q table dependency
  let current ← get
  let body ← formedExpr q { cache := current.cache, values := current.values } entry.body
  let valueBody ← formedExpr q { cache := current.values, values := current.values } entry.body
  let value := Benitoite.Release.Refinement.Surface.PatternValues.evalConstant
    Benitoite.Release.Refinement.Surface.PatternValues.defaultFuel
    Benitoite.Release.Refinement.Surface.PatternValues.maxStringBytes
    Benitoite.Release.Refinement.Surface.PatternValues.maxStringBudget valueBody.val
  let ty ← FormationTypes.formedTy q.formation.atoms entry.ty
  let expr : ExprOf q := ⟨.constE ty.val body.val, ty.property, body.property⟩
  let valueEntry : ExprOf q :=
    match value with
    | some v =>
        match hv : Benitoite.Release.Refinement.Surface.PatternValues.valueExpr v with
        | some inner => ⟨.constE ty.val inner, ty.property, valueExpr_support q hv⟩
        | none => expr
    | none => expr
  modify fun s => {s with cache := (name, expr) :: s.cache, values := (name, valueEntry) :: s.values, active := s.active.tail}

/-- 定数を `Input.constantCache` と同じ順で展開し、共有の本体の表と値の表を返す。 -/
def constantTables (q : Context) (input : Input) : Except String (FormedTables q) := do
  if (input.constants.map ConstantEntry.name).eraseDups.length != input.constants.length then
    throw "duplicate constant name"
  let (_, state) ← (input.constants.forM (fun e => expandConstant q input.constants e.name)).run {}
  return { cache := state.cache, values := state.values }

def constantCache (q : Context) (input : Input) : Except String (Cache q) := do
  return (← constantTables q input).cache

end Benitoite.Exchange.BodyFormation
