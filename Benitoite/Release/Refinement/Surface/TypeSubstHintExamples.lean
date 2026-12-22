import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckFormation
import Benitoite.Release.Refinement.Surface.TypeSubstSafe
import Benitoite.Release.Refinement.TermTypeSubst
import Benitoite.Release.Refinement.ScopePublicValues
import Benitoite.Release.Refinement.Transport
import Benitoite.Exchange.Version

/-! # 欄の案内の生成、生成した要素の項、生成した構成子の値と型の代入

項の型の代入（`Term.substTypeAt`）と、名目型の証拠（`Term.HasData`）の型引数の対応を、実際の生成の関数を走らせて
調べる。

- 欄の案内の生成（`CheckDataHint.inferFieldHint`）: 受け手が `listAt` の適用で、署名の `resultData` が `Box<tvar 0>`
  （型引数の列は空）のとき、Boolean の欄の参照の案内は型引数 `[Boolean]` を選ぶ（交換から案内を受けるのではなく、
  Lean が受け手の署名と欄の宣言から作る）。欄の参照・項・述語の形成の検査は通り、型変数 0 ↦ Integer を代入すると
  通らない。代入の後は、`.widen` を通す証拠を含めて、欄の参照の宣言の照合（`FieldRef.Declared`）が無い。欄
  `typeArgs` を持たない交換の JSON を往復しても、同じ項と同じ検査の結果になる。
- `@reflect` の本体の写しが作る要素の項: 要素の型が `Box<A>` のリストのパターンは、署名の `resultData` が
  `Box<tvar 0>` の `listAt` の項を作る（要素の型が data なので、型変数の要素を断る条件に当たらない）。
- 生成した構成子の値 `Box<T>(idT<T>(x))`: 写しは通り、項の形成（`declaredTerm`）も通る。欄の項は結果が型変数の
  記号の適用なので、宣言の型引数 `[T]` での欄の照合（`Term.SlotsFit`）は、どの構成子でも得られない。
- 型変数の位置の構文の条件（`Term.TypeArgsSafe`・`Surface.ReflectValue.Safe`）の例: 型変数の位置の Boolean の定数と値の
  無い実引数は条件に合わず、生成した `g<A>(a)` と `Box<T>(idT<T>(x))` は合う。`listAt` の `resultData` の型変数は、
  引数の位置ではないので条件の外である（名目型の証拠の型引数の対応は別に要る）。
-/
namespace Benitoite.Release.Refinement.Surface.TypeSubstHintExamples

open CheckFormation CheckCompare

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def eInt : ErasedTy := .sort .integer
private def one (a : ErasedTy) : ErasedTyList := .cons a .nil
private def boxCons : ConName → Option ConDecl := fun c => if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩ else none

/-! ## 欄の案内の生成（`inferFieldHint`） -/

/-- `Box<T>(value: T)` だけを宣言する核のプログラム。data の分散を宣言しないので、型引数は不変である。 -/
private def PB : Refinement.Program where
  defs := fun _ => none
  cons := boxCons
  ops := fun _ => none
  effects := fun _ => none
  classes := fun _ => none
  impls := fun _ => none

private def qB : Input := { atoms := [], ctors := fun d => if d = "Box" then ["Box"] else [] }

/-- `Box.value` の Boolean の欄の参照と、Integer の欄の参照。 -/
private def valueBool : FieldRef := ⟨"Box", "Box", 0, .boolean⟩
private def valueInt : FieldRef := ⟨"Box", "Box", 0, .integer⟩

/-- 受け手 `listAt([], 0)`。署名の `resultData` は `Box<tvar 0>`、型引数の列は空。 -/
private def recv : Term := listAtTerm .data (.listValue []) (.integer 0) (some ("Box", one (.tvar 0)))
/-- 型変数 0 ↦ Integer を代入した受け手（`recv.substTypeAt 0 [Integer]` と同じ項）。 -/
private def recvInt : Term := listAtTerm .data (.listValue []) (.integer 0) (some ("Box", one eInt))
private def projB : Term := .field valueBool recv
private def predB : Pred := .compare .boolean .eq projB (.boolean true)

/-- 案内が型引数 `ts` の `.app` か。 -/
private def hintIsApp (h : Option DataHint) (ts : List Ty) : Bool :=
  match h with
  | some (.app us) => rawTyEq [] (.data "" us) (.data "" ts)
  | _ => false

-- 1・2: 不変の型引数と型変数の欄を持つ `Box`、型引数の列が空で `resultData` が `Box<tvar 0>` の `listAt`。
#guard decide (Refinement.Program.varianceFor PB "Box" 1 = [.invariant])
#guard (listAtSig .data (some ("Box", one (.tvar 0)))).typeArgs == []
#guard termEq (recv.substTypeAt 0 [eInt]) recvInt
-- 3: 案内の生成は、型変数の位置に Boolean を選んで `.app [Boolean]` を作る。
#guard hintIsApp ((CheckDataHint.inferFieldHint qB PB [] recv valueBool).map (·.val)) [bool]
-- Integer の欄の参照なら `.app [Integer]` を作る（同じ受け手の型引数の位置を、欄の要求ごとに選ぶ）。
#guard hintIsApp ((CheckDataHint.inferFieldHint qB PB [] recv valueInt).map (·.val)) [int]
-- 4・5: 欄の参照の検査、項の記号の適用の形成、項と述語の宣言の照合は通る。
#guard fieldCheck qB PB [] [] recv valueBool
#guard termAppsFormed? [] projB
#guard declaredTerm qB PB [] [] [] projB
#guard declaredPred qB PB [] [] none [] predB
-- 6: 型変数 0 ↦ Integer を代入すると、案内は作られず、欄の参照・項・述語の検査は通らない。
#guard (CheckDataHint.inferFieldHint qB PB [] recvInt valueBool).isNone
#guard !fieldCheck qB PB [] [] recvInt valueBool
#guard !declaredTerm qB PB [] [] [] (projB.substTypeAt 0 [eInt])
#guard !declaredPred qB PB [] [] none [] (predB.substTypeAt 0 [eInt])
-- 項の記号の適用の形成（`termAppsFormed?`）は欄の宣言を読まないので、代入の後も通る。
#guard termAppsFormed? [] (projB.substTypeAt 0 [eInt])
-- 対照: 代入の後も、Integer の欄の参照は通る。
#guard fieldCheck qB PB [] [] recvInt valueInt

-- 代入の前の欄の参照の宣言の照合（`FieldRef.Declared`）は、型引数 `[Boolean]` の `.app` で成り立つ。
example (C : TypeCtx) (Γ : Ctx) : FieldRef.Declared PB C Γ recv valueBool :=
  ⟨[bool], ⟨"Box", 1, [.tvar 0]⟩, .tvar 0, .app rfl ⟨trivial, trivial⟩, rfl, rfl, rfl, rfl,
    by simp [Ty.WF], by rw [Ty.subst_tvar_zero, Ty.hasSort_norm]; rfl⟩

/-- 代入の後の受け手の `HasData` の型引数は、どの証拠でも Integer の sort を持つ一つの型である（`.widen` は
不変の型引数の観測の型の正規形を保つ）。 -/
private theorem recvInt_args {Γ : Ctx} {t : Term} {d : DataName} {ts : List Ty} (h : Term.HasData PB Γ t d ts) :
    t = recvInt → ∃ a, ts = [a] ∧ a.sort? = some .integer := by
  refine Term.HasData.rec
    (motive_1 := fun t _ ts _ => t = recvInt → ∃ a, ts = [a] ∧ a.sort? = some .integer)
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ => True)
    (fun _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ _ heq => by cases heq)
    (@fun _ _ _ bs _ hle ih heq => ?widen)
    (fun hr hf heq => ?app)
    trivial (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) h
  case widen =>
    obtain ⟨a, rfl, ha⟩ := ih heq
    change TypeArgsLe PB [] [] [.invariant] (observationTypes [a]) (observationTypes bs) at hle
    cases bs with
    | nil => simp only [observationTypes] at hle; cases hle
    | cons b bs =>
      simp only [observationTypes] at hle
      cases hle with
      | invariant_cons hn ht =>
        cases bs with
        | cons b' bs => simp only [observationTypes] at ht; cases ht
        | nil =>
          refine ⟨b, rfl, ?_⟩
          have h1 := congrArg Ty.sortSlot hn
          rw [Ty.sortSlot_norm, Ty.sortSlot_norm] at h1
          unfold Ty.sortSlot at h1
          rw [Ty.sort?_observationType, Ty.sort?_observationType, ha] at h1
          cases hb : b.sort? with
          | none => simp [hb] at h1
          | some s => simp only [hb, SortSlot.fixed.injEq] at h1; rw [h1]
  case app =>
    cases heq
    rw [show (listAtSig .data (some ("Box", one eInt))).resultData = some ("Box", one eInt) from rfl] at hr
    cases hr
    rename_i ts
    cases ts with
    | nil => exact absurd hf (by simp [one, ErasedTyList.Fits])
    | cons a ts =>
      cases ts with
      | nil => exact ⟨a, rfl, hf.1⟩
      | cons _ _ => exact absurd hf (by simp [one, ErasedTyList.Fits])

-- 7: 代入の後は、`.widen` を通す証拠を含めて、Boolean の欄の参照の宣言の照合が無い。
example (C : TypeCtx) (Γ : Ctx) : ¬ FieldRef.Declared PB C Γ recvInt valueBool := by
  rintro ⟨ts, cd, a, hd, hc, -, -, ha, -, hs⟩
  obtain ⟨b, rfl, hb⟩ := recvInt_args hd rfl
  simp [valueBool, PB, boxCons] at hc
  subst hc
  simp [valueBool] at ha
  subst ha
  rw [Ty.subst_tvar_zero, Ty.hasSort_norm] at hs
  simp [Ty.HasSort, hb, valueBool] at hs
-- 代入の後も、Integer の欄の参照の宣言の照合は成り立つ（型引数 `[Integer]`）。
example (C : TypeCtx) (Γ : Ctx) : FieldRef.Declared PB C Γ recvInt valueInt :=
  ⟨[int], ⟨"Box", 1, [.tvar 0]⟩, .tvar 0, .app rfl ⟨rfl, trivial⟩, rfl, rfl, rfl, rfl,
    by simp [Ty.WF], by rw [Ty.subst_tvar_zero, Ty.hasSort_norm]; rfl⟩

/-! ### 欄 `typeArgs` を持たない交換の JSON の往復 -/

open Lean in
/-- 述語を JSON に書いて読み直す。 -/
private def roundTrip (p : Pred) : Option Pred :=
  match (fromJson? (toJson p) : Except String Pred) with
  | .ok q => some q
  | .error _ => none

open Lean in
/-- 述語の JSON が、外から受ける読み手の型引数の欄の検査に通るか。 -/
private def noTypeArgs (p : Pred) : Bool :=
  (Benitoite.Exchange.rejectUnexchangedTypeArgs (toJson p)).toBool

-- 8: 書いた JSON は欄 `typeArgs` を持たず（外から受ける読み手の検査に通り）、読み直すと同じ述語で、同じ検査の結果になる。
#guard noTypeArgs predB && noTypeArgs (predB.substTypeAt 0 [eInt])
#guard (roundTrip predB).any (predEq predB)
#guard (roundTrip predB).any fun q => declaredPred qB PB [] [] none [] q
#guard (roundTrip (predB.substTypeAt 0 [eInt])).any (predEq (predB.substTypeAt 0 [eInt]))
#guard (roundTrip (predB.substTypeAt 0 [eInt])).any fun q => !declaredPred qB PB [] [] none [] q

/-! ## `@reflect` の本体の写しが作る `listAt` の項 -/

private def noEff : Eff := .mk (fun _ => false) []
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def univB : ReflectUniverse := { dataNames := ["Box"], ctors := qB.ctors }
private def boxA : Ty := .data "Box" [.tvar 0]
/-- `return match … end match` の案内（照合する値の型だけを持つ）。 -/
private def matchGuide (a : Ty) : Check.Guide :=
  .node .B_Last {} [.node .E_ReturnTail {} [.node .E_Match { types := [a] } [.unknown, .unknown]]]

/-- `hasBox<A>(xs: List[Box[A]]) -> Integer` の
`return match xs with case [Box(_), .._] => 1 case _ => 0 end match`。 -/
private def hasBox : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["xs"], params := [.list boxA], ret := int, eff := noEff,
    reflect := some {},
    body := .last (.returnE int (.matchE int (.local 0)
      (.cons [⟨.list [.con none "Box" [.wild]] (some .skip) [], []⟩] none (.last (lit 1))
        (.cons [⟨.wild, []⟩] none (.last (lit 0)) .nil)))) }

private def progB : Program where
  defs := fun f => if f = "hasBox" then some hasBox else none
  cons := boxCons
  reflectNames := ["hasBox"]

private def outB : Option ReflectOut :=
  (progB.defs "hasBox").bind fun d => progB.reflectBodyOut? qB univB "hasBox" d (matchGuide (.list boxA))

/-- 生成した受け手の項。 -/
private def genRecv : Term := listAtTerm .data (.var 0) (.integer 0) (some ("Box", one (.tvar 0)))

-- 一つ目の節の条件は `1 <= len(xs)` と、`resultData` が `Box<tvar 0>`（型引数の列は空）の `listAt` の構成子の判定。
#guard match outB with
  | some { cases := [(.and (.le (.integer 1) (.measure .listLength (.var 0)))
        (.constructorIs (.app (.builtin .listAt) sig [some (.var 0), some (.integer 0)]) "Box"), .integer 1, _),
      (_, .integer 0, _)], .. } =>
    sig == listAtSig .data (some ("Box", one (.tvar 0))) && sig.typeArgs == []
  | _ => false
-- パターンの写しを直に走らせても、要素を束縛する位置の項は同じ `listAt` の項である（束縛の型は要素の型 `Box<A>`）。
private def envB : ReflectBodyEnv :=
  { same := fun _ => false, cons := boxCons, fieldTys := fun c => if c = "Box" then [.tvar 0] else [], formation := qB }
#guard match Pattern.reflectMatch? envB (some (.var 0)) (.list boxA) (.list [.var] (some .skip) []) with
  | some (_, [(some t, a)]) => termEq t genRecv && rawTyEq [] a boxA
  | _ => false
-- 生成した構成子の判定の形成: 案内の生成は、型変数の位置に観測の型の既定（Unit）を選ぶ。
#guard hintIsApp ((CheckDataHint.inferConstructorHint qB PB [some (.list boxA)] genRecv "Box").map (·.val)) [.base .unit]
#guard constructorCheck qB PB [some (.list boxA)] [] genRecv "Box"
-- 要素の項の欄の参照の案内も、欄の要求に合わせて型変数の位置を選ぶ（`[Boolean]`）。
#guard hintIsApp ((CheckDataHint.inferFieldHint qB PB [some (.list boxA)] genRecv valueBool).map (·.val)) [bool]

/-- 要素の値は、要素の型の篩を消した型が data なら、その名前と消した型引数を署名の `resultData` に持つ `listAt` の項
である。リストのパターンの写し（`Pattern.reflectMatch?` の `.list` の腕）は、同じ要素の型 `e` から `rd` を作って渡す。 -/
theorem reflectElemValue?_data {e : Ty} {d : DataName} {es : ErasedTyList} (h : e.erase = .data d es) (s k : Term) :
    reflectElemValue? e s k (match e.erase with | .data d es => some (d, es) | _ => none) =
      some (some (listAtTerm .data s k (some (d, es)))) := by
  simp only [reflectElemValue?, h, ErasedTy.reflectSlot]

/-! ## 生成した構成子の値 `Box<T>(idT<T>(x))` -/

private def exprs : List Expr → Exprs
  | [] => .nil
  | e :: es => .cons e (exprs es)
private def callE (g : FunName) (ts : List Ty) (args : List Expr) : Expr :=
  .call (.funName g ts []) (args.map fun _ => none) (List.range args.length) (exprs args)
/-- `idT<T>(x: T) -> T`。 -/
private def idT : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := .tvar 0, eff := noEff,
    reflect := some {}, body := .last (.returnE (.tvar 0) (.local 0)) }
/-- 呼ぶ側 `h<T>(x: T)` と `hI(x: Integer)`。 -/
private def hT : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := int, eff := noEff,
    reflect := none, body := .last (.returnE int (lit 0)) }
private def hI : Def := { hT with tparams := [], params := [int] }
private def progC : Program where
  defs := fun f => if f = "idT" then some idT else if f = "h" then some hT else if f = "hI" then some hI else none
  cons := boxCons
  reflectNames := ["idT"]
/-- `Box<t>(idT<t>(x))`。 -/
private def boxOfId (t : Ty) : Expr := .conCall "Box" [t] (exprs [callE "idT" [t] [.local 0]])
private def genC (d : Def) (t : Ty) : Option ReflectValue := (boxOfId t).reflectValue? (progC.reflectTermEnv d)

/-- 生成した値の欄の項（`idT<T>(x)`）。 -/
private def idApp : Term :=
  .app (.defined "idT") { arguments := [.tvar 0], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] }
    [some (.var 0)]
private def boxT : Term := .dataValue "Box" [some idApp]

-- 生成: 写しは通り、欄の項は結果が `tvar 0` の `idT` の適用、値の型は `Box<tvar 0>`。
#guard match genC hT (.tvar 0) with
  | some (some t, .data "Box" (.cons (.tvar 0) .nil)) => termEq t boxT
  | _ => false
-- 呼ぶ側の引数が Integer なら、欄の項の結果は Integer。
#guard match genC hI int with
  | some (some (.dataValue "Box" [some (.app (.defined "idT") sig [some (.var 0)])]), .data "Box" (.cons (.sort .integer) .nil)) =>
    sig.result == .fixed .integer && sig.typeArgs == [.fixed .integer]
  | _ => false
-- 形成: 項の宣言の照合（欄の数だけを見る）は通る。構成子の判定と欄の参照の検査は通らない。
#guard declaredTerm qB PB [] [some (.tvar 0)] [] boxT
#guard !constructorCheck qB PB [some (.tvar 0)] [] boxT "Box"
#guard !fieldCheck qB PB [some (.tvar 0)] [] boxT valueBool
#guard !fieldCheck qB PB [some (.tvar 0)] [] boxT valueInt

/-- 結果が型変数の記号の適用は、型変数の欄型に、どの構成子でも合わない（`data`・`sorted` は欄型の sort か data の
核を、`var` は変数の項を、`rigid` は柔軟でない欄型を要する）。 -/
theorem idApp_not_slotFits (P : Refinement.Program) (Γ : Ctx) : ¬ Term.SlotFits P Γ idApp (.tvar 0) := by
  intro h
  cases h <;> simp_all [idApp, Ty.norm, Ty.core, Ty.HasSort, Ty.sort?, Ty.ObsFlexible, Ty.observationType]

-- 宣言の型引数 `[T]` での欄の照合（`HasData.value` の前提）は得られない。
example (P : Refinement.Program) (Γ : Ctx) : ¬ Term.SlotsFit P Γ [.tvar 0] [some idApp] [.tvar 0] := by
  intro h
  cases h with
  | some _ hf _ =>
    rw [Ty.subst_tvar_zero] at hf
    exact idApp_not_slotFits P Γ (by simpa [Ty.norm] using hf)

/-! ## 型変数の位置の構文の条件の例 -/

/-- 型変数 0 を引数に取り、Integer を返す署名。 -/
private def sigT0 : SymbolSig := { arguments := [.tvar 0], result := .fixed .integer, resultData := none, typeArgs := [] }
/-- 生成した `g<A>(a)` の署名（`TypeSubstCounterexamples.lean` の呼ぶ側 `cA<A>(a: A, n: Integer)` の文脈）。 -/
private def sigG : SymbolSig :=
  { arguments := [.tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }

-- 型変数の位置の Boolean の定数と値の無い実引数は、どの表でも条件に合わない。
example (S : List SortSlot) : ¬ (Term.app (.defined "f") sigT0 [some (.boolean true)]).TypeArgsSafe S := by
  simp [Term.TypeArgsSafe, Term.TVarArgsIn, Term.SlotIn, sigT0]
example (S : List SortSlot) : ¬ (Term.app (.defined "f") sigT0 [none]).TypeArgsSafe S := by
  simp [Term.TypeArgsSafe, Term.TVarArgsIn, sigT0]
-- 外側の署名が固定の sort だけでも、内側の適用の型変数の位置を調べる。
example (S : List SortSlot) :
    ¬ (Term.app (.defined "h") (listAtSig .integer) [some (.app (.defined "f") sigT0 [some (.boolean true)])]).TypeArgsSafe S := by
  simp [Term.TypeArgsSafe, Term.TVarArgsIn, Term.TypeArgsSafeSlots, Term.SlotIn, sigT0, listAtSig]
-- 写した値の照合（`ReflectValue.Fits`）は項の中身を見ないので通るが、構文の条件には合わない（割当で型変数 0 を
-- Boolean に読めば解釈の sort は合う）。
#guard Surface.ReflectValue.Fits (some (.boolean true), .tvar 0)
example (S : List SortSlot) : ¬ Surface.ReflectValue.Safe S (some (.boolean true), .tvar 0) := by
  simp [Surface.ReflectValue.Safe, ErasedTy.reflectSlot, Term.SlotIn]
-- 生成した `g<A>(a)`（局所 `a` は番号 1）は、型変数を残す表 `[Integer, tvar 0]` で条件に合う。この表は呼ぶ側の
-- 文脈の型変数を残す表で、引数の表（`paramTable`）とも同じである。
#guard Ctx.reflectSortTable [some int, some (.tvar 0)] == [.fixed .integer, .tvar 0]
#guard Surface.ReflectTermEnv.paramTable [.tvar 0, int] == [.fixed .integer, .tvar 0]
example : (Term.app (.defined "g") sigG [some (.var 1)]).TypeArgsSafe [.fixed .integer, .tvar 0] := by
  simp [Term.TypeArgsSafe, Term.TVarArgsIn, Term.TypeArgsSafeSlots, Term.SlotIn, sigG]
-- 生成した `Box<T>(idT<T>(x))` は構文の条件に合う（欄の照合 `Term.SlotsFit` の問題は別である）。
example : Surface.ReflectValue.Safe [.tvar 0] (some boxT, .data "Box" (one (.tvar 0))) := by
  simp [Surface.ReflectValue.Safe, Term.TypeArgsSafe, Term.TVarArgsIn, Term.TypeArgsSafeSlots, Term.SlotIn,
    Term.SortsAs, boxT, idApp, ErasedTy.reflectSlot]
-- `listAt` の `resultData` の型変数は引数の位置ではないので、受け手 `listAt([], 0)` は条件に合う。
example : recv.TypeArgsSafe [] := by
  simp [recv, listAtTerm, listAtSig, Term.TypeArgsSafe, Term.TVarArgsIn, Term.TypeArgsSafeSlots]

-- 条件に合う `g<A>(a)` は、型変数 0 ↦ Integer の代入の後も、元の項を代入から作った割当で読むことと解釈が同じである
-- （環境は、元の表に代入から作った割当で合う）。引数の位置の型変数が Integer の見方に変わっても、実引数の観測は
-- 割当の下で既に Integer の sort を持つ。
example (ι : SymbolModel) (η : ObservationEnvModel)
    (hη : η.WellSorted (ι.substTypeAt 0 [eInt]) [.fixed .integer, .tvar 0]) :
    ((Term.app (.defined "g") sigG [some (.var 1)]).substTypeAt 0 [eInt]).interpret ι η =
      (Term.app (.defined "g") sigG [some (.var 1)]).interpret (ι.substTypeAt 0 [eInt]) η :=
  Term.interpret_substTypeAt_safe hη _ (by simp [Term.TypeArgsSafe, Term.TVarArgsIn, Term.TypeArgsSafeSlots,
    Term.SlotIn, sigG])
-- 受け手 `listAt([], 0)` の射影の述語も、代入の後の解釈は元の述語を代入から作った割当で読むことと同じである。
example (ι : SymbolModel) :
    (predB.substTypeAt 0 [eInt]).interpret ι (fun _ => none) = predB.interpret (ι.substTypeAt 0 [eInt]) (fun _ => none) :=
  Pred.interpret_substTypeAt_safe (S := []) (ObservationEnvModel.wellSorted_nil _ _) predB
    (by simp [predB, projB, recv, listAtTerm, listAtSig, Pred.TypeArgsSafe, Term.TypeArgsSafe, Term.TVarArgsIn,
      Term.TypeArgsSafeSlots])

-- 観測の無い型と型変数を置く代入は閉じた評価を保つ（前提 `resolve empty = none`）。Decimal は前提に合わない。
#guard [ErasedTy.other, .tvar 3].all fun e => (e.reflectSlot.resolve SymbolModel.empty).isNone
#guard !((ErasedTy.sort .decimal).reflectSlot.resolve SymbolModel.empty).isNone
example (p : Pred) : (p.substTypeAt 0 [.other, .tvar 3]).evalClosed = p.evalClosed :=
  Pred.evalClosed_substTypeAt_unresolved (by simp [ErasedTy.reflectSlot, SortSlot.resolve, SymbolModel.empty]) p

end Benitoite.Release.Refinement.Surface.TypeSubstHintExamples
