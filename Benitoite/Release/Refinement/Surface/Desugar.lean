import Benitoite.Release.Refinement.Surface.Basic
import Benitoite.Release.Refinement.ValueRenamingFixed
import Benitoite.Release.Refinement.ValueBinding

/-!
# 表層からの脱糖

再帰は Expr・Exprs・HoleArgs・Arms・Clauses・Block の構造に沿う。子を元の環境で脱糖してから、
挿入する let の個数だけ Comp.rename で自由変数をずらす。
let の中の局所束縛とラムダの引数は rename の upRen により保護される。
opPrim が未定義の項には Unit を返す。型付けの E_Binary・E_Neg がこの場合を排除する。
-/

namespace Benitoite.Release.Refinement.Surface

/-- 外側の文脈で書いた型の列を、k 個の束縛の下へ移す。 -/
def shiftTs (k : Nat) (ts : List Ty) : List Ty := ts.map (Ty.shiftV k 0)

/-- 外側の文脈で書いた行の列を、k 個の束縛の下へ移す。 -/
def shiftEs (k : Nat) (es : List Eff) : List Eff := es.map (Eff.shiftV k 0)

/-- x1,…,xn は、すべて束縛した後で番号 n-1,…,0 になる。 -/
def boundVars (n : Nat) : List Val := (List.range n).reverse.map Val.var

/-- ms は同じ元の環境で脱糖済み。body は全 let を束縛した環境の計算。 -/
def letChain (depth : Nat) (ms : List Comp) (body : Comp) : Comp :=
  match ms with
  | [] => body
  | m :: rest => .letIn (m.rename (· + depth)) (letChain (depth + 1) rest body)

def sequence (ms : List Comp) (finish : List Val → Comp) : Comp :=
  letChain 0 ms (finish (boundVars ms.length))

/-- 評価済みの値と、ソース順に一度だけ評価する固定式を区別する。 -/
inductive ArgPlan (α : Type := Comp) where
  | direct (value : Val)
  | evaluate (comp : α)

/-- 値だけの引数は通常束縛を増やさない。 -/
def argEvals {α : Type} : List (ArgPlan α) → List α
  | [] => []
  | .direct _ :: rest => argEvals rest
  | .evaluate m :: rest => m :: argEvals rest

/-- 直接値は追加した束縛の総数だけ移し、固定式は右に残る固定式の数を指す。 -/
def argValues {α : Type} (shift : Nat) : List (ArgPlan α) → List Val
  | [] => []
  | .direct v :: rest => v.rename (· + shift) :: argValues shift rest
  | .evaluate _ :: rest => .var (argEvals rest).length :: argValues shift rest

/-- depth は callee 等、引数列より先に挿入した束縛の数である。 -/
def sequenceArgs (depth : Nat) (plans : List ArgPlan) (finish : List Val → Comp) : Comp :=
  letChain depth (argEvals plans) (finish (argValues (depth + (argEvals plans).length) plans))

/-- 呼び出しの頭。辞書は計算を作らず、値引数より先に渡す。 -/
inductive CallHead where
  | app (func : Val) (dicts : List Val)
  | meth (dict : Val) (method : MethName) (tys : List Ty) (effs : List Eff) (dicts : List Val) (ranges : List RangeIx := [])
  /-- 外部関数の直接の呼出し。辞書を持たない。 -/
  | external (f : ExternalFunctionId) (tys : List Ty)

/-- 頭の辞書も、元の環境の自由変数として移す。 -/
def CallHead.rename (ξ : Nat → Nat) : CallHead → CallHead
  | .app v ds => .app (v.rename ξ) (Val.renameList ξ ds)
  | .meth d m ss es us rs => .meth (d.rename ξ) m (ss.map (renameTy ξ)) (es.map (renameEff ξ)) (Val.renameList ξ us) rs
  | .external f ts => .external f (ts.map (renameTy ξ))

/-- `.app` は 01-12「Calls」の直接の呼び出しと01-12「Type classes」第 3 行:
f[T̄; Ē](Ū, x1, …, xn)（Ū は決めた辞書。辞書が空なら名前の直接の呼び出し）。 -/
def CallHead.apply : CallHead → List Val → Comp
  | .app v ds, ws => .app v (ds ++ ws)
  -- 同表第 1 行: V.m[S̄; Ē](Ū, x1, …, xn)。
  | .meth d m ss es us rs, ws => .meth d m ss es (us ++ ws) rs
  | .external f ts, ws => .externalCall f ts ws

/-- Rust prepare と同じく裸の名前だけを直接の頭にする。括弧は値の形を保つ。 -/
def directCallee : Expr → Option CallHead
  | .funName f ts es rs => some (.app (.fnRef f ts es rs) [])
  -- 01-12「Type classes」第 3 行: 制約を持つ関数の呼び出し。
  | .funDicts f ts es ds _ _ _ _ rs => some (.app (.fnRef f ts es rs) (DictEv.toValList ds))
  -- 同表第 1 行: メソッドの呼び出し。
  | .methName d m ss es us _ _ _ _ rs => some (.meth d.toVal m ss es (DictEv.toValList us) rs)
  | .primName b ts es rs => some (.app (.prim b ts es rs) [])
  -- 01-12「Core calculus formalization with refinements」: 外部関数の直接の呼出し。
  | .externalName f ts => some (.external f ts)
  -- 01-12「Handlers」: 利用者の操作を直接呼ぶ op(e1,…,en)。
  | .opName o ts rs => some (.app (.op o ts rs) [])
  | .opDicts o ts ds _ _ _ _ rs => some (.app (.op o ts rs) (DictEv.toValList ds))
  | _ => none

def directHeads : Exprs → List CallHead
  | .nil => []
  | .cons f fs => (directCallee f).getD (.app (.const .unit) []) :: directHeads fs

mutual
  /-- 脱糖が値をそのまま返す式の値。局所の名前・リテラル・符号付きリテラル・Unit・引数のない構成子と、
  全ての引数が欄の位置の値である構成子の呼出しと record の構成、それらを括弧で囲んだ式である。
  括弧の脱糖は中の式の脱糖と同じなので（01-12「Desugaring from the surface language」の括弧の行）、
  括弧の式は中の式と同じ値を持つ。構成子の呼出しと record の構成は、引数を束縛せずに構成した値を
  そのまま返す形へ脱糖する（脱糖の節の構成子の呼出しと record の行）。 -/
  def Expr.valueOf? : Expr → Option Val
    | .paren e => e.valueOf?
    | .local i => some (.var i)
    | .literal l => some (.const l.toConst)
    | .negInt n => some (.const (.integer n.negValue))
    | .negFloat x => some (.const (.float64 (-x).toBits))
    | .negDecimal n scale => some (.const (.decimal (-n) scale))
    | .negInteger8 n => some (.const (.integer8 (-Int.ofNat n)))
    | .negInteger16 n => some (.const (.integer16 (-Int.ofNat n)))
    | .negInteger32 n => some (.const (.integer32 (-Int.ofNat n)))
    | .negFloat32 bits => some (.const (.float32 (bits ^^^ 0x80000000)))
    | .unit => some (.const .unit)
    | .nullCon c ts => some (.con c ts [])
    | .conCall c ts args => args.fieldValues?.map (fun vs => .con c ts vs)
    | .record c ts positions args =>
        args.fieldValues?.map (fun vs => .con c ts
          (recordFields positions.length positions vs (.const .unit)))
    | _ => none

  /-- 構成子の呼出しと record の構成の欄の位置の値。`valueOf?` の値に加え、全ての要素が
  `valueOf?` の値であるリストのリテラル（括弧で囲んでもよい）をリストの値とする。
  呼び出しの引数の位置の値（`argValueOf?`）とは別に、欄の位置では構成した値をそのまま返す。 -/
  def Expr.fieldValueOf? : Expr → Option Val
    | .paren e => e.fieldValueOf?
    | .list _ es => es.elementValues?.map .list
    | .local i => some (.var i)
    | .literal l => some (.const l.toConst)
    | .negInt n => some (.const (.integer n.negValue))
    | .negFloat x => some (.const (.float64 (-x).toBits))
    | .negDecimal n scale => some (.const (.decimal (-n) scale))
    | .negInteger8 n => some (.const (.integer8 (-Int.ofNat n)))
    | .negInteger16 n => some (.const (.integer16 (-Int.ofNat n)))
    | .negInteger32 n => some (.const (.integer32 (-Int.ofNat n)))
    | .negFloat32 bits => some (.const (.float32 (bits ^^^ 0x80000000)))
    | .unit => some (.const .unit)
    | .nullCon c ts => some (.con c ts [])
    | .conCall c ts args => args.fieldValues?.map (fun vs => .con c ts vs)
    | .record c ts positions args =>
        args.fieldValues?.map (fun vs => .con c ts
          (recordFields positions.length positions vs (.const .unit)))
    | _ => none

  /-- リストのリテラルの要素の値。全ての要素が `valueOf?` の値のときだけ、ソース順の値の列を返す。 -/
  def Exprs.elementValues? : Exprs → Option (List Val)
    | .nil => some []
    | .cons e es => do
        let v ← e.valueOf?
        let vs ← es.elementValues?
        pure (v :: vs)

  /-- 構成子の呼出しと record の構成の引数の値の列。全ての引数が欄の位置の値のときだけ、
  ソース順の値の列を返す。 -/
  def Exprs.fieldValues? : Exprs → Option (List Val)
    | .nil => some []
    | .cons e es => do
        let v ← e.fieldValueOf?
        let vs ← es.fieldValues?
        pure (v :: vs)
end

/-- 呼び出しの引数の位置で、束縛せずにそのまま渡す値。`valueOf?` の値（構成子の呼出しと
record の構成を除く）に加え、全ての要素が `valueOf?` の値であるリストのリテラル（括弧で囲んでもよい）を
リストの値とする。要素は効果を持たない値なので、リテラルを先に束縛しなくても評価の結果と効果は変わらない
（`Exprs.elementValues_desugar`）。束縛と篩の導入の位置（`E_Refine`）では、リテラルは今までどおり
`E_List`・`E_ListRefined` で要素を束縛する。構成子の呼出しと record の構成は、呼び出しの引数の位置では
従来どおり束縛して渡す（欄の位置で値として読むのは `fieldValueOf?` の側である）。 -/
def Expr.argValueOf? : Expr → Option Val
  | .paren e => e.argValueOf?
  | .list _ es => es.elementValues?.map .list
  | .conCall _ _ _ => none
  | .record _ _ _ _ => none
  | e => e.valueOf?

/-- `valueOf?` と `argValueOf?` の両方が値を持つ式では、値は一致する。 -/
theorem Expr.argValueOf_of_valueOf {e : Expr} {v w : Val}
    (hv : e.argValueOf? = some w) (h : e.valueOf? = some v) : w = v := by
  cases e
  case paren e =>
    simp only [Expr.valueOf?, Expr.argValueOf?] at hv h
    exact Expr.argValueOf_of_valueOf hv h
  case list => simp [Expr.valueOf?] at h
  case conCall => simp [Expr.argValueOf?] at hv
  case record => simp [Expr.argValueOf?] at hv
  all_goals simp_all [Expr.valueOf?, Expr.argValueOf?]
termination_by structural e

/-- `valueOf?` の値は、欄の位置でも同じ値である。 -/
theorem Expr.fieldValueOf_of_valueOf {e : Expr} {v : Val} (h : e.valueOf? = some v) :
    e.fieldValueOf? = some v := by
  cases e
  case paren e =>
    simp only [Expr.valueOf?, Expr.fieldValueOf?] at h ⊢
    exact Expr.fieldValueOf_of_valueOf h
  case list => simp [Expr.valueOf?] at h
  all_goals simp_all [Expr.valueOf?, Expr.fieldValueOf?]
termination_by structural e


/-- 値の抽出を一度定め、全値の判定と混在する計画で共有する。 -/
def Exprs.argPlan : Exprs → List (ArgPlan Expr)
  | .nil => []
  | .cons e es => (match e.argValueOf? with
      | some v => .direct v
      | none => .evaluate e) :: es.argPlan

def planValues? {α : Type} : List (ArgPlan α) → Option (List Val)
  | [] => some []
  | .direct v :: ps => (planValues? ps).map (v :: ·)
  | .evaluate _ :: _ => none

/-- 全値の判定も、混在する場合と同じソース順の計画から得る。 -/
def Exprs.values? (args : Exprs) : Option (List Val) := planValues? args.argPlan

@[simp] theorem Exprs.values_nil : Exprs.values? .nil = some [] := rfl
@[simp] theorem Exprs.values_cons (e : Expr) (es : Exprs) :
    (Exprs.cons e es).values? = (do
      let v ← e.argValueOf?
      let vs ← es.values?
      pure (v :: vs)) := by
  cases h : e.argValueOf? <;> simp [Exprs.values?, Exprs.argPlan, planValues?, h, Option.map_eq_bind, Function.comp_def]

def Exprs.ofList (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

/-- 評価する式だけをソース順に取り出す。値の引数の義務は最後の ValsTel が検査する。 -/
def Exprs.evaluated (args : Exprs) : Exprs := Exprs.ofList (argEvals args.argPlan)

@[simp] theorem Exprs.evaluated_nil : Exprs.evaluated .nil = .nil := rfl
@[simp] theorem Exprs.evaluated_cons (e : Expr) (es : Exprs) :
    (Exprs.cons e es).evaluated = match e.argValueOf? with
      | some _ => es.evaluated
      | none => .cons e es.evaluated := by
  cases h : e.argValueOf? <;> simp [Exprs.evaluated, Exprs.argPlan, argEvals, h, Exprs.ofList]

/-- 全式の脱糖列と同じ長さの計画を重ねる。通常の脱糖では下の長さの等式で対応を証明する。 -/
def Exprs.compilePlan (args : Exprs) (ms : List Comp) : List ArgPlan :=
  args.argPlan.zipWith (fun plan m => match plan with
    | .direct v => .direct v
    | .evaluate _ => .evaluate m) ms

@[simp] theorem Exprs.argPlan_length (args : Exprs) : args.argPlan.length = args.length := by
  cases args with
  | nil => rfl
  | cons e es => simp [Exprs.argPlan, Exprs.length, Exprs.argPlan_length es]
termination_by structural args

/-- 計算の中身を置き換えても、値の参照位置と評価する個数は同じである。 -/
theorem Exprs.compilePlan_values (args : Exprs) (ms : List Comp) (h : ms.length = args.length) (k : Nat) :
    argValues k (args.compilePlan ms) = argValues k args.argPlan ∧
    (argEvals (args.compilePlan ms)).length = (argEvals args.argPlan).length := by
  cases args with
  | nil => cases ms <;> simp_all [Exprs.length, Exprs.compilePlan, Exprs.argPlan, argValues, argEvals]
  | cons e es =>
    cases ms with
    | nil => simp [Exprs.length] at h
    | cons m ms =>
      have ht : ms.length = es.length := by simpa [Exprs.length] using h
      obtain ⟨hv, hn⟩ := Exprs.compilePlan_values es ms ht k
      cases he : e.argValueOf? <;>
        simp_all [Exprs.compilePlan, Exprs.argPlan, argValues, argEvals, List.zipWith]

termination_by structural args

/-- 直接の頭の全値の分岐。頭と実引数を元の文脈で保つ。 -/
def callValues? (f : Expr) (args : Exprs) : Option (List Val) :=
  match directCallee f with
  | some _ => args.values?
  | _ => none

theorem callValues_eq_some {f args vs} (h : callValues? f args = some vs) :
    ∃ h, directCallee f = some h ∧ args.values? = some vs := by
  unfold callValues? at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- 空の側の concat を省く。両側が非空なら最初の結果だけを束縛する。 -/
def spreadFinish (h : CallHead) (before : List Val) (s : Val) (after : List Val) : Comp :=
  match before, after with
  | [], [] => .ret s
  | [], _ => h.apply [s, .list after]
  | _, [] => h.apply [.list before, s]
  | _, _ => .letIn (h.apply [.list before, s])
      ((h.rename (· + 1)).apply [.var 0, .list (Val.renameList (· + 1) after)])

def spreadValues (h : CallHead) (n : Nat) (vs : List Val) : Comp :=
  match vs.drop n with
  | s :: after => spreadFinish h (vs.take n) s after
  | [] => .ret (.const .unit)

/-- 左から連結し、最後の連結だけを末尾の計算にする。0・1 部分では呼ばない。 -/
def joinStringFrom (op : OpPrim) (depth : Nat) (left : Val) : List Val → Comp
  | [] => .ret left
  | right :: rest => match op (.binary .add) (.base .string) with
      | none => .ret (.const .unit)
      | some (b, ts) => match rest with
          | [] => .app (.prim b ts [] []) [left, right.rename (· + depth)]
          | _ :: _ => .letIn (.app (.prim b ts [] []) [left, right.rename (· + depth)])
              (joinStringFrom op (depth + 1) (.var 0) rest)

def joinStringParts (op : OpPrim) : List Val → Comp
  | [] => .ret (.const (.string ""))
  | v :: rest => joinStringFrom op 0 v rest

/-- 式の評価は sequence で完了済み。変換を断片の順に束縛し、その後で連結する。
新しい変換結果の下へ、残る式の値・呼ぶ値・既に集めた部分を一つずらす。 -/
def interpolate (op : OpPrim) : List InterpPart → List Val → List CallHead → List Val → Comp
  | [], _, _, acc => joinStringParts op acc
  | .text s :: ps, vs, hs, acc =>
      interpolate op ps vs hs (if s = "" then acc else acc ++ [.const (.string s)])
  | .stringExpr :: ps, v :: vs, hs, acc => interpolate op ps vs hs (acc ++ [v])
  | .converted _ :: ps, v :: vs, h :: hs, acc => .letIn (h.apply [v])
      (interpolate op ps (Val.renameList (· + 1) vs) (hs.map (CallHead.rename (· + 1)))
        (Val.renameList (· + 1) acc ++ [.var 0]))
  | .formatted _ s :: ps, v :: vs, h :: hs, acc => .letIn (h.apply (v :: s.arguments))
      (interpolate op ps (Val.renameList (· + 1) vs) (hs.map (CallHead.rename (· + 1)))
        (Val.renameList (· + 1) acc ++ [.var 0]))
  | _, _, _, _ => .ret (.const .unit)

/-- 呼び出しの共通の組み立て。callee は元の環境で脱糖済みである。
shift は元の自由変数の移動量、inserted はすでに評価した挿入引数である。
positions は ms のソース順に対応する契約位置であり、全 let の後で参照だけを並べる。
ms は挿入引数を束縛する前の環境で計算し、穴の引数だけはラムダ引数の下で計算する。 -/
def callComp (shift : Nat) (inserted : List Val) (f : Expr) (callee : Comp)
    (positions : List Nat) (ms : List Comp) : Comp :=
  let ordered := fun vs => recordFields (inserted.length + ms.length)
    ((List.range inserted.length) ++ positions) vs (.const .unit)
  match directCallee f with
  | some h => letChain inserted.length ms
      ((h.rename (· + (shift + ms.length))).apply
        (ordered (Val.renameList (· + ms.length) inserted ++ boundVars ms.length)))
  | none => .letIn (callee.rename (· + shift))
      (letChain (inserted.length + 1) ms
        (.app (.var ms.length)
          (ordered (Val.renameList (· + (ms.length + 1)) inserted ++ boundVars ms.length))))

/-- 穴の列は引数を直接参照する。callee の評価は固定式より先に一度だけ行う。 -/
def callArgs (shift : Nat) (f : Expr) (callee : Comp) (positions : List Nat)
    (plans : List ArgPlan) : Comp :=
  let ordered := fun vs => recordFields positions.length positions vs (.const .unit)
  match directCallee f with
  | some h => sequenceArgs 0 plans (fun vs =>
      (h.rename (· + (shift + (argEvals plans).length))).apply (ordered vs))
  | none => .letIn (callee.rename (· + shift))
      (sequenceArgs 1 plans (fun vs => .app (.var (argEvals plans).length) (ordered vs)))

/-- 通常の直接呼出しは値を保持し、非値の式だけをソース順に束縛する。 -/
def desugarCall (f : Expr) (callee : Comp) (positions : List Nat) (args : Exprs) (ms : List Comp) : Comp :=
  match callValues? f args with
  | some vs => callArgs 0 f callee positions (vs.map ArgPlan.direct)
  | none => match directCallee f with
      | some _ => callArgs 0 f callee positions (args.compilePlan ms)
      | none => callComp 0 [] f callee positions ms

@[simp] theorem desugarCall_legacy {f callee positions args ms}
    (h : directCallee f = none) :
    desugarCall f callee positions args ms = callComp 0 [] f callee positions ms := by
  simp only [desugarCall, callValues?, h]

@[simp] theorem callValues_indirect {f args} (h : directCallee f = none) : callValues? f args = none := by
  simp only [callValues?, h]

private theorem argEvals_direct {α : Type} (vs : List Val) : argEvals (α := α) (vs.map ArgPlan.direct) = [] := by
  induction vs <;> simp_all [argEvals]

private theorem argValues_direct {α : Type} (vs : List Val) : argValues (α := α) 0 (vs.map ArgPlan.direct) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change v.rename id :: argValues 0 (vs.map ArgPlan.direct) = v :: vs
    rw [Val.rename_identity, ih]

theorem desugarCall_head_values {f callee positions args ms vs h}
    (hd : directCallee f = some h) (hv : callValues? f args = some vs) :
    desugarCall f callee positions args ms =
      (h.rename id).apply (recordFields positions.length positions vs (.const .unit)) := by
  simp only [desugarCall, hv, callArgs, hd, sequenceArgs, argEvals_direct,
    List.length_nil, Nat.add_zero, letChain, argValues_direct]
  rfl

theorem desugarCall_values {f callee positions args ms vs func dicts}
    (hd : directCallee f = some (.app func dicts)) (hv : callValues? f args = some vs) :
    desugarCall f callee positions args ms =
      .app func (dicts ++ recordFields positions.length positions vs (.const .unit)) := by
  simp only [desugarCall, hv, callArgs, hd, sequenceArgs, argEvals_direct,
    List.length_nil, Nat.add_zero, letChain, argValues_direct, CallHead.rename, CallHead.apply]
  change Comp.app (func.rename id) (Val.renameList id dicts ++ _) = _
  rw [Val.rename_identity, Val.renameList_identity]

/-- 穴のない内部の判定の呼出し。値の引数を新しく束縛せず、同じ文脈で渡す。 -/
def directValueCall? : Expr → HoleArgs → Option Comp
  | .primName name ts es xs, .expr none 0 target .nil
  | .primName name ts es xs, .expr none 0 target (.expr none 1 _ .nil) =>
      target.valueOf?.map (fun v => .app (.prim name ts es xs) [v])
  | _, _ => none

/-- パターンの束縛数だけ書いた値をずらし、残すフィールドの番号を右から数える。 -/
def recordUpdateValues (c : ConName) (n : Nat) (positions : List Nat) (vs : List Val) : List Val :=
  let b := (recordUpdatePattern c n positions).binders
  (List.range n).map fun i => match fieldAt i positions vs with
    | some v => v.rename (· + b)
    | none => .var (((List.range n).drop (i + 1)).filter (fun j => j ∉ positions)).length

/-- 単一のパターンを、恒等の束縛対応とガードなしの分岐にする。 -/
def mkArm (pat : Pat) (body : Comp) : Arm :=
  .mk [⟨pat, List.range pat.binders⟩] none body

/-- 原因は失敗側の環境、説明は元の環境で脱糖済みである。説明の束縛の下へ原因を
移すことで、説明・表示・既存の exit の順を保つ。報告の情報はコアの外で扱うが、
説明と原因の計算は省かない（設計書 01-12「Model of `die`」）。 -/
def dieFailure (t : Ty) (exit : PrimName) (depth : Nat) (cause : Comp)
    (message : Option Comp) : Comp :=
  let finish := fun k => Comp.app (.prim exit [t.shiftV k 0] [] []) [.const (.integer ⟨1, by decide⟩)]
  match message with
  | none => .letIn cause (finish (depth + 1))
  | some msg => .letIn (msg.rename (· + depth))
      (.letIn (cause.rename (· + 1)) (finish (depth + 2)))

noncomputable section

/-- 引数の型が先行する引数の束縛を参照しないことを検査する。 -/
def paramsIndependent : List Ty → Nat → Bool
  | [], _ => true
  | a :: ps, k => a.renameFixed (shiftImage k) && paramsIndependent ps (k + 1)

/-- 先行する引数を参照しない型の列を、ラムダの外側の文脈へ戻す。 -/
def outerParams : List Ty → Nat → List Ty
  | [], _ => []
  | a :: ps, k => a.renameValues (unshiftValue k 0) :: outerParams ps (k + 1)

@[simp] theorem outerParams_length (ps : List Ty) (k : Nat) : (outerParams ps k).length = ps.length := by
  induction ps generalizing k with
  | nil => rfl
  | cons a ps ih => simp [outerParams, ih]

/-- 引数の型・結果の型・潜在効果がラムダの外側だけを参照することを検査する。 -/
def lambdaIndependent (ps : List Ty) (r : Ty) (e : Eff) : Bool :=
  paramsIndependent ps 0 && (r.renameFixed (shiftImage ps.length) && Eff.renameFixed (shiftImage ps.length) e)

def lambdaTy (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) : Ty :=
  if lambdaIndependent ps r e then
    .fn ns (outerParams ps 0) (r.renameValues (unshiftValue ps.length 0)) (e.renameValues (unshiftValue ps.length 0))
  else .dependentFn (signatureTel ns ps r e)

/-- 辞書付きの名前を値として使うときのラムダ（01-12「Type classes」）。仮引数の列 ps は依存列であり、先行する引数を
参照しない列は外側の文脈へ戻した引数の型の非依存のラムダ、参照する列は結果の型 r と潜在効果 e を全ての引数の下で
読む依存するラムダにする。部分適用の `holeLam` と違い、結果の型が引数を参照するだけでは依存するラムダにしない。 -/
def dictLam (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) (body : Comp) : Val :=
  if paramsIndependent ps 0 then .lam ns (outerParams ps 0) body
  else .dependentLam (signatureTel ns ps r e) body

/-- 辞書付きの名前（関数・メソッド・操作）の値化の契約名・仮引数の列・結果の型・潜在効果。 -/
def dictValueSig : Expr → Option (List String × List Ty × Ty × Eff)
  | .funDicts _ _ _ _ names ps r e _ | .methName _ _ _ _ _ names ps r e _ | .opDicts _ _ _ names ps r e _ =>
      some (names, ps, r, e)
  | _ => none

/-- 引数の型は先行する引数の下、結果の型と潜在効果は全引数の下で読む。 -/
def holeLam (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) (body : Comp) : Val :=
  if lambdaIndependent ps r e then .lam ns (outerParams ps 0) body
  else .dependentLam (signatureTel ns ps r e) body

mutual
  def desugarExpr (opPrim : OpPrim) (p : Position) : Expr → Comp
    -- 01-12「Names and literals」: 局所の束縛の名前 x | return x
    | .local i => .ret (.var i)
    | .builderOp op i args kind =>
        let ms := desugarExprs opPrim args
        sequence ms (fun vs => .builderOp (renameKind (· + ms.length) kind) op (.bound (i + ms.length)) vs)
    -- 01-12「Top-level constants」:
    -- 定数 `const k: A = e` の名前 `k` を、`⟦e⟧` に置き換える。
    -- `e` の中の定数の名前も同じく置き換える。
    | .constE _ body => desugarExpr opPrim .other body
    -- 同節: トップレベルの関数の名前 f | return f[T̄; Ē]
    | .funName f ts es rs => .ret (.fnRef f ts es rs)
    -- 01-12「Type classes」第 4 行: return λ(ȳ:Ā). f[T̄; Ē](Ū, ȳ)。
    -- 処理系は名前の変数なのでずらさない。de Bruijn の番号ではラムダ引数の下へ移すため、
    -- 値引数の個数だけずらす（意味は Rust dictionary_lambda と同じ）。
    -- 仮引数の列 ps は依存列として読む（i 番目の型は先行する i 個の仮引数の下）。先行する仮引数を参照しない列は、
    -- `outerParams` で外側の文脈へ戻した非依存のラムダ（E_FunDicts）、参照する列は結果の型と潜在効果を持つ依存する
    -- ラムダ（E_DictValueDep）にする（`dictLam`）。本体はどちらも同じである。
    | .funDicts f ts es ds names ps r e rs => .ret (dictLam names ps r e
        (.app (.fnRef f (shiftTs (outerParams ps 0).length ts) (shiftEs (outerParams ps 0).length es) rs)
          (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList ds) ++ boundVars (outerParams ps 0).length)))
    -- 同表第 2 行: return λ(ȳ:Ā). V.m[S̄; Ē](Ū, ȳ)。V と Ū の両方をずらす。
    | .methName d m ss es us names ps r e rs => .ret (dictLam names ps r e
        (.meth (d.toVal.rename (· + (outerParams ps 0).length)) m (shiftTs (outerParams ps 0).length ss) (shiftEs (outerParams ps 0).length es)
          (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList us) ++ boundVars (outerParams ps 0).length) rs))
    -- 同節: prelude の関数 M.g | return b[T̄; Ē]（Σ にあるものは関数の名前）
    | .primName b ts es rs => .ret (.prim b ts es rs)
    -- 01-12「Handlers」: 利用者の操作の名前 op を、呼ばずに値として使う | return op[T̄]
    | .opName o ts rs => .ret (.op o ts rs)
    -- 01-12「Formalized operation constraints and clause dictionaries」: 辞書を値の作成時に捕え、
    -- 公開の引数だけをラムダで受ける。操作の呼び出しは本体に残す。
    | .opDicts o ts ds names ps r e rs => .ret (dictLam names ps r e
        (.app (.op o (shiftTs (outerParams ps 0).length ts) rs)
          (Val.renameList (· + (outerParams ps 0).length) (DictEv.toValList ds) ++ boundVars (outerParams ps 0).length)))
    | .raise t e => .ret (.raise t e)
    | .handleFail e _ body clause =>
        .handle (desugarBlock opPrim .other body) [.fail e (desugarBlock opPrim .other clause)]
    -- 同節: 引数のない構成子 T.C、Option.None | return C[T̄]()
    | .nullCon c ts => .ret (.con c ts [])
    -- 同節: 引数を持つ構成子 T.C を値として使う
    -- | return λ(y1:A1,…,yn:An). return C[T̄](y1,…,yn)
    | .conValue c ts names ps => .ret (.lam names ps (.ret (.con c (shiftTs ps.length ts) (boundVars ps.length))))
    -- 同節: リテラル | return c（c はリテラルが表す値）
    -- 01-12「Basic types and collection types」: Decimal のリテラル（1.25m など）は return c に移す。
    | .literal l => .ret (.const l.toConst)
    -- 01-12「Names and literals」: 単項の - を整数リテラルに直接適用した式 -n | return c（c は −n）
    | .negInt n => .ret (.const (.integer n.negValue))
    -- 同節: 単項の - を Float リテラルに直接適用した式 -x | return c（c は −x）
    | .negFloat x => .ret (.const (.float64 (-x).toBits))
    -- 01-12「Basic types and collection types」: 単項の - を Decimal のリテラルに直接適用した式
    -- | return c（c は係数の符号を反転し、小数の桁数を保った値。負のゼロはない）。
    -- Rust unary と同じ。n は符号を反転する前の係数。
    | .negDecimal n scale => .ret (.const (.decimal (-n) scale))
    -- 01-12「Names and literals」: 正の大きさに負号を含め、演算子の呼び出しを作らない。
    | .negInteger8 n => .ret (.const (.integer8 (-Int.ofNat n)))
    | .negInteger16 n => .ret (.const (.integer16 (-Int.ofNat n)))
    | .negInteger32 n => .ret (.const (.integer32 (-Int.ofNat n)))
    -- binary32 の符号ビットだけを反転する。零の符号も保つ。
    | .negFloat32 bits => .ret (.const (.float32 (bits ^^^ 0x80000000)))
    -- 01-12「Names and literals」: () | return ()
    | .unit => .ret (.const .unit)
    -- 同節: (e) | ⟦e⟧
    | .paren e => desugarExpr opPrim p e
    | .block body => desugarBlock opPrim p body
    -- 01-12「Calls」: T.C(e1,…,en) | let x1 ⇐ ⟦e1⟧ in … let xn ⇐ ⟦en⟧ in return C[T̄](x1,…,xn)
    -- 01-12「Records」: R(g1:e1,…,gn:en) | let x1 ⇐ ⟦e1⟧ in … let xn ⇐ ⟦en⟧ in
    -- return C_R[T̄](y1,…,yn)（yi は宣言の i 番目を書いた位置の xj）。
    | .record c ts positions args => match args.fieldValues? with
        | some vs => .ret (.con c ts (recordFields positions.length positions vs (.const .unit)))
        | none => sequence (desugarExprs opPrim args)
            (fun vs => .ret (.con c (shiftTs args.length ts) (recordFields positions.length positions vs (.const .unit))))
    -- 01-12「Records」: R(..e,g1:e1,…,gk:ek) | let r ⇐ ⟦e⟧ in let x1 ⇐ ⟦e1⟧ in …
    -- let xk ⇐ ⟦ek⟧ in match r { C_R(q1,…,qn) ⇒ return C_R[T̄](y1,…,yn) }
    -- （qi は書き換えるなら _、そうでなければ zi。Rust record と同じ）。
    -- 全フィールドを更新する場合も match を作る。r の番号は書いた値の個数。
    | .recordUpdate c ts n positions base args =>
        .letIn (desugarExpr opPrim .other base)
          (letChain 1 (desugarExprs opPrim args)
            (.match (.var args.length) [mkArm (recordUpdatePattern c n positions)
              (.ret (.con c (shiftTs (args.length + 1 + (recordUpdatePattern c n positions).binders) ts)
                (recordUpdateValues c n positions (boundVars args.length))))]))
    | .conCall c ts args => match args.fieldValues? with
        | some vs => .ret (.con c ts vs)
        | none => sequence (desugarExprs opPrim args) (fun vs => .ret (.con c (shiftTs args.length ts) vs))
    -- 同節: e0(e1,…,en) | let y ⇐ ⟦e0⟧ in let x1 ⇐ ⟦e1⟧ in … let xn ⇐ ⟦en⟧ in y(x1,…,xn)
    -- 同表の直接の呼び出しは、値を保持して非値だけをソース順に束縛する。
    -- 元の値の同一性を依存する契約へ渡すためである。
    -- 01-12「Type classes」第 1・3 行のメソッド・辞書付き関数と、
    -- 01-12「Handlers」の操作も同じ計画を使い、頭は束縛しない。
    | .call f _ positions args => desugarCall f (desugarExpr opPrim .other f) positions args (desugarExprs opPrim args)
    -- 同節: パイプ e1 |> e2 | let t ⇐ ⟦e1⟧ in ⟦e'⟧
    -- e' は 01-02 の展開。表層を作らず、各形から直接コアへ移す。
    -- 同表の注記どおり、展開で差し込んだ t は let x ⇐ return t で束縛し直さない。
    | .pipe lhs rhs => .letIn (desugarExpr opPrim .other lhs) (match rhs with
        | .conCall c ts args =>
            let ms := desugarExprs opPrim args
            letChain 1 ms (.ret (.con c (shiftTs (ms.length + 1) ts) (.var ms.length :: boundVars ms.length)))
        | .call f _ positions args => callComp 1 [.var 0] f
            (desugarExpr opPrim .other f) positions (desugarExprs opPrim args)
        | .conValue c ts _ _ => .ret (.con c (shiftTs 1 ts) [.var 0])
        | other => callComp 1 [.var 0] other (desugarExpr opPrim .other other) [] [])
    -- 01-12「Desugaring from the surface language」の前段: プレースホルダをラムダに展開してから移す。
    -- 01-12「Lists, lambdas, conditionals, and match」のラムダの行: return λ(p̄). ⟦B⟧。
    -- 非穴の式と callee はラムダの本体で評価し、穴は引数の直接参照にする。
    | .partialCall f names args ret eff =>
        let fallback := .ret (holeLam (args.holeNames names) args.holeTypes ret eff
          (callArgs args.holeTypes.length f (desugarExpr opPrim .other f) args.positions
            (desugarHoleArgs opPrim args.holeTypes.length args)))
        if args.holeTypes = [] then (directValueCall? f args).getD fallback else fallback
    -- 同前段: T.C(a1,…,_,…,an) | return λ(p̄). ⟦T.C(a1,…,p,…,an)⟧
    | .partialCon c ts args => .ret (.lam (args.holeNames (positionalNames args.positions.length)) (outerParams args.holeTypes 0)
        (sequenceArgs 0 (desugarHoleArgs opPrim args.holeTypes.length args)
          (fun vs => .ret (.con c
            (shiftTs (args.holeTypes.length + (argEvals (desugarHoleArgs opPrim args.holeTypes.length args)).length) ts) vs))))
    -- 01-12「Operators」: e1 ⊕ e2 | let x ⇐ ⟦e1⟧ in let y ⇐ ⟦e2⟧ in ⊕_T(x,y)
    -- 02-06: =・<> は eq[T]・ne[T]、ほかは型ごとの項目で型引数なし。
    | .binary o t lhs rhs =>
        match opPrim (.binary o) t with
        | some (b, ts) => sequence [desugarExpr opPrim .other lhs, desugarExpr opPrim .other rhs]
            (fun vs => .app (.prim b (shiftTs 2 ts) [] []) vs)
        | none => .ret (.const .unit)
    -- 同節: -e（直接の整数・Float リテラルを除く） | let x ⇐ ⟦e⟧ in neg_T(x)
    | .neg t e =>
        match opPrim .neg t with
        | some (b, ts) => .letIn (desugarExpr opPrim .other e) (.app (.prim b (shiftTs 1 ts) [] []) [.var 0])
        | none => .ret (.const .unit)
    -- 同節: not e | let x ⇐ ⟦e⟧ in if x then return false else return true
    | .not e => .letIn (desugarExpr opPrim .other e)
        (.ite (.var 0) (.ret (.const (.boolean false))) (.ret (.const (.boolean true))))
    -- 同節: e1 and e2 | let x ⇐ ⟦e1⟧ in if x then ⟦e2⟧ else return false
    | .and lhs rhs => .letIn (desugarExpr opPrim .other lhs)
        (.ite (.var 0) ((desugarExpr opPrim p rhs).rename (· + 1)) (.ret (.const (.boolean false))))
    -- 同節: e1 or e2 | let x ⇐ ⟦e1⟧ in if x then return true else ⟦e2⟧
    | .or lhs rhs => .letIn (desugarExpr opPrim .other lhs)
        (.ite (.var 0) (.ret (.const (.boolean true))) ((desugarExpr opPrim p rhs).rename (· + 1)))
    -- 01-12「Lists, lambdas, conditionals, and match」: [e1,…,en] | let x1 ⇐ ⟦e1⟧ in … let xn ⇐ ⟦en⟧ in return [x1,…,xn]
    | .list _ es => sequence (desugarExprs opPrim es) (fun vs => .ret (.list vs))
    -- 01-12「List spread」: [e1,…,ek,..e,ek+1,…,en]（0 < k < n）
    -- | let x1 ⇐ ⟦e1⟧ in … let xk ⇐ ⟦ek⟧ in let s ⇐ ⟦e⟧ in
    --   let xk+1 ⇐ ⟦ek+1⟧ in … let xn ⇐ ⟦en⟧ in
    --   let y ⇐ concat_T([x1,…,xk],s) in concat_T(y,[xk+1,…,xn])。
    -- 同表: 展開が先頭 | … concat_T(s,[x1,…,xn])、展開が末尾 | … concat_T([x1,…,xn],s)、
    -- [..e] | let s ⇐ ⟦e⟧ in return s。空の側の concat_T は作らない（Rust list と同じ）。
    | .listSpread _ f before s after =>
        let ms := desugarExprs opPrim before ++ desugarExpr opPrim .other s :: desugarExprs opPrim after
        sequence ms (fun vs => match directCallee f with
          | some h => spreadValues (h.rename (· + ms.length)) before.length vs
          | none => .ret (.const .unit))
    -- 01-12「String interpolation」: "s0${e1}s1…${en}sn"
    -- | let x1 ⇐ ⟦e1⟧ in … let xn ⇐ ⟦en⟧ in、書式付きまたはString以外の式について書いた順に
    --   let yi ⇐ str_Ti(xi) in、部分 u1,…,um（空でない断片と式の値）を左から +_String で連結する。
    -- 同節: 最後の連結だけを束縛しない。m = 0 なら return ""、m = 1 なら return u1。
    | .interpolation parts es fs =>
        let ms := desugarExprs opPrim es
        sequence ms (fun vs => interpolate opPrim parts vs
          ((directHeads fs).map (CallHead.rename (· + ms.length))) [])
    -- 01-12「Lists, lambdas, conditionals, and match」: lambda(x1,…,xn) B end lambda | return λ(x1:A1,…,xn:An). ⟦B⟧
    | .lam names ps r e body => .ret (holeLam names ps r e (desugarBlock opPrim .tail body))
    -- 同節: if e then B1 else B2 end if | let x ⇐ ⟦e⟧ in if x then ⟦B1⟧ else ⟦B2⟧
    | .ite c yes no => .letIn (desugarExpr opPrim .other c)
        (.ite (.var 0) ((desugarBlock opPrim p yes).rename (· + 1))
          ((desugarBlock opPrim p no).rename (· + 1)))
    -- 同節: if e then B1 else if … | else if 以下を、閉じた一つの if として B2 に置く
    | .elseIf c yes no => .letIn (desugarExpr opPrim .other c)
        (.ite (.var 0) ((desugarBlock opPrim p yes).rename (· + 1))
          ((desugarExpr opPrim p no).rename (· + 1)))
    -- 同節: if e then B1 end if（else なし） | let x ⇐ ⟦e⟧ in if x then ⟦B1⟧ else return ()
    | .ifOnly c yes => .letIn (desugarExpr opPrim .other c)
        (.ite (.var 0) ((desugarBlock opPrim p yes).rename (· + 1)) (.ret (.const .unit)))
    -- 同節: match e with case p1 -> B1 … case pn -> Bn end match
    -- | let x ⇐ ⟦e⟧ in match x { p1' ⇒ ⟦B1⟧ | … | pn' ⇒ ⟦Bn⟧ }
    | .matchE _ e arms => .letIn (desugarExpr opPrim .other e)
        (.match (.var 0) (desugarArms opPrim p arms))
    -- 01-12「`return`」: return e（末尾位置にあるもの） | ⟦e⟧
    -- 同節: return e（末尾位置にないもの） | let x ⇐ ⟦e⟧ in escape x
    | .returnE _ e => match p with
        | .tail => desugarExpr opPrim .tail e
        | .other => .letIn (desugarExpr opPrim .other e) (.escape (.var 0))
    -- 01-12「Function boundaries and `escape`: mid-body `return` and `try`」:
    -- try e（e が Result[T, E]、関数の戻り値の型が Result[U, E]）
    -- | let x ⇐ ⟦e⟧ in match x { Ok(y) ⇒ return y | Error(z) ⇒ escape Error[U, E](z) }
    | .tryResult ts ok err e => .letIn (desugarExpr opPrim .other e)
        (.match (.var 0) [mkArm (.con ok [.var]) (.ret (.var 0)),
          mkArm (.con err [.var]) (.escape (.con err (shiftTs 2 ts) [.var 0]))])
    -- 同節: try e（e が Option[T]、関数の戻り値の型が Option[U]）
    -- | let x ⇐ ⟦e⟧ in match x { Some(y) ⇒ return y | None ⇒ escape None[U]() }
    | .tryOption ts someCon noneCon e => .letIn (desugarExpr opPrim .other e)
        (.match (.var 0) [mkArm (.con someCon [.var]) (.ret (.var 0)),
          mkArm (.con noneCon []) (.escape (.con noneCon (shiftTs 1 ts) []))])
    -- 01-12「Model of `die`」: 入力は一度だけ。失敗側には入力の let と失敗値の
    -- パターンの二つの束縛があり、説明と辞書はその外側のスコープから移す。
    | .tryResultDie t ok err dict showMethod exit e message =>
        let cause := Comp.meth (dict.toVal.rename (· + 2)) showMethod [] [] [.var 0]
        let msg := match message with
          | none => none
          | some m => some (desugarExpr opPrim .other m)
        .letIn (desugarExpr opPrim .other e)
          (.match (.var 0) [mkArm (.con ok [.var]) (.ret (.var 0)),
            mkArm (.con err [.var]) (dieFailure t exit 2 cause msg)])
    -- None は変数を束縛しないため、説明の自由変数は一つだけ移す。
    | .tryOptionDie t someCon noneCon exit e message =>
        let cause := Comp.ret (.const (.string "expected a value, got Option.None"))
        let msg := match message with
          | none => none
          | some m => some (desugarExpr opPrim .other m)
        .letIn (desugarExpr opPrim .other e)
          (.match (.var 0) [mkArm (.con someCon [.var]) (.ret (.var 0)),
            mkArm (.con noneCon []) (dieFailure t exit 1 cause msg)])
    -- 01-12「Release frames and runtime-error continuations: `with`」:
    -- with x1 = e1, …, xn = en do B end with
    -- | let x1 ⇐ ⟦e1⟧ in use x1 in (let x2 ⇐ ⟦e2⟧ in use x2 in …
    --   (let xn ⇐ ⟦en⟧ in use xn in ⟦B⟧) …)（B は末尾位置にないものとして移す）
    -- 単一束縛の入れ子でこの並びを表す。body は既にその束縛の下にあり、rename は不要。
    | .withE _ e body => .letIn (desugarExpr opPrim .other e)
        (.use (.var 0) (desugarBlock opPrim .other body))
    -- 01-12「Store: mutable cells and explicit laziness」:
    -- lazy B end lazy | lazy ⟦B⟧（B は文の並びで、末尾位置にないものとして移す）
    | .lazyE body => .lazyC (desugarBlock opPrim .other body)
    -- 01-12「Handlers」: handle B with case op1(x̄1) -> N1 … case opn(x̄n) -> Nn end handle
    -- | handle ⟦B⟧ with { op1'(x̄1) k1 ⇒ ⟦N1⟧ | … | opn'(x̄n) kn ⇒ ⟦Nn⟧ }
    -- ki は新しい変数。opi' は利用者の操作なら op、組み込みの操作なら組み込みの関数 b。
    -- 節の引数の `_` は新しい変数にする。B と Ni は非末尾位置であり、R は退避しない。
    | .handleE body cs => .handle (desugarBlock opPrim .other body) (desugarClauses opPrim cs)
    -- 同節: 節の中の resume(v) | let x ⇐ ⟦v⟧ in resume k x
    -- 新しい let の下で継続の番号を一つずらす。原子的な値でも let を作る。
    | .resume k e => .letIn (desugarExpr opPrim .other e) (.resume (.var (k + 1)) (.var 0))
    -- 01-12「Core calculus formalization with refinements」: 外部関数の名前を値として使う | return f[T̄]
    | .externalName f ts => .ret (.externalRef f ts)

  /-- 引数とリストの要素は、すべて非末尾位置で左から脱糖する。 -/
  def desugarExprs (opPrim : OpPrim) : Exprs → List Comp
    | .nil => []
    | .cons e es => desugarExpr opPrim .other e :: desugarExprs opPrim es

  /-- n 個のラムダ引数の下での計算列。穴の番号は右に残る穴の個数である。
  固定式だけを計算とし、穴の値は直接参照として保持する。 -/
  def desugarHoleArgs (opPrim : OpPrim) (n : Nat) : HoleArgs → List ArgPlan
    | .nil => []
    | .expr _ _ e rest => .evaluate ((desugarExpr opPrim .other e).rename (· + n)) ::
        desugarHoleArgs opPrim n rest
    | .hole _ _ _ rest => .direct (.var rest.holeTypes.length) :: desugarHoleArgs opPrim n rest

  /-- 選択肢・ガード・本体を一つの Arm に移す。ガードと本体は、照合する値の束縛（番号は選択肢の束縛の次）の下で
  書いてあるので移さない。ガードは常に非末尾位置で脱糖する。 -/
  def desugarArms (opPrim : OpPrim) (p : Position) : Arms → List Arm
    | .nil => []
    | .cons alts none body rest =>
        .mk (Alternative.toCoreList alts) none (desugarBlock opPrim p body) :: desugarArms opPrim p rest
    | .cons alts (some guard) body rest =>
        .mk (Alternative.toCoreList alts) (some (desugarExpr opPrim .other guard)) (desugarBlock opPrim p body) ::
          desugarArms opPrim p rest

  /-- 01-12「Handlers」の opi'(x̄i) ki ⇒ ⟦Ni⟧。型注釈と変数番号は入力で確定済み。 -/
  def desugarClauses (opPrim : OpPrim) : Clauses → List Clause
    | .nil => []
    | .cons o n ntys body rest ndicts nranges =>
        .mk o (ndicts + n) ntys (desugarBlock opPrim .other body) nranges :: desugarClauses opPrim rest

  def desugarBlock (opPrim : OpPrim) (p : Position) : Block → Comp
    | .builderBind k rest => .builderLet k (desugarBlock opPrim p rest)
    -- 01-12「Blocks」: { } | return ()
    | .empty => .ret (.const .unit)
    -- 同節: { e }（最後の文が式） | ⟦e⟧
    | .last e => desugarExpr opPrim p e
    -- 同節: { bind x <- e }（最後の文が束縛の文） | let x ⇐ ⟦e⟧ in return ()（shadow も同じ）
    | .lastBind _ _ e => .letIn (desugarExpr opPrim .other e) (.ret (.const .unit))
    -- 同節: { bind _ <- e } | let z ⇐ ⟦e⟧ in return ()（最後の束縛の行の _ の場合）
    | .lastDiscard e => .letIn (desugarExpr opPrim .other e) (.ret (.const .unit))
    -- 同節: { bind p <- e }（変数と _ 以外の必ず照合するパターン）
    -- | let z ⇐ ⟦e⟧ in match z { p' ⇒ return () }（shadow も同じ）
    | .lastPat _ pat _ e => .letIn (desugarExpr opPrim .other e)
        (.match (.var 0) [mkArm pat.toCore (.ret (.const .unit))])
    -- 同節: { bind x <- e; s̄ }（型注釈も同じ） | let x ⇐ ⟦e⟧ in ⟦{s̄}⟧（shadow も同じ）
    | .bind _ _ e rest => .letIn (desugarExpr opPrim .other e) (desugarBlock opPrim p rest)
    -- 同節: { bind p <- e; s̄ }（変数と _ 以外の必ず照合するパターン）
    -- | let z ⇐ ⟦e⟧ in match z { p' ⇒ ⟦{s̄}⟧ }（shadow も同じ）
    | .bindPat _ pat _ e rest => .letIn (desugarExpr opPrim .other e)
        (.match (.var 0) [mkArm pat.toCore
          ((desugarBlock opPrim p rest).rename (upRen pat.toCore.binders (· + 1)))])
    -- 同節: { bind _ <- e; s̄ } | let z ⇐ ⟦e⟧ in ⟦{s̄}⟧
    | .discard e rest => .letIn (desugarExpr opPrim .other e)
        ((desugarBlock opPrim p rest).rename (· + 1))
    -- 同節: { e; s̄ }（式文） | let z ⇐ ⟦e⟧ in ⟦{s̄}⟧
    | .seq e rest => .letIn (desugarExpr opPrim .other e)
        ((desugarBlock opPrim p rest).rename (· + 1))
end

-- 01-12「Top-level functions」: function f[ᾱ,effect ρ̄](x̄:Ā)→B uses ε B0
-- | fn f[ᾱ;ρ̄](x̄:Ā):B ! ε = ⟦B0⟧。型パラメータの制約はそのまま写す。
def desugarDef (opPrim : OpPrim) (d : Def) : Refinement.Def :=
  -- 01-12「Type classes」: 制約ごとの Dict[Cl, α] の引数を値の引数の前に持つ。
  { tparams := d.tparams, neffs := d.neffs, rkinds := d.rangeParams, names := d.coreNames, params := d.coreParams, ret := d.ret, eff := d.eff,
    body := desugarBlock opPrim .tail d.body }

-- 01-12「Type classes」D-Impl: 上位の辞書 Ui は値、メソッド Mj は末尾位置で移す。
-- Rust definition も Position::Tail。型引数と環境は Release の γ̄, β̄ / d̄, x̄ の並び。
def desugarImpl (opPrim : OpPrim) (id : ImplDecl) : Refinement.ImplDecl :=
  { tparams := id.tparams, dictParams := id.dictParams, cls := id.cls, target := id.target,
    rparams := id.rparams,
    supers := fun s => (id.supers s).map DictEv.toVal,
    methods := fun m => (id.methods m).map (desugarBlock opPrim .tail) }

-- 01-12「Records」: R.fi | Σ の fn R.fi[ᾱ;](r:R[ᾱ]):Ai ! {} =
-- match r { C_R(q1,…,qn) ⇒ return z }（qi は変数 z、そのほかは _。Rust getters と同じ）。
def accessorDef (c : ConName) (cd : ConDecl) (k : Nat) (cs : List ConName := []) : Refinement.Def :=
  let d := accessorDecl c cd k cs
  { tparams := d.tparams, neffs := d.neffs, rkinds := [], names := d.names, params := d.params, ret := d.ret, eff := d.eff,
    body := .match (.var 0) [mkArm (accessorPattern c cd.args.length k) (.ret (.var 0))] }

-- 07-04「Scope of the formalization with refinements」: isC[ᾱ;](value:D[ᾱ]):Boolean{…} ! {} =
-- match value { C(_,…,_) ⇒ return true | _ ⇒ return false }。
def testerDef (c : ConName) (cd : ConDecl) : Refinement.Def :=
  let d := testerDecl c cd
  { tparams := d.tparams, neffs := d.neffs, rkinds := [], names := d.names, params := d.params, ret := d.ret, eff := d.eff,
    body := .match (.var 0) [mkArm (.con c (List.replicate cd.args.length .wild)) (.ret (.const (.boolean true))),
      mkArm .wild (.ret (.const (.boolean false)))] }

def desugarProgram (opPrim : OpPrim) (p : Program) : Refinement.Program :=
  { defs := p.lookupFun (desugarDef opPrim) (@accessorDef) testerDef, cons := p.cons,
    ops := p.ops, effects := p.effects, classes := p.classes,
    impls := fun i => (p.impls i).map (desugarImpl opPrim),
    externals := p.externals, dataInfo := p.dataInfo, logic := p.logic }

/-- 観測できる値は、新しい束縛を挿入せず同じ文脈の内部の判定へ渡す。 -/
theorem desugar_predicateCall {op : OpPrim} {p : Position} {name ts es xs target v b ε}
    (hv : target.valueOf? = some v) :
    desugarExpr op p (.partialCall (.primName name ts es xs) [] (.expr none 0 target .nil) b ε) =
      .app (.prim name ts es xs) [v] := by
  simp [desugarExpr, HoleArgs.holeTypes, directValueCall?, hv]

/-- 元の欄の式は検査用の情報として保持し、受け手の値だけを内部の行へ一度渡す。 -/
theorem desugar_predicateProject {op : OpPrim} {p : Position} {name ts es xs root v source b ε}
    (hv : root.valueOf? = some v) :
    desugarExpr op p (.partialCall (.primName name ts es xs) []
      (.expr none 0 root (.expr none 1 source .nil)) b ε) = .app (.prim name ts es xs) [v] := by
  simp [desugarExpr, HoleArgs.holeTypes, directValueCall?, hv]

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface.MixedCallPlan

/-- 評価列は元の引数の順の部分列であり、式の複製や並べ替えを含まない。 -/
theorem evaluations (args : Exprs) (op : OpPrim) :
    argEvals (args.compilePlan (desugarExprs op args)) = desugarExprs op args.evaluated := by
  cases args with
  | nil => rfl
  | cons e es =>
    have ih := evaluations es op
    cases he : e.argValueOf? <;>
      simp_all [Exprs.compilePlan, Exprs.argPlan, desugarExprs, argEvals, List.zipWith]
termination_by structural args

theorem source_length (es : Exprs) : es.evaluated.length = (argEvals es.argPlan).length := by
  cases es with
  | nil => rfl
  | cons e es =>
    have ih := source_length es
    cases he : e.argValueOf? <;> simp_all [Exprs.argPlan, argEvals, Exprs.length]
termination_by structural es

theorem compiled_length (es : Exprs) (op : OpPrim) : (desugarExprs op es).length = es.length := by
  cases es with
  | nil => rfl
  | cons e es => simp [desugarExprs, Exprs.length, compiled_length es op]
termination_by structural es

/-- 同じソース順の計画を最後まで用い、非値の計算だけを一度束縛する。 -/
theorem desugar {f callee positions args op h k}
    (hd : directCallee f = some h) (hv : callValues? f args = none)
    (hk : args.evaluated.length = k) :
    desugarCall f callee positions args (desugarExprs op args) =
      letChain 0 (desugarExprs op args.evaluated)
        ((h.rename (· + k)).apply
          (recordFields positions.length positions (argValues k args.argPlan) (.const .unit))) := by
  obtain ⟨hvals, hcount⟩ := args.compilePlan_values (desugarExprs op args) (compiled_length args op) k
  have hn : (argEvals (args.compilePlan (desugarExprs op args))).length = k :=
    hcount.trans ((source_length args).symm.trans hk)
  simp only [desugarCall, hv, hd, callArgs, sequenceArgs, hn, Nat.zero_add, evaluations, compiled_length, hk, hvals]

end MixedCallPlan
