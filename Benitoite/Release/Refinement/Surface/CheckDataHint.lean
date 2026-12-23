import Benitoite.Release.Refinement.Surface.CheckFormationData

/-!
# 欄の観測から計算する名目型の案内

宣言の欄型に、必要な sort と受け手の名目型の条件を当てる。
消去された構成子の型引数は条件を満たす代表型から構成し、変数の実際の型引数は文脈から読む。
生成した候補を宣言の検査へ戻すため、案内を外部の入力から受け取らない。
-/
namespace Benitoite.Release.Refinement.Surface.CheckDataHint
open CheckFormation CheckCompare

private inductive Shape where
  | any
  | sort (value : «Sort»)
  | data (owner : DataName) (arguments : Option (List Shape))
  /-- 欄の項の変数の型。型引数をこの型の観測の型に縛る。 -/
  | exact (type : Ty)

/-- 同じ型引数に二つの変数の型が集まったとき、観測の部分型で上の側を選ぶ。葉の部分型は
`scoped o` が同じ名前の `opaque o` の下にあるもの（`observationLe`）だけである。選んだ型は
`dataCheck` が改めて照らすので、ここでの選び方は受理の正しさに関わらない。 -/
private def upperExact (a b : Ty) : Ty :=
  match a.core, b.core with
  | .scoped o _ _, .opaque p _ => if o = p then b else a
  | _, _ => a

mutual
  /-- `byShape` は、変数の型を形で照らす推定かを示す。真のときは、二つの変数の型が出会うと
  `upperExact` で上の側を選び、偽のときは左を選ぶ。 -/
  private def merge (byShape : Bool) : Shape → Shape → Option Shape
    | .any, b => some b
    | a, .any => some a
    | .exact a, .exact b => some (.exact (if byShape then upperExact a b else a))
    | .exact a, _ => some (.exact a)
    | _, .exact b => some (.exact b)
    | .sort a, .sort b => if a = b then some (.sort a) else none
    | .sort .data, b@(.data _ _) | b@(.data _ _), .sort .data => some b
    | .data d xs, .data e ys => if d = e then do
        let zs ← match xs, ys with
          | none, ys => some ys
          | xs, none => some xs
          | some xs, some ys => (mergeList byShape xs ys).map some
        pure (.data d zs)
      else none
    | _, _ => none
  termination_by structural a _ => a

  private def mergeList (byShape : Bool) : List Shape → List Shape → Option (List Shape)
    | [], [] => some []
    | x :: xs, y :: ys => do
        let z ← merge byShape x y
        let zs ← mergeList byShape xs ys
        pure (z :: zs)
    | _, _ => none
  termination_by structural xs _ => xs
end

private def assign (byShape : Bool) (state : List Shape) (i : Nat) (wanted : Shape) :
    Option (List Shape) := do
  let previous ← state[i]?
  let updated ← merge byShape previous wanted
  pure (state.set i updated)

mutual
  /-- 宣言の欄型 `a` と、欄の変数の型 `b` を形で照らし、`a` の型変数に `b` の対応する部分を入れる。
  名目・構成子・長さが合わない所は条件を足さずに進む（`some state`）。ほかの欄や型引数の条件を
  残し、本当に合わない項は `dataCheck` が断るためである。 -/
  private def constrainExact (a b : Ty) (state : List Shape) : Option (List Shape) :=
    match a, b.core with
    | .refined a _, _ => constrainExact a b state
    | .tvar i, _ | .tapp i _, _ => assign true state i (.exact b)
    | .data d as, .data e bs => if d = e then constrainExactList as bs state else some state
    | .external d as, .external e bs => if d = e then constrainExactList as bs state else some state
    | .list a, .list b | .set a, .set b | .reference a, .reference b | .lazy a, .lazy b =>
        constrainExact a b state
    | .dict c a, .dict d b => if c = d then constrainExact a b state else some state
    | .map ak av, .map bk bv => do
        let state ← constrainExact ak bk state
        constrainExact av bv state
    | .fn _ ps r e, .fn _ qs s f => do
        let state ← constrainExactList ps qs state
        let state ← constrainExact r s state
        constrainExactEff e f state
    | .cont a t e, .cont b u f => do
        let state ← constrainExact a b state
        let state ← constrainExact t u state
        constrainExactEff e f state
    | .dependentFn t, .dependentFn u => constrainExactTel t u state
    | _, _ => some state
  termination_by structural a

  private def constrainExactList : List Ty → List Ty → List Shape → Option (List Shape)
    | a :: as, b :: bs, state => do
        let state ← constrainExact a b state
        constrainExactList as bs state
    | _, _, state => some state
  termination_by structural as _ _ => as

  private def constrainExactEff : EffR → EffR → List Shape → Option (List Shape)
    | .mk _ fs, .mk _ gs, state => constrainExactList fs gs state
  termination_by structural e _ _ => e

  private def constrainExactTel : Tel → Tel → List Shape → Option (List Shape)
    | .done r e, .done s f, state => do
        let state ← constrainExact r s state
        constrainExactEff e f state
    | .param _ a t, .param _ b u, state => do
        let state ← constrainExact a b state
        constrainExactTel t u state
    | _, _, state => some state
  termination_by structural t _ _ => t
end

mutual
  /-- `byShape` が偽のときは、変数の型（`.exact`）から型引数の条件を読まない。 -/
  private def constrain (byShape : Bool) (a : Ty) (wanted : Shape) (state : List Shape) :
      Option (List Shape) :=
    match wanted, a with
    | .any, _ => some state
    | _, .refined a _ => constrain byShape a wanted state
    | _, .tvar i | _, .tapp i _ => assign byShape state i wanted
    | .sort sort, a => if a.HasSort sort then some state else none
    | .data d wants, .data e args =>
        if d = e then match wants with
          | none => some state
          | some wants => constrainList byShape args wants state
        else none
    | .exact b, a => if byShape then constrainExact a b state else some state
    | _, _ => none
  termination_by structural a

  private def constrainList (byShape : Bool) : List Ty → List Shape → List Shape → Option (List Shape)
    | [], [], state => some state
    | a :: as, wanted :: wants, state => do
        let state ← constrain byShape a wanted state
        constrainList byShape as wants state
    | _, _, _ => none
  termination_by structural as _ _ => as
end

private def sortType : «Sort» → Ty
  | .integer => .base .integer
  | .character => .base .character
  | .float64 => .base .float
  | .float32 => .base .float32
  | .decimal => .base .decimal
  | .boolean => .base .boolean
  | .unit => .base .unit
  | .string => .base .string
  | .list => .list (.base .unit)
  | .bytes => .bytes
  | .map => .map (.base .unit) (.base .unit)
  | .set => .set (.base .unit)
  | .data => .data "" []
  | .target kind => .scoped "" kind .top

private theorem sortType_support (s : List Atom) (sort : «Sort») : (sortType sort).Support (· ∈ s) := by
  cases sort <;> trivial

mutual
  private def fill (wanted : Shape) (fallback : Ty) : Ty :=
    match wanted with
    | .any => fallback.observationType
    | .sort sort =>
        if fallback.HasSort sort then fallback.observationType else
        match sort, fallback.observationType.core with
        | .target kind, .opaque name _ | .target kind, .scoped name _ _ => .scoped name kind .top
        | _, _ => sortType sort
    | .data d none => match fallback.observationType.core with
      | .data e _ => if d = e then fallback.observationType else .data d []
      | _ => .data d []
    | .data d (some wants) => match fallback.observationType.core with
      | .data e args => if d = e then .data d (fillList wants args) else .data d (fillList wants [])
      | _ => .data d (fillList wants [])
    | .exact b => b.observationType
  termination_by structural wanted

  private def fillList : List Shape → List Ty → List Ty
    | [], _ => []
    | wanted :: wants, [] => fill wanted (.base .unit) :: fillList wants []
    | wanted :: wants, a :: as => fill wanted a :: fillList wants as
  termination_by structural wants _ => wants
end

mutual
  private theorem fill_support (s : List Atom) (wanted : Shape) (fallback : Ty) :
      (fill wanted fallback).Support (· ∈ s) := by
    rw [fill.eq_def]
    cases wanted with
    | any => exact observationType_support s fallback
    | sort sort =>
        dsimp only
        split
        · exact observationType_support s fallback
        · split <;> first | trivial | exact sortType_support s _
    | data d wants =>
        cases wants with
        | none =>
            dsimp only
            split
            · split
              · exact observationType_support s fallback
              · trivial
            · trivial
        | some wants =>
            dsimp only
            split
            · split <;> exact fillList_support s wants _
            · exact fillList_support s wants _
    | exact b => exact observationType_support s b

  termination_by sizeOf wanted
  decreasing_by all_goals (simp_wf <;> omega)

  private theorem fillList_support (s : List Atom) (wants : List Shape) (fallback : List Ty) :
      Ty.SupportList (· ∈ s) (fillList wants fallback) := by
    rw [fillList.eq_def]
    cases wants with
    | nil => trivial
    | cons wanted wants => cases fallback with
      | nil => exact ⟨fill_support s wanted _, fillList_support s wants []⟩
      | cons a as => exact ⟨fill_support s wanted a, fillList_support s wants as⟩
  termination_by sizeOf wants
  decreasing_by all_goals (simp_wf <;> omega)
end

abbrev SupportedHint (s : List Atom) := {hint : DataHint // hint.Support s}

private theorem supportAll_vals (s : List Atom) :
    (hs : List (SupportedHint s)) → DataHint.SupportAll s (hs.map Subtype.val)
  | [] => trivial
  | h :: hs => ⟨h.property, supportAll_vals s hs⟩

mutual
  /-- 消した型引数を、型引数の形の条件に写す。 -/
  private def erasedShape : ErasedTy → Shape
    | .sort s => .sort s
    | .data d args => .data d (some (erasedShapes args))
    | .list _ => .sort .list
    | .map _ _ => .sort .map
    | .set _ => .sort .set
    | .tvar _ | .other => .any
  termination_by e => sizeOf e

  private def erasedShapes : ErasedTyList → List Shape
    | .nil => []
    | .cons e es => erasedShape e :: erasedShapes es
  termination_by es => sizeOf es
end


mutual
  /-- 型引数の条件 `shapes` を、宣言の欄型に代入した形。型変数でも data でもない所は sort だけを残す。 -/
  private def fieldShape (shapes : List Shape) : Ty → Shape
    | .refined a _ => fieldShape shapes a
    | .tvar i => shapes[i]?.getD .any
    | .data d as => .data d (some (fieldShapeList shapes as))
    | a => match a.sort? with
      | some s => .sort s
      | none => .any
  termination_by structural a => a

  private def fieldShapeList (shapes : List Shape) : List Ty → List Shape
    | [] => []
    | a :: as => fieldShape shapes a :: fieldShapeList shapes as
  termination_by structural as => as
end

mutual
  /-- 欄の項から読める、型引数への条件。変数は型そのもの、構成子の値は名目と（欄の項から読んだ）型引数、
  ほかは sort である。`byShape` が真のときは、欄の取り出しも、受け手の名目と型引数から欄の宣言の型を読む。 -/
  private def termShape (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool) : Term → Shape
    | .var i => match Γ[i]? with
      | some (some b) => .exact b
      | _ => .any
    | .dataValue c slots => match P.cons c with
      | some cd => .data cd.data (some (slotShapes q P Γ byShape slots cd.args (List.replicate cd.ntys .any)))
      | none => .any
    | t@(.app _ sig _) =>
        match sig.resultData with
        | some (d, ets) => .data d (some (erasedShapes ets))
        | none => match termSort? Γ t with
          | some s => .sort s
          | none => .any
    | t@(.field ref receiver) =>
        let bySort : Shape := match termSort? Γ t with
          | some s => .sort s
          | none => .any
        if byShape then
          match P.cons ref.constructor with
          | some cd => match cd.args[ref.position]? with
            | some a =>
              if cd.data = ref.owner then
                match termShape q P Γ byShape receiver with
                | .exact b => match (b.normWith q.atoms).core with
                  | .data d ts =>
                      if d = ref.owner ∧ ts.length = cd.ntys then .exact (substTy q ts [] a) else bySort
                  | _ => bySort
                | .data d (some shapes) =>
                    if d = ref.owner ∧ shapes.length = cd.ntys then fieldShape shapes a else bySort
                | _ => bySort
              else bySort
            | none => bySort
          | none => bySort
        else bySort
    | t => match termSort? Γ t with
      | some s => .sort s
      | none => .any
  termination_by structural t => t

  /-- 欄の項の条件を宣言の欄型に当て、型引数の条件に加える。合わない欄は加えない（検査が断る）。 -/
  private def slotShapes (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool) :
      List (Option Term) → List Ty → List Shape → List Shape
    | x :: xs, a :: as, state => slotShapes q P Γ byShape xs as (slotShape q P Γ byShape x a state)
    | _, _, state => state
  termination_by structural xs => xs

  private def slotShape (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool) :
      Option Term → Ty → List Shape → List Shape
    | some t, a, state => (constrain byShape a (termShape q P Γ byShape t) state).getD state
    | none, _, state => state
  termination_by structural x => x
end

private def finish (q : Input) (P : Refinement.Program) (Γ : Ctx) (t : Term)
    (owner : DataName) (wants : Option (List Shape)) (accept : SupportedHint q.atoms → Bool)
    (hint : SupportedHint q.atoms) : Option (SupportedHint q.atoms) := do
  let (d, args) ← dataCheck q P Γ t hint.val
  if d ≠ owner then none else
  if accept hint then some hint else
  match wants with
  | none => none
  | some wants =>
      let proposed := fillList wants args
      if rawTyEq q.atoms (.data d (observationTypes args)) (.data d (observationTypes proposed)) then none else
      let widened : SupportedHint q.atoms := ⟨.widen hint.val proposed, hint.property, fillList_support q.atoms wants _⟩
      match dataCheck q P Γ t widened.val with
      | none => none
      | some _ => if accept widened then some widened else none

mutual
  private def inferData (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool) (t : Term)
      (owner : DataName) (wants : Option (List Shape)) (accept : SupportedHint q.atoms → Bool) :
      Option (SupportedHint q.atoms) :=
    match t with
    | .var _ => finish q P Γ t owner wants accept ⟨.var, trivial⟩
    | .dataValue c slots => do
        let cd ← P.cons c
        if cd.data ≠ owner ∨ slots.length ≠ cd.args.length then none else
        let wants := wants.getD (List.replicate cd.ntys .any)
        let wants := slotShapes q P Γ byShape slots cd.args wants
        let args := fillList wants []
        let hints ← inferSlots q P Γ byShape args slots cd.args
        finish q P Γ t owner (some wants) accept
          ⟨.value args (hints.map Subtype.val), fillList_support q.atoms wants [], supportAll_vals _ hints⟩
    | .field ref receiver => do
        let cd ← P.cons ref.constructor
        let a ← cd.args[ref.position]?
        let requirements := constrain byShape a (.data owner wants) (List.replicate cd.ntys .any)
        let needs := requirements.getD (List.replicate cd.ntys .any)
        let acceptReceiver := fun (hint : SupportedHint q.atoms) =>
          let h : SupportedHint q.atoms := ⟨.field hint.val, hint.property⟩
          (finish q P Γ t owner wants accept h).isSome
        let receiverHint ← inferData q P Γ byShape receiver ref.owner (some needs) acceptReceiver
        finish q P Γ t owner wants accept ⟨.field receiverHint.val, receiverHint.property⟩
    | .app (.builtin .listAt) sig _ => do
        let (d, ets) ← sig.resultData
        if d ≠ owner then none else
        let shapes := erasedShapes ets
        let merged ← match wants with
          | none => some shapes
          | some wants => mergeList byShape wants shapes
        let args := fillList merged []
        let hint : SupportedHint q.atoms := ⟨.app args, fillList_support q.atoms merged []⟩
        finish q P Γ t owner wants accept hint
    | _ => none
  termination_by structural t

  /-- 構成子の値の欄ごとの案内。data の欄は、代入した欄型の名目と型引数で項の案内を求める。 -/
  private def inferSlots (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool) (args : List Ty) :
      List (Option Term) → List Ty → Option (List (SupportedHint q.atoms))
    | [], _ => some []
    | x :: xs, as => do
        let h ← inferSlot q P Γ byShape args x as.head?
        let hs ← inferSlots q P Γ byShape args xs as.tail
        pure (h :: hs)
  termination_by structural xs => xs

  private def inferSlot (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool) (args : List Ty) :
      Option Term → Option Ty → Option (SupportedHint q.atoms)
    | some t, some a =>
        let ft := substTy q args [] a
        match (ft.normWith q.atoms).core with
        | .data d us => inferData q P Γ byShape t d (some (us.map Shape.exact))
            (fun h => fitWith q P Γ t ft (dataCheck q P Γ t h.val))
        | _ => some ⟨.var, trivial⟩
    | _, _ => some ⟨.var, trivial⟩
  termination_by structural x => x
end

/-- 案内を独立に検査し、受け手と宣言した欄型から結果の sort を得る。 -/
def fieldValid (q : Input) (P : Refinement.Program) (Γ : Ctx) (receiver : Term)
    (ref : FieldRef) (hint : DataHint) : Bool :=
  match dataCheck q P Γ receiver hint, P.cons ref.constructor with
  | some (d, ts), some cd => match cd.args[ref.position]? with
    | some a => decide (d = ref.owner ∧ cd.data = ref.owner ∧ cd.ntys = ts.length) &&
        (wfTy q 0 cd.ntys 0 a && decide ((substTy q ts [] a).HasSort ref.result))
    | none => false
  | _, _ => false

private def fieldHintWith (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool)
    (receiver : Term) (ref : FieldRef) : Option (SupportedHint q.atoms) := do
  let cd ← P.cons ref.constructor
  let a ← cd.args[ref.position]?
  let wants ← constrain byShape a (.sort ref.result) (List.replicate cd.ntys .any)
  inferData q P Γ byShape receiver ref.owner (some wants) (fun hint => fieldValid q P Γ receiver ref hint.val)

/-- 宣言と受け手の項から、欄に必要な名目型の候補を生成する。変数の型を形で照らす推定を先に試し、
候補が無ければ、変数の型から条件を読まない推定に戻る。形で照らすと、型引数を部分型の下の側に決めて
欄の検査が断ることがある（共変の欄の入れ子で `scoped` と `opaque` が出会う形）。どちらの候補も
`dataCheck` が改めて照らすので、戻り道は受理の正しさに関わらない。 -/
def inferFieldHint (q : Input) (P : Refinement.Program) (Γ : Ctx) (receiver : Term)
    (ref : FieldRef) : Option (SupportedHint q.atoms) :=
  fieldHintWith q P Γ true receiver ref <|> fieldHintWith q P Γ false receiver ref

private def constructorHintWith (q : Input) (P : Refinement.Program) (Γ : Ctx) (byShape : Bool)
    (receiver : Term) (constructor : ConName) : Option (SupportedHint q.atoms) := do
  let cd ← P.cons constructor
  inferData q P Γ byShape receiver cd.data none (fun hint =>
    match dataCheck q P Γ receiver hint.val with
    | some (d, _) => decide (d = cd.data)
    | none => false)

/-- 構成子の判定は、同じ名目の受け手を構成する候補を計算する。戻り道は `inferFieldHint` と同じである。 -/
def inferConstructorHint (q : Input) (P : Refinement.Program) (Γ : Ctx) (receiver : Term)
    (constructor : ConName) : Option (SupportedHint q.atoms) :=
  constructorHintWith q P Γ true receiver constructor <|> constructorHintWith q P Γ false receiver constructor

end Benitoite.Release.Refinement.Surface.CheckDataHint
