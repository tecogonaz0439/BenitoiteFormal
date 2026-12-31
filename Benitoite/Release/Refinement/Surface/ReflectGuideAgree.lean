import Benitoite.Release.Refinement.Surface.ReflectCasesSafe

/-!
# 本体の写しが使う案内と、型付けの文脈の対応

本体の写し（`Program.reflectDefRow?`）は、案内（`Program.reflectGuideFor?`）を読む。この案内は、型付け
（`CheckTables.checkProgram`）が本体の再検査に使う案内と同じものであり、写しの環境の局所の列は、再検査の文脈と sort の位置が
対応する。ここでは、その対応の基本の場合を示す。

- 案内の取得: 閉じた本体の検査（`CheckDeclarations.bodyResult`）が成功すれば、同じ入力・文脈・位置・有限化で作った案内
  （`reflectClosedGuide`）があり、その案内で再検査が通る。依存列の束縛（`telBodyEnd`）と定義の検査（`checkDef`）、
  プログラムの検査（`checkProgram` の準備の後の入力・view・証明の上限・位置）の成功まで持ち上げる。範囲を持つ定義の経路は、
  本体の検査（`CheckOpenDeclarations.bodyResult`）の段だけを示す。
- 準備と本体: 準備（`CheckPreparation.prepare`）が恒等になる二つの場合（組込みの表が無効、又は内部行が空）と、そうでない
  場合の定義の本体の関係（元の本体か、同じ内部行で解決した本体）。
- 局所の対応: 型付けの文脈 `Γ` と写しの環境の局所の列の sort の位置の対応 `ReflectLocalsAgree`。引数の初期の環境と
  依存列の文脈、`.local i` の参照、局所を一つ積むこと（`bind`・`matchE`。検査器の `B_Bind`・`E_Match` の節点が使う文脈と
  同じ型を積む）、パターンの束縛を積むこと（`bindPat`・腕）を扱う。束縛の型の列の位置ごとの対応は、`_` と変数のパターン
  だけを示し、ほかのパターンでは仮定に置く（導いていない）。写しが外す案内の層（`reflectPeel`）は、式の検査の文脈を変えない。
- 引数の列: 通常の経路の `.translate` で実際に使う式と案内の組だけに条件を求める形（`Exprs.ReflectTranslatedBy`）で、
  式の列の写しの安全を示し、型の列の検査（`Types_cons`・`Each_cons`）に通った列では、その組が式の検査に通る組であることを
  示す。呼出しの停止の義務の実引数と経路の条件の安全も示す。
- 結果の位置: 写しの結果の全ての場合の値の型が、与えた sort の位置を持つこと（`ReflectSlotOut.AtSlot`）。`.local i`
  （局所の対応と `E_Local` の検査から）、写し自身が型を定める式（`constE`・`neg`・列・二項・`not`・`and`・`or`・空の
  ブロックと値を捨てる最後の文）、子の結果を並べる式（`ite`・`bind`・腕の列・`match`。子の結果の位置は、任意の案内・
  環境についての仮定に置く一般の条件であり、本体の相互再帰ではそのまま満たせない）を
  示す。包摂の層（`E_Sub`）では、固定の sort の位置が保たれる。呼出しと構成子の結果の位置（型の置換の像）は扱わない。
  結果の位置と結果の安全から、`bind`・`match` で積む環境の安全を得る。
-/

namespace Benitoite.Release.Refinement

/-- sort を持つ型の sort の位置は、その sort である（篩は外す。型変数は sort を持たない）。 -/
theorem Ty.reflectSlot_of_sort {s : «Sort»} : (a : Ty) → a.sort? = some s → a.reflectSlot = .fixed s
  | .tvar _, h => by cases h
  | .refined a _, h => Ty.reflectSlot_of_sort a h
  | .base _, h | .opaque _ _, h | .data _ _, h | .list _, h | .fn _ _ _ _, h | .reference _, h | .lazy _, h
  | .cont _ _ _, h | .map _ _, h | .set _, h | .bytes, h | .dict _ _, h | .tapp _ _, h | .ctor _, h
  | .dependentFn _, h | .external _ _, h | .scoped _ _ _, h | .pathBases, h | .scopePattern _, h => by
      show Ty.sortSlot _ = _
      simp only [Ty.sortSlot, h]

/-- sort の位置が固定の sort なら、型はその sort を持つ。 -/
theorem Ty.sort_of_reflectSlot {s : «Sort»} : (a : Ty) → a.reflectSlot = .fixed s → a.sort? = some s
  | .tvar _, h => by cases h
  | .refined a _, h => Ty.sort_of_reflectSlot a h
  | .base _, h | .opaque _ _, h | .data _ _, h | .list _, h | .fn _ _ _ _, h | .reference _, h | .lazy _, h
  | .cont _ _ _, h | .map _ _, h | .set _, h | .bytes, h | .dict _ _, h | .tapp _ _, h | .ctor _, h
  | .dependentFn _, h | .external _ _, h | .scoped _ _ _, h | .pathBases, h | .scopePattern _, h => by
      have h' : Ty.sortSlot _ = _ := h
      unfold Ty.sortSlot at h'
      split at h'
      · rename_i s' hs
        cases h'
        exact hs
      · cases h'

/-- 部分型の上の型の sort の位置が固定の sort なら、下の型も同じ位置を持つ（包摂の層で、検査の型が替わっても固定の sort の
位置は変わらない）。型変数と sort を持たない位置は扱わない。 -/
theorem Ty.LeQ.reflectSlot_fixed {P : Program} {Γ : Ctx} {Φ : List Pred} {a b : Ty} {s : «Sort»}
    (h : Ty.LeQ P L A Γ Φ a b) (hb : b.reflectSlot = .fixed s) : a.reflectSlot = .fixed s :=
  Ty.reflectSlot_of_sort a (h.sort_source (Ty.sort_of_reflectSlot b hb))

/-- 型の sort の位置は、値の名前空間のずらしで変わらない。 -/
theorem Ty.reflectSlot_shiftV : (a : Ty) → (k c : Nat) → (a.shiftV k c).reflectSlot = a.reflectSlot
  | .tvar _, _, _ => rfl
  | .refined a _, k, c => Ty.reflectSlot_shiftV a k c
  | .base _, k, c => Ty.sortSlot_shiftV (.base _) k c
  | .opaque _ _, k, c => Ty.sortSlot_shiftV (.opaque _ _) k c
  | .data _ _, k, c => Ty.sortSlot_shiftV (.data _ _) k c
  | .list _, k, c => Ty.sortSlot_shiftV (.list _) k c
  | .fn _ _ _ _, k, c => Ty.sortSlot_shiftV (.fn _ _ _ _) k c
  | .reference _, k, c => Ty.sortSlot_shiftV (.reference _) k c
  | .lazy _, k, c => Ty.sortSlot_shiftV (.lazy _) k c
  | .cont _ _ _, k, c => Ty.sortSlot_shiftV (.cont _ _ _) k c
  | .map _ _, k, c => Ty.sortSlot_shiftV (.map _ _) k c
  | .set _, k, c => Ty.sortSlot_shiftV (.set _) k c
  | .bytes, k, c => Ty.sortSlot_shiftV .bytes k c
  | .dict _ _, k, c => Ty.sortSlot_shiftV (.dict _ _) k c
  | .tapp _ _, k, c => Ty.sortSlot_shiftV (.tapp _ _) k c
  | .ctor _, k, c => Ty.sortSlot_shiftV (.ctor _) k c
  | .dependentFn _, k, c => Ty.sortSlot_shiftV (.dependentFn _) k c
  | .external _ _, k, c => Ty.sortSlot_shiftV (.external _ _) k c
  | .scoped _ _ _, k, c => Ty.sortSlot_shiftV (.scoped _ _ _) k c
  | .pathBases, k, c => Ty.sortSlot_shiftV .pathBases k c
  | .scopePattern _, k, c => Ty.sortSlot_shiftV (.scopePattern _) k c

/-- 型の sort の位置は、篩を外した核の型で読んでも同じである。 -/
theorem Ty.reflectSlot_core : (a : Ty) → a.core.reflectSlot = a.reflectSlot
  | .refined a _ => Ty.reflectSlot_core a
  | .tvar _ => rfl
  | .base _ => rfl
  | .opaque _ _ => rfl
  | .data _ _ => rfl
  | .list _ => rfl
  | .fn _ _ _ _ => rfl
  | .reference _ => rfl
  | .lazy _ => rfl
  | .cont _ _ _ => rfl
  | .map _ _ => rfl
  | .set _ => rfl
  | .bytes => rfl
  | .dict _ _ => rfl
  | .tapp _ _ => rfl
  | .ctor _ => rfl
  | .dependentFn _ => rfl
  | .external _ _ => rfl
  | .scoped _ _ _ => rfl
  | .pathBases => rfl
  | .scopePattern _ => rfl

theorem Ty.reflectSlot_refineNorm (a : Ty) (p : Pred) : (Ty.refineNorm a p).reflectSlot = a.reflectSlot := by
  rw [← Ty.reflectSlot_core (Ty.refineNorm a p), Ty.core_refineNorm, Ty.reflectSlot_core]

/-- 型の sort の位置は、有限の原子の正規化（パターンの束縛の型に掛かる `normWith`）で変わらない。 -/
theorem Ty.reflectSlot_normWith (s : List Atom) : (a : Ty) → (a.normWith s).reflectSlot = a.reflectSlot
  | .refined a p => by
      show (Ty.refineNorm (a.normWith s) p).reflectSlot = a.reflectSlot
      rw [Ty.reflectSlot_refineNorm, Ty.reflectSlot_normWith s a]
  | .dependentFn t => by
      show (Ty.foldFnWith s (Tel.normWith s t)).reflectSlot = _
      unfold Ty.foldFnWith
      split <;> rfl
  | .tvar _ => rfl
  | .base _ => rfl
  | .opaque _ _ => rfl
  | .data _ _ => rfl
  | .list _ => rfl
  | .fn _ _ _ _ => rfl
  | .reference _ => rfl
  | .lazy _ => rfl
  | .cont _ _ _ => rfl
  | .map _ _ => rfl
  | .set _ => rfl
  | .bytes => rfl
  | .dict _ _ => rfl
  | .tapp _ _ => rfl
  | .ctor _ => rfl
  | .external _ _ => rfl
  | .scoped _ _ _ => rfl
  | .pathBases => rfl
  | .scopePattern _ => rfl

namespace Surface
open Check CheckAdmissible

/-! ## 案内の取得 -/

/-- 依存列の引数を宣言順に束縛した後の、末尾の文脈・事実・結果の型・効果（`CheckDeclarations.checkBodyTel` と
`reflectGuideTel` の束縛と同じ）。 -/
def telBodyEnd : Ctx → List Pred → Tel → Ctx × List Pred × Ty × Eff
  | Γ, Φ, .done a e => (Γ, Φ, a, e)
  | Γ, Φ, .param _ a rest => telBodyEnd (Γ.extend a) (Φ.map Pred.lift) rest

theorem checkBodyTel_end (check : CheckDeclarations.BlockChecker) (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (path : List Nat) (body : Block) : (t : Tel) → (Γ : Ctx) → (Φ : List Pred) →
    CheckDeclarations.checkBodyTel check q rows C Γ Φ path t body =
      check q rows C (telBodyEnd Γ Φ t).1 (telBodyEnd Γ Φ t).2.1 path body (telBodyEnd Γ Φ t).2.2.1
        (telBodyEnd Γ Φ t).2.2.2
  | .done _ _, _, _ => rfl
  | .param _ a rest, Γ, Φ => checkBodyTel_end check q rows C path body rest (Γ.extend a) (Φ.map Pred.lift)

theorem reflectGuideTel_end
    (guide : Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Option Guide)
    (q : Check.Input) (rows : List Bool) (C : TypeCtx) (path : List Nat) (body : Block) :
    (t : Tel) → (Γ : Ctx) → (Φ : List Pred) →
    reflectGuideTel guide q rows C Γ Φ path t body =
      guide q rows C (telBodyEnd Γ Φ t).1 (telBodyEnd Γ Φ t).2.1 path body (telBodyEnd Γ Φ t).2.2.1
        (telBodyEnd Γ Φ t).2.2.2
  | .done _ _, _, _ => rfl
  | .param _ a rest, Γ, Φ => reflectGuideTel_end guide q rows C path body rest (Γ.extend a) (Φ.map Pred.lift)

/-- 閉じた本体の検査が成功すれば、同じ入力・文脈・位置で `reflectClosedGuide` が案内を作り、その案内で再検査が通る
（`bodyResult` と `reflectClosedGuide` は同じ `inferBlockExpected` と `CheckFinite.guide` を使う）。 -/
theorem CheckDeclarations.bodyResult_guide {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {path : List Nat} {body : Block} {a : Ty} {e : Eff}
    (h : CheckDeclarations.bodyResult q rows C Γ Φ path body a e = .ok ()) :
    ∃ g, reflectClosedGuide q rows C Γ Φ path body a e = some g ∧
      Check.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e g = true := by
  cases hs : (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a
      e).toCheck with
  | error err => simp only [CheckDeclarations.bodyResult, hs] at h; cases h
  | ok result =>
    refine ⟨CheckFinite.guide q.formation.atoms result.guide, by simp only [reflectClosedGuide, hs], ?_⟩
    by_cases hc : Check.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
        (CheckFinite.guide q.formation.atoms result.guide) = true
    · exact hc
    · simp [CheckDeclarations.bodyResult, hs, hc] at h

/-- 範囲を持つ定義の本体の検査の版（`CheckOpenDeclarations.bodyResult` と `reflectOpenGuide`）。 -/
theorem CheckOpenDeclarations.bodyResult_guide {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {path : List Nat} {body : Block} {a : Ty} {e : Eff}
    (h : CheckOpenDeclarations.bodyResult q rows C Γ Φ path body a e = .ok ()) :
    ∃ g, reflectOpenGuide q rows C Γ Φ path body a e = some g ∧
      CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e g = true := by
  cases hs : (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body
      a e).toCheck with
  | error err => simp only [CheckOpenDeclarations.bodyResult, hs] at h; cases h
  | ok result =>
    refine ⟨CheckFinite.guide q.formation.atoms result.guide, by simp only [reflectOpenGuide, hs], ?_⟩
    by_cases hc : CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
        (CheckFinite.guide q.formation.atoms result.guide) = true
    · exact hc
    · simp [CheckOpenDeclarations.bodyResult, hs, hc] at h

/-- 依存列の版: 束縛の後の末尾の検査が成功すれば、同じ束縛で作った案内で、末尾の文脈の再検査が通る。 -/
theorem checkBodyTel_bodyChecker_guide {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {path : List Nat} {t : Tel} {body : Block}
    (h : CheckDeclarations.checkBodyTel CheckDeclarations.bodyChecker q rows C Γ Φ path t body = true) :
    ∃ g, reflectGuideTel reflectClosedGuide q rows C Γ Φ path t body = some g ∧
      Check.checkBlockAt q rows [] C (telBodyEnd Γ Φ t).1 (telBodyEnd Γ Φ t).2.1 (some (telBodyEnd Γ Φ t).2.2.1)
        .tail path body (telBodyEnd Γ Φ t).2.2.1 (telBodyEnd Γ Φ t).2.2.2 g = true := by
  rw [checkBodyTel_end] at h
  rw [reflectGuideTel_end]
  simp only [CheckDeclarations.bodyChecker] at h
  cases hr : CheckDeclarations.bodyResult q rows C (telBodyEnd Γ Φ t).1 (telBodyEnd Γ Φ t).2.1 path body
      (telBodyEnd Γ Φ t).2.2.1 (telBodyEnd Γ Φ t).2.2.2 with
  | error err => rw [hr] at h; cases h
  | ok u => cases u; exact CheckDeclarations.bodyResult_guide hr

/-- 定義 `d` の本体を、依存列の末尾の文脈と結果の型・効果で、案内 `g` によって再検査した結果が真である
（`CheckDeclarations.checkDefWith` の本体の検査と同じ入力・位置）。 -/
def Def.ReflectRechecked (q : Check.Input) (path : List Nat) (d : Def) (g : Guide) : Prop :=
  Check.checkBlockAt (CheckDeclarations.definitionInput q d) (telQ d.neffs d.toFunDecl.tel) [] d.tparams
    (telBodyEnd [] [] d.toFunDecl.tel).1 (telBodyEnd [] [] d.toFunDecl.tel).2.1
    (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1) .tail (path ++ [1]) d.body
    (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 (telBodyEnd [] [] d.toFunDecl.tel).2.2.2 g = true

private theorem require_ok' {path : List Nat} {reason : String} {ok : Bool}
    (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

/-- 閉じた経路の定義の検査が成功すれば、`Def.reflectGuide?` は案内を作り、その案内で本体の再検査が通る。案内を作る
入力（`definitionInput`）・依存列の束縛・位置（`path ++ [1]`）・有限化は、検査と同じである。 -/
theorem Def.reflectGuide?_of_checkDef {q : Check.Input} {path : List Nat} {d : Def}
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (h : CheckDeclarations.checkDef q path d = .ok ()) :
    ∃ g, d.reflectGuide? q path = some g ∧ d.ReflectRechecked q path g := by
  have hw0 := CheckDeclarations.checkDef_ok hk hb h
  unfold CheckDeclarations.checkDefWith at hw0
  have hw := require_ok' hw0
  simp only [Bool.and_eq_true] at hw
  have ht := hw.2.2.2.2.2
  unfold Def.reflectGuide?
  simp only [hk, hb, and_self, ↓reduceIte]
  exact checkBodyTel_bodyChecker_guide ht

/-- 開いた経路の再検査: 定義 `d` の本体を、開いた経路の入力（`CheckOpenDeclarations.definitionInput`）・依存列の末尾の
文脈と結果の型・効果で、案内 `g` によって開いた経路の検査器で再検査した結果が真である
（`CheckOpenDeclarations.checkDef` の本体の検査と同じ入力・位置）。 -/
def Def.ReflectRecheckedOpen (q : Check.Input) (path : List Nat) (d : Def) (g : Guide) : Prop :=
  CheckOpen.checkBlockAt (CheckOpenDeclarations.definitionInput q d) (telQ d.neffs d.toFunDecl.tel) [] d.tparams
    (telBodyEnd [] [] d.toFunDecl.tel).1 (telBodyEnd [] [] d.toFunDecl.tel).2.1
    (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1) .tail (path ++ [1]) d.body
    (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 (telBodyEnd [] [] d.toFunDecl.tel).2.2.2 g = true

/-- 範囲の引数を持つか本体が範囲の節を持つ定義の検査（`CheckDeclarations.checkDef`）の成功は、開いた経路の検査
（`CheckOpenDeclarations.checkDef`）の成功である。 -/
theorem CheckDeclarations.checkDef_open {q : Check.Input} {path : List Nat} {d : Def}
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false))
    (h : CheckDeclarations.checkDef q path d = .ok ()) : CheckOpenDeclarations.checkDef q path d = .ok () := by
  unfold CheckDeclarations.checkDef at h
  generalize Check.require path "proof step limit must be positive" _ = steps at h
  cases steps with
  | error err => simp only [Except.bind] at h; cases h
  | ok value => simpa only [Except.bind, hopen, ↓reduceIte] using h

/-- 開いた経路の定義の検査が成功すれば、`Def.reflectGuide?` は案内を作り、その案内で本体の開いた経路の再検査が通る。
案内を作る入力（`CheckOpenDeclarations.definitionInput`）・依存列の束縛・位置（`path ++ [1]`）・有限化は、検査と同じで
ある。 -/
theorem Def.reflectGuide?_of_checkOpenDef {q : Check.Input} {path : List Nat} {d : Def}
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false))
    (h : CheckOpenDeclarations.checkDef q path d = .ok ()) :
    ∃ g, d.reflectGuide? q path = some g ∧ d.ReflectRecheckedOpen q path g := by
  have hb := CheckOpenDeclarations.checkDef_bodyResult telBodyEnd (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h
  obtain ⟨g, hg, hr⟩ := CheckOpenDeclarations.bodyResult_guide hb
  refine ⟨g, ?_, hr⟩
  unfold Def.reflectGuide?
  simp only [hopen, ↓reduceIte]
  rw [reflectGuideTel_end]
  exact hg

/-! ### プログラムの検査から -/

private theorem bind_ok' {r s : Check.Result Unit} (h : (r >>= fun _ => s) = .ok ()) :
    r = .ok () ∧ s = .ok () := by
  cases r with
  | error e => cases h
  | ok u => cases u; exact ⟨rfl, h⟩

/-- 名前の一覧の最初の出現の位置で、表の要素を検査した結果は成功である（`checkNamed` の位置は一覧の添字）。 -/
theorem CheckTables.checkNamed_at {α : Type} {table : String → Option α}
    {check : List Nat → String → α → Check.Result Unit} {path : List Nat} :
    (names : List String) → (index : Nat) → CheckTables.checkNamed table check path names index = .ok () →
    ∀ n i a, names.idxOf? n = some i → table n = some a → check (path ++ [index + i]) n a = .ok ()
  | [], _, _, n, i, a, hi, _ => by simp at hi
  | m :: ms, index, h, n, i, a, hi, ha => by
      rw [List.idxOf?_cons] at hi
      have htail : CheckTables.checkNamed table check path ms (index + 1) = .ok () := by
        cases ht : table m with
        | none => simpa only [CheckTables.checkNamed, ht] using h
        | some v =>
          exact (bind_ok' (show (check (path ++ [index]) m v >>= fun _ =>
            CheckTables.checkNamed table check path ms (index + 1)) = .ok () from by
              simpa only [CheckTables.checkNamed, ht] using h)).2
      by_cases hm : (m == n) = true
      · simp only [hm, ↓reduceIte] at hi
        cases hi
        have hmn : m = n := by simpa using hm
        subst hmn
        have hb : (check (path ++ [index]) m a >>= fun _ =>
            CheckTables.checkNamed table check path ms (index + 1)) = .ok () := by
          simpa only [CheckTables.checkNamed, ha] using h
        simpa using (bind_ok' hb).1
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi
        obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.mp hi
        have ih := CheckTables.checkNamed_at ms (index + 1) htail n i' a hi' ha
        rwa [show index + 1 + i' = index + (i' + 1) by omega] at ih

/-- 実入口の型付けの入力の、関数 `f` の検査に使う入力（`checkPreparedProgram` と `reflectGuideFor?` で同じ）。 -/
def Program.reflectFunInput (q : Check.Input) (p : Program) (f : FunName) : Check.Input :=
  let ready := CheckPreparation.prepare q p
  { ready.input with D := ready.input.D.withView (ready.program.functionViews f), proofSteps := ready.input.functionSteps f }

/-- 案内の出所: `reflectGuideFor?` の案内は、準備の後の定義 `d` を、準備の後の一覧の最初の位置 `i` と関数の入力で辿った
`Def.reflectGuide?` の案内である。 -/
theorem Program.reflectGuideFor?_eq {q : Check.Input} {p : Program} {f : FunName} {g : Guide}
    (h : p.reflectGuideFor? q f = some g) :
    ∃ i d, (CheckPreparation.prepare q p).input.defs.idxOf? f = some i ∧
      (CheckPreparation.prepare q p).program.defs f = some d ∧
      d.reflectGuide? (p.reflectFunInput q f) ([0] ++ [i]) = some g := by
  dsimp only [Program.reflectGuideFor?] at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨i, d, hi, hd, h⟩

/-- プログラムの検査（`CheckTables.checkProgram`）が成功すれば、準備の後の一覧にある閉じた経路の定義 `f` について、
`reflectGuideFor?` は案内を作り、その案内で、型付けと同じ入力（準備の後の入力・関数の view・証明の上限）と位置
（`[0, i, 1]`）の本体の再検査が通る。 -/
theorem Program.reflectGuideFor?_of_checkProgram {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    (h : CheckTables.checkProgram q p = .ok ())
    (hi : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i)
    (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ d.ReflectRechecked (p.reflectFunInput q f) ([0] ++ [i]) g := by
  have hp : CheckTables.checkPreparedProgram (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program = .ok () := h
  unfold CheckTables.checkPreparedProgram at hp
  obtain ⟨_, hp⟩ := bind_ok' hp
  obtain ⟨_, hp⟩ := bind_ok' hp
  obtain ⟨hdefs, _⟩ := bind_ok' hp
  have hc := CheckTables.checkNamed_at _ 0 hdefs f i d hi hd
  rw [Nat.zero_add] at hc
  obtain ⟨g, hg, hr⟩ := Def.reflectGuide?_of_checkDef hk hb hc
  refine ⟨g, ?_, hr⟩
  have he : p.reflectGuideFor? q f = d.reflectGuide? (p.reflectFunInput q f) ([0] ++ [i]) := by
    unfold Program.reflectGuideFor? Program.reflectFunInput
    simp only [hi, hd, Option.bind_some]
  rw [he]; exact hg

/-- 開いた経路の版: プログラムの検査が成功すれば、準備の後の一覧にある、範囲の引数を持つか本体が範囲の節を持つ定義 `f`
について、`reflectGuideFor?` は案内を作り、その案内で、型付けと同じ入力と位置（`[0, i, 1]`）の本体の開いた経路の
再検査が通る。 -/
theorem Program.reflectGuideFor?_of_checkProgram_open {q : Check.Input} {p : Program} {f : FunName} {i : Nat}
    {d : Def}
    (h : CheckTables.checkProgram q p = .ok ())
    (hi : (CheckPreparation.prepare q p).input.defs.idxOf? f = some i)
    (hd : (CheckPreparation.prepare q p).program.defs f = some d)
    (hopen : ¬(d.rangeParams = [] ∧ RangeClauseSource.block d.body = false)) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ d.ReflectRecheckedOpen (p.reflectFunInput q f) ([0] ++ [i]) g := by
  have hp : CheckTables.checkPreparedProgram (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program = .ok () := h
  unfold CheckTables.checkPreparedProgram at hp
  obtain ⟨_, hp⟩ := bind_ok' hp
  obtain ⟨_, hp⟩ := bind_ok' hp
  obtain ⟨hdefs, _⟩ := bind_ok' hp
  have hc := CheckTables.checkNamed_at _ 0 hdefs f i d hi hd
  rw [Nat.zero_add] at hc
  obtain ⟨g, hg, hr⟩ := Def.reflectGuide?_of_checkOpenDef hopen (CheckDeclarations.checkDef_open hopen hc)
  refine ⟨g, ?_, hr⟩
  have he : p.reflectGuideFor? q f = d.reflectGuide? (p.reflectFunInput q f) ([0] ++ [i]) := by
    unfold Program.reflectGuideFor? Program.reflectFunInput
    simp only [hi, hd, Option.bind_some]
  rw [he]; exact hg

/-! ## 準備と本体 -/

/-- 組込みの表が無効なら、準備は入力とプログラムをそのまま返す。 -/
theorem CheckPreparation.prepare_of_disabled {q : Check.Input} {p : Program}
    (h : CheckPreparation.enabled q.builtinSource = false) : CheckPreparation.prepare q p = ⟨q, p⟩ := by
  unfold CheckPreparation.prepare
  simp [h]

/-- 準備の二つの形: そのまま返すか、有効な表で集めた空でない内部行 `rows` で、入力の組込みの表を替えて定義と実装の
メソッドの本体を解決する。 -/
theorem CheckPreparation.prepare_shape (q : Check.Input) (p : Program) :
    CheckPreparation.prepare q p = ⟨q, p⟩ ∨
      ∃ rows, CheckPreparation.enabled q.builtinSource = true ∧
        rows = PredicateRowCollection.collectAvoid p (CheckPreparation.sources q p)
          (PredicateGeneratedNames.forbidden q p) ∧ rows ≠ [] ∧
        CheckPreparation.prepare q p = ⟨CheckPreparation.input q rows, CheckPreparation.resolveProgram rows p⟩ := by
  unfold CheckPreparation.prepare
  split
  · rename_i hen
    dsimp only
    split
    · exact Or.inl rfl
    · rename_i hne
      refine Or.inr ⟨_, hen, rfl, ?_, rfl⟩
      intro h0; rw [h0] at hne; exact hne rfl
  · exact Or.inl rfl

/-- 準備の後の定義の本体は、元の本体か、準備の後の入力の内部行 `rows` で解決した元の本体である。本体のほかは元の定義と
同じ。 -/
theorem CheckPreparation.prepare_def_body {q : Check.Input} {p : Program} {f : FunName} {d' : Def}
    (h : (CheckPreparation.prepare q p).program.defs f = some d') :
    ∃ d, p.defs f = some d ∧
      ((CheckPreparation.prepare q p = ⟨q, p⟩ ∧ d' = d) ∨
        ∃ rows, (CheckPreparation.prepare q p).input = CheckPreparation.input q rows ∧
          d' = { d with body := PredicateProjectionCalls.resolveBlock rows p d.body }) := by
  rcases CheckPreparation.prepare_shape q p with he | ⟨rows, _, _, _, he⟩
  · rw [he] at h
    exact ⟨d', h, Or.inl ⟨he, rfl⟩⟩
  · rw [he] at h
    simp only [CheckPreparation.resolveProgram, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨d, hd, Or.inr ⟨rows, by rw [he], rfl⟩⟩

/-- 準備が恒等なら、案内は元の定義（本体の写しが読む定義 `p.defs f`）から作る。 -/
theorem Program.reflectGuideFor?_of_identity {q : Check.Input} {p : Program} {f : FunName} {g : Guide}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (h : p.reflectGuideFor? q f = some g) :
    ∃ i d, q.defs.idxOf? f = some i ∧ p.defs f = some d ∧
      d.reflectGuide? { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } ([0] ++ [i])
        = some g := by
  obtain ⟨i, d, hi, hd, hg⟩ := Program.reflectGuideFor?_eq h
  rw [hid] at hi hd
  refine ⟨i, d, hi, hd, ?_⟩
  have hq : p.reflectFunInput q f = { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  rw [← hq]; exact hg

/-! ## 型付けの文脈と写しの環境の局所の対応 -/

/-- 型付けの文脈 `Γ` と写しの環境の局所の列 `L` の sort の位置の対応: 長さが等しく、各位置で文脈に型があり
（隠した位置が無い）、その型と局所の組の型の `reflectSlot` が等しい。型の完全な一致は求めない。 -/
def ReflectLocalsAgree (Γ : Ctx) (L : List (Option Term × Ty)) : Prop :=
  Γ.map (Option.map Ty.reflectSlot) = L.map fun x => some x.2.reflectSlot

theorem ReflectLocalsAgree.length {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectLocalsAgree Γ L) :
    L.length = Γ.length := by
  have := congrArg List.length h
  simpa using this.symm

/-- 写しの環境の位置 `i` の組には、文脈の同じ位置の型があり、sort の位置が等しい。 -/
theorem ReflectLocalsAgree.of_local {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectLocalsAgree Γ L)
    {i : Nat} {x : Option Term × Ty} (hx : L[i]? = some x) :
    ∃ b, Γ[i]? = some (some b) ∧ x.2.reflectSlot = b.reflectSlot := by
  unfold ReflectLocalsAgree at h
  have h2 : (Γ.map (Option.map Ty.reflectSlot))[i]? = (L.map fun x => some x.2.reflectSlot)[i]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, hx] at h2
  cases hg : Γ[i]? with
  | none => rw [hg] at h2; simp at h2
  | some o =>
    cases o with
    | none => rw [hg] at h2; simp at h2
    | some b =>
      rw [hg] at h2
      refine ⟨b, rfl, ?_⟩
      simp at h2
      first | exact h2.symm | exact h2

/-- 型付けが文脈の位置 `i` の型を読めれば、写しの環境の同じ位置に組があり、sort の位置が等しい。 -/
theorem ReflectLocalsAgree.of_ctx {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectLocalsAgree Γ L)
    {i : Nat} {b : Ty} (hb : (Γ[i]?).join = some b) :
    ∃ x, L[i]? = some x ∧ x.2.reflectSlot = b.reflectSlot := by
  unfold ReflectLocalsAgree at h
  have h2 : (Γ.map (Option.map Ty.reflectSlot))[i]? = (L.map fun x => some x.2.reflectSlot)[i]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map] at h2
  have hg : Γ[i]? = some (some b) := by
    cases hg : Γ[i]? with
    | none => rw [hg] at hb; simp at hb
    | some o =>
      rw [hg] at hb
      cases o with
      | none => simp at hb
      | some b' => simp at hb; subst hb; rfl
  rw [hg] at h2
  cases hx : L[i]? with
  | none => rw [hx] at h2; simp at h2
  | some x =>
    rw [hx] at h2
    refine ⟨x, rfl, ?_⟩
    simp at h2
    first | exact h2.symm | exact h2

private theorem map_reflectSlot_shiftV (Γ : Ctx) (k c : Nat) :
    (Γ.map (Option.map (Ty.shiftV k c))).map (Option.map Ty.reflectSlot) = Γ.map (Option.map Ty.reflectSlot) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro o _
  cases o with
  | none => rfl
  | some a => simp [Ty.reflectSlot_shiftV]

/-- 局所を一つ積む: 文脈は `Γ.extend a`、写しの環境は `(t, a) :: L`（`bind` は注釈の型、`matchE` は案内の照合する
値の型を、型付けと写しの両方で使う）。 -/
theorem ReflectLocalsAgree.extend {Γ : Ctx} {L : List (Option Term × Ty)} (h : ReflectLocalsAgree Γ L)
    (t : Option Term) (a : Ty) : ReflectLocalsAgree (Γ.extend a) ((t, a) :: L) := by
  unfold ReflectLocalsAgree Ctx.extend at *
  rw [List.map_cons, List.map_cons, map_reflectSlot_shiftV, h]
  simp [Ty.reflectSlot_shiftV]

theorem ReflectLocalsAgree.push {Γ : Ctx} {E : ReflectTermEnv} (h : ReflectLocalsAgree Γ E.locals)
    (t : Option Term) (a : Ty) : ReflectLocalsAgree (Γ.extend a) (E.push t a).locals :=
  h.extend t a

theorem ReflectTermEnv.pushAll_locals : (E : ReflectTermEnv) → (bs : List (Option Term × Ty)) →
    (E.pushAll bs).locals = bs.reverse ++ E.locals
  | _, [] => rfl
  | E, (t, a) :: bs => by
      show ((E.push t a).pushAll bs).locals = _
      rw [ReflectTermEnv.pushAll_locals (E.push t a) bs]
      simp [ReflectTermEnv.push]

/-- パターンの束縛を積む: 文脈は `bindParams Γ δ`、写しの環境は `E.pushAll bs`。束縛の型の列 `δ` と束縛の列 `bs` の
型が位置ごとに同じ sort の位置を持つことを仮定に置く（型付けのパターンの型 `surfacePatTy` と写しの束縛の順の対応は、
ここでは導いていない）。 -/
theorem ReflectLocalsAgree.pushAll {Γ : Ctx} {E : ReflectTermEnv} (h : ReflectLocalsAgree Γ E.locals)
    {δ : List Ty} {bs : List (Option Term × Ty)}
    (hδ : δ.map Ty.reflectSlot = bs.map fun x => x.2.reflectSlot) :
    ReflectLocalsAgree (bindParams Γ δ) (E.pushAll bs).locals := by
  unfold ReflectLocalsAgree bindParams at *
  rw [ReflectTermEnv.pushAll_locals, List.map_append, List.map_append, map_reflectSlot_shiftV, h]
  congr 1
  have e1 : (δ.reverse.map (fun a => some (a.shiftV δ.length 0))).map (Option.map Ty.reflectSlot) =
      ((δ.map Ty.reflectSlot).map some).reverse := by
    rw [List.map_map, List.map_reverse, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [Ty.reflectSlot_shiftV]
  have e2 : bs.reverse.map (fun x => some x.2.reflectSlot) = ((bs.map fun x => x.2.reflectSlot).map some).reverse := by
    rw [List.map_reverse, List.map_map]
    rfl
  rw [e1, e2, hδ]

/-! ### 引数の初期の環境と依存列の文脈 -/

theorem telBodyEnd_signatureTel_slots (r : Ty) (e : Eff) :
    (ps : List Ty) → (ns : List String) → (Γ : Ctx) → (Φ : List Pred) → ns.length = ps.length →
    (telBodyEnd Γ Φ (signatureTel ns ps r e)).1.map (Option.map Ty.reflectSlot) =
      ps.reverse.map (fun a => some a.reflectSlot) ++ Γ.map (Option.map Ty.reflectSlot)
  | [], ns, Γ, Φ, hn => by
      cases ns with
      | nil => simp [signatureTel, telBodyEnd]
      | cons _ _ => simp at hn
  | a :: ps, [], _, _, hn => by simp at hn
  | a :: ps, n :: ns, Γ, Φ, hn => by
      show (telBodyEnd (Γ.extend a) (Φ.map Pred.lift) (signatureTel ns ps r e)).1.map (Option.map Ty.reflectSlot) = _
      rw [telBodyEnd_signatureTel_slots r e ps ns (Γ.extend a) (Φ.map Pred.lift) (by simpa using hn)]
      unfold Ctx.extend
      rw [List.map_cons, map_reflectSlot_shiftV]
      simp [Ty.reflectSlot_shiftV]

theorem ReflectTermEnv.paramLocals_slots (ps : List Ty) :
    (ReflectTermEnv.paramLocals ps).map (fun x => some x.2.reflectSlot) = ps.reverse.map (fun a => some a.reflectSlot) := by
  unfold ReflectTermEnv.paramLocals
  rw [List.map_map]
  calc _ = ((List.range ps.length).zip ps.reverse).map (fun x => some x.2.reflectSlot) := by
          apply List.map_congr_left
          intro ⟨i, a⟩ _
          rfl
    _ = (((List.range ps.length).zip ps.reverse).map Prod.snd).map (fun a => some a.reflectSlot) := by
          rw [List.map_map]; rfl
    _ = _ := by rw [List.map_snd_zip (by simp)]

/-- 引数の初期の環境: 辞書の引数が無く（署名の条件 `FunDecl.reflectSignatureOk`）、引数の名前と型の数が等しい
（`NamesWF`。定義の検査 `checkDefWith` が確かめる）定義では、本体の写しの環境の局所の列は、依存列の束縛の後の型付けの
文脈と対応する。 -/
theorem ReflectLocalsAgree.params (p : Program) (d : Def) (hdict : d.dictParams = [])
    (hn : d.names.length = d.params.length) :
    ReflectLocalsAgree (telBodyEnd [] [] d.toFunDecl.tel).1 (p.reflectTermEnv d).locals := by
  unfold ReflectLocalsAgree
  have ht : d.toFunDecl.tel = signatureTel d.names d.params d.ret d.eff := by
    simp [FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, hdict]
  rw [ht, telBodyEnd_signatureTel_slots d.ret d.eff d.params d.names [] [] hn]
  show _ = (ReflectTermEnv.paramLocals d.params).map _
  rw [ReflectTermEnv.paramLocals_slots]
  simp

/-! ### パターンの束縛の基本の場合

型付けはパターンの束縛の型を `CheckPatterns.surfacePatTy` で作り（`bindPat` は注釈の型、`match` の腕は照合する値の型を
ずらした型）、写しは `Pattern.reflectMatch?` の束縛を積む。`_` と変数のパターンでは、二つの束縛の列の sort の位置が
位置ごとに一致する。構成子・record・リストのパターン（欄の具体化、record の `mergeSort` の順、選択肢の `selectSlots`）の
対応は、ここでは示していない。 -/

theorem CheckPatterns.surfacePatTy_wild (q : CheckFormation.Input) (D : Declarations) (a : Ty) :
    CheckPatterns.surfacePatTy q D .wild a = some [] := rfl

theorem CheckPatterns.surfacePatTy_var (q : CheckFormation.Input) (D : Declarations) (a : Ty) :
    CheckPatterns.surfacePatTy q D .var a = some [a.normWith q.atoms] := rfl

/-- `_` と変数のパターン: 型付けの束縛の型 `δ`（型 `a'` で作る）と写しの束縛（型 `a` で作る）の sort の位置が一致し
（`a'` と `a` の位置が等しいとき）、局所の対応は束縛を積んだ後も保たれる。 -/
theorem ReflectLocalsAgree.pushAll_basicPattern {Γ : Ctx} {E : ReflectTermEnv} (h : ReflectLocalsAgree Γ E.locals)
    {q : CheckFormation.Input} {D : Declarations} {B : ReflectBodyEnv} {pat : Pattern} {s : Option Term}
    {a a' : Ty} {δ : List Ty} {r : Pred × List (Option Term × Ty)}
    (hpat : pat = .wild ∨ pat = .var) (ha : a'.reflectSlot = a.reflectSlot)
    (hδ : CheckPatterns.surfacePatTy q D pat a' = some δ) (hr : pat.reflectMatch? B s a = some r) :
    ReflectLocalsAgree (bindParams Γ δ) (E.pushAll r.2).locals := by
  rcases hpat with rfl | rfl
  · rw [CheckPatterns.surfacePatTy_wild] at hδ
    cases hδ
    simp only [Pattern.reflectMatch?, Option.some.injEq] at hr
    subst hr
    exact h.pushAll rfl
  · rw [CheckPatterns.surfacePatTy_var] at hδ
    cases hδ
    simp only [Pattern.reflectMatch?, Option.some.injEq] at hr
    subst hr
    apply h.pushAll
    simp [Ty.reflectSlot_normWith, ha]

/-! ### 引数の列で実際に使う式と案内

`Exprs.reflectCasesList?_safe_of` は、列の各式の写しの安全を任意の案内について仮定する。この仮定は、型付けに対応する
案内だけについて安全を示す帰納法では満たせない（照合する値の型を `.tvar 0` とする不正な案内で、整数の局所が型変数の値と
して扱われる）。次は、通常の経路の `.translate` で実際に使う式と案内の組だけに条件 `P` を求める形である。本体の相互
再帰では、`P` を型付けと案内の対応を含む条件にして使う。 -/

/-- 式の列の写しが、通常の経路の `.translate` で使う式と案内の組の全てについて `P` が成り立つ（値を飛ばす経路の式、
`.fixed` の式は案内で写さないので求めない）。 -/
def Exprs.ReflectTranslatedBy (P : Expr → Guide → Prop) (skipValues : Bool) :
    Exprs → List ReflectArgPlan → Guide → Prop
  | .nil, _, _ => True
  | .cons e rest, plans, g =>
    if skipValues && e.argValueOf?.isSome then Exprs.ReflectTranslatedBy P skipValues rest plans.tail g
    else ∀ gs, g.reflectChildren [.Types_cons, .Each_cons] 2 = some gs →
      (ReflectArgPlan.headOf plans = .translate → P e (reflectChild gs 0)) ∧
      Exprs.ReflectTranslatedBy P skipValues rest plans.tail (reflectChild gs 1)

/-- 式の列の写しは、環境と引数の計画が安全で、実際に使う式と案内の組の写しが安全な結果を作るなら、安全な結果の列を作る。 -/
theorem Exprs.reflectCasesList?_safe_used {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    (hE : E.Safe S) {path : List Pred} {skipValues : Bool} :
    (es : Exprs) → (plans : List ReflectArgPlan) → ReflectArgPlan.Safe S plans → (g : Guide) →
    Exprs.ReflectTranslatedBy (fun e ge => ∀ o, e.reflectCases? B E path ge = some o → ReflectSlotOut.Safe S o)
      skipValues es plans g →
    ∀ os, es.reflectCasesList? B E path skipValues plans g = some os → ∀ o ∈ os, ReflectSlotOut.Safe S o
  | .nil, plans, _, g, _, os, h => by
      unfold Exprs.reflectCasesList? at h
      try dsimp only at h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      subst he
      intro o ho; cases ho
  | .cons e rest, plans, hp, g, ih, os, h => by
      unfold Exprs.reflectCasesList? at h
      dsimp only at h
      unfold Exprs.ReflectTranslatedBy at ih
      by_cases hc : (skipValues && e.argValueOf?.isSome) = true
      · simp only [hc, ↓reduceIte] at h ih
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, he⟩ := Option.map_eq_some_iff.mp h
        subst he
        have hrest := Exprs.reflectCasesList?_safe_used hE rest plans.tail hp.tail g ih os' hos
        have hO : ReflectSlotOut.Safe S o := by
          cases hh : ReflectArgPlan.headOf plans with
          | fixed t a =>
            rw [hh] at ho; cases ho
            exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
          | translate => rw [hh] at ho; exact reflectTermOut?_safe hE ho
        intro o' ho'
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact hO
        · exact hrest o' ho'
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ih
        obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨os', hos, he⟩ := Option.map_eq_some_iff.mp h
        subst he
        obtain ⟨ihe, ihr⟩ := ih gs hgs
        have hrest := Exprs.reflectCasesList?_safe_used hE rest plans.tail hp.tail _ ihr os' hos
        have hO : ReflectSlotOut.Safe S o := by
          cases hh : ReflectArgPlan.headOf plans with
          | fixed t a =>
            rw [hh] at ho; cases ho
            exact ⟨reflectTermCases_safe (S := S) (g := .truth) True.intro (hp.headOf hh), fun _ hb => by cases hb⟩
          | translate => rw [hh] at ho; exact ihe hh o ho
        intro o' ho'
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact hO
        · exact hrest o' ho'

/-- 型の列の検査（構成子の引数など）の成功の形: 案内は `Types_cons` の節点で、先頭の式と残りの列がそれぞれ検査に通る。 -/
theorem Check.checkTypesAt_cons {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {path : List Nat} {e : Expr} {es : Exprs} {as : List Ty} {ε : Eff} {g : Guide}
    (h : Check.checkTypesAt q rows Δ C Γ Φ R path (.cons e es) as ε g = true) :
    ∃ a as' hh ge gs, as = a :: as' ∧ g = .node .Types_cons hh [ge, gs] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (child path 1) es as' ε gs = true := by
  rw [Check.checkTypesAt.eq_def] at h
  split at h
  all_goals first
    | (rename_i heq; obtain ⟨rfl, rfl⟩ := heq; simp only [Bool.and_eq_true] at h
       exact ⟨_, _, _, _, _, rfl, rfl, h.1, h.2⟩)
    | simp_all

/-- 同じ型の列の検査（リストの要素など）の成功の形: 案内は `Each_cons` の節点。 -/
theorem Check.checkEachAt_cons {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {path : List Nat} {e : Expr} {es : Exprs} {a : Ty} {ε : Eff} {g : Guide}
    (h : Check.checkEachAt q rows Δ C Γ Φ R path (.cons e es) a ε g = true) :
    ∃ hh ge gs, g = .node .Each_cons hh [ge, gs] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge = true ∧
      Check.checkEachAt q rows Δ C Γ Φ R (child path 1) es a ε gs = true := by
  rw [Check.checkEachAt.eq_def] at h
  split at h
  all_goals first
    | (rename_i heq; obtain ⟨rfl, rfl⟩ := heq; simp only [Bool.and_eq_true] at h
       exact ⟨_, _, _, rfl, h.1, h.2⟩)
    | simp_all

/-- 型の列の検査に通った式の列（値を飛ばさない経路）では、写しが通常の経路の `.translate` で使う式と案内の組は、
型付けの同じ文脈で、ある型と位置でその式の検査に通る組である（写しは型付けと同じ `Types_cons` の子を読む）。 -/
theorem Exprs.reflectTranslatedBy_of_checkTypesAt {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ε : Eff} :
    (es : Exprs) → (as : List Ty) → (path : List Nat) → (g : Guide) → (plans : List ReflectArgPlan) →
    Check.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true →
    Exprs.ReflectTranslatedBy
      (fun e ge => ∃ path a, Check.checkExprAt q rows Δ C Γ Φ R .other path e a ε ge = true) false es plans g
  | .nil, _, _, _, _, _ => True.intro
  | .cons e es, as, path, g, plans, h => by
      obtain ⟨a, as', hh, ge, gs', rfl, rfl, he, hr⟩ := Check.checkTypesAt_cons h
      unfold Exprs.ReflectTranslatedBy
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      intro gs hgs
      have hgs' : gs = [ge, gs'] := by
        have hc : Check.Guide.reflectChildren (.node .Types_cons hh [ge, gs']) [.Types_cons, .Each_cons] 2 =
            some [ge, gs'] := rfl
        rw [hc] at hgs
        exact (Option.some.inj hgs).symm
      subst hgs'
      exact ⟨fun _ => ⟨_, _, he⟩, Exprs.reflectTranslatedBy_of_checkTypesAt es as' _ gs' plans.tail hr⟩

/-- 呼出しの経路（値を飛ばす経路）の版: 型の列の検査が値でない引数の列（`Exprs.evaluated`）に通れば、写しが通常の経路の
`.translate` で使う式と案内の組は、ある型と位置でその式の検査に通る組である（値の引数は案内を持たず、写しも案内の子を
読まない）。 -/
theorem Exprs.reflectTranslatedBy_of_checkTypesAt_evaluated {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {ε : Eff} :
    (es : Exprs) → (as : List Ty) → (path : List Nat) → (g : Guide) → (plans : List ReflectArgPlan) →
    Check.checkTypesAt q rows Δ C Γ Φ R path es.evaluated as ε g = true →
    Exprs.ReflectTranslatedBy
      (fun e ge => ∃ path a, Check.checkExprAt q rows Δ C Γ Φ R .other path e a ε ge = true) true es plans g
  | .nil, _, _, _, _, _ => True.intro
  | .cons e es, as, path, g, plans, h => by
      unfold Exprs.ReflectTranslatedBy
      rw [Exprs.evaluated_cons] at h
      cases hv : e.argValueOf? with
      | some v =>
          rw [hv] at h
          simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
          exact Exprs.reflectTranslatedBy_of_checkTypesAt_evaluated es as path g plans.tail h
      | none =>
          rw [hv] at h
          simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨a, as', hh, ge, gs', rfl, rfl, he, hr⟩ := Check.checkTypesAt_cons h
          intro gs hgs
          have hgs' : gs = [ge, gs'] := by
            have hc : Check.Guide.reflectChildren (.node .Types_cons hh [ge, gs']) [.Types_cons, .Each_cons] 2 =
                some [ge, gs'] := rfl
            rw [hc] at hgs
            exact (Option.some.inj hgs).symm
          subst hgs'
          exact ⟨fun _ => ⟨_, _, he⟩, Exprs.reflectTranslatedBy_of_checkTypesAt_evaluated es as' _ gs' plans.tail hr⟩

/-- 同じ型の列の検査（`Check.checkEachAt`）の版。 -/
theorem Exprs.reflectTranslatedBy_of_checkEachAt {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {a : Ty} {ε : Eff} :
    (es : Exprs) → (path : List Nat) → (g : Guide) → (plans : List ReflectArgPlan) →
    Check.checkEachAt q rows Δ C Γ Φ R path es a ε g = true →
    Exprs.ReflectTranslatedBy
      (fun e ge => ∃ path, Check.checkExprAt q rows Δ C Γ Φ R .other path e a ε ge = true) false es plans g
  | .nil, _, _, _, _ => True.intro
  | .cons e es, path, g, plans, h => by
      obtain ⟨hh, ge, gs', rfl, he, hr⟩ := Check.checkEachAt_cons h
      unfold Exprs.ReflectTranslatedBy
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      intro gs hgs
      have hgs' : gs = [ge, gs'] := by
        have hc : Check.Guide.reflectChildren (.node .Each_cons hh [ge, gs']) [.Types_cons, .Each_cons] 2 =
            some [ge, gs'] := rfl
        rw [hc] at hgs
        exact (Option.some.inj hgs).symm
      subst hgs'
      exact ⟨fun _ => ⟨_, he⟩, Exprs.reflectTranslatedBy_of_checkEachAt es _ gs' plans.tail hr⟩

/-- 式の列の条件 `P` を弱める（列の式についてだけ含意を求める。本体の相互再帰で、部分の式の帰納法の仮定を使う形）。 -/
theorem Exprs.ReflectTranslatedBy.mono {P Q : Expr → Guide → Prop} {skipValues : Bool} :
    (es : Exprs) → (∀ e ∈ es.reflectList, ∀ ge, P e ge → Q e ge) → (plans : List ReflectArgPlan) → (g : Guide) →
    Exprs.ReflectTranslatedBy P skipValues es plans g → Exprs.ReflectTranslatedBy Q skipValues es plans g
  | .nil, _, _, _, _ => True.intro
  | .cons e rest, hPQ, plans, g, h => by
      have hr : ∀ e' ∈ rest.reflectList, ∀ ge, P e' ge → Q e' ge :=
        fun e' he' => hPQ e' (by simp [Exprs.reflectList, he'])
      unfold Exprs.ReflectTranslatedBy at h ⊢
      by_cases hc : (skipValues && e.argValueOf?.isSome) = true
      · simp only [hc, ↓reduceIte] at h ⊢
        exact Exprs.ReflectTranslatedBy.mono rest hr plans.tail g h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        intro gs hgs
        obtain ⟨h1, h2⟩ := h gs hgs
        exact ⟨fun ht => hPQ e (by simp [Exprs.reflectList]) _ (h1 ht),
          Exprs.ReflectTranslatedBy.mono rest hr plans.tail _ h2⟩

/-- 型付けの形の引数の列の定理: 型の列の検査に通った引数の列について、各式の型付けの帰納法の仮定（検査に通る式と案内の
組の写しが安全）から、列の写しの安全を得る。値を飛ばす経路（呼出し）では、検査は値でない引数の列に掛かる。本体の写しの
相互再帰は、この形で式の列を扱う。 -/
theorem Exprs.reflectCasesList?_safe_typed {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {ε : Eff} {path : List Pred} {skipValues : Bool} {es : Exprs} {as : List Ty} {path' : List Nat}
    {plans : List ReflectArgPlan} {g : Guide} {os : List ReflectSlotOut}
    (hE : E.Safe S) (hp : ReflectArgPlan.Safe S plans)
    (hc : Check.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true)
    (ih : ∀ e ∈ es.reflectList, ∀ p a ge, Check.checkExprAt q rows Δ C Γ Φ R .other p e a ε ge = true →
      ∀ o, e.reflectCases? B E path ge = some o → ReflectSlotOut.Safe S o)
    (h : es.reflectCasesList? B E path skipValues plans g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o := by
  have ht : Exprs.ReflectTranslatedBy
      (fun e ge => ∃ path a, Check.checkExprAt q rows Δ C Γ Φ R .other path e a ε ge = true) skipValues es plans g := by
    cases skipValues
    · exact Exprs.reflectTranslatedBy_of_checkTypesAt es as path' g plans hc
    · exact Exprs.reflectTranslatedBy_of_checkTypesAt_evaluated es as path' g plans hc
  have ht' := Exprs.ReflectTranslatedBy.mono es
    (fun e he ge hge => by obtain ⟨p, a, hca⟩ := hge; exact ih e he p a ge hca) plans g ht
  exact Exprs.reflectCasesList?_safe_used hE es plans hp g ht' os h

/-- 本体の写しの相互再帰の、式の場合の言明の下書き: 型付けの検査に通る式と案内の組について、環境が安全で局所が対応し、
経路の条件が安全なら、写しの結果は安全である。`Δ`・`Φ`・`R`・位置は束縛の下で変わるため、全て量化する。この言明は
定義だけであり、ここでは示していない。断片の条件（`reflectOk`）、宣言の対応、検査の支持、定数の式の入力と文脈の変更を
持たないので、この形のままでは示せない（非末尾の `return` を型変数の注釈で束縛する形などが除けない）。相互再帰には、
これらを加えた `Expr.ReflectTyped`（`ReflectTypedSafe`）を使う。 -/
def Expr.ReflectTypedSafe (S : List SortSlot) (B : ReflectBodyEnv) (q : Check.Input) (rows : List Bool)
    (C : TypeCtx) (e : Expr) : Prop :=
  ∀ (Δ : BuilderCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (path' : List Nat) (a : Ty) (ε : Eff)
    (E : ReflectTermEnv) (path : List Pred) (g : Guide) (o : ReflectSlotOut),
    E.Safe S → ReflectLocalsAgree Γ E.locals → (∀ x ∈ path, Pred.TypeArgsSafe S x) →
    Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
    ReflectSlotOut.Safe S o

/-- 下書きの言明を列の各式について持てば、型の列の検査に通った列の写しは安全である（相互再帰の列の場合）。 -/
theorem Exprs.reflectCasesList?_safe_of_typedSafe {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {ε : Eff} {path : List Pred} {skipValues : Bool} {es : Exprs} {as : List Ty} {path' : List Nat}
    {plans : List ReflectArgPlan} {g : Guide} {os : List ReflectSlotOut}
    (hE : E.Safe S) (hA : ReflectLocalsAgree Γ E.locals) (hpath : ∀ x ∈ path, Pred.TypeArgsSafe S x)
    (hp : ReflectArgPlan.Safe S plans)
    (hc : Check.checkTypesAt q rows Δ C Γ Φ R path' (if skipValues then es.evaluated else es) as ε g = true)
    (ih : ∀ e ∈ es.reflectList, Expr.ReflectTypedSafe S B q rows C e)
    (h : es.reflectCasesList? B E path skipValues plans g = some os) :
    ∀ o ∈ os, ReflectSlotOut.Safe S o :=
  Exprs.reflectCasesList?_safe_typed hE hp hc
    (fun e he p' a ge hge o ho => ih e he Δ Γ Φ R .other p' a ε E path ge o hE hA hpath hge ho) h

/-! ### 呼出しの停止の義務の実引数 -/

theorem reflectPathWith_safe {S : List SortSlot} {path : List Pred} {g : Pred}
    (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hg : Pred.TypeArgsSafe S g) :
    ∀ p ∈ reflectPathWith path g, Pred.TypeArgsSafe S p := by
  unfold reflectPathWith
  split
  · exact hpath
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hpath p hp
    · simp only [List.mem_singleton] at hp
      subst hp; exact hg

/-- 呼出しの写し（`reflectCallOut?`）の停止の義務は、経路の条件と引数の写しの結果が安全なら、実引数と経路の条件が
安全である（`MetricObligation.ArgsSafe`）。呼出しの義務の実引数は、直積の組の値の列（`reflectProduct_safe`）を
`reflectArgsInOrder` で並べた列の項であり（`reflectArgsInOrder_mem`）、経路は元の経路に直積の guard を足した列である。
実引数と呼ばれる側の仮引数の型の対応、置換の像の安全は、ここでは扱わない。 -/
theorem reflectCallOut?_obligations_safe {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : Expr} {positions : List Nat} {srcs : List Expr} {os : List ReflectSlotOut}
    {out : ReflectSlotOut} (hpath : ∀ p ∈ path, Pred.TypeArgsSafe S p) (hos : ∀ o ∈ os, ReflectSlotOut.Safe S o)
    (h : reflectCallOut? B E path f positions srcs os = some out) :
    ∀ ob ∈ out.obligations, MetricObligation.ArgsSafe S ob := by
  have hsafe := reflectOuts_safe hos
  unfold reflectCallOut? at h
  revert hsafe h
  generalize reflectOuts os = r
  obtain ⟨cs, obs⟩ := r
  intro h hsafe
  dsimp only at h hsafe
  split at h
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hsafe.2
    · obtain ⟨o', _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hs, hhs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro ob hob
      rcases List.mem_append.mp hob with hob | hob
      · split at hhs
        · obtain ⟨⟨g, xs⟩, hx, hob'⟩ := reflectMapM_mem hhs ob hob
          obtain ⟨ordered, hord, rfl⟩ := Option.map_eq_some_iff.mp hob'
          have hp := reflectProduct_safe cs hsafe.1 (g, xs) hx
          refine ⟨ReflectValue.typeArgsSafeSlots_of_safe ordered
            (fun v hv => hp.2 v (reflectArgsInOrder_mem hord v hv)), ?_⟩
          exact reflectPathWith_safe hpath hp.1
        · cases hhs; cases hob
      · exact hsafe.2 ob hob
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hsafe.2
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hsafe.2
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hsafe.2
  · cases h

/-! ### 写しが外す案内の層 -/

/-- `reflectPeel` は、案内をそのまま返すか、篩の導入・包摂の層（`E_Refine`・`E_Sub`・`B_Sub`）の一つの子を外して続ける。 -/
theorem Check.Guide.reflectPeel_cases (g : Guide) :
    g.reflectPeel = g ∨ ∃ r h g', (r = .E_Refine ∨ r = .E_Sub ∨ r = .B_Sub) ∧ g = .node r h [g'] ∧
      g.reflectPeel = g'.reflectPeel := by
  rw [Check.Guide.reflectPeel.eq_def]
  split
  · exact Or.inr ⟨_, _, _, Or.inl rfl, rfl, rfl⟩
  · exact Or.inr ⟨_, _, _, Or.inr (Or.inl rfl), rfl, rfl⟩
  · exact Or.inr ⟨_, _, _, Or.inr (Or.inr rfl), rfl, rfl⟩
  · exact Or.inl rfl

/-- 式の検査が `E_Refine`・`E_Sub` の節点で通れば、同じ文脈・事実・位置で、子の案内による式の検査が、ある型と効果で通る。
`B_Sub` の節点では式の検査は通らない。 -/
theorem Check.checkExprAt_peelStep {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {r : Rule} {h : Hints} {g' : Guide} (hr : r = .E_Refine ∨ r = .E_Sub ∨ r = .B_Sub)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node r h [g']) = true) :
    ∃ a' ε', Check.checkExprAt q rows Δ C Γ Φ R p path e a' ε' g' = true := by
  rw [Check.checkExprAt.eq_def] at hc
  rcases hr with rfl | rfl | rfl
  · simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · split at hc
      · simp only [Bool.and_eq_true] at hc
        exact ⟨_, _, hc.2.1⟩
      · simp at hc
    · simp at hc
  · simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1⟩
  · simp at hc

/-- 包摂の層（`E_Sub`）の検査の成功: 子は案内の型 `h.ty 0` で検査され、検査の型 `a` の sort の位置が固定の sort なら、
子の型も同じ位置を持つ（型と案内の有限の支持の下で、`subtype` の成功は部分型である）。 -/
theorem Check.checkExprAt_sub_fixedSlot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} {s : «Sort»} (ha : a.Support (· ∈ q.formation.atoms))
    (hh : h.Support q.formation.atoms)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true)
    (hs : a.reflectSlot = .fixed s) :
    Check.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧ (h.ty 0).reflectSlot = .fixed s := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  refine ⟨hc.2.1, ?_⟩
  exact (Check.subtype_sound (hh.ty 0) ha hh hc.2.2.1).reflectSlot_fixed hs

/-- 写しが外す層（`reflectPeel`）を外した案内でも、式の検査は同じ文脈・事実・位置で、ある型と効果で通る。`matchE` の
`E_Match` の節点（写しが照合する値の型 `h.ty 0` を読む節点）は、外側の層と同じ文脈 `Γ` で検査される。 -/
theorem Check.checkExprAt_reflectPeel {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr}
    (g : Guide) {a : Ty} {ε : Eff} (hc : Check.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true) :
    ∃ a' ε', Check.checkExprAt q rows Δ C Γ Φ R p path e a' ε' g.reflectPeel = true := by
  rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr, hg, he⟩
  · rw [he]; exact ⟨a, ε, hc⟩
  · rw [he]
    rw [hg] at hc
    obtain ⟨a', ε', hc'⟩ := Check.checkExprAt_peelStep hr hc
    exact Check.checkExprAt_reflectPeel g' hc'
termination_by sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hg
  all_goals (try simp)
  all_goals (try omega)

/-! ### 型付けの検査器の局所の追加と、写しの局所の追加 -/

/-- `match` の検査（`E_Match` の節点）の成功: 照合する値は案内の型 `h.ty 0` で同じ文脈で検査され、腕は文脈
`Γ.extend (h.ty 0)` で検査される（写しが腕の前に積む型と同じ）。 -/
theorem Check.checkExprAt_matchE {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Ty} {s : Expr} {arms : Arms}
    {a : Ty} {ε : Eff} {h : Hints} {gs ga : Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true) :
    Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) s (h.ty 0) ε gs = true ∧
      Check.checkArmsAt q rows (localExtend 1 Δ) C (Γ.extend (h.ty 0)) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
        (child path 1) arms ((h.ty 0).shiftV 1 0) (b.shiftV 1 0) (ε.shiftV 1 0) ga = true := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩

/-- `bind` の検査（`B_Bind` の節点）の成功: 束縛する式は注釈の型 `t` で同じ文脈で検査され、続きは文脈 `Γ.extend t`
で検査される（写しが続きの前に積む型と同じ）。 -/
theorem Check.checkBlockAt_bind {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : BindKind} {t : Ty} {e : Expr} {rest : Block}
    {a : Ty} {ε : Eff} {h : Hints} {ge gr : Guide}
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path (.bind n t e rest) a ε (.node .B_Bind h [ge, gr]) = true) :
    Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge = true ∧
      Check.checkBlockAt q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
        (child path 1) rest (a.shiftV 1 0) (ε.shiftV 1 0) gr = true := by
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

/-! ## 結果の位置 -/

/-- 写しの結果の全ての場合の値の型が、sort の位置 `σ` を持つ。 -/
def ReflectSlotOut.AtSlot (o : ReflectSlotOut) (σ : SortSlot) : Prop :=
  ∀ c ∈ o.cases, c.2.2.reflectSlot = σ

/-- 項の場合分けの全ての場合の値の型は、元の値の型である（真偽値の項の二つの場合も真偽値の型）。 -/
theorem reflectTermCases_type {g : Pred} {x : ReflectValue} : ∀ c ∈ reflectTermCases g x, c.2.2 = x.2 := by
  obtain ⟨t, a⟩ := x
  cases t with
  | none =>
    intro c hc
    simp only [reflectTermCases, List.mem_singleton] at hc
    subst hc; rfl
  | some t =>
    simp only [reflectTermCases]
    split
    · rename_i hb
      have ha : a = .sort .boolean := by simpa using hb
      intro c hc
      have hc := reflectLive_mem hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ha.symm
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc; rfl

/-- `.local i` の写しの結果の位置: 局所の対応の下で、型付けが文脈の位置 `i` から読む型（`E_Local` の型）の sort の
位置を、写しの全ての場合の値の型が持つ。 -/
theorem Expr.reflectCases?_local_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {i : Nat}
    {g : Guide} {o : ReflectSlotOut} {Γ : Ctx} {b : Ty} (hA : ReflectLocalsAgree Γ E.locals)
    (hb : (Γ[i]?).join = some b) (h : (Expr.local i).reflectCases? B E path g = some o) :
    o.AtSlot b.erase.reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨⟨t, a⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    obtain ⟨b', hb', hs⟩ := hA.of_local hx
    rw [hb'] at hb
    cases hb
    intro c hc
    rw [reflectTermCases_type c hc]
    simp only [ErasedTy.reflectSlot_erase]
    exact hs
  · cases h

/-- `.local i` の写しの結果の位置（型付けの検査器の版）: 局所の対応の下で、`E_Local` の節点の検査に通る型 `a` の sort の
位置を、写しの全ての場合の値の型が持つ（文脈と型の有限の支持の下で、検査の型の等しさ `resultEq` は型の等しさである）。 -/
theorem Expr.reflectCases?_local_atSlot_checked {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {hh : Hints}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {i : Nat} {g : Guide} {o : ReflectSlotOut}
    (hA : ReflectLocalsAgree Γ E.locals) (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ)
    (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' (.local i) a ε (.node .E_Local hh []) = true)
    (h : (Expr.local i).reflectCases? B E path g = some o) : o.AtSlot a.erase.reflectSlot := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i t ht
    simp only [Bool.and_eq_true, Check.resultEq] at hc
    have hta : t = a := (CheckCompare.rawTyEq_spec (hΓ i t ht) ha).mp hc.2.1
    subst hta
    exact Expr.reflectCases?_local_atSlot hA (by rw [ht]; rfl) h
  · simp at hc

/-! ### 写し自身が型を定める式の結果の位置 -/

theorem reflectPredCases_type {g P : Pred} : ∀ c ∈ reflectPredCases g P, c.2.2 = .sort .boolean := by
  intro c hc
  unfold reflectPredCases at hc
  have hc := reflectLive_mem hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- 直積の組から節点の項を作る写しの場合の値の型は、作った値の型である。 -/
theorem reflectCombineProd_atSlot {prod : List (Pred × List ReflectValue)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase} {σ : SortSlot}
    (hb : ∀ xs v, build xs = some v → v.2.reflectSlot = σ)
    (h : reflectCombineProd prod build = some cs) : ∀ c ∈ cs, c.2.2.reflectSlot = σ := by
  unfold reflectCombineProd at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, _, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
  rw [reflectTermCases_type c hc]
  exact hb xs v hv

theorem reflectCombine_atSlot {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase} {σ : SortSlot}
    (hb : ∀ xs v, build xs = some v → v.2.reflectSlot = σ)
    (h : reflectCombine children build = some cs) : ∀ c ∈ cs, c.2.2.reflectSlot = σ :=
  reflectCombineProd_atSlot hb h

/-- 述語を作る写しの場合の値の型は、真偽値である。 -/
theorem reflectCombinePred_type {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option Pred} {cs : List ReflectSlotCase}
    (h : reflectCombinePred children build = some cs) : ∀ c ∈ cs, c.2.2 = .sort .boolean := by
  unfold reflectCombinePred at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, _, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨P, _, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact reflectPredCases_type c hc

/-- `constE` の写しの結果の位置: 写しは全ての場合の値の型が注釈の型であることを確かめる。 -/
theorem Expr.reflectCases?_constE_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {t : Ty} {body : Expr} {g : Guide} {o : ReflectSlotOut}
    (h : (Expr.constE t body).reflectCases? B E path g = some o) : o.AtSlot t.erase.reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o', _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    intro c hc'
    rw [hc.1 c hc']
  · cases h

/-- `neg` の写しの結果の位置: 整数。 -/
theorem Expr.reflectCases?_neg_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {t : Ty} {x : Expr} {g : Guide} {o : ReflectSlotOut}
    (h : (Expr.neg t x).reflectCases? B E path g = some o) : o.AtSlot (ErasedTy.sort .integer).reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · split at h
    · cases h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc; rfl
    · obtain ⟨o', _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      refine reflectCombine_atSlot ?_ hcs
      intro xs v hv
      split at hv
      · split at hv
        · cases hv; rfl
        · cases hv
      · cases hv

/-- 列の式（`.list a es`）の写しの結果の位置: 要素の型の列。 -/
theorem Expr.reflectCases?_list_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {a : Ty} {es : Exprs} {g : Guide} {o : ReflectSlotOut}
    (h : (Expr.list a es).reflectCases? B E path g = some o) : o.AtSlot (ErasedTy.list a.erase).reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine reflectCombine_atSlot ?_ hcs
  intro xs v hv
  split at hv
  · cases hv; rfl
  · cases hv

/-! ### 子の結果をそのまま返す式 -/

theorem Expr.reflectCases?_paren {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {x : Expr}
    {g : Guide} {o : ReflectSlotOut} (h : (Expr.paren x).reflectCases? B E path g = some o) :
    ∃ gs, g.reflectChildren [.E_Paren] 1 = some gs ∧ x.reflectCases? B E path (reflectChild gs 0) = some o := by
  unfold Expr.reflectCases? at h
  exact Option.bind_eq_some_iff.mp h

theorem Expr.reflectCases?_returnE {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {t : Ty}
    {x : Expr} {g : Guide} {o : ReflectSlotOut} (h : (Expr.returnE t x).reflectCases? B E path g = some o) :
    ∃ gs, g.reflectChildren [.E_ReturnTail, .E_ReturnOther] 1 = some gs ∧
      x.reflectCases? B E path (reflectChild gs 0) = some o := by
  unfold Expr.reflectCases? at h
  exact Option.bind_eq_some_iff.mp h

theorem Expr.reflectCases?_block {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : Block}
    {g : Guide} {o : ReflectSlotOut} (h : (Expr.block b).reflectCases? B E path g = some o) :
    ∃ gs, g.reflectChildren [.E_Block] 1 = some gs ∧ b.reflectCases? B E path (reflectChild gs 0) = some o := by
  unfold Expr.reflectCases? at h
  exact Option.bind_eq_some_iff.mp h

/-! ### 論理の式と条件の式の結果の位置 -/

private theorem atSlot_predCases {o : ReflectSlotOut} {P : Pred} (ho : o.cases = reflectPredCases .truth P) :
    o.AtSlot (ErasedTy.sort .boolean).reflectSlot := by
  intro c hc
  rw [ho] at hc
  rw [reflectPredCases_type c hc]

/-- `not`・`and`・`or` の写しの結果の位置: 真偽値。 -/
theorem Expr.reflectCases?_not_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {x : Expr}
    {g : Guide} {o : ReflectSlotOut} (h : (Expr.not x).reflectCases? B E path g = some o) :
    o.AtSlot (ErasedTy.sort .boolean).reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact atSlot_predCases rfl

theorem Expr.reflectCases?_and_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {l r : Expr}
    {g : Guide} {o : ReflectSlotOut} (h : (Expr.and l r).reflectCases? B E path g = some o) :
    o.AtSlot (ErasedTy.sort .boolean).reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pr, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact atSlot_predCases (P := .and pl pr) rfl

theorem Expr.reflectCases?_or_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {l r : Expr}
    {g : Guide} {o : ReflectSlotOut} (h : (Expr.or l r).reflectCases? B E path g = some o) :
    o.AtSlot (ErasedTy.sort .boolean).reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pr, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact atSlot_predCases (P := .or pl pr) rfl

/-- 条件の式の二つの枝の結果を guard を付けて並べた結果は、二つの枝が同じ位置を持てば、その位置を持つ。 -/
theorem ReflectSlotOut.atSlot_guardedBranches {oy on : ReflectSlotOut} {p : Pred} {σ : SortSlot}
    (hy : oy.AtSlot σ) (hn : on.AtSlot σ) :
    ∀ c ∈ reflectLive (oy.cases.map (ReflectSlotCase.guarded p) ++ on.cases.map (ReflectSlotCase.guarded (reflectNot p))),
      c.2.2.reflectSlot = σ := by
  intro c hc
  have hc := reflectLive_mem hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact hy c' hc'
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact hn c' hc'

/-- `ite` の写しの結果の位置: 二つの枝の写しの結果が同じ位置を持てば、その位置を持つ。枝の仮定は、任意の経路と案内に
ついての一般の条件であり、本体の相互再帰で実際の枝の案内だけについて得た位置からは、そのまま満たせない（相互再帰では、
枝の写しの成功を取り出した所で、その枝の型付けの言明を当てる。`ReflectTypedSafe` の `Expr.ReflectTyped.ite`）。 -/
theorem Expr.reflectCases?_ite_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {c : Expr} {yes no : Block} {g : Guide} {o : ReflectSlotOut} {σ : SortSlot}
    (h : (Expr.ite c yes no).reflectCases? B E path g = some o)
    (hb : ∀ path' g' o', (yes.reflectCases? B E path' g' = some o' ∨ no.reflectCases? B E path' g' = some o') →
      o'.AtSlot σ) :
    o.AtSlot σ := by
  unfold Expr.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨oy, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨on, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ReflectSlotOut.atSlot_guardedBranches (hb _ _ _ (Or.inl hy)) (hb _ _ _ (Or.inr hn))

/-- 二項の式の写しの結果の位置: 比較は真偽値、算術は整数。 -/
theorem Expr.reflectCases?_binary_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {op : BinOp}
    {t : Ty} {l r : Expr} {g : Guide} {o : ReflectSlotOut}
    (h : (Expr.binary op t l r).reflectCases? B E path g = some o) :
    o.AtSlot (ErasedTy.sort (if (reflectComparison? op).isSome then .boolean else .integer)).reflectSlot := by
  unfold Expr.reflectCases? at h
  obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i heq
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [heq]
    intro c hc
    rw [reflectCombinePred_type hcs c hc]
    rfl
  all_goals (try (dsimp only at h; cases h; done))
  all_goals simp only [reflectComparison?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  all_goals
    split at h
    · cases h
  all_goals
    first
    | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
       refine reflectCombine_atSlot ?_ hcs
       intro xs v hv
       split at hv
       · split at hv
         · cases hv; rfl
         · cases hv
       · cases hv)
    | skip
  all_goals
    split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; (try dsimp only at h); obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h; refine reflectCombine_atSlot ?_ hcs; intro xs v hv; split at hv <;> (try split at hv) <;> first | (cases hv; done) | (cases hv; rfl))
      | (split at h <;> first
          | (cases h; done)
          | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; (try dsimp only at h); obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h; refine reflectCombine_atSlot ?_ hcs; intro xs v hv; split at hv <;> (try split at hv) <;> first | (cases hv; done) | (cases hv; rfl)))

/-! ### ブロックの結果の位置 -/

theorem Block.reflectCases?_empty_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {g : Guide} {o : ReflectSlotOut} (h : Block.empty.reflectCases? B E path g = some o) :
    o.AtSlot (ErasedTy.sort .unit).reflectSlot := by
  unfold Block.reflectCases? at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc; rfl

theorem Block.reflectCases?_lastBind_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {k : BindKind} {t : Ty} {e : Expr} {g : Guide} {o : ReflectSlotOut}
    (h : (Block.lastBind k t e).reflectCases? B E path g = some o) : o.AtSlot (ErasedTy.sort .unit).reflectSlot := by
  unfold Block.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem Block.reflectCases?_lastDiscard_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {e : Expr} {g : Guide} {o : ReflectSlotOut}
    (h : (Block.lastDiscard e).reflectCases? B E path g = some o) : o.AtSlot (ErasedTy.sort .unit).reflectSlot := by
  unfold Block.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem Block.reflectCases?_last {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr}
    {g : Guide} {o : ReflectSlotOut} (h : (Block.last e).reflectCases? B E path g = some o) :
    ∃ gs, g.reflectChildren [.B_Last] 1 = some gs ∧ e.reflectCases? B E path (reflectChild gs 0) = some o := by
  unfold Block.reflectCases? at h
  exact Option.bind_eq_some_iff.mp h

/-- `bind` の結果の位置: 束縛する式の各場合について、その項を積んだ続きの写しの結果が同じ位置を持てば、その位置を持つ。
続きの仮定は、任意の項・経路・案内についての一般の条件であり、実際の続きの案内と積んだ環境だけについて得た位置からは、
そのまま満たせない（相互再帰では `Block.ReflectTyped.bind` の形で、実際の場合ごとに続きの言明を当てる）。続きの環境は、
束縛する式の値の型でなく注釈の型 `t` を積む。 -/
theorem Block.reflectCases?_bind_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {k : BindKind} {t : Ty} {e : Expr} {rest : Block} {g : Guide} {o : ReflectSlotOut} {σ : SortSlot}
    (h : (Block.bind k t e rest).reflectCases? B E path g = some o)
    (hr : ∀ te path' g' o', rest.reflectCases? B (E.push te t) path' g' = some o' → o'.AtSlot σ) :
    o.AtSlot σ := by
  unfold Block.reflectCases? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨gc, te, _⟩, _, hl'⟩ := reflectMapM_mem hrs l hl
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hl'
  have hc := reflectLive_mem hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact hr te _ _ o' ho' c' hc'

/-! ### 腕の列の結果の位置 -/

/-- 腕の本体の列。 -/
def Arms.reflectBodies : Arms → List Block
  | .nil => []
  | .cons _ _ body rest => body :: rest.reflectBodies

/-- 腕の列の結果の位置: 各腕の本体の写しの結果が同じ位置を持てば、腕の列の写しの結果はその位置を持つ。本体の仮定は、
任意の環境・経路・案内についての一般の条件であり、実際に選んだパターンの束縛を積んだ環境と腕の案内だけについて得た位置
からは、そのまま満たせない（別の環境では、同じ本体の局所の参照が別の型の値を返す）。選択肢の束縛と guard は位置に
関わらない。 -/
theorem Arms.reflectCases?_atSlot {B : ReflectBodyEnv} {σ : SortSlot} :
    (arms : Arms) → (E : ReflectTermEnv) → (path : List Pred) → (s : Option Term) → (a : Ty) → (excl : Pred) →
    (g : Guide) → (o : ReflectSlotOut) →
    (∀ b ∈ arms.reflectBodies, ∀ E' path' g' o', b.reflectCases? B E' path' g' = some o' → o'.AtSlot σ) →
    arms.reflectCases? B E path s a excl g = some o → o.AtSlot σ
  | .nil, _, _, _, _, _, _, _, _, h => by
      unfold Arms.reflectCases? at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc; cases hc
  | .cons alts none body rest, E, path, s, a, excl, g, o, hb, h => by
      have hbody : ∀ E' path' g' o', body.reflectCases? B E' path' g' = some o' → o'.AtSlot σ :=
        hb body (by simp [Arms.reflectBodies])
      have hrest : ∀ b ∈ rest.reflectBodies, ∀ E' path' g' o', b.reflectCases? B E' path' g' = some o' → o'.AtSlot σ :=
        fun b hb' => hb b (by simp [Arms.reflectBodies, hb'])
      unfold Arms.reflectCases? at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨ob, hob, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · have hc := reflectLive_mem hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hbody _ _ _ ob hob c' hc'
        · exact Arms.reflectCases?_atSlot rest E path s a _ _ orest hrest horest c hc
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
          obtain ⟨_, _, hr'⟩ := reflectMapM_mem hrs r hr
          obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hr'
          have hc := reflectLive_mem hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hbody _ _ _ ob hob c' hc'
        · exact Arms.reflectCases?_atSlot rest E path s a _ _ orest hrest horest c hc
  | .cons alts (some ge) body rest, E, path, s, a, excl, g, o, hb, h => by
      have hbody : ∀ E' path' g' o', body.reflectCases? B E' path' g' = some o' → o'.AtSlot σ :=
        hb body (by simp [Arms.reflectBodies])
      have hrest : ∀ b ∈ rest.reflectBodies, ∀ E' path' g' o', b.reflectCases? B E' path' g' = some o' → o'.AtSlot σ :=
        fun b hb' => hb b (by simp [Arms.reflectBodies, hb'])
      unfold Arms.reflectCases? at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ob, hob, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · have hc := reflectLive_mem hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hbody _ _ _ ob hob c' hc'
        · exact Arms.reflectCases?_atSlot rest E path s a _ _ orest hrest horest c hc
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
          obtain ⟨_, _, hr'⟩ := reflectMapM_mem hrs r hr
          obtain ⟨_, _, hr'⟩ := Option.bind_eq_some_iff.mp hr'
          obtain ⟨_, _, hr'⟩ := Option.bind_eq_some_iff.mp hr'
          obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp hr'
          have hc := reflectLive_mem hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hbody _ _ _ ob hob c' hc'
        · exact Arms.reflectCases?_atSlot rest E path s a _ _ orest hrest horest c hc

/-- `match` の結果の位置: 照合する値の各場合について、その項を積んだ腕の列の写しの結果が同じ位置を持てば、その位置を持つ。
腕の列の仮定は、任意の環境・照合する値・案内についての一般の条件であり、実際の照合する値の場合と腕の案内だけについて得た
位置からは、そのまま満たせない。 -/
theorem Expr.reflectCases?_matchE_atSlot {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : Ty}
    {s : Expr} {arms : Arms} {g : Guide} {o : ReflectSlotOut} {σ : SortSlot}
    (h : (Expr.matchE b s arms).reflectCases? B E path g = some o)
    (ha : ∀ E' path' st a ga o', arms.reflectCases? B E' path' st a .truth ga = some o' → o'.AtSlot σ) :
    o.AtSlot σ := by
  unfold Expr.reflectCases? at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨_, _, hl'⟩ := reflectMapM_mem hrs l hl
    obtain ⟨oa, hoa, rfl⟩ := Option.map_eq_some_iff.mp hl'
    have hc := reflectLive_mem hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact ha _ _ _ _ _ oa hoa c' hc'
  · cases h

/-! ### 結果の位置から、積んだ環境の安全へ -/

/-- 束縛する式の写しの結果が安全で、注釈の型 `t` の sort の位置を持てば、各場合の項を `t` で積んだ環境は安全である
（`bind` の続き、`match` の腕の前に積む環境）。 -/
theorem ReflectTermEnv.Safe.push_cases {S : List SortSlot} {E : ReflectTermEnv} {o : ReflectSlotOut} {t : Ty}
    (hE : E.Safe S) (ho : ReflectSlotOut.Safe S o) (hat : o.AtSlot t.erase.reflectSlot) :
    ∀ c ∈ o.cases, (E.push c.2.1 t).Safe S :=
  fun c hc => hE.push_of_slot (ho.1 c hc).2 (hat c hc)

end Surface

end Benitoite.Release.Refinement
