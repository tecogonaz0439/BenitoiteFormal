import Benitoite.Release.Refinement.Surface.ReflectFragment
import Benitoite.Release.Refinement.RangeScope
import Benitoite.Release.Refinement.Context

/-!
# 論理に入る型から範囲の変数を消す

`@reflect` の関数は範囲の引数を持てる。写しは呼出しの範囲の実引数を捨てるので、定義の表の行の型（引数・結果と、停止の
義務の型引数）に宣言の範囲の変数が残ると、表の中では束縛の無い範囲の変数になる。`Ty.eraseRanges` は、型の範囲の添字の
範囲の変数（`rvar`）だけを閉じた Top（`RangeIx.top`）に替え、閉じた範囲（`fixed`）は変えない。

- 効果の原子: 範囲の変数を添字に持つ名前の原子を落とす（所属を偽にする）。Top の原子に替える形は、元の効果が
  範囲の変数の原子を持つかを有限に判定できないので採らない。効果の整形式（`Eff.WF`）は原子を読まない。
- 効果の失敗の型: 全ての型の範囲の添字が閉じていれば（`rangeIxClosedTys`）そのまま残し、そうでなければ列を空にする。
  型ごとに範囲を消すと、失敗の型の列の整列と重複の除去（`Eff.Canonical`）が崩れうるためである。
  `rangeIxClosedTys` は型の範囲の添字だけを読み、効果の原子を読まない。そのため、残した失敗の型の中に関数の型が
  あり、その効果が範囲の変数を添字に持つ原子を持つと（例えば失敗の型 `() -> Unit uses {E[R]}`）、その原子は消えずに
  残る。範囲を消した型は整形式（`Ty.wf_eraseRanges` の `Ty.WF 0`。整形式は効果の原子を読まない）だが、全ての型 `a` に
  ついて `(Ty.eraseRanges a).RangesScoped 0` が成り立つとは限らない。
- 範囲の変数の無い型（`Ty.RangesScoped 0`）では恒等であり、閉じた経路の関数の表の行は変わらない。

範囲を消した型は、論理の sort・篩の述語・閉じた形成（`Ty.WF 0`）の担い手にとどめ、実行時の値の型付けに使わない
（実行時の値の範囲は、呼出しの範囲の実引数で具体化した宣言の型で読む）。
-/

namespace Benitoite.Release.Refinement

open Order

/-- 範囲の添字の範囲の変数を Top に替える。閉じた範囲は変えない。 -/
def RangeIx.eraseRanges : RangeIx → RangeIx
  | .fixed r => .fixed r
  | .rvar _ => RangeIx.top

/-- 範囲の添字が閉じた範囲か。 -/
def RangeIx.closedB : RangeIx → Bool
  | .fixed _ => true
  | .rvar _ => false

/-- 範囲の変数を添字に持つ名前の原子を落とす。 -/
def eraseRangeAtoms (a : Atom → Bool) : Atom → Bool
  | .name l (.fixed r) => a (.name l (.fixed r))
  | .name _ (.rvar _) => false
  | .rho i => a (.rho i)

mutual
  /-- 型の全ての範囲の添字が閉じた範囲か（効果の原子は読まない。`Ty.WF` と同じ範囲を見る）。 -/
  def Ty.rangeIxClosed : Ty → Bool
    | .base _ => true
    | .opaque _ ix => ix.closedB
    | .data _ as => rangeIxClosedTys as
    | .list a => a.rangeIxClosed
    | .fn _ ps r e => rangeIxClosedTys ps && r.rangeIxClosed && Eff.rangeIxClosed e
    | .tvar _ => true
    | .reference a => a.rangeIxClosed
    | .lazy a => a.rangeIxClosed
    | .cont b t e => b.rangeIxClosed && t.rangeIxClosed && Eff.rangeIxClosed e
    | .map a b => a.rangeIxClosed && b.rangeIxClosed
    | .set a => a.rangeIxClosed
    | .bytes => true
    | .dict _ a => a.rangeIxClosed
    | .tapp _ as => rangeIxClosedTys as
    | .ctor _ => true
    | .refined a _ => a.rangeIxClosed
    | .dependentFn t => Tel.rangeIxClosed t
    | .external _ as => rangeIxClosedTys as
    | .scoped _ _ ix => ix.closedB
    | .pathBases => true
    | .scopePattern _ => true
  def Tel.rangeIxClosed : Tel → Bool
    | .done r e => r.rangeIxClosed && Eff.rangeIxClosed e
    | .param _ a t => a.rangeIxClosed && Tel.rangeIxClosed t
  def rangeIxClosedTys : List Ty → Bool
    | [] => true
    | a :: as => a.rangeIxClosed && rangeIxClosedTys as
  def Eff.rangeIxClosed : Eff → Bool
    | .mk _ fs => rangeIxClosedTys fs
end

mutual
  /-- 型の範囲の添字の範囲の変数を Top に替え、効果の範囲の変数の原子を落とす。 -/
  def Ty.eraseRanges : Ty → Ty
    | .base b => .base b
    | .opaque o ix => .opaque o ix.eraseRanges
    | .data d as => .data d (Ty.eraseRangesTys as)
    | .list a => .list a.eraseRanges
    | .fn ns ps r e => .fn ns (Ty.eraseRangesTys ps) r.eraseRanges (Eff.eraseRanges e)
    | .tvar i => .tvar i
    | .reference a => .reference a.eraseRanges
    | .lazy a => .lazy a.eraseRanges
    | .cont b t e => .cont b.eraseRanges t.eraseRanges (Eff.eraseRanges e)
    | .map a b => .map a.eraseRanges b.eraseRanges
    | .set a => .set a.eraseRanges
    | .bytes => .bytes
    | .dict cl a => .dict cl a.eraseRanges
    | .tapp i as => .tapp i (Ty.eraseRangesTys as)
    | .ctor φ => .ctor φ
    | .refined a p => .refined a.eraseRanges p
    | .dependentFn t => .dependentFn (Tel.eraseRanges t)
    | .external id as => .external id (Ty.eraseRangesTys as)
    | .scoped o k ix => .scoped o k ix.eraseRanges
    | .pathBases => .pathBases
    | .scopePattern k => .scopePattern k
  def Tel.eraseRanges : Tel → Tel
    | .done r e => .done r.eraseRanges (Eff.eraseRanges e)
    | .param n a t => .param n a.eraseRanges (Tel.eraseRanges t)
  def Ty.eraseRangesTys : List Ty → List Ty
    | [] => []
    | a :: as => a.eraseRanges :: Ty.eraseRangesTys as
  /-- 効果の範囲の変数の原子を落とし、範囲の添字が閉じていない失敗の型があれば失敗の型の列を空にする。 -/
  def Eff.eraseRanges : Eff → Eff
    | .mk a fs => .mk (eraseRangeAtoms a) (if rangeIxClosedTys fs then fs else [])
end

/-- 停止の義務の型引数から範囲の変数を消す。 -/
def MetricObligation.eraseRanges (o : MetricObligation) : MetricObligation :=
  { o with typeArgs := o.typeArgs.map Ty.eraseRanges }

@[simp] theorem Ty.eraseRangesTys_eq_map (as : List Ty) : Ty.eraseRangesTys as = as.map Ty.eraseRanges := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [Ty.eraseRangesTys, List.map_cons, ih]

theorem rangeIxClosedTys_eq_all (as : List Ty) : rangeIxClosedTys as = as.all Ty.rangeIxClosed := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [rangeIxClosedTys, List.all_cons, ih]

/-! ## 論理が読む性質の保存 -/

theorem Ty.sort?_eraseRanges : (a : Ty) → a.eraseRanges.sort? = a.sort?
  | .refined a _ => Ty.sort?_eraseRanges a
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .list _ | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl

theorem Ty.sortSlot_eraseRanges (a : Ty) : a.eraseRanges.sortSlot = a.sortSlot := by
  simp only [Ty.sortSlot, Ty.sort?_eraseRanges]

theorem Ty.reflectSlot_eraseRanges : (a : Ty) → a.eraseRanges.reflectSlot = a.reflectSlot
  | .refined a _ => Ty.reflectSlot_eraseRanges a
  | .tvar _ => rfl
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .list _ | .fn .. | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl

theorem Ty.refinementPredicates_eraseRanges : (a : Ty) → a.eraseRanges.refinementPredicates = a.refinementPredicates
  | .refined a p => by
      show a.eraseRanges.refinementPredicates ++ p.conjuncts = a.refinementPredicates ++ p.conjuncts
      rw [Ty.refinementPredicates_eraseRanges a]
  | .base _ | .opaque .. | .data .. | .list _ | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl

theorem Ty.core_eraseRanges : (a : Ty) → a.eraseRanges.core = a.core.eraseRanges
  | .refined a _ => Ty.core_eraseRanges a
  | .base _ | .opaque .. | .data .. | .list _ | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl

theorem Ty.carrierFacts_eraseRanges (a : Ty) : a.eraseRanges.carrierFacts = a.carrierFacts := by
  unfold Ty.carrierFacts
  rw [Ty.core_eraseRanges]
  generalize a.core = c
  cases c <;> rfl

theorem Ty.notContCore_eraseRanges (a : Ty) : a.eraseRanges.NotContCore ↔ a.NotContCore := by
  show (∀ b t e, a.eraseRanges.core ≠ .cont b t e) ↔ (∀ b t e, a.core ≠ .cont b t e)
  rw [Ty.core_eraseRanges]
  generalize a.core = c
  cases c with
  | cont b t e =>
    exact ⟨fun h => (h b.eraseRanges t.eraseRanges (Eff.eraseRanges e) rfl).elim, fun h => (h b t e rfl).elim⟩
  | _ => constructor <;> intro _ b t e h <;> simp [Ty.eraseRanges] at h

theorem Ty.ordinary_eraseRanges (a : Ty) : a.eraseRanges.Ordinary ↔ a.Ordinary :=
  Ty.notContCore_eraseRanges a

theorem Ty.assume_eraseRanges (a : Ty) : a.eraseRanges.assume = a.assume := by
  by_cases ho : a.Ordinary
  · rw [Ty.assume_eq_carrier_append ((Ty.ordinary_eraseRanges a).mpr ho), Ty.assume_eq_carrier_append ho,
      Ty.carrierFacts_eraseRanges, Ty.refinementPredicates_eraseRanges]
  · rw [Ty.assume_eq_nil ho, Ty.assume_eq_nil (fun h => ho ((Ty.ordinary_eraseRanges a).mp h))]

theorem Ty.reflectScalar_eraseRanges (a : Ty) : a.eraseRanges.reflectScalar = a.reflectScalar := by
  simp only [Ty.reflectScalar, Ty.reflectSlot_eraseRanges]

theorem Ty.reflectInteger_eraseRanges (a : Ty) : a.eraseRanges.reflectInteger = a.reflectInteger := by
  simp only [Ty.reflectInteger, Ty.reflectSlot_eraseRanges]

/-! ## 範囲の変数の無い型では恒等 -/

private theorem RangeIx.eraseRanges_of_bound : (ix : RangeIx) → ix.Bound 0 → ix.eraseRanges = ix
  | .fixed _, _ => rfl
  | .rvar i, h => absurd h (Nat.not_lt_zero i)

private theorem RangeIx.closedB_of_bound : (ix : RangeIx) → ix.Bound 0 → ix.closedB = true
  | .fixed _, _ => rfl
  | .rvar i, h => absurd h (Nat.not_lt_zero i)

mutual
  theorem Ty.rangeIxClosed_of_rangesScoped : (a : Ty) → a.RangesScoped 0 → a.rangeIxClosed = true
    | .base _, _ | .tvar _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ => rfl
    | .opaque _ ix, h => RangeIx.closedB_of_bound ix h
    | .scoped _ _ ix, h => RangeIx.closedB_of_bound ix h
    | .data _ as, h => rangeIxClosedTys_of_rangesScoped as h
    | .tapp _ as, h => rangeIxClosedTys_of_rangesScoped as h
    | .external _ as, h => rangeIxClosedTys_of_rangesScoped as h
    | .list a, h => Ty.rangeIxClosed_of_rangesScoped a h
    | .reference a, h => Ty.rangeIxClosed_of_rangesScoped a h
    | .lazy a, h => Ty.rangeIxClosed_of_rangesScoped a h
    | .set a, h => Ty.rangeIxClosed_of_rangesScoped a h
    | .dict _ a, h => Ty.rangeIxClosed_of_rangesScoped a h
    | .refined a _, h => Ty.rangeIxClosed_of_rangesScoped a h
    | .map a b, h => by
        show (a.rangeIxClosed && b.rangeIxClosed) = true
        rw [Ty.rangeIxClosed_of_rangesScoped a h.1, Ty.rangeIxClosed_of_rangesScoped b h.2]; rfl
    | .fn _ ps r e, h => by
        show (rangeIxClosedTys ps && r.rangeIxClosed && Eff.rangeIxClosed e) = true
        rw [rangeIxClosedTys_of_rangesScoped ps h.1, Ty.rangeIxClosed_of_rangesScoped r h.2.1,
          Eff.rangeIxClosed_of_rangesScoped e h.2.2]; rfl
    | .cont b t e, h => by
        show (b.rangeIxClosed && t.rangeIxClosed && Eff.rangeIxClosed e) = true
        rw [Ty.rangeIxClosed_of_rangesScoped b h.1, Ty.rangeIxClosed_of_rangesScoped t h.2.1,
          Eff.rangeIxClosed_of_rangesScoped e h.2.2]; rfl
    | .dependentFn t, h => Tel.rangeIxClosed_of_rangesScoped t h
  theorem Tel.rangeIxClosed_of_rangesScoped : (t : Tel) → t.RangesScoped 0 → t.rangeIxClosed = true
    | .done r e, h => by
        show (r.rangeIxClosed && Eff.rangeIxClosed e) = true
        rw [Ty.rangeIxClosed_of_rangesScoped r h.1, Eff.rangeIxClosed_of_rangesScoped e h.2]; rfl
    | .param _ a t, h => by
        show (a.rangeIxClosed && Tel.rangeIxClosed t) = true
        rw [Ty.rangeIxClosed_of_rangesScoped a h.1, Tel.rangeIxClosed_of_rangesScoped t h.2]; rfl
  theorem rangeIxClosedTys_of_rangesScoped : (as : List Ty) → rangesScopedTypes 0 as → rangeIxClosedTys as = true
    | [], _ => rfl
    | a :: as, h => by
        show (a.rangeIxClosed && rangeIxClosedTys as) = true
        rw [Ty.rangeIxClosed_of_rangesScoped a h.1, rangeIxClosedTys_of_rangesScoped as h.2]; rfl
  theorem Eff.rangeIxClosed_of_rangesScoped : (e : Eff) → Eff.RangesScoped 0 e → Eff.rangeIxClosed e = true
    | .mk _ fs, h => rangeIxClosedTys_of_rangesScoped fs h.2
end

private theorem eraseRangeAtoms_of_scoped {a : Atom → Bool}
    (h : ∀ name ix, a (.name name ix) = true → ix.Bound 0) : eraseRangeAtoms a = a := by
  funext x
  rcases x with ⟨l, (r | i)⟩ | i
  · rfl
  · show false = a (.name l (.rvar i))
    cases ha : a (.name l (.rvar i))
    · rfl
    · exact absurd (h _ _ ha) (Nat.not_lt_zero i)
  · rfl

mutual
  /-- 範囲の変数の無い型では、範囲を消しても変わらない。 -/
  theorem Ty.eraseRanges_of_rangesScoped : (a : Ty) → a.RangesScoped 0 → a.eraseRanges = a
    | .base _, _ | .tvar _, _ | .bytes, _ | .ctor _, _ | .pathBases, _ | .scopePattern _, _ => rfl
    | .opaque o ix, h => by
        show Ty.opaque o ix.eraseRanges = _; rw [RangeIx.eraseRanges_of_bound ix h]
    | .scoped o k ix, h => by
        show Ty.scoped o k ix.eraseRanges = _; rw [RangeIx.eraseRanges_of_bound ix h]
    | .data d as, h => by
        show Ty.data d (Ty.eraseRangesTys as) = _; rw [Ty.eraseRangesTys_of_rangesScoped as h]
    | .tapp i as, h => by
        show Ty.tapp i (Ty.eraseRangesTys as) = _; rw [Ty.eraseRangesTys_of_rangesScoped as h]
    | .external x as, h => by
        show Ty.external x (Ty.eraseRangesTys as) = _; rw [Ty.eraseRangesTys_of_rangesScoped as h]
    | .list a, h => by show Ty.list a.eraseRanges = _; rw [Ty.eraseRanges_of_rangesScoped a h]
    | .reference a, h => by show Ty.reference a.eraseRanges = _; rw [Ty.eraseRanges_of_rangesScoped a h]
    | .lazy a, h => by show Ty.lazy a.eraseRanges = _; rw [Ty.eraseRanges_of_rangesScoped a h]
    | .set a, h => by show Ty.set a.eraseRanges = _; rw [Ty.eraseRanges_of_rangesScoped a h]
    | .dict cl a, h => by show Ty.dict cl a.eraseRanges = _; rw [Ty.eraseRanges_of_rangesScoped a h]
    | .refined a p, h => by show Ty.refined a.eraseRanges p = _; rw [Ty.eraseRanges_of_rangesScoped a h]
    | .map a b, h => by
        show Ty.map a.eraseRanges b.eraseRanges = _
        rw [Ty.eraseRanges_of_rangesScoped a h.1, Ty.eraseRanges_of_rangesScoped b h.2]
    | .fn ns ps r e, h => by
        show Ty.fn ns (Ty.eraseRangesTys ps) r.eraseRanges (Eff.eraseRanges e) = _
        rw [Ty.eraseRangesTys_of_rangesScoped ps h.1, Ty.eraseRanges_of_rangesScoped r h.2.1,
          Eff.eraseRanges_of_rangesScoped e h.2.2]
    | .cont b t e, h => by
        show Ty.cont b.eraseRanges t.eraseRanges (Eff.eraseRanges e) = _
        rw [Ty.eraseRanges_of_rangesScoped b h.1, Ty.eraseRanges_of_rangesScoped t h.2.1,
          Eff.eraseRanges_of_rangesScoped e h.2.2]
    | .dependentFn t, h => by
        show Ty.dependentFn (Tel.eraseRanges t) = _; rw [Tel.eraseRanges_of_rangesScoped t h]
  theorem Tel.eraseRanges_of_rangesScoped : (t : Tel) → t.RangesScoped 0 → Tel.eraseRanges t = t
    | .done r e, h => by
        show Tel.done r.eraseRanges (Eff.eraseRanges e) = _
        rw [Ty.eraseRanges_of_rangesScoped r h.1, Eff.eraseRanges_of_rangesScoped e h.2]
    | .param n a t, h => by
        show Tel.param n a.eraseRanges (Tel.eraseRanges t) = _
        rw [Ty.eraseRanges_of_rangesScoped a h.1, Tel.eraseRanges_of_rangesScoped t h.2]
  theorem Ty.eraseRangesTys_of_rangesScoped : (as : List Ty) → rangesScopedTypes 0 as → Ty.eraseRangesTys as = as
    | [], _ => rfl
    | a :: as, h => by
        show a.eraseRanges :: Ty.eraseRangesTys as = _
        rw [Ty.eraseRanges_of_rangesScoped a h.1, Ty.eraseRangesTys_of_rangesScoped as h.2]
  theorem Eff.eraseRanges_of_rangesScoped : (e : Eff) → Eff.RangesScoped 0 e → Eff.eraseRanges e = e
    | .mk a fs, h => by
        show EffR.mk (eraseRangeAtoms a) (if rangeIxClosedTys fs then fs else []) = _
        rw [eraseRangeAtoms_of_scoped h.1]
        simp only [rangeIxClosedTys_of_rangesScoped fs h.2, ↓reduceIte]
end

/-! ## 範囲を消した型の整形式 -/

private theorem RangeIx.wf_zero_of_closedB {nr : Nat} : (ix : RangeIx) → ix.closedB = true → ix.WF nr → ix.WF 0
  | .fixed _, _, h => h
  | .rvar _, hc, _ => by simp [RangeIx.closedB] at hc

private theorem RangeIx.wf_eraseRanges {nr : Nat} : (ix : RangeIx) → ix.WF nr → ix.eraseRanges.WF 0
  | .fixed _, h => h
  | .rvar _, _ => ⟨RangeExpr.top_wf, RangeExpr.top_canonical⟩

mutual
  /-- 範囲の添字が閉じた型の整形式は、範囲の変数の個数によらない。 -/
  theorem Ty.wf_zero_of_rangeIxClosed {nr nt nv : Nat} :
      (a : Ty) → a.rangeIxClosed = true → a.WF nr nt nv → a.WF 0 nt nv
    | .base _, _, h | .tvar _, _, h | .bytes, _, h | .ctor _, _, h | .pathBases, _, h | .scopePattern _, _, h => h
    | .opaque _ ix, hc, h => RangeIx.wf_zero_of_closedB ix hc h
    | .scoped _ _ ix, hc, h => RangeIx.wf_zero_of_closedB ix hc h
    | .data _ as, hc, h => Ty.wfList_zero_of_rangeIxClosed as hc h
    | .external _ as, hc, h => Ty.wfList_zero_of_rangeIxClosed as hc h
    | .tapp _ as, hc, h => ⟨h.1, Ty.wfList_zero_of_rangeIxClosed as hc h.2⟩
    | .list a, hc, h => Ty.wf_zero_of_rangeIxClosed a hc h
    | .reference a, hc, h => Ty.wf_zero_of_rangeIxClosed a hc h
    | .lazy a, hc, h => Ty.wf_zero_of_rangeIxClosed a hc h
    | .set a, hc, h => Ty.wf_zero_of_rangeIxClosed a hc h
    | .dict _ a, hc, h => Ty.wf_zero_of_rangeIxClosed a hc h
    | .refined a _, hc, h => ⟨Ty.wf_zero_of_rangeIxClosed a hc h.1, h.2.1, h.2.2⟩
    | .map a b, hc, h => by
        have hc' : a.rangeIxClosed = true ∧ b.rangeIxClosed = true := Bool.and_eq_true_iff.mp hc
        exact ⟨Ty.wf_zero_of_rangeIxClosed a hc'.1 h.1, Ty.wf_zero_of_rangeIxClosed b hc'.2 h.2⟩
    | .fn _ ps r e, hc, h => by
        have hc' : (rangeIxClosedTys ps = true ∧ r.rangeIxClosed = true) ∧ Eff.rangeIxClosed e = true := by
          simpa only [Ty.rangeIxClosed, Bool.and_eq_true] using hc
        exact ⟨h.1, Ty.wfList_zero_of_rangeIxClosed ps hc'.1.1 h.2.1,
          Ty.wf_zero_of_rangeIxClosed r hc'.1.2 h.2.2.1, Eff.wf_zero_of_rangeIxClosed e hc'.2 h.2.2.2.1, h.2.2.2.2⟩
    | .cont b t e, hc, h => by
        have hc' : (b.rangeIxClosed = true ∧ t.rangeIxClosed = true) ∧ Eff.rangeIxClosed e = true := by
          simpa only [Ty.rangeIxClosed, Bool.and_eq_true] using hc
        exact ⟨Ty.wf_zero_of_rangeIxClosed b hc'.1.1 h.1, Ty.wf_zero_of_rangeIxClosed t hc'.1.2 h.2.1,
          Eff.wf_zero_of_rangeIxClosed e hc'.2 h.2.2.1, h.2.2.2⟩
    | .dependentFn t, hc, h => Tel.wf_zero_of_rangeIxClosed t hc h
  theorem Tel.wf_zero_of_rangeIxClosed {nr nt nv : Nat} :
      (t : Tel) → t.rangeIxClosed = true → t.WF nr nt nv → t.WF 0 nt nv
    | .done r e, hc, h => by
        have hc' : r.rangeIxClosed = true ∧ Eff.rangeIxClosed e = true := Bool.and_eq_true_iff.mp hc
        exact ⟨Ty.wf_zero_of_rangeIxClosed r hc'.1 h.1, Eff.wf_zero_of_rangeIxClosed e hc'.2 h.2.1, h.2.2⟩
    | .param _ a t, hc, h => by
        have hc' : a.rangeIxClosed = true ∧ Tel.rangeIxClosed t = true := Bool.and_eq_true_iff.mp hc
        exact ⟨Ty.wf_zero_of_rangeIxClosed a hc'.1 h.1, Tel.wf_zero_of_rangeIxClosed t hc'.2 h.2⟩
  theorem Ty.wfList_zero_of_rangeIxClosed {nr nt nv : Nat} :
      (as : List Ty) → rangeIxClosedTys as = true → Ty.WFList nr nt nv as → Ty.WFList 0 nt nv as
    | [], _, _ => trivial
    | a :: as, hc, h => by
        have hc' : a.rangeIxClosed = true ∧ rangeIxClosedTys as = true := Bool.and_eq_true_iff.mp hc
        exact ⟨Ty.wf_zero_of_rangeIxClosed a hc'.1 h.1, Ty.wfList_zero_of_rangeIxClosed as hc'.2 h.2⟩
  theorem Eff.wf_zero_of_rangeIxClosed {nr nt nv : Nat} :
      (e : Eff) → Eff.rangeIxClosed e = true → Eff.WF nr nt nv e → Eff.WF 0 nt nv e
    | .mk _ fs, hc, h => Ty.wfList_zero_of_rangeIxClosed fs hc h
end

/-- 範囲を消した効果の正規形は、元の効果の正規形から従う。 -/
theorem Eff.canonical_eraseRanges : (e : Eff) → Eff.Canonical e → Eff.Canonical (Eff.eraseRanges e)
  | .mk a fs, h => by
      unfold Eff.Canonical at h ⊢
      simp only [Eff.eraseRanges, Eff.norm] at h ⊢
      split
      · have h' : sortUnique tyCompare (Ty.normTys fs) = fs := (EffR.mk.inj h).2
        rw [h']
      · rfl

theorem Eff.wf_eraseRanges {nr nt nv : Nat} : (e : Eff) → Eff.WF nr nt nv e → Eff.WF 0 nt nv (Eff.eraseRanges e)
  | .mk _ fs, h => by
      show Ty.WFList 0 nt nv (if rangeIxClosedTys fs then fs else [])
      split
      · exact Ty.wfList_zero_of_rangeIxClosed fs ‹_› h
      · trivial

mutual
  /-- 範囲を消した型は、範囲の変数の無い文脈で整形式である。 -/
  theorem Ty.wf_eraseRanges {nr nt nv : Nat} : (a : Ty) → a.WF nr nt nv → a.eraseRanges.WF 0 nt nv
    | .base _, h | .tvar _, h | .bytes, h | .ctor _, h | .pathBases, h | .scopePattern _, h => h
    | .opaque _ ix, h => RangeIx.wf_eraseRanges ix h
    | .scoped _ _ ix, h => RangeIx.wf_eraseRanges ix h
    | .data _ as, h => Ty.wfList_eraseRanges as h
    | .external _ as, h => Ty.wfList_eraseRanges as h
    | .tapp _ as, h => ⟨h.1, Ty.wfList_eraseRanges as h.2⟩
    | .list a, h => Ty.wf_eraseRanges a h
    | .reference a, h => Ty.wf_eraseRanges a h
    | .lazy a, h => Ty.wf_eraseRanges a h
    | .set a, h => Ty.wf_eraseRanges a h
    | .dict _ a, h => Ty.wf_eraseRanges a h
    | .refined a _, h => ⟨Ty.wf_eraseRanges a h.1, h.2.1, (Ty.notContCore_eraseRanges a).mpr h.2.2⟩
    | .map a b, h => ⟨Ty.wf_eraseRanges a h.1, Ty.wf_eraseRanges b h.2⟩
    | .fn ns ps r e, h => by
        refine ⟨⟨?_, h.1.2⟩, Ty.wfList_eraseRanges ps h.2.1, Ty.wf_eraseRanges r h.2.2.1,
          Eff.wf_eraseRanges e h.2.2.2.1, Eff.canonical_eraseRanges e h.2.2.2.2⟩
        rw [Ty.eraseRangesTys_eq_map, List.length_map]; exact h.1.1
    | .cont b t e, h => ⟨Ty.wf_eraseRanges b h.1, Ty.wf_eraseRanges t h.2.1,
        Eff.wf_eraseRanges e h.2.2.1, Eff.canonical_eraseRanges e h.2.2.2⟩
    | .dependentFn t, h => Tel.wf_eraseRanges t h
  theorem Tel.wf_eraseRanges {nr nt nv : Nat} : (t : Tel) → t.WF nr nt nv → (Tel.eraseRanges t).WF 0 nt nv
    | .done r e, h => ⟨Ty.wf_eraseRanges r h.1, Eff.wf_eraseRanges e h.2.1, Eff.canonical_eraseRanges e h.2.2⟩
    | .param _ a t, h => ⟨Ty.wf_eraseRanges a h.1, Tel.wf_eraseRanges t h.2⟩
  theorem Ty.wfList_eraseRanges {nr nt nv : Nat} :
      (as : List Ty) → Ty.WFList nr nt nv as → Ty.WFList 0 nt nv (Ty.eraseRangesTys as)
    | [], _ => trivial
    | a :: as, h => ⟨Ty.wf_eraseRanges a h.1, Ty.wfList_eraseRanges as h.2⟩
end

/-! ## 停止の義務 -/

@[simp] theorem MetricObligation.eraseRanges_callee (o : MetricObligation) : o.eraseRanges.callee = o.callee := rfl
@[simp] theorem MetricObligation.eraseRanges_arguments (o : MetricObligation) :
    o.eraseRanges.arguments = o.arguments := rfl
@[simp] theorem MetricObligation.eraseRanges_path (o : MetricObligation) : o.eraseRanges.path = o.path := rfl
@[simp] theorem MetricObligation.eraseRanges_typeArgs (o : MetricObligation) :
    o.eraseRanges.typeArgs = o.typeArgs.map Ty.eraseRanges := rfl
theorem MetricObligation.eraseRanges_typeArgs_length (o : MetricObligation) :
    o.eraseRanges.typeArgs.length = o.typeArgs.length := by simp

end Benitoite.Release.Refinement
