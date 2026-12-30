import Benitoite.Release.Refinement.MathReadingScopeHolds

/-!
# 消した型引数を閉じた型へ戻す写し

葉の行は、記号の適用の型引数を篩を消した型 `ErasedTy` で持つ。結果の篩の行の成り立ち（`LogicDefs.ResultHoldsAt`）が
受ける型引数は、閉じた通常の型 `Ty` の列である。ここでは、消した型を本体の型引数 `ts` の下で閉じた型へ戻す写し
`ErasedTy.closeWith ts` を置く。型変数 `.tvar k` は `ts` の `k` 番目の型へ写し、`ts` の範囲の外の型変数と観測の無い型は、
閉じた観測の無い型 `Ty.closedNoObs` へ写す。範囲の外の型変数に、型変数の閉じの条件を置かない。

写した型は閉じていて（`ErasedTy.closeWith_wf`）、通常の型であり（`ErasedTy.closeWith_ordinary`）、その sort は、消した型の
sort の位置を `ts` の sort の列で読んだ sort である（`ErasedTy.sort?_closeWith`）。
-/
namespace Benitoite.Release.Refinement

/-- 閉じた観測の無い型。 -/
def Ty.closedNoObs : Ty := .reference (.base .unit)

/-- sort ごとの閉じた代表の型。 -/
def «Sort».closedTy : «Sort» → Ty
  | .integer => .base .integer
  | .character => .base .character
  | .float64 => .base .float
  | .float32 => .base .float32
  | .decimal => .base .decimal
  | .boolean => .base .boolean
  | .unit => .base .unit
  | .string => .base .string
  | .list => .list Ty.closedNoObs
  | .bytes => .bytes
  | .map => .map Ty.closedNoObs Ty.closedNoObs
  | .set => .set Ty.closedNoObs
  | .data => .data "" []
  | .target k => .scoped "" k RangeIx.top

mutual
  /-- 消した型を、型引数 `ts` の下で閉じた型へ戻す。 -/
  def ErasedTy.closeWith (ts : List Ty) : ErasedTy → Ty
    | .sort s => s.closedTy
    | .data d as => .data d (ErasedTyList.closeWith ts as)
    | .list a => .list (a.closeWith ts)
    | .map k v => .map (k.closeWith ts) (v.closeWith ts)
    | .set a => .set (a.closeWith ts)
    | .tvar k => (ts[k]?).getD Ty.closedNoObs
    | .other => Ty.closedNoObs
  /-- 消した型の列を、型引数 `ts` の下で閉じた型の列へ戻す。 -/
  def ErasedTyList.closeWith (ts : List Ty) : ErasedTyList → List Ty
    | .nil => []
    | .cons a as => a.closeWith ts :: ErasedTyList.closeWith ts as
end

theorem Ty.closedNoObs_wf (nr nt nv : Nat) : Ty.closedNoObs.WF nr nt nv := by
  simp only [Ty.closedNoObs, Ty.WF]

theorem Ty.closedNoObs_ordinary : Ty.closedNoObs.Ordinary := by
  intro b t e h
  simp [Ty.closedNoObs] at h

@[simp] theorem Ty.sort?_closedNoObs : Ty.closedNoObs.sort? = none := rfl

theorem «Sort».closedTy_wf (s : «Sort») : s.closedTy.WF 0 0 0 := by
  cases s with
  | target k => exact (show RangeExpr.top.WF ∧ RangeExpr.top.Canonical from ⟨RangeExpr.top_wf, RangeExpr.top_canonical⟩)
  | _ => simp [«Sort».closedTy, Ty.WF, Ty.WFList, Ty.closedNoObs]

theorem «Sort».closedTy_ordinary (s : «Sort») : s.closedTy.Ordinary := by
  intro b t e h
  cases s <;> simp [«Sort».closedTy, Ty.closedNoObs] at h

@[simp] theorem «Sort».sort?_closedTy (s : «Sort») : s.closedTy.sort? = some s := by
  cases s <;> rfl

mutual
  /-- 閉じた型引数の下で、写した型は閉じている。 -/
  theorem ErasedTy.closeWith_wf {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) :
      (e : ErasedTy) → (e.closeWith ts).WF 0 0 0
    | .sort s => by simp only [ErasedTy.closeWith]; exact s.closedTy_wf
    | .data _ as => by simp only [ErasedTy.closeWith, Ty.WF]; exact ErasedTyList.closeWith_wf hts as
    | .list a => by simp only [ErasedTy.closeWith, Ty.WF]; exact ErasedTy.closeWith_wf hts a
    | .map k v => by
      simp only [ErasedTy.closeWith, Ty.WF]
      exact ⟨ErasedTy.closeWith_wf hts k, ErasedTy.closeWith_wf hts v⟩
    | .set a => by simp only [ErasedTy.closeWith, Ty.WF]; exact ErasedTy.closeWith_wf hts a
    | .tvar k => by
      simp only [ErasedTy.closeWith]
      cases h : ts[k]? with
      | none => exact Ty.closedNoObs_wf 0 0 0
      | some t => exact hts t (List.mem_of_getElem? h)
    | .other => by simp only [ErasedTy.closeWith]; exact Ty.closedNoObs_wf 0 0 0
  theorem ErasedTyList.closeWith_wf {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) :
      (as : ErasedTyList) → Ty.WFList 0 0 0 (ErasedTyList.closeWith ts as)
    | .nil => by simp only [ErasedTyList.closeWith, Ty.WFList]
    | .cons a as => by
      simp only [ErasedTyList.closeWith, Ty.WFList]
      exact ⟨ErasedTy.closeWith_wf hts a, ErasedTyList.closeWith_wf hts as⟩
end

/-- 通常の型引数の下で、写した型は通常の型である。 -/
theorem ErasedTy.closeWith_ordinary {ts : List Ty} (hts : ∀ t ∈ ts, t.Ordinary) (e : ErasedTy) :
    (e.closeWith ts).Ordinary := by
  cases e with
  | sort s => exact s.closedTy_ordinary
  | tvar k =>
    simp only [ErasedTy.closeWith]
    cases h : ts[k]? with
    | none => exact Ty.closedNoObs_ordinary
    | some t => exact hts t (List.mem_of_getElem? h)
  | other => exact Ty.closedNoObs_ordinary
  | data _ _ | list _ | map _ _ | set _ =>
    intro b t e h
    simp [ErasedTy.closeWith] at h

/-- 写した型の sort は、消した型の sort の位置を、型引数 `ts` の sort の列の下で読んだ sort である。 -/
theorem ErasedTy.sort?_closeWith (ι : SymbolModel) (ts : List Ty) (e : ErasedTy) :
    (e.closeWith ts).sort? = e.reflectSlot.resolve (ι.withTypeArgs (Ty.typeArgSorts ts)) := by
  cases e with
  | sort s => simp [ErasedTy.closeWith, ErasedTy.reflectSlot, SortSlot.resolve]
  | tvar k =>
    simp only [ErasedTy.closeWith, ErasedTy.reflectSlot, SortSlot.resolve, SymbolModel.withTypeArgs,
      Ty.typeArgSorts, List.getElem?_map]
    cases ts[k]? <;> rfl
  | data _ _ | list _ | map _ _ | set _ | other => rfl

/-- 型引数の列の外の型変数は、閉じた観測の無い型へ写る。 -/
theorem ErasedTy.closeWith_tvar_of_le {ts : List Ty} {k : Nat} (hk : ts.length ≤ k) :
    (ErasedTy.tvar k).closeWith ts = Ty.closedNoObs := by
  simp [ErasedTy.closeWith, List.getElem?_eq_none hk]

end Benitoite.Release.Refinement
