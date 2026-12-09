import Benitoite.Exchange.Builtins
import Benitoite.Release.Refinement.Surface.CheckBuiltinSource
import Benitoite.Release.Refinement.Surface.OpenSurfaceCalls

/-! # 交換表の有限な範囲規則を全具体化の許容へ接続する -/
namespace Benitoite.Exchange
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface

/-- 固定範囲の判定を共用し、変数同士では同じ番号だけを被覆と認める。 -/
def openRangeCovers (outer inner : RangeIx) : Bool :=
  (outer == .fixed .top) || match outer, inner with
  | .fixed r, .fixed s => rangeExprCovers r s
  | .rvar i, .rvar j => i == j
  | _, _ => false

theorem openRangeCovers_sound {outer inner : RangeIx} (h : openRangeCovers outer inner = true) :
    outer = .fixed .top ∨ outer.Covers inner := by
  simp only [openRangeCovers, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    cases outer <;> cases inner <;> simp_all [RangeIx.Covers, rangeExprCovers_spec]

def AdmitsRule.checkOpen : AdmitsRule → List RangeIx → Bool
  | .any, _ => true
  | .covers i j, xs => match xs[i]?, xs[j]? with
    | some inner, some outer => openRangeCovers outer inner
    | _, _ => false

/-- 種類・番号の照合を保った開いた判定は、同じ規則の全ての適格な具体化で成り立つ。 -/
theorem AdmitsRule.checkOpen_sound {a : AdmitsRule} {ks xs kinds}
    (hx : RangeArguments ks xs kinds) (h : a.checkOpen xs = true) (σ : OpenSurface.Instance ks) :
    a.Holds (xs.map (OpenSurface.closeRange σ.val)) := by
  cases a with
  | any => trivial
  | covers i j =>
    simp only [AdmitsRule.checkOpen] at h
    cases hi : xs[i]? with
    | none => simp [hi] at h
    | some inner =>
      cases hj : xs[j]? with
      | none => simp [hi, hj] at h
      | some outer =>
        simp only [hi, hj] at h
        refine ⟨OpenSurface.closeRange σ.val inner, OpenSurface.closeRange σ.val outer,
          by simp [hi], by simp [hj], ?_⟩
        rcases openRangeCovers_sound h with rfl | hc
        · exact RangeExpr.top_covers _
        · have close := OpenSurface.ranges_close hx σ.property
          have innerClose := congrArg (fun ys => ys[i]?) close
          have outerClose := congrArg (fun ys => ys[j]?) close
          simp only [List.getElem?_map, hi, hj, Option.map_some, Option.some.injEq] at innerClose outerClose
          have cover := hc.inst σ.val
          rw [innerClose, outerClose] at cover
          exact cover

def AdmitsEntry.admitsOpen (entries : List AdmitsEntry) (b : String) (xs : List RangeIx) : Bool :=
  match entries.find? (·.name == b) with
  | some e => e.rule.checkOpen xs
  | none => false

theorem AdmitsEntry.admitsOpen_sound {entries : List AdmitsEntry} {ks b kinds xs}
    (hx : RangeArguments ks xs kinds) (h : admitsOpen entries b xs = true)
    (σ : OpenSurface.Instance ks) : admitsR entries b (xs.map (OpenSurface.closeRange σ.val)) := by
  unfold admitsOpen at h
  unfold admitsR
  cases found : entries.find? (·.name == b) with
  | none => simp [found] at h
  | some e => exact e.rule.checkOpen_sound hx (by simpa [found] using h) σ

/-- 同じ交換表の構成データだけから、検査器が使う証拠を作る。 -/
def openRangeAdmissionOf (b : BuiltinInput) (S : Benitoite.Release.SummaryTable)
    (ms : List (BuiltinEntry × PrimMaterial)) : Check.RangeAdmission (builtinsOf b S ms) where
  check := AdmitsEntry.admitsOpen b.admitsR
  sound := by
    intro ks name s xs hx h σ
    have fit := OpenSurface.ranges_fit_close hx σ.property
    exact ⟨fit.1, fit.2.1, fit.2.2, Or.inr (AdmitsEntry.admitsOpen_sound hx h σ)⟩

end Benitoite.Exchange
