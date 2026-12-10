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

/-- 範囲の具体化は、制約の骨格の写しを変えない。 -/
theorem carrier_instR (rs : List Benitoite.Release.Refinement.RangeExpr) (a : Benitoite.Release.Refinement.Ty) :
    Benitoite.Release.Refinement.StandardKeyTyping.carrier (a.instR rs) =
      Benitoite.Release.Refinement.StandardKeyTyping.carrier a := by
  rw [Benitoite.Release.Refinement.Ty.instR_eq_bind]
  exact Benitoite.Release.Refinement.ModelConstraints.carrier_bind_values a _ (fun _ => rfl)

theorem carriers_instR (rs : List Benitoite.Release.Refinement.RangeExpr) (ts : List Benitoite.Release.Refinement.Ty) :
    Benitoite.Release.Refinement.StandardKeyTyping.carriers (ts.map (Benitoite.Release.Refinement.Ty.instR rs)) =
      Benitoite.Release.Refinement.StandardKeyTyping.carriers ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp only [List.map_cons, Benitoite.Release.Refinement.StandardKeyTyping.carriers, carrier_instR, ih]

/-- 交換表の項目の許容は、型引数の制約の骨格だけを読むので、範囲の具体化で保たれる。 -/
theorem primSignature_admits_instR (S : Benitoite.Release.SummaryTable) (p : BuiltinEntry) (m : PrimMaterial)
    (C : List Benitoite.Release.TParam) (ts : List Benitoite.Release.Refinement.Ty)
    (rs : List Benitoite.Release.Refinement.RangeExpr) :
    (primSignature S p m).admits C (ts.map (Benitoite.Release.Refinement.Ty.instR rs)) ↔ (primSignature S p m).admits C ts := by
  change m.admitsDec S C _ = true ↔ m.admitsDec S C ts = true
  simp only [PrimMaterial.admitsDec, carriers_instR]

/-- 同じ交換表の構成データだけから、検査器が使う証拠を作る。 -/
def openRangeAdmissionOf (b : BuiltinInput) (S : Benitoite.Release.SummaryTable)
    (ms : List (BuiltinEntry × PrimMaterial)) : Check.RangeAdmission (builtinsOf b S ms) where
  check := AdmitsEntry.admitsOpen b.admitsR
  sound := by
    intro ks name s xs hx h σ
    have fit := OpenSurface.ranges_fit_close hx σ.property
    exact ⟨fit.1, fit.2.1, fit.2.2, Or.inr (AdmitsEntry.admitsOpen_sound hx h σ)⟩
  sat := ⟨S, rfl⟩
  primitive := by
    intro name s found C ts rs h
    simp only [builtinsOf] at found
    obtain ⟨⟨p, m⟩, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (primSignature_admits_instR S p m C ts rs).mpr h

end Benitoite.Exchange
