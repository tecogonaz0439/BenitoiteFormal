import Benitoite.Release.Refinement.Surface.CheckOpenRangeSupport
import Benitoite.Release.Refinement.RangeSourceProperties

/-! 節の下への移しは、実際に型が使う原子の像だけを有限に検査する。 -/
namespace Benitoite.Release.Refinement.Surface.CheckRangeShift
open CheckOpenArguments CheckFormation

mutual
  def ty (s : List Atom) (p : Atom → Bool) : Ty → Bool
    | .data _ as | .tapp _ as | .external _ as => tys s p as
    | .list a | .reference a | .lazy a | .set a | .dict _ a | .refined a _ => ty s p a
    | .fn _ ps r e => tys s p ps && ty s p r && eff s p e
    | .cont a b e => ty s p a && ty s p b && eff s p e
    | .map a b => ty s p a && ty s p b
    | .dependentFn t => tel s p t
    | _ => true
  def tys (s : List Atom) (p : Atom → Bool) : List Ty → Bool
    | [] => true
    | a :: as => ty s p a && tys s p as
  def tel (s : List Atom) (p : Atom → Bool) : Tel → Bool
    | .done a e => ty s p a && eff s p e
    | .param _ a t => ty s p a && tel s p t
  def eff (s : List Atom) (p : Atom → Bool) : Eff → Bool
    | .mk test fs => s.all (fun a => !test a || p a) && tys s p fs
end

mutual
  theorem ty_sound {s p} (a : Ty) (ha : a.Support (· ∈ s)) (h : ty s p a = true) :
      a.Support (fun a => p a = true) := by
    cases a <;> simp only [ty, Ty.Support, Bool.and_eq_true] at h ha ⊢
    all_goals first | trivial | exact tys_sound _ ha h | exact ty_sound _ ha h | exact tel_sound _ ha h | skip
    case fn ns ps r e => exact ⟨tys_sound ps ha.1 h.1.1, ty_sound r ha.2.1 h.1.2, eff_sound e ha.2.2 h.2⟩
    case cont a b e => exact ⟨ty_sound a ha.1 h.1.1, ty_sound b ha.2.1 h.1.2, eff_sound e ha.2.2 h.2⟩
    case map a b => exact ⟨ty_sound a ha.1 h.1, ty_sound b ha.2 h.2⟩
  theorem tys_sound {s p} (as : List Ty) (ha : Ty.SupportList (· ∈ s) as) (h : tys s p as = true) :
      Ty.SupportList (fun a => p a = true) as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨ty_sound a ha.1 (Bool.and_eq_true_iff.mp h).1, tys_sound as ha.2 (Bool.and_eq_true_iff.mp h).2⟩
  theorem tel_sound {s p} (t : Tel) (ha : t.Support (· ∈ s)) (h : tel s p t = true) :
      t.Support (fun a => p a = true) := by
    cases t with
    | done a e => exact ⟨ty_sound a ha.1 (Bool.and_eq_true_iff.mp h).1, eff_sound e ha.2 (Bool.and_eq_true_iff.mp h).2⟩
    | param n a t => exact ⟨ty_sound a ha.1 (Bool.and_eq_true_iff.mp h).1, tel_sound t ha.2 (Bool.and_eq_true_iff.mp h).2⟩
  theorem eff_sound {s p} (e : Eff) (ha : e.Support (· ∈ s)) (h : eff s p e = true) :
      e.Support (fun a => p a = true) := by
    cases e with
    | mk test fs =>
      obtain ⟨hc, hf⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨?_, tys_sound fs ha.2 hf⟩
      intro a hat
      have hh := List.all_eq_true.mp hc a (ha.1 a hat)
      simpa only [hat, Bool.not_true, Bool.false_or] using hh
end

def image (s : List Atom) (n : Nat) (a : Atom) : Bool :=
  decide (mapAtomRanges (fun i => .rvar (shiftIndex n 0 i)) a ∈ s)

def typeCheck (q : Input) (n : Nat) (a : Ty) : Bool := ty q.atoms (image q.atoms n) a
def effectCheck (q : Input) (n : Nat) (e : Eff) : Bool := eff q.atoms (image q.atoms n) e

def type (q : Input) (n : Nat) (a : Ty) : Ty :=
  Ty.normWith q.atoms (mapTypeRanges q.atoms (fun i => .rvar (shiftIndex n 0 i)) a)
def effect (q : Input) (n : Nat) (e : Eff) : Eff :=
  Eff.normWith q.atoms (mapEffectRanges q.atoms (fun i => .rvar (shiftIndex n 0 i)) e)
def context (q : Input) (n : Nat) (Γ : Ctx) : Ctx := Γ.map (Option.map (type q n))
def contextCheck (q : Input) (n : Nat) (Γ : Ctx) : Bool :=
  Γ.all (fun a => match a with | none => true | some a => typeCheck q n a)

theorem type_checked {q n a} (ha : a.Support (· ∈ q.atoms)) (h : typeCheck q n a = true) :
    type q n a = a.shiftR n 0 ∧ (type q n a).Support (· ∈ q.atoms) := by
  have hp := ty_sound a ha h
  have hm : (a.rawMapRanges (fun i => .rvar (shiftIndex n 0 i))).Support (· ∈ q.atoms) :=
    Ty.rawMapRanges_support (fun b hb => of_decide_eq_true hb) a hp
  unfold type Ty.shiftR Ty.mapRanges
  rw [mapTypeRanges_eq a ha, Ty.normWith_eq_norm _ _ hm]
  exact ⟨rfl, Ty.norm_support _ hm⟩

theorem effect_checked {q n e} (he : e.Support (· ∈ q.atoms)) (h : effectCheck q n e = true) :
    effect q n e = Eff.shiftR n 0 e ∧ (effect q n e).Support (· ∈ q.atoms) := by
  have hp := eff_sound e he h
  have hm : (Eff.rawMapRanges (fun i => .rvar (shiftIndex n 0 i)) e).Support (· ∈ q.atoms) :=
    Eff.rawMapRanges_support (fun b hb => of_decide_eq_true hb) e hp
  unfold effect Eff.shiftR Eff.mapRanges
  rw [mapEffectRanges_eq e he, Eff.normWith_eq_norm _ _ hm]
  exact ⟨rfl, Eff.norm_support _ hm⟩

theorem context_checked {q n Γ} (hΓ : CtxSupport q.atoms Γ) (h : contextCheck q n Γ = true) :
    context q n Γ = Γ.mapRanges (fun i => .rvar (shiftIndex n 0 i)) ∧ CtxSupport q.atoms (context q n Γ) := by
  have hm : ∀ a ∈ Γ, ∀ t, a = some t → type q n t = t.shiftR n 0 ∧ (type q n t).Support (· ∈ q.atoms) := by
    intro a ha t ht
    subst a
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    exact type_checked (hΓ i t hi) (List.all_eq_true.mp h _ ha)
  constructor
  · unfold context Ctx.mapRanges
    apply List.map_congr_left
    intro a ha
    cases a with
    | none => rfl
    | some t => exact congrArg some (hm _ ha t rfl).1
  · intro i a hi
    simp only [context, List.getElem?_map] at hi
    cases hg : Γ[i]? with
    | none => simp [hg] at hi
    | some x => cases x with
      | none => simp [hg] at hi
      | some t =>
        simp only [hg, Option.map_some, Option.some.injEq] at hi
        subst a
        exact (hm _ (List.mem_of_getElem? hg) t rfl).2

end Benitoite.Release.Refinement.Surface.CheckRangeShift
