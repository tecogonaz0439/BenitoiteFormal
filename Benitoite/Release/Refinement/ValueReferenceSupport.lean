import Benitoite.Release.Refinement.RangeReferenceReflection

/-! # 値代入と局所解決が読む構文の支持 -/
namespace Benitoite.Release.Refinement
noncomputable section

def Ctx.Defined (Γ : Ctx) (i : Nat) : Prop := ∃ a, Γ[i]? = some (some a)
def LocalCtx.Defined (L : LocalCtx) (i : Nat) : Prop := ∃ b, L[i]? = some (some b)
def upSupport (n : Nat) (p : Nat → Prop) (i : Nat) : Prop := i < n ∨ p (i-n)

def Ty.ValueSupport (p : Nat → Prop) (a : Ty) : Prop :=
  ∃ Γ : Ctx, a.References Γ ∧ ∀ i, Γ.Defined i → p i
def Eff.ValueSupport (p : Nat → Prop) (e : Eff) : Prop :=
  ∃ Γ : Ctx, e.References Γ ∧ ∀ i, Γ.Defined i → p i
def Tel.ValueSupport (p : Nat → Prop) (t : Tel) : Prop :=
  ∃ Γ : Ctx, t.References Γ ∧ ∀ i, Γ.Defined i → p i
def BuilderKind.ValueSupport (p : Nat → Prop) : BuilderKind → Prop
  | .list a => a.ValueSupport p
  | _ => True
def localRefValueSupport (p : Nat → Prop) : LocalRef → Prop
  | .bound i => p i
  | .loc _ => True

mutual
  def Val.SubstSupport (p q : Nat → Prop) : Val → Prop
    | .var i => p i
    | .fnRef _ ts es _ | .prim _ ts es _ =>
        (∀ a ∈ ts, a.ValueSupport p) ∧ (∀ e ∈ es, e.ValueSupport p)
    | .lam _ ps body => (∀ a ∈ ps, a.ValueSupport p) ∧
        body.SubstSupport (upSupport ps.length p) (fun _ => False)
    | .dependentLam t body => t.ValueSupport p ∧
        body.SubstSupport (upSupport (telBinders t) p) (fun _ => False)
    | .con _ ts vs | .dict _ ts vs _ => (∀ a ∈ ts, a.ValueSupport p) ∧ Val.SubstSupportList p q vs
    | .list vs | .setV vs => Val.SubstSupportList p q vs
    | .op _ ts _ | .externalRef _ ts | .externalHandle _ ts => ∀ a ∈ ts, a.ValueSupport p
    | .raise a e => a.ValueSupport p ∧ e.ValueSupport p
    | .mapV ks vs => Val.SubstSupportList p q ks ∧ Val.SubstSupportList p q vs
    | .super v _ => v.SubstSupport p q
    | .const _ | .loc _ | .bytesV _ | .pathBases _ | .scopePattern _ | .atError _ | .checked _ |
        .checkedAt .. | .checkedRequest .. | .closure .. => True
  def Val.SubstSupportList (p q : Nat → Prop) : List Val → Prop
    | [] => True
    | v::vs => v.SubstSupport p q ∧ Val.SubstSupportList p q vs
  def Comp.SubstSupport (p q : Nat → Prop) : Comp → Prop
    | .builderLet k body => k.ValueSupport p ∧ body.SubstSupport (upSupport 1 p) (upSupport 1 q)
    | .builderOp k _ r vs => k.ValueSupport p ∧ localRefValueSupport q r ∧ Val.SubstSupportList p q vs
    | .ret v | .escape v => v.SubstSupport p q
    | .letIn m n => m.SubstSupport p q ∧ n.SubstSupport (upSupport 1 p) (upSupport 1 q)
    | .app v vs => v.SubstSupport p q ∧ Val.SubstSupportList p q vs
    | .ite v m n => v.SubstSupport p q ∧ m.SubstSupport p q ∧ n.SubstSupport p q
    | .match v arms => v.SubstSupport p q ∧ Arm.SubstSupportList p q arms
    | .lazyC m => m.SubstSupport p (fun _ => False)
    | .use v m => v.SubstSupport p q ∧ m.SubstSupport p q
    | .handle m cs => m.SubstSupport p q ∧ Clause.SubstSupportList p q cs
    | .resume k v => k.SubstSupport p q ∧ v.SubstSupport p q
    | .externalCall _ ts vs => (∀ a ∈ ts, a.ValueSupport p) ∧ Val.SubstSupportList p q vs
    | .issuePathBases _ => True
    | .checkAt _ _ sh bs pattern input _ => sh.errorType.ValueSupport p ∧
        (match bs with | none => True | some v => v.SubstSupport p q) ∧
        pattern.SubstSupport p q ∧ input.SubstSupport p q
    | .meth v _ ts es vs _ => v.SubstSupport p q ∧ (∀ a ∈ ts, a.ValueSupport p) ∧
        (∀ e ∈ es, e.ValueSupport p) ∧ Val.SubstSupportList p q vs
  def Arm.SubstSupportList (p q : Nat → Prop) : List Arm → Prop
    | [] => True
    | .mk alts guard body::arms =>
        (match guard with
          | none => True
          | some g => g.SubstSupport (upSupport (Benitoite.Release.Arm.bindersOf alts) p) (upSupport (Benitoite.Release.Arm.bindersOf alts) q)) ∧
        body.SubstSupport (upSupport (Benitoite.Release.Arm.bindersOf alts) p) (upSupport (Benitoite.Release.Arm.bindersOf alts) q) ∧
        Arm.SubstSupportList p q arms
  def Clause.SubstSupportList (p q : Nat → Prop) : List Clause → Prop
    | [] => True
    | .mk _ n _ body _::cs => body.SubstSupport (upSupport (n+1) p) (fun _ => False) ∧ Clause.SubstSupportList p q cs
    | .fail e body::cs => e.ValueSupport p ∧ body.SubstSupport (upSupport 2 p) (fun _ => False) ∧ Clause.SubstSupportList p q cs
end

theorem upSupport.mono {n : Nat} {p p' : Nat → Prop} (hp : ∀ i, p i → p' i) :
    ∀ i, upSupport n p i → upSupport n p' i := by
  intro i hi
  exact hi.imp id (hp _)

theorem Ty.ValueSupport.mono {p p' : Nat → Prop} {a : Ty} (h : a.ValueSupport p)
    (hp : ∀ i, p i → p' i) : a.ValueSupport p' := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact ⟨Γ,hr,fun i hi => hp i (hd i hi)⟩
theorem Eff.ValueSupport.mono {p p' : Nat → Prop} {e : Eff} (h : e.ValueSupport p)
    (hp : ∀ i, p i → p' i) : e.ValueSupport p' := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact ⟨Γ,hr,fun i hi => hp i (hd i hi)⟩
theorem Tel.ValueSupport.mono {p p' : Nat → Prop} {t : Tel} (h : t.ValueSupport p)
    (hp : ∀ i, p i → p' i) : t.ValueSupport p' := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact ⟨Γ,hr,fun i hi => hp i (hd i hi)⟩
theorem BuilderKind.ValueSupport.mono {p p' : Nat → Prop} (k : BuilderKind) (h : k.ValueSupport p)
    (hp : ∀ i, p i → p' i) : k.ValueSupport p' := by
  cases k with
  | string | bytes => trivial
  | list a => exact Ty.ValueSupport.mono h hp

private theorem localRef_support_mono {q q' : Nat → Prop} (r : LocalRef)
    (h : localRefValueSupport q r) (hq : ∀ i, q i → q' i) : localRefValueSupport q' r := by
  cases r with
  | bound i => exact hq i h
  | loc _ => trivial

mutual
  theorem Val.SubstSupport.mono {p q p' q' : Nat → Prop} (v : Val) (h : v.SubstSupport p q)
      (hp : ∀ i, p i → p' i) (hq : ∀ i, q i → q' i) : v.SubstSupport p' q' := by
    cases v <;> simp only [Val.SubstSupport] at h ⊢
    all_goals first
      | trivial
      | exact hp _ h
      | exact fun a ha => (h a ha).mono hp
      | exact ⟨fun a ha => (h.1 a ha).mono hp,fun e he => (h.2 e he).mono hp⟩
      | exact ⟨fun a ha => (h.1 a ha).mono hp,Comp.SubstSupport.mono _ h.2 (upSupport.mono hp) (fun _ hi => hi)⟩
      | exact ⟨h.1.mono hp,Comp.SubstSupport.mono _ h.2 (upSupport.mono hp) (fun _ hi => hi)⟩
      | exact ⟨fun a ha => (h.1 a ha).mono hp,Val.substSupportList_mono _ h.2 hp hq⟩
      | exact Val.substSupportList_mono _ h hp hq
      | exact ⟨h.1.mono hp,h.2.mono hp⟩
      | exact ⟨Val.substSupportList_mono _ h.1 hp hq,Val.substSupportList_mono _ h.2 hp hq⟩
      | exact Val.SubstSupport.mono _ h hp hq
  termination_by structural v

  theorem Val.substSupportList_mono {p q p' q' : Nat → Prop} (vs : List Val) (h : Val.SubstSupportList p q vs)
      (hp : ∀ i, p i → p' i) (hq : ∀ i, q i → q' i) : Val.SubstSupportList p' q' vs := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.SubstSupport.mono v h.1 hp hq,Val.substSupportList_mono vs h.2 hp hq⟩
  termination_by structural vs

  theorem Comp.SubstSupport.mono {p q p' q' : Nat → Prop} (c : Comp) (h : c.SubstSupport p q)
      (hp : ∀ i, p i → p' i) (hq : ∀ i, q i → q' i) : c.SubstSupport p' q' := by
    cases c
    case checkAt k o sh bs pattern input ix =>
      cases bs <;> simp only [Comp.SubstSupport] at h ⊢
      all_goals exact ⟨h.1.mono hp,by first | trivial | exact Val.SubstSupport.mono _ h.2.1 hp hq,
        Val.SubstSupport.mono _ h.2.2.1 hp hq,Val.SubstSupport.mono _ h.2.2.2 hp hq⟩
    all_goals simp only [Comp.SubstSupport] at h ⊢
    all_goals first
      | trivial
      | exact ⟨BuilderKind.ValueSupport.mono _ h.1 hp,Comp.SubstSupport.mono _ h.2 (upSupport.mono hp) (upSupport.mono hq)⟩
      | exact ⟨BuilderKind.ValueSupport.mono _ h.1 hp,localRef_support_mono _ h.2.1 hq,Val.substSupportList_mono _ h.2.2 hp hq⟩
      | exact Val.SubstSupport.mono _ h hp hq
      | exact Comp.SubstSupport.mono _ h hp (fun _ hi => hi)
      | exact ⟨Comp.SubstSupport.mono _ h.1 hp hq,Comp.SubstSupport.mono _ h.2 (upSupport.mono hp) (upSupport.mono hq)⟩
      | exact ⟨Val.SubstSupport.mono _ h.1 hp hq,Val.substSupportList_mono _ h.2 hp hq⟩
      | exact ⟨Val.SubstSupport.mono _ h.1 hp hq,Comp.SubstSupport.mono _ h.2.1 hp hq,Comp.SubstSupport.mono _ h.2.2 hp hq⟩
      | exact ⟨Val.SubstSupport.mono _ h.1 hp hq,Arm.substSupportList_mono _ h.2 hp hq⟩
      | exact ⟨Val.SubstSupport.mono _ h.1 hp hq,Comp.SubstSupport.mono _ h.2 hp hq⟩
      | exact ⟨Comp.SubstSupport.mono _ h.1 hp hq,Clause.substSupportList_mono _ h.2 hp hq⟩
      | exact ⟨Val.SubstSupport.mono _ h.1 hp hq,Val.SubstSupport.mono _ h.2 hp hq⟩
      | exact ⟨fun a ha => (h.1 a ha).mono hp,Val.substSupportList_mono _ h.2 hp hq⟩
      | exact ⟨Val.SubstSupport.mono _ h.1 hp hq,fun a ha => (h.2.1 a ha).mono hp,
          (fun e he => (h.2.2.1 e he).mono hp),Val.substSupportList_mono _ h.2.2.2 hp hq⟩
  termination_by structural c

  theorem Arm.substSupportList_mono {p q p' q' : Nat → Prop} (arms : List Arm) (h : Arm.SubstSupportList p q arms)
      (hp : ∀ i, p i → p' i) (hq : ∀ i, q i → q' i) : Arm.SubstSupportList p' q' arms := by
    cases arms with
    | nil => trivial
    | cons a arms => cases a with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.SubstSupportList] at h ⊢
        all_goals exact ⟨by first | trivial | exact Comp.SubstSupport.mono _ h.1 (upSupport.mono hp) (upSupport.mono hq),
          Comp.SubstSupport.mono _ h.2.1 (upSupport.mono hp) (upSupport.mono hq),Arm.substSupportList_mono _ h.2.2 hp hq⟩
  termination_by structural arms

  theorem Clause.substSupportList_mono {p q p' q' : Nat → Prop} (cs : List Clause) (h : Clause.SubstSupportList p q cs)
      (hp : ∀ i, p i → p' i) (hq : ∀ i, q i → q' i) : Clause.SubstSupportList p' q' cs := by
    cases cs with
    | nil => trivial
    | cons cl cs => cases cl with
      | mk o n k body nr =>
        exact ⟨Comp.SubstSupport.mono _ h.1 (upSupport.mono hp) (fun _ hi => hi),Clause.substSupportList_mono _ h.2 hp hq⟩
      | fail e body =>
        exact ⟨h.1.mono hp,Comp.SubstSupport.mono _ h.2.1 (upSupport.mono hp) (fun _ hi => hi),Clause.substSupportList_mono _ h.2.2 hp hq⟩
  termination_by structural cs
end

theorem Ty.ValueSupport.of_mapRanges {p : Nat → Prop} (a : Ty) (ξ : Nat → RangeIx)
    (h : (a.mapRanges ξ).ValueSupport p) : a.ValueSupport p := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact ⟨Γ,Ty.References.of_mapRanges a ξ hr,hd⟩
theorem Eff.ValueSupport.of_mapRanges {p : Nat → Prop} (e : Eff) (ξ : Nat → RangeIx)
    (h : (Eff.mapRanges ξ e).ValueSupport p) : e.ValueSupport p := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact ⟨Γ,Eff.References.of_mapRanges e ξ hr,hd⟩
theorem Tel.ValueSupport.of_mapRanges {p : Nat → Prop} (t : Tel) (ξ : Nat → RangeIx)
    (h : (t.mapRanges ξ).ValueSupport p) : t.ValueSupport p := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact ⟨Γ,Tel.References.of_mapRanges t ξ hr,hd⟩

private theorem types_support_of_map {p : Nat → Prop} (as : List Ty) (ξ : Nat → RangeIx)
    (h : ∀ a ∈ as.map (Ty.mapRanges ξ), a.ValueSupport p) : ∀ a ∈ as, a.ValueSupport p :=
  fun a ha => Ty.ValueSupport.of_mapRanges a ξ (h _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
private theorem rows_support_of_map {p : Nat → Prop} (es : List Eff) (ξ : Nat → RangeIx)
    (h : ∀ e ∈ es.map (Eff.mapRanges ξ), e.ValueSupport p) : ∀ e ∈ es, e.ValueSupport p :=
  fun e he => Eff.ValueSupport.of_mapRanges e ξ (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))
private theorem kind_support_of_map {p : Nat → Prop} (k : BuilderKind) (ξ : Nat → RangeIx)
    (h : (k.mapRangesN ξ).ValueSupport p) : k.ValueSupport p := by
  cases k with
  | string | bytes => trivial
  | list a => exact Ty.ValueSupport.of_mapRanges a ξ h
private theorem support_telBinders_ranges (t : Tel) (ξ : Nat → RangeIx) :
    telBinders (t.mapRanges ξ) = telBinders t := by
  cases t with
  | done a e => rfl
  | param n a t =>
    simp only [Tel.mapRanges,Tel.rawMapRanges,Tel.norm,telBinders]
    exact congrArg (· + 1) (support_telBinders_ranges t ξ)

mutual
  theorem Val.SubstSupport.of_mapRangesN {p q : Nat → Prop} (v : Val) (ξ : Nat → RangeIx)
      (h : (v.mapRangesN ξ).SubstSupport p q) : v.SubstSupport p q := by
    cases v <;> simp only [Val.mapRangesN,Val.SubstSupport,List.length_map,support_telBinders_ranges] at h ⊢
    all_goals first
      | exact h
      | trivial
      | exact types_support_of_map _ ξ h
      | exact ⟨types_support_of_map _ ξ h.1,rows_support_of_map _ ξ h.2⟩
      | exact ⟨types_support_of_map _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2⟩
      | exact ⟨Tel.ValueSupport.of_mapRanges _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2⟩
      | exact ⟨types_support_of_map _ ξ h.1,Val.substSupportList_of_mapRangesN _ ξ h.2⟩
      | exact Val.substSupportList_of_mapRangesN _ ξ h
      | exact ⟨Ty.ValueSupport.of_mapRanges _ ξ h.1,Ty.ValueSupport.of_mapRanges _ ξ h.2⟩
      | exact ⟨Val.substSupportList_of_mapRangesN _ ξ h.1,Val.substSupportList_of_mapRangesN _ ξ h.2⟩
      | exact Val.SubstSupport.of_mapRangesN _ ξ h
  termination_by structural v

  theorem Val.substSupportList_of_mapRangesN {p q : Nat → Prop} (vs : List Val) (ξ : Nat → RangeIx)
      (h : Val.SubstSupportList p q (Val.mapRangesListN ξ vs)) : Val.SubstSupportList p q vs := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨Val.SubstSupport.of_mapRangesN v ξ h.1,Val.substSupportList_of_mapRangesN vs ξ h.2⟩
  termination_by structural vs

  theorem Comp.SubstSupport.of_mapRangesN {p q : Nat → Prop} (c : Comp) (ξ : Nat → RangeIx)
      (h : (c.mapRangesN ξ).SubstSupport p q) : c.SubstSupport p q := by
    cases c
    case checkAt k o sh bs pattern input ix =>
      cases bs <;> simp only [Comp.mapRangesN,Comp.SubstSupport] at h ⊢
      all_goals exact ⟨Ty.ValueSupport.of_mapRanges _ ξ h.1,
        by first | trivial | exact Val.SubstSupport.of_mapRangesN _ ξ h.2.1,
        Val.SubstSupport.of_mapRangesN _ ξ h.2.2.1,Val.SubstSupport.of_mapRangesN _ ξ h.2.2.2⟩
    all_goals simp only [Comp.mapRangesN,Comp.SubstSupport] at h ⊢
    all_goals first
      | trivial
      | exact h
      | exact ⟨kind_support_of_map _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2⟩
      | exact ⟨kind_support_of_map _ ξ h.1,h.2.1,Val.substSupportList_of_mapRangesN _ ξ h.2.2⟩
      | exact Val.SubstSupport.of_mapRangesN _ ξ h
      | exact Comp.SubstSupport.of_mapRangesN _ ξ h
      | exact ⟨Comp.SubstSupport.of_mapRangesN _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2⟩
      | exact ⟨Val.SubstSupport.of_mapRangesN _ ξ h.1,Val.substSupportList_of_mapRangesN _ ξ h.2⟩
      | exact ⟨Val.SubstSupport.of_mapRangesN _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2.2⟩
      | exact ⟨Val.SubstSupport.of_mapRangesN _ ξ h.1,Arm.substSupportList_of_mapRangesN _ ξ h.2⟩
      | exact ⟨Val.SubstSupport.of_mapRangesN _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2⟩
      | exact ⟨Comp.SubstSupport.of_mapRangesN _ ξ h.1,Clause.substSupportList_of_mapRangesN _ ξ h.2⟩
      | exact ⟨Val.SubstSupport.of_mapRangesN _ ξ h.1,Val.SubstSupport.of_mapRangesN _ ξ h.2⟩
      | exact ⟨types_support_of_map _ ξ h.1,Val.substSupportList_of_mapRangesN _ ξ h.2⟩
      | exact ⟨Val.SubstSupport.of_mapRangesN _ ξ h.1,types_support_of_map _ ξ h.2.1,rows_support_of_map _ ξ h.2.2.1,
          Val.substSupportList_of_mapRangesN _ ξ h.2.2.2⟩
  termination_by structural c

  theorem Arm.substSupportList_of_mapRangesN {p q : Nat → Prop} (arms : List Arm) (ξ : Nat → RangeIx)
      (h : Arm.SubstSupportList p q (Arm.mapRangesListN ξ arms)) : Arm.SubstSupportList p q arms := by
    cases arms with
    | nil => trivial
    | cons a arms => cases a with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.mapRangesListN,Arm.SubstSupportList] at h ⊢
        all_goals exact ⟨by first | trivial | exact Comp.SubstSupport.of_mapRangesN _ ξ h.1,
          Comp.SubstSupport.of_mapRangesN _ ξ h.2.1,Arm.substSupportList_of_mapRangesN _ ξ h.2.2⟩
  termination_by structural arms

  theorem Clause.substSupportList_of_mapRangesN {p q : Nat → Prop} (cs : List Clause) (ξ : Nat → RangeIx)
      (h : Clause.SubstSupportList p q (Clause.mapRangesListN ξ cs)) : Clause.SubstSupportList p q cs := by
    cases cs with
    | nil => trivial
    | cons cl cs => cases cl with
      | mk o n k body nr =>
        exact ⟨Comp.SubstSupport.of_mapRangesN _ (liftRanges nr ξ) h.1,Clause.substSupportList_of_mapRangesN _ ξ h.2⟩
      | fail e body =>
        exact ⟨Ty.ValueSupport.of_mapRanges _ ξ h.1,Comp.SubstSupport.of_mapRangesN _ ξ h.2.1,Clause.substSupportList_of_mapRangesN _ ξ h.2.2⟩
  termination_by structural cs
end

theorem Ty.ValueSupport.subst_congr {p : Nat → Prop} {a : Ty} (h : a.ValueSupport p)
    {σ τ : Nat → Val} (hs : ∀ i, p i → σ i = τ i) : substTyValues σ a = substTyValues τ a := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact substTyValues_congr hr (fun i a hi => hs i (hd i ⟨a,hi⟩))
theorem Eff.ValueSupport.subst_congr {p : Nat → Prop} {e : Eff} (h : e.ValueSupport p)
    {σ τ : Nat → Val} (hs : ∀ i, p i → σ i = τ i) : substEffValues σ e = substEffValues τ e := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact substEffValues_congr hr (fun i a hi => hs i (hd i ⟨a,hi⟩))
theorem Tel.ValueSupport.subst_congr {p : Nat → Prop} {t : Tel} (h : t.ValueSupport p)
    {σ τ : Nat → Val} (hs : ∀ i, p i → σ i = τ i) : Tel.bind (valEnv σ) t = Tel.bind (valEnv τ) t := by
  obtain ⟨Γ,hr,hd⟩ := h
  exact telBindValues_congr hr (fun i a hi => hs i (hd i ⟨a,hi⟩))

private theorem types_subst_support_congr {p : Nat → Prop} (as : List Ty)
    (h : ∀ a ∈ as, a.ValueSupport p) {σ τ : Nat → Val} (hs : ∀ i, p i → σ i = τ i) :
    as.map (substTyValues σ) = as.map (substTyValues τ) :=
  List.map_congr_left (fun a ha => (h a ha).subst_congr hs)
private theorem rows_subst_support_congr {p : Nat → Prop} (es : List Eff)
    (h : ∀ e ∈ es, e.ValueSupport p) {σ τ : Nat → Val} (hs : ∀ i, p i → σ i = τ i) :
    es.map (substEffValues σ) = es.map (substEffValues τ) :=
  List.map_congr_left (fun e he => (h e he).subst_congr hs)
private theorem kind_subst_support_congr {p : Nat → Prop} (k : BuilderKind) (h : k.ValueSupport p)
    {σ τ : Nat → Val} (hs : ∀ i, p i → σ i = τ i) : substKind σ k = substKind τ k := by
  cases k with
  | string | bytes => rfl
  | list a => exact congrArg BuilderKind.list (Ty.ValueSupport.subst_congr h hs)
private theorem local_subst_support_congr {q : Nat → Prop} (r : LocalRef) (h : localRefValueSupport q r)
    {ρ η : Nat → LocalRef} (hq : ∀ i, q i → ρ i = η i) : r.subst ρ = r.subst η := by
  cases r with
  | bound i => exact hq i h
  | loc _ => rfl

private theorem upSubst_support_congr {p : Nat → Prop} {σ τ : Nat → Val}
    (n : Nat) (hs : ∀ i, p i → σ i = τ i) : ∀ i, upSupport n p i → upSubst n σ i = upSubst n τ i := by
  intro i hi
  by_cases hn : i < n
  · simp only [upSubst,hn,↓reduceIte]
  · simp only [upSubst,hn,↓reduceIte,hs _ (hi.resolve_left hn)]
private theorem upLocalSubst_support_congr {q : Nat → Prop} {ρ η : Nat → LocalRef}
    (n : Nat) (hq : ∀ i, q i → ρ i = η i) : ∀ i, upSupport n q i → upLocalSubst n ρ i = upLocalSubst n η i := by
  intro i hi
  by_cases hn : i < n
  · simp only [upLocalSubst,hn,↓reduceIte]
  · simp only [upLocalSubst,hn,↓reduceIte,hq _ (hi.resolve_left hn)]

mutual
  theorem Val.SubstSupport.subst_congr {p q : Nat → Prop} (v : Val) (h : v.SubstSupport p q)
      {σ τ : Nat → Val} {ρ η : Nat → LocalRef}
      (hs : ∀ i, p i → σ i = τ i) (hq : ∀ i, q i → ρ i = η i) : v.subst σ ρ = v.subst τ η := by
    cases v <;> simp only [Val.SubstSupport] at h <;> simp only [Val.subst]
    all_goals solve
      | rfl
      | exact hs _ h
      | rw [types_subst_support_congr _ h hs]
      | rw [types_subst_support_congr _ h.1 hs,rows_subst_support_congr _ h.2 hs]
      | rw [types_subst_support_congr _ h.1 hs,Comp.SubstSupport.subst_congr _ h.2 (upSubst_support_congr _ hs) (fun _ hi => hi.elim)]
      | rw [Tel.ValueSupport.subst_congr h.1 hs,Comp.SubstSupport.subst_congr _ h.2 (upSubst_support_congr _ hs) (fun _ hi => hi.elim)]
      | rw [types_subst_support_congr _ h.1 hs,Val.substSupportList_subst_congr _ h.2 hs hq]
      | rw [Val.substSupportList_subst_congr _ h hs hq]
      | rw [Ty.ValueSupport.subst_congr h.1 hs,Ty.ValueSupport.subst_congr h.2 hs]
      | rw [Val.substSupportList_subst_congr _ h.1 hs hq,Val.substSupportList_subst_congr _ h.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h hs hq]
  termination_by structural v

  theorem Val.substSupportList_subst_congr {p q : Nat → Prop} (vs : List Val) (h : Val.SubstSupportList p q vs)
      {σ τ : Nat → Val} {ρ η : Nat → LocalRef}
      (hs : ∀ i, p i → σ i = τ i) (hq : ∀ i, q i → ρ i = η i) :
      Val.substList σ vs ρ = Val.substList τ vs η := by
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [Val.substList,Val.SubstSupport.subst_congr v h.1 hs hq,Val.substSupportList_subst_congr vs h.2 hs hq]
  termination_by structural vs

  theorem Comp.SubstSupport.subst_congr {p q : Nat → Prop} (c : Comp) (h : c.SubstSupport p q)
      {σ τ : Nat → Val} {ρ η : Nat → LocalRef}
      (hs : ∀ i, p i → σ i = τ i) (hq : ∀ i, q i → ρ i = η i) : c.subst σ ρ = c.subst τ η := by
    cases c
    case checkAt k o sh bs pattern input ix =>
      cases bs <;> simp only [Comp.SubstSupport,Comp.subst] at h ⊢
      all_goals solve
        | rw [Ty.ValueSupport.subst_congr h.1 hs,Val.SubstSupport.subst_congr pattern h.2.2.1 hs hq,Val.SubstSupport.subst_congr input h.2.2.2 hs hq]
        | rw [Ty.ValueSupport.subst_congr h.1 hs,Val.SubstSupport.subst_congr _ h.2.1 hs hq,Val.SubstSupport.subst_congr pattern h.2.2.1 hs hq,Val.SubstSupport.subst_congr input h.2.2.2 hs hq]
    all_goals simp only [Comp.SubstSupport] at h
    all_goals simp only [Comp.subst]
    all_goals solve
      | rfl
      | rw [kind_subst_support_congr _ h.1 hs,Comp.SubstSupport.subst_congr _ h.2 (upSubst_support_congr _ hs) (upLocalSubst_support_congr _ hq)]
      | rw [kind_subst_support_congr _ h.1 hs,local_subst_support_congr _ h.2.1 hq,Val.substSupportList_subst_congr _ h.2.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h hs hq]
      | rw [Comp.SubstSupport.subst_congr _ h hs (fun _ hi => hi.elim)]
      | rw [Comp.SubstSupport.subst_congr _ h.1 hs hq,Comp.SubstSupport.subst_congr _ h.2 (upSubst_support_congr _ hs) (upLocalSubst_support_congr _ hq)]
      | rw [Val.SubstSupport.subst_congr _ h.1 hs hq,Val.substSupportList_subst_congr _ h.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h.1 hs hq,Comp.SubstSupport.subst_congr _ h.2.1 hs hq,Comp.SubstSupport.subst_congr _ h.2.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h.1 hs hq,Arm.substSupportList_subst_congr _ h.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h.1 hs hq,Comp.SubstSupport.subst_congr _ h.2 hs hq]
      | rw [Comp.SubstSupport.subst_congr _ h.1 hs hq,Clause.substSupportList_subst_congr _ h.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h.1 hs hq,Val.SubstSupport.subst_congr _ h.2 hs hq]
      | rw [types_subst_support_congr _ h.1 hs,Val.substSupportList_subst_congr _ h.2 hs hq]
      | rw [Val.SubstSupport.subst_congr _ h.1 hs hq,types_subst_support_congr _ h.2.1 hs,rows_subst_support_congr _ h.2.2.1 hs,Val.substSupportList_subst_congr _ h.2.2.2 hs hq]
  termination_by structural c

  theorem Arm.substSupportList_subst_congr {p q : Nat → Prop} (arms : List Arm) (h : Arm.SubstSupportList p q arms)
      {σ τ : Nat → Val} {ρ η : Nat → LocalRef}
      (hs : ∀ i, p i → σ i = τ i) (hq : ∀ i, q i → ρ i = η i) :
      Arm.substList σ arms ρ = Arm.substList τ arms η := by
    cases arms with
    | nil => rfl
    | cons a arms => cases a with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.SubstSupportList,Arm.substList] at h ⊢
        all_goals solve
          | rw [Comp.SubstSupport.subst_congr _ h.2.1 (upSubst_support_congr _ hs) (upLocalSubst_support_congr _ hq),Arm.substSupportList_subst_congr _ h.2.2 hs hq]
          | rw [Comp.SubstSupport.subst_congr _ h.1 (upSubst_support_congr _ hs) (upLocalSubst_support_congr _ hq),
              Comp.SubstSupport.subst_congr _ h.2.1 (upSubst_support_congr _ hs) (upLocalSubst_support_congr _ hq),Arm.substSupportList_subst_congr _ h.2.2 hs hq]
  termination_by structural arms

  theorem Clause.substSupportList_subst_congr {p q : Nat → Prop} (cs : List Clause) (h : Clause.SubstSupportList p q cs)
      {σ τ : Nat → Val} {ρ η : Nat → LocalRef}
      (hs : ∀ i, p i → σ i = τ i) (hq : ∀ i, q i → ρ i = η i) :
      Clause.substList σ cs ρ = Clause.substList τ cs η := by
    cases cs with
    | nil => rfl
    | cons cl cs => cases cl with
      | mk o n k body nr =>
        simp only [Clause.substList]
        rw [Comp.SubstSupport.subst_congr _ h.1
          (upSubst_support_congr _ (fun i hi => congrArg (Val.shiftEAt k 0) (hs i hi))) (fun _ hi => hi.elim),
          Clause.substSupportList_subst_congr _ h.2 hs hq]
      | fail e body =>
        simp only [Clause.substList]
        rw [Ty.ValueSupport.subst_congr h.1 hs,Comp.SubstSupport.subst_congr _ h.2.1
          (upSubst_support_congr _ (fun i hi => congrArg (Val.shiftEAt 1 0) (hs i hi))) (fun _ hi => hi.elim),
          Clause.substSupportList_subst_congr _ h.2.2 hs hq]
  termination_by structural cs
end

end
end Benitoite.Release.Refinement
