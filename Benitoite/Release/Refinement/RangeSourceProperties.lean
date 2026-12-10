import Benitoite.Release.Refinement.RangeFormation
import Benitoite.Release.Refinement.RangeCode

/-! # 項の範囲の写像によるソースの有効範囲の保存

範囲の写像 ρ が深さ `n` の範囲の位置を深さ `m` の位置へ写すとき（`RangeMapOk`）、写した項は深さ `m` で
有効範囲に収まる。閉じた具体化（`instR`）は、その特別な場合である。範囲を束縛する節（`Clause.mk` の
`nranges`）の下では写像を `liftRanges` で持ち上げ、`RangeMapOk.lift` が両方の深さを束縛の個数だけ増やす。 -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 範囲の写像が、深さ `n` の範囲変数を深さ `m` の範囲の位置へ写し、写した先の固定の範囲は
適格な正規形であること。 -/
def RangeMapOk (n m : Nat) (ρ : Nat → RangeIx) : Prop :=
  ∀ i, i < n → (ρ i).WF m ∧ ∀ r, ρ i = .fixed r → r.WF ∧ r.Canonical

theorem RangeMapOk.wf_mapIx {n m : Nat} {ρ : Nat → RangeIx} (h : RangeMapOk n m ρ)
    {ix : RangeIx} (hw : ix.WF n) : (mapIx ρ ix).WF m := by
  cases ix with
  | fixed r => exact hw
  | rvar i => exact (h i hw).1

/-- 範囲を `k` 個束縛する位置の下へ持ち上げた写像は、両方の深さを `k` だけ増やす。 -/
theorem RangeMapOk.lift {n m : Nat} {ρ : Nat → RangeIx} (h : RangeMapOk n m ρ) (k : Nat) :
    RangeMapOk (n + k) (m + k) (liftRanges k ρ) := by
  induction k with
  | zero => simpa only [Nat.add_zero, liftRanges_zero] using h
  | succ k ih =>
    intro i hi
    cases i with
    | zero =>
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [liftRanges, RangeIx.WF]; omega
      · simp only [liftRanges, reduceCtorEq] at hr
    | succ i =>
      have hi' : i < n + k := by omega
      obtain ⟨hw, hf⟩ := ih i hi'
      simp only [liftRanges]
      cases he : liftRanges k ρ i with
      | fixed r =>
        refine ⟨hf r he, fun s hs => ?_⟩
        simp only [Refinement.mapIx, RangeIx.fixed.injEq] at hs
        subst hs
        exact hf r he
      | rvar j =>
        rw [he] at hw
        refine ⟨?_, fun s hs => ?_⟩
        · simp only [Refinement.mapIx, RangeIx.WF] at hw ⊢; omega
        · simp only [Refinement.mapIx, reduceCtorEq] at hs

/-- 閉じた範囲の列による具体化は、列の長さの深さを深さ 0 へ写す。 -/
theorem RangeMapOk.of_rangeAt {rs : List RangeExpr} (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    RangeMapOk rs.length 0 (rangeAt 0 rs) := by
  intro i hi
  have he : Refinement.rangeAt 0 rs i = .fixed rs[i] := by
    simp [Refinement.rangeAt, List.getElem?_eq_getElem hi]
  rw [he]
  refine ⟨hr _ (List.getElem_mem hi), fun r hr' => ?_⟩
  obtain rfl := RangeIx.fixed.inj hr'
  exact hr _ (List.getElem_mem hi)

/-- 列の外の番号を保つ具体化は、任意の元の範囲上限も保つ。 -/
theorem RangeMapOk.rangeAt_preserves (n : Nat) {rs : List RangeExpr}
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) : RangeMapOk n n (rangeAt 0 rs) := by
  intro i hi
  simp only [rangeAt,Nat.not_lt_zero,Nat.sub_zero,↓reduceIte]
  cases he : rs[i]? with
  | none => exact ⟨hi,by intro r h; cases h⟩
  | some r =>
    exact ⟨hr r (List.mem_of_getElem? he),by intro s hs; cases hs; exact hr r (List.mem_of_getElem? he)⟩

/-! ## 型・行・依存列 -/

private theorem notContCore_rawMapRanges {a : Ty} (h : a.NotContCore) (ρ : Nat → RangeIx) :
    (a.rawMapRanges ρ).NotContCore := by
  intro b t e he
  rw [Ty.core_rawMapRanges] at he
  cases hc : a.core <;> rw [hc] at he <;> simp only [Ty.rawMapRanges, reduceCtorEq] at he
  case cont b' t' e' => exact h b' t' e' hc

private theorem wfList_sortUnique' {nr nt nv : Nat} {as : List Ty}
    (h : Ty.WFList nr nt nv as) : Ty.WFList nr nt nv (Order.sortUnique tyCompare as) := by
  rw [Ty.wfList_iff] at h ⊢
  exact fun a ha => h a (Order.mem_sortUnique.mp ha)

mutual
  /-- 範囲の位置を深さ `n` から `m` へ写す写像は、型の適格性を保つ。 -/
  theorem Ty.rawMapRanges_norm_wf {n m nt nv : Nat} {ρ : Nat → RangeIx} (a : Ty)
      (h : a.WF n nt nv) (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
      (a.rawMapRanges ρ).norm.WF m nt nv := by
    cases a <;> simp only [Ty.WF] at h <;> simp only [Ty.rawMapRanges, Ty.norm, Ty.WF]
    all_goals first | trivial | exact h | exact hρ _ h | exact Ty.rawMapRanges_norm_wf _ h hρ |
      exact rawMapRangesTys_norm_wf _ h hρ | skip
    case fn ns ps r e => exact ⟨by
        simpa only [NamesWF, Ty.normTys_eq_map, mapRangesTys_eq_map, List.length_map] using h.1,
      rawMapRangesTys_norm_wf ps h.2.1 hρ, Ty.rawMapRanges_norm_wf r h.2.2.1 hρ,
      Eff.rawMapRanges_norm_wf e h.2.2.2.1 hρ, Eff.norm_idem _⟩
    case cont a b e => exact ⟨Ty.rawMapRanges_norm_wf a h.1 hρ,
      Ty.rawMapRanges_norm_wf b h.2.1 hρ, Eff.rawMapRanges_norm_wf e h.2.2.1 hρ, Eff.norm_idem _⟩
    case map a b => exact ⟨Ty.rawMapRanges_norm_wf a h.1 hρ, Ty.rawMapRanges_norm_wf b h.2 hρ⟩
    case tapp i as => exact ⟨h.1, rawMapRangesTys_norm_wf as h.2 hρ⟩
    case refined a p =>
      exact Ty.wf_refineNorm (Ty.rawMapRanges_norm_wf a h.1 hρ) h.2.1
        ((Ty.notContCore_norm _).mpr (notContCore_rawMapRanges h.2.2 ρ))
    case dependentFn t => exact Ty.wf_foldFn (Tel.rawMapRanges_norm_wf t h hρ)
  theorem rawMapRangesTys_norm_wf {n m nt nv : Nat} {ρ : Nat → RangeIx} (as : List Ty)
      (h : Ty.WFList n nt nv as) (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
      Ty.WFList m nt nv (Ty.normTys (mapRangesTys ρ as)) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.rawMapRanges_norm_wf a h.1 hρ, rawMapRangesTys_norm_wf as h.2 hρ⟩
  theorem Eff.rawMapRanges_norm_wf {n m nt nv : Nat} {ρ : Nat → RangeIx} (e : Eff)
      (h : e.WF n nt nv) (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
      (Eff.rawMapRanges ρ e).norm.WF m nt nv := by
    cases e with
    | mk atoms fs =>
      simp only [Eff.WF] at h
      simp only [Eff.rawMapRanges, Eff.norm, Eff.WF]
      exact wfList_sortUnique' (rawMapRangesTys_norm_wf fs h hρ)
  theorem Tel.rawMapRanges_norm_wf {n m nt nv : Nat} {ρ : Nat → RangeIx} (t : Tel)
      (h : t.WF n nt nv) (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
      (Tel.norm (Tel.rawMapRanges ρ t)).WF m nt nv := by
    cases t with
    | done r e =>
      exact ⟨Ty.rawMapRanges_norm_wf r h.1 hρ, Eff.rawMapRanges_norm_wf e h.2.1 hρ, Eff.norm_idem _⟩
    | param x a t => exact ⟨Ty.rawMapRanges_norm_wf a h.1 hρ, Tel.rawMapRanges_norm_wf t h.2 hρ⟩
end

mutual
  /-- 原子の条件を写像が移すなら、範囲の写像は型の支えを移す。 -/
  theorem Ty.rawMapRanges_support {p q : Atom → Prop} {ρ : Nat → RangeIx}
      (hpq : ∀ x, p x → q (mapAtomRanges ρ x)) (a : Ty) (h : a.Support p) :
      (a.rawMapRanges ρ).Support q := by
    cases a <;> simp only [Ty.rawMapRanges, Ty.Support] at h ⊢
    all_goals first | trivial | exact Ty.rawMapRanges_support hpq _ h |
      exact mapRangesTys_support hpq _ h | exact Tel.rawMapRanges_support hpq _ h | skip
    case fn ns ps r e => exact ⟨mapRangesTys_support hpq ps h.1,
      Ty.rawMapRanges_support hpq r h.2.1, Eff.rawMapRanges_support hpq e h.2.2⟩
    case cont a b e => exact ⟨Ty.rawMapRanges_support hpq a h.1,
      Ty.rawMapRanges_support hpq b h.2.1, Eff.rawMapRanges_support hpq e h.2.2⟩
    case map a b => exact ⟨Ty.rawMapRanges_support hpq a h.1, Ty.rawMapRanges_support hpq b h.2⟩
  theorem mapRangesTys_support {p q : Atom → Prop} {ρ : Nat → RangeIx}
      (hpq : ∀ x, p x → q (mapAtomRanges ρ x)) (as : List Ty) (h : Ty.SupportList p as) :
      Ty.SupportList q (mapRangesTys ρ as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.rawMapRanges_support hpq a h.1, mapRangesTys_support hpq as h.2⟩
  theorem Eff.rawMapRanges_support {p q : Atom → Prop} {ρ : Nat → RangeIx}
      (hpq : ∀ x, p x → q (mapAtomRanges ρ x)) (e : Eff) (h : e.Support p) :
      (Eff.rawMapRanges ρ e).Support q := by
    cases e with
    | mk atoms fs =>
      simp only [Eff.Support] at h
      simp only [Eff.rawMapRanges, Eff.Support]
      refine ⟨fun x hx => ?_, mapRangesTys_support hpq fs h.2⟩
      simp only [mapRangeAtoms, decide_eq_true_eq] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hpq y (h.1 y hy)
  theorem Tel.rawMapRanges_support {p q : Atom → Prop} {ρ : Nat → RangeIx}
      (hpq : ∀ x, p x → q (mapAtomRanges ρ x)) (t : Tel) (h : t.Support p) :
      (Tel.rawMapRanges ρ t).Support q := by
    cases t with
    | done r e => exact ⟨Ty.rawMapRanges_support hpq r h.1, Eff.rawMapRanges_support hpq e h.2⟩
    | param x a t => exact ⟨Ty.rawMapRanges_support hpq a h.1, Tel.rawMapRanges_support hpq t h.2⟩
end

private theorem rowCondition_mapAtomRanges (pe : Nat → Prop) (ρ : Nat → RangeIx) :
    ∀ x, rowCondition pe x → rowCondition pe (mapAtomRanges ρ x) := by
  intro x hx
  cases x with
  | name l r => trivial
  | rho i => exact hx

private theorem rangeCondition_mapAtomRanges {n m : Nat} {ρ : Nat → RangeIx}
    (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
    ∀ x, rangeCondition n x → rangeCondition m (mapAtomRanges ρ x) := by
  intro x hx
  cases x with
  | name l r =>
    cases r with
    | fixed s => exact True.intro
    | rvar i => exact RangeIx.WF.bound (hρ (.rvar i) hx)
  | rho i => trivial

theorem Ty.SourceScoped.mapRanges {n m nt ne nv : Nat} {a : Ty} {ρ : Nat → RangeIx}
    (h : a.SourceScoped n nt ne nv) (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
    (a.mapRanges ρ).SourceScoped m nt ne nv := by
  have wf : (a.mapRanges ρ).WF m nt nv := Ty.rawMapRanges_norm_wf a h.1 hρ
  exact ⟨wf,
    (Ty.rowsIn_iff_support _ _).mpr (Ty.norm_support _
      (Ty.rawMapRanges_support (rowCondition_mapAtomRanges _ ρ) a
        ((Ty.rowsIn_iff_support _ _).mp h.2.1))),
    (Ty.rangesScoped_iff_support _ wf).mpr (Ty.norm_support _
      (Ty.rawMapRanges_support (rangeCondition_mapAtomRanges hρ) a
        ((Ty.rangesScoped_iff_support _ h.1).mp h.2.2)))⟩

theorem Eff.SourceScoped.mapRanges {n m nt ne nv : Nat} {e : Eff} {ρ : Nat → RangeIx}
    (h : e.SourceScoped n nt ne nv) (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
    (Eff.mapRanges ρ e).SourceScoped m nt ne nv := by
  have wf : (Eff.mapRanges ρ e).WF m nt nv := Eff.rawMapRanges_norm_wf e h.1 hρ
  exact ⟨wf,
    (Eff.rowsIn_iff_support _ _).mpr (Eff.norm_support _
      (Eff.rawMapRanges_support (rowCondition_mapAtomRanges _ ρ) e
        ((Eff.rowsIn_iff_support _ _).mp h.2.1))),
    (Eff.rangesScoped_iff_support _ wf).mpr (Eff.norm_support _
      (Eff.rawMapRanges_support (rangeCondition_mapAtomRanges hρ) e
        ((Eff.rangesScoped_iff_support _ h.1).mp h.2.2)))⟩

theorem Tel.sourceScoped_mapRanges {n m nt ne nv : Nat} {t : Tel} {ρ : Nat → RangeIx}
    (h : (Ty.dependentFn t).SourceScoped n nt ne nv)
    (hρ : ∀ ix : RangeIx, ix.WF n → (mapIx ρ ix).WF m) :
    (Ty.dependentFn (Tel.mapRanges ρ t)).SourceScoped m nt ne nv := by
  have wf := Tel.rawMapRanges_norm_wf t h.1 hρ
  exact ⟨wf,
    (Tel.rowsIn_iff_support _ _).mpr (Tel.norm_support _
      (Tel.rawMapRanges_support (rowCondition_mapAtomRanges _ ρ) t
        ((Tel.rowsIn_iff_support _ _).mp h.2.1))),
    (Tel.rangesScoped_iff_support _ wf).mpr (Tel.norm_support _
      (Tel.rawMapRanges_support (rangeCondition_mapAtomRanges hρ) t
        ((Tel.rangesScoped_iff_support _ h.1).mp h.2.2)))⟩

/-! ## 項 -/

private theorem type_source {n m nt ne nv : Nat} {a : Ty} {ρ : Nat → RangeIx}
    (h : a.SourceScoped n nt ne nv) (hρ : RangeMapOk n m ρ) :
    (a.mapRanges ρ).SourceScoped m nt ne nv := h.mapRanges (fun _ hw => hρ.wf_mapIx hw)

private theorem tel_source {n m nt ne nv : Nat} {t : Tel} {ρ : Nat → RangeIx}
    (h : (Ty.dependentFn t).SourceScoped n nt ne nv) (hρ : RangeMapOk n m ρ) :
    (Ty.dependentFn (Tel.mapRanges ρ t)).SourceScoped m nt ne nv :=
  Tel.sourceScoped_mapRanges h (fun _ hw => hρ.wf_mapIx hw)

private theorem tel_binders (t : Tel) (ρ : Nat → RangeIx) :
    telBinders (Tel.mapRanges ρ t) = telBinders t := by
  cases t with
  | done a e => rfl
  | param n a t =>
    simp only [Tel.mapRanges,Tel.rawMapRanges,Tel.norm,telBinders]
    exact congrArg (· + 1) (tel_binders t ρ)

private theorem types_source {n m nt ne nv : Nat} {as : List Ty} {ρ : Nat → RangeIx}
    (h : scopedTypes n nt ne nv as) (hρ : RangeMapOk n m ρ) :
    scopedTypes m nt ne nv (as.map (Ty.mapRanges ρ)) := by
  induction as with
  | nil => trivial
  | cons a as ih => exact ⟨type_source h.1 hρ,ih h.2⟩

private theorem rows_source {n m nt ne nv : Nat} {es : List Eff} {ρ : Nat → RangeIx}
    (h : scopedRows n nt ne nv es) (hρ : RangeMapOk n m ρ) :
    scopedRows m nt ne nv (es.map (Eff.mapRanges ρ)) := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h.1.mapRanges (fun _ hw => hρ.wf_mapIx hw),ih h.2⟩

private theorem kind_source {n m nt ne nv : Nat} {k : BuilderKind} {ρ : Nat → RangeIx}
    (h : k.SourceScoped n nt ne nv) (hρ : RangeMapOk n m ρ) :
    (k.mapRangesN ρ).SourceScoped m nt ne nv := by
  cases k with
  | string | bytes => trivial
  | list a => exact type_source h hρ

private theorem arguments_source {n m : Nat} {args : List RangeIx} {ρ : Nat → RangeIx}
    (h : ∀ ix ∈ args, ix.WF n ∧ ∀ r, ix = .fixed r → r.WF ∧ r.Canonical)
    (hρ : RangeMapOk n m ρ) :
    ∀ ix ∈ args.map (mapIx ρ), ix.WF m ∧ ∀ r, ix = .fixed r → r.WF ∧ r.Canonical := by
  intro ix hx
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hx
  have hw := h old ho
  cases old with
  | fixed s => exact ⟨hw.1, fun r he => hw.2 r (by simpa only [Refinement.mapIx] using he)⟩
  | rvar i => exact hρ i hw.1

mutual
  /-- 範囲の写像は、値のソースの有効範囲を深さ `n` から `m` へ移す。 -/
  theorem Val.SourceScoped.mapRangesN_of {n m nt ne nv : Nat} {v : Val} {ρ : Nat → RangeIx}
      (h : v.SourceScoped n nt ne nv) (hρ : RangeMapOk n m ρ) :
      (v.mapRangesN ρ).SourceScoped m nt ne nv := by
    cases v <;> try (exact False.elim h)
    case var => exact h
    case const | bytesV => trivial
    case fnRef => exact ⟨types_source h.1 hρ,rows_source h.2.1 hρ,arguments_source h.2.2 hρ⟩
    case prim => exact ⟨types_source h.1 hρ,rows_source h.2.1 hρ,arguments_source h.2.2 hρ⟩
    case lam ns ps body =>
      exact ⟨⟨by simpa only [List.length_map] using h.1.1,h.1.2⟩,
        types_source h.2.1 hρ,by simpa only [List.length_map] using h.2.2.mapRangesN_of hρ⟩
    case dependentLam t body =>
      exact ⟨tel_source h.1 hρ,by simpa only [tel_binders] using h.2.mapRangesN_of hρ⟩
    case con => exact ⟨types_source h.1 hρ,values_source h.2 hρ⟩
    case dict => exact ⟨types_source h.1 hρ,values_source h.2.1 hρ,arguments_source h.2.2 hρ⟩
    case list | setV => exact values_source h hρ
    case op o ts rs => exact ⟨types_source h.1 hρ,arguments_source h.2 hρ⟩
    case externalRef => exact types_source h hρ
    case raise => exact ⟨type_source h.1 hρ,type_source h.2 hρ⟩
    case mapV => exact ⟨values_source h.1 hρ,values_source h.2 hρ⟩
    case super w s => exact Val.SourceScoped.mapRangesN_of (v := w) h hρ
    case scopePattern => exact h
  termination_by structural v

  theorem values_source {n m nt ne nv : Nat} {vs : List Val} {ρ : Nat → RangeIx}
      (h : scopedValues n nt ne nv vs) (hρ : RangeMapOk n m ρ) :
      scopedValues m nt ne nv (Val.mapRangesListN ρ vs) := by
    cases vs with
    | nil => trivial
    | cons v vs => exact ⟨h.1.mapRangesN_of hρ,values_source h.2 hρ⟩
  termination_by structural vs

  /-- 範囲の写像は、計算のソースの有効範囲を深さ `n` から `m` へ移す。範囲を束縛する節の本体は、
  持ち上げた写像で深さを束縛の個数だけ増やして移す。 -/
  theorem Comp.SourceScoped.mapRangesN_of {n m nt ne nv : Nat} {c : Comp} {ρ : Nat → RangeIx}
      (h : c.SourceScoped n nt ne nv) (hρ : RangeMapOk n m ρ) :
      (c.mapRangesN ρ).SourceScoped m nt ne nv := by
    cases c with
    | builderLet k body => exact ⟨kind_source h.1 hρ,h.2.mapRangesN_of hρ⟩
    | builderOp k op ref args => exact ⟨kind_source h.1 hρ,h.2.1,values_source h.2.2 hρ⟩
    | ret v | escape v => exact Val.SourceScoped.mapRangesN_of (v := v) h hρ
    | letIn m₁ m₂ => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | app v vs => exact ⟨h.1.mapRangesN_of hρ,values_source h.2 hρ⟩
    | ite v m₁ m₂ => exact ⟨h.1.mapRangesN_of hρ,h.2.1.mapRangesN_of hρ,h.2.2.mapRangesN_of hρ⟩
    | «match» v arms => exact ⟨h.1.mapRangesN_of hρ,arms_source h.2 hρ⟩
    | lazyC body => exact Comp.SourceScoped.mapRangesN_of (c := body) h hρ
    | use v m₁ => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | handle m₁ cs => exact ⟨h.1.mapRangesN_of hρ,clauses_source h.2 hρ⟩
    | resume k v => exact ⟨h.1.mapRangesN_of hρ,h.2.mapRangesN_of hρ⟩
    | externalCall f ts vs => exact ⟨types_source h.1 hρ,values_source h.2 hρ⟩
    | issuePathBases b => exact False.elim h
    | checkAt kind name sh bases pattern input index =>
      cases bases with
      | none =>
        exact ⟨type_source h.1 hρ, hρ.wf_mapIx h.2.1,
          trivial, h.2.2.2.1.mapRangesN_of hρ, h.2.2.2.2.mapRangesN_of hρ⟩
      | some base =>
        exact ⟨type_source h.1 hρ, hρ.wf_mapIx h.2.1,
          h.2.2.1.mapRangesN_of hρ, h.2.2.2.1.mapRangesN_of hρ, h.2.2.2.2.mapRangesN_of hρ⟩
    | meth d name ts es vs rs => exact ⟨h.1.mapRangesN_of hρ,types_source h.2.1 hρ,
        rows_source h.2.2.1 hρ,values_source h.2.2.2.1 hρ,arguments_source h.2.2.2.2 hρ⟩
  termination_by structural c

  theorem arms_source {n m nt ne nv : Nat} {arms : List Arm} {ρ : Nat → RangeIx}
      (h : scopedArms n nt ne nv arms) (hρ : RangeMapOk n m ρ) :
      scopedArms m nt ne nv (Arm.mapRangesListN ρ arms) := by
    cases arms with
    | nil => trivial
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard with
        | none => exact ⟨trivial,h.2.1.mapRangesN_of hρ,arms_source h.2.2 hρ⟩
        | some g => exact ⟨h.1.mapRangesN_of hρ,h.2.1.mapRangesN_of hρ,arms_source h.2.2 hρ⟩
  termination_by structural arms

  theorem clauses_source {n m nt ne nv : Nat} {cs : List Clause} {ρ : Nat → RangeIx}
      (h : scopedClauses n nt ne nv cs) (hρ : RangeMapOk n m ρ) :
      scopedClauses m nt ne nv (Clause.mapRangesListN ρ cs) := by
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases c with
      | mk op arity k body nrs => exact ⟨h.1.mapRangesN_of (hρ.lift nrs),clauses_source h.2 hρ⟩
      | fail error body => exact ⟨type_source h.1 hρ,h.2.1.mapRangesN_of hρ,clauses_source h.2.2 hρ⟩
  termination_by structural cs
end

theorem Val.SourceScoped.mapRangesN {nr nt ne nv : Nat} {v : Val} {rs : List RangeExpr}
    (h : v.SourceScoped nr nt ne nv) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    (v.mapRangesN (rangeAt 0 rs)).SourceScoped 0 nt ne nv := by
  subst hn
  exact h.mapRangesN_of (RangeMapOk.of_rangeAt hr)

theorem Comp.SourceScoped.mapRangesN {nr nt ne nv : Nat} {m : Comp} {rs : List RangeExpr}
    (h : m.SourceScoped nr nt ne nv) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    (m.mapRangesN (rangeAt 0 rs)).SourceScoped 0 nt ne nv := by
  subst hn
  exact h.mapRangesN_of (RangeMapOk.of_rangeAt hr)

theorem Val.SourceScoped.instR {nr nt ne nv : Nat} {v : Val} {rs : List RangeExpr}
    (h : v.SourceScoped nr nt ne nv) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) : (v.instR rs).SourceScoped 0 nt ne nv := by
  cases rs with
  | nil => cases hn; exact h
  | cons r rs => exact h.mapRangesN hn hr

theorem Comp.SourceScoped.instR {nr nt ne nv : Nat} {m : Comp} {rs : List RangeExpr}
    (h : m.SourceScoped nr nt ne nv) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) : (m.instR rs).SourceScoped 0 nt ne nv := by
  cases rs with
  | nil => cases hn; exact h
  | cons r rs => exact h.mapRangesN hn hr

/-- 範囲変数 `c..c+k-1` を閉じた範囲で具体化し、`0..c-1` を保つ写像。 -/
theorem RangeMapOk.of_rangeAt_at {rs : List RangeExpr} (c : Nat) (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) :
    RangeMapOk (c + rs.length) c (rangeAt c rs) := by
  intro i hi
  by_cases hc : i < c
  · have he : Refinement.rangeAt c rs i = .rvar i := by simp [Refinement.rangeAt, hc]
    rw [he]
    exact ⟨hc, fun r hr' => by cases hr'⟩
  · have hj : i - c < rs.length := by omega
    have he : Refinement.rangeAt c rs i = .fixed rs[i - c] := by
      simp [Refinement.rangeAt, hc, List.getElem?_eq_getElem hj]
    rw [he]
    refine ⟨hr _ (List.getElem_mem hj), fun r hr' => ?_⟩
    obtain rfl := RangeIx.fixed.inj hr'
    exact hr _ (List.getElem_mem hj)

/-- 外側の範囲変数（実装の範囲パラメータ）を閉じた範囲で具体化した本体は、内側の範囲変数だけを読む。 -/
theorem Comp.SourceScoped.substR {c nr nt ne nv : Nat} {m : Comp} {rs : List RangeExpr}
    (h : m.SourceScoped (c + nr) nt ne nv) (hn : rs.length = nr)
    (hr : ∀ r ∈ rs, r.WF ∧ r.Canonical) : (m.substR c rs).SourceScoped c nt ne nv := by
  cases rs with
  | nil => cases hn; simpa only [Comp.substR, List.length_nil, Nat.add_zero] using h
  | cons r rs =>
    subst hn
    exact h.mapRangesN_of (RangeMapOk.of_rangeAt_at c hr)

end
end Benitoite.Release.Refinement
