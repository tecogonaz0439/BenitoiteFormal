import Benitoite.Release.Refinement.RangeScopedCodeBase
import Benitoite.Release.Refinement.LocalRefsFixed
import Benitoite.Release.Refinement.RangeExchange
import Benitoite.Release.Refinement.TypeShiftOrder
import Benitoite.Release.Refinement.RangeValueShift

/-! # 計算の項の範囲の写像と、項を変える操作の交換

範囲を束縛する節の本体は、全ての具体化 `body.instR us` で型付けられる。項を変える移送（局所の解決、
型の変数の移し）の帰納法の仮定は具体化した本体について述べるので、操作と具体化の交換で元の本体の
形へ戻す。値の変数の移し（`rename (shiftIndex k c)`）との交換は `Surface/OpenRangeRename.lean` にある。
-/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem telBinders_mapRanges' (t : Tel) (ρ : Nat → RangeIx) :
    telBinders (Tel.mapRanges ρ t) = telBinders t := by
  cases t with
  | done a e => rfl
  | param n a t =>
    simp only [Tel.mapRanges, Tel.rawMapRanges, Tel.norm, telBinders]
    exact congrArg (· + 1) (telBinders_mapRanges' t ρ)

/-! ## 局所の解決 -/

mutual
  theorem Val.resolveLocals_mapRangesN (v : Val) (ρ : Nat → LocalRef) (ρr : Nat → RangeIx) :
      (v.mapRangesN ρr).resolveLocals ρ = (v.resolveLocals ρ).mapRangesN ρr := by
    cases v <;> simp only [Val.mapRangesN, Val.resolveLocals, Val.resolveLocals_mapRangesN,
      Val.resolveLocalsList_mapRangesN, Comp.resolveLocals_mapRangesN, List.length_map, telBinders_mapRanges']
  theorem Val.resolveLocalsList_mapRangesN (vs : List Val) (ρ : Nat → LocalRef) (ρr : Nat → RangeIx) :
      Val.resolveLocalsList ρ (Val.mapRangesListN ρr vs) =
        Val.mapRangesListN ρr (Val.resolveLocalsList ρ vs) := by
    cases vs <;> simp only [Val.mapRangesListN, Val.resolveLocalsList, Val.resolveLocals_mapRangesN,
      Val.resolveLocalsList_mapRangesN]
  theorem Comp.resolveLocals_mapRangesN (m : Comp) (ρ : Nat → LocalRef) (ρr : Nat → RangeIx) :
      (m.mapRangesN ρr).resolveLocals ρ = (m.resolveLocals ρ).mapRangesN ρr := by
    cases m
    case checkAt k o sh bs p v ix =>
      cases bs <;> simp only [Comp.mapRangesN, Comp.resolveLocals, Val.resolveLocals_mapRangesN]
    all_goals simp only [Comp.mapRangesN, Comp.resolveLocals, Val.resolveLocals_mapRangesN,
      Val.resolveLocalsList_mapRangesN, Comp.resolveLocals_mapRangesN,
      Arm.resolveLocalsList_mapRangesN, Clause.resolveLocalsList_mapRangesN]
  theorem Arm.resolveLocalsList_mapRangesN (arms : List Arm) (ρ : Nat → LocalRef) (ρr : Nat → RangeIx) :
      Arm.resolveLocalsList ρ (Arm.mapRangesListN ρr arms) =
        Arm.mapRangesListN ρr (Arm.resolveLocalsList ρ arms) := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.mapRangesListN, Arm.resolveLocalsList, Comp.resolveLocals_mapRangesN,
          Arm.resolveLocalsList_mapRangesN]
  theorem Clause.resolveLocalsList_mapRangesN (cs : List Clause) (ρ : Nat → LocalRef) (ρr : Nat → RangeIx) :
      Clause.resolveLocalsList ρ (Clause.mapRangesListN ρr cs) =
        Clause.mapRangesListN ρr (Clause.resolveLocalsList ρ cs) := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl <;> simp only [Clause.mapRangesListN, Clause.resolveLocalsList, Comp.resolveLocals_mapRangesN,
        Clause.resolveLocalsList_mapRangesN]
end

/-- 局所の解決は、閉じた範囲の列による具体化と交換する。 -/
theorem Comp.resolveLocals_instR (m : Comp) (ρ : Nat → LocalRef) (us : List RangeExpr) :
    (m.instR us).resolveLocals ρ = (m.resolveLocals ρ).instR us := by
  cases us <;> simp only [Comp.instR, Comp.substR, Comp.resolveLocals_mapRangesN]

/-! ## 型の変数の移し -/

theorem Ty.mapRanges_shiftTypes (a : Ty) (ρ : Nat → RangeIx) (k c : Nat) :
    (shiftTypes k c a).mapRanges ρ = shiftTypes k c (a.mapRanges ρ) := by
  simp only [Ty.mapRanges, shiftTypes_mapRanges, Ty.norm_shiftTypes]

theorem Eff.mapRanges_shiftRowsTypes (e : Eff) (ρ : Nat → RangeIx) (k c : Nat) :
    Eff.mapRanges ρ (shiftRowsTypes k c e) = shiftRowsTypes k c (Eff.mapRanges ρ e) := by
  simp only [Eff.mapRanges, shiftRowsTypes_mapRanges, Eff.norm_shiftTypes]

theorem Tel.mapRanges_shiftTelTypes (t : Tel) (ρ : Nat → RangeIx) (k c : Nat) :
    Tel.mapRanges ρ (shiftTelTypes k c t) = shiftTelTypes k c (Tel.mapRanges ρ t) := by
  simp only [Tel.mapRanges, shiftTelTypes_mapRanges, Tel.norm_shiftTypes]

private theorem kind_mapRanges_shiftE (b : BuilderKind) (ρ : Nat → RangeIx) (k c : Nat) :
    BuilderKind.mapRangesN ρ (shiftKindE k c b) = shiftKindE k c (BuilderKind.mapRangesN ρ b) := by
  cases b <;> simp only [BuilderKind.mapRangesN, shiftKindE, Ty.mapRanges_shiftTypes]

mutual
  theorem Val.mapRangesN_shiftEAt (v : Val) (ρ : Nat → RangeIx) (k c : Nat) :
      (v.shiftEAt k c).mapRangesN ρ = (v.mapRangesN ρ).shiftEAt k c := by
    cases v <;> simp only [Val.shiftEAt, Val.mapRangesN, Val.mapRangesN_shiftEAt, Val.mapRangesListN_shiftEListAt,
      Comp.mapRangesN_shiftEAt, List.map_map, Function.comp_def, Ty.mapRanges_shiftTypes,
      Eff.mapRanges_shiftRowsTypes, Tel.mapRanges_shiftTelTypes]
  theorem Val.mapRangesListN_shiftEListAt (vs : List Val) (ρ : Nat → RangeIx) (k c : Nat) :
      Val.mapRangesListN ρ (Val.shiftEListAt k c vs) = Val.shiftEListAt k c (Val.mapRangesListN ρ vs) := by
    cases vs <;> simp only [Val.shiftEListAt, Val.mapRangesListN, Val.mapRangesN_shiftEAt,
      Val.mapRangesListN_shiftEListAt]
  theorem Comp.mapRangesN_shiftEAt (m : Comp) (ρ : Nat → RangeIx) (k c : Nat) :
      (m.shiftEAt k c).mapRangesN ρ = (m.mapRangesN ρ).shiftEAt k c := by
    cases m
    case checkAt kind o sh bs p v ix =>
      cases bs <;> simp only [Comp.shiftEAt, Comp.mapRangesN, Val.mapRangesN_shiftEAt, Ty.mapRanges_shiftTypes]
    all_goals simp only [Comp.shiftEAt, Comp.mapRangesN, Val.mapRangesN_shiftEAt, Val.mapRangesListN_shiftEListAt,
      Comp.mapRangesN_shiftEAt, Arm.mapRangesListN_shiftEListAt, Clause.mapRangesListN_shiftEListAt,
      kind_mapRanges_shiftE, List.map_map, Function.comp_def, Ty.mapRanges_shiftTypes, Eff.mapRanges_shiftRowsTypes]
  theorem Arm.mapRangesListN_shiftEListAt (arms : List Arm) (ρ : Nat → RangeIx) (k c : Nat) :
      Arm.mapRangesListN ρ (Arm.shiftEListAt k c arms) = Arm.shiftEListAt k c (Arm.mapRangesListN ρ arms) := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.shiftEListAt, Arm.mapRangesListN, Comp.mapRangesN_shiftEAt,
          Arm.mapRangesListN_shiftEListAt]
  theorem Clause.mapRangesListN_shiftEListAt (cs : List Clause) (ρ : Nat → RangeIx) (k c : Nat) :
      Clause.mapRangesListN ρ (Clause.shiftEListAt k c cs) = Clause.shiftEListAt k c (Clause.mapRangesListN ρ cs) := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl <;> simp only [Clause.shiftEListAt, Clause.mapRangesListN, Comp.mapRangesN_shiftEAt,
        Clause.mapRangesListN_shiftEListAt, Ty.mapRanges_shiftTypes]
end

/-- 型の変数の移しは、閉じた範囲の列による具体化と交換する。 -/
theorem Comp.shiftEAt_instR (m : Comp) (us : List RangeExpr) (k c : Nat) :
    (m.shiftEAt k c).instR us = (m.instR us).shiftEAt k c := by
  cases us <;> simp only [Comp.instR, Comp.substR, Comp.mapRangesN_shiftEAt]


/-! ## 型の代入（代入する型と行が範囲について閉じているとき） -/

/-- 型の列が範囲の変数を含まない（どの範囲の写像でも変わらない）。核の型付けの文脈は範囲の深さ 0 である。 -/
def RangeFreeTys (ts : List Ty) : Prop := ∀ ρ : Nat → RangeIx, ts.map (Ty.rawMapRanges ρ) = ts
/-- 行の列が範囲の変数を含まない。 -/
def RangeFreeEffs (es : List Eff) : Prop := ∀ ρ : Nat → RangeIx, es.map (Eff.rawMapRanges ρ) = es

theorem RangeFreeTys.map_shiftV {ts : List Ty} (h : RangeFreeTys ts) (k c : Nat) :
    RangeFreeTys (ts.map (Ty.shiftV k c)) := by
  intro ρ
  calc (ts.map (Ty.shiftV k c)).map (Ty.rawMapRanges ρ)
      = (ts.map (Ty.rawMapRanges ρ)).map (Ty.shiftV k c) := by
        simp only [List.map_map, Function.comp_def, Ty.rawMapRanges_shiftV]
    _ = ts.map (Ty.shiftV k c) := by rw [h ρ]

theorem RangeFreeEffs.map_shiftV {es : List Eff} (h : RangeFreeEffs es) (k c : Nat) :
    RangeFreeEffs (es.map (Eff.shiftV k c)) := by
  intro ρ
  calc (es.map (Eff.shiftV k c)).map (Eff.rawMapRanges ρ)
      = (es.map (Eff.rawMapRanges ρ)).map (Eff.shiftV k c) := by
        simp only [List.map_map, Function.comp_def, Eff.rawMapRanges_shiftV]
    _ = es.map (Eff.shiftV k c) := by rw [h ρ]

theorem Ty.mapRanges_substTypeAt {ts : List Ty} {es : List Eff} (hts : RangeFreeTys ts) (hes : RangeFreeEffs es)
    (a : Ty) (ρ : Nat → RangeIx) (c : Nat) :
    Ty.mapRanges ρ (substTypeAt c ts es a) = substTypeAt c ts es (Ty.mapRanges ρ a) := by
  have h := Ty.substAt_mapRanges a c ts es ρ
  rw [hts ρ, hes ρ] at h
  exact h

theorem Eff.mapRanges_substRowAt {ts : List Ty} {es : List Eff} (hts : RangeFreeTys ts) (hes : RangeFreeEffs es)
    (e : Eff) (ρ : Nat → RangeIx) (c : Nat) :
    Eff.mapRanges ρ (substRowAt c ts es e) = substRowAt c ts es (Eff.mapRanges ρ e) := by
  have h := Eff.substAt_mapRanges e c ts es ρ
  rw [hts ρ, hes ρ] at h
  exact h

theorem Tel.mapRanges_bindTypeEnvAt {ts : List Ty} {es : List Eff} (hts : RangeFreeTys ts) (hes : RangeFreeEffs es)
    (t : Tel) (ρ : Nat → RangeIx) (c : Nat) :
    Tel.mapRanges ρ (Tel.bind (typeEnvAt c ts es) t) = Tel.bind (typeEnvAt c ts es) (Tel.mapRanges ρ t) := by
  have h : Tel.mapRanges ρ (Tel.bind (typeEnvAt c ts es) t) =
      Tel.bind ((typeEnvAt c ts es).mapRanges ρ) (Tel.mapRanges ρ t) := by
    simp only [Tel.mapRanges, Tel.bind, Tel.norm_rawMapRanges, Tel.norm_rawBind]
    rw [Tel.rawBind_mapRanges t _ rfl rfl ρ]
  rw [h, typeEnvAt_mapRanges, hts ρ, hes ρ]

private theorem kind_mapRanges_substBuilderAt {ts : List Ty} {es : List Eff} (hts : RangeFreeTys ts)
    (hes : RangeFreeEffs es) (b : BuilderKind) (ρ : Nat → RangeIx) (c : Nat) :
    BuilderKind.mapRangesN ρ (substBuilderAt c ts es b) = substBuilderAt c ts es (BuilderKind.mapRangesN ρ b) := by
  cases b <;> simp only [BuilderKind.mapRangesN, substBuilderAt, Ty.mapRanges_substTypeAt hts hes]

mutual
  theorem Val.mapRangesN_substTyAt (v : Val) (ρ : Nat → RangeIx) (c : Nat) (ts : List Ty) (es : List Eff)
      (hts : RangeFreeTys ts) (hes : RangeFreeEffs es) :
      (v.substTyAt c ts es).mapRangesN ρ = (v.mapRangesN ρ).substTyAt c ts es := by
    cases v <;> simp only [Val.substTyAt, Val.mapRangesN, List.map_map, Function.comp_def, List.length_map,
      telBinders_mapRanges', Ty.mapRanges_substTypeAt hts hes, Eff.mapRanges_substRowAt hts hes,
      Tel.mapRanges_bindTypeEnvAt hts hes,
      Val.mapRangesN_substTyAt _ ρ c ts es hts hes, Val.mapRangesListN_substTyAtList _ ρ c ts es hts hes,
      Comp.mapRangesN_substTyAt _ ρ c _ _ (hts.map_shiftV _ _) (hes.map_shiftV _ _)]
  theorem Val.mapRangesListN_substTyAtList (vs : List Val) (ρ : Nat → RangeIx) (c : Nat) (ts : List Ty)
      (es : List Eff) (hts : RangeFreeTys ts) (hes : RangeFreeEffs es) :
      Val.mapRangesListN ρ (Val.substTyAtList c ts es vs) = Val.substTyAtList c ts es (Val.mapRangesListN ρ vs) := by
    cases vs <;> simp only [Val.substTyAtList, Val.mapRangesListN, Val.mapRangesN_substTyAt _ ρ c ts es hts hes,
      Val.mapRangesListN_substTyAtList _ ρ c ts es hts hes]
  theorem Comp.mapRangesN_substTyAt (m : Comp) (ρ : Nat → RangeIx) (c : Nat) (ts : List Ty) (es : List Eff)
      (hts : RangeFreeTys ts) (hes : RangeFreeEffs es) :
      (m.substTyAt c ts es).mapRangesN ρ = (m.mapRangesN ρ).substTyAt c ts es := by
    cases m
    case checkAt kind o sh bs p v ix =>
      cases bs <;> simp only [Comp.substTyAt, Comp.mapRangesN, Val.mapRangesN_substTyAt _ ρ c ts es hts hes,
        Ty.mapRanges_substTypeAt hts hes]
    all_goals simp only [Comp.substTyAt, Comp.mapRangesN, List.map_map, Function.comp_def,
      Ty.mapRanges_substTypeAt hts hes, Eff.mapRanges_substRowAt hts hes, kind_mapRanges_substBuilderAt hts hes,
      Val.mapRangesN_substTyAt _ ρ c ts es hts hes, Val.mapRangesListN_substTyAtList _ ρ c ts es hts hes,
      Comp.mapRangesN_substTyAt _ ρ c ts es hts hes,
      Comp.mapRangesN_substTyAt _ ρ c _ _ (hts.map_shiftV _ _) (hes.map_shiftV _ _),
      Arm.mapRangesListN_substTyAtList _ ρ c ts es hts hes, Clause.mapRangesListN_substTyAtList _ ρ c ts es hts hes]
  theorem Arm.mapRangesListN_substTyAtList (arms : List Arm) (ρ : Nat → RangeIx) (c : Nat) (ts : List Ty)
      (es : List Eff) (hts : RangeFreeTys ts) (hes : RangeFreeEffs es) :
      Arm.mapRangesListN ρ (Arm.substTyAtList c ts es arms) = Arm.substTyAtList c ts es (Arm.mapRangesListN ρ arms) := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.substTyAtList, Arm.mapRangesListN,
          Comp.mapRangesN_substTyAt _ ρ c _ _ (hts.map_shiftV _ _) (hes.map_shiftV _ _),
          Arm.mapRangesListN_substTyAtList _ ρ c ts es hts hes]
  theorem Clause.mapRangesListN_substTyAtList (cs : List Clause) (ρ : Nat → RangeIx) (c : Nat) (ts : List Ty)
      (es : List Eff) (hts : RangeFreeTys ts) (hes : RangeFreeEffs es) :
      Clause.mapRangesListN ρ (Clause.substTyAtList c ts es cs) =
        Clause.substTyAtList c ts es (Clause.mapRangesListN ρ cs) := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl <;> simp only [Clause.substTyAtList, Clause.mapRangesListN,
        Comp.mapRangesN_substTyAt _ _ _ _ _ (hts.map_shiftV _ _) (hes.map_shiftV _ _),
        Clause.mapRangesListN_substTyAtList _ ρ c ts es hts hes, Ty.mapRanges_substTypeAt hts hes]
end

/-- 範囲について閉じた型と行の代入は、閉じた範囲の列による具体化と交換する。 -/
theorem Comp.substTyAt_instR (m : Comp) (us : List RangeExpr) (c : Nat) (ts : List Ty) (es : List Eff)
    (hts : RangeFreeTys ts) (hes : RangeFreeEffs es) :
    (m.substTyAt c ts es).instR us = (m.instR us).substTyAt c ts es := by
  cases us <;> simp only [Comp.instR, Comp.substR, Comp.mapRangesN_substTyAt _ _ c ts es hts hes]


/-! ## 値の代入（代入する値が範囲について閉じているとき） -/

/-- 値の代入の像が範囲の変数を含まない（どの範囲の写像でも変わらない）。 -/
def RangeFreeVals (σ : Nat → Val) : Prop := ∀ (ρ : Nat → RangeIx) (i : Nat), (σ i).mapRangesN ρ = σ i

theorem RangeFreeVals.up {σ : Nat → Val} (hσ : RangeFreeVals σ) (n : Nat) : RangeFreeVals (upSubst n σ) := by
  intro ρ i
  unfold upSubst
  split
  · rfl
  · have he : (· + n) = shiftIndex n 0 := by funext j; simp [shiftIndex]
    rw [he, Surface.OpenRangeRename.val_mapRanges_shift, hσ]

theorem RangeFreeVals.shiftE {σ : Nat → Val} (hσ : RangeFreeVals σ) (k : Nat) :
    RangeFreeVals (fun i => (σ i).shiftEAt k 0) := by
  intro ρ i
  simp only [Val.mapRangesN_shiftEAt, hσ ρ i]

theorem Ty.mapRanges_substTyValues (a : Ty) (ρ : Nat → RangeIx) (σ : Nat → Val) :
    Ty.mapRanges ρ (substTyValues σ a) = substTyValues σ (Ty.mapRanges ρ a) :=
  (Ty.mapRanges_substV a ρ (fun i => (σ i).toTerm?)).symm

theorem Eff.mapRanges_substEffValues (e : Eff) (ρ : Nat → RangeIx) (σ : Nat → Val) :
    Eff.mapRanges ρ (substEffValues σ e) = substEffValues σ (Eff.mapRanges ρ e) :=
  (Eff.mapRanges_substV e ρ (fun i => (σ i).toTerm?)).symm

theorem Tel.mapRanges_bindValEnv (t : Tel) (ρ : Nat → RangeIx) (σ : Nat → Val) :
    Tel.mapRanges ρ (Tel.bind (valEnv σ) t) = Tel.bind (valEnv σ) (Tel.mapRanges ρ t) := by
  simp only [Tel.bind, Tel.mapRanges, Tel.norm_rawBind, Tel.norm_rawMapRanges, valEnv]
  rw [← Tel.rawSubstV_eq_rawBind, ← Tel.rawSubstV_eq_rawBind, Tel.rawMapRanges_rawSubstV]

private theorem kind_mapRanges_substKind (b : BuilderKind) (ρ : Nat → RangeIx) (σ : Nat → Val) :
    BuilderKind.mapRangesN ρ (substKind σ b) = substKind σ (BuilderKind.mapRangesN ρ b) := by
  cases b <;> simp only [BuilderKind.mapRangesN, substKind, Ty.mapRanges_substTyValues]

mutual
  theorem Val.mapRangesN_subst (v : Val) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeFreeVals σ)
      (τ : Nat → LocalRef) : (Val.subst σ v τ).mapRangesN ρ = Val.subst σ (v.mapRangesN ρ) τ := by
    cases v <;> simp only [Val.subst, Val.mapRangesN, List.map_map, Function.comp_def, List.length_map,
      telBinders_mapRanges', hσ ρ, Ty.mapRanges_substTyValues, Eff.mapRanges_substEffValues,
      Tel.mapRanges_bindValEnv,
      Val.mapRangesN_subst _ ρ σ hσ τ, Val.mapRangesListN_substList _ ρ σ hσ τ,
      Comp.mapRangesN_subst _ ρ _ (hσ.up _) _]
  theorem Val.mapRangesListN_substList (vs : List Val) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeFreeVals σ)
      (τ : Nat → LocalRef) :
      Val.mapRangesListN ρ (Val.substList σ vs τ) = Val.substList σ (Val.mapRangesListN ρ vs) τ := by
    cases vs <;> simp only [Val.substList, Val.mapRangesListN, Val.mapRangesN_subst _ ρ σ hσ τ,
      Val.mapRangesListN_substList _ ρ σ hσ τ]
  theorem Comp.mapRangesN_subst (m : Comp) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeFreeVals σ)
      (τ : Nat → LocalRef) : (Comp.subst σ m τ).mapRangesN ρ = Comp.subst σ (m.mapRangesN ρ) τ := by
    cases m
    case checkAt kind o sh bs p v ix =>
      cases bs <;> simp only [Comp.subst, Comp.mapRangesN, Val.mapRangesN_subst _ ρ σ hσ τ,
        Ty.mapRanges_substTyValues]
    all_goals simp only [Comp.subst, Comp.mapRangesN, List.map_map, Function.comp_def,
      Ty.mapRanges_substTyValues, Eff.mapRanges_substEffValues, kind_mapRanges_substKind,
      Val.mapRangesN_subst _ ρ σ hσ τ, Val.mapRangesListN_substList _ ρ σ hσ τ,
      Comp.mapRangesN_subst _ ρ σ hσ τ, Comp.mapRangesN_subst _ ρ _ (hσ.up _) _,
      Arm.mapRangesListN_substList _ ρ σ hσ τ, Clause.mapRangesListN_substList _ ρ σ hσ τ]
  theorem Arm.mapRangesListN_substList (arms : List Arm) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeFreeVals σ)
      (τ : Nat → LocalRef) :
      Arm.mapRangesListN ρ (Arm.substList σ arms τ) = Arm.substList σ (Arm.mapRangesListN ρ arms) τ := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.substList, Arm.mapRangesListN, Comp.mapRangesN_subst _ _ _ (hσ.up _) _,
          Arm.mapRangesListN_substList _ ρ σ hσ τ]
  theorem Clause.mapRangesListN_substList (cs : List Clause) (ρ : Nat → RangeIx) (σ : Nat → Val)
      (hσ : RangeFreeVals σ) (τ : Nat → LocalRef) :
      Clause.mapRangesListN ρ (Clause.substList σ cs τ) = Clause.substList σ (Clause.mapRangesListN ρ cs) τ := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl <;> simp only [Clause.substList, Clause.mapRangesListN,
        Comp.mapRangesN_subst _ _ _ ((hσ.shiftE _).up _) _, Ty.mapRanges_substTyValues,
        Clause.mapRangesListN_substList _ ρ σ hσ τ]
end

/-- 範囲について閉じた値の代入は、閉じた範囲の列による具体化と交換する。 -/
theorem Comp.subst_instR (m : Comp) (us : List RangeExpr) (σ : Nat → Val) (hσ : RangeFreeVals σ)
    (τ : Nat → LocalRef) : (Comp.subst σ m τ).instR us = Comp.subst σ (m.instR us) τ := by
  cases us <;> simp only [Comp.instR, Comp.substR, Comp.mapRangesN_subst _ _ σ hσ τ]


/-! ## 値の代入（一般の形。代入する値も範囲の写像で写す） -/


theorem valEnv_mapRangesN (σ : Nat → Val) (ρ : Nat → RangeIx) :
    valEnv (fun i => (σ i).mapRangesN ρ) = valEnv σ := by
  simp only [valEnv, Val.toTerm?_mapRangesN]

theorem substTyValues_mapRangesN (σ : Nat → Val) (ρ : Nat → RangeIx) :
    substTyValues (fun i => (σ i).mapRangesN ρ) = substTyValues σ := by
  funext a; simp only [substTyValues, valEnv_mapRangesN]

theorem substEffValues_mapRangesN (σ : Nat → Val) (ρ : Nat → RangeIx) :
    substEffValues (fun i => (σ i).mapRangesN ρ) = substEffValues σ := by
  funext e; simp only [substEffValues, valEnv_mapRangesN]

theorem substKind_mapRangesN (σ : Nat → Val) (ρ : Nat → RangeIx) :
    substKind (fun i => (σ i).mapRangesN ρ) = substKind σ := by
  funext b; cases b <;> simp only [substKind, substTyValues_mapRangesN]

theorem upSubst_mapRangesN (n : Nat) (σ : Nat → Val) (ρ : Nat → RangeIx) :
    upSubst n (fun i => (σ i).mapRangesN ρ) = fun i => (upSubst n σ i).mapRangesN ρ := by
  funext i
  unfold upSubst
  split
  · rfl
  · have he : (· + n) = shiftIndex n 0 := by funext j; simp [shiftIndex]
    rw [he, Surface.OpenRangeRename.val_mapRanges_shift]

/-- 値の代入の像が範囲の変数を含まない（範囲の写像の結果が写像に依らない）。型の注釈の正規化は許す。
節の本体へ入る値は、節の範囲の束縛で持ち上げた写像で写るので、この条件が要る。 -/
def RangeIndepVals (σ : Nat → Val) : Prop :=
  ∀ (ρ ρ' : Nat → RangeIx) (i : Nat), (σ i).mapRangesN ρ = (σ i).mapRangesN ρ'

theorem RangeIndepVals.up {σ : Nat → Val} (hσ : RangeIndepVals σ) (n : Nat) : RangeIndepVals (upSubst n σ) := by
  intro ρ ρ' i
  unfold upSubst
  split
  · rfl
  · have he : (· + n) = shiftIndex n 0 := by funext j; simp [shiftIndex]
    rw [he, Surface.OpenRangeRename.val_mapRanges_shift, Surface.OpenRangeRename.val_mapRanges_shift, hσ ρ ρ']

theorem RangeIndepVals.shiftE {σ : Nat → Val} (hσ : RangeIndepVals σ) (k : Nat) :
    RangeIndepVals (fun i => (σ i).shiftEAt k 0) := by
  intro ρ ρ' i
  simp only [Val.mapRangesN_shiftEAt, hσ ρ ρ' i]

/-- 範囲について閉じた値（`RangeFreeVals`）は、範囲の変数を含まない。 -/
theorem RangeFreeVals.indep {σ : Nat → Val} (hσ : RangeFreeVals σ) : RangeIndepVals σ := by
  intro ρ ρ' i; rw [hσ ρ i, hσ ρ' i]

mutual
  theorem Val.mapRangesN_subst' (v : Val) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeIndepVals σ) (τ : Nat → LocalRef) :
      (Val.subst σ v τ).mapRangesN ρ = Val.subst (fun i => (σ i).mapRangesN ρ) (v.mapRangesN ρ) τ := by
    cases v <;> simp only [Val.subst, Val.mapRangesN, List.map_map, Function.comp_def, List.length_map,
      telBinders_mapRanges', Ty.mapRanges_substTyValues, Eff.mapRanges_substEffValues,
      Tel.mapRanges_bindValEnv, substTyValues_mapRangesN, substEffValues_mapRangesN, valEnv_mapRangesN,
      upSubst_mapRangesN, Val.mapRangesN_subst' _ ρ σ hσ τ, Val.mapRangesListN_substList' _ ρ σ hσ τ,
      Comp.mapRangesN_subst' _ ρ _ (hσ.up _) _]
  theorem Val.mapRangesListN_substList' (vs : List Val) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeIndepVals σ) (τ : Nat → LocalRef) :
      Val.mapRangesListN ρ (Val.substList σ vs τ) =
        Val.substList (fun i => (σ i).mapRangesN ρ) (Val.mapRangesListN ρ vs) τ := by
    cases vs <;> simp only [Val.substList, Val.mapRangesListN, Val.mapRangesN_subst' _ ρ σ hσ τ,
      Val.mapRangesListN_substList' _ ρ σ hσ τ]
  theorem Comp.mapRangesN_subst' (m : Comp) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeIndepVals σ) (τ : Nat → LocalRef) :
      (Comp.subst σ m τ).mapRangesN ρ = Comp.subst (fun i => (σ i).mapRangesN ρ) (m.mapRangesN ρ) τ := by
    cases m
    case checkAt kind o sh bs p v ix =>
      cases bs <;> simp only [Comp.subst, Comp.mapRangesN, Val.mapRangesN_subst' _ ρ σ hσ τ, Ty.mapRanges_substTyValues,
        substTyValues_mapRangesN]
    all_goals simp only [Comp.subst, Comp.mapRangesN, List.map_map, Function.comp_def,
      Ty.mapRanges_substTyValues, Eff.mapRanges_substEffValues, kind_mapRanges_substKind,
      substTyValues_mapRangesN, substEffValues_mapRangesN, substKind_mapRangesN, upSubst_mapRangesN,
      Val.mapRangesN_subst' _ ρ σ hσ τ, Val.mapRangesListN_substList' _ ρ σ hσ τ, Comp.mapRangesN_subst' _ ρ σ hσ τ,
      Comp.mapRangesN_subst' _ ρ _ (hσ.up _) _,
      Arm.mapRangesListN_substList' _ ρ σ hσ τ, Clause.mapRangesListN_substList' _ ρ σ hσ τ]
  theorem Arm.mapRangesListN_substList' (arms : List Arm) (ρ : Nat → RangeIx) (σ : Nat → Val) (hσ : RangeIndepVals σ) (τ : Nat → LocalRef) :
      Arm.mapRangesListN ρ (Arm.substList σ arms τ) =
        Arm.substList (fun i => (σ i).mapRangesN ρ) (Arm.mapRangesListN ρ arms) τ := by
    cases arms with
    | nil => rfl
    | cons arm arms =>
      cases arm with
      | mk alts guard body =>
        cases guard <;> simp only [Arm.substList, Arm.mapRangesListN, upSubst_mapRangesN,
          Comp.mapRangesN_subst' _ ρ _ (hσ.up _) _, Arm.mapRangesListN_substList' _ ρ σ hσ τ]
  theorem Clause.mapRangesListN_substList' (cs : List Clause) (ρ : Nat → RangeIx) (σ : Nat → Val)
      (hσ : RangeIndepVals σ) (τ : Nat → LocalRef) :
      Clause.mapRangesListN ρ (Clause.substList σ cs τ) =
        Clause.substList (fun i => (σ i).mapRangesN ρ) (Clause.mapRangesListN ρ cs) τ := by
    cases cs with
    | nil => rfl
    | cons cl cs =>
      cases cl <;> simp only [Clause.substList, Clause.mapRangesListN, ← Val.mapRangesN_shiftEAt,
        upSubst_mapRangesN, Comp.mapRangesN_subst' _ _ _ ((hσ.shiftE _).up _) _,
        ((hσ.shiftE _).up _) _ ρ, Ty.mapRanges_substTyValues, substTyValues_mapRangesN,
        Clause.mapRangesListN_substList' _ ρ σ hσ τ]
end

/-- 値の代入は、閉じた範囲の列による具体化と、代入する値も具体化する形で交換する（代入する値が範囲の変数を含まないとき。型の注釈の正規化は許す）。 -/
theorem Comp.subst_instR' (m : Comp) (us : List RangeExpr) (σ : Nat → Val) (hσ : RangeIndepVals σ) (τ : Nat → LocalRef) :
    (Comp.subst σ m τ).instR us = Comp.subst (fun i => (σ i).instR us) (m.instR us) τ := by
  cases us with
  | nil => simp only [Comp.instR, Comp.substR, Val.instR, Val.substR]
  | cons u us => simp only [Comp.instR, Comp.substR, Val.instR, Val.substR, Comp.mapRangesN_subst' _ _ σ hσ τ]

end
end Benitoite.Release.Refinement
