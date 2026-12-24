import Benitoite.Release.Refinement.Surface.ReflectChecker
import Benitoite.Release.Refinement.Surface.CheckOpen

/-! # 開いた経路の検査器の、規則ごとの分解の事実

開いた経路の検査器（`CheckOpen.checkExprAt` など。範囲の引数を持つ関数と、本体に範囲の節を持つ関数を型付けする）について、
本体の写しの言明が使う規則ごとの分解の事実（`ReflectChecker.Spec`）を示す（`CheckOpen.reflectChecker_spec`）。

開いた経路の検査器は、頭の探索と依存列の具体化に範囲の実引数の写し（`CheckOpenArguments.openRangeTel`）と開いた形成の
検査を使う。範囲の写しは型の範囲の添字だけを替えるので、型の sort の位置を変えない
（`CheckOpenArguments.openRangeTy_reflectSlot`・`CheckOpenArguments.openRangeTel_reflectResult_sort`）。部分型の検査は
閉じた経路と同じ `Check.subtype` である。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-! ## 範囲の写しと型の位置 -/

namespace CheckOpenArguments
open CheckArguments

theorem mapTypeRanges_reflectSlot (atoms : List Atom) (ρ : Nat → RangeIx) :
    (a : Ty) → (mapTypeRanges atoms ρ a).reflectSlot = a.reflectSlot
  | .refined a _ => mapTypeRanges_reflectSlot atoms ρ a
  | .tvar _ => rfl
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .list _ | .fn .. | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl

theorem mapTypeRanges_sort? (atoms : List Atom) (ρ : Nat → RangeIx) :
    (a : Ty) → (mapTypeRanges atoms ρ a).sort? = a.sort?
  | .refined a _ => mapTypeRanges_sort? atoms ρ a
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .list _ | .fn .. | .tvar _ | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl

/-- 範囲の実引数の写しは、型の sort の位置を変えない。 -/
theorem openRangeTy_reflectSlot (q : CheckFormation.Input) (xs : List RangeIx) (a : Ty) :
    (openRangeTy q xs a).reflectSlot = a.reflectSlot := by
  unfold openRangeTy
  split
  · rfl
  · rw [Ty.reflectSlot_normWith, mapTypeRanges_reflectSlot]

theorem mapTypeRanges_noTopApp (atoms : List Atom) (ρ : Nat → RangeIx) :
    (a : Ty) → a.NoTopApp → (mapTypeRanges atoms ρ a).NoTopApp
  | .refined a _, h => fun i as hs =>
      mapTypeRanges_noTopApp atoms ρ a (fun i as h' => h i as (by simpa only [Ty.core] using h')) i as
        (by simpa only [mapTypeRanges, Ty.core] using hs)
  | .tapp i as, h => absurd rfl (h i as)
  | .base _, _ | .opaque .., _ | .data .., _ | .list _, _ | .fn .., _ | .tvar _, _ | .reference _, _ | .lazy _, _
  | .cont .., _ | .map .., _ | .set _, _ | .bytes, _ | .dict .., _ | .ctor _, _ | .dependentFn _, _
  | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
      intro i as hs; simp [mapTypeRanges] at hs

/-- 範囲の実引数の写しは、最上位が型構成子の変数の適用でないことを保つ。 -/
theorem openRangeTy_noTopApp (q : CheckFormation.Input) (xs : List RangeIx) (a : Ty) (h : a.NoTopApp) :
    (openRangeTy q xs a).NoTopApp := by
  unfold openRangeTy
  split
  · exact h
  · exact Ty.noTopApp_normWith _ _ (mapTypeRanges_noTopApp _ _ a h)

/-- 範囲の実引数の写しの後に型引数で具体化しても、型の位置は写す前に具体化した型と同じ（最上位が型構成子の変数の
適用でない型）。 -/
theorem openRangeTy_substTy_reflectSlot (q : CheckFormation.Input) (xs : List RangeIx) (ts : List Ty)
    (es : List Eff) (a : Ty) (ha : a.NoTopApp) :
    (CheckFormation.substTy q ts es (openRangeTy q xs a)).reflectSlot =
      (CheckFormation.substTy q ts es a).reflectSlot := by
  unfold CheckFormation.substTy
  rw [Ty.reflectSlot_normWith, Ty.reflectSlot_normWith, Ty.reflectSlot_rawBind _ _ (openRangeTy_noTopApp q xs a ha),
    Ty.reflectSlot_rawBind _ _ ha, openRangeTy_reflectSlot]

theorem mapTelRanges_reflectResult_sort {s : «Sort»} (atoms : List Atom) (ρ : Nat → RangeIx) :
    (t : Tel) → t.reflectResult.sort? = some s → (mapTelRanges atoms ρ t).reflectResult.sort? = some s
  | .done r _, h => by
      show (mapTypeRanges atoms ρ r).sort? = some s
      rw [mapTypeRanges_sort?]; exact h
  | .param _ _ t, h => mapTelRanges_reflectResult_sort atoms ρ t h

/-- 範囲の実引数の写しは、依存列の結果の型の固定の sort を変えない。 -/
theorem openRangeTel_reflectResult_sort {s : «Sort»} (q : CheckFormation.Input) (xs : List RangeIx) (t : Tel)
    (h : t.reflectResult.sort? = some s) : (openRangeTel q xs t).reflectResult.sort? = some s := by
  unfold openRangeTel
  split
  · exact h
  · exact Tel.reflectResult_sort_normWith _ _ (mapTelRanges_reflectResult_sort _ _ t h)

/-- 開いた経路の頭の探索が組込みの名前に返す依存列は、組込みの依存列を範囲の実引数で写し、型引数で具体化したもの。 -/
theorem head_primName_tel {q : CheckFormation.Input} {D : Declarations} {builtinSource : BuiltinSource}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckOpenArguments.head q D builtinSource sat admits admitsR caller C Γ path (.primName b ts es xs) g =
      some (t, ds)) :
    ∃ sg, builtinSource.builtins.sig b = some sg ∧ t = CheckFormation.instTel q (openRangeTel q xs sg.tel) ts es := by
  cases g <;> simp only [CheckOpenArguments.head, reduceCtorEq] at h
  cases hb : builtinSource.builtins.sig b with
  | none => simp [hb] at h
  | some sg =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · cases h2; exact ⟨sg, rfl, rfl⟩
    · cases h2

/-- 開いた経路の依存列の具体化の検査が通れば、照らす結果の型は依存列の結果の型の（範囲の対象でない）固定の sort を持つ。 -/
theorem valsTel_result_sort {q : CheckFormation.Input} {D : Declarations} {builtinSource : BuiltinSource}
    {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {s : «Sort»}
    (hx : ∀ k, s ≠ .target k) :
    (path : List Nat) → (vs : List Val) → (t : Tel) → (r : Ty) → (e : Eff) → (gs : List ElemGuide) →
    CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path vs t r e gs = true →
    t.reflectResult.sort? = some s → r.sort? = some s
  | path, [], .done a f, r, e, [], h, hs => by
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      exact tyEqWith_sort q.atoms hx a r h.1 hs
  | path, v :: vs, .param n a rest, r, e, .mk b g c :: gs, h, hs => by
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      exact CheckOpenArguments.valsTel_result_sort hx (path ++ [2]) vs (CheckFormation.bindValueTel q v rest) r e gs
        h.2.2.2 (Tel.reflectResult_sort_normWith _ _ (Tel.reflectResult_sort_rawBind _ _ hs))
  | _, [], .param .., _, _, _, h, _ => by simp [CheckOpenArguments.valsTel] at h
  | _, [], .done .., _, _, _ :: _, h, _ => by simp [CheckOpenArguments.valsTel] at h
  | _, _ :: _, .done .., _, _, _, h, _ => by simp [CheckOpenArguments.valsTel] at h
  | _, _ :: _, .param .., _, _, [], h, _ => by simp [CheckOpenArguments.valsTel] at h

end CheckOpenArguments

/-! ## 規則ごとの検査の成功の形 -/

theorem CheckOpen.checkExprAt_sub_compatible {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true) :
    CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧
      SlotCompatible (h.ty 0).reflectSlot a.reflectSlot := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, (Check.subtype_sound (hh.ty 0) ha hh hc.2.2.1).reflectSlot_compatible⟩

theorem CheckOpen.checkExprAt_refine_slot {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true) :
    CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧
      (h.ty 0).reflectSlot = a.reflectSlot := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · split at hc
    · simp only [Bool.and_eq_true] at hc
      have heq := (CheckCompare.rawTyEq_spec
        (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
      refine ⟨hc.2.1, ?_⟩
      rw [← heq]
      rfl
    · simp at hc
  · simp at hc

theorem CheckOpen.checkBlockAt_sub_compatible {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff}
    {h : Hints} {g' : Guide} (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true) :
    CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧
      SlotCompatible (h.ty 0).reflectSlot a.reflectSlot := by
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true] at hc
  exact ⟨hc.1, (Check.subtype_sound (hh.ty 0) ha hh hc.2.1).reflectSlot_compatible⟩

/-- 開いた経路の符号の反転の規則（`E_Neg`）の検査の成功の形。 -/
theorem CheckOpen.checkExprAt_neg {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff}
    {hh : Hints} {gx : Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true) :
    ∃ b ts sg ds lt, q.opPrim .neg t = some (b, ts) ∧
      CheckOpen.head q rows C Γ path (.primName b ts [] []) hh 0 = some (sg, ds) ∧
      hh.operatorTypes [t] = [lt] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) x lt ε gx = true ∧
      CheckOpen.valsTel q C Γ 1 (bindParams Γ [lt]) (liftMany 1 Φ) path [.var 0] (Tel.shiftV 1 0 sg) (hh.ty 0)
        (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ [lt]) (liftMany 1 Φ) hh 0 (hh.ty 0) (a.shiftV 1 0) = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i b ts hop
    split at hc
    · rename_i sg ds hhd
      split at hc
      · rename_i lt hl
        simp only [Check.allChecks, Bool.and_eq_true] at hc
        exact ⟨b, ts, sg, ds, lt, hop, hhd, hl, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
      · cases hc
    · cases hc
  · cases hc

/-- 開いた経路の二項演算の規則（`E_Binary`）の検査の成功の形。 -/
theorem CheckOpen.checkExprAt_binary {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr}
    {a : Ty} {ε : Eff} {hh : Hints} {gl gr : Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) =
      true) :
    ∃ b ts sg ds lt ut, q.opPrim (.binary op) t = some (b, ts) ∧
      CheckOpen.head q rows C Γ path (.primName b ts [] []) hh 0 = some (sg, ds) ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l lt ε gl = true ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 1) r ut ε gr = true ∧
      CheckOpen.valsTel q C Γ 2 (bindParams Γ [lt, ut]) (liftMany 2 Φ) path [.var 1, .var 0] (Tel.shiftV 2 0 sg)
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ [lt, ut]) (liftMany 2 Φ) hh 0 (hh.ty 0) (a.shiftV 2 0) = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i b ts hop
    split at hc
    · rename_i sg ds hhd
      split at hc
      · rename_i lt ut hl
        simp only [Check.allChecks, Bool.and_eq_true] at hc
        exact ⟨b, ts, sg, ds, lt, ut, hop, hhd, hl, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.1⟩
      · cases hc
    · cases hc
  · cases hc

/-- 開いた経路の頭の探索が組込みの名前に返す依存列の結果の型は、組込みの署名の結果の型の固定の sort を持つ。 -/
theorem CheckOpen.head_prim_result_sort {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {h : Hints} {i : Nat}
    {t : Tel} {ds : List DictEv} {s : «Sort»}
    (hh : CheckOpen.head q rows C Γ path (.primName b ts es xs) h i = some (t, ds))
    (hf : ∀ sg : PrimSig, q.B.sig b = some sg → sg.ret.sort? = some s) :
    t.reflectResult.sort? = some s := by
  unfold CheckOpen.head at hh
  obtain ⟨sg, hsg, rfl⟩ := CheckOpenArguments.head_primName_tel hh
  refine Tel.reflectResult_sort_instTel _ _ _ _ (CheckOpenArguments.openRangeTel_reflectResult_sort _ _ _ ?_)
  rw [PrimSig.tel, Tel.reflectResult_signatureTel]
  exact hf sg hsg

/-- 開いた経路の演算子の規則の結果の位置（`Check.operator_fixed_slot` の開いた経路の版）。 -/
theorem CheckOpen.operator_fixed_slot {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {h : Hints} {sg : Tel} {ds : List DictEv} {k : Nat}
    {Γ' : Ctx} {Φ' : List Pred} {vs : List Val} {a : Ty} {s : «Sort»}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms) (hx : ∀ k, s ≠ .target k)
    (hsig : ∀ psig : PrimSig, q.B.sig b = some psig → psig.ret.sort? = some s)
    (hhd : CheckOpen.head q rows C Γ path (.primName b ts [] []) h 0 = some (sg, ds))
    (hv : CheckOpen.valsTel q C Γ k Γ' Φ' path vs (Tel.shiftV k 0 sg) (h.ty 0) (h.eff 0) h 0 = true)
    (hsub : Check.subtype q Γ' Φ' h 0 (h.ty 0) (a.shiftV k 0) = true) :
    SlotCompatible (.fixed s) a.reflectSlot := by
  have hr : (h.ty 0).sort? = some s :=
    CheckOpenArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
      (Tel.reflectResult_sort_shiftV _ _ _ (CheckOpen.head_prim_result_sort hhd hsig))
  have ha' : (a.shiftV k 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 0) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 0)).mpr hr] at hle
  exact hle

/-! ## 開いた経路の検査器の組 -/

/-- 開いた経路の検査器の組。 -/
def CheckOpen.reflectChecker : ReflectChecker where
  checkExprAt := CheckOpen.checkExprAt
  checkBlockAt := CheckOpen.checkBlockAt
  checkArmsAt := CheckOpen.checkArmsAt
  checkTypesAt := CheckOpen.checkTypesAt

theorem CheckOpen.reflectChecker_sub : CheckOpen.reflectChecker.SubSpec :=
  fun ha hh hc => CheckOpen.checkExprAt_sub_compatible ha hh hc

theorem CheckOpen.reflectChecker_refine : CheckOpen.reflectChecker.RefineSpec :=
  fun ha hh hc => CheckOpen.checkExprAt_refine_slot ha hh hc

theorem CheckOpen.reflectChecker_blockSub : CheckOpen.reflectChecker.BlockSubSpec :=
  fun ha hh hc => CheckOpen.checkBlockAt_sub_compatible ha hh hc

theorem CheckOpen.reflectChecker_neg : CheckOpen.reflectChecker.NegSpec := by
  intro q rows Δ C Γ Φ R p path t x a ε hh gx ha hhs hc
  obtain ⟨b, ts, sg, ds, lt, hop, hhd, hl, hx, hv, hsub⟩ := CheckOpen.checkExprAt_neg (p := p) hc
  exact ⟨b, ts, lt, hop, hl, hx, fun s hs hsig => CheckOpen.operator_fixed_slot ha hhs hs hsig hhd hv hsub⟩

theorem CheckOpen.reflectChecker_binary : CheckOpen.reflectChecker.BinarySpec := by
  intro q rows Δ C Γ Φ R p path op t l r a ε hh gl gr ha hhs hc
  obtain ⟨b, ts, sg, ds, lt, ut, hop, hhd, hlu, hl, hr, hv, hsub⟩ := CheckOpen.checkExprAt_binary (p := p) hc
  exact ⟨b, ts, lt, ut, hop, hlu, hl, hr,
    fun s hs hsig => CheckOpen.operator_fixed_slot ha hhs hs hsig hhd hv hsub⟩

theorem CheckOpen.reflectChecker_unknown : CheckOpen.reflectChecker.UnknownSpec := by
  refine ⟨fun {q rows Δ C Γ Φ R p path e a ε} => ?_, fun {q rows Δ C Γ Φ R p path b a ε} => ?_⟩
  · show CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε .unknown = false
    rw [CheckOpen.checkExprAt.eq_def]; simp
  · show CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b a ε .unknown = false
    rw [CheckOpen.checkBlockAt.eq_def]; simp

theorem CheckOpen.reflectChecker_layerMismatch : CheckOpen.reflectChecker.LayerMismatchSpec := by
  refine ⟨fun {q rows Δ C Γ Φ R p path e a ε h g'} => ?_, fun {q rows Δ C Γ Φ R p path b a ε h g'} => ?_,
    fun {q rows Δ C Γ Φ R p path b a ε h g'} => ?_⟩
  · show CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .B_Sub h [g']) = false
    rw [CheckOpen.checkExprAt.eq_def]; simp
  · show CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .E_Sub h [g']) = false
    rw [CheckOpen.checkBlockAt.eq_def]; simp
  · show CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .E_Refine h [g']) = false
    rw [CheckOpen.checkBlockAt.eq_def]; simp

theorem CheckOpen.reflectChecker_paren : CheckOpen.reflectChecker.ParenSpec := by
  intro q rows Δ C Γ Φ R p path x a ε h ge hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε (.node .E_Paren h [ge]) = true at hc
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.2

theorem CheckOpen.reflectChecker_blockE : CheckOpen.reflectChecker.BlockExprSpec := by
  intro q rows Δ C Γ Φ R p path b a ε h gb hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.block b) a ε (.node .E_Block h [gb]) = true at hc
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.2

theorem CheckOpen.reflectChecker_last : CheckOpen.reflectChecker.LastSpec := by
  intro q rows Δ C Γ Φ R p path e a ε h ge hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.last e) a ε (.node .B_Last h [ge]) = true at hc
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.2

/-- 開いた経路の検査器は、核の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_coreSpec : CheckOpen.reflectChecker.CoreSpec where
  expr_sub := CheckOpen.reflectChecker_sub
  expr_refine := CheckOpen.reflectChecker_refine
  block_sub := CheckOpen.reflectChecker_blockSub
  unknown := CheckOpen.reflectChecker_unknown
  layer_mismatch := CheckOpen.reflectChecker_layerMismatch
  paren_inv := CheckOpen.reflectChecker_paren
  blockE_inv := CheckOpen.reflectChecker_blockE
  last_inv := CheckOpen.reflectChecker_last

/-- 開いた経路の検査器は、演算子の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_opSpec : CheckOpen.reflectChecker.OpSpec where
  neg_inv := CheckOpen.reflectChecker_neg
  binary_inv := CheckOpen.reflectChecker_binary

theorem CheckOpen.reflectChecker_return : CheckOpen.reflectChecker.ReturnSpec := by
  intro q rows Δ C Γ Φ R path t x a ε rule hh ge hr hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R .tail path (.returnE t x) a ε (.node rule hh [ge]) = true at hc
  rcases hr with rfl | rfl
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases R with
    | none => simp at hc
    | some r =>
      simp only [Bool.and_eq_true] at hc
      exact ⟨r, rfl, hc.1, hc.2⟩
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases R with
    | none => simp at hc
    | some r => simp at hc

theorem CheckOpen.reflectChecker_const : CheckOpen.reflectChecker.ConstSpec := by
  intro q rows Δ C Γ Φ R p path t body a ε hh gb hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.constE t body) a ε (.node .E_Const hh [gb]) = true at hc
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.resultEq] at hc
  obtain ⟨_, ⟨hta, _⟩, hcb⟩ := hc
  exact ⟨hta, hcb⟩

theorem CheckOpen.reflectChecker_not : CheckOpen.reflectChecker.NotSpec := by
  intro q rows Δ C Γ Φ R p path x a ε hh ge hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.not x) a ε (.node .E_Not hh [ge]) = true at hc
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

theorem CheckOpen.reflectChecker_ite : CheckOpen.reflectChecker.IteSpec := by
  intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true at hc
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩

/-- 開いた経路の検査器は、制御の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_controlSpec : CheckOpen.reflectChecker.ControlSpec where
  return_inv := CheckOpen.reflectChecker_return
  const_inv := CheckOpen.reflectChecker_const
  not_inv := CheckOpen.reflectChecker_not
  ite_inv := CheckOpen.reflectChecker_ite

theorem CheckOpen.reflectChecker_empty : CheckOpen.reflectChecker.EmptySpec := by
  intro q rows Δ C Γ Φ R p path a ε hh hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path .empty a ε (.node .B_Empty hh []) = true at hc
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.resultEq] at hc
  exact hc.2.1

theorem CheckOpen.reflectChecker_bind : CheckOpen.reflectChecker.BindSpec := by
  intro q rows Δ C Γ Φ R p path n t e rest a ε hh ge gr hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.bind n t e rest) a ε (.node .B_Bind hh [ge, gr]) = true at hc
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

theorem CheckOpen.reflectChecker_discard : CheckOpen.reflectChecker.DiscardSpec := by
  intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.discard e rest) a ε (.node .B_Discard hh [ge, gr]) = true at hc
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

theorem CheckOpen.reflectChecker_lastBind : CheckOpen.reflectChecker.LastBindSpec := by
  intro q rows Δ C Γ Φ R p path n t e a ε hh ge hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.lastBind n t e) a ε (.node .B_LastBind hh [ge]) = true at hc
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.2.1, hc.2.2⟩

theorem CheckOpen.reflectChecker_lastDiscard : CheckOpen.reflectChecker.LastDiscardSpec := by
  intro q rows Δ C Γ Φ R p path e a ε hh ge hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.lastDiscard e) a ε (.node .B_LastDiscard hh [ge]) = true at hc
  rw [CheckOpen.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.2.1, hc.2.2⟩

/-- 開いた経路の検査器は、ブロックの組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_blockSpec : CheckOpen.reflectChecker.BlockSpec where
  empty_inv := CheckOpen.reflectChecker_empty
  bind_inv := CheckOpen.reflectChecker_bind
  discard_inv := CheckOpen.reflectChecker_discard
  lastBind_inv := CheckOpen.reflectChecker_lastBind
  lastDiscard_inv := CheckOpen.reflectChecker_lastDiscard

/-- 開いた経路の検査器は、規則ごとの分解の事実を満たす。 -/
theorem CheckOpen.reflectChecker_spec : CheckOpen.reflectChecker.Spec where
  core := CheckOpen.reflectChecker_coreSpec
  control := CheckOpen.reflectChecker_controlSpec
  block := CheckOpen.reflectChecker_blockSpec
  ops := CheckOpen.reflectChecker_opSpec

/-! ## 開いた経路の検査器の組についての言明

検査器の組について示した言明（`Expr.ReflectTypedFor.paren` など）を、開いた経路の検査器の組に当てた形。 -/

theorem CheckOpen.reflectTyped_paren {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {x : Expr}
    (ih : x.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.paren x).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.paren CheckOpen.reflectChecker_coreSpec ih

theorem CheckOpen.reflectTyped_block {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Block}
    (ih : b.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.block b).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.block CheckOpen.reflectChecker_coreSpec ih

theorem CheckOpen.reflectTyped_last {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (ih : e.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Block.last e).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.ReflectTypedFor.last CheckOpen.reflectChecker_coreSpec ih

theorem CheckOpen.reflectTyped_neg {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {x : Expr}
    (ih : x.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.neg t x).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.neg CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_opSpec ih

theorem CheckOpen.reflectTyped_binary {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {op : BinOp}
    {t : Ty} {l r : Expr} (ihl : l.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : r.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.binary op t l r).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.binary CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_opSpec ihl ihr

theorem CheckOpen.reflectTyped_returnE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty}
    {x : Expr} (ih : x.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.returnE t x).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.returnE CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_controlSpec ih

theorem CheckOpen.reflectTyped_ite {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes no : Block} (ihc : c.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihy : yes.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihn : no.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.ite c yes no).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.ite CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_controlSpec ihc ihy ihn

theorem CheckOpen.reflectTyped_bind {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {t : Ty} {e : Expr} {rest : Block} (ihe : e.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : rest.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Block.bind k t e rest).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.ReflectTypedFor.bind CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_blockSpec ihe ihr

end Benitoite.Release.Refinement.Surface
