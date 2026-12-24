import Benitoite.Release.Refinement.Surface.ReflectTypedAll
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

theorem mapTelRanges_reflectResult_slot (atoms : List Atom) (ρ : Nat → RangeIx) : (t : Tel) →
    (mapTelRanges atoms ρ t).reflectResult.reflectSlot = t.reflectResult.reflectSlot ∧
      (t.reflectResult.NoTopApp → (mapTelRanges atoms ρ t).reflectResult.NoTopApp)
  | .done r _ => by
      show (mapTypeRanges atoms ρ r).reflectSlot = r.reflectSlot ∧ (r.NoTopApp → (mapTypeRanges atoms ρ r).NoTopApp)
      exact ⟨mapTypeRanges_reflectSlot atoms ρ r, mapTypeRanges_noTopApp atoms ρ r⟩
  | .param _ _ t => mapTelRanges_reflectResult_slot atoms ρ t

/-- 範囲の実引数の写しは、依存列の結果の型の位置と、最上位が型構成子の変数の適用でないことを保つ。 -/
theorem openRangeTel_reflectResult_slot (q : CheckFormation.Input) (xs : List RangeIx) (t : Tel) :
    (openRangeTel q xs t).reflectResult.reflectSlot = t.reflectResult.reflectSlot ∧
      (t.reflectResult.NoTopApp → (openRangeTel q xs t).reflectResult.NoTopApp) := by
  unfold openRangeTel
  split
  · exact ⟨rfl, id⟩
  · obtain ⟨h1, h2⟩ := Tel.reflectResult_slot_normWith q.atoms (mapTelRanges q.atoms (aliasRangeEnv xs) t)
    obtain ⟨h3, h4⟩ := mapTelRanges_reflectResult_slot q.atoms (aliasRangeEnv xs) t
    exact ⟨h1.trans h3, fun h => h2 (h4 h)⟩

/-- 開いた経路の頭の探索が関数の名前に返す依存列は、関数の宣言の依存列を範囲の実引数で写し、型引数で具体化したもの。 -/
theorem head_funName_tel {q : CheckFormation.Input} {D : Declarations} {builtinSource : BuiltinSource}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckOpenArguments.head q D builtinSource sat admits admitsR caller C Γ path (.funName f ts es xs) g =
      some (t, ds)) :
    ∃ fd, D.funs f = some fd ∧ t = CheckFormation.instTel q (openRangeTel q xs fd.tel) ts es := by
  cases g <;> simp only [CheckOpenArguments.head, reduceCtorEq] at h
  cases hf : D.funs f with
  | none => simp [hf] at h
  | some fd =>
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · cases h2; exact ⟨fd, rfl, rfl⟩
    · cases h2

/-- 開いた経路の依存列の具体化の検査が通れば、照らす結果の型の位置は、依存列の結果の型の位置である。 -/
theorem valsTel_result_slot {q : CheckFormation.Input} {D : Declarations} {builtinSource : BuiltinSource}
    {sat : SatDec} {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} :
    (path : List Nat) → (vs : List Val) → (t : Tel) → (r : Ty) → (e : Eff) → (gs : List ElemGuide) →
    CheckOpenArguments.valsTel q D builtinSource sat C Γ0 k Γ Φ limit path vs t r e gs = true →
    r.reflectSlot = t.reflectResult.reflectSlot
  | path, [], .done a f, r, e, [], h => by
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      exact tyEqWith_reflectSlot q.atoms a r h.1
  | path, v :: vs, .param n a rest, r, e, .mk b g c :: gs, h => by
      simp only [CheckOpenArguments.valsTel, Bool.and_eq_true] at h
      have hs : (CheckFormation.bindValueTel q v rest).reflectResult.reflectSlot = rest.reflectResult.reflectSlot :=
        (Tel.reflectResult_slot_normWith q.atoms (Tel.rawBind (Tel.argumentsEnv v) rest)).1.trans
          (Tel.reflectResult_slot_rawBind_tvar rest (Tel.argumentsEnv v) (fun _ => rfl)).1
      show r.reflectSlot = rest.reflectResult.reflectSlot
      rw [← hs]
      exact CheckOpenArguments.valsTel_result_slot (path ++ [2]) vs _ r e gs h.2.2.2
  | _, [], .param .., _, _, _, h => by simp [CheckOpenArguments.valsTel] at h
  | _, [], .done .., _, _, _ :: _, h => by simp [CheckOpenArguments.valsTel] at h
  | _, _ :: _, .done .., _, _, _, h => by simp [CheckOpenArguments.valsTel] at h
  | _, _ :: _, .param .., _, _, [], h => by simp [CheckOpenArguments.valsTel] at h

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

/-! ## 呼出しの組 -/

/-- 開いた経路の直接の呼出しの規則（`E_CallDirect`）の検査の成功の形。 -/
theorem CheckOpen.checkExprAt_callDirect {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirect h gs) = true) :
    ∃ ga t ds vs, gs = [ga] ∧ CheckOpen.head q rows C Γ path f h 0 = some (t, ds) ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated (h.tys 0) ε ga = true ∧
      CheckOpen.valsTel q C Γ (h.tys 0).length (bindParams Γ (h.tys 0)) (liftMany (h.tys 0).length Φ) path vs
        (Tel.shiftV (h.tys 0).length 0 t) (h.ty 0) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ (h.tys 0)) (liftMany (h.tys 0).length Φ) h 0 (h.ty 0)
        (a.shiftV (h.tys 0).length 0) = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨ga, t, ds, _, rfl, hh, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 開いた経路の値だけの直接の呼出しの規則（`E_CallDirectValues`）の検査の成功の形。 -/
theorem CheckOpen.checkExprAt_callDirectValues {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    gs = [] ∧ ∃ t ds vs ws, CheckOpen.head q rows C Γ path f h 0 = some (t, ds) ∧ callValues? f args = some vs ∧
      CheckOpen.valsTel q C Γ 0 Γ Φ path ws t (h.ty 0) (h.eff 0) h 0 = true ∧
      Check.subtype q Γ Φ h 0 (h.ty 0) a = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hh hv
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨rfl, t, ds, vs, _, hh, hv, hc.2.2.1, hc.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 開いた経路の頭の探索が返す依存列の結果の型は、呼ぶ値の宣言の結果の型の固定の sort を持つ。 -/
theorem CheckOpen.head_result_sort {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {f : Expr} {h : Hints} {i : Nat} {t : Tel} {ds : List DictEv} {s : «Sort»}
    (hh : CheckOpen.head q rows C Γ path f h i = some (t, ds)) (hf : CalleeRetSort q f s) :
    t.reflectResult.sort? = some s := by
  unfold CheckOpen.head at hh
  cases f with
  | funName fn ts es xs =>
    obtain ⟨fd, hfd, rfl⟩ := CheckOpenArguments.head_funName_tel hh
    refine Tel.reflectResult_sort_instTel _ _ _ _ (CheckOpenArguments.openRangeTel_reflectResult_sort _ _ _ ?_)
    rw [FunDecl.tel, Tel.reflectResult_signatureTel]
    exact hf fd hfd
  | primName b ts es xs =>
    obtain ⟨sg, hsg, rfl⟩ := CheckOpenArguments.head_primName_tel hh
    refine Tel.reflectResult_sort_instTel _ _ _ _ (CheckOpenArguments.openRangeTel_reflectResult_sort _ _ _ ?_)
    rw [PrimSig.tel, Tel.reflectResult_signatureTel]
    exact hf sg hsg
  | _ => exact hf.elim

/-- 開いた経路の頭の探索が関数の名前に返す依存列の結果の型の位置は、宣言の結果の型の位置を型引数で具体化した位置。 -/
theorem CheckOpen.head_funName_slot {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {fn : FunName} {ts : List Ty} {effs : List Eff} {rs : List RangeIx} {h : Hints} {i : Nat}
    {t : Tel} {ds : List DictEv} {fd : FunDecl}
    (hh : CheckOpen.head q rows C Γ path (.funName fn ts effs rs) h i = some (t, ds)) (hfd : q.D.funs fn = some fd)
    (hn : fd.ret.NoTopApp) :
    t.reflectResult.reflectSlot = fd.ret.reflectSlot.instTypes ts := by
  unfold CheckOpen.head at hh
  obtain ⟨fd', hfd', rfl⟩ := CheckOpenArguments.head_funName_tel hh
  rw [hfd] at hfd'
  cases hfd'
  have hr : fd.tel.reflectResult = fd.ret := by rw [FunDecl.tel, Tel.reflectResult_signatureTel]
  obtain ⟨h1, h2⟩ := CheckOpenArguments.openRangeTel_reflectResult_slot q.formation rs fd.tel
  rw [Tel.reflectResult_slot_instTel _ _ _ _ (h2 (by rw [hr]; exact hn)), h1, hr]

theorem CheckOpen.reflectChecker_typesNil : CheckOpen.reflectChecker.TypesNilSpec := by
  intro q rows Δ C Γ Φ R path ε h
  show CheckOpen.checkTypesAt q rows Δ C Γ Φ R path .nil [] ε (.node .Types_nil h []) = true
  simp [CheckOpen.checkTypesAt]

theorem CheckOpen.reflectChecker_typesCons : CheckOpen.reflectChecker.TypesConsSpec := by
  intro q rows Δ C Γ Φ R path e es as ε g hc
  change CheckOpen.checkTypesAt q rows Δ C Γ Φ R path (.cons e es) as ε g = true at hc
  rw [CheckOpen.checkTypesAt.eq_def] at hc
  split at hc
  all_goals first
    | (rename_i heq; obtain ⟨rfl, rfl⟩ := heq; simp only [Bool.and_eq_true] at hc
       exact ⟨_, _, _, _, _, rfl, rfl, hc.1, hc.2⟩)
    | simp_all

theorem CheckOpen.reflectChecker_callDirect : CheckOpen.reflectChecker.CallDirectSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε h gs ha hh hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
    (.node .E_CallDirect h gs) = true at hc
  obtain ⟨ga, t, ds, vs, rfl, hhd, hta, hv, hsub⟩ := CheckOpen.checkExprAt_callDirect hc
  have ha' : (a.shiftV (h.tys 0).length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 0) ha' hh hsub).reflectSlot_compatible
  refine ⟨ga, rfl, hta, fun s hf hx => ?_, fun fn ts effs rs fd hf hfd hn => ?_⟩
  · have hr : (h.ty 0).sort? = some s :=
      CheckOpenArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
        (Tel.reflectResult_sort_shiftV _ _ _ (CheckOpen.head_result_sort hhd hf))
    rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 0)).mpr hr] at hle
    exact hle
  · subst hf
    have hr : (h.ty 0).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
      rw [CheckOpenArguments.valsTel_result_slot _ _ _ _ _ _ hv, Tel.reflectResult_slot_shiftV,
        CheckOpen.head_funName_slot hhd hfd hn]
    rw [Ty.reflectSlot_shiftV, hr] at hle
    exact hle

theorem CheckOpen.reflectChecker_callValues : CheckOpen.reflectChecker.CallValuesSpec := by
  intro q rows Δ C Γ Φ R p path f labels positions args a ε h gs ha hh hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
    (.node .E_CallDirectValues h gs) = true at hc
  obtain ⟨hg, t, ds, vs, ws, hhd, hvals, hv, hsub⟩ := CheckOpen.checkExprAt_callDirectValues hc
  have hle := (Check.subtype_sound (hh.ty 0) ha hh hsub).reflectSlot_compatible
  refine ⟨hg, ⟨vs, hvals⟩, fun s hf hx => ?_, fun fn ts effs rs fd hf hfd hn => ?_⟩
  · have hr : (h.ty 0).sort? = some s :=
      CheckOpenArguments.valsTel_result_sort hx _ _ _ _ _ _ hv (CheckOpen.head_result_sort hhd hf)
    rw [(Ty.reflectSlot_fixed_iff (h.ty 0)).mpr hr] at hle
    exact hle
  · subst hf
    have hr : (h.ty 0).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
      rw [CheckOpenArguments.valsTel_result_slot _ _ _ _ _ _ hv, CheckOpen.head_funName_slot hhd hfd hn]
    rw [hr] at hle
    exact hle

theorem CheckOpen.reflectChecker_callOther : CheckOpen.reflectChecker.CallOtherSpec := by
  refine ⟨fun hr => ?_, fun hr hf => ?_⟩
  · rcases hr with rfl | rfl <;> (show CheckOpen.checkExprAt _ _ _ _ _ _ _ _ _ _ _ _ _ = false) <;>
      rw [CheckOpen.checkExprAt.eq_def] <;> simp
  · rcases hf with ⟨fn, ts, effs, rs, rfl⟩ | ⟨b, ts, effs, rs, rfl⟩ <;>
      rcases hr with rfl | rfl <;> (show CheckOpen.checkExprAt _ _ _ _ _ _ _ _ _ _ _ _ _ = false) <;>
      rw [CheckOpen.checkExprAt.eq_def] <;> simp

/-- 開いた経路の検査器は、呼出しの組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_callSpec : CheckOpen.reflectChecker.CallSpec where
  types_nil := CheckOpen.reflectChecker_typesNil
  types_cons := CheckOpen.reflectChecker_typesCons
  callDirect_inv := CheckOpen.reflectChecker_callDirect
  callValues_inv := CheckOpen.reflectChecker_callValues
  call_other := CheckOpen.reflectChecker_callOther

/-! ## 葉の組 -/

theorem CheckOpen.reflectChecker_local : CheckOpen.reflectChecker.LocalSpec := by
  intro q rows Δ C Γ Φ R p path i a ε g hctx hty hp hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true at hc
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    case E_Local =>
      match cs with
      | [] =>
        simp only at hc
        split at hc
        · rename_i t ht
          simp only [Bool.and_eq_true, Check.resultEq] at hc
          exact ⟨t, ht, (CheckCompare.rawTyEq_spec (hctx i t ht) hty).mp hc.2.1⟩
        · simp at hc
      | _ :: _ => simp at hc
    all_goals
      match cs with
      | [g'] =>
        exfalso
        simp only [Check.Guide.reflectPeel] at hp
        have h1 := Check.Guide.reflectPeel_sizeOf g'
        rw [hp] at h1
        simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
        omega
      | [] => simp at hc
      | _ :: _ :: _ => simp at hc

theorem CheckOpen.reflectChecker_boolLit : CheckOpen.reflectChecker.BoolLitSpec := by
  intro q rows Δ C Γ Φ R p path b a ε g ha he hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.literal (.boolean b)) a ε g = true at hc
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    case E_Literal =>
      match cs with
      | [] =>
        simp only [Bool.and_eq_true, Check.resultEq] at hc
        have hta := (CheckCompare.rawTyEq_spec (show (Ty.base .boolean).Support (· ∈ q.formation.atoms) from trivial)
          ha).mp hc.2.1
        exact hta.symm
      | _ :: _ => simp at hc
    all_goals
      match cs with
      | [g'] =>
        exfalso
        simp only [Check.Guide.reflectPeel] at he
        have h1 := Check.Guide.reflectPeel_sizeOf g'
        rw [he] at h1
        simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
        omega
      | [] => simp at hc
      | _ :: _ :: _ => simp at hc

/-- 開いた経路の検査器は、葉の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_leafSpec : CheckOpen.reflectChecker.LeafSpec where
  local_inv := CheckOpen.reflectChecker_local
  boolLit_inv := CheckOpen.reflectChecker_boolLit

/-! ## 定数の葉と引数の無い構成子の組 -/

theorem CheckOpen.checkExprAt_literal_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Literal} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.literal l) a ε g = true) :
    a.reflectSlot = (l.toConst.type : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negInt_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInt n) a ε g = true) :
    a.reflectSlot = (.base .integer : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negFloat_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negFloat n) a ε g = true) :
    a.reflectSlot = (.base .float : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negDecimal_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n m : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negDecimal n m) a ε g = true) :
    a.reflectSlot = (.base .decimal : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negInteger8_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger8 n) a ε g = true) :
    a.reflectSlot = (.base .integer8 : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negInteger16_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger16 n) a ε g = true) :
    a.reflectSlot = (.base .integer16 : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negInteger32_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger32 n) a ε g = true) :
    a.reflectSlot = (.base .integer32 : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_negFloat32_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negFloat32 n) a ε g = true) :
    a.reflectSlot = (.base .float32 : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.checkExprAt_unit_peeled {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}  {a : Ty} {ε : Eff}
    {g : Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path .unit a ε g = true) :
    a.reflectSlot = (.base .unit : Ty).reflectSlot := by
  leaf_slot_tac_with CheckOpen.checkExprAt.eq_def hp hc

theorem CheckOpen.reflectChecker_constLeaf : CheckOpen.reflectChecker.ConstLeafSpec := by
  intro q rows Δ C Γ Φ R p path e a ε g hleaf hp hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true at hc
  cases e
  all_goals first | (simp [Expr.reflectLeaf] at hleaf; done) | skip
  · exact CheckOpen.checkExprAt_literal_peeled hp hc
  · exact CheckOpen.checkExprAt_negInt_peeled hp hc
  · exact CheckOpen.checkExprAt_negFloat_peeled hp hc
  · exact CheckOpen.checkExprAt_negDecimal_peeled hp hc
  · exact CheckOpen.checkExprAt_negInteger8_peeled hp hc
  · exact CheckOpen.checkExprAt_negInteger16_peeled hp hc
  · exact CheckOpen.checkExprAt_negInteger32_peeled hp hc
  · exact CheckOpen.checkExprAt_negFloat32_peeled hp hc
  · exact CheckOpen.checkExprAt_unit_peeled hp hc

theorem CheckOpen.reflectChecker_nullCon : CheckOpen.reflectChecker.NullConSpec := by
  intro q rows Δ C Γ Φ R p path c ts a ε g hp hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c ts) a ε g = true at hc
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    case E_NullCon =>
      match cs with
      | [] =>
        simp only at hc
        split at hc
        · simp only [Check.allChecks, Bool.and_eq_true, Check.resultEq] at hc
          rw [tyEqWith_reflectSlot _ _ _ hc.1.1]
          rfl
        · cases hc
      | _ :: _ => simp at hc
    all_goals
      match cs with
      | [g'] =>
        exfalso
        simp only [Check.Guide.reflectPeel] at hp
        have h1 := Check.Guide.reflectPeel_sizeOf g'
        rw [hp] at h1
        simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
        omega
      | [] => simp at hc
      | _ :: _ :: _ => simp at hc

/-- 開いた経路の検査器は、定数の葉と引数の無い構成子の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_literalSpec : CheckOpen.reflectChecker.LiteralSpec where
  leaf_inv := CheckOpen.reflectChecker_constLeaf
  nullCon_inv := CheckOpen.reflectChecker_nullCon

/-! ## 短絡の演算の組 -/

theorem CheckOpen.reflectChecker_shortSpec : CheckOpen.reflectChecker.ShortSpec := by
  refine ⟨fun ha hc => ?_, fun hc => ?_, fun ha hc => ?_, fun hc => ?_⟩
  all_goals
    simp only [CheckOpen.reflectChecker] at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
  · exact ⟨((CheckCompare.rawTyEq_spec (by trivial) ha).mp hc.2.1).symm, hc.2.2.1, hc.2.2.2.2.2.2.1⟩
  · exact ⟨hc.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
  · exact ⟨((CheckCompare.rawTyEq_spec (by trivial) ha).mp hc.2.1).symm, hc.2.2.1, hc.2.2.2.2.2.2.1⟩
  · exact ⟨hc.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩

/-! ## 分岐と値を捨てる文の組 -/

theorem CheckOpen.reflectChecker_elseIf : CheckOpen.reflectChecker.ElseIfSpec := by
  intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true
    at hc
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true, Check.allChecks] at hc
  exact ⟨hc.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩

theorem CheckOpen.reflectChecker_ifOnly : CheckOpen.reflectChecker.IfOnlySpec := by
  intro q rows Δ C Γ Φ R p path c yes a ε r hh gc gy hr hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node r hh [gc, gy]) = true at hc
  rcases hr with rfl | rfl
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨.base .unit, hc.2.2.1, hc.2.2.2.2.2.2.1, trivial, rfl, tyEqWith_reflectSlot _ _ _ hc.2.1⟩
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, hc.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, trivial, rfl, tyEqWith_reflectSlot _ _ _ hc.2.1⟩

theorem CheckOpen.reflectChecker_seq : CheckOpen.reflectChecker.SeqSpec := by
  intro q rows Δ C Γ Φ R p path e rest a ε r hh ge gr hr hc
  change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node r hh [ge, gr]) = true at hc
  rcases hr with rfl | rfl
  · rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1, trivial, hc.2.2.2.1⟩
  · rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1, trivial, hc.2.2.2.1⟩

/-- 開いた経路の検査器は、分岐と値を捨てる文の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_branchSpec : CheckOpen.reflectChecker.BranchSpec where
  elseIf_inv := CheckOpen.reflectChecker_elseIf
  ifOnly_inv := CheckOpen.reflectChecker_ifOnly
  seq_inv := CheckOpen.reflectChecker_seq

/-! ## パターンの束縛の組 -/

theorem CheckOpen.reflectChecker_patSpec : CheckOpen.reflectChecker.PatSpec := by
  refine ⟨fun {q rows Δ C Γ Φ R p path n pat t e a ε h ge} hc => ?_,
    fun {q rows Δ C Γ Φ R p path n pat t e rest a ε h ge gr} hc => ?_⟩
  · change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.lastPat n pat t e) a ε (.node .B_LastPat h [ge]) = true
      at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
      exact ⟨⟨δ, rfl⟩, hc.1, hc.2.2.2.2⟩
  · change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.bindPat n pat t e rest) a ε
      (.node .B_BindPat h [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases hδ : CheckPatterns.surfacePatTy q.formation q.D pat t with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
      exact ⟨δ, rfl, hc.2.2.2.1, hc.2.2.2.2.1⟩

/-! ## 腕の組 -/

theorem CheckOpen.reflectChecker_armsSpec : CheckOpen.reflectChecker.ArmsSpec where
  peel := by
    intro q rows Δ C Γ Φ R p path arms a b ε g hc
    change CheckOpen.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε g = true at hc
    rw [CheckOpen.checkArmsAt.eq_def] at hc
    split at hc <;> first | rfl | (simp only [Check.Guide.reflectPeel]) | simp at hc
  unknown := by
    intro q rows Δ C Γ Φ R p path arms a b ε
    show CheckOpen.checkArmsAt q rows Δ C Γ Φ R p path arms a b ε .unknown = false
    rw [CheckOpen.checkArmsAt.eq_def]; simp
  plain_inv := by
    intro q rows Δ C Γ Φ R p path alts body rest a b ε h gb gr hc
    change CheckOpen.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts none body rest) a b ε
      (.node .Arms_plain h [gb, gr]) = true at hc
    rw [CheckOpen.checkArmsAt.eq_def] at hc
    cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
      exact ⟨δ, rfl, ⟨_, hc.2.2.2.2.1⟩, ⟨_, hc.2.2.2.2.2⟩⟩
  guarded_inv := by
    intro q rows Δ C Γ Φ R p path alts guard body rest a b ε h gg gb gr hc
    change CheckOpen.checkArmsAt q rows Δ C Γ Φ R p path (.cons alts (some guard) body rest) a b ε
      (.node .Arms_guarded h [gg, gb, gr]) = true at hc
    rw [CheckOpen.checkArmsAt.eq_def] at hc
    cases hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
    | none => simp [hδ] at hc
    | some δ =>
      simp only [hδ, Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
      exact ⟨δ, rfl, ⟨_, hc.2.2.2.2.2.1⟩, ⟨_, hc.2.2.2.2.2.2.1⟩, hc.2.2.2.2.2.2.2⟩
  matchE_inv := by
    intro q rows Δ C Γ Φ R p path b s arms a ε h gs ga hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.matchE b s arms) a ε (.node .E_Match h [gs, ga]) = true
      at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩

/-! ## data の構築の組とパイプの組

開いた経路の data の構築とパイプの規則の検査の成功の形は、閉じた経路と同じ並びの検査を持つ。右辺が名前・呼出しのパイプの
規則の結果の型の位置は、呼出しの組と同じく、範囲の写しが型の位置を保つことから得る。 -/

/-- 開いた経路の右辺が名前のパイプの規則（`E_PipeApplyDirect`）の検査の成功の形。左辺は型 `h.ty 0` で検査し、依存列の具体化の
結果の型 `h.ty 1` から検査の型へ部分型を求める。 -/
theorem CheckOpen.checkExprAt_pipeApplyDirect {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l rhs : Expr} {a : Ty} {ε : Eff}
    {h : Hints} {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true) :
    ∃ gl t ds vs, gs = [gl] ∧ CheckOpen.head q rows C Γ path rhs h 0 = some (t, ds) ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      CheckOpen.valsTel q C Γ 1 (bindParams Γ [h.ty 0]) (liftMany 1 Φ) path vs (Tel.shiftV 1 0 t) (h.ty 1) (h.eff 0) h 0 =
        true ∧
      Check.subtype q (bindParams Γ [h.ty 0]) (liftMany 1 Φ) h 0 (h.ty 1) (a.shiftV 1 0) = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' rhs' gl heq
    simp only [Expr.pipe.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨gl, t, ds, _, rfl, hh, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 開いた経路の右辺が呼出しのパイプの規則（`E_PipeCallDirect`）の検査の成功の形。左辺は型 `h.ty 0`、右辺の引数の列は型の列
`h.tys 0` で検査し、依存列の具体化の結果の型 `h.ty 1` から検査の型へ部分型を求める。 -/
theorem CheckOpen.checkExprAt_pipeCallDirect {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints}
    {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
      (.node .E_PipeCallDirect h gs) = true) :
    ∃ gl ga t ds vs, gs = [gl, ga] ∧ CheckOpen.head q rows C Γ path f h 0 = some (t, ds) ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true ∧
      CheckOpen.valsTel q C Γ ((h.tys 0).length + 1) (bindParams Γ (h.ty 0 :: h.tys 0)) (liftMany ((h.tys 0).length + 1) Φ)
        path vs (Tel.shiftV ((h.tys 0).length + 1) 0 t) (h.ty 1) (h.eff 0) h 0 = true ∧
      Check.subtype q (bindParams Γ (h.ty 0 :: h.tys 0)) (liftMany ((h.tys 0).length + 1) Φ) h 0 (h.ty 1)
        (a.shiftV ((h.tys 0).length + 1) 0) = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' f' labels' positions' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hh
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      exact ⟨gl, ga, t, ds, _, rfl, hh, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases hc
  · cases hc

/-- 開いた経路の右辺が構成子の呼出しのパイプの規則（`E_PipeConCall`）の検査の成功の形: 検査の型の位置は data で、左辺は型
`h.ty 0`、右辺の欄の列は型の列 `h.tys 0` で検査する。 -/
theorem CheckOpen.checkExprAt_pipeConCall {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Expr} {c : ConName}
    {ts : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c ts args)) a ε
      (.node .E_PipeConCall h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ gl ga, gs = [gl, ga] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' c' ts' args' gl ga heq
    simp only [Expr.pipe.injEq, Expr.conCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i cd hcd
      simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
      refine ⟨?_, gl, ga, rfl, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · cases hc

/-- 開いた経路の右辺が構成子の値のパイプの規則（`E_PipeConValue`）の検査の成功の形: 検査の型の位置は data で、左辺は型 `h.ty 0`
で検査する。 -/
theorem CheckOpen.checkExprAt_pipeConValue {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Expr} {c : ConName}
    {ts : List Ty} {names : List String} {ps : List Ty} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c ts names ps)) a ε
      (.node .E_PipeConValue h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ gl, gs = [gl] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l (h.ty 0) ε gl = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i l' c' ts' names' ps' gl heq
    simp only [Expr.pipe.injEq, Expr.conValue.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i cd hcd
      simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
      refine ⟨?_, gl, rfl, hc.2.2.2.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · cases hc

/-- 開いた経路の構成子の呼出しの規則（`E_ConCall`）の検査の成功の形: 検査の型の位置は data で、欄の列は型の列 `h.tys 0` で検査する。 -/
theorem CheckOpen.checkExprAt_conCall {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {ts : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {h : Hints} {gs : List Guide}
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.conCall c ts args) a ε (.node .E_ConCall h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ ga, gs = [ga] ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 0) args (h.tys 0) ε ga = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i c' ts' args' ga heq
    simp only [Expr.conCall.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i cd hcd
      simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
      refine ⟨?_, ga, rfl, hc.2.2.2.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · cases hc

/-- 開いた経路のrecord の構成の規則（`E_Record`・`E_RecordRefined`）の検査の成功の形: 検査の型の位置は data で、欄の列は型の列
`h.tys 0` で検査する。 -/
theorem CheckOpen.checkExprAt_record {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {ts : List Ty} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide}
    (hr : r = .E_Record ∨ r = .E_RecordRefined)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c ts positions args) a ε (.node r h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ ga, gs = [ga] ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 0) args (h.tys 0) ε ga = true := by
  rcases hr with rfl | rfl
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' positions' args' ga heq
      simp only [Expr.record.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i cd hcd
        simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
        refine ⟨?_, ga, rfl, hc.2.2.2.2.2.1⟩
        rw [tyEqWith_reflectSlot _ _ _ hc.1]
        rfl
      · cases hc
    · cases hc
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' positions' args' ga heq
      simp only [Expr.record.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i rd cd hrd hcd
        simp only [Check.allChecks, Bool.and_eq_true, and_true, decide_eq_true_eq] at hc
        refine ⟨?_, ga, rfl, hc.2.2.2.2.2.1⟩
        rw [tyEqWith_reflectSlot _ _ _ hc.1]
        rfl
      · cases hc
    · cases hc

/-- 開いた経路のrecord の更新の規則（`E_RecordUpdate`・`E_RecordUpdateRefined`）の検査の成功の形: 検査の型の位置は data で、元の値は
data の型で、書いた欄の列は型の列 `h.tys 0` で検査する。 -/
theorem CheckOpen.checkExprAt_recordUpdate {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName}
    {ts : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs} {a : Ty} {ε : Eff} {r : Rule}
    {h : Hints} {gs : List Guide}
    (hr : r = .E_RecordUpdate ∨ r = .E_RecordUpdateRefined)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c ts n positions base args) a ε
      (.node r h gs) = true) :
    a.reflectSlot = .fixed .data ∧ ∃ gb ga d, gs = [gb, ga] ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (child path 0) base (.data d ts) ε gb = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 1) args (h.tys 0) ε ga = true := by
  rcases hr with rfl | rfl
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' n' positions' base' args' gb ga heq
      simp only [Expr.recordUpdate.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i cd hcd
        split at hc
        · simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
          refine ⟨?_, gb, ga, _, rfl, hc.2.2.2.1, hc.2.2.2.2.1⟩
          rw [tyEqWith_reflectSlot _ _ _ hc.1]
          rfl
        · cases hc
      · cases hc
    · cases hc
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i c' ts' n' positions' base' args' gb ga heq
      simp only [Expr.recordUpdate.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      split at hc
      · rename_i rd cd hrd hcd
        split at hc
        · simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
          refine ⟨?_, gb, ga, _, rfl, hc.2.2.2.1, hc.2.2.2.2.1⟩
          rw [tyEqWith_reflectSlot _ _ _ hc.1]
          rfl
        · cases hc
      · cases hc
    · cases hc

/-- 開いた経路のリストの構成の規則（`E_List`・`E_ListRefined`）の検査の成功の形: 検査の型の位置は list で、要素の列は型の列 `h.tys 0`
で検査する。 -/
theorem CheckOpen.checkExprAt_list {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty}
    {ε : Eff} {r : Rule} {h : Hints} {gs : List Guide}
    (hr : r = .E_List ∨ r = .E_ListRefined)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node r h gs) = true) :
    a.reflectSlot = .fixed .list ∧ ∃ ges, gs = [ges] ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (child path 0) es (h.tys 0) ε ges = true := by
  rcases hr with rfl | rfl
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i t' es' ges heq
      simp only [Expr.list.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
      refine ⟨?_, ges, rfl, hc.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc
  · rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i t' es' ges heq
      simp only [Expr.list.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Check.allChecks, Bool.and_eq_true, and_true] at hc
      refine ⟨?_, ges, rfl, hc.2.2.1⟩
      rw [tyEqWith_reflectSlot _ _ _ hc.1]
      rfl
    · cases hc

theorem CheckOpen.reflectChecker_pipeApply : CheckOpen.reflectChecker.PipeApplySpec := by
  intro q rows Δ C Γ Φ R p path l rhs a ε h gs ha hh hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l rhs) a ε (.node .E_PipeApplyDirect h gs) = true at hc
  obtain ⟨gl, t, ds, vs, rfl, hhd, hcl, hv, hsub⟩ := CheckOpen.checkExprAt_pipeApplyDirect hc
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 1) ha' hh hsub).reflectSlot_compatible
  refine ⟨gl, rfl, hcl, fun s hf hx => ?_, fun fn ts effs rs fd hf hfd hn => ?_⟩
  · have hr : (h.ty 1).sort? = some s :=
      CheckOpenArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
        (Tel.reflectResult_sort_shiftV _ _ _ (CheckOpen.head_result_sort hhd hf))
    rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 1)).mpr hr] at hle
    exact hle
  · subst hf
    have hr : (h.ty 1).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
      rw [CheckOpenArguments.valsTel_result_slot _ _ _ _ _ _ hv, Tel.reflectResult_slot_shiftV,
        CheckOpen.head_funName_slot hhd hfd hn]
    rw [Ty.reflectSlot_shiftV, hr] at hle
    exact hle

theorem CheckOpen.reflectChecker_pipeCall : CheckOpen.reflectChecker.PipeCallSpec := by
  intro q rows Δ C Γ Φ R p path l f labels positions args a ε h gs ha hh hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.call f labels positions args)) a ε
    (.node .E_PipeCallDirect h gs) = true at hc
  obtain ⟨gl, ga, t, ds, vs, rfl, hhd, hcl, hta, hv, hsub⟩ := CheckOpen.checkExprAt_pipeCallDirect hc
  have ha' : (a.shiftV ((h.tys 0).length + 1) 0).Support (· ∈ q.formation.atoms) :=
    (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 1) ha' hh hsub).reflectSlot_compatible
  refine ⟨gl, ga, rfl, hcl, hta, fun s hf hx => ?_, fun fn ts effs rs fd hf hfd hn => ?_⟩
  · have hr : (h.ty 1).sort? = some s :=
      CheckOpenArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
        (Tel.reflectResult_sort_shiftV _ _ _ (CheckOpen.head_result_sort hhd hf))
    rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 1)).mpr hr] at hle
    exact hle
  · subst hf
    have hr : (h.ty 1).reflectSlot = fd.ret.reflectSlot.instTypes ts := by
      rw [CheckOpenArguments.valsTel_result_slot _ _ _ _ _ _ hv, Tel.reflectResult_slot_shiftV,
        CheckOpen.head_funName_slot hhd hfd hn]
    rw [Ty.reflectSlot_shiftV, hr] at hle
    exact hle

theorem CheckOpen.reflectChecker_pipeConCall : CheckOpen.reflectChecker.PipeConCallSpec := by
  intro q rows Δ C Γ Φ R p path l c ts args a ε h gs hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c ts args)) a ε
    (.node .E_PipeConCall h gs) = true at hc
  exact CheckOpen.checkExprAt_pipeConCall hc

theorem CheckOpen.reflectChecker_pipeConValue : CheckOpen.reflectChecker.PipeConValueSpec := by
  intro q rows Δ C Γ Φ R p path l c ts names ps a ε h gs hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c ts names ps)) a ε
    (.node .E_PipeConValue h gs) = true at hc
  exact CheckOpen.checkExprAt_pipeConValue hc

/-- 開いた経路の検査器は、パイプの組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_pipeSpec : CheckOpen.reflectChecker.PipeSpec where
  pipeApply_inv := CheckOpen.reflectChecker_pipeApply
  pipeCall_inv := CheckOpen.reflectChecker_pipeCall
  pipeConCall_inv := CheckOpen.reflectChecker_pipeConCall
  pipeConValue_inv := CheckOpen.reflectChecker_pipeConValue

theorem CheckOpen.reflectChecker_conCall : CheckOpen.reflectChecker.ConCallSpec := by
  intro q rows Δ C Γ Φ R p path c ts args a ε h gs hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.conCall c ts args) a ε (.node .E_ConCall h gs) = true at hc
  exact CheckOpen.checkExprAt_conCall hc

theorem CheckOpen.reflectChecker_record : CheckOpen.reflectChecker.RecordSpec := by
  intro q rows Δ C Γ Φ R p path c ts positions args a ε r h gs hr hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c ts positions args) a ε (.node r h gs) = true at hc
  exact CheckOpen.checkExprAt_record hr hc

theorem CheckOpen.reflectChecker_recordUpdate : CheckOpen.reflectChecker.RecordUpdateSpec := by
  intro q rows Δ C Γ Φ R p path c ts n positions base args a ε r h gs hr hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c ts n positions base args) a ε
    (.node r h gs) = true at hc
  exact CheckOpen.checkExprAt_recordUpdate hr hc

theorem CheckOpen.reflectChecker_list : CheckOpen.reflectChecker.ListSpec := by
  intro q rows Δ C Γ Φ R p path t es a ε r h gs hr hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node r h gs) = true at hc
  exact CheckOpen.checkExprAt_list hr hc

/-- 開いた経路の検査器は、data の構築の組の事実を満たす。 -/
theorem CheckOpen.reflectChecker_dataSpec : CheckOpen.reflectChecker.DataSpec where
  conCall_inv := CheckOpen.reflectChecker_conCall
  record_inv := CheckOpen.reflectChecker_record
  recordUpdate_inv := CheckOpen.reflectChecker_recordUpdate
  list_inv := CheckOpen.reflectChecker_list

/-- 開いた経路の検査器は、規則ごとの分解の事実を満たす。 -/
theorem CheckOpen.reflectChecker_spec : CheckOpen.reflectChecker.Spec where
  core := CheckOpen.reflectChecker_coreSpec
  control := CheckOpen.reflectChecker_controlSpec
  block := CheckOpen.reflectChecker_blockSpec
  ops := CheckOpen.reflectChecker_opSpec
  call := CheckOpen.reflectChecker_callSpec
  leaf := CheckOpen.reflectChecker_leafSpec
  literal := CheckOpen.reflectChecker_literalSpec
  short := CheckOpen.reflectChecker_shortSpec
  branch := CheckOpen.reflectChecker_branchSpec
  pat := CheckOpen.reflectChecker_patSpec
  arms := CheckOpen.reflectChecker_armsSpec
  data := CheckOpen.reflectChecker_dataSpec
  pipe := CheckOpen.reflectChecker_pipeSpec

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

theorem CheckOpen.reflectTyped_call {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (hargs : args.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.call f labels positions args).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.call CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_callSpec hargs

theorem CheckOpen.reflectTyped_local {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (i : Nat) :
    (Expr.local i).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.local CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_leafSpec i

theorem CheckOpen.reflectTyped_leaf {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    (he : e.reflectLeaf = true) : e.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.leaf CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_constLeaf he

theorem CheckOpen.reflectTyped_nullCon {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} : (Expr.nullCon c ts).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.nullCon CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_nullCon

theorem CheckOpen.reflectTyped_and {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l r : Expr}
    (ihl : l.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : r.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.and l r).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.and CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_leafSpec
    CheckOpen.reflectChecker_shortSpec ihl ihr

theorem CheckOpen.reflectTyped_or {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l r : Expr}
    (ihl : l.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : r.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.or l r).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.or CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_leafSpec
    CheckOpen.reflectChecker_shortSpec ihl ihr

theorem CheckOpen.reflectTyped_elseIf {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes : Block} {no : Expr} (ihc : c.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihy : yes.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihn : no.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.elseIf c yes no).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.elseIf CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_branchSpec ihc ihy ihn

theorem CheckOpen.reflectTyped_ifOnly {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : Expr}
    {yes : Block} (ihc : c.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihy : yes.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.ifOnly c yes).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.ifOnly CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_branchSpec ihc ihy

theorem CheckOpen.reflectTyped_seq {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {e : Expr}
    {rest : Block} (ihe : e.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : rest.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Block.seq e rest).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.ReflectTypedFor.seq CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_branchSpec ihe ihr

theorem CheckOpen.reflectTyped_lastPat {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {pat : Pattern} {t : Ty} {e : Expr} (ih : e.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Block.lastPat k pat t e).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.ReflectTypedFor.lastPat CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_patSpec ih

theorem CheckOpen.reflectTyped_bindPat {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind}
    {pat : Pattern} {t : Ty} {e : Expr} {rest : Block} (ihe : e.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : rest.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Block.bindPat k pat t e rest).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.ReflectTypedFor.bindPat CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_patSpec ihe ihr

theorem CheckOpen.reflectTyped_matchE {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Ty} {s : Expr}
    {arms : Arms} (ihs : s.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (iha : arms.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.matchE b s arms).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.matchE CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_armsSpec ihs iha

theorem CheckOpen.reflectTyped_armsNil {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    Arms.nil.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Arms.ReflectTypedFor.nil

theorem CheckOpen.reflectTyped_armsPlain {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {alts : List Alternative} {body : Block} {rest : Arms}
    (ihb : body.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : rest.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Arms.cons alts none body rest).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Arms.ReflectTypedFor.cons_plain CheckOpen.reflectChecker_armsSpec ihb ihr

theorem CheckOpen.reflectTyped_armsGuarded {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {alts : List Alternative} {ge : Expr} {body : Block} {rest : Arms}
    (ihg : ge.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihb : body.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (ihr : rest.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Arms.cons alts (some ge) body rest).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Arms.ReflectTypedFor.cons_guarded CheckOpen.reflectChecker_armsSpec ihg ihb ihr

theorem CheckOpen.reflectTyped_conCall {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {args : Exprs} (hargs : args.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.conCall c ts args).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.conCall CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_typesCons
    CheckOpen.reflectChecker_conCall hargs

theorem CheckOpen.reflectTyped_record {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {c : ConName}
    {ts : List Ty} {positions : List Nat} {args : Exprs}
    (hargs : args.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.record c ts positions args).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.record CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_typesCons
    CheckOpen.reflectChecker_record hargs

theorem CheckOpen.reflectTyped_recordUpdate {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    {c : ConName} {ts : List Ty} {n : Nat} {positions : List Nat} {base : Expr} {args : Exprs}
    (hb : base.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (hargs : args.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.recordUpdate c ts n positions base args).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.recordUpdate CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_typesCons
    CheckOpen.reflectChecker_recordUpdate hb hargs

theorem CheckOpen.reflectTyped_list {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty}
    {es : Exprs} (hes : es.ReflectTypedFor CheckOpen.reflectChecker S B Renv) :
    (Expr.list t es).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.list CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_typesCons
    CheckOpen.reflectChecker_list hes

theorem CheckOpen.reflectTyped_pipe {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {l rhs : Expr}
    (hl : l.ReflectTypedFor CheckOpen.reflectChecker S B Renv)
    (hr : rhs.ReflectPipeChildrenFor CheckOpen.reflectChecker S B Renv) :
    (Expr.pipe l rhs).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Expr.ReflectTypedFor.pipe CheckOpen.reflectChecker_coreSpec CheckOpen.reflectChecker_typesCons
    CheckOpen.reflectChecker_pipeSpec hl hr

/-! ## 開いた経路の組み上げ

相互再帰の組み上げ（`Block.reflectTypedFor` など）を、開いた経路の検査器の組に当てた形。範囲の引数を持つ関数と本体に
範囲の節を持つ関数の本体の、全てのブロック・式・式の列・腕の列について、言明が成り立つ。 -/

/-- 開いた経路の組み上げのブロックの言明。 -/
theorem CheckOpen.block_reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (b : Block) :
    b.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.reflectTypedFor CheckOpen.reflectChecker_spec b

/-- 開いた経路の組み上げの式の言明（式の帰納法の結論）。 -/
theorem CheckOpen.expr_reflectTypedWithPipe {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv}
    (e : Expr) : e.ReflectTypedWithPipeFor CheckOpen.reflectChecker S B Renv :=
  Expr.reflectTypedWithPipeFor CheckOpen.reflectChecker_spec e

/-- 開いた経路の組み上げの式の列の言明。 -/
theorem CheckOpen.exprs_reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (es : Exprs) :
    es.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Exprs.reflectTypedFor CheckOpen.reflectChecker_spec es

/-- 開いた経路の組み上げの腕の列の言明。 -/
theorem CheckOpen.arms_reflectTyped {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} (arms : Arms) :
    arms.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Arms.reflectTypedFor CheckOpen.reflectChecker_spec arms

end Benitoite.Release.Refinement.Surface
