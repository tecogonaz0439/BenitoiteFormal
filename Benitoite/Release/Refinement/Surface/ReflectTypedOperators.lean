import Benitoite.Release.Refinement.Surface.ReflectTypedRest

/-! # 本体の写しの言明の、符号の反転と二項演算

符号の反転（`.neg`）と二項演算（`.binary`）の言明を示す。検査（`E_Neg`・`E_Binary`）は結果の型を、演算子の表
（`q.opPrim`）が選んだ組込みの署名（`q.B.sig`）から読む（`Check.checkExprAt_neg`・`Check.checkExprAt_binary`）。写しの
環境と型付けの入力の対応の欄 `ops`（`ReflectOpInputsAgree`）は、写しが扱う演算子と被演算子の型について、その署名の
結果の sort が写しの結果の sort（整数か真偽値）であることを与える。署名の結果の固定の sort は、依存列の具体化と部分型で
検査の型の位置へ一方向に移る（`Check.operator_fixed_slot`）。

写しの結果の場合の値の型の位置は `Expr.reflectCases?_neg_atSlot`・`Expr.reflectCases?_binary_atSlot` が与え、場合と
義務の安全は、子の写しの結果の安全から組み立てる（`Expr.reflectCases?_neg_safe`・`Expr.reflectCases?_binary_safe`）。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-! ## 検査の成功の形と結果の位置 -/

/-- 符号の反転の規則（`E_Neg`）の検査の成功の形: 演算子の表の組込み、頭の探索、子の検査、依存列の具体化、結果の型から
検査の型への部分型。 -/
theorem Check.checkExprAt_neg {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff}
    {hh : Hints} {gx : Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true) :
    ∃ b ts sg ds lt, q.opPrim .neg t = some (b, ts) ∧
      Check.head q rows C Γ path (.primName b ts [] []) hh 0 = some (sg, ds) ∧
      hh.operatorTypes [t] = [lt] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) x lt ε gx = true ∧
      Check.valsTel q C Γ 1 (bindParams Γ [lt]) (liftMany 1 Φ) path [.var 0] (Tel.shiftV 1 0 sg) (hh.ty 0)
        (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ [lt]) (liftMany 1 Φ) hh 0 (hh.ty 0) (a.shiftV 1 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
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

/-- 二項演算の規則（`E_Binary`）の検査の成功の形。 -/
theorem Check.checkExprAt_binary {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty}
    {ε : Eff} {hh : Hints} {gl gr : Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true) :
    ∃ b ts sg ds lt ut, q.opPrim (.binary op) t = some (b, ts) ∧
      Check.head q rows C Γ path (.primName b ts [] []) hh 0 = some (sg, ds) ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l lt ε gl = true ∧
      Check.checkExprAt q rows Δ C Γ Φ R .other (child path 1) r ut ε gr = true ∧
      Check.valsTel q C Γ 2 (bindParams Γ [lt, ut]) (liftMany 2 Φ) path [.var 1, .var 0] (Tel.shiftV 2 0 sg)
        (hh.ty 0) (hh.eff 0) hh 0 = true ∧
      Check.subtype q (bindParams Γ [lt, ut]) (liftMany 2 Φ) hh 0 (hh.ty 0) (a.shiftV 2 0) = true := by
  rw [Check.checkExprAt.eq_def] at hc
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

/-- 演算子の規則の結果の位置: 頭の探索が組込みの名前 `b` に依存列を返し、組込みの署名の結果の型が（範囲の対象でない）
固定の sort `s` を持ち、依存列の具体化と部分型が通れば、検査の型の位置は `s` へ一方向に対応する。 -/
theorem Check.operator_fixed_slot {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {b : PrimName} {ts : List Ty} {h : Hints} {sg : Tel} {ds : List DictEv} {k : Nat} {Γ' : Ctx} {Φ' : List Pred}
    {vs : List Val} {a : Ty} {s : «Sort»}
    (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms) (hx : ∀ k, s ≠ .target k)
    (hsig : ∀ psig : PrimSig, q.B.sig b = some psig → psig.ret.sort? = some s)
    (hhd : Check.head q rows C Γ path (.primName b ts [] []) h 0 = some (sg, ds))
    (hv : Check.valsTel q C Γ k Γ' Φ' path vs (Tel.shiftV k 0 sg) (h.ty 0) (h.eff 0) h 0 = true)
    (hsub : Check.subtype q Γ' Φ' h 0 (h.ty 0) (a.shiftV k 0) = true) :
    SlotCompatible (.fixed s) a.reflectSlot := by
  have hr : (h.ty 0).sort? = some s :=
    CheckArguments.valsTel_result_sort hx _ _ _ _ _ _ hv
      (Tel.reflectResult_sort_shiftV _ _ _ (Check.head_result_sort hhd hsig))
  have ha' : (a.shiftV k 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hle := (Check.subtype_sound (hh.ty 0) ha' hh hsub).reflectSlot_compatible
  rw [Ty.reflectSlot_shiftV, (Ty.reflectSlot_fixed_iff (h.ty 0)).mpr hr] at hle
  exact hle

/-! ## 演算子の組

本体の写しの言明が使う、符号の反転と二項演算の分解の事実を、検査器の組についての命題として置く。頭の探索と依存列の
具体化を露出させず、演算子の表の組込み、被演算子の型、子の検査と、組込みの署名の結果の固定の sort から検査の型の位置への
一方向の対応を返す。 -/

namespace ReflectChecker

/-- 符号の反転（`E_Neg`）: 演算子の表の組込みと被演算子の型、子の検査、組込みの署名の結果の（範囲の対象でない）固定の
sort から検査の型の位置への一方向の対応。 -/
def NegSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {hh : Hints} {gx : Guide},
    a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true →
    ∃ b ts lt, q.opPrim .neg t = some (b, ts) ∧ hh.operatorTypes [t] = [lt] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) x lt ε gx = true ∧
      ∀ s : «Sort», (∀ k, s ≠ .target k) → (∀ psig : PrimSig, q.B.sig b = some psig → psig.ret.sort? = some s) →
        SlotCompatible (.fixed s) a.reflectSlot

/-- 二項演算（`E_Binary`）。 -/
def BinarySpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr} {a : Ty} {ε : Eff} {hh : Hints}
    {gl gr : Guide},
    a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true →
    ∃ b ts lt ut, q.opPrim (.binary op) t = some (b, ts) ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 0) l lt ε gl = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (child path 1) r ut ε gr = true ∧
      ∀ s : «Sort», (∀ k, s ≠ .target k) → (∀ psig : PrimSig, q.B.sig b = some psig → psig.ret.sort? = some s) →
        SlotCompatible (.fixed s) a.reflectSlot

/-- 演算子の組: 符号の反転と二項演算の分解の事実。 -/
structure OpSpec (K : ReflectChecker) : Prop where
  neg_inv : K.NegSpec
  binary_inv : K.BinarySpec

end ReflectChecker

theorem Check.reflectChecker_neg : Check.reflectChecker.NegSpec := by
  intro q rows Δ C Γ Φ R p path t x a ε hh gx ha hhs hc
  obtain ⟨b, ts, sg, ds, lt, hop, hhd, hl, hx, hv, hsub⟩ := Check.checkExprAt_neg (p := p) hc
  exact ⟨b, ts, lt, hop, hl, hx, fun s hs hsig => Check.operator_fixed_slot ha hhs hs hsig hhd hv hsub⟩

theorem Check.reflectChecker_binary : Check.reflectChecker.BinarySpec := by
  intro q rows Δ C Γ Φ R p path op t l r a ε hh gl gr ha hhs hc
  obtain ⟨b, ts, sg, ds, lt, ut, hop, hhd, hlu, hl, hr, hv, hsub⟩ := Check.checkExprAt_binary (p := p) hc
  exact ⟨b, ts, lt, ut, hop, hlu, hl, hr, fun s hs hsig => Check.operator_fixed_slot ha hhs hs hsig hhd hv hsub⟩

/-- 閉じた経路の検査器は、演算子の組の事実を満たす。 -/
theorem Check.reflectChecker_opSpec : Check.reflectChecker.OpSpec where
  neg_inv := Check.reflectChecker_neg
  binary_inv := Check.reflectChecker_binary

/-- 二項演算が断片の判定を通れば、演算子と被演算子の型は写しの扱う組で、写しの結果の sort は比較なら真偽値、算術なら整数。 -/
theorem reflectOpResultSlot_binary_of_reflectOk {R : ReflectEnv} {tail : Bool} {op : BinOp} {t : Ty} {l r : Expr}
    (h : (Expr.binary op t l r).reflectOk R tail = true) :
    reflectOpResultSlot (.binary op) t =
      some (.fixed (if (reflectComparison? op).isSome then .boolean else .integer)) := by
  simp only [Expr.reflectOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, -⟩ := h
  cases op <;> simp_all [reflectOpResultSlot, reflectComparison?]

/-! ## 写しの結果の安全 -/

/-- 比較の述語は、二つの項が型変数の位置の条件を満たせば、条件を満たす。 -/
theorem reflectCompare_typeArgsSafe {S : List SortSlot} {op : BinOp} {s : ErasedTy} {a b : Term} {P : Pred}
    (ha : a.TypeArgsSafe S) (hb : b.TypeArgsSafe S) (h : reflectCompare op s a b = some P) :
    Pred.TypeArgsSafe S P := by
  unfold reflectCompare at h
  split at h
  all_goals first
    | (cases h; exact ⟨ha, hb⟩)
    | (cases h; exact ⟨hb, ha⟩)
    | skip
  all_goals first
    | (cases h; done)
    | (split at h
       · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨ha, hb⟩
       · cases h)

/-- 符号の反転の写しの結果は、子の写しの結果が安全なら安全である。 -/
theorem Expr.reflectCases?_neg_safe {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {t : Ty} {x : Expr} {g : Guide} {gs : List Guide} {o : ReflectSlotOut}
    (hgs : g.reflectChildren [.E_Neg] 1 = some gs)
    (hx : ∀ ox, x.reflectCases? B E path (reflectChild gs 0) = some ox → ReflectSlotOut.Safe S ox)
    (h : (Expr.neg t x).reflectCases? B E path g = some o) : ReflectSlotOut.Safe S o := by
  unfold Expr.reflectCases? at h
  rw [hgs] at h
  simp only [Option.bind_some] at h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨fun c hc => by
        simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨True.intro, True.intro, rfl⟩, fun ob hob => by cases hob⟩
    · obtain ⟨ox, hox, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      have sx := hx ox hox
      refine ⟨reflectCombine_safe (fun cs' hcs' => by
        simp only [List.mem_singleton] at hcs'
        subst hcs'
        exact sx.1) ?_ hcs, sx.2⟩
      intro xs v hxs hv
      split at hv
      · split at hv
        · rename_i hsb
          cases hv
          have h0 := hxs _ (List.mem_singleton_self _)
          simp only [beq_iff_eq] at hsb
          subst hsb
          exact ⟨h0.1, h0.2, rfl⟩
        · cases hv

      · cases hv
/-- 二つの子の写しの結果の場合が安全なら、子の場合の列の各列の各場合は安全である。 -/
private theorem pair_cases_safe {S : List SortSlot} {ol or' : ReflectSlotOut} (sl : ReflectSlotOut.Safe S ol)
    (sr : ReflectSlotOut.Safe S or') : ∀ cs ∈ [ol.cases, or'.cases], ∀ c ∈ cs, ReflectSlotCase.Safe S c := by
  intro cs hcs c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with rfl | rfl
  · exact sl.1 c hc
  · exact sr.1 c hc

private theorem pair_obligations_safe {S : List SortSlot} {ol or' : ReflectSlotOut} (sl : ReflectSlotOut.Safe S ol)
    (sr : ReflectSlotOut.Safe S or') : ∀ ob ∈ ol.obligations ++ or'.obligations, MetricObligation.ArgsSafe S ob := by
  intro ob hob
  rcases List.mem_append.mp hob with hob | hob
  · exact sl.2 ob hob
  · exact sr.2 ob hob

private theorem single_cases_safe {S : List SortSlot} {o : ReflectSlotOut} (so : ReflectSlotOut.Safe S o) :
    ∀ cs ∈ [o.cases], ∀ c ∈ cs, ReflectSlotCase.Safe S c := by
  intro cs hcs c hc
  simp only [List.mem_singleton] at hcs
  subst hcs
  exact so.1 c hc

/-- 二項演算の写しの結果は、二つの子の写しの結果が安全なら安全である。 -/
theorem Expr.reflectCases?_binary_safe {S : List SortSlot} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {op : BinOp} {t : Ty} {l r : Expr} {g : Guide} {gs : List Guide} {o : ReflectSlotOut}
    (hgs : g.reflectChildren [.E_Binary] 2 = some gs)
    (hl : ∀ ol, l.reflectCases? B E path (reflectChild gs 0) = some ol → ReflectSlotOut.Safe S ol)
    (hr : ∀ or', r.reflectCases? B E path (reflectChild gs 1) = some or' → ReflectSlotOut.Safe S or')
    (h : (Expr.binary op t l r).reflectCases? B E path g = some o) : ReflectSlotOut.Safe S o := by
  unfold Expr.reflectCases? at h
  rw [hgs] at h
  simp only [Option.bind_some] at h
  cases op <;> simp only [reflectComparison?] at h
  -- 比較
  case eq | ne | lt | le | gt | ge =>
    obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨or', hor, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    have sl := hl ol hol
    have sr := hr or' hor
    refine ⟨reflectCombinePred_safe (pair_cases_safe sl sr) ?_ hcs, pair_obligations_safe sl sr⟩
    intro xs P hxs hP
    split at hP
    · split at hP
      · exact reflectCompare_typeArgsSafe (hxs _ List.mem_cons_self).1
          (hxs _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 hP
      · cases hP
    · cases hP
  -- 加減
  case add | sub =>
    split at h
    · cases h
    · obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨or', hor, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      have sl := hl ol hol
      have sr := hr or' hor
      refine ⟨reflectCombine_safe (pair_cases_safe sl sr) ?_ hcs, pair_obligations_safe sl sr⟩
      intro xs v hxs hv
      split at hv
      · split at hv
        · rename_i hsab
          cases hv
          have ha := hxs _ List.mem_cons_self
          have hb := hxs _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [Bool.and_eq_true, beq_iff_eq] at hsab
          obtain ⟨rfl, rfl⟩ := hsab
          split
          · exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2, rfl⟩
          · exact ⟨⟨ha.1, hb.1⟩, ha.2, ⟨hb.2, rfl⟩, rfl⟩
        · cases hv
      · cases hv
  -- 定数倍
  case mul =>
    split at h
    · cases h
    · split at h
      · obtain ⟨or', hor, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
        have sr := hr or' hor
        refine ⟨reflectCombine_safe (single_cases_safe sr) ?_ hcs, sr.2⟩
        intro xs v hxs hv
        split at hv
        · split at hv
          · rename_i hsb
            cases hv
            have h0 := hxs _ (List.mem_singleton_self _)
            simp only [beq_iff_eq] at hsb
            subst hsb
            exact ⟨h0.1, h0.2, rfl⟩
          · cases hv
        · cases hv
      · obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
        have sl := hl ol hol
        refine ⟨reflectCombine_safe (single_cases_safe sl) ?_ hcs, sl.2⟩
        intro xs v hxs hv
        split at hv
        · split at hv
          · rename_i hsb
            cases hv
            have h0 := hxs _ (List.mem_singleton_self _)
            simp only [beq_iff_eq] at hsb
            subst hsb
            exact ⟨h0.1, h0.2, rfl⟩
          · cases hv
        · cases hv
      · cases h
  -- 定数での除算と剰余
  case intDiv | mod =>
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
          have sl := hl ol hol
          refine ⟨reflectCombine_safe (single_cases_safe sl) ?_ hcs, sl.2⟩
          intro xs v hxs hv
          split at hv
          · split at hv
            · rename_i hsb
              cases hv
              have h0 := hxs _ (List.mem_singleton_self _)
              simp only [beq_iff_eq] at hsb
              subst hsb
              split
              · exact ⟨⟨by simp [Term.TVarArgsIn, LogicBuiltin.signature], h0.1, trivial, trivial⟩, rfl⟩
              · exact ⟨⟨by simp [Term.TVarArgsIn, LogicBuiltin.signature], h0.1, trivial, trivial⟩, rfl⟩
            · cases hv
          · cases hv
      · cases h
  case div => cases h

/-! ## 言明 -/

theorem Expr.reflectReadsPeeled_neg (B : ReflectBodyEnv) (t : Ty) (x : Expr) :
    Expr.ReflectReadsPeeled B (.neg t x) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

theorem Expr.reflectReadsPeeled_binary (B : ReflectBodyEnv) (op : BinOp) (t : Ty) (l r : Expr) :
    Expr.ReflectReadsPeeled B (.binary op t l r) := by
  intro E path g
  simp only [Expr.reflectCases?, Check.Guide.reflectChildren_peel]

/-- 符号の反転: 子の言明を、`E_Neg` の節点の案内が与える被演算子の型で当てる。結果の場合は整数の値であり、検査の型の
位置は、演算子の表が選んだ組込みの署名の結果の整数の sort（`ReflectInputsAgree` の欄 `ops`）から得る。 -/
theorem Expr.ReflectTypedFor.neg {K : ReflectChecker} (hK : K.CoreSpec) (hO : K.OpSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {x : Expr}
    (ih : x.ReflectTypedFor K S B Renv) : (Expr.neg t x).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_neg B t x) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Expr.reflectCases?_neg_atSlot ho
  have hok' : t.reflectInteger = true ∧ x.reflectOk Renv false = true := by
    simpa only [Expr.reflectOk, Bool.and_eq_true] using hok
  have ho0 := ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl, hgs with
    | [gx], _, hgs =>
      have hs : hh.Support q.formation.atoms ∧ gx.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1⟩
      obtain ⟨b, ts, lt, hop, hlt, hcx, hres'⟩ := hO.neg_inv hsup.ty hs.1 hc
      have hopslot : reflectOpResultSlot .neg t = some (.fixed .integer) := by
        simp [reflectOpResultSlot, hok'.1]
      have hres := hres' .integer (fun _ h => by cases h)
        (fun psig hps => (Ty.reflectSlot_fixed_iff _).mp ((hD.ops .neg t _ b ts hopslot hop).2 psig hps))
      have hlts : lt.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
        rw [hlt] at h1
        exact h1.1
      refine ⟨Expr.reflectCases?_neg_safe hgs (fun ox hox =>
        (ih q rows Δ C Γ Φ R .other (child path' 0) lt ε E path gx ox hD hV hE (by simpa using hok'.2)
          ⟨hsup.ctx, hsup.ret, hlts, hs.2, hsup.input⟩ hes.2 hpath hcx hox).1) ho0, ?_⟩
      intro c hc'
      rw [hslot c hc', ErasedTy.reflectSlot_erase]
      exact hres

theorem Expr.ReflectTyped.neg {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {t : Ty} {x : Expr}
    (ih : x.ReflectTyped S B Renv) : (Expr.neg t x).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.neg Check.reflectChecker_coreSpec Check.reflectChecker_opSpec ih

/-- 二項演算: 二つの子の言明を、`E_Binary` の節点の案内が与える被演算子の型で当てる。結果の場合は比較なら真偽値、算術
なら整数の値であり、検査の型の位置は、演算子の表が選んだ組込みの署名の結果の sort（`ReflectInputsAgree` の欄 `ops`）
から得る。 -/
theorem Expr.ReflectTypedFor.binary {K : ReflectChecker} (hK : K.CoreSpec) (hO : K.OpSpec) {S : List SortSlot}
    {B : ReflectBodyEnv} {Renv : ReflectEnv} {op : BinOp} {t : Ty}
    {l r : Expr} (ihl : l.ReflectTypedFor K S B Renv) (ihr : r.ReflectTypedFor K S B Renv) :
    (Expr.binary op t l r).ReflectTypedFor K S B Renv := by
  intro q rows Δ C Γ Φ R p path' a ε E path g
  refine Expr.ReflectTypedAtFor.of_peeled hK (Expr.reflectReadsPeeled_binary B op t l r) ?_ g a ε
  intro a ε g hp o hD hV hE hok hsup hes hpath hc ho
  have hslot := Expr.reflectCases?_binary_atSlot ho
  have hopslot := reflectOpResultSlot_binary_of_reflectOk hok
  have hoks : l.reflectOk Renv false = true ∧ r.reflectOk Renv false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at hok
    exact ⟨hok.1.2, hok.2⟩
  have ho0 := ho
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hK.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr
    subst hr
    match gs, hl, hgs with
    | [gl, gr], _, hgs =>
      have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
        have h0 := hsup.guide
        simp only [Check.Guide.Support, Check.GuidesSupport] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
      obtain ⟨b, ts, lt, ut, hop, hlu, hcl, hcr, hres'⟩ := hO.binary_inv hsup.ty hs.1 hc
      have hres := hres' _ (fun _ h => by split at h <;> cases h)
        (fun psig hps => (Ty.reflectSlot_fixed_iff _).mp ((hD.ops _ t _ b ts hopslot hop).2 psig hps))
      have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes
          (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨hes.1, hes.1, trivial⟩)
        rw [hlu] at h1
        exact ⟨h1.1, h1.2.1⟩
      refine ⟨Expr.reflectCases?_binary_safe hgs (fun ol hol =>
          (ihl q rows Δ C Γ Φ R .other (child path' 0) lt ε E path gl ol hD hV hE (by simpa using hoks.1)
            ⟨hsup.ctx, hsup.ret, hlus.1, hs.2.1, hsup.input⟩ hes.2.1 hpath hcl hol).1)
        (fun or' hor =>
          (ihr q rows Δ C Γ Φ R .other (child path' 1) ut ε E path gr or' hD hV hE (by simpa using hoks.2)
            ⟨hsup.ctx, hsup.ret, hlus.2, hs.2.2, hsup.input⟩ hes.2.2 hpath hcr hor).1) ho0, ?_⟩
      intro c hc'
      rw [hslot c hc', ErasedTy.reflectSlot_erase]
      exact hres

theorem Expr.ReflectTyped.binary {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {op : BinOp} {t : Ty}
    {l r : Expr} (ihl : l.ReflectTyped S B Renv) (ihr : r.ReflectTyped S B Renv) :
    (Expr.binary op t l r).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.binary Check.reflectChecker_coreSpec Check.reflectChecker_opSpec ihl ihr

end Benitoite.Release.Refinement.Surface
