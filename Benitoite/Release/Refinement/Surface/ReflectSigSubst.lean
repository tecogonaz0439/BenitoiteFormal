import Benitoite.Release.Refinement.Surface.ReflectDeclarations
import Benitoite.Release.Refinement.SymbolSigSubstModel

/-!
# `@reflect` の宣言の署名と型の代入

篩を消した型と記号の署名の型のずらしと代入（`SymbolSigSubst.lean`）と、型変数の割当との対応
（`SymbolSigSubstModel.lean`）を、`@reflect` の宣言の署名に当てる。

主な結果は、`@reflect` の関数の宣言の署名（`Program.reflectSymbolSig`）に呼出しの型引数を代入した署名が、具体化した
適用の署名（`reflectInstSig`）と等しいこと（`Program.reflectSymbolSig_substTypeAt`）である。宣言の全ての型パラメータを
具体化する `ErasedTy.inst` と、`c = 0` の一般の代入の関係は、`ErasedTy.substTypeAt_of_inst`（`inst` が成功するとき）と
`ErasedTy.inst_eq_substTypeAt`（型変数の番号が型引数の数より小さいとき）で示す。
-/

namespace Benitoite.Release.Refinement

/-! ## `ErasedTy.inst` との関係 -/

mutual
  /-- 具体化 `inst` が成功するなら、その結果は `c = 0` の代入と等しい（成功は全ての型変数の番号が型引数の数より
  小さいことを含むので、ほかの前提は要らない）。 -/
  theorem ErasedTy.substTypeAt_of_inst {ts : List ErasedTy} :
      (e : ErasedTy) → {e' : ErasedTy} → e.inst ts = some e' → e.substTypeAt 0 ts = e'
    | .sort _, _, h => by simp only [ErasedTy.inst, Option.some.injEq] at h; subst h; rfl
    | .data d as, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : ErasedTyList.inst ts as with
        | none => simp [h1] at h
        | some as' =>
            simp only [h1, Option.map_some, Option.some.injEq] at h
            subst h
            rw [ErasedTy.substTypeAt, ErasedTyList.substTypeAt_of_inst as h1]
    | .list a, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            simp only [h1, Option.map_some, Option.some.injEq] at h
            subst h
            rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_of_inst a h1]
    | .map a b, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            cases h2 : b.inst ts with
            | none => simp [h1, h2] at h
            | some b' =>
                simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at h
                subst h
                rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_of_inst a h1, ErasedTy.substTypeAt_of_inst b h2]
    | .set a, _, h => by
        simp only [ErasedTy.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            simp only [h1, Option.map_some, Option.some.injEq] at h
            subst h
            rw [ErasedTy.substTypeAt, ErasedTy.substTypeAt_of_inst a h1]
    | .tvar i, _, h => by
        simp only [ErasedTy.inst] at h
        have hi : i < ts.length := by
          rcases Nat.lt_or_ge i ts.length with hi | hi
          · exact hi
          · simp [List.getElem?_eq_none hi] at h
        rw [ErasedTy.substTypeAt, ErasedTy.typeEnvAt_zero_of_lt hi]
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
        exact h
    | .other, _, h => by simp only [ErasedTy.inst, Option.some.injEq] at h; subst h; rfl
  theorem ErasedTyList.substTypeAt_of_inst {ts : List ErasedTy} :
      (as : ErasedTyList) → {as' : ErasedTyList} → ErasedTyList.inst ts as = some as' →
        ErasedTyList.substTypeAt 0 ts as = as'
    | .nil, _, h => by simp only [ErasedTyList.inst, Option.some.injEq] at h; subst h; rfl
    | .cons a as, _, h => by
        simp only [ErasedTyList.inst] at h
        cases h1 : a.inst ts with
        | none => simp [h1] at h
        | some a' =>
            cases h2 : ErasedTyList.inst ts as with
            | none => simp [h1, h2] at h
            | some as' =>
                simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at h
                subst h
                rw [ErasedTyList.substTypeAt, ErasedTy.substTypeAt_of_inst a h1,
                  ErasedTyList.substTypeAt_of_inst as h2]
end

mutual
  /-- 篩を消した型に現れる型変数の番号が全て `n` より小さいか。 -/
  def ErasedTy.tvarsLt (n : Nat) : ErasedTy → Bool
    | .sort _ | .other => true
    | .data _ as => ErasedTyList.tvarsLt n as
    | .list a | .set a => a.tvarsLt n
    | .map a b => a.tvarsLt n && b.tvarsLt n
    | .tvar i => decide (i < n)
  /-- `ErasedTy.tvarsLt` の列の版。 -/
  def ErasedTyList.tvarsLt (n : Nat) : ErasedTyList → Bool
    | .nil => true
    | .cons a as => a.tvarsLt n && ErasedTyList.tvarsLt n as
end

mutual
  /-- 型変数の番号が全て型引数の数より小さいなら、具体化 `inst` は成功し、結果は `c = 0` の代入である。 -/
  theorem ErasedTy.inst_eq_substTypeAt {ts : List ErasedTy} :
      (e : ErasedTy) → e.tvarsLt ts.length = true → e.inst ts = some (e.substTypeAt 0 ts)
    | .sort _, _ => rfl
    | .data d as, h => by
        simp only [ErasedTy.tvarsLt] at h
        rw [ErasedTy.inst, ErasedTyList.inst_eq_substTypeAt as h]
        rfl
    | .list a, h => by
        simp only [ErasedTy.tvarsLt] at h
        rw [ErasedTy.inst, ErasedTy.inst_eq_substTypeAt a h]
        rfl
    | .map a b, h => by
        simp only [ErasedTy.tvarsLt, Bool.and_eq_true] at h
        rw [ErasedTy.inst, ErasedTy.inst_eq_substTypeAt a h.1, ErasedTy.inst_eq_substTypeAt b h.2]
        rfl
    | .set a, h => by
        simp only [ErasedTy.tvarsLt] at h
        rw [ErasedTy.inst, ErasedTy.inst_eq_substTypeAt a h]
        rfl
    | .tvar i, h => by
        simp only [ErasedTy.tvarsLt, decide_eq_true_eq] at h
        rw [ErasedTy.inst, ErasedTy.substTypeAt, ErasedTy.typeEnvAt_zero_of_lt h, List.getElem?_eq_getElem h]
    | .other, _ => rfl
  theorem ErasedTyList.inst_eq_substTypeAt {ts : List ErasedTy} :
      (as : ErasedTyList) → ErasedTyList.tvarsLt ts.length as = true →
        ErasedTyList.inst ts as = some (ErasedTyList.substTypeAt 0 ts as)
    | .nil, _ => rfl
    | .cons a as, h => by
        simp only [ErasedTyList.tvarsLt, Bool.and_eq_true] at h
        rw [ErasedTyList.inst, ErasedTy.inst_eq_substTypeAt a h.1, ErasedTyList.inst_eq_substTypeAt as h.2]
        rfl
end

/-- 具体化と sort の位置への代入の対応: `inst` が成功するなら、型の sort の位置に `c = 0` の代入をした位置は、
具体化した型の sort の位置である。 -/
theorem ErasedTy.reflectSlot_of_inst {ts : List ErasedTy} {e e' : ErasedTy} (h : e.inst ts = some e') :
    e.reflectSlot.substTypeAt 0 ts = e'.reflectSlot := by
  rw [← ErasedTy.reflectSlot_substTypeAt, ErasedTy.substTypeAt_of_inst e h]

/-- 具体化と `resultData` の更新の対応: `inst` が成功するなら、型の `resultData` に `c = 0` の代入をしたものは、
具体化した型の `resultData` である（型変数の結果が data に替わる場合を含む）。 -/
theorem ErasedTy.substResultDataAt_of_inst {ts : List ErasedTy} {e e' : ErasedTy} (h : e.inst ts = some e') :
    SymbolSig.substResultDataAt 0 ts e.reflectSlot e.reflectResultData = e'.reflectResultData := by
  rw [← ErasedTy.reflectResultData_substTypeAt, ErasedTy.substTypeAt_of_inst e h]

/-- 宣言の型引数の列 `[.tvar 0, …, .tvar (n-1)]` に、長さ `n` の型引数の列 `es` を代入すると、`es` の各型の sort の
位置の列になる。 -/
theorem reflectDeclTypeArgs_substTypeAt (es : List ErasedTy) :
    (Surface.reflectDeclTypeArgs es.length).map (SortSlot.substTypeAt 0 es) = es.map ErasedTy.reflectSlot := by
  apply List.ext_getElem
  · simp [Surface.reflectDeclTypeArgs]
  · intro i h1 h2
    have hi : i < es.length := by simpa using h2
    simp [Surface.reflectDeclTypeArgs, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt_zero_of_lt hi]

/-- 仮引数の型の列の具体化が成功するなら、仮引数の sort の位置の列に `c = 0` の代入をした列は、具体化した型の
sort の位置の列である。 -/
theorem map_reflectSlot_substTypeAt_of_mapM {es : List ErasedTy} :
    (as : List Ty) → {want : List ErasedTy} → as.mapM (fun (a : Ty) => a.erase.inst es) = some want →
      (as.map Ty.reflectSlot).map (SortSlot.substTypeAt 0 es) = want.map ErasedTy.reflectSlot
  | [], _, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
  | a :: as, _, h => by
      simp only [List.mapM_cons] at h
      cases h1 : a.erase.inst es with
      | none => simp [h1] at h
      | some a' =>
          cases h2 : as.mapM (fun (a : Ty) => a.erase.inst es) with
          | none => simp [h1, h2] at h
          | some ws =>
              simp only [h1, h2, bind, Option.bind_some, pure, Option.some.injEq] at h
              subst h
              simp only [List.map_cons, ← ErasedTy.reflectSlot_erase a, ErasedTy.reflectSlot_of_inst h1,
                map_reflectSlot_substTypeAt_of_mapM as h2]

namespace Surface

/-- 宣言の署名と具体化した適用の署名の一致: `@reflect` の関数 `f` の型引数の数が宣言の型パラメータの数に等しく、
仮引数と結果の篩を消した型の具体化が成功するとき、宣言の署名（`Program.reflectSymbolSig`）に呼出しの型引数の
篩を消した型 `es` を代入した署名は、具体化した適用の署名 `reflectInstSig es want res` と、引数・結果・`resultData`・
型引数の全ての欄で等しい。 -/
theorem Program.reflectSymbolSig_substTypeAt {p : Program} {f : FunName} {d : Def} {ts : List Ty}
    {want : List ErasedTy} {res : ErasedTy}
    (hd : p.defs f = some d) (hr : p.isReflectFun f = true) (hn : ts.length = d.tparams.length)
    (hw : d.params.mapM (fun (a : Ty) => a.erase.inst (ts.map Ty.erase)) = some want)
    (hres : d.ret.erase.inst (ts.map Ty.erase) = some res) :
    (p.reflectSymbolSig f).map (SymbolSig.substTypeAt 0 (ts.map Ty.erase)) =
      some (reflectInstSig (ts.map Ty.erase) want res) := by
  have hlen : d.tparams.length = (ts.map Ty.erase).length := by simp [hn]
  simp only [Program.reflectSymbolSig, hd, hr, ite_true, Option.map_some, Option.some.injEq,
    SymbolSig.substTypeAt, reflectInstSig, SymbolSig.mk.injEq]
  refine ⟨map_reflectSlot_substTypeAt_of_mapM d.params hw, ?_, ?_, ?_⟩
  · rw [← ErasedTy.reflectSlot_erase d.ret]
    exact ErasedTy.reflectSlot_of_inst hres
  · rw [← ErasedTy.reflectSlot_erase d.ret]
    exact ErasedTy.substResultDataAt_of_inst hres
  · rw [hlen]
    exact reflectDeclTypeArgs_substTypeAt _

/-- 生成した適用の項の署名は、宣言の署名に呼出しの型引数を代入した署名である: 宣言を `Program.reflectCallSig` で読む
環境で、`ReflectTermEnv.call?` が `@reflect` の関数 `f` の適用の項を作ったなら、その項の署名は、宣言の署名に呼出しの
型引数の篩を消した型を代入した署名と等しい。 -/
theorem Program.reflectSymbolSig_substTypeAt_of_call {p : Program} {E : ReflectTermEnv}
    (hE : E.sigOf = p.reflectCallSig) {f : FunName} {ts : List Ty} {positions : List Nat} {xs : List ReflectValue}
    {g : SymbolRef} {sig : SymbolSig} {args : List (Option Term)} {res : ErasedTy}
    (h : E.call? f ts positions xs = some (some (.app g sig args), res)) :
    (p.reflectSymbolSig f).map (SymbolSig.substTypeAt 0 (ts.map Ty.erase)) = some sig := by
  unfold ReflectTermEnv.call? at h
  rw [hE] at h
  cases hd : p.defs f with
  | none => simp [Program.reflectCallSig, hd] at h
  | some d =>
    cases hr : p.isReflectFun f with
    | false => simp [Program.reflectCallSig, hd, hr] at h
    | true =>
      simp only [Program.reflectCallSig, hd, hr, ite_true, Option.bind_some] at h
      split at h
      next hc =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨ordered, _, want, hw, res', hres, h⟩ := h
        split at h
        next =>
          simp only [Option.some.injEq, Prod.mk.injEq, Term.app.injEq] at h
          obtain ⟨⟨_, rfl, _⟩, _⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact Program.reflectSymbolSig_substTypeAt hd hr hc.1 hw hres
        next => simp at h
      next => simp at h

/-- 具体化した適用の署名のずらし: 篩を消した型から作った署名をずらすことは、ずらした型から署名を作ることと同じである
（型引数・引数・結果の型を同じくずらす）。 -/
theorem reflectInstSig_shiftTypes (k c : Nat) (ts args : List ErasedTy) (res : ErasedTy) :
    (reflectInstSig ts args res).shiftTypes k c =
      reflectInstSig (ts.map (ErasedTy.shiftTypes k c)) (args.map (ErasedTy.shiftTypes k c)) (res.shiftTypes k c) := by
  simp only [reflectInstSig, SymbolSig.shiftTypes, List.map_map, Function.comp_def, ErasedTy.reflectSlot_shiftTypes,
    ErasedTy.reflectResultData_shiftTypes]

end Surface

end Benitoite.Release.Refinement
