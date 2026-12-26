import Benitoite.Release.Refinement.Coverage
import Benitoite.Release.Refinement.Surface.CheckNoRangeClauses

/-!
# 篩の条件を落とした形だけの所属での網羅の健全性

`Inhabits` の写しで、`refined` の構成子から `RefinementPossible` を外した所属（`ShapeInhabits`）を置き、
`Coverage.lean` の形の被覆（`shapes_cover`）と有用性の判定の健全性（`usefulFuelWithView_none_sound_of_cover`）を
この所属で言い直す。今の網羅の健全性の証明は入れ子の篩の条件を使わないので、同じ判定から形だけの網羅が出る。
初期領域（`InitialDomain.member`）が最上位の篩を読む所は、初期領域の所属（`DomainShapeMember`）を前提として呼ぶ側に
任せ、篩を読まない初期領域（`.plain`）の型では無条件の形（`exhaustive_shape_sound_plain`）にする。

数学の読みの観測は担い手の範囲の外の整数を持ちうるので、実行時の値の所属 `Inhabits` を満たす値へ写せない
（入れ子の欄の篩が担い手の範囲の外でだけ成り立つ型など）。形だけの所属は篩を読まないので、観測の形を写した値が
満たす。観測からの写しと、照合の条件との一致は、まだ示していない。
-/
namespace Benitoite.Release.Refinement
namespace ShapeCov
open _root_.Benitoite.Release.Refinement.Coverage

mutual
  /-- 形だけの所属。篩は読まずに中の型へ降りる。 -/
  inductive ShapeInhabits (P : Program) : Ty → Val → Prop where
    | const {c} : ShapeInhabits P c.type (.const c)
    | con {c ts tys args cd} : P.cons c = some cd → cd.ntys = ts.length →
        (∀ a ∈ cd.args, a.WF 0 cd.ntys 0) →
        ShapeInhabitsAll P (cd.args.map (Ty.subst ts [])) args →
        ShapeInhabits P (.data cd.data ts) (.con c tys args)
    | atError {detail} : ResultShape.StandardError P
        ⟨"Result", "Ok", "Error", atErrorType⟩ →
        ShapeInhabits P atErrorType (.atError detail)
    | list {a elems} : ShapeInhabitsEach P a elems → ShapeInhabits P (.list a) (.list elems)
    | fn {ns ps r e v} : ShapeInhabits P (.fn ns ps r e) v
    | dependentFn {t v} : ShapeInhabits P (.dependentFn t) v
    | tvar {i v} : ShapeInhabits P (.tvar i) v
    | reference {a v} : ShapeInhabits P (.reference a) v
    | lazy {a v} : ShapeInhabits P (.lazy a) v
    | cont {b t e v} : ShapeInhabits P (.cont b t e) v
    | map {a b v} : ShapeInhabits P (.map a b) v
    | set {a v} : ShapeInhabits P (.set a) v
    | bytes {v} : ShapeInhabits P .bytes v
    | dict {cl a v} : ShapeInhabits P (.dict cl a) v
    | tapp {i as v} : ShapeInhabits P (.tapp i as) v
    | ctor {c v} : ShapeInhabits P (.ctor c) v
    | external {id ts v} : ShapeInhabits P (.external id ts) v
    | scoped {o k ix v} : ShapeInhabits P (.scoped o k ix) v
    | pathBases {v} : ShapeInhabits P .pathBases v
    | scopePattern {k v} : ShapeInhabits P (.scopePattern k) v
    | refined {a p v} : ShapeInhabits P a v → ShapeInhabits P (.refined a p) v
    | checked {o r t} : ShapeInhabits P (.opaque o (.fixed r)) (.checked t)
    | checkedRequest {o r t req} : ShapeInhabits P (.opaque o (.fixed r)) (.checkedRequest t req)
    | checkedAtOpaque {o ix r snapshot target req} :
        ShapeInhabits P (.opaque o ix) (.checkedAt r snapshot target req)
  inductive ShapeInhabitsAll (P : Program) : List Ty → List Val → Prop where
    | nil : ShapeInhabitsAll P [] []
    | cons {a as v vs} : ShapeInhabits P a v → ShapeInhabitsAll P as vs →
        ShapeInhabitsAll P (a :: as) (v :: vs)
  inductive ShapeInhabitsEach (P : Program) : Ty → List Val → Prop where
    | nil {a} : ShapeInhabitsEach P a []
    | cons {a v vs} : ShapeInhabits P a v → ShapeInhabitsEach P a vs → ShapeInhabitsEach P a (v :: vs)
end

/-! ## 所属からの写し -/

mutual
  theorem Inhabits.toShape {P : Program} {a : Ty} {v : Val} (h : Inhabits P a v) : ShapeInhabits P a v := by
    match h with
    | .const => exact .const
    | .con hc hn hw hs => exact .con hc hn hw (InhabitsAll.toShape hs)
    | .atError hs => exact .atError hs
    | .list hs => exact .list (InhabitsEach.toShape hs)
    | .refined hs _ => exact .refined (Inhabits.toShape hs)
    | .fn => exact .fn
    | .dependentFn => exact .dependentFn
    | .tvar => exact .tvar
    | .reference => exact .reference
    | .lazy => exact .lazy
    | .cont => exact .cont
    | .map => exact .map
    | .set => exact .set
    | .bytes => exact .bytes
    | .dict => exact .dict
    | .tapp => exact .tapp
    | .ctor => exact .ctor
    | .external => exact .external
    | .scoped => exact .scoped
    | .pathBases => exact .pathBases
    | .scopePattern => exact .scopePattern
    | .checked => exact .checked
    | .checkedRequest => exact .checkedRequest
    | .checkedAtOpaque => exact .checkedAtOpaque
  theorem InhabitsAll.toShape {P : Program} {as : List Ty} {vs : List Val} (h : InhabitsAll P as vs) :
      ShapeInhabitsAll P as vs := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (Inhabits.toShape hv) (InhabitsAll.toShape hs)
  theorem InhabitsEach.toShape {P : Program} {a : Ty} {vs : List Val} (h : InhabitsEach P a vs) :
      ShapeInhabitsEach P a vs := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (Inhabits.toShape hv) (InhabitsEach.toShape hs)
end

/-! ## 列の補題 -/

theorem shapeAll_length {P : Program} {ts : List Ty} {vs : List Val}
    (h : ShapeInhabitsAll P ts vs) : ts.length = vs.length := by
  induction ts generalizing vs with
  | nil => cases h; rfl
  | cons a ts ih => cases h with | cons _ ht => simp [ih ht]

theorem shapeAll_append {P : Program} {ts us : List Ty} {xs ys : List Val}
    (h : ShapeInhabitsAll P ts xs) (h' : ShapeInhabitsAll P us ys) :
    ShapeInhabitsAll P (ts ++ us) (xs ++ ys) := by
  induction ts generalizing xs with
  | nil => cases h; exact h'
  | cons a ts ih => cases h with | cons hv ht => exact .cons hv (ih ht)

theorem shapeEach_take {P : Program} {a : Ty} {vs : List Val}
    (h : ShapeInhabitsEach P a vs) (n : Nat) : ShapeInhabitsEach P a (vs.take n) := by
  induction vs generalizing n with
  | nil => simp; exact .nil
  | cons v vs ih =>
      cases h with | cons hv ht =>
        cases n with
        | zero => exact .nil
        | succ n => exact .cons hv (ih ht n)

theorem shapeEach_drop {P : Program} {a : Ty} {vs : List Val}
    (h : ShapeInhabitsEach P a vs) (n : Nat) : ShapeInhabitsEach P a (vs.drop n) := by
  induction vs generalizing n with
  | nil => simp; exact .nil
  | cons v vs ih =>
      cases h with | cons hv ht =>
        cases n with
        | zero => exact .cons hv ht
        | succ n => exact ih ht n

theorem shapeEach_all {P : Program} {a : Ty} {vs : List Val}
    (h : ShapeInhabitsEach P a vs) : ShapeInhabitsAll P (List.replicate vs.length a) vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
      cases h with | cons hv ht =>
        simp only [List.length_cons, List.replicate_succ]; exact .cons hv (ih ht)

theorem longValues_shape {P : Program} {a : Ty} {xs : List Val} {front back : Nat}
    (hx : ShapeInhabitsEach P a xs) (h : front + back ≤ xs.length) :
    ShapeInhabitsAll P (List.replicate (front + back) a) (longValues front back xs) := by
  have hl := shapeEach_all (shapeEach_take hx front)
  have hr := shapeEach_all (shapeEach_drop hx (xs.length - back))
  have hh := shapeAll_append hl hr
  simpa [longValues, List.replicate_append_replicate, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : front ≤ xs.length), Nat.sub_sub_self (by omega : back ≤ xs.length)] using hh

/-! ## 正規形 -/

theorem ShapeInhabits.refined_iff {P : Program} {a : Ty} {p : Pred} {v : Val} :
    ShapeInhabits P (.refined a p) v ↔ ShapeInhabits P a v := by
  constructor
  · intro h
    have : ∀ b, b = Ty.refined a p → ShapeInhabits P b v → ShapeInhabits P a v := by
      intro b hb h
      match h with
      | .const (c := c) => cases c <;> cases hb
      | .refined ha => cases hb; exact ha
      | .con _ _ _ _ | .atError _ | .list _ | .fn | .dependentFn | .tvar | .reference | .lazy | .cont | .map
        | .set | .bytes | .dict | .tapp | .ctor | .external | .scoped | .pathBases | .scopePattern | .checked
        | .checkedRequest | .checkedAtOpaque => cases hb
    exact this _ rfl h
  · exact .refined

theorem ShapeInhabits.core_iff {P : Program} (a : Ty) (v : Val) :
    ShapeInhabits P a.core v ↔ ShapeInhabits P a v := by
  cases a with
  | refined a p => rw [ShapeInhabits.refined_iff, ← ShapeInhabits.core_iff a v]; simp [Ty.core]
  | _ => simp [Ty.core]

theorem ShapeInhabits.refineNorm_iff {P : Program} {a : Ty} {p : Pred} {v : Val} :
    ShapeInhabits P (a.refineNorm p) v ↔ ShapeInhabits P a v := by
  rw [← ShapeInhabits.core_iff, Ty.core_refineNorm, ShapeInhabits.core_iff]

theorem ShapeInhabits.list_inv {P : Program} {a : Ty} {v : Val} (h : ShapeInhabits P a v) :
    ∀ b, a = .list b → ∃ xs, v = .list xs ∧ ShapeInhabitsEach P b xs := by
  match h with
  | .const (c := c) => intro b he; cases c <;> cases he
  | .list hs => intro b he; cases he; exact ⟨_, rfl, hs⟩
  | .con _ _ _ _ | .atError _ | .fn | .dependentFn | .tvar | .reference | .lazy | .cont | .map | .set | .bytes
    | .dict | .tapp | .ctor | .external | .scoped | .pathBases | .scopePattern | .refined _ | .checked
    | .checkedRequest | .checkedAtOpaque => intro b he; cases he

theorem ShapeInhabits.data_inv {P : Program} {a : Ty} {v : Val} (h : ShapeInhabits P a v) :
    ∀ d ts, a = .data d ts →
      (∃ c tys args cd, v = .con c tys args ∧ P.cons c = some cd ∧ cd.data = d ∧
        cd.ntys = ts.length ∧ (∀ a ∈ cd.args, a.WF 0 cd.ntys 0) ∧
        ShapeInhabitsAll P (cd.args.map (Ty.subst ts [])) args) ∨
      (d = "Scope.ScopeError" ∧ ts = [] ∧ ∃ detail, v = .atError detail ∧
        ResultShape.StandardError P ⟨"Result", "Ok", "Error", atErrorType⟩) := by
  match h with
  | .const (c := c) => intro d ts he; cases c <;> cases he
  | .con hc hn hw hs => intro d ts he; cases he; exact .inl ⟨_, _, _, _, rfl, hc, rfl, hn, hw, hs⟩
  | .atError hs => intro d ts he; cases he; exact .inr ⟨rfl, rfl, _, rfl, hs⟩
  | .list _ | .fn | .dependentFn | .tvar | .reference | .lazy | .cont | .map | .set | .bytes | .dict | .tapp
    | .ctor | .external | .scoped | .pathBases | .scopePattern | .refined _ | .checked | .checkedRequest
    | .checkedAtOpaque => intro d ts he; cases he

theorem ShapeInhabits.norm_iff {P : Program} (a : Ty) (v : Val) :
    ShapeInhabits P a.norm v ↔ ShapeInhabits P a v := by
  cases a with
  | refined a p =>
    rw [Ty.norm, ShapeInhabits.refineNorm_iff, ShapeInhabits.refined_iff, ShapeInhabits.norm_iff a v]
  | list a =>
    have walk : ∀ (xs : List Val), ShapeInhabitsEach P a.norm xs ↔ ShapeInhabitsEach P a xs := by
      intro xs
      induction xs with
      | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
      | cons x xs ih =>
        constructor
        · intro h; cases h with
          | cons hx hs => exact .cons ((ShapeInhabits.norm_iff a x).mp hx) (ih.mp hs)
        · intro h; cases h with
          | cons hx hs => exact .cons ((ShapeInhabits.norm_iff a x).mpr hx) (ih.mpr hs)
    constructor
    · intro h
      obtain ⟨xs, rfl, hs⟩ := ShapeInhabits.list_inv h _ rfl
      exact .list ((walk xs).mp hs)
    · intro h
      obtain ⟨xs, rfl, hs⟩ := ShapeInhabits.list_inv h _ rfl
      exact .list ((walk xs).mpr hs)
  | data d ts =>
    have he : ∀ cd : ConDecl, cd.args.map (Ty.subst (Ty.normTys ts) []) = cd.args.map (Ty.subst ts []) := by
      intro cd; apply List.map_congr_left; intro a _; exact a.subst_norm_images ts
    constructor
    · intro h
      rcases ShapeInhabits.data_inv h d (Ty.normTys ts) rfl with
        ⟨c, tys, args, cd, rfl, hc, rfl, hn, hw, hs⟩ | ⟨rfl, ht, detail, rfl, hs⟩
      · exact .con hc (by simpa only [Ty.normTys_eq_map, List.length_map] using hn) hw (he cd ▸ hs)
      · have : ts = [] := by simpa only [Ty.normTys_eq_map, List.map_eq_nil_iff] using ht
        subst ts; exact .atError hs
    · intro h
      rcases ShapeInhabits.data_inv h d ts rfl with
        ⟨c, tys, args, cd, rfl, hc, rfl, hn, hw, hs⟩ | ⟨rfl, rfl, detail, rfl, hs⟩
      · exact .con hc (by simpa only [Ty.normTys_eq_map, List.length_map] using hn) hw ((he cd).symm ▸ hs)
      · exact .atError hs
  | dependentFn t =>
    constructor
    · intro _; exact .dependentFn
    · intro _; unfold Ty.norm Ty.foldFn; split <;> first | exact .fn | exact .dependentFn
  | fn ns ps r e => exact ⟨fun _ => .fn, fun _ => .fn⟩
  | reference a => exact ⟨fun _ => .reference, fun _ => .reference⟩
  | lazy a => exact ⟨fun _ => .lazy, fun _ => .lazy⟩
  | cont b t e => exact ⟨fun _ => .cont, fun _ => .cont⟩
  | map a b => exact ⟨fun _ => .map, fun _ => .map⟩
  | set a => exact ⟨fun _ => .set, fun _ => .set⟩
  | dict cl a => exact ⟨fun _ => .dict, fun _ => .dict⟩
  | tapp i ts => exact ⟨fun _ => .tapp, fun _ => .tapp⟩
  | external id ts => exact ⟨fun _ => .external, fun _ => .external⟩
  | _ => exact Iff.rfl
termination_by sizeOf a

theorem shapeAll_of_norm {P : Program} {as : List Ty} {vs : List Val}
    (h : ShapeInhabitsAll P (as.map Ty.norm) vs) : ShapeInhabitsAll P as vs := by
  induction as generalizing vs with
  | nil => cases h; exact .nil
  | cons a as ih => cases h with
    | cons hv hs => exact .cons ((ShapeInhabits.norm_iff a _).mp hv) (ih hs)

/-! ## 形の一歩 -/

/-- `ShapeStep` の、欄の値の所属を形だけの所属にした版。 -/
def ShapeStepS (P : Program) (ctors : DataName → List ConName) (ty : Ty)
    (column : List Pat) (q : Pat) (v : Val) : Prop :=
  ∃ s xs ps, s ∈ shapes P ctors ty column ∧ Represents s v xs ∧
    ShapeInhabitsAll P s.fields xs ∧ specialize q s = some ps ∧ (matchList ps xs).isSome = true

theorem ShapeStep.toShapeS {P : Program} {ctors : DataName → List ConName} {ty : Ty}
    {column : List Pat} {q : Pat} {v : Val} (h : ShapeStep P ctors ty column q v) :
    ShapeStepS P ctors ty column q v := by
  obtain ⟨s, xs, ps, hs, hr, hi, hp, hm⟩ := h
  exact ⟨s, xs, ps, hs, hr, InhabitsAll.toShape hi, hp, hm⟩

theorem shapeStepS_wild {P : Program} {ctors : DataName → List ConName} {ty : Ty}
    {column : List Pat} {q : Pat} {v : Val} {s : Shape} {xs : List Val}
    (hs : s ∈ shapes P ctors ty column) (hr : Represents s v xs)
    (hi : ShapeInhabitsAll P s.fields xs) (hw : isWild q = true) :
    ShapeStepS P ctors ty column q v := by
  obtain ⟨ps, hp, hm⟩ := specialize_wild hw hr
  exact ⟨s, xs, ps, hs, hr, hi, hp, hm⟩

theorem shapeStepS_list {P : Program} {ctors : DataName → List ConName}
    {a : Ty} {column : List Pat} {q : Pat} {xs : List Val}
    (hq : q ∈ column) (hc : compatible P (.list a) q = true)
    (hx : ShapeInhabitsEach P a xs) (hm : (matchVal q (.list xs)).isSome = true) :
    ShapeStepS P ctors (.list a) column q (.list xs) := by
  let bounds := listBounds column
  let min := max bounds.1 (bounds.2.1 + bounds.2.2)
  have hfront : bounds.2.1 + bounds.2.2 ≤ min := Nat.le_max_right _ _
  have hexact : bounds.1 ≤ min := Nat.le_max_left _ _
  by_cases hlen : xs.length < min
  · have hs : Shape.exact xs.length a ∈ shapes P ctors (.list a) column := by
      simp only [shapes, Ty.core, List.mem_append]
      left
      apply List.mem_map.mpr
      exact ⟨xs.length, List.mem_range.mpr hlen, rfl⟩
    have hr : Represents (.exact xs.length a) (.list xs) xs := .exact a xs
    have hi : ShapeInhabitsAll P (Shape.exact xs.length a).fields xs := by
      simpa [Shape.fields] using shapeEach_all hx
    by_cases hw : isWild q = true
    · exact shapeStepS_wild hs hr hi hw
    have hw' : isWild q = false := by cases he : isWild q <;> simp_all
    cases q <;> simp [isWild, compatible] at hc hw'
    rename_i before rest after
    have hmc := hm
    simp only [matchVal_list, Bool.and_eq_true, decide_eq_true_eq] at hmc
    have hcount : before.length + after.length ≤ xs.length := by
      cases rest <;> simp_all <;> omega
    refine ⟨.exact xs.length a, xs,
      before ++ List.replicate (xs.length - (before.length + after.length)) .wild ++ after,
      hs, hr, hi, ?_, ?_⟩
    · simp [specialize, isWild, hmc.1.1]
    · rw [padded_match before after xs hcount]
      simp [hmc.1.2, hmc.2]
  · have hmin : min ≤ xs.length := by omega
    have hs : Shape.long min bounds.2.1 bounds.2.2 a ∈ shapes P ctors (.list a) column := by
      simp [shapes, Ty.core, min, bounds]
    have hr : Represents (.long min bounds.2.1 bounds.2.2 a) (.list xs)
        (longValues bounds.2.1 bounds.2.2 xs) := .long a min _ _ xs hmin hfront
    have hi : ShapeInhabitsAll P (Shape.long min bounds.2.1 bounds.2.2 a).fields
        (longValues bounds.2.1 bounds.2.2 xs) :=
      longValues_shape hx (by omega)
    by_cases hw : isWild q = true
    · exact shapeStepS_wild hs hr hi hw
    have hw' : isWild q = false := by cases he : isWild q <;> simp_all
    cases q <;> simp [isWild, compatible] at hc hw'
    rename_i before rest after
    have hbound := listBounds_spec column before rest after hq
    have hmc := hm
    simp only [matchVal_list, Bool.and_eq_true, decide_eq_true_eq] at hmc
    cases rest with
    | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hmc
        change before.length + after.length + 1 ≤ bounds.1 at hbound
        omega
    | some r =>
        change before.length ≤ bounds.2.1 ∧ after.length ≤ bounds.2.2 at hbound
        have hcount : before.length + after.length ≤ min := by omega
        refine ⟨.long min bounds.2.1 bounds.2.2 a, longValues bounds.2.1 bounds.2.2 xs,
          before ++ List.replicate (bounds.2.1 + bounds.2.2 - (before.length + after.length)) .wild ++ after,
          hs, hr, hi, ?_, ?_⟩
        · simp [specialize, isWild, hbound, hcount]
        · rwa [long_match before after r xs _ _ (by omega) hbound.1 hbound.2]

theorem shapeStepS_con {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {c : ConName} {cd : ConDecl} {ts tys : List Ty} {xs : List Val}
    (hctors : CtorsComplete P ctors) (hdecl : P.cons c = some cd) (hn : cd.ntys = ts.length)
    (hx : ShapeInhabitsAll P (cd.args.map (Ty.subst ts [])) xs)
    (hc : compatible P (.data cd.data ts) q = true)
    (hm : (matchVal q (.con c tys xs)).isSome = true) :
    ShapeStepS P ctors (.data cd.data ts) column q (.con c tys xs) := by
  let fields := substTys ts cd.args
  have hf : conFields P cd.data ts c = some fields := by simp [conFields, hdecl, hn, fields]
  have hi : ShapeInhabitsAll P fields xs := by
    apply shapeAll_of_norm
    simpa only [fields, substTys, List.map_map, Function.comp_def, substTy_norm] using hx
  have hs : Shape.con c fields ∈ shapes P ctors (.data cd.data ts) column := by
    apply List.mem_map.mpr
    exact ⟨c, hctors c cd hdecl, by simp [hf]⟩
  have hr : Represents (.con c fields) (.con c tys xs) xs := .con c fields tys xs (shapeAll_length hi)
  by_cases hw : isWild q = true
  · exact shapeStepS_wild hs hr hi hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  cases q <;> simp [isWild, compatible] at hc hw'
  rename_i d ps
  simp only [matchVal] at hm
  split at hm
  · rename_i he
    subst d
    have hp : ps.length = fields.length := by
      have hl := matchList_length hm
      exact hl.trans hr.length.symm
    exact ⟨.con c fields, xs, ps, hs, hr, hi, by simp [specialize, isWild, hp], hm⟩
  · simp_all

theorem shapeStepS_atError {P : Program} {ctors : DataName → List ConName}
    {column : List Pat} {q : Pat} {detail : AtError}
    (hctors : CtorsComplete P ctors)
    (herr : ResultShape.StandardError P ⟨"Result", "Ok", "Error", atErrorType⟩)
    (hc : compatible P atErrorType q = true)
    (hm : (matchVal q (.atError detail)).isSome = true) :
    ShapeStepS P ctors atErrorType column q (.atError detail) := by
  obtain ⟨_, _, ⟨cd, hd, hdata, hn, hargs⟩, hp⟩ := herr
  have hi : ShapeInhabitsAll P atErrorFields detail.values :=
    InhabitsAll.toShape (Detail.values_inhabits hp detail)
  have hf : conFields P "Scope.ScopeError" [] "Scope.ScopeError.At" = some atErrorFields := by
    simp [conFields, hd, hdata, hn, hargs, substTys, substTy, atErrorFields,
      atDetailType, Ty.rawBind, rawBindTys]
  have hs : Shape.con "Scope.ScopeError.At" atErrorFields ∈ shapes P ctors atErrorType column := by
    apply List.mem_map.mpr
    exact ⟨_, by simpa only [hdata] using hctors _ _ hd, by simp [hf]⟩
  have hr : Represents (.con "Scope.ScopeError.At" atErrorFields) (.atError detail) detail.values :=
    .atError _ _ (by simp [atErrorFields, Detail.values])
  by_cases hw : isWild q = true
  · exact shapeStepS_wild hs hr hi hw
  have hw' : isWild q = false := by cases he : isWild q <;> simp_all
  cases q <;> simp [isWild, compatible, atErrorType, Ty.core] at hc hw'
  rename_i c ps
  simp only [matchVal] at hm
  split at hm
  · rename_i he
    subst c
    have hl : ps.length = atErrorFields.length := (matchList_length hm).trans hr.length.symm
    exact ⟨_, _, ps, hs, hr, hi, by simp [specialize, isWild, hl], hm⟩
  · simp_all

/-- 形だけの所属の値に対する形の被覆（`Coverage.shapes_cover` の写し。篩の構成子は中の型へ降りる）。 -/
theorem shapes_cover_shape {P : Program} {ctors : DataName → List ConName}
    {ty : Ty} {column : List Pat} {q : Pat} {v : Val}
    (hctors : CtorsComplete P ctors) (hq : q ∈ column) (hv : ShapeInhabits P ty v)
    (hc : compatible P ty q = true) (hm : (matchVal q v).isSome = true) :
    ShapeStepS P ctors ty column q v := by
  cases hv with
  | const =>
      rename_i c
      cases c with
      | integer n => exact ShapeStep.toShapeS (shapeStep_integer (ctors := ctors) (column := column) hq hc hm)
      | character c => exact ShapeStep.toShapeS (shapeStep_character (ctors := ctors) (column := column) hq hc hm)
      | boolean b => exact ShapeStep.toShapeS (shapeStep_boolean (ctors := ctors) (column := column) hc hm)
      | unit => exact ShapeStep.toShapeS (shapeStep_unit (ctors := ctors) (column := column) hc hm)
      | string s => exact ShapeStep.toShapeS (shapeStep_string (ctors := ctors) (column := column) hq hc hm)
      | _ =>
          apply ShapeStep.toShapeS
          apply shapeStep_other (by simp [Const.type, Ty.core, shapes])
          cases q <;> simp_all [Const.type, Ty.core, compatible, isWild]
  | con hd hn _ hx => exact shapeStepS_con hctors hd hn hx hc hm
  | @refined a φ v hv => exact shapes_cover_shape (ty := a) hctors hq hv hc hm
  | atError hs => exact shapeStepS_atError hctors hs hc hm
  | list hx => exact shapeStepS_list hq hc hx hm
  | _ =>
      apply ShapeStep.toShapeS
      apply shapeStep_other (by simp [shapes, Ty.core])
      cases q <;> simp_all [compatible, Ty.core, isWild]
termination_by sizeOf ty
decreasing_by
  simp_all
  omega

theorem shapesWithView_cover_shape {P : Program} {ctors : DataName → List ConName}
    {ty : Ty} {column : List Pat} {q : Pat} {v : Val} (view : CoverageView)
    (hctors : CtorsComplete P ctors) (hq : q ∈ column) (hv : ShapeInhabits P ty v)
    (hc : compatible P ty q = true) (hm : (matchVal q v).isSome = true) :
    ∃ s xs ps, s ∈ shapesWithView P ctors view ty column ∧ Represents s v xs ∧
      ShapeInhabitsAll P s.fields xs ∧ specialize q s = some ps ∧
      (matchList ps xs).isSome = true := by
  obtain ⟨s, xs, ps, hs, hr, hi, hp, hm⟩ := shapes_cover_shape hctors hq hv hc hm
  exact ⟨s, xs, ps, mem_shapesWithView view hs, hr, hi, hp, hm⟩

/-! ## 有用性の判定 -/

/-- `Coverage.usefulFuelWithView_none_sound_of_cover` の写し（所属を形だけの所属にした）。 -/
theorem usefulFuelWithView_none_sound_of_cover_shape (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView) (Q : Program)
    (cover : ∀ {ty column q v}, q ∈ column → ShapeInhabits Q ty v →
      compatible P ty q = true → (matchVal q v).isSome = true →
      ∃ s xs ps, s ∈ shapesWithView P ctors view ty column ∧ Represents s v xs ∧
        ShapeInhabitsAll Q s.fields xs ∧ specialize q s = some ps ∧
        (matchList ps xs).isSome = true) (fuel : Nat) :
    ∀ tys rows q vs, (usefulFuelWithView P ctors view fuel tys rows q).witness = none →
      ShapeInhabitsAll Q tys vs → (matchList q vs).isSome = true →
      ∃ row ∈ rows, (matchList row vs).isSome = true := by
  induction fuel with
  | zero => intro tys rows q vs h; simp [usefulFuelWithView, fallback] at h
  | succ fuel ih =>
      intro tys matrix query vs h hv hq
      simp only [usefulFuelWithView] at h
      split at h
      · simp [fallback] at h
      · rename_i hlen
        have heq : tys.length = query.length := by simpa using hlen
        let rows0 := matrix.filter fun row => row.length == query.length && row.length == tys.length
        have hsub0 : ∀ r ∈ rows0, r ∈ matrix := fun r hr => (List.mem_filter.mp hr).1
        have hlen0 : ∀ r ∈ rows0, r.length = vs.length := by
          intro r hr
          have hh := (List.mem_filter.mp hr).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hh
          exact hh.2.trans (shapeAll_length hv)
        cases tys with
        | nil =>
            cases hv
            cases query with
            | nil =>
                change (if rows0.isEmpty then (⟨some [], false⟩ : UsefulnessResult) else ⟨none, false⟩).witness = none at h
                have hn : rows0 ≠ [] := by intro he; simp [he] at h
                cases he : rows0 with
                | nil => exact False.elim (hn he)
                | cons r rs =>
                    have hmem : r ∈ rows0 := by rw [he]; simp
                    have hm : r ∈ matrix := hsub0 r hmem
                    have hl := hlen0 r hmem
                    have hr : r = [] := by simpa using hl
                    exact ⟨r, hm, by simp [hr, matchList]⟩
            | cons q qs => simp at heq
        | cons ty tys =>
            cases query with
            | nil => simp at heq
            | cons q qs =>
                cases hv with | @cons _ _ v vs hv hvs =>
                  simp only [matchList_cons, Bool.and_eq_true] at hq
                  change (if !compatible P ty q then fallback (q :: qs) else _).witness = none at h
                  split at h
                  · simp [fallback] at h
                  · rename_i hcompat
                    have hcompat' : compatible P ty q = true := by simpa using hcompat
                    let rows := rows0.filter fun row => row.head?.any (compatible P ty)
                    have hsub : ∀ r ∈ rows, r ∈ matrix := fun r hr => hsub0 r (List.mem_filter.mp hr).1
                    have hlength : ∀ r ∈ rows, r.length = vs.length + 1 := fun r hr => hlen0 r (List.mem_filter.mp hr).1
                    change (if rows.any (List.all · isWild) then (⟨none, false⟩ : UsefulnessResult) else _).witness = none at h
                    split at h
                    · rename_i hwild
                      obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp hwild
                      exact ⟨r, hsub r hr, matchList_wild hw (by simpa using hlength r hr)⟩
                    · change (if rows.isEmpty then fallback (q :: qs) else _).witness = none at h
                      split at h
                      · simp [fallback] at h
                      · let column := rows.filterMap List.head? ++ [q]
                        change UsefulnessResult.witness (if column.all isWild then _ else _) = none at h
                        split at h
                        · rename_i hw
                          have hn : (usefulFuelWithView P ctors view fuel tys (rows.map List.tail) qs).witness = none := by
                            change ((usefulFuelWithView P ctors view fuel tys (rows.map List.tail) qs).witness.map
                              (CoverageWitness.wild :: ·)) = none at h
                            exact Option.map_eq_none_iff.mp h
                          obtain ⟨tail, ht, hm⟩ := ih tys (rows.map List.tail) qs _ hn hvs hq.2
                          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
                          cases r with
                          | nil => have hh := hlength [] hr; simp only [List.length_nil] at hh; omega
                          | cons p ps =>
                              have hp : p ∈ column := List.mem_append_left _ (List.mem_filterMap.mpr ⟨p :: ps, hr, rfl⟩)
                              have hpw := List.all_eq_true.mp hw p hp
                              have hmt : (matchList ps vs).isSome = true := by simpa only [List.tail_cons] using hm
                              exact ⟨p :: ps, hsub _ hr, by simp [matchVal_wild hpw, hmt]⟩
                        · let ss := shapesWithView P ctors view ty column
                          change (if !isWild q && !(ss.any fun s => (specialize q s).isSome) then fallback (q :: qs) else _).witness = none at h
                          split at h
                          · simp [fallback] at h
                          · obtain ⟨s, xs, args, hs, hr, hxs, hspec, hargs⟩ :=
                              cover (column := column) (by simp [column]) hv hcompat' hq.1
                            have hn := firstUseful_none h s hs
                            change (match specialize q s with
                              | none => (⟨none, false⟩ : UsefulnessResult)
                              | some args => _).witness = none at hn
                            rw [hspec] at hn
                            let r := usefulFuelWithView P ctors view fuel (s.fields ++ tys) (specializeRows s rows) (args ++ qs)
                            change (match r.witness with
                              | none => r
                              | some ws => if ws.length = s.fields.length + qs.length then
                                  { r with witness := some (s.witness (ws.take s.fields.length) :: ws.drop s.fields.length) }
                                else fallback (q :: qs) r.fuelExhausted).witness = none at hn
                            have hrec : r.witness = none := by
                              cases he : r.witness with
                              | none => rfl
                              | some ws =>
                                  rw [he] at hn
                                  dsimp only at hn
                                  split at hn <;> simp [fallback] at hn
                            have hqa : (matchList (args ++ qs) (xs ++ vs)).isSome = true := by
                              rw [matchList_append args qs xs vs (matchList_length hargs)]
                              simp [hargs, hq.2]
                            obtain ⟨r, hrr, hmatch⟩ := ih (s.fields ++ tys) (specializeRows s rows) (args ++ qs)
                              _ hrec (shapeAll_append hxs hvs) hqa
                            obtain ⟨r, hrr, hmatch⟩ := specializeRows_restore hr
                              (by intro r hr; have hl := hlength r hr; simpa using hl) hrr hmatch
                            exact ⟨r, hsub r hrr, hmatch⟩

theorem usefulFuelWithView_none_sound_shape (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView) (hc : CtorsComplete P ctors) (fuel : Nat) :
    ∀ tys rows q vs, (usefulFuelWithView P ctors view fuel tys rows q).witness = none →
      ShapeInhabitsAll P tys vs → (matchList q vs).isSome = true →
      ∃ row ∈ rows, (matchList row vs).isSome = true :=
  usefulFuelWithView_none_sound_of_cover_shape P ctors view P
    (shapesWithView_cover_shape view hc) fuel

theorem usefulWithView_singleton_none_sound_shape (P : Program) (ctors : DataName → List ConName)
    (view : CoverageView)
    (a : Ty) (ps : List Pat) (q : Pat) (hc : CtorsComplete P ctors)
    (h : usefulWithView P ctors view [a] (ps.map (fun p => [p])) [q] = none)
    (v : Val) (hv : ShapeInhabits P a v) (hq : (matchVal q v).isSome = true) :
    ∃ p ∈ ps, (matchVal p v).isSome = true := by
  have hm : (matchList [q] [v]).isSome = true := by simp [matchList, hq]
  obtain ⟨row, hr, hm⟩ := usefulFuelWithView_none_sound_shape P ctors view hc _ [a] (ps.map (fun p => [p])) [q]
    [v] h (.cons hv .nil) hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact ⟨p, hp, by simpa [Coverage.matchList_cons, matchList] using hm⟩

/-! ## 初期領域と網羅の判定 -/

/-- 初期領域の形だけの所属。空の領域は値を持たない（数学の読みでも篩が偽の型は空）。ほかの領域では、篩を除いた
台の型への形だけの所属と、領域の問いへの照合を持つ。最上位の篩は、この述語を作る側（数学の読みの意味）が読む。 -/
def DomainShapeMember (P : Program) {a : Ty} (d : InitialDomain a) (v : Val) : Prop :=
  match d with
  | .empty _ => False
  | .plain b => ShapeInhabits P b v
  | .month => ShapeInhabits P (.base .integer) v ∧ (matchVal monthPattern v).isSome = true
  | .nonempty b => ShapeInhabits P (.list b) v ∧ (matchVal headRestPattern v).isSome = true
  | .length b n => ShapeInhabits P (.list b) v ∧ (matchVal (exactLengthPattern n.toNat) v).isSome = true

private theorem classify_exhaustive_shape {r : UsefulnessResult} (h : classify r = .exhaustive) :
    r.witness = none := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- 網羅の判定の成功は、初期領域の形だけの所属の値について、照合する選択肢を与える。 -/
theorem coverage_shape_sound (P : Program) (ctors : DataName → List ConName) (view : CoverageView)
    (a : Ty) (ps : List Pat) (hc : CtorsComplete P ctors)
    (h : coverage P ctors view a ps = .exhaustive) (v : Val)
    (hm : DomainShapeMember P (initialDomain a) v) :
    ∃ p ∈ ps, (matchVal p v).isSome = true := by
  unfold coverage at h
  have hw := classify_exhaustive_shape h
  generalize initialDomain a = d at hw hm
  cases d with
  | empty b => exact hm.elim
  | plain b => exact usefulWithView_singleton_none_sound_shape P ctors view _ ps .wild hc hw v hm rfl
  | month => exact usefulWithView_singleton_none_sound_shape P ctors view _ ps _ hc hw v hm.1 hm.2
  | nonempty b => exact usefulWithView_singleton_none_sound_shape P ctors view _ ps _ hc hw v hm.1 hm.2
  | length b n => exact usefulWithView_singleton_none_sound_shape P ctors view _ ps _ hc hw v hm.1 hm.2

/-- 検査器の網羅の判定（`Surface.Check.exhaustive`）の版。 -/
theorem exhaustive_shape_sound {q : Surface.Check.Input} {view : CoverageView} {a : Ty} {ps : List Pat}
    (hc : CtorsComplete q.D.core q.formation.ctors)
    (h : Surface.Check.exhaustive q view a ps = true) (v : Val)
    (hm : DomainShapeMember q.D.core (initialDomain a) v) :
    ∃ p ∈ ps, (matchVal p v).isSome = true := by
  have hcov : coverage q.D.core q.formation.ctors view a ps = .exhaustive := by
    unfold Surface.Check.exhaustive Surface.CheckPatterns.exhaustiveWithView at h
    split at h
    · assumption
    · cases h
    · cases h
  exact coverage_shape_sound _ _ view a ps hc hcov v hm

/-- 初期領域が篩を読まない型（`initialDomain a = .plain a`）に限った版: 形だけの所属の全ての値に照合する選択肢がある。 -/
theorem exhaustive_shape_sound_plain {q : Surface.Check.Input} {view : CoverageView} {a : Ty} {ps : List Pat}
    (hc : CtorsComplete q.D.core q.formation.ctors)
    (hd : initialDomain a = .plain a)
    (h : Surface.Check.exhaustive q view a ps = true) :
    ∀ v, ShapeInhabits q.D.core a.norm v → ∃ p ∈ ps, (matchVal p v).isSome = true := by
  intro v hv
  refine exhaustive_shape_sound hc h v ?_
  rw [hd]
  exact (ShapeInhabits.norm_iff a v).mp hv

/-- 所属の値は形だけの所属の値でもあるので、元の網羅（`Exhaustive`）は形だけの網羅の特別な場合である（照合）。 -/
example {q : Surface.Check.Input} {view : CoverageView} {a : Ty} {ps : List Pat}
    (hc : CtorsComplete q.D.core q.formation.ctors) (hd : initialDomain a = .plain a)
    (h : Surface.Check.exhaustive q view a ps = true) : Exhaustive q.D.core a ps :=
  fun v hv => exhaustive_shape_sound_plain hc hd h v (Inhabits.toShape hv)

end ShapeCov
end Benitoite.Release.Refinement
