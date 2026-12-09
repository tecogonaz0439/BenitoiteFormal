import Benitoite.Release.Refinement.TypeShiftSyntax
import Benitoite.Release.Refinement.Patterns

namespace Benitoite.Release.Refinement

/-- 操作の捕捉で具体化する、引数の最上位の範囲位置。 -/
def Ty.instTarget (rs : List RangeExpr) : Ty → Ty
  | .opaque o (.rvar i) => .opaque o ((RangeIx.rvar i).inst rs)
  | .scoped o k (.rvar i) => .scoped o k ((RangeIx.rvar i).inst rs)
  | a => a

structure OpSig where
  tparams : TypeCtx
  names : List String
  params : List Ty
  ret : Ty
  eff : EffName

/-- 利用者の操作の範囲を、引数と結果の全ての位置で具体化した節の署名。 -/
noncomputable def OpDecl.sigR (od : OpDecl) (us : List RangeExpr) : OpSig :=
  ⟨TypeCtx.values od.tparams, od.names,
    od.params.map (fun a => match us with | [] => a | _ => a.instR us),
    (match us with | [] => od.ret | _ => od.ret.instR us), od.eff⟩

@[simp] theorem OpDecl.sigR_tparams (od : OpDecl) (us : List RangeExpr) :
    (od.sigR us).tparams = TypeCtx.values od.tparams := rfl
@[simp] theorem OpDecl.sigR_names (od : OpDecl) (us : List RangeExpr) :
    (od.sigR us).names = od.names := rfl
@[simp] theorem OpDecl.sigR_params_length (od : OpDecl) (us : List RangeExpr) :
    (od.sigR us).params.length = od.params.length := List.length_map _
@[simp] theorem OpDecl.sigR_eff (od : OpDecl) (us : List RangeExpr) :
    (od.sigR us).eff = od.eff := rfl
@[simp] theorem OpDecl.sigR_nil (od : OpDecl) :
    od.sigR [] = ⟨TypeCtx.values od.tparams,od.names,od.params,od.ret,od.eff⟩ := by
  simp [OpDecl.sigR]

def opSigAt (P : Program) (B : Builtins) (S : RangeExpr) : OpRef → Option OpSig
  | .fail => none
  | .user o => (P.ops o).map fun d => ⟨TypeCtx.values d.tparams,d.names,d.params,d.ret,d.eff⟩
  | .prim b => match B.sig b with
    | none => none
    | some s => s.opEff.map fun e =>
        ⟨s.tparams,s.names,s.params.map (Ty.instTarget (List.replicate s.rkinds.length S)),s.ret,e⟩

def opSig (P : Program) (B : Builtins) : OpRef → Option OpSig :=
  opSigAt P B (.absolute .top)

def Eff.ClauseRangeIs (e : Eff) (l : EffName) (r : RangeExpr) : Prop :=
  (∀ i,¬e.mem (.rho i)) ∧ e.mem (.name l (.fixed r)) ∧
    ∀ ix,e.mem (.name l ix) → ix=.fixed r

/-- 節の添字 `S` の許容。Top か、組み込みの操作の保護本体の効果についての規則の値であり、整形式で正規形である
（節の操作の型の範囲の位置に置くので、型の整形式性が求める閉じた範囲の整形式性と正規形を、選ぶ箇所で求める）。 -/
def ClauseIxOk (B : Builtins) (e : Eff) (o : OpRef) (S : RangeExpr) : Prop :=
  S=.absolute .top ∨ ∃ b s l,o=.prim b ∧ B.sig b=some s ∧ s.opEff=some l ∧ e.ClauseRangeIs l S ∧
    S.WF ∧ S.Canonical

def ClauseSig (P : Program) (B : Builtins) (e : Eff) (o : OpRef) (sg : OpSig) : Prop :=
  ∃ S,ClauseIxOk B e o S ∧ opSigAt P B S o=some sg ∧
    (∀ (b : PrimName) (s : PrimSig), o = .prim b → B.sig b = some s →
      s.tel.RowsIn (· < s.neffs)) ∧
    ∀ name od, o = .user name → P.ops name = some od → od.rkinds = []

theorem ClauseSig.ne_fail {P B e o sg} (h : ClauseSig P B e o sg) : o≠.fail := by
  obtain ⟨S,_,hh,_⟩ := h
  rintro rfl
  cases hh

theorem ClauseSig.sourceTelRows {P B e o sg b s}
    (h : ClauseSig P B e o sg) (ho : o = .prim b) (hs : B.sig b = some s) :
    s.tel.RowsIn (· < s.neffs) := h.choose_spec.2.2.1 b s ho hs

/-- 空の範囲列を扱う利用者の節が選ぶ宣言の空条件。 -/
theorem ClauseSig.user_no_ranges {P B e o sg name od}
    (h : ClauseSig P B e o sg) (ho : o = .user name) (hd : P.ops name = some od) :
    od.rkinds = [] := h.choose_spec.2.2.2 name od ho hd

theorem ClauseSig.of_opSig {P B e o sg} (h : opSig P B o=some sg)
    (hr : ∀ (b : PrimName) (s : PrimSig), o = .prim b → B.sig b = some s →
      s.tel.RowsIn (· < s.neffs))
    (hu : ∀ name od, o = .user name → P.ops name = some od → od.rkinds = []) : ClauseSig P B e o sg :=
  ⟨.absolute .top,Or.inl rfl,h,hr,hu⟩

/-- 組み込みの旧署名には、利用者の種類列の条件を要求しない。 -/
theorem ClauseSig.of_prim_opSig {P B e b sg} (h : opSig P B (.prim b) = some sg)
    (hr : ∀ (name : PrimName) (s : PrimSig), (.prim b : OpRef) = .prim name → B.sig name = some s →
      s.tel.RowsIn (· < s.neffs)) : ClauseSig P B e (.prim b) sg :=
  ClauseSig.of_opSig h hr (by intro name od ho; cases ho)

def effOps (P : Program) (B : Builtins) (l : EffName) : Option (List OpRef) :=
  match P.effects l with
  | some os => some (os.map OpRef.user)
  | none => (B.effects l).map (List.map OpRef.prim)

def Clause.op : Clause → OpRef
  | .mk o _ _ _ _ => o
  | .fail _ _ => .fail

def handles (h : List Clause) (o : OpRef) : Bool := h.any (fun c => c.op==o)

/-- 選ばれた組込みの一覧に、範囲の起点を発行する関数がある。 -/
def Builtins.issuesIn (B : Builtins) (l : EffName) : Bool :=
  match B.effects l with
  | some bs => bs.any fun b => match B.sig b with
      | some s => decide (s.kind = .pathBases)
      | none => false
  | none => false

/-- 利用者の一覧を選んだラベルでは、組込みの一覧を読まない。 -/
def issuesSelected (P : Program) (B : Builtins) (l : EffName) : Bool :=
  match P.effects l with
  | some _ => false
  | none => B.issuesIn l

def handled (P : Program) (B : Builtins) (h : List Clause) : Eff :=
  .mk (fun a => match a with
    | .name l _ => match effOps P B l with
      | some (o::os) => (o::os).all (handles h) && !issuesSelected P B l
      | _ => false
    | .rho _ => false) []

abbrev handledSelected (P : Program) (B : Builtins) (h : List Clause) : Eff := handled P B h

def BinderTypes.LocalWF (nt : Nat) : Nat → List Ty → Prop
  | _,[] => True
  | n,a::as => a.WF 0 nt n ∧ BinderTypes.LocalWF nt (n+1) as

def OpSig.WF (sg : OpSig) : Prop :=
  BinderTypes.LocalWF sg.tparams.length 0 sg.params ∧ sg.ret.WF 0 sg.tparams.length sg.params.length

def OpSig.continuation (sg : OpSig) (t : Ty) (e : Eff) : Ty :=
  .cont sg.ret ((shiftTypes sg.tparams.length 0 t).shiftV sg.params.length 0)
    ((shiftRowsTypes sg.tparams.length 0 e).shiftV sg.params.length 0)

def OpSig.context (sg : OpSig) (Γ : Ctx) (t : Ty) (e : Eff) : Ctx :=
  ((Γ.shiftE sg.tparams.length).extendMany sg.params).extend (sg.continuation t e)

def failureContext (Γ : Ctx) (E : Ty) : Ctx :=
  ((Γ.shiftE 1).extend (shiftTypes 1 0 E)).extendNone

end Benitoite.Release.Refinement
