import Benitoite.Release.Refinement.Surface.CertificateScanBase
import Benitoite.Release.Refinement.Surface.CheckOpen

/-! 証明書の照会専用の走査。元の検査・推論の関数は別のモジュールに保持する。
対応する関数から生成する。formalPlan gen-cert-scan で生成する。 -/

namespace Benitoite.Release.Refinement.Surface.CertificateScan
open CheckSubtyping CheckCompare

noncomputable section
local infixr:35 " AND " => Draft.and

mutual
  def LeCertificateDraft (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : LeCertificate → Draft
    | .refl _ | .forget _ _ | .scopedForget _ _ _ => true
    | .convert a b => normTyEq s a b
    | .trans c d => rawTyEq s c.target d.source AND LeCertificateDraft s P Γ Φ limit r c AND LeCertificateDraft s P Γ Φ limit r d
    | .fnEffect _ _ _ e f => effCovers s f e
    | .list c | .lazy c | .mapValue _ c => LeCertificateDraft s P Γ Φ limit r c
    | .introduce a p proof =>
        decide (p.Sorted Γ (some a)) AND CheckFormation.predAppsFormed? Γ (some a) p AND
          proofDraft (Γ.extend a) proof limit (assumptionsWith r Γ Φ a) p
    | .refine c p q proof => LeCertificateDraft s P Γ Φ limit r c AND
        (decide (p.Sorted Γ (some c.source)) AND CheckFormation.predAppsFormed? Γ (some c.source) p) AND
        (decide (q.Sorted Γ (some c.target)) AND CheckFormation.predAppsFormed? Γ (some c.target) q) AND
        proofDraft (Γ.extend c.source) proof limit (p :: assumptionsWith r Γ Φ c.source) q
    | .dependentFn c => TelClosureCertificateDraft s P Γ Φ limit r c
    | .scoped _ _ i j => decide (j.Covers i)
    | .data d cs => decide (cs.variances = P.varianceFor d cs.source.length) AND TypeArgsCertificateDraft s P Γ Φ limit r cs
  def TelCertificateDraft (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : TelCertificate → Draft
    | .done c e f => LeCertificateDraft s P Γ Φ limit r c AND effCovers s f e
    | .param _ c t => LeCertificateDraft s P Γ Φ limit r c AND TelCertificateDraft s P (Γ.extend c.source) (Φ.map Pred.lift) limit r t
  def TelClosureCertificateDraft (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : TelClosureCertificate → Draft
    | .refl _ => true
    | .tail c t => rawTelEq s c.target t.source AND TelClosureCertificateDraft s P Γ Φ limit r c AND TelCertificateDraft s P Γ Φ limit r t
  def TypeArgsCertificateDraft (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
      (limit : Nat) (r : Reading := .runtime) : TypeArgsCertificate → Draft
    | .nil => true
    | .covariant c cs | .contravariant c cs => LeCertificateDraft s P Γ Φ limit r c AND TypeArgsCertificateDraft s P Γ Φ limit r cs
    | .invariant a b cs => normTyEq s a b AND TypeArgsCertificateDraft s P Γ Φ limit r cs
end
def subtypeDraftAs (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
    (limit : Nat) (a b : Ty) (c : LeCertificate) (r : Reading := .runtime) : Draft :=
  rawTyEq s a c.source AND rawTyEq s b c.target AND LeCertificateDraft s P Γ Φ limit r c

def subtype (q : Check.Input) (Γ : Ctx) (Φ : List Pred) (h : Check.Hints) (i : Nat) (a b : Ty) : Draft :=
  subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps a b (h.le i)

def joins (q : Check.Input) (Γ : Ctx) (Φ : List Pred) (cs : List LeCertificate) : Draft :=
  Draft.all (cs.map fun c =>
    let draft := LeCertificateDraft q.formation.atoms q.D.core Γ Φ q.proofSteps q.reading c
    let draft := {draft with obligations := draft.observations.map (·.query.key, .join)}
    if draft.progress == .pending then {draft with pendingJoins := draft.pendingKeys} else draft)

def factsEntailed (Γ : Ctx) (limit : Nat) (premise goals : List Pred) : List LogicCertificate → Draft
  | [] => (goals.isEmpty : Bool)
  | c :: cs => match goals with
    | [] => (false : Bool)
    | p :: ps => proofDraft Γ c limit premise p AND factsEntailed Γ limit premise ps cs

namespace Closed
open Check CheckArguments CheckArguments

mutual
  def arg (q : CheckFormation.Input) (D : Declarations) (B : Builtins) (sat : SatDec)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
      Val → Ty → ArgGuide → Draft
    | .var j, a, .var => match Γ[j]? with
      | some (some b) => rawTyEq q.atoms b a AND decide (Ordinary b)
      | _ => false
    | v, a, .dictionary d b g => valueEq q.atoms v (d.toVal.rename (· + k)) AND
        (rawTyEq q.atoms (b.shiftV k 0) a AND dict q D B sat C Γ0 path d b g)
    | .const c, a, .const => rawTyEq q.atoms c.type a AND constOK B c
    | .con c ts [], a, .con => match D.cons c with
      | some cd => rawTyEq q.atoms (.data cd.data ts) a AND
          (decide (ts.length = cd.ntys ∧ cd.args = []) AND
            (CheckFormation.argsKinded q D.core C ts (List.replicate cd.ntys .value) AND
              (CheckFormation.annotation q D.core C Γ path (.data cd.data ts) AND
                (match D.records c with
                  | none => true
                  | some rd => rd.fields.isEmpty))))
      | none => false
    | .con c ts (w :: ws), a, .conFields record gs => match D.cons c with
      | some cd => rawTyEq q.atoms (.data cd.data ts) a AND
          (decide (ts.length = cd.ntys) AND
            (CheckFormation.argsKinded q D.core C ts (List.replicate cd.ntys .value) AND
              (cd.args.all (CheckFormation.wfTy q 0 cd.ntys 0) AND
                (CheckFormation.annotation q D.core C Γ path (.data cd.data ts) AND
                  (fields q D B sat C Γ0 k Γ Φ limit (path ++ [1]) (w :: ws)
                      (cd.args.map (CheckFormation.substTy q ts [])) gs AND
                    (match D.records c, record with
                      | none, _ => true
                      | some rd, some proof => proofDraft Γ proof limit (Γ.factsWith q.reading ++ Φ)
                          ((rd.refinement c).open (.dataValue c (Val.toTermSlots (w :: ws))))
                      | some _, none => false))))))
      | none => false
    | .list vs, .list a, .list gs => CheckFormation.annotation q D.core C Γ path a AND
        elems q D B sat C Γ0 k Γ Φ limit (path ++ [0]) vs a gs
    | v, a, .refine b p sort proof g => match v.toTerm? with
      | none => false
      | some t => rawTyEq q.atoms (.refined b p) a AND
          (arg q D B sat C Γ0 k Γ Φ limit (path ++ [0]) v b g AND
            (decide (b.HasSort sort) AND
              ((decide (p.Sorted Γ (some b)) AND CheckFormation.predAppsFormed? Γ (some b) p) AND
                (decide (p.WF (Γ.length + 1)) AND
                  (proofDraft Γ proof limit (Γ.factsWith q.reading ++ Φ) (p.open t) AND
                    (CheckFormation.annotation q D.core C Γ (path ++ [1]) b AND
                      CheckFormation.declaredPred q D.core C Γ (some b) (path ++ [2]) p))))))
    | _, _, _ => false
  def elems (q : CheckFormation.Input) (D : Declarations) (B : Builtins) (sat : SatDec)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
      List Val → Ty → List ElemGuide → Draft
    | [], _, [] => true
    | v :: vs, a, .mk b g c :: gs => arg q D B sat C Γ0 k Γ Φ limit (path ++ [0]) v b g AND
        (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND elems q D B sat C Γ0 k Γ Φ limit (path ++ [1]) vs a gs)
    | _, _, _ => false
  def fields (q : CheckFormation.Input) (D : Declarations) (B : Builtins) (sat : SatDec)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
      List Val → List Ty → List ElemGuide → Draft
    | [], [], [] => true
    | v :: vs, a :: as, .mk b g c :: gs => CheckFormation.annotation q D.core C Γ (path ++ [3]) a AND
        (arg q D B sat C Γ0 k Γ Φ limit (path ++ [0]) v b g AND
          (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND fields q D B sat C Γ0 k Γ Φ limit (path ++ [1]) vs as gs))
    | _, _, _ => false
end

def valsTys (q : CheckFormation.Input) (D : Declarations) (B : Builtins) (sat : SatDec)
    (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
    List Val → List Ty → List ElemGuide → Draft
  | [], [], [] => true
  | v :: vs, a :: as, .mk b g c :: gs => CheckFormation.annotation q D.core C Γ (path ++ [0]) a AND
      (arg q D B sat C Γ0 k Γ Φ limit (path ++ [1]) v b g AND
        (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND
          valsTys q D B sat C Γ0 k Γ Φ limit (path ++ [2]) vs as gs))
  | _, _, _ => false

def valsTel (q : CheckFormation.Input) (D : Declarations) (B : Builtins) (sat : SatDec)
    (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
    List Val → Tel → Ty → Eff → List ElemGuide → Draft
  | [], .done a e, r, f, [] => rawTyEq q.atoms a r AND
      (rawEffEq q.atoms e f AND CheckFormation.annotation q D.core C Γ path (.dependentFn (.done a e)))
  | v :: vs, .param _ a rest, r, e, .mk b g c :: gs =>
      CheckFormation.annotation q D.core C Γ (path ++ [0]) a AND
        (arg q D B sat C Γ0 k Γ Φ limit (path ++ [1]) v b g AND
          (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND
            valsTel q D B sat C Γ0 k Γ Φ limit (path ++ [2]) vs
              (CheckFormation.bindValueTel q v rest) r e gs))
  | _, _, _, _, _ => false

end Closed

namespace ClosedInterpolation
open Check CheckArguments

def checkSpreadAt (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (t : Tel) (ds : List DictEv)
    (k : Nat) (Γ : Ctx) (Φ : List Pred) (before : List Val) (spread : Val) (after : List Val)
    (result : Ty) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .Spread_only h [] => match before, after with
    | [], [] => Draft.all [
        Closed.elems q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path [spread] result (h.args 0),
        CheckFormation.annotation q.formation q.D.core C Γ path result]
    | _, _ => false
  | .node .Spread_front h [] => match before, after with
    | [], x :: xs => Draft.all [
        Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + k)) ++ [spread, .list (x :: xs)])
          (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps (h.ty 0) result (h.le 0),
        effCovers q.formation.atoms e (h.eff 0),
        CheckFormation.annotation q.formation q.D.core C Γ path result]
    | _, _ => false
  | .node .Spread_back h [] => match before, after with
    | y :: ys, [] => Draft.all [
        Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), spread])
          (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps (h.ty 0) result (h.le 0),
        effCovers q.formation.atoms e (h.eff 0),
        CheckFormation.annotation q.formation q.D.core C Γ path result]
    | _, _ => false
  | .node .Spread_middle h [] => match before, after with
    | y :: ys, x :: xs => Draft.after (Draft.all [
        Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), spread])
          (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        decide (Ordinary (h.ty 0)),
        CheckFormation.annotation q.formation q.D.core C Γ path (h.ty 0),
        effCovers q.formation.atoms e (h.eff 0)]) (Draft.all [
        Closed.valsTel q.formation q.D q.B q.satDec C Γ0 (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + (k + 1))) ++
            [.var 0, .list (Val.renameList (· + 1) (x :: xs))])
          (Tel.shiftV (k + 1) 0 t) (h.ty 1) (h.eff 1) (h.args 1),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core (Γ.extend (h.ty 0)) (Φ.map Pred.lift) q.proofSteps
          (h.ty 1) (result.shiftV 1 0) (h.le 0),
        effCovers q.formation.atoms (Eff.shiftV 1 0 e) (h.eff 1),
        CheckFormation.annotation q.formation q.D.core C Γ path result])
    | _, _ => false
  | _ => false

/-- 中間の結果を一つずつ束縛して文字列を連結する。 -/
def checkJoinAt (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (t : Tel) (k : Nat) (Γ : Ctx) (Φ : List Pred)
    (depth : Nat) (left : Val) (rights : List Val) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .Join_last h [] => match rights with
    | [right] => Draft.all [
        Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
          [left, right.rename (· + depth)] (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps (h.ty 0) (.base .string) (h.le 0),
        effCovers q.formation.atoms e (h.eff 0)]
    | _ => false
  | .node .Join_step h [g] => match rights with
    | right :: x :: xs => Draft.all [
        Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
          [left, right.rename (· + depth)] (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        decide (Ordinary (h.ty 0)),
        CheckFormation.annotation q.formation q.D.core C Γ path (h.ty 0),
        effCovers q.formation.atoms e (h.eff 0),
        checkJoinAt q C Γ0 t (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) (depth + 1) (.var 0)
          (x :: xs) (Eff.shiftV 1 0 e) (child path 0) g]
    | _ => false
  | _ => false
termination_by structural guide => guide

/-- 空・一部分・二部分以上の連結を、同じ規則の案内で照合する。 -/
def checkJoinPartsAt (q : Check.Input) (caller : List Bool) (C : TypeCtx) (Γ0 : Ctx)
    (k : Nat) (Γ : Ctx) (Φ : List Pred) (values : List Val) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .JoinParts_empty _ [] => match values with | [] => true | _ => false
  | .node .JoinParts_single h [] => match values with
    | [v] => Closed.elems q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path [v] (.base .string) (h.args 0)
    | _ => false
  | .node .JoinParts_many h [g] => match values with
    | v :: x :: xs => match q.opPrim (.binary .add) (.base .string) with
      | some (b, []) => match head q.formation q.D q.B q.satDec q.admitsDec q.admitsRDec caller C Γ0 path
          (.primName b [] [] []) (h.head 0) with
        | some (t, []) => checkJoinAt q C Γ0 t k Γ Φ 0 v (x :: xs) e (child path 0) g
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- 値・変換関数・部分を同じ順に消費し、変換の中間の結果だけを追加で束縛する。 -/
def checkInterpAt (q : Check.Input) (caller : List Bool) (C : TypeCtx) (Γ0 : Ctx)
    (k : Nat) (Γ : Ctx) (Φ : List Pred) (parts : List InterpPart) (values : List Val) (converters : Exprs)
    (acc : List Val) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .Interp_done _ [g] => match parts with
    | [] => checkJoinPartsAt q caller C Γ0 k Γ Φ acc e (child path 0) g
    | _ => false
  | .node .Interp_text _ [g] => match parts with
    | .text text :: ps => checkInterpAt q caller C Γ0 k Γ Φ ps values converters
        (if text = "" then acc else acc ++ [.const (.string text)]) e (child path 0) g
    | _ => false
  | .node .Interp_stringExpr _ [g] => match parts, values with
    | .stringExpr :: ps, v :: vs => checkInterpAt q caller C Γ0 k Γ Φ ps vs converters (acc ++ [v]) e (child path 0) g
    | _, _ => false
  | .node .Interp_converted h [g] => match parts, values, converters with
    | .converted _ :: ps, v :: vs, .cons f fs =>
      match head q.formation q.D q.B q.satDec q.admitsDec q.admitsRDec caller C Γ0 path f (h.head 0) with
      | some (t, ds) => Draft.all [
          Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
            (ds.map (fun d => d.toVal.rename (· + k)) ++ [v]) (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
          decide (Ordinary (h.ty 0)),
          CheckFormation.annotation q.formation q.D.core C Γ path (h.ty 0),
          effCovers q.formation.atoms e (h.eff 0),
          checkInterpAt q caller C Γ0 (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) ps
            (Val.renameList (· + 1) vs) fs (Val.renameList (· + 1) acc ++ [.var 0])
            (Eff.shiftV 1 0 e) (child path 0) g]
      | none => false
    | _, _, _ => false
  | .node .Interp_formatted h [g] => match parts, values, converters with
    | .formatted _ spec :: ps, v :: vs, .cons f fs =>
      match head q.formation q.D q.B q.satDec q.admitsDec q.admitsRDec caller C Γ0 path f (h.head 0) with
      | some (t, ds) => Draft.all [
          Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path
            (ds.map (fun d => d.toVal.rename (· + k)) ++ v :: spec.arguments)
            (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
          decide (Ordinary (h.ty 0)),
          CheckFormation.annotation q.formation q.D.core C Γ path (h.ty 0),
          effCovers q.formation.atoms e (h.eff 0),
          checkInterpAt q caller C Γ0 (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) ps
            (Val.renameList (· + 1) vs) fs (Val.renameList (· + 1) acc ++ [.var 0])
            (Eff.shiftV 1 0 e) (child path 0) g]
      | none => false
    | _, _, _ => false
  | _ => false
termination_by structural guide => guide

end ClosedInterpolation

namespace Closed
open Check CheckTry

def hintedvalsTys (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (vs : List Val) (as : List Ty) (h : Hints) (i : Nat) : Draft :=
  Closed.valsTys q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path vs as (h.args i)

def hintedvalsTel (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (vs : List Val) (t : Tel) (r : Ty) (e : Eff) (h : Hints) (i : Nat) : Draft :=
  Closed.valsTel q.formation q.D q.B q.satDec C Γ0 k Γ Φ q.proofSteps path vs t r e (h.args i)

mutual
  def checkExprAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (p : Position) (path : List Nat) (e : Expr) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    resultGuard q rows a ε AND match g with
    | .unknown | .failure _ => false
    | .node rule h children => match rule with
      | .E_BuilderOp => match e, children with
        | .builderOp op i args kind, [ga] =>
          match Δ[i]? with
          | some (some actual) =>
            let as := h.tys 0
            Draft.all [rawTyEq q.formation.atoms actual.contents kind.contents,
              annotation q C Γ path kind.contents, CheckFormation.argsKinded q.formation q.D.core C [kind.contents] [.value],
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length (bindParams Γ as) (liftMany as.length Φ) path (boundVars as.length)
                (op.parameters (renameKind (· + as.length) kind)) h 0,
              rawTyEq q.formation.atoms (op.resultType kind) a])]
          | _ => false
        | _, _ => false
      | .E_Local => match e, children with
        | .local i, [] => match Γ[i]? with
          | some (some t) => decide (Ordinary t) AND resultEq q t Eff.empty a ε
          | _ => false
        | _, _ => false
      | .E_Const => match e, children with
        | .constE t body, [gb] =>
          resultEq q t Eff.empty a ε AND checkExprAt (q.forConstant path) rows [] C (Γ.map fun _ => none) [] R .other (child path 0) body t Eff.empty gb
        | _, _ => false
      | .E_Fun => match e, children with
        | e@(.funName _ _ _ _), [] => match head q rows C Γ path e h 0 with
          | some (t, ds) => ds.isEmpty AND resultEq q (.dependentFn t) Eff.empty a ε
          | none => false
        | _, _ => false
      | .E_Prim => match e, children with
        | e@(.primName _ _ _ _), [] => match head q rows C Γ path e h 0 with
          | some (t, ds) => ds.isEmpty AND resultEq q (.dependentFn t) Eff.empty a ε
          | none => false
        | _, _ => false
      | .E_Op => match e, children with
        | e@(.opName _ _ _), [] => match head q rows C Γ path e h 0 with
          | some (t, ds) => ds.isEmpty AND resultEq q (.dependentFn t) Eff.empty a ε
          | none => false
        | _, _ => false
      | .E_FunDicts => match e, children with
        | e@(.funDicts _ _ _ ds names ps _ _ _), [] => match head q rows C Γ path e h 0 with
          | some (t, _) =>
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let qs := outerParams ps 0
            let Γ' := bindParams (hideConts Γ) qs; let Φ' := liftMany qs.length Φ
            Draft.all [resultEq q (.fn names qs r ec) Eff.empty a ε,
              decide (NamesWF names qs), annotation q C Γ path (.fn names qs r ec),
              hintedvalsTel q C (hideConts Γ) qs.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + qs.length)) ++ boundVars qs.length)
                (Tel.shiftV qs.length 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV qs.length 0), covers q (ec.shiftV qs.length 0) e',
              paramsIndependent ps 0]
          | none => false
        | _, _ => false
      | .E_MethName => match e, children with
        | e@(.methName _ _ _ _ ds names ps _ _ _), [] => match head q rows C Γ path e h 0 with
          | some (t, _) =>
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let qs := outerParams ps 0
            let Γ' := bindParams (hideConts Γ) qs; let Φ' := liftMany qs.length Φ
            Draft.all [resultEq q (.fn names qs r ec) Eff.empty a ε,
              decide (NamesWF names qs), annotation q C Γ path (.fn names qs r ec),
              hintedvalsTel q C (hideConts Γ) qs.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + qs.length)) ++ boundVars qs.length)
                (Tel.shiftV qs.length 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV qs.length 0), covers q (ec.shiftV qs.length 0) e',
              paramsIndependent ps 0]
          | none => false
        | _, _ => false
      | .E_OpDicts => match e, children with
        | e@(.opDicts _ _ ds names ps _ _ _), [] => match head q rows C Γ path e h 0 with
          | some (t, _) =>
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let qs := outerParams ps 0
            let Γ' := bindParams (hideConts Γ) qs; let Φ' := liftMany qs.length Φ
            Draft.all [resultEq q (.fn names qs r ec) Eff.empty a ε,
              decide (NamesWF names qs), annotation q C Γ path (.fn names qs r ec),
              hintedvalsTel q C (hideConts Γ) qs.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + qs.length)) ++ boundVars qs.length)
                (Tel.shiftV qs.length 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV qs.length 0), covers q (ec.shiftV qs.length 0) e',
              paramsIndependent ps 0]
          | none => false
        | _, _ => false
      | .E_DictValueDep => match dictValueSig e, children with
        | some (names, ps, ret, eff), [] => match head q rows C Γ path e h 0 with
          | some (t, ds) =>
            let k := ps.length; let r' := h.ty 0; let e' := h.eff 0
            let Γ' := (hideConts Γ).extendMany ps; let Φ' := liftMany k Φ
            Draft.all [resultEq q (.dependentFn (signatureTel names ps ret eff)) Eff.empty a ε,
              decide (NamesWF names ps), !paramsIndependent ps 0,
              annotation q C Γ path (.dependentFn (signatureTel names ps ret eff)), annotation q C Γ' path ret,
              hintedvalsTel q C Γ k Γ' Φ' path (ds.map (fun d => d.toVal.rename (· + k)) ++ boundVars k)
                (Tel.shiftV k 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' ret, covers q eff e']
          | none => false
        | _, _ => false
      | .E_Raise => match e, children with
        | .raise t error, [] =>
          Draft.all [resultEq q (.fn ["error"] [error] t (singleFailure q error)) Eff.empty a ε,
            annotation q C Γ path (.fn ["error"] [error] t (singleFailure q error)),
            decide (Ordinary t), decide (Ordinary error), CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds C) t .value]
        | _, _ => false
      | .E_HandleFail => match e, children with
        | .handleFail E t body clause, [gb, gc] =>
          let rest := h.eff 0; let ec := h.eff 1; let eb := h.eff 2
          Draft.all [resultEq q t (union q rest ec) a ε,
            checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body t eb gb,
            includes q eb (union q (singleFailure q E) rest), CheckAdmissible.noFailCheck q.formation.atoms rows rest,
            annotation q C Γ path E, annotation q C Γ path t,
            CheckFormation.rowAnnotations q.formation q.D.core C Γ path [ec],
            checkBlockAt q rows [] (TypeCtx.valueParam :: C) (failureContext Γ E) (liftMany 2 Φ)
              (R.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)) .other (child path 1) clause
              ((shiftTypes 1 0 t).shiftV 2 0) ((shiftRowsTypes 1 0 ec).shiftV 2 0) gc]
        | _, _ => false
      | .E_ExternalName => match e, children with
        | .externalName f ts, [] => match q.D.core.externalFunction f with
          | some d => OpenRangeFormationCheck.tel q.formation.atoms 0 d.parameters AND
              Draft.all [resultEq q (.dependentFn (CheckFormation.instTel q.formation d.parameters ts [])) Eff.empty a ε,
              decide (ts.length = d.tparams.length), CheckFormation.argsKinded q.formation q.D.core C ts d.kinds,
              CheckArguments.satAll q.formation.atoms q.satDec C ts d.tparams,
              CheckFormation.annotations q.formation q.D.core C [] path ts,
              CheckFormation.signatureInstance q.formation q.D.core C Γ path d.parameters d.kinds ts []]
          | none => false
        | _, _ => false
      | .E_NullCon => match e, children with
        | .nullCon c ts, [] => match q.D.cons c with
          | some cd => Draft.all [resultEq q (.data cd.data ts) Eff.empty a ε,
              decide (ts.length = cd.ntys ∧ cd.args = []),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              annotation q C Γ path (.data cd.data ts)]
          | none => false
        | _, _ => false
      | .E_ConValue => match e, children with
        | .conValue c ts names ps, [] => match q.D.cons c with
          | some cd => Draft.all [resultEq q (.fn names ps (.data cd.data ts) Eff.empty) Eff.empty a ε,
              decide (ts.length = cd.ntys ∧ names = q.D.constructorNames c cd ∧ NamesWF names ps ∧ ps ≠ []),
              CheckArguments.tysEq q.formation.atoms ps (cd.args.map (CheckFormation.substTy q.formation ts [])),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0),
              annotation q C Γ path (.fn names ps (.data cd.data ts) Eff.empty),
              hintedvalsTys q C Γ ps.length (bindParams (hideConts Γ) ps) (liftMany ps.length Φ) path (boundVars ps.length)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs ps.length ts) [])) h 0]
          | none => false
        | _, _ => false
      | .E_Literal => match e, children with
        | .literal l, [] => CheckArguments.constOK q.B l.toConst AND resultEq q l.toConst.type Eff.empty a ε
        | _, _ => false
      | .E_NegInt => match e, children with
        | .negInt _, [] => resultEq q (.base .integer) Eff.empty a ε
        | _, _ => false
      | .E_NegFloat => match e, children with
        | .negFloat _, [] => resultEq q (.base .float) Eff.empty a ε
        | _, _ => false
      | .E_NegDecimal => match e, children with
        | .negDecimal n scale, [] =>
          CheckArguments.constOK q.B (.decimal (-n) scale) AND resultEq q (.base .decimal) Eff.empty a ε
        | _, _ => false
      | .E_NegInteger8 => match e, children with
        | .negInteger8 n, [] =>
          CheckArguments.constOK q.B (.integer8 (-Int.ofNat n)) AND resultEq q (.base .integer8) Eff.empty a ε
        | _, _ => false
      | .E_NegInteger16 => match e, children with
        | .negInteger16 n, [] =>
          CheckArguments.constOK q.B (.integer16 (-Int.ofNat n)) AND resultEq q (.base .integer16) Eff.empty a ε
        | _, _ => false
      | .E_NegInteger32 => match e, children with
        | .negInteger32 n, [] =>
          CheckArguments.constOK q.B (.integer32 (-Int.ofNat n)) AND resultEq q (.base .integer32) Eff.empty a ε
        | _, _ => false
      | .E_NegFloat32 => match e, children with
        | .negFloat32 _, [] => resultEq q (.base .float32) Eff.empty a ε
        | _, _ => false
      | .E_Unit => match e, children with
        | .unit, [] => resultEq q (.base .unit) Eff.empty a ε
        | _, _ => false
      | .E_Block => match e, children with
        | .block body, [gb] => checkBlockAt q rows Δ C Γ Φ R p (child path 0) body a ε gb
        | _, _ => false
      | .E_Paren => match e, children with
        | .paren e, [ge] => checkExprAt q rows Δ C Γ Φ R p (child path 0) e a ε ge
        | _, _ => false
      | .E_Record => match e, children with
        | .record c ts positions args, [ga] => match q.D.cons c with
          | some cd =>
            let as := h.tys 0
            Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length (bindParams Γ as) (liftMany as.length Φ) path
                (recordFields positions.length positions (boundVars as.length) (.const .unit))
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs as.length ts) [])) h 0,
              recordBuildPositionsOkB cd.args.length positions as.length])]
          | none => false
        | _, _ => false
      | .E_RecordRefined => match e, children with
        | .record c ts positions args, [ga] => match q.D.records c, q.D.cons c with
          | some rd, some cd =>
            let as := h.tys 0; let Γ' := bindParams Γ as; let Φ' := liftMany as.length Φ
            let fields := recordFields positions.length positions (boundVars as.length) (.const .unit)
            Draft.all [rawTyEq q.formation.atoms (.refined (.data cd.data ts) (rd.refinement c)) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), annotation q C Γ path (.refined (.data cd.data ts) (rd.refinement c)),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length Γ' Φ' path fields (cd.args.map (CheckFormation.substTy q.formation (shiftTs as.length ts) [])) h 0,
              proofDraft Γ' (h.proof 0) q.proofSteps (Γ'.factsWith q.reading ++ Φ')
                ((liftRef as.length (rd.refinement c)).open (.dataValue c (Val.toTermSlots fields))),
              recordBuildPositionsOkB cd.args.length positions as.length])]
          | _, _ => false
        | _, _ => false
      | .E_RecordUpdate => match e, children with
        | .recordUpdate c ts n positions base args, [gb, ga] => match q.D.cons c with
          | some cd =>
            let as := h.tys 0; let source := Ty.data cd.data ts
            match CheckPatterns.altsTy q.formation q.D.core
              [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
              (source.shiftV (as.length + 1) 0) with
            | some δ =>
              let Γ' := bindParams (bindParams Γ (source :: as)) δ
              let Φ' := liftMany δ.length (liftMany (as.length + 1) Φ)
              Draft.all [rawTyEq q.formation.atoms source a,
                decide (ts.length = cd.ntys ∧ n = cd.args.length), annotation q C Γ path source,
                Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) base source ε gb,
                checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                  (Draft.all [hintedvalsTys q C Γ' 0 Γ' Φ' path (recordUpdateValues c n positions (boundVars as.length))
                  (cd.args.map (CheckFormation.substTy q.formation (shiftTs (as.length + 1 + δ.length) ts) [])) h 0,
                CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
                cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), exhaustive q closedView source [recordUpdatePattern c n positions],
                recordUpdatePositionsOkB n positions as.length])]
            | none => false
          | none => false
        | _, _ => false
      | .E_RecordUpdateRefined => match e, children with
        | .recordUpdate c ts n positions base args, [gb, ga] => match q.D.records c, q.D.cons c with
          | some rd, some cd =>
            let as := h.tys 0; let source := Ty.data cd.data ts
            match CheckPatterns.altsTy q.formation q.D.core
              [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
              (source.shiftV (as.length + 1) 0) with
            | some δ =>
              let Γ' := bindParams (bindParams Γ (source :: as)) δ
              let Φ' := liftMany δ.length (liftMany (as.length + 1) Φ)
              let values := recordUpdateValues c n positions (boundVars as.length)
              Draft.all [rawTyEq q.formation.atoms (.refined source (rd.refinement c)) a,
                decide (ts.length = cd.ntys ∧ n = cd.args.length),
                annotation q C Γ path (.refined source (rd.refinement c)),
                Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) base source ε gb,
                checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                  (Draft.all [hintedvalsTys q C Γ' 0 Γ' Φ' path values
                  (cd.args.map (CheckFormation.substTy q.formation (shiftTs (as.length + 1 + δ.length) ts) [])) h 0,
                CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
                cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), exhaustive q closedView source [recordUpdatePattern c n positions],
                proofDraft Γ' (h.proof 0) q.proofSteps (Γ'.factsWith q.reading ++ Φ')
                  ((liftRef (as.length + 1 + δ.length) (rd.refinement c)).open (.dataValue c (Val.toTermSlots values))),
                recordUpdatePositionsOkB n positions as.length])]
            | none => false
          | _, _ => false
        | _, _ => false
      | .E_ConCall => match e, children with
        | .conCall c ts args, [ga] => match q.D.cons c with
          | some cd =>
            let as := h.tys 0
            Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length (bindParams Γ as) (liftMany as.length Φ) path (boundVars as.length)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs as.length ts) [])) h 0])]
          | none => false
        | _, _ => false
      | .E_CallDirect => match e, children with
        | .call f labels positions args, [ga] => match head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let as := h.tys 0; let r := h.ty 0; let e' := h.eff 0
            let Γ' := bindParams Γ as; let Φ' := liftMany as.length Φ
            (callValues? f args).isNone AND decide (args.length = positions.length) AND Draft.all [decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false labels positions),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated as ε ga)
                (Draft.all [hintedvalsTel q C Γ as.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + as.length)) ++ recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit))
                (Tel.shiftV as.length 0 t) r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV as.length 0), covers q (ε.shiftV as.length 0) e', annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_CallDirectValues => match e, children with
        | .call f labels positions args, [] => match head q rows C Γ path f h 0, callValues? f args with
          | some (t, ds), some vs =>
            Draft.all [decide (vs.length = positions.length), decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false labels positions),
              hintedvalsTel q C Γ 0 Γ Φ path
                (DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit)) t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), annotation q C Γ path a]
          | _, _ => false
        | _, _ => false
      | .E_CallExternal => match e, children with
        | .call (.externalName f ts) labels positions args, [ga] =>
          match head q rows C Γ path (.externalName f ts) h 0 with
          | some (t, ds) =>
            let as := h.tys 0; let r := h.ty 0; let e' := h.eff 0
            let Γ' := bindParams Γ as; let Φ' := liftMany as.length Φ
            (callValues? (.externalName f ts) args).isNone AND decide (args.length = positions.length) AND Draft.all [ds.isEmpty, decide (CallOk t.names (telBinders t) false labels positions),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated as ε ga)
                (Draft.all [hintedvalsTel q C Γ as.length Γ' Φ' path (recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit)) t r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV as.length 0), covers q (ε.shiftV as.length 0) e', annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_CallExternalValues => match e, children with
        | .call (.externalName f ts) labels positions args, [] =>
          match head q rows C Γ path (.externalName f ts) h 0, callValues? (.externalName f ts) args with
          | some (t, ds), some vs =>
            Draft.all [ds.isEmpty, decide (vs.length = positions.length), decide (CallOk t.names (telBinders t) false labels positions),
              hintedvalsTel q C Γ 0 Γ Φ path
                (recordFields positions.length positions vs (.const .unit)) t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), annotation q C Γ path a]
          | _, _ => false
        | _, _ => false
      | .E_Call => match e, children with
        | .call f labels positions args, [gf, ga] =>
          let as := h.tys 0; let t := h.tel 0; let r := h.ty 0; let e' := h.eff 0
          let Γ' := bindParams Γ (.dependentFn t :: as); let Φ' := liftMany (as.length + 1) Φ
          Draft.all [(directCallee f).isNone, checkExprAt q rows Δ C Γ Φ R .other (child path 0) f (.dependentFn t) ε gf,
            decide (CallOk t.names (telBinders t) false labels positions),
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga)
              (Draft.all [hintedvalsTel q C Γ (as.length + 1) Γ' Φ' path (recordFields as.length positions (boundVars as.length) (.const .unit))
              (Tel.shiftV (as.length + 1) 0 t) r e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV (as.length + 1) 0), covers q (ε.shiftV (as.length + 1) 0) e', annotation q C Γ path a])]
        | _, _ => false
      | .E_PipeConCall => match e, children with
        | .pipe lhs (.conCall c ts args), [gl, ga] => match q.D.cons c with
          | some cd =>
            let tl := h.ty 0; let as := h.tys 0; let k := as.length + 1
            Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
              checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                (Draft.all [hintedvalsTys q C Γ k (bindParams Γ (tl :: as)) (liftMany k Φ) path (.var as.length :: boundVars as.length)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs k ts) [])) h 0])]
          | none => false
        | _, _ => false
      | .E_PipeConValue => match e, children with
        | .pipe lhs (.conValue c ts _ _), [gl] => match q.D.cons c with
          | some cd => Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs (h.ty 0) ε gl)
                (Draft.all [hintedvalsTys q C Γ 1 (bindParams Γ [h.ty 0]) (liftMany 1 Φ) path [.var 0]
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs 1 ts) [])) h 0])]
          | none => false
        | _, _ => false
      | .E_PipeCallDirect => match e, children with
        | .pipe lhs (.call f labels positions args), [gl, ga] => match head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let tl := h.ty 0; let as := h.tys 0; let r := h.ty 1; let e' := h.eff 0; let k := as.length + 1
            let Γ' := bindParams Γ (tl :: as); let Φ' := liftMany k Φ
            Draft.all [decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) true labels positions),
              Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
              checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                (Draft.all [hintedvalsTel q C Γ k Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + k)) ++ recordFields k (0 :: positions) (.var as.length :: boundVars as.length) (.const .unit))
                (Tel.shiftV k 0 t) r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV k 0), covers q (ε.shiftV k 0) e', annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_PipeCall => match e, children with
        | .pipe lhs (.call f labels positions args), [gl, gf, ga] =>
          let tl := h.ty 0; let as := h.tys 0; let t := h.tel 0; let r := h.ty 1; let e' := h.eff 0; let k := as.length + 2
          let Γ' := bindParams Γ (tl :: .dependentFn t :: as); let Φ' := liftMany k Φ
          Draft.all [(directCallee f).isNone, checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
            checkExprAt q rows Δ C Γ Φ R .other (child path 1) f (.dependentFn t) ε gf,
            decide (CallOk t.names (telBinders t) true labels positions),
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 2) args as ε ga)
              (Draft.all [hintedvalsTel q C Γ k Γ' Φ' path
              (recordFields (as.length + 1) (0 :: positions) (.var (as.length + 1) :: boundVars as.length) (.const .unit))
              (Tel.shiftV k 0 t) r e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV k 0), covers q (ε.shiftV k 0) e', annotation q C Γ path a])]
        | _, _ => false
      | .E_PipeApplyDirect => match e, children with
        | .pipe lhs rhs, [gl] => match head q rows C Γ path rhs h 0 with
          | some (t, ds) =>
            let tl := h.ty 0; let r := h.ty 1; let e' := h.eff 0; let Γ' := bindParams Γ [tl]; let Φ' := liftMany 1 Φ
            Draft.all [decide rhs.PipeValue, Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl)
                (Draft.all [hintedvalsTel q C Γ 1 Γ' Φ' path (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV 1 0), covers q (ε.shiftV 1 0) e', annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_PipeApply => match e, children with
        | .pipe lhs rhs, [gl, gr] =>
          let tl := h.ty 0; let t := h.tel 0; let r := h.ty 1; let e' := h.eff 0
          let Γ' := bindParams Γ [tl, .dependentFn t]; let Φ' := liftMany 2 Φ
          Draft.all [decide rhs.PipeValue, (directCallee rhs).isNone,
            Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
            checkExprAt q rows Δ C Γ Φ R .other (child path 1) rhs (.dependentFn t) ε gr])
              (Draft.all [hintedvalsTel q C Γ 2 Γ' Φ' path [.var 1] (Tel.shiftV 2 0 t) r e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV 2 0), covers q (ε.shiftV 2 0) e', annotation q C Γ path a])]
        | _, _ => false
      | .E_PredicateProject => match e, children with
        | .partialCall f@(.primName _ _ _ _) [] (.expr none 0 root (.expr none 1 source .nil)) ret eff, [gs] =>
          match root.valueOf?, head q rows C Γ path f h 0 with
          | some v, some (t, []) =>
            Draft.all [resultEq q ret eff a ε,
              Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) source (h.ty 1) Eff.empty gs)
                (Draft.all [hintedvalsTel q C Γ 0 Γ Φ path [v] t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) ret, covers q eff (h.eff 0),
              annotation q C Γ path ret])]
          | _, _ => false
        | _, _ => false
      | .E_PredicateCall => match e, children with
        | .partialCall f@(.primName _ _ _ _) [] (.expr none 0 target .nil) ret eff, [] =>
          match target.valueOf?, head q rows C Γ path f h 0 with
          | some v, some (t, []) =>
            Draft.all [resultEq q ret eff a ε,
              hintedvalsTel q C Γ 0 Γ Φ path [v] t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) ret, covers q eff (h.eff 0),
              annotation q C Γ path ret]
          | _, _ => false
        | _, _ => false
      | .E_PartialCallDirect => match e, children with
        | .partialCall f names args ret eff, [ga] => match head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let Γ' := bindParams (bindParams (hideConts Γ) (outerParams ps 0)) (as.map (Ty.shiftV m 0)); let Φ' := liftMany n (liftMany m Φ)
            Draft.all [!ps.isEmpty, rawTyEq q.formation.atoms ret (r.shiftV m 0), rawEffEq q.formation.atoms eff (ec.shiftV m 0),
              resultEq q (.fn (args.holeNames names) (outerParams ps 0) r ec) Eff.empty a ε,
              decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false args.labels args.positions),
              decide (NamesWF (args.holeNames names) ps), paramsIndependent ps 0, annotation q C Γ path (.fn (args.holeNames names) (outerParams ps 0) r ec),
              Draft.afterJoins (checkFixedAt q rows [] C (hideConts Γ) Φ (some r) (child path 0) args as ec ga)
                (Draft.all [hintedvalsTel q C Γ (m + n) Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + (m+n))) ++ recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
                (Tel.shiftV (m+n) 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV (m+n) 0), covers q (ec.shiftV (m+n) 0) e'])]
          | none => false
        | _, _ => false
      | .E_PartialCall => match e, children with
        | .partialCall f names args ret eff, [gf, ga] =>
          let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length+1; let t := h.tel 0
          let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
          let Γ' := bindParams (bindParams (hideConts Γ) (outerParams ps 0)) ((Ty.dependentFn t :: as).map (Ty.shiftV m 0))
          let Φ' := liftMany n (liftMany m Φ)
          Draft.all [(directCallee f).isNone, !ps.isEmpty,
            rawTyEq q.formation.atoms ret (r.shiftV m 0), rawEffEq q.formation.atoms eff (ec.shiftV m 0),
            resultEq q (.fn (args.holeNames names) (outerParams ps 0) r ec) Eff.empty a ε,
            checkExprAt q rows [] C (hideConts Γ) Φ (some r) .other (child path 0) f (.dependentFn t) ec gf,
            decide (CallOk t.names (telBinders t) false args.labels args.positions), decide (NamesWF (args.holeNames names) ps), paramsIndependent ps 0,
            annotation q C Γ path (.fn (args.holeNames names) (outerParams ps 0) r ec),
            Draft.afterJoins (checkFixedAt q rows [] C (hideConts Γ) Φ (some r) (child path 1) args as ec ga)
              (Draft.all [hintedvalsTel q C Γ (m+n) Γ' Φ' path (recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
              (Tel.shiftV (m+n) 0 t) r' e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV (m+n) 0), covers q (ec.shiftV (m+n) 0) e'])]
        | _, _ => false
      | .E_PartialCallDirectDep => match e, children with
        | .partialCall f names args ret eff, [ga] => match head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length
            let ef := h.eff 0; let r' := h.ty 0; let e' := h.eff 1
            let Γhole := (hideConts Γ).extendMany ps
            let Γ' := bindParams Γhole (as.map (Ty.shiftV m 0)); let Φ' := liftMany n (liftMany m Φ)
            Draft.all [!ps.isEmpty, resultEq q (.dependentFn (signatureTel (args.holeNames names) ps ret eff)) Eff.empty a ε,
              decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false args.labels args.positions),
              decide (NamesWF (args.holeNames names) ps), !lambdaIndependent ps ret eff,
              annotation q C Γ path (.dependentFn (signatureTel (args.holeNames names) ps ret eff)), annotation q C Γhole path ret,
              checkFixedAt q rows [] C (hideConts Γ) Φ none (child path 0) args as ef ga,
              covers q eff (ef.shiftV m 0),
              hintedvalsTel q C Γ (m+n) Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + (m+n))) ++ recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
                (Tel.shiftV (m+n) 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (ret.shiftV n 0), covers q (eff.shiftV n 0) e']
          | none => false
        | _, _ => false
      | .E_PartialCallDep => match e, children with
        | .partialCall f names args ret eff, [gf, ga] =>
          let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length+1; let t := h.tel 0
          let ef := h.eff 0; let r' := h.ty 0; let e' := h.eff 1
          let Γhole := (hideConts Γ).extendMany ps
          let Γ' := bindParams Γhole ((Ty.dependentFn t :: as).map (Ty.shiftV m 0)); let Φ' := liftMany n (liftMany m Φ)
          Draft.all [(directCallee f).isNone, !ps.isEmpty,
            resultEq q (.dependentFn (signatureTel (args.holeNames names) ps ret eff)) Eff.empty a ε,
            checkExprAt q rows [] C (hideConts Γ) Φ none .other (child path 0) f (.dependentFn t) ef gf,
            decide (CallOk t.names (telBinders t) false args.labels args.positions), decide (NamesWF (args.holeNames names) ps),
            !lambdaIndependent ps ret eff, annotation q C Γ path (.dependentFn (signatureTel (args.holeNames names) ps ret eff)),
            annotation q C Γhole path ret, checkFixedAt q rows [] C (hideConts Γ) Φ none (child path 1) args as ef ga,
            covers q eff (ef.shiftV m 0),
            hintedvalsTel q C Γ (m+n) Γ' Φ' path (recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
              (Tel.shiftV (m+n) 0 t) r' e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r' (ret.shiftV n 0), covers q (eff.shiftV n 0) e']
        | _, _ => false
      | .E_PartialCon => match e, children with
        | .partialCon c ts args, [ga] => match q.D.cons c with
          | some cd =>
            let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length
            let outer := outerParams ps 0
            let r := h.ty 0; let ec := h.eff 0; let Γ' := bindParams (bindParams (hideConts Γ) outer) (as.map (Ty.shiftV m 0))
            let Φ' := liftMany n (liftMany m Φ); let names := args.holeNames (positionalNames args.positions.length)
            Draft.all [decide (ts.length = cd.ntys), !ps.isEmpty, decide (args.ConstructorOk cd.args.length),
              resultEq q (.fn names outer r ec) Eff.empty a ε, decide (NamesWF names ps), paramsIndependent ps 0,
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), annotation q C Γ path (.data cd.data ts),
              annotation q C Γ path (.fn names outer r ec),
              Draft.afterJoins (checkFixedAt q rows [] C (hideConts Γ) Φ (some r) (child path 0) args as ec ga)
                (Draft.all [hintedvalsTys q C Γ (m+n) Γ' Φ' path (args.argVals n)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs (m+n) ts) [])) h 0,
              CertificateScan.subtype q Γ' Φ' h 0 (.data cd.data (shiftTs (m+n) ts)) (r.shiftV (m+n) 0)])]
          | none => false
        | _, _ => false
      | .E_Binary => match e, children with
        | .binary o t lhs rhs, [gl, gr] =>
          match q.opPrim (.binary o) t with
          | some (b, ts) => match head q rows C Γ path (.primName b ts [] []) h 0 with
            | some (sg, ds) =>
              match h.operatorTypes [t,t] with
              | [l,u] =>
                let Γ' := bindParams Γ [l,u]; let Φ' := liftMany 2 Φ
                Draft.all [(if h.typeLists.isEmpty then true else (annotation q C Γ path l AND annotation q C Γ path u)), (Operator.binary o).allowed t, CheckArguments.tysEq q.formation.atoms ts ((Operator.binary o).typeArgs t), ds.isEmpty,
                  Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs l ε gl,
                  checkExprAt q rows Δ C Γ Φ R .other (child path 1) rhs u ε gr])
                    (Draft.all [hintedvalsTel q C Γ 2 Γ' Φ' path [.var 1, .var 0] (Tel.shiftV 2 0 sg) (h.ty 0) (h.eff 0) h 0,
                  CertificateScan.subtype q Γ' Φ' h 0 (h.ty 0) (a.shiftV 2 0), covers q (ε.shiftV 2 0) (h.eff 0), annotation q C Γ path a])]
              | _ => false
            | none => false
          | none => false
        | _, _ => false
      | .E_Neg => match e, children with
        | .neg t e, [ge] => match q.opPrim .neg t with
          | some (b, ts) => match head q rows C Γ path (.primName b ts [] []) h 0 with
            | some (sg, ds) =>
              match h.operatorTypes [t] with
              | [l] =>
                let Γ' := bindParams Γ [l]; let Φ' := liftMany 1 Φ
                Draft.all [(if h.typeLists.isEmpty then true else annotation q C Γ path l), Operator.neg.allowed t, ts.isEmpty, ds.isEmpty,
                  Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e l ε ge)
                    (Draft.all [hintedvalsTel q C Γ 1 Γ' Φ' path [.var 0] (Tel.shiftV 1 0 sg) (h.ty 0) (h.eff 0) h 0,
                  CertificateScan.subtype q Γ' Φ' h 0 (h.ty 0) (a.shiftV 1 0), covers q (ε.shiftV 1 0) (h.eff 0), annotation q C Γ path t, annotation q C Γ path a])]
              | _ => false
            | none => false
          | none => false
        | _, _ => false
      | .E_Not => match e, children with
        | .not e, [ge] =>
          let t := h.ty 0
          Draft.all [rawTyEq q.formation.atoms (.base .boolean) a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean)]
        | _, _ => false
      | .E_And => match e, children with
        | .and lhs rhs, [gl, gr] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.all [rawTyEq q.formation.atoms (.base .boolean) a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs (.base .boolean) ε gr)]
        -- 結果の型 a を右辺と偽の枝の false の型として検査する（条件の位置の篩付きの and）。
        | .and lhs rhs, [gl, gr, gf] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl)
            (Draft.all [decide (Ordinary t), CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs a ε gr),
            checkExprAt q rows Δ C Γ Φ R p (child path 2) (.literal (.boolean false)) a ε gf,
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])
        | _, _ => false
      | .E_Or => match e, children with
        | .or lhs rhs, [gl, gr] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.all [rawTyEq q.formation.atoms (.base .boolean) a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs (.base .boolean) ε gr)]
        -- 結果の型 a を右辺と真の枝の true の型として検査する（条件の位置の篩付きの or）。
        | .or lhs rhs, [gl, gr, gt] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl)
            (Draft.all [decide (Ordinary t), CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs a ε gr),
            checkExprAt q rows Δ C Γ Φ R p (child path 2) (.literal (.boolean true)) a ε gt,
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])
        | _, _ => false
      | .E_List => match e, children with
        | .list t es, [ges] =>
          let as := h.tys 0; let k := as.length
          Draft.all [rawTyEq q.formation.atoms (.list t) a, annotation q C Γ path t,
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) es as ε ges)
              (Draft.all [hintedvalsTys q C Γ k (bindParams Γ as) (liftMany k Φ) path (boundVars k) (List.replicate k (t.shiftV k 0)) h 0])]
        | _, _ => false
      | .E_ListRefined => match e, children with
        | .list t es, [ges] =>
          let as := h.tys 0; let k := as.length; let pred := h.pred 0
          Draft.all [rawTyEq q.formation.atoms (.refined (.list t) pred) a, annotation q C Γ path (.refined (.list t) pred),
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) es as ε ges)
              (Draft.all [hintedvalsTys q C Γ k (bindParams Γ as) (liftMany k Φ) path (boundVars k) (List.replicate k (t.shiftV k 0)) h 0,
            proofDraft (bindParams Γ as) (h.proof 0) q.proofSteps ((bindParams Γ as).factsWith q.reading ++ liftMany k Φ)
              ((liftRef k pred).open (.listValue (Val.toTermSlots (boundVars k))))])]
        | _, _ => false
      | .E_ListSpread => match e, children with
        | .listSpread t f before spread after, [gb, gs, ga, gu] =>
          match head q rows C Γ path f h 0 with
          | some (sg, ds) =>
            let bs := h.tys 0; let as := h.tys 1; let st := h.ty 0; let k := bs.length + (as.length + 1)
            Draft.all [rawTyEq q.formation.atoms (.list t) a, annotation q C Γ path (.list t),
              Draft.afterJoins (Draft.all [checkTypesAt q rows Δ C Γ Φ R (child path 0) before bs ε gb,
              checkExprAt q rows Δ C Γ Φ R .other (child path 1) spread st ε gs,
              checkTypesAt q rows Δ C Γ Φ R (child path 2) after as ε ga])
                (Draft.all [ClosedInterpolation.checkSpreadAt q C Γ sg ds k (bindParams Γ (bs ++ st :: as)) (liftMany k Φ)
                (Val.renameList (· + (as.length + 1)) (boundVars bs.length)) (.var as.length) (boundVars as.length)
                ((Ty.list t).shiftV k 0) (ε.shiftV k 0) path gu])]
          | none => false
        | _, _ => false
      | .E_Interpolation => match e, children with
        | .interpolation parts es fs, [ges, gu] =>
          let as := InterpPart.exprTypes parts; let k := as.length
          Draft.all [rawTyEq q.formation.atoms (.base .string) a, interpAllowed parts,
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) es as ε ges)
              (Draft.all [ClosedInterpolation.checkInterpAt q rows C Γ k (bindParams Γ as) (liftMany k Φ) parts (boundVars k) fs [] (ε.shiftV k 0) path gu])]
        | _, _ => false
      | .E_Lam => match e, children with
        | .lam names ps r ec body, [gb] =>
          Draft.all [resultEq q (lambdaTy names ps r ec) Eff.empty a ε, decide (NamesWF names ps), annotation q C Γ path (lambdaTy names ps r ec),
            checkBlockAt q rows [] C ((hideConts Γ).extendMany ps) (liftMany ps.length Φ)
              (some r) .tail (child path 0) body r ec gb]
        | _, _ => false
      | .E_If => match e, children with
        | .ite cond yes no, [gc, gy, gn] =>
          let t := h.ty 0; let fy := h.factsAt 0; let fn := h.factsAt 1
          Draft.afterCondition (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all [decide (Ordinary t),            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.afterJoins (joins q Γ Φ (h.subtypes.drop 1)) (Draft.all [
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes a ε gy),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) (h.proofsAt 1))
              (checkBlockAt q rows Δ C Γ fn R p (child path 2) no a ε gn),
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])])
        | _, _ => false
      | .E_ElseIf => match e, children with
        | .elseIf cond yes no, [gc, gy, gn] =>
          let t := h.ty 0; let fy := h.factsAt 0; let fn := h.factsAt 1
          Draft.afterCondition (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all [decide (Ordinary t),            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.afterJoins (joins q Γ Φ (h.subtypes.drop 1)) (Draft.all [
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes a ε gy),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) (h.proofsAt 1))
              (checkExprAt q rows Δ C Γ fn R p (child path 2) no a ε gn),
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])])
        | _, _ => false
      | .E_IfOnly => match e, children with
        | .ifOnly cond yes, [gc, gy] =>
          let t := h.ty 0; let fy := h.factsAt 0
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc)
            (Draft.all [rawTyEq q.formation.atoms (.base .unit) a, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes (.base .unit) ε gy)])
        | _, _ => false
      | .E_IfOnlyFacts => match e, children with
        | .ifOnly cond yes, [gc, gy] =>
          let t := h.ty 0; let fy := h.factsAt 0; let fn := h.factsAt 1; let u := h.pred 0
          let b := Ty.refined (.base .unit) (u.shiftV 1 0)
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc)
            (Draft.all [rawTyEq q.formation.atoms b a, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes b ε gy),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) (h.proofsAt 1))
              (CertificateScan.factsEntailed Γ q.proofSteps (Γ.factsWith q.reading ++ fn) [u] (h.proofsAt 2)), annotation q C Γ path b])
        | _, _ => false
      | .E_Match => match e, children with
        | .matchE b e arms, [ge, ga] =>
          let t := h.ty 0
          Draft.all [(match arms with | .nil => false | .cons .. => true), decide (Ordinary t), rawTyEq q.formation.atoms b a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge,
            checkArmsAt q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
              (child path 1) arms (t.shiftV 1 0) (b.shiftV 1 0) (ε.shiftV 1 0) ga,
            exhaustive q q.D.view t arms.unguardedPatterns, annotation q C Γ path t, annotation q C Γ path b]
        | _, _ => false
      | .E_ReturnTail => match e, children with
        | .returnE _ e, [ge] => match R, p with
          | some r, .tail => rawTyEq q.formation.atoms r a AND checkExprAt q rows Δ C Γ Φ (some r) .tail (child path 0) e r ε ge
          | _, _ => false
        | _, _ => false
      | .E_ReturnOther => match e, children with
        | .returnE t e, [ge] => match R, p with
          | some r, .other => Draft.all [rawTyEq q.formation.atoms t a, annotation q C Γ path t, decide (Ordinary r),
              checkExprAt q rows Δ C Γ Φ (some r) .other (child path 0) e r ε ge]
          | _, _ => false
        | _, _ => false
      | .E_TryResult => match e, children with
        | .tryResult [u, error] ok err e, [ge] =>
          match resultParts q C Γ path ok err a error, q.D.cons err, R with
          | some (d, _, e1), some cd, some ret =>
            Draft.all [decide (cd.ntys = 2), CheckArguments.tysEq q.formation.atoms cd.args [.tvar 1], decide (Ordinary e1), normTyEq q.formation.atoms e1 error,
              rawTyEq q.formation.atoms ret (.data d [u, error]),
              CheckFormation.argsKinded q.formation q.D.core C [u, error] [.value, .value], annotation q C Γ path (.data d [u, error]),
              checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.data d [a, error]) ε ge]
          | _, _, _ => false
        | _, _ => false
      | .E_TryOption => match e, children with
        | .tryOption [u] someCon noneCon e, [ge] =>
          match optionParts q C Γ path someCon noneCon a, q.D.cons noneCon, R with
          | some (d, _), some cd, some ret =>
            Draft.all [decide (cd.ntys = 1), cd.args.isEmpty, rawTyEq q.formation.atoms ret (.data d [u]),
              CheckFormation.argsKinded q.formation q.D.core C [u] [.value], annotation q C Γ path (.data d [u]),
              checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.data d [a]) ε ge]
          | _, _, _ => false
        | _, _ => false
      | .E_TryResultDie => match e, children with
        | .tryResultDie t ok err dict showMethod exit e none, [ge] =>
          let et := h.ty 0
          match resultParts q C Γ path ok err t et with
          | some (d, _, e1) =>
            let source := Ty.data d [t, et]
            match head q rows C Γ path (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty) h 0,
                head q rows C Γ path (.primName exit [t] [] []) h 1 with
            | some (ts, ds), some (tx, dx) =>
              let Γs := bindParams Γ [source, e1]; let Γx := bindParams Γ [source, e1, .base .string]
              Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty, dx.isEmpty,
                Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge)
                  (Draft.all [hintedvalsTel q C Γ 2 Γs (liftMany 2 Φ) path [.var 0] (Tel.shiftV 2 0 ts) (h.ty 1) (h.eff 0) h 0,
                CertificateScan.subtype q Γs (liftMany 2 Φ) h 0 (h.ty 1) (.base .string), covers q (ε.shiftV 2 0) (h.eff 0),
                hintedvalsTel q C Γ 3 Γx (liftMany 3 Φ) path [.const (.integer ⟨1, by decide⟩)]
                  (Tel.shiftV 3 0 tx) (h.ty 2) (h.eff 1) h 1,
                CertificateScan.subtype q Γx (liftMany 3 Φ) h 1 (h.ty 2) (t.shiftV 3 0), covers q (ε.shiftV 3 0) (h.eff 1)])]
            | _, _ => false
          | none => false
        | _, _ => false
      | .E_TryResultDieMessage => match e, children with
        | .tryResultDie t ok err dict showMethod exit e (some m), [ge, gm] =>
          let et := h.ty 0
          match resultParts q C Γ path ok err t et with
          | some (d, _, e1) =>
            let source := Ty.data d [t, et]
            match head q rows C Γ path (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty) h 0,
                head q rows C Γ path (.primName exit [t] [] []) h 1 with
            | some (ts, ds), some (tx, dx) =>
              let Γs := bindParams Γ [source, e1, .base .string]; let Γx := bindParams Γ [source, e1, .base .string, .base .string]
              Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty, dx.isEmpty,
                Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge,
                checkExprAt q rows Δ C (hideConts Γ) Φ none .other (child path 1) m (.base .string) Eff.empty gm])
                  (Draft.all [hintedvalsTel q C Γ 3 Γs (liftMany 3 Φ) path [.var 1] (Tel.shiftV 3 0 ts) (h.ty 1) (h.eff 0) h 0,
                CertificateScan.subtype q Γs (liftMany 3 Φ) h 0 (h.ty 1) (.base .string), covers q (ε.shiftV 3 0) (h.eff 0),
                hintedvalsTel q C Γ 4 Γx (liftMany 4 Φ) path [.const (.integer ⟨1, by decide⟩)]
                  (Tel.shiftV 4 0 tx) (h.ty 2) (h.eff 1) h 1,
                CertificateScan.subtype q Γx (liftMany 4 Φ) h 1 (h.ty 2) (t.shiftV 4 0), covers q (ε.shiftV 4 0) (h.eff 1)])]
            | _, _ => false
          | none => false
        | _, _ => false
      | .E_TryOptionDie => match e, children with
        | .tryOptionDie t someCon noneCon exit e none, [ge] =>
          match optionParts q C Γ path someCon noneCon t, head q rows C Γ path (.primName exit [t] [] []) h 0 with
          | some (d, _), some (tx, ds) =>
            let source := Ty.data d [t]; let Γ' := bindParams Γ [source, .base .string]
            Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty,
              Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge)
                (Draft.all [hintedvalsTel q C Γ 2 Γ' (liftMany 2 Φ) path [.const (.integer ⟨1, by decide⟩)]
                (Tel.shiftV 2 0 tx) (h.ty 1) (h.eff 0) h 0,
              CertificateScan.subtype q Γ' (liftMany 2 Φ) h 0 (h.ty 1) (t.shiftV 2 0), covers q (ε.shiftV 2 0) (h.eff 0)])]
          | _, _ => false
        | _, _ => false
      | .E_TryOptionDieMessage => match e, children with
        | .tryOptionDie t someCon noneCon exit e (some m), [ge, gm] =>
          match optionParts q C Γ path someCon noneCon t, head q rows C Γ path (.primName exit [t] [] []) h 0 with
          | some (d, _), some (tx, ds) =>
            let source := Ty.data d [t]; let Γ' := bindParams Γ [source, .base .string, .base .string]
            Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty,
              Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge,
              checkExprAt q rows Δ C (hideConts Γ) Φ none .other (child path 1) m (.base .string) Eff.empty gm])
                (Draft.all [hintedvalsTel q C Γ 3 Γ' (liftMany 3 Φ) path [.const (.integer ⟨1, by decide⟩)]
                (Tel.shiftV 3 0 tx) (h.ty 1) (h.eff 0) h 0,
              CertificateScan.subtype q Γ' (liftMany 3 Φ) h 0 (h.ty 1) (t.shiftV 3 0), covers q (ε.shiftV 3 0) (h.eff 0)])]
          | _, _ => false
        | _, _ => false
      | .E_With => match e, children with
        | .withE o e body, [ge, gb] =>
          Draft.all [q.B.isResource o,
            Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.opaque o (.fixed .top)) ε ge)
          (checkBlockAt q rows (localExtend 1 Δ) C (Γ.extend (.opaque o (.fixed .top))) (Φ.map Pred.lift)
              (R.map (Ty.shiftV 1 0)) .other (child path 1) body (a.shiftV 1 0) (ε.shiftV 1 0) gb),
            (ε.shiftV 1 0).test (.name stateEff (.fixed .top)), CheckFormation.declaredTy q.formation q.D.core C Γ path a]
        | _, _ => false
      | .E_Lazy => match e, children with
        | .lazyE body, [gb] =>
          let t := h.ty 0
          Draft.all [resultEq q (.lazy t) Eff.empty a ε,
            checkBlockAt q rows [] C (hideConts Γ) Φ none .other (child path 0) body t Eff.empty gb, annotation q C Γ path t]
        | _, _ => false
      | .E_Handle => match e, children with
        | .handleE body cs, [gb, gc] =>
          let eb := h.eff 0
          Draft.afterJoins (joins q Γ Φ h.subtypes) (Draft.all [
            checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body a eb gb,
            includes q eb (union q ε (handled q.D.core q.B cs.skeleton)),
            checkClausesAt_no_ranges q rows Δ C Γ Φ R eb (child path 1) cs a ε gc])
        | _, _ => false
      | .E_Resume => match e, children with
        | .resume k e, [ge] => match Γ[k]? with
          | some (some (.cont b t ec)) =>
            Draft.all [resultEq q t ec a ε, decide (Ordinary b), checkExprAt q rows Δ C Γ Φ R .other (child path 0) e b ec ge,
              CheckFormation.declaredTy q.formation q.D.core C Γ path t]
          | _ => false

        | _, _ => false
      | .E_Refine => match e, children with
        | e, [ge] => match e.valueOf? with
          | some v => match v.toTerm?, (h.ty 0).sort? with
            | some t, some _ => Draft.all [rawTyEq q.formation.atoms (.refined (h.ty 0) (h.pred 0)) a,
                checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε ge,
                (decide ((h.pred 0).Sorted Γ (some (h.ty 0)) ∧ (h.pred 0).WF (Γ.length + 1)) AND
                  CheckFormation.predAppsFormed? Γ (some (h.ty 0)) (h.pred 0)),
                proofDraft Γ (h.proof 0) q.proofSteps (Γ.factsWith q.reading ++ Φ) ((h.pred 0).open t),
                annotation q C Γ path (h.ty 0),
                CheckFormation.declaredPred q.formation q.D.core C Γ (some (h.ty 0)) path (h.pred 0)]
            | _, _ => false
          | none => false
        | _, _ => false
      | .E_Sub => match e, children with
        | e, [ge] => Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) ge)
            (Draft.all [CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), annotation q C Γ path a])
        | _, _ => false
      | _ => false
  termination_by structural g

  def checkTypesAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (path : List Nat) (es : Exprs) (as : List Ty) (ε : Eff) (g : Guide) : Draft :=
    match es, as, g with
    | .nil, [], .node .Types_nil _ [] => true
    | .cons e es, a :: as, .node .Types_cons _ [ge, gs] =>
      checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge AND checkTypesAt q rows Δ C Γ Φ R (child path 1) es as ε gs
    | _, _, _ => false
  termination_by structural g

  def checkEachAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (path : List Nat) (es : Exprs) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    match es, g with
    | .nil, .node .Each_nil _ [] => true
    | .cons e es, .node .Each_cons _ [ge, gs] =>
      checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge AND checkEachAt q rows Δ C Γ Φ R (child path 1) es a ε gs
    | _, _ => false
  termination_by structural g

  def checkFixedAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (path : List Nat) (args : HoleArgs) (as : List Ty) (ε : Eff) (g : Guide) : Draft :=
    match args, as, g with
    | .nil, [], .node .Fixed_nil _ [] => true
    | .expr _ _ e rest, a :: as, .node .Fixed_expr _ [ge, gr] =>
      checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge AND checkFixedAt q rows Δ C Γ Φ R (child path 1) rest as ε gr
    | .hole _ _ _ rest, as, .node .Fixed_hole _ [gr] => checkFixedAt q rows Δ C Γ Φ R (child path 0) rest as ε gr
    | _, _, _ => false
  termination_by structural g

  def checkArmsAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (p : Position) (path : List Nat) (arms : Arms) (a b : Ty) (ε : Eff) (g : Guide) : Draft :=
    match arms, g with
    | .nil, .node .Arms_nil _ [] => true
    | .cons alts none body rest, .node .Arms_plain h [gb, gr] =>
      match CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
      | some δ =>
        let obs := CheckPatterns.scrutObservation Γ; let links := h.fieldLinks 0
        let matched := pathFacts obs (matchedTests (Alternative.toCoreList alts))
        let excluded := pathFacts obs (excludedTests (Alternative.toCoreList alts))
        let fields := fieldFacts δ.length obs links
        Draft.all [decide (Alternative.Valid alts), CheckPatterns.linksValid (Alternative.toCoreList alts) δ.length links,
          CheckPatterns.factsWF q.formation q.D.core C (bindParams Γ δ) path fields,
          CheckPatterns.factsWF q.formation q.D.core C Γ path
            (pathFacts obs (matchedTests (Alternative.toCoreList alts) ++ excludedTests (Alternative.toCoreList alts))),
          checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (fields ++ liftMany δ.length (matched ++ Φ))
            (R.map (Ty.shiftV δ.length 0)) p (child path 0) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb,
          checkArmsAt q rows Δ C Γ (excluded ++ Φ) R p (child path 1) rest a b ε gr]
      | none => false
    | .cons alts (some guard) body rest, .node .Arms_guarded h [gg, gb, gr] =>
      match CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
      | some δ =>
        let obs := CheckPatterns.scrutObservation Γ; let links := h.fieldLinks 0; let pred := h.pred 0
        let matched := pathFacts obs (matchedTests (Alternative.toCoreList alts))
        let fields := fieldFacts δ.length obs links
        let Φ' := fields ++ liftMany δ.length (matched ++ Φ)
        Draft.all [decide (Alternative.Valid alts), CheckPatterns.linksValid (Alternative.toCoreList alts) δ.length links,
          CheckPatterns.factsWF q.formation q.D.core C (bindParams Γ δ) path fields,
          CheckPatterns.factsWF q.formation q.D.core C Γ path
            (pathFacts obs (matchedTests (Alternative.toCoreList alts) ++ excludedTests (Alternative.toCoreList alts))),
          annotation q C (hideConts (bindParams Γ δ)) path (.refined (.base .boolean) pred),
          checkExprAt q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φ' none .other
            (child path 0) guard (.refined (.base .boolean) pred) Eff.empty gg,
          checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (pred.open (.boolean true) :: Φ')
            (R.map (Ty.shiftV δ.length 0)) p (child path 1) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb,
          checkArmsAt q rows Δ C Γ Φ R p (child path 2) rest a b ε gr]
      | none => false
    | _, _ => false
  termination_by structural g

  def checkClausesAt_no_ranges (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (εbody : Eff) (path : List Nat) (cs : Clauses) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    match cs, g with
    | .nil, .node .Clauses_nil _ [] => true
    | .cons o n ntys body rest ndicts 0, .node .Clauses_cons h [gb, gr] =>
      match CheckHandler.clauseSig q.formation q.D.core q.B εbody o (h.range 0) with
      | some sg => CheckHandler.clauseAllowed q.B o AND Draft.all [decide (NamesWF sg.names sg.params ∧ ndicts + n = sg.params.length ∧ ntys = sg.tparams.length),
          CheckHandler.sigWF q.formation sg,
          checkBlockAt q rows [] (sg.tparams ++ C) (sg.context Γ a ε) (liftMany (sg.params.length + 1) Φ)
            (R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length + 1) 0)) .other
            (child path 0) body ((shiftTypes sg.tparams.length 0 a).shiftV (sg.params.length + 1) 0)
            ((shiftRowsTypes sg.tparams.length 0 ε).shiftV (sg.params.length + 1) 0) gb,
          checkClausesAt_no_ranges q rows Δ C Γ Φ R εbody (child path 1) rest a ε gr]
      | none => false
    | _, _ => false
  termination_by structural g

  def checkBlockAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (p : Position) (path : List Nat) (body : Block) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    resultGuard q rows a ε AND match body, g with
    | .builderBind kind rest, .node .B_BuilderBind _ [gr] => Draft.all [annotation q C Γ path kind.contents,
        CheckFormation.argsKinded q.formation q.D.core C [kind.contents] [.value],
        checkBlockAt q rows (LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ) C Γ.extendNone
          (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p (child path 0) rest (a.shiftV 1 0) (ε.shiftV 1 0) gr,
        CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .empty, .node .B_Empty _ [] => resultEq q (.base .unit) Eff.empty a ε
    | .last e, .node .B_Last _ [ge] => checkExprAt q rows Δ C Γ Φ R p (child path 0) e a ε ge
    | .lastBind _ t e, .node .B_LastBind _ [ge] => rawTyEq q.formation.atoms (.base .unit) a AND
        checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge
    | .lastDiscard e, .node .B_LastDiscard h [ge] => rawTyEq q.formation.atoms (.base .unit) a AND
        checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (h.ty 0) ε ge
    | .bind _ t e rest, .node .B_Bind _ [ge, gr] => Draft.all [Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge)
          (checkBlockAt q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
          (child path 1) rest (a.shiftV 1 0) (ε.shiftV 1 0) gr), CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .discard e rest, .node .B_Discard h [ge, gr] => Draft.all [Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (h.ty 0) ε ge)
          (checkBlockAt q rows Δ C Γ Φ R p (child path 1) rest a ε gr), CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .seq e rest, .node .B_Seq _ [ge, gr] => Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.base .unit) ε ge,
        decide (¬ e.Exits), checkBlockAt q rows Δ C Γ Φ R p (child path 1) rest a ε gr,
        CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .seq e rest, .node .B_SeqFacts h [ge, gr] => Draft.all [Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.refined (.base .unit) ((h.pred 0).shiftV 1 0)) ε ge)
          (checkBlockAt q rows Δ C Γ (Φ ++ [h.pred 0]) R p (child path 1) rest a ε gr),
        decide (¬ e.Exits),
        CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .lastPat _ pat t e, .node .B_LastPat _ [ge] =>
      match CheckPatterns.surfacePatTy q.formation q.D pat t with
      | some _ => Draft.all [rawTyEq q.formation.atoms (.base .unit) a, decide (pat.Nontrivial ∧ pat.Valid ∧ Ordinary t),
          exhaustive q q.D.view t [pat.toCore], annotation q C Γ path t,
          checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge]
      | none => false
    | .bindPat _ pat t e rest, .node .B_BindPat _ [ge, gr] =>
      match CheckPatterns.surfacePatTy q.formation q.D pat t with
      | some δ => Draft.all [decide (pat.Nontrivial ∧ pat.Valid ∧ Ordinary t), exhaustive q q.D.view t [pat.toCore], annotation q C Γ path t,
          Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge)
          (checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ) (R.map (Ty.shiftV δ.length 0)) p
            (child path 1) rest (a.shiftV δ.length 0) (ε.shiftV δ.length 0) gr), annotation q C Γ path a]
      | none => false
    | body, .node .B_Sub h [gb] => Draft.afterJoins (checkBlockAt q rows Δ C Γ Φ R p path body (h.ty 0) (h.eff 0) gb)
        (Draft.all [CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), annotation q C Γ path a])
    | _, _ => false
  termination_by structural g
end

end Closed

namespace Opened
open Check CheckArguments CheckOpenArguments

mutual
  def arg (q : CheckFormation.Input) (D : Declarations) (builtinSource : BuiltinSource) (sat : SatDec)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
      Val → Ty → ArgGuide → Draft
    | .var j, a, .var => match Γ[j]? with
      | some (some b) => rawTyEq q.atoms b a AND decide (Ordinary b)
      | _ => false
    | v, a, .dictionary d b g => valueEq q.atoms v (d.toVal.rename (· + k)) AND
        (rawTyEq q.atoms (b.shiftV k 0) a AND dict q D builtinSource sat C Γ0 path d b g)
    | .const c, a, .const => rawTyEq q.atoms c.type a AND constOK builtinSource.builtins c
    | .con c ts [], a, .con => match D.cons c with
      | some cd => rawTyEq q.atoms (.data cd.data ts) a AND
          (decide (ts.length = cd.ntys ∧ cd.args = []) AND
            (CheckFormation.argsKinded q D.core C ts (List.replicate cd.ntys .value) AND
              (CheckOpenFormation.annotation q q.rangeKinds D.core C Γ path (.data cd.data ts) AND
                (match D.records c with
                  | none => true
                  | some rd => rd.fields.isEmpty))))
      | none => false
    | .con c ts (w :: ws), a, .conFields record gs => match D.cons c with
      | some cd => rawTyEq q.atoms (.data cd.data ts) a AND
          (decide (ts.length = cd.ntys) AND
            (CheckFormation.argsKinded q D.core C ts (List.replicate cd.ntys .value) AND
              ((cd.args.all (CheckFormation.wfTy q 0 cd.ntys 0) AND
                  cd.args.all (OpenRangeFormationCheck.ty q.atoms 0)) AND
                (CheckOpenFormation.annotation q q.rangeKinds D.core C Γ path (.data cd.data ts) AND
                  (fields q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) (w :: ws)
                      (cd.args.map (CheckFormation.substTy q ts [])) gs AND
                    (match D.records c, record with
                      | none, _ => true
                      | some rd, some proof => proofDraft Γ proof limit (Γ.factsWith q.reading ++ Φ)
                          ((rd.refinement c).open (.dataValue c (Val.toTermSlots (w :: ws))))
                      | some _, none => false))))))
      | none => false
    | .list vs, .list a, .list gs => CheckOpenFormation.annotation q q.rangeKinds D.core C Γ path a AND
        elems q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [0]) vs a gs
    | v, a, .refine b p sort proof g => match v.toTerm? with
      | none => false
      | some t => rawTyEq q.atoms (.refined b p) a AND
          (arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [0]) v b g AND
            (decide (b.HasSort sort) AND
              ((decide (p.Sorted Γ (some b)) AND CheckFormation.predAppsFormed? Γ (some b) p) AND
                (decide (p.WF (Γ.length + 1)) AND
                  (proofDraft Γ proof limit (Γ.factsWith q.reading ++ Φ) (p.open t) AND
                    (CheckOpenFormation.annotation q q.rangeKinds D.core C Γ (path ++ [1]) b AND
                      CheckFormation.declaredPred q D.core C Γ (some b) (path ++ [2]) p))))))
    | _, _, _ => false
  def elems (q : CheckFormation.Input) (D : Declarations) (builtinSource : BuiltinSource) (sat : SatDec)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
      List Val → Ty → List ElemGuide → Draft
    | [], _, [] => true
    | v :: vs, a, .mk b g c :: gs => arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [0]) v b g AND
        (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND elems q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) vs a gs)
    | _, _, _ => false
  def fields (q : CheckFormation.Input) (D : Declarations) (builtinSource : BuiltinSource) (sat : SatDec)
      (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
      List Val → List Ty → List ElemGuide → Draft
    | [], [], [] => true
    | v :: vs, a :: as, .mk b g c :: gs => CheckOpenFormation.annotation q q.rangeKinds D.core C Γ (path ++ [3]) a AND
        (arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [0]) v b g AND
          (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND fields q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) vs as gs))
    | _, _, _ => false
end

def valsTys (q : CheckFormation.Input) (D : Declarations) (builtinSource : BuiltinSource) (sat : SatDec)
    (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
    List Val → List Ty → List ElemGuide → Draft
  | [], [], [] => true
  | v :: vs, a :: as, .mk b g c :: gs => CheckOpenFormation.annotation q q.rangeKinds D.core C Γ (path ++ [0]) a AND
      (arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) v b g AND
        (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND
          valsTys q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [2]) vs as gs))
  | _, _, _ => false

def valsTel (q : CheckFormation.Input) (D : Declarations) (builtinSource : BuiltinSource) (sat : SatDec)
    (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) (limit : Nat) (path : List Nat) :
    List Val → Tel → Ty → Eff → List ElemGuide → Draft
  | [], .done a e, r, f, [] => rawTyEq q.atoms a r AND
      (rawEffEq q.atoms e f AND CheckOpenFormation.annotation q q.rangeKinds D.core C Γ path (.dependentFn (.done a e)))
  | v :: vs, .param _ a rest, r, e, .mk b g c :: gs =>
      CheckOpenFormation.annotation q q.rangeKinds D.core C Γ (path ++ [0]) a AND
        (arg q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [1]) v b g AND
          (subtypeDraftAs (r := q.reading) q.atoms D.core Γ Φ limit b a c AND
            valsTel q D builtinSource sat C Γ0 k Γ Φ limit (path ++ [2]) vs
              (CheckFormation.bindValueTel q v rest) r e gs))
  | _, _, _, _, _ => false

end Opened

namespace OpenedInterpolation
open Check CheckArguments

def checkSpreadAt (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (t : Tel) (ds : List DictEv)
    (k : Nat) (Γ : Ctx) (Φ : List Pred) (before : List Val) (spread : Val) (after : List Val)
    (result : Ty) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .Spread_only h [] => match before, after with
    | [], [] => Draft.all [
        Opened.elems q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path [spread] result (h.args 0),
        CheckOpen.annotation q C Γ path result]
    | _, _ => false
  | .node .Spread_front h [] => match before, after with
    | [], x :: xs => Draft.all [
        Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + k)) ++ [spread, .list (x :: xs)])
          (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps (h.ty 0) result (h.le 0),
        effCovers q.formation.atoms e (h.eff 0),
        CheckOpen.annotation q C Γ path result]
    | _, _ => false
  | .node .Spread_back h [] => match before, after with
    | y :: ys, [] => Draft.all [
        Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), spread])
          (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps (h.ty 0) result (h.le 0),
        effCovers q.formation.atoms e (h.eff 0),
        CheckOpen.annotation q C Γ path result]
    | _, _ => false
  | .node .Spread_middle h [] => match before, after with
    | y :: ys, x :: xs => Draft.after (Draft.all [
        Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), spread])
          (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        decide (Ordinary (h.ty 0)),
        CheckOpen.annotation q C Γ path (h.ty 0),
        effCovers q.formation.atoms e (h.eff 0)]) (Draft.all [
        Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) q.proofSteps path
          (ds.map (fun d => d.toVal.rename (· + (k + 1))) ++
            [.var 0, .list (Val.renameList (· + 1) (x :: xs))])
          (Tel.shiftV (k + 1) 0 t) (h.ty 1) (h.eff 1) (h.args 1),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core (Γ.extend (h.ty 0)) (Φ.map Pred.lift) q.proofSteps
          (h.ty 1) (result.shiftV 1 0) (h.le 0),
        effCovers q.formation.atoms (Eff.shiftV 1 0 e) (h.eff 1),
        CheckOpen.annotation q C Γ path result])
    | _, _ => false
  | _ => false

/-- 中間の結果を一つずつ束縛して文字列を連結する。 -/
def checkJoinAt (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (t : Tel) (k : Nat) (Γ : Ctx) (Φ : List Pred)
    (depth : Nat) (left : Val) (rights : List Val) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .Join_last h [] => match rights with
    | [right] => Draft.all [
        Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
          [left, right.rename (· + depth)] (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        subtypeDraftAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps (h.ty 0) (.base .string) (h.le 0),
        effCovers q.formation.atoms e (h.eff 0)]
    | _ => false
  | .node .Join_step h [g] => match rights with
    | right :: x :: xs => Draft.all [
        Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
          [left, right.rename (· + depth)] (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
        decide (Ordinary (h.ty 0)),
        CheckOpen.annotation q C Γ path (h.ty 0),
        effCovers q.formation.atoms e (h.eff 0),
        checkJoinAt q C Γ0 t (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) (depth + 1) (.var 0)
          (x :: xs) (Eff.shiftV 1 0 e) (child path 0) g]
    | _ => false
  | _ => false
termination_by structural guide => guide

/-- 空・一部分・二部分以上の連結を、同じ規則の案内で照合する。 -/
def checkJoinPartsAt (q : Check.Input) (caller : List Bool) (C : TypeCtx) (Γ0 : Ctx)
    (k : Nat) (Γ : Ctx) (Φ : List Pred) (values : List Val) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .JoinParts_empty _ [] => match values with | [] => true | _ => false
  | .node .JoinParts_single h [] => match values with
    | [v] => Opened.elems q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path [v] (.base .string) (h.args 0)
    | _ => false
  | .node .JoinParts_many h [g] => match values with
    | v :: x :: xs => match q.opPrim (.binary .add) (.base .string) with
      | some (b, []) => match CheckOpenArguments.head q.formation q.D q.builtinSource q.satDec q.admitsDec q.admitsRDec caller C Γ0 path
          (.primName b [] [] []) (h.head 0) with
        | some (t, []) => checkJoinAt q C Γ0 t k Γ Φ 0 v (x :: xs) e (child path 0) g
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- 値・変換関数・部分を同じ順に消費し、変換の中間の結果だけを追加で束縛する。 -/
def checkInterpAt (q : Check.Input) (caller : List Bool) (C : TypeCtx) (Γ0 : Ctx)
    (k : Nat) (Γ : Ctx) (Φ : List Pred) (parts : List InterpPart) (values : List Val) (converters : Exprs)
    (acc : List Val) (e : Eff) (path : List Nat) : Guide → Draft
  | .node .Interp_done _ [g] => match parts with
    | [] => checkJoinPartsAt q caller C Γ0 k Γ Φ acc e (child path 0) g
    | _ => false
  | .node .Interp_text _ [g] => match parts with
    | .text text :: ps => checkInterpAt q caller C Γ0 k Γ Φ ps values converters
        (if text = "" then acc else acc ++ [.const (.string text)]) e (child path 0) g
    | _ => false
  | .node .Interp_stringExpr _ [g] => match parts, values with
    | .stringExpr :: ps, v :: vs => checkInterpAt q caller C Γ0 k Γ Φ ps vs converters (acc ++ [v]) e (child path 0) g
    | _, _ => false
  | .node .Interp_converted h [g] => match parts, values, converters with
    | .converted _ :: ps, v :: vs, .cons f fs =>
      match CheckOpenArguments.head q.formation q.D q.builtinSource q.satDec q.admitsDec q.admitsRDec caller C Γ0 path f (h.head 0) with
      | some (t, ds) => Draft.all [
          Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
            (ds.map (fun d => d.toVal.rename (· + k)) ++ [v]) (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
          decide (Ordinary (h.ty 0)),
          CheckOpen.annotation q C Γ path (h.ty 0),
          effCovers q.formation.atoms e (h.eff 0),
          checkInterpAt q caller C Γ0 (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) ps
            (Val.renameList (· + 1) vs) fs (Val.renameList (· + 1) acc ++ [.var 0])
            (Eff.shiftV 1 0 e) (child path 0) g]
      | none => false
    | _, _, _ => false
  | .node .Interp_formatted h [g] => match parts, values, converters with
    | .formatted _ spec :: ps, v :: vs, .cons f fs =>
      match CheckOpenArguments.head q.formation q.D q.builtinSource q.satDec q.admitsDec q.admitsRDec caller C Γ0 path f (h.head 0) with
      | some (t, ds) => Draft.all [
          Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path
            (ds.map (fun d => d.toVal.rename (· + k)) ++ v :: spec.arguments)
            (Tel.shiftV k 0 t) (h.ty 0) (h.eff 0) (h.args 0),
          decide (Ordinary (h.ty 0)),
          CheckOpen.annotation q C Γ path (h.ty 0),
          effCovers q.formation.atoms e (h.eff 0),
          checkInterpAt q caller C Γ0 (k + 1) (Γ.extend (h.ty 0)) (Φ.map Pred.lift) ps
            (Val.renameList (· + 1) vs) fs (Val.renameList (· + 1) acc ++ [.var 0])
            (Eff.shiftV 1 0 e) (child path 0) g]
      | none => false
    | _, _, _ => false
  | _ => false
termination_by structural guide => guide

end OpenedInterpolation

namespace Opened
open Check CheckOpenTry

def hintedvalsTys (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (vs : List Val) (as : List Ty) (h : Hints) (i : Nat) : Draft :=
  Opened.valsTys q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path vs as (h.args i)

def hintedvalsTel (q : Check.Input) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (vs : List Val) (t : Tel) (r : Ty) (e : Eff) (h : Hints) (i : Nat) : Draft :=
  Opened.valsTel q.formation q.D q.builtinSource q.satDec C Γ0 k Γ Φ q.proofSteps path vs t r e (h.args i)

mutual
  def checkExprAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (p : Position) (path : List Nat) (e : Expr) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    resultGuard q rows a ε AND match g with
    | .unknown | .failure _ => false
    | .node rule h children => match rule with
      | .E_BuilderOp => match e, children with
        | .builderOp op i args kind, [ga] =>
          match Δ[i]? with
          | some (some actual) =>
            let as := h.tys 0
            Draft.all [rawTyEq q.formation.atoms actual.contents kind.contents,
              CheckOpen.annotation q C Γ path kind.contents, CheckFormation.argsKinded q.formation q.D.core C [kind.contents] [.value],
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length (bindParams Γ as) (liftMany as.length Φ) path (boundVars as.length)
                (op.parameters (renameKind (· + as.length) kind)) h 0,
              rawTyEq q.formation.atoms (op.resultType kind) a])]
          | _ => false
        | _, _ => false
      | .E_Local => match e, children with
        | .local i, [] => match Γ[i]? with
          | some (some t) => decide (Ordinary t) AND resultEq q t Eff.empty a ε
          | _ => false
        | _, _ => false
      | .E_Const => match e, children with
        | .constE t body, [gb] =>
          resultEq q t Eff.empty a ε AND checkExprAt (q.forConstant path) rows [] C (Γ.map fun _ => none) [] R .other (child path 0) body t Eff.empty gb
        | _, _ => false
      | .E_Fun => match e, children with
        | e@(.funName _ _ _ _), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, ds) => ds.isEmpty AND resultEq q (.dependentFn t) Eff.empty a ε
          | none => false
        | _, _ => false
      | .E_Prim => match e, children with
        | e@(.primName _ _ _ _), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, ds) => ds.isEmpty AND resultEq q (.dependentFn t) Eff.empty a ε
          | none => false
        | _, _ => false
      | .E_Op => match e, children with
        | e@(.opName _ _ _), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, ds) => ds.isEmpty AND resultEq q (.dependentFn t) Eff.empty a ε
          | none => false
        | _, _ => false
      | .E_FunDicts => match e, children with
        | e@(.funDicts _ _ _ ds names ps _ _ _), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, _) =>
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let qs := outerParams ps 0
            let Γ' := bindParams (hideConts Γ) qs; let Φ' := liftMany qs.length Φ
            Draft.all [resultEq q (.fn names qs r ec) Eff.empty a ε,
              decide (NamesWF names qs), CheckOpen.annotation q C Γ path (.fn names qs r ec),
              hintedvalsTel q C (hideConts Γ) qs.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + qs.length)) ++ boundVars qs.length)
                (Tel.shiftV qs.length 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV qs.length 0), covers q (ec.shiftV qs.length 0) e',
              paramsIndependent ps 0]
          | none => false
        | _, _ => false
      | .E_MethName => match e, children with
        | e@(.methName _ _ _ _ ds names ps _ _ _), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, _) =>
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let qs := outerParams ps 0
            let Γ' := bindParams (hideConts Γ) qs; let Φ' := liftMany qs.length Φ
            Draft.all [resultEq q (.fn names qs r ec) Eff.empty a ε,
              decide (NamesWF names qs), CheckOpen.annotation q C Γ path (.fn names qs r ec),
              hintedvalsTel q C (hideConts Γ) qs.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + qs.length)) ++ boundVars qs.length)
                (Tel.shiftV qs.length 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV qs.length 0), covers q (ec.shiftV qs.length 0) e',
              paramsIndependent ps 0]
          | none => false
        | _, _ => false
      | .E_OpDicts => match e, children with
        | e@(.opDicts _ _ ds names ps _ _ _), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, _) =>
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let qs := outerParams ps 0
            let Γ' := bindParams (hideConts Γ) qs; let Φ' := liftMany qs.length Φ
            Draft.all [resultEq q (.fn names qs r ec) Eff.empty a ε,
              decide (NamesWF names qs), CheckOpen.annotation q C Γ path (.fn names qs r ec),
              hintedvalsTel q C (hideConts Γ) qs.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + qs.length)) ++ boundVars qs.length)
                (Tel.shiftV qs.length 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV qs.length 0), covers q (ec.shiftV qs.length 0) e',
              paramsIndependent ps 0]
          | none => false
        | _, _ => false
      | .E_DictValueDep => match dictValueSig e, children with
        | some (names, ps, ret, eff), [] => match CheckOpen.head q rows C Γ path e h 0 with
          | some (t, ds) =>
            let k := ps.length; let r' := h.ty 0; let e' := h.eff 0
            let Γ' := (hideConts Γ).extendMany ps; let Φ' := liftMany k Φ
            Draft.all [resultEq q (.dependentFn (signatureTel names ps ret eff)) Eff.empty a ε,
              decide (NamesWF names ps), !paramsIndependent ps 0,
              CheckOpen.annotation q C Γ path (.dependentFn (signatureTel names ps ret eff)), CheckOpen.annotation q C Γ' path ret,
              hintedvalsTel q C Γ k Γ' Φ' path (ds.map (fun d => d.toVal.rename (· + k)) ++ boundVars k)
                (Tel.shiftV k 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' ret, covers q eff e']
          | none => false
        | _, _ => false
      | .E_Raise => match e, children with
        | .raise t error, [] =>
          Draft.all [resultEq q (.fn ["error"] [error] t (singleFailure q error)) Eff.empty a ε,
            CheckOpen.annotation q C Γ path (.fn ["error"] [error] t (singleFailure q error)),
            decide (Ordinary t), decide (Ordinary error), CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds C) t .value]
        | _, _ => false
      | .E_HandleFail => match e, children with
        | .handleFail E t body clause, [gb, gc] =>
          let rest := h.eff 0; let ec := h.eff 1; let eb := h.eff 2
          Draft.all [resultEq q t (union q rest ec) a ε,
            checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body t eb gb,
            includes q eb (union q (singleFailure q E) rest), CheckAdmissible.noFailCheck q.formation.atoms rows rest,
            CheckOpen.annotation q C Γ path E, CheckOpen.annotation q C Γ path t,
            CheckOpenFormation.rowAnnotations q.formation q.formation.rangeKinds q.D.core C Γ path [ec],
            checkBlockAt q rows [] (TypeCtx.valueParam :: C) (failureContext Γ E) (liftMany 2 Φ)
              (R.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)) .other (child path 1) clause
              ((shiftTypes 1 0 t).shiftV 2 0) ((shiftRowsTypes 1 0 ec).shiftV 2 0) gc]
        | _, _ => false
      | .E_ExternalName => match e, children with
        | .externalName f ts, [] => match q.D.core.externalFunction f with
          | some d => (decide (d.tparams = []) AND OpenRangeFormationCheck.tel q.formation.atoms 0 d.parameters) AND Draft.all [resultEq q (.dependentFn (CheckFormation.instTel q.formation d.parameters ts [])) Eff.empty a ε,
              decide (ts.length = d.tparams.length), CheckFormation.argsKinded q.formation q.D.core C ts d.kinds,
              CheckArguments.satAll q.formation.atoms q.satDec C ts d.tparams,
              CheckFormation.annotations q.formation q.D.core C [] path ts,
              CheckOpenFormation.signatureInstance q.formation q.formation.rangeKinds q.D.core C Γ path d.parameters d.kinds ts []]
          | none => false
        | _, _ => false
      | .E_NullCon => match e, children with
        | .nullCon c ts, [] => match q.D.cons c with
          | some cd => Draft.all [resultEq q (.data cd.data ts) Eff.empty a ε,
              decide (ts.length = cd.ntys ∧ cd.args = []),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              CheckOpen.annotation q C Γ path (.data cd.data ts)]
          | none => false
        | _, _ => false
      | .E_ConValue => match e, children with
        | .conValue c ts names ps, [] => match q.D.cons c with
          | some cd => Draft.all [resultEq q (.fn names ps (.data cd.data ts) Eff.empty) Eff.empty a ε,
              decide (ts.length = cd.ntys ∧ names = q.D.constructorNames c cd ∧ NamesWF names ps ∧ ps ≠ []),
              CheckArguments.tysEq q.formation.atoms ps (cd.args.map (CheckFormation.substTy q.formation ts [])),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0),
              CheckOpen.annotation q C Γ path (.fn names ps (.data cd.data ts) Eff.empty),
              hintedvalsTys q C Γ ps.length (bindParams (hideConts Γ) ps) (liftMany ps.length Φ) path (boundVars ps.length)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs ps.length ts) [])) h 0]
          | none => false
        | _, _ => false
      | .E_Literal => match e, children with
        | .literal l, [] => CheckArguments.constOK q.B l.toConst AND resultEq q l.toConst.type Eff.empty a ε
        | _, _ => false
      | .E_NegInt => match e, children with
        | .negInt _, [] => resultEq q (.base .integer) Eff.empty a ε
        | _, _ => false
      | .E_NegFloat => match e, children with
        | .negFloat _, [] => resultEq q (.base .float) Eff.empty a ε
        | _, _ => false
      | .E_NegDecimal => match e, children with
        | .negDecimal n scale, [] =>
          CheckArguments.constOK q.B (.decimal (-n) scale) AND resultEq q (.base .decimal) Eff.empty a ε
        | _, _ => false
      | .E_NegInteger8 => match e, children with
        | .negInteger8 n, [] =>
          CheckArguments.constOK q.B (.integer8 (-Int.ofNat n)) AND resultEq q (.base .integer8) Eff.empty a ε
        | _, _ => false
      | .E_NegInteger16 => match e, children with
        | .negInteger16 n, [] =>
          CheckArguments.constOK q.B (.integer16 (-Int.ofNat n)) AND resultEq q (.base .integer16) Eff.empty a ε
        | _, _ => false
      | .E_NegInteger32 => match e, children with
        | .negInteger32 n, [] =>
          CheckArguments.constOK q.B (.integer32 (-Int.ofNat n)) AND resultEq q (.base .integer32) Eff.empty a ε
        | _, _ => false
      | .E_NegFloat32 => match e, children with
        | .negFloat32 _, [] => resultEq q (.base .float32) Eff.empty a ε
        | _, _ => false
      | .E_Unit => match e, children with
        | .unit, [] => resultEq q (.base .unit) Eff.empty a ε
        | _, _ => false
      | .E_Block => match e, children with
        | .block body, [gb] => checkBlockAt q rows Δ C Γ Φ R p (child path 0) body a ε gb
        | _, _ => false
      | .E_Paren => match e, children with
        | .paren e, [ge] => checkExprAt q rows Δ C Γ Φ R p (child path 0) e a ε ge
        | _, _ => false
      | .E_Record => match e, children with
        | .record c ts positions args, [ga] => match q.D.cons c with
          | some cd =>
            let as := h.tys 0
            Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), CheckOpen.annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length (bindParams Γ as) (liftMany as.length Φ) path
                (recordFields positions.length positions (boundVars as.length) (.const .unit))
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs as.length ts) [])) h 0,
              recordBuildPositionsOkB cd.args.length positions as.length])]
          | none => false
        | _, _ => false
      | .E_RecordRefined => match e, children with
        | .record c ts positions args, [ga] => match q.D.records c, q.D.cons c with
          | some rd, some cd =>
            let as := h.tys 0; let Γ' := bindParams Γ as; let Φ' := liftMany as.length Φ
            let fields := recordFields positions.length positions (boundVars as.length) (.const .unit)
            Draft.all [rawTyEq q.formation.atoms (.refined (.data cd.data ts) (rd.refinement c)) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), CheckOpen.annotation q C Γ path (.refined (.data cd.data ts) (rd.refinement c)),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length Γ' Φ' path fields (cd.args.map (CheckFormation.substTy q.formation (shiftTs as.length ts) [])) h 0,
              proofDraft Γ' (h.proof 0) q.proofSteps (Γ'.factsWith q.reading ++ Φ')
                ((liftRef as.length (rd.refinement c)).open (.dataValue c (Val.toTermSlots fields))),
              recordBuildPositionsOkB cd.args.length positions as.length])]
          | _, _ => false
        | _, _ => false
      | .E_RecordUpdate => match e, children with
        | .recordUpdate c ts n positions base args, [gb, ga] => match q.D.cons c with
          | some cd =>
            let as := h.tys 0; let source := Ty.data cd.data ts
            match CheckPatterns.altsTy q.formation q.D.core
              [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
              (source.shiftV (as.length + 1) 0) with
            | some δ =>
              let Γ' := bindParams (bindParams Γ (source :: as)) δ
              let Φ' := liftMany δ.length (liftMany (as.length + 1) Φ)
              Draft.all [rawTyEq q.formation.atoms source a,
                decide (ts.length = cd.ntys ∧ n = cd.args.length), CheckOpen.annotation q C Γ path source,
                Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) base source ε gb,
                checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                  (Draft.all [hintedvalsTys q C Γ' 0 Γ' Φ' path (recordUpdateValues c n positions (boundVars as.length))
                  (cd.args.map (CheckFormation.substTy q.formation (shiftTs (as.length + 1 + δ.length) ts) [])) h 0,
                CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
                cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), exhaustive q closedView source [recordUpdatePattern c n positions],
                recordUpdatePositionsOkB n positions as.length])]
            | none => false
          | none => false
        | _, _ => false
      | .E_RecordUpdateRefined => match e, children with
        | .recordUpdate c ts n positions base args, [gb, ga] => match q.D.records c, q.D.cons c with
          | some rd, some cd =>
            let as := h.tys 0; let source := Ty.data cd.data ts
            match CheckPatterns.altsTy q.formation q.D.core
              [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
              (source.shiftV (as.length + 1) 0) with
            | some δ =>
              let Γ' := bindParams (bindParams Γ (source :: as)) δ
              let Φ' := liftMany δ.length (liftMany (as.length + 1) Φ)
              let values := recordUpdateValues c n positions (boundVars as.length)
              Draft.all [rawTyEq q.formation.atoms (.refined source (rd.refinement c)) a,
                decide (ts.length = cd.ntys ∧ n = cd.args.length),
                CheckOpen.annotation q C Γ path (.refined source (rd.refinement c)),
                Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) base source ε gb,
                checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                  (Draft.all [hintedvalsTys q C Γ' 0 Γ' Φ' path values
                  (cd.args.map (CheckFormation.substTy q.formation (shiftTs (as.length + 1 + δ.length) ts) [])) h 0,
                CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
                cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), exhaustive q closedView source [recordUpdatePattern c n positions],
                proofDraft Γ' (h.proof 0) q.proofSteps (Γ'.factsWith q.reading ++ Φ')
                  ((liftRef (as.length + 1 + δ.length) (rd.refinement c)).open (.dataValue c (Val.toTermSlots values))),
                recordUpdatePositionsOkB n positions as.length])]
            | none => false
          | _, _ => false
        | _, _ => false
      | .E_ConCall => match e, children with
        | .conCall c ts args, [ga] => match q.D.cons c with
          | some cd =>
            let as := h.tys 0
            Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), CheckOpen.annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args as ε ga)
                (Draft.all [hintedvalsTys q C Γ as.length (bindParams Γ as) (liftMany as.length Φ) path (boundVars as.length)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs as.length ts) [])) h 0])]
          | none => false
        | _, _ => false
      | .E_CallDirect => match e, children with
        | .call f labels positions args, [ga] => match CheckOpen.head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let as := h.tys 0; let r := h.ty 0; let e' := h.eff 0
            let Γ' := bindParams Γ as; let Φ' := liftMany as.length Φ
            (callValues? f args).isNone AND decide (args.length = positions.length) AND Draft.all [decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false labels positions),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated as ε ga)
                (Draft.all [hintedvalsTel q C Γ as.length Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + as.length)) ++ recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit))
                (Tel.shiftV as.length 0 t) r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV as.length 0), covers q (ε.shiftV as.length 0) e', CheckOpen.annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_CallDirectValues => match e, children with
        | .call f labels positions args, [] => match CheckOpen.head q rows C Γ path f h 0, callValues? f args with
          | some (t, ds), some vs =>
            Draft.all [decide (vs.length = positions.length), decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false labels positions),
              hintedvalsTel q C Γ 0 Γ Φ path
                (DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit)) t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), CheckOpen.annotation q C Γ path a]
          | _, _ => false
        | _, _ => false
      | .E_CallExternal => match e, children with
        | .call (.externalName f ts) labels positions args, [ga] =>
          match CheckOpen.head q rows C Γ path (.externalName f ts) h 0 with
          | some (t, ds) =>
            let as := h.tys 0; let r := h.ty 0; let e' := h.eff 0
            let Γ' := bindParams Γ as; let Φ' := liftMany as.length Φ
            (callValues? (.externalName f ts) args).isNone AND decide (args.length = positions.length) AND Draft.all [ds.isEmpty, decide (CallOk t.names (telBinders t) false labels positions),
              Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) args.evaluated as ε ga)
                (Draft.all [hintedvalsTel q C Γ as.length Γ' Φ' path (recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit)) t r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV as.length 0), covers q (ε.shiftV as.length 0) e', CheckOpen.annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_CallExternalValues => match e, children with
        | .call (.externalName f ts) labels positions args, [] =>
          match CheckOpen.head q rows C Γ path (.externalName f ts) h 0, callValues? (.externalName f ts) args with
          | some (t, ds), some vs =>
            Draft.all [ds.isEmpty, decide (vs.length = positions.length), decide (CallOk t.names (telBinders t) false labels positions),
              hintedvalsTel q C Γ 0 Γ Φ path
                (recordFields positions.length positions vs (.const .unit)) t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), CheckOpen.annotation q C Γ path a]
          | _, _ => false
        | _, _ => false
      | .E_Call => match e, children with
        | .call f labels positions args, [gf, ga] =>
          let as := h.tys 0; let t := h.tel 0; let r := h.ty 0; let e' := h.eff 0
          let Γ' := bindParams Γ (.dependentFn t :: as); let Φ' := liftMany (as.length + 1) Φ
          Draft.all [(directCallee f).isNone, checkExprAt q rows Δ C Γ Φ R .other (child path 0) f (.dependentFn t) ε gf,
            decide (CallOk t.names (telBinders t) false labels positions),
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga)
              (Draft.all [hintedvalsTel q C Γ (as.length + 1) Γ' Φ' path (recordFields as.length positions (boundVars as.length) (.const .unit))
              (Tel.shiftV (as.length + 1) 0 t) r e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV (as.length + 1) 0), covers q (ε.shiftV (as.length + 1) 0) e', CheckOpen.annotation q C Γ path a])]
        | _, _ => false
      | .E_PipeConCall => match e, children with
        | .pipe lhs (.conCall c ts args), [gl, ga] => match q.D.cons c with
          | some cd =>
            let tl := h.ty 0; let as := h.tys 0; let k := as.length + 1
            Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), CheckOpen.annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
              checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                (Draft.all [hintedvalsTys q C Γ k (bindParams Γ (tl :: as)) (liftMany k Φ) path (.var as.length :: boundVars as.length)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs k ts) [])) h 0])]
          | none => false
        | _, _ => false
      | .E_PipeConValue => match e, children with
        | .pipe lhs (.conValue c ts _ _), [gl] => match q.D.cons c with
          | some cd => Draft.all [rawTyEq q.formation.atoms (.data cd.data ts) a, decide (ts.length = cd.ntys),
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), CheckOpen.annotation q C Γ path (.data cd.data ts),
              Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs (h.ty 0) ε gl)
                (Draft.all [hintedvalsTys q C Γ 1 (bindParams Γ [h.ty 0]) (liftMany 1 Φ) path [.var 0]
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs 1 ts) [])) h 0])]
          | none => false
        | _, _ => false
      | .E_PipeCallDirect => match e, children with
        | .pipe lhs (.call f labels positions args), [gl, ga] => match CheckOpen.head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let tl := h.ty 0; let as := h.tys 0; let r := h.ty 1; let e' := h.eff 0; let k := as.length + 1
            let Γ' := bindParams Γ (tl :: as); let Φ' := liftMany k Φ
            Draft.all [decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) true labels positions),
              Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
              checkTypesAt q rows Δ C Γ Φ R (child path 1) args as ε ga])
                (Draft.all [hintedvalsTel q C Γ k Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + k)) ++ recordFields k (0 :: positions) (.var as.length :: boundVars as.length) (.const .unit))
                (Tel.shiftV k 0 t) r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV k 0), covers q (ε.shiftV k 0) e', CheckOpen.annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_PipeCall => match e, children with
        | .pipe lhs (.call f labels positions args), [gl, gf, ga] =>
          let tl := h.ty 0; let as := h.tys 0; let t := h.tel 0; let r := h.ty 1; let e' := h.eff 0; let k := as.length + 2
          let Γ' := bindParams Γ (tl :: .dependentFn t :: as); let Φ' := liftMany k Φ
          Draft.all [(directCallee f).isNone, checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
            checkExprAt q rows Δ C Γ Φ R .other (child path 1) f (.dependentFn t) ε gf,
            decide (CallOk t.names (telBinders t) true labels positions),
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 2) args as ε ga)
              (Draft.all [hintedvalsTel q C Γ k Γ' Φ' path
              (recordFields (as.length + 1) (0 :: positions) (.var (as.length + 1) :: boundVars as.length) (.const .unit))
              (Tel.shiftV k 0 t) r e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV k 0), covers q (ε.shiftV k 0) e', CheckOpen.annotation q C Γ path a])]
        | _, _ => false
      | .E_PipeApplyDirect => match e, children with
        | .pipe lhs rhs, [gl] => match CheckOpen.head q rows C Γ path rhs h 0 with
          | some (t, ds) =>
            let tl := h.ty 0; let r := h.ty 1; let e' := h.eff 0; let Γ' := bindParams Γ [tl]; let Φ' := liftMany 1 Φ
            Draft.all [decide rhs.PipeValue, Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl)
                (Draft.all [hintedvalsTel q C Γ 1 Γ' Φ' path (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) r e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV 1 0), covers q (ε.shiftV 1 0) e', CheckOpen.annotation q C Γ path a])]
          | none => false
        | _, _ => false
      | .E_PipeApply => match e, children with
        | .pipe lhs rhs, [gl, gr] =>
          let tl := h.ty 0; let t := h.tel 0; let r := h.ty 1; let e' := h.eff 0
          let Γ' := bindParams Γ [tl, .dependentFn t]; let Φ' := liftMany 2 Φ
          Draft.all [decide rhs.PipeValue, (directCallee rhs).isNone,
            Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs tl ε gl,
            checkExprAt q rows Δ C Γ Φ R .other (child path 1) rhs (.dependentFn t) ε gr])
              (Draft.all [hintedvalsTel q C Γ 2 Γ' Φ' path [.var 1] (Tel.shiftV 2 0 t) r e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r (a.shiftV 2 0), covers q (ε.shiftV 2 0) e', CheckOpen.annotation q C Γ path a])]
        | _, _ => false
      | .E_PredicateProject => match e, children with
        | .partialCall f@(.primName _ _ _ _) [] (.expr none 0 root (.expr none 1 source .nil)) ret eff, [gs] =>
          match root.valueOf?, CheckOpen.head q rows C Γ path f h 0 with
          | some v, some (t, []) =>
            Draft.all [resultEq q ret eff a ε,
              Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) source (h.ty 1) Eff.empty gs)
                (Draft.all [hintedvalsTel q C Γ 0 Γ Φ path [v] t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) ret, covers q eff (h.eff 0),
              CheckOpen.annotation q C Γ path ret])]
          | _, _ => false
        | _, _ => false
      | .E_PredicateCall => match e, children with
        | .partialCall f@(.primName _ _ _ _) [] (.expr none 0 target .nil) ret eff, [] =>
          match target.valueOf?, CheckOpen.head q rows C Γ path f h 0 with
          | some v, some (t, []) =>
            Draft.all [resultEq q ret eff a ε,
              hintedvalsTel q C Γ 0 Γ Φ path [v] t (h.ty 0) (h.eff 0) h 0,
              CertificateScan.subtype q Γ Φ h 0 (h.ty 0) ret, covers q eff (h.eff 0),
              CheckOpen.annotation q C Γ path ret]
          | _, _ => false
        | _, _ => false
      | .E_PartialCallDirect => match e, children with
        | .partialCall f names args ret eff, [ga] => match CheckOpen.head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length
            let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
            let Γ' := bindParams (bindParams (hideConts Γ) (outerParams ps 0)) (as.map (Ty.shiftV m 0)); let Φ' := liftMany n (liftMany m Φ)
            Draft.all [!ps.isEmpty, rawTyEq q.formation.atoms ret (r.shiftV m 0), rawEffEq q.formation.atoms eff (ec.shiftV m 0),
              resultEq q (.fn (args.holeNames names) (outerParams ps 0) r ec) Eff.empty a ε,
              decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false args.labels args.positions),
              decide (NamesWF (args.holeNames names) ps), paramsIndependent ps 0, CheckOpen.annotation q C Γ path (.fn (args.holeNames names) (outerParams ps 0) r ec),
              Draft.afterJoins (checkFixedAt q rows [] C (hideConts Γ) Φ (some r) (child path 0) args as ec ga)
                (Draft.all [hintedvalsTel q C Γ (m + n) Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + (m+n))) ++ recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
                (Tel.shiftV (m+n) 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV (m+n) 0), covers q (ec.shiftV (m+n) 0) e'])]
          | none => false
        | _, _ => false
      | .E_PartialCall => match e, children with
        | .partialCall f names args ret eff, [gf, ga] =>
          let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length+1; let t := h.tel 0
          let r := h.ty 0; let ec := h.eff 0; let r' := h.ty 1; let e' := h.eff 1
          let Γ' := bindParams (bindParams (hideConts Γ) (outerParams ps 0)) ((Ty.dependentFn t :: as).map (Ty.shiftV m 0))
          let Φ' := liftMany n (liftMany m Φ)
          Draft.all [(directCallee f).isNone, !ps.isEmpty,
            rawTyEq q.formation.atoms ret (r.shiftV m 0), rawEffEq q.formation.atoms eff (ec.shiftV m 0),
            resultEq q (.fn (args.holeNames names) (outerParams ps 0) r ec) Eff.empty a ε,
            checkExprAt q rows [] C (hideConts Γ) Φ (some r) .other (child path 0) f (.dependentFn t) ec gf,
            decide (CallOk t.names (telBinders t) false args.labels args.positions), decide (NamesWF (args.holeNames names) ps), paramsIndependent ps 0,
            CheckOpen.annotation q C Γ path (.fn (args.holeNames names) (outerParams ps 0) r ec),
            Draft.afterJoins (checkFixedAt q rows [] C (hideConts Γ) Φ (some r) (child path 1) args as ec ga)
              (Draft.all [hintedvalsTel q C Γ (m+n) Γ' Φ' path (recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
              (Tel.shiftV (m+n) 0 t) r' e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r' (r.shiftV (m+n) 0), covers q (ec.shiftV (m+n) 0) e'])]
        | _, _ => false
      | .E_PartialCallDirectDep => match e, children with
        | .partialCall f names args ret eff, [ga] => match CheckOpen.head q rows C Γ path f h 0 with
          | some (t, ds) =>
            let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length
            let ef := h.eff 0; let r' := h.ty 0; let e' := h.eff 1
            let Γhole := (hideConts Γ).extendMany ps
            let Γ' := bindParams Γhole (as.map (Ty.shiftV m 0)); let Φ' := liftMany n (liftMany m Φ)
            Draft.all [!ps.isEmpty, resultEq q (.dependentFn (signatureTel (args.holeNames names) ps ret eff)) Eff.empty a ε,
              decide (CallOk (t.names.drop ds.length) (telBinders t - ds.length) false args.labels args.positions),
              decide (NamesWF (args.holeNames names) ps), !lambdaIndependent ps ret eff,
              CheckOpen.annotation q C Γ path (.dependentFn (signatureTel (args.holeNames names) ps ret eff)), CheckOpen.annotation q C Γhole path ret,
              checkFixedAt q rows [] C (hideConts Γ) Φ none (child path 0) args as ef ga,
              covers q eff (ef.shiftV m 0),
              hintedvalsTel q C Γ (m+n) Γ' Φ' path
                (ds.map (fun d => d.toVal.rename (· + (m+n))) ++ recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
                (Tel.shiftV (m+n) 0 t) r' e' h 0,
              CertificateScan.subtype q Γ' Φ' h 0 r' (ret.shiftV n 0), covers q (eff.shiftV n 0) e']
          | none => false
        | _, _ => false
      | .E_PartialCallDep => match e, children with
        | .partialCall f names args ret eff, [gf, ga] =>
          let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length+1; let t := h.tel 0
          let ef := h.eff 0; let r' := h.ty 0; let e' := h.eff 1
          let Γhole := (hideConts Γ).extendMany ps
          let Γ' := bindParams Γhole ((Ty.dependentFn t :: as).map (Ty.shiftV m 0)); let Φ' := liftMany n (liftMany m Φ)
          Draft.all [(directCallee f).isNone, !ps.isEmpty,
            resultEq q (.dependentFn (signatureTel (args.holeNames names) ps ret eff)) Eff.empty a ε,
            checkExprAt q rows [] C (hideConts Γ) Φ none .other (child path 0) f (.dependentFn t) ef gf,
            decide (CallOk t.names (telBinders t) false args.labels args.positions), decide (NamesWF (args.holeNames names) ps),
            !lambdaIndependent ps ret eff, CheckOpen.annotation q C Γ path (.dependentFn (signatureTel (args.holeNames names) ps ret eff)),
            CheckOpen.annotation q C Γhole path ret, checkFixedAt q rows [] C (hideConts Γ) Φ none (child path 1) args as ef ga,
            covers q eff (ef.shiftV m 0),
            hintedvalsTel q C Γ (m+n) Γ' Φ' path (recordFields args.positions.length args.positions (args.argVals n) (.const .unit))
              (Tel.shiftV (m+n) 0 t) r' e' h 0,
            CertificateScan.subtype q Γ' Φ' h 0 r' (ret.shiftV n 0), covers q (eff.shiftV n 0) e']
        | _, _ => false
      | .E_PartialCon => match e, children with
        | .partialCon c ts args, [ga] => match q.D.cons c with
          | some cd =>
            let ps := args.holeTypes; let m := ps.length; let as := h.tys 0; let n := as.length
            let outer := outerParams ps 0
            let r := h.ty 0; let ec := h.eff 0; let Γ' := bindParams (bindParams (hideConts Γ) outer) (as.map (Ty.shiftV m 0))
            let Φ' := liftMany n (liftMany m Φ); let names := args.holeNames (positionalNames args.positions.length)
            Draft.all [decide (ts.length = cd.ntys), !ps.isEmpty, decide (args.ConstructorOk cd.args.length),
              resultEq q (.fn names outer r ec) Eff.empty a ε, decide (NamesWF names ps), paramsIndependent ps 0,
              CheckFormation.argsKinded q.formation q.D.core C ts (List.replicate cd.ntys .value),
              cd.args.all (CheckFormation.wfTy q.formation 0 cd.ntys 0), CheckOpen.annotation q C Γ path (.data cd.data ts),
              CheckOpen.annotation q C Γ path (.fn names outer r ec),
              Draft.afterJoins (checkFixedAt q rows [] C (hideConts Γ) Φ (some r) (child path 0) args as ec ga)
                (Draft.all [hintedvalsTys q C Γ (m+n) Γ' Φ' path (args.argVals n)
                (cd.args.map (CheckFormation.substTy q.formation (shiftTs (m+n) ts) [])) h 0,
              CertificateScan.subtype q Γ' Φ' h 0 (.data cd.data (shiftTs (m+n) ts)) (r.shiftV (m+n) 0)])]
          | none => false
        | _, _ => false
      | .E_Binary => match e, children with
        | .binary o t lhs rhs, [gl, gr] =>
          match q.opPrim (.binary o) t with
          | some (b, ts) => match CheckOpen.head q rows C Γ path (.primName b ts [] []) h 0 with
            | some (sg, ds) =>
              match h.operatorTypes [t,t] with
              | [l,u] =>
                let Γ' := bindParams Γ [l,u]; let Φ' := liftMany 2 Φ
                Draft.all [(if h.typeLists.isEmpty then true else (CheckOpen.annotation q C Γ path l AND CheckOpen.annotation q C Γ path u)), (Operator.binary o).allowed t, CheckArguments.tysEq q.formation.atoms ts ((Operator.binary o).typeArgs t), ds.isEmpty,
                  Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs l ε gl,
                  checkExprAt q rows Δ C Γ Φ R .other (child path 1) rhs u ε gr])
                    (Draft.all [hintedvalsTel q C Γ 2 Γ' Φ' path [.var 1, .var 0] (Tel.shiftV 2 0 sg) (h.ty 0) (h.eff 0) h 0,
                  CertificateScan.subtype q Γ' Φ' h 0 (h.ty 0) (a.shiftV 2 0), covers q (ε.shiftV 2 0) (h.eff 0), CheckOpen.annotation q C Γ path a])]
              | _ => false
            | none => false
          | none => false
        | _, _ => false
      | .E_Neg => match e, children with
        | .neg t e, [ge] => match q.opPrim .neg t with
          | some (b, ts) => match CheckOpen.head q rows C Γ path (.primName b ts [] []) h 0 with
            | some (sg, ds) =>
              match h.operatorTypes [t] with
              | [l] =>
                let Γ' := bindParams Γ [l]; let Φ' := liftMany 1 Φ
                Draft.all [(if h.typeLists.isEmpty then true else CheckOpen.annotation q C Γ path l), Operator.neg.allowed t, ts.isEmpty, ds.isEmpty,
                  Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e l ε ge)
                    (Draft.all [hintedvalsTel q C Γ 1 Γ' Φ' path [.var 0] (Tel.shiftV 1 0 sg) (h.ty 0) (h.eff 0) h 0,
                  CertificateScan.subtype q Γ' Φ' h 0 (h.ty 0) (a.shiftV 1 0), covers q (ε.shiftV 1 0) (h.eff 0), CheckOpen.annotation q C Γ path t, CheckOpen.annotation q C Γ path a])]
              | _ => false
            | none => false
          | none => false
        | _, _ => false
      | .E_Not => match e, children with
        | .not e, [ge] =>
          let t := h.ty 0
          Draft.all [rawTyEq q.formation.atoms (.base .boolean) a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean)]
        | _, _ => false
      | .E_And => match e, children with
        | .and lhs rhs, [gl, gr] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.all [rawTyEq q.formation.atoms (.base .boolean) a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs (.base .boolean) ε gr)]
        -- 結果の型 a を右辺と偽の枝の false の型として検査する（条件の位置の篩付きの and）。
        | .and lhs rhs, [gl, gr, gf] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl)
            (Draft.all [decide (Ordinary t), CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs a ε gr),
            checkExprAt q rows Δ C Γ Φ R p (child path 2) (.literal (.boolean false)) a ε gf,
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])
        | _, _ => false
      | .E_Or => match e, children with
        | .or lhs rhs, [gl, gr] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.all [rawTyEq q.formation.atoms (.base .boolean) a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs (.base .boolean) ε gr)]
        -- 結果の型 a を右辺と真の枝の true の型として検査する（条件の位置の篩付きの or）。
        | .or lhs rhs, [gl, gr, gt] =>
          let t := h.ty 0; let facts := h.factsAt 0
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) lhs t ε gl)
            (Draft.all [decide (Ordinary t), CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
              (facts.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkExprAt q rows Δ C Γ facts R p (child path 1) rhs a ε gr),
            checkExprAt q rows Δ C Γ Φ R p (child path 2) (.literal (.boolean true)) a ε gt,
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])
        | _, _ => false
      | .E_List => match e, children with
        | .list t es, [ges] =>
          let as := h.tys 0; let k := as.length
          Draft.all [rawTyEq q.formation.atoms (.list t) a, CheckOpen.annotation q C Γ path t,
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) es as ε ges)
              (Draft.all [hintedvalsTys q C Γ k (bindParams Γ as) (liftMany k Φ) path (boundVars k) (List.replicate k (t.shiftV k 0)) h 0])]
        | _, _ => false
      | .E_ListRefined => match e, children with
        | .list t es, [ges] =>
          let as := h.tys 0; let k := as.length; let pred := h.pred 0
          Draft.all [rawTyEq q.formation.atoms (.refined (.list t) pred) a, CheckOpen.annotation q C Γ path (.refined (.list t) pred),
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) es as ε ges)
              (Draft.all [hintedvalsTys q C Γ k (bindParams Γ as) (liftMany k Φ) path (boundVars k) (List.replicate k (t.shiftV k 0)) h 0,
            proofDraft (bindParams Γ as) (h.proof 0) q.proofSteps ((bindParams Γ as).factsWith q.reading ++ liftMany k Φ)
              ((liftRef k pred).open (.listValue (Val.toTermSlots (boundVars k))))])]
        | _, _ => false
      | .E_ListSpread => match e, children with
        | .listSpread t f before spread after, [gb, gs, ga, gu] =>
          match CheckOpen.head q rows C Γ path f h 0 with
          | some (sg, ds) =>
            let bs := h.tys 0; let as := h.tys 1; let st := h.ty 0; let k := bs.length + (as.length + 1)
            Draft.all [rawTyEq q.formation.atoms (.list t) a, CheckOpen.annotation q C Γ path (.list t),
              Draft.afterJoins (Draft.all [checkTypesAt q rows Δ C Γ Φ R (child path 0) before bs ε gb,
              checkExprAt q rows Δ C Γ Φ R .other (child path 1) spread st ε gs,
              checkTypesAt q rows Δ C Γ Φ R (child path 2) after as ε ga])
                (Draft.all [OpenedInterpolation.checkSpreadAt q C Γ sg ds k (bindParams Γ (bs ++ st :: as)) (liftMany k Φ)
                (Val.renameList (· + (as.length + 1)) (boundVars bs.length)) (.var as.length) (boundVars as.length)
                ((Ty.list t).shiftV k 0) (ε.shiftV k 0) path gu])]
          | none => false
        | _, _ => false
      | .E_Interpolation => match e, children with
        | .interpolation parts es fs, [ges, gu] =>
          let as := InterpPart.exprTypes parts; let k := as.length
          Draft.all [rawTyEq q.formation.atoms (.base .string) a, interpAllowed parts,
            Draft.afterJoins (checkTypesAt q rows Δ C Γ Φ R (child path 0) es as ε ges)
              (Draft.all [OpenedInterpolation.checkInterpAt q rows C Γ k (bindParams Γ as) (liftMany k Φ) parts (boundVars k) fs [] (ε.shiftV k 0) path gu])]
        | _, _ => false
      | .E_Lam => match e, children with
        | .lam names ps r ec body, [gb] =>
          Draft.all [resultEq q (lambdaTy names ps r ec) Eff.empty a ε, decide (NamesWF names ps), CheckOpen.annotation q C Γ path (lambdaTy names ps r ec),
            checkBlockAt q rows [] C ((hideConts Γ).extendMany ps) (liftMany ps.length Φ)
              (some r) .tail (child path 0) body r ec gb]
        | _, _ => false
      | .E_If => match e, children with
        | .ite cond yes no, [gc, gy, gn] =>
          let t := h.ty 0; let fy := h.factsAt 0; let fn := h.factsAt 1
          Draft.afterCondition (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all [decide (Ordinary t),            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.afterJoins (joins q Γ Φ (h.subtypes.drop 1)) (Draft.all [
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes a ε gy),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) (h.proofsAt 1))
              (checkBlockAt q rows Δ C Γ fn R p (child path 2) no a ε gn),
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])])
        | _, _ => false
      | .E_ElseIf => match e, children with
        | .elseIf cond yes no, [gc, gy, gn] =>
          let t := h.ty 0; let fy := h.factsAt 0; let fn := h.factsAt 1
          Draft.afterCondition (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all [decide (Ordinary t),            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.afterJoins (joins q Γ Φ (h.subtypes.drop 1)) (Draft.all [
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes a ε gy),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) (h.proofsAt 1))
              (checkExprAt q rows Δ C Γ fn R p (child path 2) no a ε gn),
            CheckFormation.declaredTy q.formation q.D.core C Γ path a])])
        | _, _ => false
      | .E_IfOnly => match e, children with
        | .ifOnly cond yes, [gc, gy] =>
          let t := h.ty 0; let fy := h.factsAt 0
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc)
            (Draft.all [rawTyEq q.formation.atoms (.base .unit) a, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes (.base .unit) ε gy)])
        | _, _ => false
      | .E_IfOnlyFacts => match e, children with
        | .ifOnly cond yes, [gc, gy] =>
          let t := h.ty 0; let fy := h.factsAt 0; let fn := h.factsAt 1; let u := h.pred 0
          let b := Ty.refined (.base .unit) (u.shiftV 1 0)
          Draft.afterVersions (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc)
            (Draft.all [rawTyEq q.formation.atoms b a, decide (Ordinary t),
            CertificateScan.subtype q (Γ.extend t) (Φ.map Pred.lift) h 0 (t.shiftV 1 0) (.base .boolean),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) (h.proofsAt 0))
              (checkBlockAt q rows Δ C Γ fy R p (child path 1) yes b ε gy),
            Draft.after (CertificateScan.factsEntailed (Γ.extend t) q.proofSteps ((Γ.extend t).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) (h.proofsAt 1))
              (CertificateScan.factsEntailed Γ q.proofSteps (Γ.factsWith q.reading ++ fn) [u] (h.proofsAt 2)), CheckOpen.annotation q C Γ path b])
        | _, _ => false
      | .E_Match => match e, children with
        | .matchE b e arms, [ge, ga] =>
          let t := h.ty 0
          Draft.all [(match arms with | .nil => false | .cons .. => true), decide (Ordinary t), rawTyEq q.formation.atoms b a,
            checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge,
            checkArmsAt q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
              (child path 1) arms (t.shiftV 1 0) (b.shiftV 1 0) (ε.shiftV 1 0) ga,
            exhaustive q q.D.view t arms.unguardedPatterns, CheckOpen.annotation q C Γ path t, CheckOpen.annotation q C Γ path b]
        | _, _ => false
      | .E_ReturnTail => match e, children with
        | .returnE _ e, [ge] => match R, p with
          | some r, .tail => rawTyEq q.formation.atoms r a AND checkExprAt q rows Δ C Γ Φ (some r) .tail (child path 0) e r ε ge
          | _, _ => false
        | _, _ => false
      | .E_ReturnOther => match e, children with
        | .returnE t e, [ge] => match R, p with
          | some r, .other => Draft.all [rawTyEq q.formation.atoms t a, CheckOpen.annotation q C Γ path t, decide (Ordinary r),
              checkExprAt q rows Δ C Γ Φ (some r) .other (child path 0) e r ε ge]
          | _, _ => false
        | _, _ => false
      | .E_TryResult => match e, children with
        | .tryResult [u, error] ok err e, [ge] =>
          match resultParts q C Γ path ok err a error, q.D.cons err, R with
          | some (d, _, e1), some cd, some ret =>
            Draft.all [decide (cd.ntys = 2), CheckArguments.tysEq q.formation.atoms cd.args [.tvar 1], decide (Ordinary e1), normTyEq q.formation.atoms e1 error,
              rawTyEq q.formation.atoms ret (.data d [u, error]),
              CheckFormation.argsKinded q.formation q.D.core C [u, error] [.value, .value], CheckOpen.annotation q C Γ path (.data d [u, error]),
              checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.data d [a, error]) ε ge]
          | _, _, _ => false
        | _, _ => false
      | .E_TryOption => match e, children with
        | .tryOption [u] someCon noneCon e, [ge] =>
          match optionParts q C Γ path someCon noneCon a, q.D.cons noneCon, R with
          | some (d, _), some cd, some ret =>
            Draft.all [decide (cd.ntys = 1), cd.args.isEmpty, rawTyEq q.formation.atoms ret (.data d [u]),
              CheckFormation.argsKinded q.formation q.D.core C [u] [.value], CheckOpen.annotation q C Γ path (.data d [u]),
              checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.data d [a]) ε ge]
          | _, _, _ => false
        | _, _ => false
      | .E_TryResultDie => match e, children with
        | .tryResultDie t ok err dict showMethod exit e none, [ge] =>
          let et := h.ty 0
          match resultParts q C Γ path ok err t et with
          | some (d, _, e1) =>
            let source := Ty.data d [t, et]
            match CheckOpen.head q rows C Γ path (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty) h 0,
                CheckOpen.head q rows C Γ path (.primName exit [t] [] []) h 1 with
            | some (ts, ds), some (tx, dx) =>
              let Γs := bindParams Γ [source, e1]; let Γx := bindParams Γ [source, e1, .base .string]
              Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty, dx.isEmpty,
                Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge)
                  (Draft.all [hintedvalsTel q C Γ 2 Γs (liftMany 2 Φ) path [.var 0] (Tel.shiftV 2 0 ts) (h.ty 1) (h.eff 0) h 0,
                CertificateScan.subtype q Γs (liftMany 2 Φ) h 0 (h.ty 1) (.base .string), covers q (ε.shiftV 2 0) (h.eff 0),
                hintedvalsTel q C Γ 3 Γx (liftMany 3 Φ) path [.const (.integer ⟨1, by decide⟩)]
                  (Tel.shiftV 3 0 tx) (h.ty 2) (h.eff 1) h 1,
                CertificateScan.subtype q Γx (liftMany 3 Φ) h 1 (h.ty 2) (t.shiftV 3 0), covers q (ε.shiftV 3 0) (h.eff 1)])]
            | _, _ => false
          | none => false
        | _, _ => false
      | .E_TryResultDieMessage => match e, children with
        | .tryResultDie t ok err dict showMethod exit e (some m), [ge, gm] =>
          let et := h.ty 0
          match resultParts q C Γ path ok err t et with
          | some (d, _, e1) =>
            let source := Ty.data d [t, et]
            match CheckOpen.head q rows C Γ path (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty) h 0,
                CheckOpen.head q rows C Γ path (.primName exit [t] [] []) h 1 with
            | some (ts, ds), some (tx, dx) =>
              let Γs := bindParams Γ [source, e1, .base .string]; let Γx := bindParams Γ [source, e1, .base .string, .base .string]
              Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty, dx.isEmpty,
                Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge,
                checkExprAt q rows Δ C (hideConts Γ) Φ none .other (child path 1) m (.base .string) Eff.empty gm])
                  (Draft.all [hintedvalsTel q C Γ 3 Γs (liftMany 3 Φ) path [.var 1] (Tel.shiftV 3 0 ts) (h.ty 1) (h.eff 0) h 0,
                CertificateScan.subtype q Γs (liftMany 3 Φ) h 0 (h.ty 1) (.base .string), covers q (ε.shiftV 3 0) (h.eff 0),
                hintedvalsTel q C Γ 4 Γx (liftMany 4 Φ) path [.const (.integer ⟨1, by decide⟩)]
                  (Tel.shiftV 4 0 tx) (h.ty 2) (h.eff 1) h 1,
                CertificateScan.subtype q Γx (liftMany 4 Φ) h 1 (h.ty 2) (t.shiftV 4 0), covers q (ε.shiftV 4 0) (h.eff 1)])]
            | _, _ => false
          | none => false
        | _, _ => false
      | .E_TryOptionDie => match e, children with
        | .tryOptionDie t someCon noneCon exit e none, [ge] =>
          match optionParts q C Γ path someCon noneCon t, CheckOpen.head q rows C Γ path (.primName exit [t] [] []) h 0 with
          | some (d, _), some (tx, ds) =>
            let source := Ty.data d [t]; let Γ' := bindParams Γ [source, .base .string]
            Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty,
              Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge)
                (Draft.all [hintedvalsTel q C Γ 2 Γ' (liftMany 2 Φ) path [.const (.integer ⟨1, by decide⟩)]
                (Tel.shiftV 2 0 tx) (h.ty 1) (h.eff 0) h 0,
              CertificateScan.subtype q Γ' (liftMany 2 Φ) h 0 (h.ty 1) (t.shiftV 2 0), covers q (ε.shiftV 2 0) (h.eff 0)])]
          | _, _ => false
        | _, _ => false
      | .E_TryOptionDieMessage => match e, children with
        | .tryOptionDie t someCon noneCon exit e (some m), [ge, gm] =>
          match optionParts q C Γ path someCon noneCon t, CheckOpen.head q rows C Γ path (.primName exit [t] [] []) h 0 with
          | some (d, _), some (tx, ds) =>
            let source := Ty.data d [t]; let Γ' := bindParams Γ [source, .base .string, .base .string]
            Draft.all [rawTyEq q.formation.atoms t a, ds.isEmpty,
              Draft.afterJoins (Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) e source ε ge,
              checkExprAt q rows Δ C (hideConts Γ) Φ none .other (child path 1) m (.base .string) Eff.empty gm])
                (Draft.all [hintedvalsTel q C Γ 3 Γ' (liftMany 3 Φ) path [.const (.integer ⟨1, by decide⟩)]
                (Tel.shiftV 3 0 tx) (h.ty 1) (h.eff 0) h 0,
              CertificateScan.subtype q Γ' (liftMany 3 Φ) h 0 (h.ty 1) (t.shiftV 3 0), covers q (ε.shiftV 3 0) (h.eff 0)])]
          | _, _ => false
        | _, _ => false
      | .E_With => match e, children with
        | .withE o e body, [ge, gb] =>
          Draft.all [q.B.isResource o,
            Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.opaque o (.fixed .top)) ε ge)
          (checkBlockAt q rows (localExtend 1 Δ) C (Γ.extend (.opaque o (.fixed .top))) (Φ.map Pred.lift)
              (R.map (Ty.shiftV 1 0)) .other (child path 1) body (a.shiftV 1 0) (ε.shiftV 1 0) gb),
            (ε.shiftV 1 0).test (.name stateEff (.fixed .top)), CheckFormation.declaredTy q.formation q.D.core C Γ path a]
        | _, _ => false
      | .E_Lazy => match e, children with
        | .lazyE body, [gb] =>
          let t := h.ty 0
          Draft.all [resultEq q (.lazy t) Eff.empty a ε,
            checkBlockAt q rows [] C (hideConts Γ) Φ none .other (child path 0) body t Eff.empty gb, CheckOpen.annotation q C Γ path t]
        | _, _ => false
      | .E_Handle => match e, children with
        | .handleE body cs, [gb, gc] =>
          let eb := h.eff 0
          Draft.afterJoins (joins q Γ Φ h.subtypes) (Draft.all [
            checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body a eb gb,
            includes q eb (union q ε (handled q.D.core q.B cs.skeleton)),
            checkClausesAt q rows Δ C Γ Φ R eb (child path 1) cs a ε gc])
        | _, _ => false
      | .E_Resume => match e, children with
        | .resume k e, [ge] => match Γ[k]? with
          | some (some (.cont b t ec)) =>
            Draft.all [resultEq q t ec a ε, decide (Ordinary b), checkExprAt q rows Δ C Γ Φ R .other (child path 0) e b ec ge,
              CheckFormation.declaredTy q.formation q.D.core C Γ path t]
          | _ => false

        | _, _ => false
      | .E_Refine => match e, children with
        | e, [ge] => match e.valueOf? with
          | some v => match v.toTerm?, (h.ty 0).sort? with
            | some t, some _ => Draft.all [rawTyEq q.formation.atoms (.refined (h.ty 0) (h.pred 0)) a,
                checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε ge,
                (decide ((h.pred 0).Sorted Γ (some (h.ty 0)) ∧ (h.pred 0).WF (Γ.length + 1)) AND
                  CheckFormation.predAppsFormed? Γ (some (h.ty 0)) (h.pred 0)),
                proofDraft Γ (h.proof 0) q.proofSteps (Γ.factsWith q.reading ++ Φ) ((h.pred 0).open t),
                CheckOpen.annotation q C Γ path (h.ty 0),
                CheckFormation.declaredPred q.formation q.D.core C Γ (some (h.ty 0)) path (h.pred 0)]
            | _, _ => false
          | none => false
        | _, _ => false
      | .E_Sub => match e, children with
        | e, [ge] => Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) ge)
            (Draft.all [CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), CheckOpen.annotation q C Γ path a])
        | _, _ => false
      | _ => false
  termination_by structural g

  def checkTypesAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (path : List Nat) (es : Exprs) (as : List Ty) (ε : Eff) (g : Guide) : Draft :=
    match es, as, g with
    | .nil, [], .node .Types_nil _ [] => true
    | .cons e es, a :: as, .node .Types_cons _ [ge, gs] =>
      checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge AND checkTypesAt q rows Δ C Γ Φ R (child path 1) es as ε gs
    | _, _, _ => false
  termination_by structural g

  def checkEachAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (path : List Nat) (es : Exprs) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    match es, g with
    | .nil, .node .Each_nil _ [] => true
    | .cons e es, .node .Each_cons _ [ge, gs] =>
      checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge AND checkEachAt q rows Δ C Γ Φ R (child path 1) es a ε gs
    | _, _ => false
  termination_by structural g

  def checkFixedAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (path : List Nat) (args : HoleArgs) (as : List Ty) (ε : Eff) (g : Guide) : Draft :=
    match args, as, g with
    | .nil, [], .node .Fixed_nil _ [] => true
    | .expr _ _ e rest, a :: as, .node .Fixed_expr _ [ge, gr] =>
      checkExprAt q rows Δ C Γ Φ R .other (child path 0) e a ε ge AND checkFixedAt q rows Δ C Γ Φ R (child path 1) rest as ε gr
    | .hole _ _ _ rest, as, .node .Fixed_hole _ [gr] => checkFixedAt q rows Δ C Γ Φ R (child path 0) rest as ε gr
    | _, _, _ => false
  termination_by structural g

  def checkArmsAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (p : Position) (path : List Nat) (arms : Arms) (a b : Ty) (ε : Eff) (g : Guide) : Draft :=
    match arms, g with
    | .nil, .node .Arms_nil _ [] => true
    | .cons alts none body rest, .node .Arms_plain h [gb, gr] =>
      match CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
      | some δ =>
        let obs := CheckPatterns.scrutObservation Γ; let links := h.fieldLinks 0
        let matched := pathFacts obs (matchedTests (Alternative.toCoreList alts))
        let excluded := pathFacts obs (excludedTests (Alternative.toCoreList alts))
        let fields := fieldFacts δ.length obs links
        Draft.all [decide (Alternative.Valid alts), CheckPatterns.linksValid (Alternative.toCoreList alts) δ.length links,
          CheckPatterns.factsWF q.formation q.D.core C (bindParams Γ δ) path fields,
          CheckPatterns.factsWF q.formation q.D.core C Γ path
            (pathFacts obs (matchedTests (Alternative.toCoreList alts) ++ excludedTests (Alternative.toCoreList alts))),
          checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (fields ++ liftMany δ.length (matched ++ Φ))
            (R.map (Ty.shiftV δ.length 0)) p (child path 0) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb,
          checkArmsAt q rows Δ C Γ (excluded ++ Φ) R p (child path 1) rest a b ε gr]
      | none => false
    | .cons alts (some guard) body rest, .node .Arms_guarded h [gg, gb, gr] =>
      match CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList alts) a with
      | some δ =>
        let obs := CheckPatterns.scrutObservation Γ; let links := h.fieldLinks 0; let pred := h.pred 0
        let matched := pathFacts obs (matchedTests (Alternative.toCoreList alts))
        let fields := fieldFacts δ.length obs links
        let Φ' := fields ++ liftMany δ.length (matched ++ Φ)
        Draft.all [decide (Alternative.Valid alts), CheckPatterns.linksValid (Alternative.toCoreList alts) δ.length links,
          CheckPatterns.factsWF q.formation q.D.core C (bindParams Γ δ) path fields,
          CheckPatterns.factsWF q.formation q.D.core C Γ path
            (pathFacts obs (matchedTests (Alternative.toCoreList alts) ++ excludedTests (Alternative.toCoreList alts))),
          CheckOpen.annotation q C (hideConts (bindParams Γ δ)) path (.refined (.base .boolean) pred),
          checkExprAt q rows (localExtend δ.length Δ) C (hideConts (bindParams Γ δ)) Φ' none .other
            (child path 0) guard (.refined (.base .boolean) pred) Eff.empty gg,
          checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (pred.open (.boolean true) :: Φ')
            (R.map (Ty.shiftV δ.length 0)) p (child path 1) body (b.shiftV δ.length 0) (ε.shiftV δ.length 0) gb,
          checkArmsAt q rows Δ C Γ Φ R p (child path 2) rest a b ε gr]
      | none => false
    | _, _ => false
  termination_by structural g

  def checkClausesAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (εbody : Eff) (path : List Nat) (cs : Clauses) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    match cs, g with
    | .nil, .node .Clauses_nil _ [] => true
    | .cons (.user o) n ntys body rest ndicts (nr + 1), .node .Clauses_cons h [gb, gr] =>
      match q.D.ops o with
      | some od =>
        let inner := CheckClauseRanges.input q od
        let t := CheckRangeShift.type q.formation od.rkinds.length a
        let e := CheckRangeShift.effect q.formation od.rkinds.length ε
        let Γ' := CheckRangeShift.context q.formation od.rkinds.length Γ
        Draft.all [decide (od.rkinds.length = nr + 1 ∧ NamesWF od.names od.params ∧
            ndicts + n = od.params.length ∧ ntys = od.tparams.length),
          CheckClauseRanges.check q C Γ R path od a ε,
          checkBlockAt inner rows [] ((CheckClauseRanges.signature od).tparams ++ C) ((CheckClauseRanges.signature od).context Γ' t e)
            (liftMany (od.params.length + 1) Φ)
            (R.map (fun r => (shiftTypes od.tparams.length 0
              (CheckRangeShift.type q.formation od.rkinds.length r)).shiftV (od.params.length + 1) 0)) .other
            (child path 0) body ((shiftTypes od.tparams.length 0 t).shiftV (od.params.length + 1) 0)
            (h.eff 0) gb,
          clauseEffCovers q.formation.atoms (nr + 1)
            ((shiftRowsTypes od.tparams.length 0 e).shiftV (od.params.length + 1) 0) (h.eff 0),
          checkClausesAt q rows Δ C Γ Φ R εbody (child path 1) rest a ε gr]
      | none => false
    | .cons o n ntys body rest ndicts 0, .node .Clauses_cons h [gb, gr] =>
      match CheckHandler.clauseSig q.formation q.D.core q.B εbody o (h.range 0) with
      | some sg => CheckHandler.clauseAllowed q.B o AND (CheckOpenFormation.clauseSyntaxCheck q.formation sg AND Draft.all [decide (NamesWF sg.names sg.params ∧ ndicts + n = sg.params.length ∧ ntys = sg.tparams.length),
          CheckHandler.sigWF q.formation sg,
          checkBlockAt q rows [] (sg.tparams ++ C) (sg.context Γ a ε) (liftMany (sg.params.length + 1) Φ)
            (R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length + 1) 0)) .other
            (child path 0) body ((shiftTypes sg.tparams.length 0 a).shiftV (sg.params.length + 1) 0)
            ((shiftRowsTypes sg.tparams.length 0 ε).shiftV (sg.params.length + 1) 0) gb,
          checkClausesAt q rows Δ C Γ Φ R εbody (child path 1) rest a ε gr])
      | none => false
    | _, _ => false
  termination_by structural g

  def checkBlockAt (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
      (R : Option Ty) (p : Position) (path : List Nat) (body : Block) (a : Ty) (ε : Eff) (g : Guide) : Draft :=
    resultGuard q rows a ε AND match body, g with
    | .builderBind kind rest, .node .B_BuilderBind _ [gr] => Draft.all [CheckOpen.annotation q C Γ path kind.contents,
        CheckFormation.argsKinded q.formation q.D.core C [kind.contents] [.value],
        checkBlockAt q rows (LocalCtx.extend (some (renameKind (shiftIndex 1 0) kind)) Δ) C Γ.extendNone
          (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p (child path 0) rest (a.shiftV 1 0) (ε.shiftV 1 0) gr,
        CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .empty, .node .B_Empty _ [] => resultEq q (.base .unit) Eff.empty a ε
    | .last e, .node .B_Last _ [ge] => checkExprAt q rows Δ C Γ Φ R p (child path 0) e a ε ge
    | .lastBind _ t e, .node .B_LastBind _ [ge] => rawTyEq q.formation.atoms (.base .unit) a AND
        checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge
    | .lastDiscard e, .node .B_LastDiscard h [ge] => rawTyEq q.formation.atoms (.base .unit) a AND
        checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (h.ty 0) ε ge
    | .bind _ t e rest, .node .B_Bind _ [ge, gr] => Draft.all [Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge)
          (checkBlockAt q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
          (child path 1) rest (a.shiftV 1 0) (ε.shiftV 1 0) gr), CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .discard e rest, .node .B_Discard h [ge, gr] => Draft.all [Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (h.ty 0) ε ge)
          (checkBlockAt q rows Δ C Γ Φ R p (child path 1) rest a ε gr), CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .seq e rest, .node .B_Seq _ [ge, gr] => Draft.all [checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.base .unit) ε ge,
        decide (¬ e.Exits), checkBlockAt q rows Δ C Γ Φ R p (child path 1) rest a ε gr,
        CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .seq e rest, .node .B_SeqFacts h [ge, gr] => Draft.all [Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e (.refined (.base .unit) ((h.pred 0).shiftV 1 0)) ε ge)
          (checkBlockAt q rows Δ C Γ (Φ ++ [h.pred 0]) R p (child path 1) rest a ε gr),
        decide (¬ e.Exits),
        CheckFormation.declaredTy q.formation q.D.core C Γ path a]
    | .lastPat _ pat t e, .node .B_LastPat _ [ge] =>
      match CheckPatterns.surfacePatTy q.formation q.D pat t with
      | some _ => Draft.all [rawTyEq q.formation.atoms (.base .unit) a, decide (pat.Nontrivial ∧ pat.Valid ∧ Ordinary t),
          exhaustive q q.D.view t [pat.toCore], CheckOpen.annotation q C Γ path t,
          checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge]
      | none => false
    | .bindPat _ pat t e rest, .node .B_BindPat _ [ge, gr] =>
      match CheckPatterns.surfacePatTy q.formation q.D pat t with
      | some δ => Draft.all [decide (pat.Nontrivial ∧ pat.Valid ∧ Ordinary t), exhaustive q q.D.view t [pat.toCore], CheckOpen.annotation q C Γ path t,
          Draft.after (checkExprAt q rows Δ C Γ Φ R .other (child path 0) e t ε ge)
          (checkBlockAt q rows (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ) (R.map (Ty.shiftV δ.length 0)) p
            (child path 1) rest (a.shiftV δ.length 0) (ε.shiftV δ.length 0) gr), CheckOpen.annotation q C Γ path a]
      | none => false
    | body, .node .B_Sub h [gb] => Draft.afterJoins (checkBlockAt q rows Δ C Γ Φ R p path body (h.ty 0) (h.eff 0) gb)
        (Draft.all [CertificateScan.subtype q Γ Φ h 0 (h.ty 0) a, covers q ε (h.eff 0), CheckOpen.annotation q C Γ path a])
    | _, _ => false
  termination_by structural g
end

end Opened

end
end Benitoite.Release.Refinement.Surface.CertificateScan
