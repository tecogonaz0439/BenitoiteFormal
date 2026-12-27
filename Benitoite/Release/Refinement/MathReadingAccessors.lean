import Benitoite.Release.Refinement.MathReadingTesters
import Benitoite.Release.Refinement.Surface.AccessorCoverage

/-! # 欄の参照の関数の呼出しとパイプの数学の読み

欄の参照の関数（`p.accessors f = some (c, k)`。`@reflect` の関数でない）の呼出しの写しは、引数の写しの値の項 `t` の
欄の参照の項 `.field ⟨d, c, k, s⟩ t`（欄の型が観測を持たなければ値を持たない）である。数学の読みでは、data の型の
観測は宣言のどの構成子の値でもよいので、欄の参照の項の解釈を欄の値として読むには、その data の型の構成子が `c` だけで
あることが要る。

- 単一の構成子の条件（`ReflectTermEnv.AccessorSingleCon`）: 写しの環境の欄の参照の表の各行について、その data の型の
  構成子は欄の構成子だけである。プログラムの写しの環境では、整形式の欄の参照の関数の条件（`AccessorOk.singleCon`）から
  満たす（`Program.reflectTermEnv_accessorSingleCon`）。局所の束縛は欄の参照の表を変えない。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 写しの環境の欄の参照の表の各行について、構成子の表 `cons` で、その data の型の構成子は欄の構成子だけである。 -/
def ReflectTermEnv.AccessorSingleCon (cons : ConName → Option ConDecl) (E : ReflectTermEnv) : Prop :=
  ∀ f r dn n a, E.accessorOf f = some (r, dn, n, a) →
    ∀ c' cd', cons c' = some cd' → cd'.data = dn → c' = r.constructor

/-- 局所の束縛を一つ足しても、単一の構成子の条件は変わらない。 -/
theorem ReflectTermEnv.AccessorSingleCon.push {cons : ConName → Option ConDecl} {E : ReflectTermEnv}
    (h : E.AccessorSingleCon cons) (t : Option Term) (a : Ty) : (E.push t a).AccessorSingleCon cons :=
  h

/-- 局所の束縛の列を足しても、単一の構成子の条件は変わらない。 -/
theorem ReflectTermEnv.AccessorSingleCon.pushAll {cons : ConName → Option ConDecl} :
    ∀ {E : ReflectTermEnv}, E.AccessorSingleCon cons → ∀ bs : List (Option Term × Ty),
      (E.pushAll bs).AccessorSingleCon cons
  | _, h, [] => h
  | _, h, (t, a) :: bs => ReflectTermEnv.AccessorSingleCon.pushAll (h.push t a) bs

/-- 整形式のプログラムの写しの宣言の環境は、プログラムの構成子の表で単一の構成子の条件を満たす。 -/
theorem Program.reflectTermDecls_accessorSingleCon {p : Program} (hwf : p.WellFormed)
    (locals : List (Option Term × Ty)) : (p.reflectTermDecls locals).AccessorSingleCon p.cons := by
  intro f r dn n a ha c' cd' hc' hd'
  simp only [Program.reflectTermDecls, Program.reflectAccessorOf] at ha
  cases hdef : p.defs f with
  | some _ => rw [hdef] at ha; cases ha
  | none =>
    rw [hdef] at ha
    cases hacc : p.accessors f with
    | none => rw [hacc] at ha; cases ha
    | some ck =>
      obtain ⟨c, k⟩ := ck
      rw [hacc] at ha
      obtain ⟨cd, hcd, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨a', -, ha⟩ := Option.map_eq_some_iff.mp ha
      simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, -, -⟩ := ha
      exact (hwf.accessors f c k hacc hdef cd hcd).singleCon c' cd' hc' hd'

/-- 整形式のプログラムの定義の写しの環境は、プログラムの構成子の表で単一の構成子の条件を満たす。 -/
theorem Program.reflectTermEnv_accessorSingleCon {p : Program} (hwf : p.WellFormed) (d : Def) :
    (p.reflectTermEnv d).AccessorSingleCon p.cons :=
  Program.reflectTermDecls_accessorSingleCon hwf (ReflectTermEnv.paramLocals d.params)

end Benitoite.Release.Refinement.Surface
