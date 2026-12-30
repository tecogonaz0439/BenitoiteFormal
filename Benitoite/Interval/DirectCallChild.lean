import Benitoite.Interval.Identity

/-!
# 呼出しの直接の子と元のキー

呼び先、引数の順に、先行する部分木の出現数だけキーを進める。
（設計書 01-12「Evaluation relation for the interval analysis target fragment」）。
-/
namespace Benitoite.Interval
open Benitoite.Surface

structure CallChild where
  source : Expr
  key : OperationKey

inductive DirectChildAt : OperationKey → List Expr → CallChild → Prop where
  | here {key source rest} : DirectChildAt key (source :: rest) ⟨source, key⟩
  | later {key : OperationKey} {source rest child}
      (tail : DirectChildAt ⟨key.definition, key.surfacePreorder + surfaceSize source⟩ rest child) :
      DirectChildAt key (source :: rest) child

def DirectCallChild (key : OperationKey) (callee : Expr) (sources : Exprs) (child : CallChild) : Prop :=
  DirectChildAt (childKey key []) (callee :: exprsChildren sources) child

end Benitoite.Interval
