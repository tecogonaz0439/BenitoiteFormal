import Benitoite.Exchange.RefinedJson

/-! # 交換しない論理補題の構成子の例

利用者の関数の定義を読む葉の行（`BuiltinLemma.reflect`）と値の大きさの葉の行（`BuiltinLemma.dataSize`）は、交換の
構成子に無い。書き出しは誤りの欄を書き、読み込みはその欄を構成子として読まない。 -/
namespace Benitoite.Exchange.RefinedJsonLemmaExamples
open Lean Benitoite.Release.Refinement

#guard toJson (BuiltinLemma.dataSize .listSlice) ==
  Json.mkObj [("error", toJson "leaf rows on the size of data values cannot be exchanged")]
#guard (fromJson? (toJson (BuiltinLemma.dataSize .listSlice)) : Except String BuiltinLemma) matches .error _
#guard toJson (BuiltinLemma.reflect (.appCongr "f" [])) ==
  Json.mkObj [("error", toJson "leaf rows that read user function definitions cannot be exchanged")]
#guard (fromJson? (toJson (BuiltinLemma.reflect (.appCongr "f" []))) : Except String BuiltinLemma) matches .error _
-- 交換する構成子は往復する。
#guard (fromJson? (toJson BuiltinLemma.listSliceWhole) : Except String BuiltinLemma) matches .ok .listSliceWhole

end Benitoite.Exchange.RefinedJsonLemmaExamples
