import Lean
import Benitoite.Exchange.StandardDigest

/-! 標準カタログの JSON は、読者が同じ資料を使うようビルド時に埋め込む。 -/
namespace Benitoite.Exchange.V19
open Lean

local elab "embedStandardCatalog" : term => do
  let source ← Lean.getFileName
  let some dir := (System.FilePath.mk source).parent | throwError "standard catalog has no parent"
  let bytes ← IO.FS.readFile (dir / "standard" / "catalog.json")
  let digest ← IO.Process.run {cmd := "sha256sum"} (some bytes)
  unless digest.startsWith (standardCatalogDigest ++ " ") do
    throwError "standard catalog digest differs from the generated digest"
  return Lean.mkStrLit bytes

/-- 正規の採取資料と一致することを確認した UTF-8 の本文。 -/
def standardCatalogText : String := embedStandardCatalog

end Benitoite.Exchange.V19
