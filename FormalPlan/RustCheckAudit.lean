/-
Semantic root for the Rust runtime-read audit: stages that declare a
`rustCheckAuditTarget` carry this module's closure in their task key, and
no other stage does.

The audit implementation itself stays in `FormalCore.Repo.ImportClosure`
next to the workspace-closure helpers it shares them with, so this module
is the independent entry point whose closure is taken for the key. The
important property is the partition: changing the audit changes only the
keys of the stages that run it.
-/
import FormalCore.Repo.ImportClosure

namespace FormalPlan.RustCheckAudit
open FormalCore.Repo.ImportClosure

/-- Audit that the Rust test root reads no files outside its workspace
    members at runtime. See `FormalCore.Repo.ImportClosure` for the rules. -/
def auditRustCheckRuntimeReads (processorRoot : System.FilePath) (memberDir rootFileRel : String) :
    IO (Array String) :=
  FormalCore.Repo.ImportClosure.auditRustCheckRuntimeReads processorRoot memberDir rootFileRel

end FormalPlan.RustCheckAudit
