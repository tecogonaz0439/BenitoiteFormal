import Lake
open Lake DSL System

package "benitoite-formal" where
  -- Lean のプロセスごとのメモリの上限（MiB）。証明の計算の展開でメモリが際限なく増えるのを止める。
  moreLeanArgs := #["-M", "12288"]

def buildProcessExecLib (pkg : Package) : FetchM (Job FilePath) := do
  let srcJob ← inputTextFile (pkg.dir / "FormalCore" / "Sys" / "process_exec.c")
  let oFile := pkg.buildDir / "native" / "process_exec.o"
  let leanInstall ← getLeanInstall
  -- The include path is machine-dependent, so it stays out of the trace; the
  -- toolchain's trace stands for the headers it points to. The flags are in the
  -- trace, so an object built without them is rebuilt. The Lean toolchain links
  -- the executables as position-independent executables, and some compilers
  -- (Fedora's GCC, for example) do not emit position-independent code by default.
  let weakArgs := #["-I", leanInstall.includeDir.toString]
  let traceArgs := #["-fPIC", "-Wno-deprecated-declarations"]
  let oJob ← buildO oFile srcJob weakArgs traceArgs (extraDepTrace := getLeanTrace)
  buildStaticLib (pkg.buildDir / "native" / nameToStaticLib "processExec") #[oJob]

extern_lib processExec (pkg : NPackage __name__) := buildProcessExecLib pkg

@[default_target]
lean_lib Benitoite

@[default_target]
lean_exe desugarDiff where
  root := `DesugarDiff.Main

@[default_target]
lean_exe builtinCheck where
  root := `BuiltinCheck.Main

@[default_target]
lean_exe coverageDiff where
  root := `CoverageDiff.Main

@[default_target]
lean_exe coverageProgramDiff where
  root := `CoverageProgramDiff.Main

@[default_target]
lean_exe surfaceCheck where
  root := `SurfaceCheck.Main

@[default_target]
lean_exe surfaceCheckAll where
  root := `SurfaceCheck.All

lean_lib SurfaceCheck

@[default_target]
lean_exe intervalDiff where
  root := `IntervalDiff.Main

lean_lib FormalCore

lean_lib FormalPlan

@[default_target]
lean_exe formalPlan where
  root := `FormalPlan.Main

lean_lib FormalSuite

@[default_target]
lean_exe formalSuite where
  root := `FormalSuite.Main
