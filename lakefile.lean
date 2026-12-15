import Lake
open Lake DSL System

package "benitoite-formal" where
  -- Lean のプロセスごとのメモリの上限（MiB）。証明の計算の展開でメモリが際限なく増えるのを止める。
  moreLeanArgs := #["-M", "12288"]

def buildProcessRusageLib (pkg : Package) : FetchM (Job FilePath) := do
  let srcJob ← inputTextFile (pkg.dir / "FormalCore" / "Sys" / "process_rusage.c")
  let oFile := pkg.buildDir / "native" / "process_rusage.o"
  let leanInstall ← getLeanInstall
  let oJob ← buildO oFile srcJob #["-I", leanInstall.includeDir.toString, "-Wno-deprecated-declarations"]
  buildStaticLib (pkg.buildDir / "native" / nameToStaticLib "processRusage") #[oJob]

extern_lib processRusage (pkg : NPackage __name__) := buildProcessRusageLib pkg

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
