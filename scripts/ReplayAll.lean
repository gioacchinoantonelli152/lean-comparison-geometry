import Lean.CoreM
import Lean.Replay
open Lean

/-!
# Kernel replay of every project constant, in one process

`leanchecker M` replays one module against the environment of its imports. Doing that for each of the
~1,340 project modules costs a full environment load per module (about 17 hours on a laptop). This script
does the same check once:

1. it reads the compiled data of every module in the import closure of the given roots that belongs to this
   release (`RicciGeometry*`, `RicciGeometryExamples*`, the vendored `IntermediateCurvature*` and
   `ReifenbergCheegerColding*`, and `CatalogueBridges`), using the most complete (private) level of each `.olean`;
2. it builds the environment of the **upstream** modules they import (Mathlib, Batteries, …) only;
3. it adds the union of all project constants to that environment through `Environment.replay`, which re-checks
   each constant with the kernel (dependencies first) and fails on any rejection.

The code follows `replayFromImports` of the pinned toolchain's `LeanChecker.lean`. Upstream (Mathlib) constants
are taken from their `.olean` files and are not re-checked here; `lake check` does that.

Run after `lake build`:
`lake env lean --run scripts/ReplayAll.lean RicciGeometry RicciGeometryExamples CatalogueBridges`
-/

def isProject (m : Name) : Bool :=
  [`RicciGeometry, `RicciGeometryExamples, `IntermediateCurvature, `ReifenbergCheegerColding,
    `CatalogueBridges].any (·.isPrefixOf m)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut todo : Array Name := (args.map String.toName).toArray
  let mut seen : NameSet := {}
  let mut baseSeen : NameSet := {}
  let mut baseImports : Array Import := #[]
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut nModules := 0
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let mFile ← findOLean m
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if (← pFile.pathExists) then
        fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    if hp : parts.size = 0 then
      throw <| IO.userError s!"failed to read module data of {m}"
    else
      let (mod, _) := parts[0]
      for i in mod.imports do
        if isProject i.module then
          todo := todo.push i.module
        else if !baseSeen.contains i.module then
          baseSeen := baseSeen.insert i.module
          baseImports := baseImports.push i
      let last := parts[parts.size - 1].1
      for name in last.constNames, ci in last.constants do
        newConstants := newConstants.insert name ci
      nModules := nModules + 1
  IO.println s!"REPLAY_ALL modules={nModules} upstream_imports={baseImports.size} constants={newConstants.size}"
  let (_, s) ← importModulesCore baseImports |>.run
  let env ← finalizeImport s baseImports {} 0 false false (isModule := true)
  let t0 ← IO.monoMsNow
  discard <| env.toKernelEnv.replay newConstants
  let t1 ← IO.monoMsNow
  IO.println s!"REPLAY_ALL_OK modules={nModules} constants={newConstants.size} seconds={(t1 - t0) / 1000}"
  return 0
