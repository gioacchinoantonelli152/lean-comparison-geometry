import RicciGeometry
import RicciGeometryExamples
import CatalogueBridges
open Lean Elab Command

/-!
# Whole-library axiom audit

Walks every constant declared in the modules of this release: `RicciGeometry.*`, `RicciGeometryExamples.*`, the
vendored `IntermediateCurvature.*` and `ReifenbergCheegerColding.*`, and `CatalogueBridges`. It follows types,
values, constructors and recursor rules, and prints the union of the axioms reached. Expected output:
`SWEEP axioms=[propext, Classical.choice, Quot.sound]` (in any order), with `unresolved=0`.

Run after `lake build`:  `lake env lean scripts/AxiomAudit.lean`
-/

/-- Union of the axioms reachable (through types, values, constructors and recursor rules) from `roots`;
also the number of reached theorems whose body is unavailable (must be 0 for the sweep to be meaningful). -/
def axiomSweep (env : Environment) (roots : Array Name) : NameSet × Nat × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut noBody := 0
  let mut stack : Array Name := roots
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let mut deps : Array Name := #[]
    match env.find? c with
    | some (.axiomInfo _) => axs := axs.insert c
    | some ci =>
      deps := deps ++ ci.type.getUsedConstants
      match ci with
      | .thmInfo v => deps := deps ++ v.value.getUsedConstants
      | .defnInfo v => deps := deps ++ v.value.getUsedConstants
      | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants
      | .inductInfo v => deps := deps ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do deps := deps ++ r.rhs.getUsedConstants
      | _ => pure ()
    | none => noBody := noBody + 1
    for d in deps do
      if !seen.contains d then stack := stack.push d
  return (axs, seen.size, noBody)

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut nthm := 0
  for (c, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if (`RicciGeometry).isPrefixOf m || (`RicciGeometryExamples).isPrefixOf m || (`IntermediateCurvature).isPrefixOf m ||
          (`ReifenbergCheegerColding).isPrefixOf m || m == `CatalogueBridges then
        roots := roots.push c
        if ci matches .thmInfo _ then nthm := nthm + 1
    | none => pure ()
  let (axs, nseen, noBody) := axiomSweep env roots
  IO.println s!"SWEEP roots={roots.size} theorems={nthm} reached={nseen} unresolved={noBody}"
  IO.println s!"SWEEP axioms={axs.toList}"
  -- per-root offenders (only if something outside the standard three appears)
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  if axs.toList.any (fun a => !std.contains a) then
    for r in roots do
      let (a, _, _) := axiomSweep env #[r]
      if a.toList.any (fun x => !std.contains x) then IO.println s!"OFFENDER {r} {a.toList}"
  -- cross-check with Lean's own collectAxioms on a sample of registered theorems
  for n in [``RicciGeometry.exists_isHeatKernel_closed, ``RicciGeometry.hodgeRepresentativeInput_holds,
      ``RicciGeometry.closedPoissonInput_holds, ``RicciGeometry.li_yau_gaussian_closed,
      ``RicciGeometry.heatKernelInput_holds, ``RicciGeometry.li_yau_gaussian_minimal_holds,
      ``RicciGeometry.minHeatKer_mass_eq_one] do
    let a ← liftCoreM (Lean.collectAxioms n)
    let (b, _, _) := axiomSweep env #[n]
    IO.println s!"XCHECK {n} collectAxioms={a.toList} sweep={b.toList}"
