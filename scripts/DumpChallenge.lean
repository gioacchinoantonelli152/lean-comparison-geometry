import Challenge
open Lean Elab Command

/-! Prints, for every theorem named `Challenge.*` in the environment built from `Challenge`, the structural hash of its
kernel type, its axioms and its kind. `scripts/compare_challenges.py` compares the two dumps. This is the local
equivalent of `lake comparator` for machines without bubblewrap; `lake comparator` remains the reference check.
Run: `lake env lean scripts/DumpChallenge.lean > Challenge.dump` -/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if (`Challenge).isPrefixOf c && !c.isInternal then names := names.push c
  for c in names.qsort (fun a b => a.toString < b.toString) do
    let ci := (env.find? c).get!
    let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | _ => "other"
    let axs ← liftCoreM (Lean.collectAxioms c)
    let axStr := ",".intercalate (axs.toList.map toString |>.mergeSort (· ≤ ·))
    IO.println s!"DUMP {c} kind={kind} typehash={ci.type.hash} axioms=[{axStr}]"
    IO.println s!"TYPE {c} {ci.type}"
