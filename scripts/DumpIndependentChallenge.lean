import IndependentLectures.Challenge
open Lean Elab Command

/-! Dump of the declarations `IndependentLectures.*` (theorems: type and axioms; definitions: type and value), for
`scripts/compare_challenges.py`. Run: `lake env lean scripts/DumpIndependentChallenge.lean` -/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if (`IndependentLectures).isPrefixOf c && !c.isInternal && !(`IndependentLectures.Bridge).isPrefixOf c then
      names := names.push c
  for c in names.qsort (fun a b => a.toString < b.toString) do
    let ci := (env.find? c).get!
    match ci with
    | .thmInfo _ =>
      let axs ← liftCoreM (Lean.collectAxioms c)
      let axStr := ",".intercalate (axs.toList.map toString |>.mergeSort (· ≤ ·))
      IO.println s!"DUMP {c} kind=thm typehash={ci.type.hash} axioms=[{axStr}]"
      IO.println s!"TYPE {c} {ci.type}"
    | .defnInfo d =>
      IO.println s!"DEF {c} {ci.type} := {d.value}"
    | _ => pure ()
