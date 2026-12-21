module

public import Batteries.Tactic.Alias
public import RicciGeometry.GromovHausdorff.Distance
public import ReifenbergCheegerColding.Frozen.GigliVioloTheorem12

/-!
# Interior metric Reifenberg theorem (interface)

Cheeger–Colding's metric Reifenberg theorem in the formulation of Gigli–Violo (Theorem 1.2),
at unit scale, with closeness measured by `ghEDist` between **open** balls. Source:
`reifenberg_cheeger_colding` at `83231d8c` (the scaled form and the interior stability theorem
of the later extension branch are not available at this pin; see `ROADMAP.md`).
-/

public section

namespace RicciGeometry

/-- **Metric Reifenberg theorem** (Cheeger–Colding; Gigli–Violo Theorem 1.2), unit scale. -/
alias reifenberg_interior := ReifenbergCheegerColding.gigliViolo_theorem_1_2

end RicciGeometry
