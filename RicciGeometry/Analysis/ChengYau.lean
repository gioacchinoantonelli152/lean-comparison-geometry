module

public import Batteries.Tactic.Alias
public import RicciGeometry.Curvature
public import IntermediateCurvature.Analysis.Gradient
public import IntermediateCurvature.Analysis.LaplacianComparison

/-!
# Gradient, Laplacian and the Cheng–Yau estimate (interface)

Conventions: `IntermediateCurvature.rgrad f x` is the Riemannian gradient (the vector dual to
`df_x`), `IntermediateCurvature.rlap E f = div (grad f)` (analyst's sign, `Δ = tr Hess`).
The Cheng–Yau constant `IntermediateCurvature.cyConst` involves the unspecified witness
`IntermediateCurvature.cyB`. Source: `intermediate_curvature` at `66f98e17`.
-/

public section

namespace RicciGeometry

/-- **Cheng–Yau gradient estimate** for positive harmonic functions on balls. -/
alias chengYau := IntermediateCurvature.chengYau

end RicciGeometry
