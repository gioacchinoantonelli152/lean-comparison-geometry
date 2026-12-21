module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The covering (mod-2 degree) lemma as an explicit input

As ruled by the author (2026-11-29), the lower half of Theorem 16.18 (first part, Colding's volume
convergence, lecture notes p. 100) is stated **conditional** on an explicit covering-lemma
input.

`CoveringLemmaInput` is a **theorem-shaped hypothesis**: it is *exactly* the statement of the
covering lemma `ball_subset_image_of_odd_natCard_fiber` (route: parity of regular fibres via Sard in codimension one
and the boundary count of a compact one-dimensional level), universally quantified over the
dimension `n`, the manifold `M` (in a fixed universe `u`), the open set `U`, the map `u`, the centre
`y₀`, the regular value `y` and the radius `ρ`. It is a true theorem of differential topology;
results using it are *conditional*. Proving the lemma verbatim gives
`CoveringLemmaInput.{u}`.

Statement: let `M` be a (Hausdorff) smooth `n`-manifold without boundary, `U ⊆ M` open with compact
closure, `u : M → ℝⁿ` continuous on `closure U` and `C^∞` on `U`, with `u(frontier U)` disjoint
from the open ball `B_ρ(y₀)`. If some `y ∈ B_ρ(y₀)` is a regular value of `u` on `U` whose fibre
in `U` has odd (finite) cardinality, then `B_ρ(y₀) ⊆ u(U)`.

* `fiberOn U u y` — the fibre `{x ∈ U | u x = y}` as a subtype (`Nat.card` is `0` when infinite);
* `IsRegularValueOn U u y` — `mfderiv u x` is surjective at every `x ∈ U` with `u x = y`;
* **`CoveringLemmaInput`** — the covering lemma, as a `Prop`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- The fibre of `u` over `y` inside `U`, as a subtype (for regular and critical values alike). -/
def fiberOn (U : Set M) (u : M → 𝔼 n) (y : 𝔼 n) : Type _ :=
  {x : M // x ∈ U ∧ u x = y}

/-- `y` is a regular value of `u` on `U`: the manifold derivative of `u` is surjective at every
point of `U` mapped to `y` (vacuous if `y ∉ u '' U`). -/
def IsRegularValueOn (U : Set M) (u : M → 𝔼 n) (y : 𝔼 n) : Prop :=
  ∀ x ∈ U, u x = y → Function.Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x)

end Manifold

/-- **Covering lemma input** (theorem-shaped hypothesis; the
statement of `ball_subset_image_of_odd_natCard_fiber`).
For every `n`, every Hausdorff smooth `n`-manifold `M : Type u` without boundary, every open
`U ⊆ M` with compact closure, every `u : M → ℝⁿ` continuous on `closure U` and smooth on `U` with
`u(frontier U) ∩ B_ρ(y₀) = ∅`, and every regular value `y ∈ B_ρ(y₀)` of `u` on `U` with an odd
number of preimages in `U`: `B_ρ(y₀) ⊆ u(U)`. -/
def CoveringLemmaInput : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] (U : Set M) (u : M → 𝔼 n) (y₀ y : 𝔼 n) (ρ : ℝ),
    IsOpen U → IsCompact (closure U) → ContinuousOn u (closure U) →
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U →
    Disjoint (u '' frontier U) (Metric.ball y₀ ρ) →
    y ∈ Metric.ball y₀ ρ → IsRegularValueOn U u y →
    Odd (Nat.card (fiberOn U u y)) →
    Metric.ball y₀ ρ ⊆ u '' U

end RicciGeometry
