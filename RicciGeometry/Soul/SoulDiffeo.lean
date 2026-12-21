module

public import RicciGeometry.Soul.Tube
public import RicciGeometry.Soul.Scattering
public import RicciGeometry.Soul.SoulNoCrit

/-!
# Theorem 13.1 complete: the soul and `M ≅ νS`

* `isDiffeomorphicToNormalBundle_of_noCriticalPoints` -- the isotopy lemma: for a nonempty compact
  embedded submanifold `S` with no critical point of `d(·, S)` outside `S`, `M ≅ νS`
  (tube data from `exists_tubeData`, then the scattering map);
* `soul_theorem` -- Theorem 13.1 (Cheeger-Gromoll): the soul, with `M ≅ νS`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Isotopy lemma**: a nonempty compact embedded submanifold `S` such that `d(·, S)` has no
critical point outside `S` has `M ≅ νS`. -/
theorem isDiffeomorphicToNormalBundle_of_noCriticalPoints {k : ℕ} {S : Set M}
    (hne : S.Nonempty) (hS : IsCompact S) (hSe : IsEmbeddedSubmanifold (n := n) k S)
    (hcrit : NoCriticalPointsOfDist (n := n) S) :
    IsDiffeomorphicToNormalBundle (n := n) k S := by
  obtain ⟨ε, V, h⟩ := exists_tubeData hS hSe
  exact isDiffeomorphicToNormalBundle_of_noCriticalPoints_of_tubeData h hne hS hcrit

/-- **Theorem 13.1** (Cheeger-Gromoll, p. 70): the soul, with `M ≅ νS`. -/
theorem soul_theorem (hnc : ¬ CompactSpace M) (hK : NonnegSectionalCurvature n M) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S ∧ IsDiffeomorphicToNormalBundle (n := n) k S := by
  obtain ⟨S, hS, hc, k, hk, hSe, hg, hconv, hcrit⟩ := exists_soul_noCriticalPoints hnc hK
  exact ⟨S, hS, hc, k, hk, hSe, hg, hconv,
    isDiffeomorphicToNormalBundle_of_noCriticalPoints hc.nonempty hS hSe hcrit⟩

end RicciGeometry
