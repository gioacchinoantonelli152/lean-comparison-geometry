module

public import RicciGeometry.Soul.DistBdConcave
public import RicciGeometry.Soul.GeodesicLocalMin
public import RicciGeometry.Soul.DimensionReduction
public import RicciGeometry.Soul.SoulExists

/-!
# The soul theorem, unconditional parts

Concavity of `ρ_C = d(·, bd C)` (Lemma 13.7, last
item), Lemma 13.8 (`dimension_reduction`) and Theorem 13.1, existence of the soul (`exists_soul`).
These are the `_of_facts` helpers with `DistBdConcaveFacts` discharged by
`distBdConcaveFacts_of_locallyMinimizing` and `geodesicsLocallyMinimizing`.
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

variable {C : Set M}

/-- 13.7, concavity. -/
theorem isConcaveOnSet_distRelBd (hK : NonnegSectionalCurvature n M) (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) :
    IsConcaveOnSet (n := n) C (distRelBd (n := n) C) :=
  distBdConcaveFacts_of_locallyMinimizing geodesicsLocallyMinimizing hK hne htc hcpt hbd

/-- **Lemma 13.8.** -/
theorem dimension_reduction (hK : NonnegSectionalCurvature n M) (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) :
    0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) h, (relBdSuperlevel (n := n) C t).Nonempty ∧
      IsCompact (relBdSuperlevel (n := n) C t) ∧
      IsTotallyConvex (n := n) (relBdSuperlevel (n := n) C t)) ∧
    (∀ t ∈ Ico (0 : ℝ) h, setDim (n := n) (relBdSuperlevel (n := n) C t) = setDim (n := n) C ∧
      relInt (n := n) (relBdSuperlevel (n := n) C t) =
        {x | x ∈ C ∧ t < distRelBd (n := n) C x}) ∧
    setDim (n := n) (relBdSuperlevel (n := n) C h) < setDim (n := n) C :=
  dimension_reduction_of_facts (isConcaveOnSet_distRelBd hK hne htc hcpt hbd) hne htc hcpt hbd hh

/-- **Theorem 13.1, existence of the soul.** -/
theorem exists_soul (hnc : ¬ CompactSpace M) (hK : NonnegSectionalCurvature n M) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S :=
  exists_soul_of_facts hnc hK fun _ hne htc hcpt hbd ↦
    isConcaveOnSet_distRelBd hK hne htc hcpt hbd

end RicciGeometry
