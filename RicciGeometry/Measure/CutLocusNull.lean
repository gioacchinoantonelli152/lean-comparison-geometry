module

public import RicciGeometry.Measure.Prop65
public import IntermediateCurvature.Geometry.PolarCoordinates2

/-!
# Lemma 6.6: the cut locus is null

Lecture notes, Lemma 6.6 (p. 32), with `Cut(p) := M ∖ exp_p(seg°(p))` (Definition 3.1, p. 11).
Reading: `M` complete and connected (author's convention), `n ≥ 1`; `seg°(p)` is
`IC.segInt` (radial interior of the segment domain, which also contains `0`).

* `lemma_6_6`: `μ (M ∖ exp_p(seg°(p))) = 0` for a Riemannian volume `μ`;
* `lemma_6_6_hausdorff`: the same for `m = Hⁿ_{d_g}` (`notesVolume n M`, Definition 6.3).

Proof: by Hopf–Rinow `M = exp_p(segDom)`, so `M ∖ exp_p(segInt) ⊆ exp_p(segDom ∖ segInt)`, which is
`μ`-null (`IC.measure_expMap_segDom_diff_segInt`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Lemma 6.6** (p. 32). For `n ≥ 1`, a complete connected Riemannian `n`-manifold `M` with
Riemannian volume `μ` and `p ∈ M`, `μ (Cut(p)) = 0`, where
`Cut(p) = M ∖ exp_p(seg°(p))`. -/
theorem lemma_6_6 (_hn : n ≠ 0) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    μ (Set.univ \ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' segInt (𝔼 n) p) = 0 := by
  refine measure_mono_null ?_ (measure_expMap_segDom_diff_segInt hμ p)
  rintro q ⟨-, hq⟩
  obtain ⟨v, hv, rfl⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) p q
  exact ⟨v, ⟨hv, fun hvI ↦ hq ⟨v, hvI, rfl⟩⟩, rfl⟩

/-- **Lemma 6.6** for the normalized Hausdorff measure `m = Hⁿ_{d_g}` of Definition 6.3
(Proposition 6.5(1)): `m (Cut(p)) = 0`. -/
theorem lemma_6_6_hausdorff (_hn : n ≠ 0) (p : M) :
    notesVolume n M
        (Set.univ \ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' segInt (𝔼 n) p) = 0 :=
  lemma_6_6 _hn isRiemannianVolume_notesVolume p

end RicciGeometry
