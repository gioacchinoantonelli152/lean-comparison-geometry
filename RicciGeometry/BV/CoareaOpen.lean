module

public import RicciGeometry.BV.CoareaOpenLe
public import RicciGeometry.BV.CoareaOpenGe

/-!
# Coarea formula on open sets for every `f ∈ L¹_loc` (Theorem 6.10)

`tvOpen_eq_lintegral_perimeterIn`: for `A` open and `f ∈ L¹_loc(M)` (connected `M`, Riemannian volume `μ`, no
completeness, no `BV_loc` hypothesis),
`|Df|(A) = ∫⁻ t, P({f > t}, A) dt`.
Both inequalities are proved for a measurable representative (`CoareaOpenLe.lean`, `CoareaOpenGe.lean`); the
reduction is by `tvOpen_congr_ae` and `perimeterIn_congr_ae`. The companion `measurable_perimeterIn_levelSets`
(`CoareaMeasurable.lean`) shows that the integrand is Borel measurable.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A : Set M}

/-- **Coarea formula on open sets** (Theorem 6.10, open-set form, for every `f ∈ L¹_loc`):
`|Df|(A) = ∫ P({f > t}, A) dt`. -/
theorem tvOpen_eq_lintegral_perimeterIn (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A = ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  have hg : Measurable (hfm.mk f) := hfm.measurable_mk
  have hfg : f =ᵐ[μ] hfm.mk f := hfm.ae_eq_mk
  have hgli : LocallyIntegrable (hfm.mk f) μ :=
    locallyIntegrableOn_univ.1 ((locallyIntegrableOn_univ.2 hf).congr
      (by simpa [Measure.restrict_univ] using hfg))
  have h1 : tvOpen n μ f A = tvOpen n μ (hfm.mk f) A := tvOpen_congr_ae (ae_restrict_of_ae hfg)
  have h2 : ∀ t : ℝ, perimeterIn n μ {x | t < f x} A = perimeterIn n μ {x | t < hfm.mk f x} A :=
    fun t ↦ by
      refine perimeterIn_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfg] with x hx
      simp [hx]
  rw [h1]
  simp_rw [h2]
  exact le_antisymm (tvOpen_le_lintegral_perimeterIn_of_measurable hμ hA hg hgli)
    (lintegral_perimeterIn_le_tvOpen_of_measurable hμ hA hg)

end RicciGeometry
