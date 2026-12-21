module

public import RicciGeometry.BV.LipschitzVariation
public import RicciGeometry.BV.GradientBound
public import RicciGeometry.BV.DeGiorgiLetta

/-!
# `|Df| = |∇f| m` on Borel sets for locally Lipschitz `f` (measure form)

For `f ∈ Lip_loc(M)` the measure `ν := |∇f| μ` is locally finite (local gradient bound
`norm_rgrad_le_of_lipschitzOnWith`), hence outer regular on the σ-compact metrizable space `M`; therefore
`ν B = inf_{A ⊇ B open} ν A = inf_{A ⊇ B open} |Df|(A) = tvBorel f B`, by the open-set form
`tvOpen_eq_lintegral_norm_rgrad`.  No `BV_loc` hypothesis is needed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A B : Set M}

/-- The measure `|∇f| μ` of a locally Lipschitz function is locally finite. -/
theorem isLocallyFiniteMeasure_withDensity_norm_rgrad (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : LocallyLipschitz f) :
    IsLocallyFiniteMeasure
      (μ.withDensity fun x ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨K, U, hU, hKU⟩ := hf y
  obtain ⟨s, hs, hsfin⟩ := (IsLocallyFiniteMeasure.finiteAtNhds y : μ.FiniteAtFilter (𝓝 y))
  set W : Set M := interior (U ∩ s) with hW
  have hWo : IsOpen W := isOpen_interior
  have hyW : y ∈ W := mem_interior_iff_mem_nhds.2 (inter_mem hU hs)
  refine ⟨W, hWo.mem_nhds hyW, ?_⟩
  rw [withDensity_apply _ hWo.measurableSet]
  calc ∫⁻ x in W, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ ≤ ∫⁻ x in W, (K : ℝ≥0∞) ∂μ := by
        refine setLIntegral_mono' hWo.measurableSet fun x hx ↦ ?_
        have hxU : U ∈ 𝓝 x := by
          have : x ∈ interior (U ∩ s) := hx
          exact mem_of_superset (hWo.mem_nhds hx) ((interior_mono inter_subset_left).trans
            interior_subset)
        have := norm_rgrad_le_of_lipschitzOnWith (n := n) hxU hKU
        calc ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ≤ ENNReal.ofReal (K : ℝ) :=
              ENNReal.ofReal_le_ofReal this
          _ = K := ENNReal.ofReal_coe_nnreal
    _ = K * μ W := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
        (lt_of_le_of_lt (measure_mono (interior_subset.trans inter_subset_right)) hsfin)

/-- **By-product of Theorem 6.10 (measure form).** For `f ∈ Lip_loc(M)` and `B` Borel,
`|Df|(B) = ∫_B |∇f| dm`. -/
theorem tvBorel_eq_setLIntegral (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : LocallyLipschitz f) (hB : MeasurableSet B) :
    tvBorel n μ f B = ∫⁻ x in B, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_withDensity_norm_rgrad hμ hf
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ with hν
  rw [← withDensity_apply _ hB, Set.measure_eq_iInf_isOpen B ν]
  refine iInf_congr fun U ↦ ?_
  rw [iInf_comm]
  refine iInf_congr fun hBU ↦ iInf_congr fun hU ↦ ?_
  rw [withDensity_apply _ hU.measurableSet,
    tvOpen_eq_lintegral_norm_rgrad hμ hU hf.locallyLipschitzOn]

end RicciGeometry
