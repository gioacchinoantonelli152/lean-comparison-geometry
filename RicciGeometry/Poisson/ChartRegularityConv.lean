module

public import IntermediateCurvature.PDE.Poisson4
public import RicciGeometry.Poisson.Variational

/-!
# Chart convergence for closed Poisson sequences

`IsClosedPoissonSeq.chart_conv`: the convergence statements of `IsPoissonSeq.chart_conv`
(IC `PDE/Poisson2`), proved verbatim (they use only the smoothness and Cauchy fields; compact
support is automatic on a closed manifold).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Convergence in the chart, on a compact subset `K` of the chart target. -/
theorem IsClosedPoissonSeq.chart_conv [CompactSpace M] (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    {C : ℝ} {φ : ℕ → M → ℝ} (hD : IsClosedPoissonSeq (n := n) μ f C φ) (hC : 0 ≤ C) (x₀ : M)
    {K : Set (𝔼 n)} (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    (∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) ∧
    MemLp (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm - limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) atTop
      (𝓝 0) ∧
    (∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K)) ∧
    MemLp (chartGradLim x₀ φ) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) - chartGradLim x₀ φ) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    (∀ᵐ y ∂(volume.restrict K), Tendsto (fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) atTop
      (𝓝 (chartGradLim x₀ φ y))) := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hKT
  obtain ⟨c₀, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hKT
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hKm := hK.measurableSet
  have hgT : ∀ k, ContDiffOn ℝ ∞ (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    contDiffOn_comp_extChartAt_symm (hD.1 k) x₀
  have hgradT : ∀ k, ContinuousOn (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    continuousOn_gradient hTo ((hgT k).of_le (by simp))
  have htest : ∀ k l, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ k - φ l) ∧ HasCompactSupport (φ k - φ l) :=
    fun k l ↦ ⟨(hD.1 k).sub (hD.1 l), HasCompactSupport.of_compactSpace _⟩
  -- values
  have hval := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (a := C / d)
    (fun k ↦ ((hgT k).continuousOn.mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgT k).continuousOn.sub (hgT l).continuousOn).mono hKT).norm.pow 2
      |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_sq_le hμ x₀ hK hKT hd (htest k l).1 (htest k l).2
      have h2 := hD.2.2.1 N k l hk hl
      have h3 : d * ∫ y in K, ‖(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y - (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤
          C * (1 / 4 : ℝ) ^ N := by
        exact le_trans h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      linarith)
  have hmemv : ∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) := fun k ↦
    memLp_two_of_continuousOn hK ((hgT k).continuousOn.mono hKT)
  -- gradients
  have hgrad := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (a := 1 / (c₀ * d))
    (fun k ↦ ((hgradT k).mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgradT k).sub (hgradT l)).mono hKT).norm.pow 2 |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_grad_sq_le hμ x₀ hK hKT hd0.le hd hc (htest k l).1 (htest k l).2
      have h2 := hD.2.2.2.1 N k l hk hl
      have heq : ∫ y in K, c₀ * ‖gradient ((φ k - φ l) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 =
          c₀ * ∫ y in K, ‖gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y - gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hKm fun y hy ↦ ?_
        have hdk := ((hgT k).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        have hdl := ((hgT l).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        rw [← gradient_sub_apply hdk hdl]
        rfl
      rw [heq] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith)
  have hmemg : ∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K) := fun k ↦
    memLp_two_of_continuousOn hK ((hgradT k).mono hKT)
  refine ⟨hmemv, ?_, hval.2, hmemg, ?_, hgrad.2, hgrad.1⟩
  · exact memLp_of_tendsto_eLpNorm hmemv
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemv k).aestronglyMeasurable) hval.1) hval.2
  · exact memLp_of_tendsto_eLpNorm hmemg
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemg k).aestronglyMeasurable) hgrad.1) hgrad.2

end RicciGeometry
