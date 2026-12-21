module

public import RicciGeometry.HeatConstruct.KernelSmoothFinal
public import RicciGeometry.HeatConstruct.KernelInitSmooth

/-!
# Solutions with smooth initial data and the fundamental-solution assembly

For smooth `ψ`, `u(x, t) = ∫ H(x, y, t) ψ(y) dμ(y) = avg ψ + ∑ e^{-λ_i t} c_i φ_i(x)` with
`c_i = ∫ φ_i ψ` is `C^∞` in `x` and satisfies the heat equation (inputs `hsm`, `hheat` of the
nonnegativity step), and `heatKSm_isFundamentalSolution` assembles `IsFundamentalSolution`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*} [Countable ι]

/-- The expansion of `u = ∫ H ψ` together with the series package. -/
theorem heatKSm_sol_package (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) {ψ : M → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ) :
    (∀ t : ℝ, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞
      (fun z => ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ)) ∧
    ∀ (x : M) (t : ℝ), 0 < t →
      HasDerivAt (fun s => ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y s * ψ y ∂μ)
        (rlap (𝔼 n) (fun z => ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ) x) t := by
  have := heatL2_isFiniteMeasure hμ
  have hd := heatEigS_kernelData hn hμ b ν hν heig
  obtain ⟨C, j, hC, hCb⟩ := heatKSm_eig_bound hd
  obtain ⟨Bψ, hBψ⟩ := (isCompact_univ).exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hB : ∀ z, |ψ z| ≤ |Bψ| := fun z => by
    have := hBψ z (mem_univ z)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  set a : ι → ℝ := fun i => ∫ y, heatEigFun hn hμ b ν i y * ψ y ∂μ with ha
  set c₀ : ℝ := (μ.real univ)⁻¹ * ∫ y, ψ y ∂μ with hc₀
  have hexp : ∀ z (t : ℝ), 0 < t → ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ = c₀ + ∑' i,
      Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i z) := by
    intro z t ht
    rw [heatKer_integral_mul hd ht z hψ.continuous hB]
    congr 1
    exact tsum_congr fun i => by rw [ha]; ring
  have hab : ∀ i, |a i| ≤ Real.sqrt (∫ y, ψ y ^ 2 ∂μ) := fun i => by
    refine Real.abs_le_sqrt ?_
    have := heatKInit_bessel hd hψ.continuous i
    have e : a i = ∫ y, ψ y * heatEigFun hn hμ b ν i y ∂μ :=
      integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    rw [e]
    exact this
  have ha1 : ∃ (A : ℝ) (k : ℕ), ∀ i, |a i| ≤ A * (1 + (ν i)⁻¹) ^ k :=
    ⟨Real.sqrt (∫ y, ψ y ^ 2 ∂μ), 0, fun i => by rw [pow_zero, mul_one]; exact hab i⟩
  have ha2 : ∃ (A : ℝ) (k : ℕ), ∀ i z,
      |a i * heatEigFun hn hμ b ν i z| ≤ A * (1 + (ν i)⁻¹) ^ k :=
    ⟨Real.sqrt (∫ y, ψ y ^ 2 ∂μ) * C, j, fun i z => by
      rw [abs_mul]
      calc |a i| * |heatEigFun hn hμ b ν i z|
          ≤ Real.sqrt (∫ y, ψ y ^ 2 ∂μ) * (C * (1 + (ν i)⁻¹) ^ j) :=
            mul_le_mul (hab i) (hCb i z) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by ring⟩
  obtain ⟨hs, hh⟩ := heatKSm_series_heat hn hμ b ν hν heig a c₀ ha1 ha2
  refine ⟨fun t ht => ?_, fun x t ht => ?_⟩
  · have e : (fun z => ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ) = fun z => c₀ + ∑' i,
        Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i z) :=
      funext fun z => hexp z t ht
    rw [e]
    exact hs t ht
  · have e : (fun z => ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ) = fun z => c₀ + ∑' i,
        Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i z) :=
      funext fun z => hexp z t ht
    rw [e]
    refine (hh x t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hexp x s hs

/-- Input `hsm` of the nonnegativity step. -/
theorem heatKSm_hsm (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ t, 0 < t →
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ) :=
  fun ψ hψ t ht => ((heatKSm_sol_package hn hμ b ν hν heig hψ).1 t ht).of_le (by simp)

/-- Input `hheat` of the nonnegativity step. -/
theorem heatKSm_hheat (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ x, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y s * ψ y ∂μ)
        (rlap (𝔼 n) (fun z ↦ ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ) x) t :=
  fun ψ hψ x t ht => (heatKSm_sol_package hn hμ b ν hν heig hψ).2 x t ht

/-- **The eigen-kernel is a positive fundamental solution**, given its positivity: all other fields
(joint smoothness, heat equation, initial condition) are proved. -/
theorem heatKSm_isFundamentalSolution (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i)
    (hpos : ∀ x y t, 0 < t → 0 < heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y t) :
    IsFundamentalSolution n μ (heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹)) :=
  ⟨heatKSm_smooth hn hμ b ν hν heig, hpos, heatKSm_heat hn hμ b ν hν heig,
    heatKInit_initial_field hn hμ b ν hν heig⟩

end RicciGeometry
