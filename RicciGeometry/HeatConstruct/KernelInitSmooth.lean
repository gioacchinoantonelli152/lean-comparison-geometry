module

public import RicciGeometry.HeatConstruct.KernelInitSmoothAbs
public import RicciGeometry.HeatConstruct.EigenSmoothKernel
public import RicciGeometry.HeatConstruct.SpectralInj
public import IntermediateCurvature.Splitting.Hessian

/-!
# Initial condition for smooth functions

On a closed connected Riemannian manifold, for the eigendata `heatEigS_kernelData` and smooth `ψ`:
`∫ H(x, y, t) ψ(x) dμ(x) → ψ(y)` as `t → 0⁺`, for every `y`.  The iterates `Δ^m ψ` are smooth and,
by Green's identity (`integral_mul_rlap_comm`) and `Δφ_i = -λ_i φ_i`,
`∫ Δ^{m+1}ψ φ_i = -λ_i ∫ Δ^m ψ φ_i`; the abstract part (`heatKInit_initial_abs`) does the rest.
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
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*}

/-- The iterated Laplacians of a smooth function are smooth. -/
theorem heatKInit_iter_smooth {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ) (m : ℕ) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ((rlap (𝔼 n))^[m] ψ) := by
  induction m with
  | zero => exact hψ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact heatSpec_contMDiff_rlap ih

/-- Green's identity against an eigenfunction. -/
theorem heatKInit_green (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (i : ι) :
    ∫ x, rlap (𝔼 n) f x * heatEigFun hn hμ b ν i x ∂μ =
      -(ν i)⁻¹ * ∫ x, f x * heatEigFun hn hμ b ν i x ∂μ := by
  have hφ := heatEigFun_contMDiff hn hμ b ν hν heig i
  have hc := integral_mul_rlap_comm hμ (hf.of_le (by simp)) (hφ.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ x, rlap (𝔼 n) f x * heatEigFun hn hμ b ν i x ∂μ =
      ∫ x, heatEigFun hn hμ b ν i x * rlap (𝔼 n) f x ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [e1, ← hc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [heatEigFun_rlap hn hμ b ν hν heig i x]
  ring

/-- **Initial condition for smooth functions**: for every smooth `ψ` on the closed connected
manifold and every `y`, `∫ H(x, y, t) ψ(x) dμ(x) → ψ(y)` as `t → 0⁺`, where `H` is the heat-kernel
series of the eigendata `heatEigS_kernelData`. -/
theorem heatKInit_initial [Countable ι] (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) {ψ : M → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ) (y : M) :
    Tendsto (fun t : ℝ ↦ ∫ x, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i))
      (fun i ↦ (ν i)⁻¹) x y t * ψ x ∂μ) (𝓝[>] 0) (𝓝 (ψ y)) := by
  haveI := heatL2_isFiniteMeasure hμ
  haveI := heatL2_isOpenPosMeasure hμ
  have hd := heatEigS_kernelData hn hμ b ν hν heig
  have := heatKInit_initial_abs (ψs := fun m ↦ (rlap (𝔼 n))^[m] ψ) hd
    (fun m ↦ (heatKInit_iter_smooth hψ m).continuous)
    (fun m i ↦ by
      have := heatKInit_green hn hμ b ν hν heig (heatKInit_iter_smooth hψ m) i
      simpa [Function.iterate_succ_apply'] using this) y
  simpa using this

/-- The `initial` field of `IsHeatKernel`, for the heat kernel series. -/
theorem heatKInit_initial_field [Countable ι] (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ∀ y (ψ : M → ℝ), ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun t : ℝ ↦ ∫ x, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i))
        (fun i ↦ (ν i)⁻¹) x y t * ψ x ∂μ) (𝓝[>] 0) (𝓝 (ψ y)) :=
  fun y _ hψ _ ↦ heatKInit_initial hn hμ b ν hν heig hψ y

end RicciGeometry
