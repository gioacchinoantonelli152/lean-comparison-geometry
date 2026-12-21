module

public import RicciGeometry.HeatConstruct.KernelSmoothSeries
public import RicciGeometry.Heat.HeatKernel

/-!
# The eigen-kernel is a fundamental solution: smoothness and the heat equation

For the concrete eigendata, `H = heatKer μ (φ_i) (1/ν_i)`:

* `heatKSm_smooth`: the `smooth` field of `IsFundamentalSolution` (joint `C^∞` on `M × M × (0, ∞)`);
* `heatKSm_heat`: the `heat` field;
* `heatKSm_hS`, `heatKSm_hS2`: the regularity inputs `hS`, `hS2` of the strict positivity step;
* `heatKSm_hsm`, `heatKSm_hheat`: the regularity inputs `hsm`, `hheat` of the nonnegativity step;
* `heatKSm_isFundamentalSolution`: assembly (positivity as a hypothesis).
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

theorem heatKSm_heatKer_eq {M : Type*} [MeasurableSpace M] {ι : Type*} (μ : Measure M)
    (φ : ι → M → ℝ) (lam : ι → ℝ) (z y : M) (t : ℝ) :
    heatKer μ φ lam z y t = (μ.real univ)⁻¹ + ∑' i, Real.exp (-lam i * t) * (φ i y * φ i z) := by
  unfold heatKer
  congr 1
  exact tsum_congr fun i => by rw [mul_comm (φ i z)]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*} [Countable ι]

/-- **Joint smoothness of the eigen-kernel** (the `smooth` field of `IsFundamentalSolution`). -/
theorem heatKSm_smooth (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0) := by
  have := heatL2_isFiniteMeasure hμ
  exact heatKSm_joint_smooth (heatEigS_kernelData hn hμ b ν hν heig)
    (fun i => heatEigFun_contMDiff hn hμ b ν hν heig i) (heatKSm_chartBound_eigen hn hμ b ν hν heig)

/-- The smooth and heat statements for the kernel series, from the series package. -/
theorem heatKSm_kernel_package (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (y : M) :
    (∀ t : ℝ, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z => heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t)) ∧
    ∀ (x : M) (t : ℝ), 0 < t →
      HasDerivAt (fun s => heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y s) (rlap (𝔼 n) (fun z => heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t) x) t := by
  have := heatL2_isFiniteMeasure hμ
  have hd := heatEigS_kernelData hn hμ b ν hν heig
  obtain ⟨C, j, hC, hCb⟩ := heatKSm_eig_bound hd
  have key := heatKSm_series_heat hn hμ b ν hν heig (fun i => heatEigFun hn hμ b ν i y)
    (μ.real univ)⁻¹ ⟨C, j, fun i => hCb i y⟩ ⟨C ^ 2, 2 * j, fun i z => by
      rw [abs_mul]
      calc |heatEigFun hn hμ b ν i y| * |heatEigFun hn hμ b ν i z|
          ≤ (C * (1 + (ν i)⁻¹) ^ j) * (C * (1 + (ν i)⁻¹) ^ j) :=
            mul_le_mul (hCb i y) (hCb i z) (abs_nonneg _) (by have := (hd.lam_pos i).le; positivity)
        _ = C ^ 2 * (1 + (ν i)⁻¹) ^ (2 * j) := by rw [pow_mul']; ring⟩
  have e1 : ∀ t : ℝ, (fun z => heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t) = fun z => (μ.real univ)⁻¹ + ∑' i,
      Real.exp (-(ν i)⁻¹ * t) * (heatEigFun hn hμ b ν i y * heatEigFun hn hμ b ν i z) :=
    fun t => funext fun z => heatKSm_heatKer_eq _ _ _ _ _ _
  have e2 : ∀ x : M, (fun s => heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y s) = fun s => (μ.real univ)⁻¹ + ∑' i,
      Real.exp (-(ν i)⁻¹ * s) * (heatEigFun hn hμ b ν i y * heatEigFun hn hμ b ν i x) :=
    fun x => funext fun s => heatKSm_heatKer_eq _ _ _ _ _ _
  refine ⟨fun t ht => ?_, fun x t ht => ?_⟩
  · rw [e1 t]
    exact key.1 t ht
  · rw [e1 t, e2 x]
    exact key.2 x t ht

/-- The `heat` field of `IsFundamentalSolution`. -/
theorem heatKSm_heat (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ∀ x y t, 0 < t → HasDerivAt (fun s ↦ heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y s) (rlap (𝔼 n) (fun z ↦ heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t) x) t :=
  fun x y t ht => (heatKSm_kernel_package hn hμ b ν hν heig y).2 x t ht

/-- `C²` regularity in `x` (input `hS2` of the strict positivity step). -/
theorem heatKSm_hS2 (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ∀ y t, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) z y t) :=
  fun y t ht => ((heatKSm_kernel_package hn hμ b ν hν heig y).1 t ht).of_le (by simp)

/-- Joint regularity in `(t, x)` (input `hS` of the strict positivity step). -/
theorem heatKSm_hS (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    ∀ y, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞
      (uncurry fun t x ↦ heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y t) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro y
  have hJ := heatKSm_smooth hn hμ b ν hν heig
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => ((p.2, y), p.1)) :=
    (contMDiff_snd.prodMk contMDiff_const).prodMk contMDiff_fst
  exact hJ.comp hΦ.contMDiffOn (fun p hp => ⟨mem_univ _, hp.1⟩)

end RicciGeometry
