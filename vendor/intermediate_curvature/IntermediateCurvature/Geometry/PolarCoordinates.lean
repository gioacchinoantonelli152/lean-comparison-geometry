module

public import IntermediateCurvature.Geometry.JacobiRiccati
public import IntermediateCurvature.Analysis.Jacobi
public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Foundations.RiemannianVolumeChart
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Polar coordinates, part 1: the Riemannian volume in exponential coordinates

Setting: `M` modelled on `𝓘(ℝ, 𝔼 n)` with a Riemannian metric and a
measure `μ` satisfying the chart characterization `IsRiemannianVolume n M μ`.

* `expGram p v`: the Gram matrix `g(D exp_p(v) eᵢ, D exp_p(v) eⱼ)` of the images of the standard
  basis of `𝔼 n ≅ T_pM`; `√det (expGram p v)` is the density of `exp_p^* μ` with respect to
  Lebesgue measure on `𝔼 n` (`sqrt_det_expGram`: chain rule through any chart).
* **`measure_expMap_image`**: for a measurable `A ⊆ T_pM ≅ 𝔼 n` inside the domain of `exp_p`, on
  which `exp_p` is injective and whose image lies in one chart domain,
  `μ (exp_p '' A) = ∫⁻_A √det (expGram p v) dv` (change of variables
  `lintegral_image_eq_lintegral_abs_det_fderiv_mul` + the Gram transformation law).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local instance instNACGBilinPC : NormedAddCommGroup ((𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinPC : NormedSpace ℝ ((𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The Gram matrix `g(D exp_p(v) eᵢ, D exp_p(v) eⱼ)` (inner product of `T_{exp_p v}M`) of the images
of the standard basis of `𝔼 n ≅ T_pM` under the derivative of the exponential map. -/
def expGram (p : M) (v : 𝔼 n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p v)) _
    (dExp p v (stdVec i)) (dExp p v (stdVec j))

/-- **Chain rule for the exponential density**: in the chart at `x`,
`√det (expGram p v) = |det D(φ_x ∘ exp_p)(v)| · √det g^{(x)}(φ_x(exp_p v))`. -/
theorem sqrt_det_expGram {p x : M} {v : 𝔼 n}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ expDomain (𝔼 n) M)
    (hx : expMap (E := 𝔼 n) p v ∈ (chartAt (𝔼 n) x).source) :
    √(expGram p v).det =
      |(fderiv ℝ (fun u : 𝔼 n ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p u)) v).det| *
        √(chartGram x (extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p v))).det := by
  have hy : extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p v) ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source (by rw [extChartAt_source]; exact hx)
  have hG : expGram p v =
      (stdMatrix (fderiv ℝ (fun u : 𝔼 n ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p u)) v))ᵀ *
        chartGram x (extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p v)) *
        stdMatrix (fderiv ℝ (fun u : 𝔼 n ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p u)) v) := by
    ext i j
    have hi := fderiv_chart_expMap hv hx (stdVec i)
    have hj := fderiv_chart_expMap hv hx (stdVec j)
    rw [expGram, of_apply]
    refine (inner_eq_chartMetric hx _ _).trans ?_
    rw [← hi, ← hj, apply_single_eq_sum, apply_single_eq_sum]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mul_apply,
      transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chartGram_eq_chartMetric hy]
    ring
  rw [hG, sqrt_det_transpose_mul, det_stdMatrix]

variable [MeasurableSpace M] [BorelSpace M]

/-- **The Riemannian volume in exponential coordinates** (one chart): for a measurable
`A ⊆ T_pM ≅ 𝔼 n` in the domain of `exp_p`, with `exp_p` injective on `A` and `exp_p '' A` inside
the domain of the preferred chart at `x`,
`μ (exp_p '' A) = ∫⁻_A √det (expGram p v) dv`. -/
theorem measure_expMap_image {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p x : M)
    {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hdom : ∀ v ∈ A, (⟨p, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ expDomain (𝔼 n) M)
    (hx : ∀ v ∈ A, expMap (E := 𝔼 n) p v ∈ (chartAt (𝔼 n) x).source)
    (hinj : InjOn (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) A) :
    μ ((fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' A) =
      ∫⁻ v in A, ENNReal.ofReal √(expGram p v).det := by
  set f : (𝔼 n) → (𝔼 n) := fun u ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p u) with hf
  have hcont : ContinuousOn (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) A :=
    (contMDiffOn_expMap_fiber p).continuousOn.mono fun v hv ↦ hdom v hv
  have hmeas : MeasurableSet ((fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' A) :=
    hA.image_of_continuousOn_injOn hcont hinj
  have hsub : (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source := by
    rintro _ ⟨v, hv, rfl⟩
    rw [extChartAt_source]
    exact hx v hv
  rw [hμ x _ hmeas hsub, image_image]
  have hf' : ∀ v ∈ A, HasFDerivWithinAt f (fderiv ℝ f v) A v := fun v hv ↦
    ((contDiffAt_chart_expMap (hdom v hv) (hx v hv)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinjf : InjOn f A := by
    intro a ha b hb hab
    refine hinj ha hb ((extChartAt 𝓘(ℝ, 𝔼 n) x).injOn ?_ ?_ hab)
    · rw [extChartAt_source]; exact hx a ha
    · rw [extChartAt_source]; exact hx b hb
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hf' hinjf]
  refine setLIntegral_congr_fun hA fun v hv ↦ ?_
  rw [sqrt_det_expGram (hdom v hv) (hx v hv), ENNReal.ofReal_mul (abs_nonneg _)]

end IntermediateCurvature
