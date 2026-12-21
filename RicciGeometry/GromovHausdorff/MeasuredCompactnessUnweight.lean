module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import RicciGeometry.GromovHausdorff.MeasuredCompactnessWeight
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

/-!
# Un-weighting a weak limit

Let `w = weight z₀ C` and `hfun k = 1 / max w (a_k)` (bounded continuous, equal to `1/w` on
`ball z₀ k`).  Weighted weak convergence of `ν j .withDensity w` yields, for every `k`, weak
convergence of the finite measures `(ν j .withDensity w).withDensity (hfun k)`, which agree with
`ν j` on subsets of `ball z₀ k`; likewise for the limit.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (z₀ : Z) (C : ℕ → ℝ≥0)

/-- `1 / max w a_k`. -/
noncomputable def hfun (k : ℕ) (z : Z) : ℝ := 1 / max (weight z₀ C z) (coef C k)

lemma hfun_pos (k : ℕ) (z : Z) : 0 < hfun z₀ C k z := by
  have := coef_pos C k
  unfold hfun
  exact one_div_pos.2 (lt_max_of_lt_right this)

lemma hfun_continuous (k : ℕ) : Continuous (hfun z₀ C k) := by
  unfold hfun
  refine continuous_const.div ((weight_continuous z₀ C).max continuous_const) fun z => ?_
  exact (lt_max_of_lt_right (coef_pos C k)).ne'

lemma hfun_le (k : ℕ) (z : Z) : hfun z₀ C k z ≤ 1 / coef C k := by
  unfold hfun
  exact one_div_le_one_div_of_le (coef_pos C k) (le_max_right _ _)

lemma hfun_mul_weight {k : ℕ} {z : Z} (hz : dist z z₀ ≤ k) :
    weight z₀ C z * hfun z₀ C k z = 1 := by
  unfold hfun
  rw [max_eq_left (coef_le_weight z₀ C hz)]
  have := weight_pos z₀ C z
  field_simp

/-- `hfun` as a bounded continuous function. -/
noncomputable def hbcf (k : ℕ) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (hfun z₀ C k) (hfun_continuous z₀ C k)
    (1 / coef C k) (fun z => by
      rw [Real.norm_of_nonneg (hfun_pos z₀ C k z).le]; exact hfun_le z₀ C k z)

lemma hbcf_apply (k : ℕ) (z : Z) : hbcf z₀ C k z = hfun z₀ C k z := rfl

lemma integral_withDensity_ofReal (m : Measure Z) {u : Z → ℝ} (hu : Continuous u)
    (hu0 : ∀ z, 0 ≤ u z) (g : Z → ℝ) :
    ∫ z, g z ∂(m.withDensity fun z => ENNReal.ofReal (u z)) = ∫ z, u z * g z ∂m := by
  rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hu0 z)]

lemma withDensity_withDensity_apply (ν : Measure Z) {w h : Z → ℝ} (hw : Continuous w)
    (hh : Continuous h) {S : Set Z} (hS : MeasurableSet S) (h1 : ∀ z ∈ S, w z * h z = 1)
    (hw0 : ∀ z ∈ S, 0 ≤ w z) :
    ((ν.withDensity fun z => ENNReal.ofReal (w z)).withDensity fun z => ENNReal.ofReal (h z)) S
      = ν S := by
  rw [← withDensity_mul ν hw.measurable.ennreal_ofReal hh.measurable.ennreal_ofReal,
    withDensity_apply _ hS]
  calc ∫⁻ x in S, (fun z => ENNReal.ofReal (w z)) x * (fun z => ENNReal.ofReal (h z)) x ∂ν
      = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂ν := by
        refine setLIntegral_congr_fun hS fun z hz => ?_
        simp only
        rw [← ENNReal.ofReal_mul (hw0 z hz), h1 z hz, ENNReal.ofReal_one]
    _ = ν S := by simp

/-- Weak convergence passes to bounded nonnegative densities. -/
lemma tendsto_integral_withDensity {m : ℕ → Measure Z} {m' : Measure Z}
    (h : ∀ f : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂m')))
    (u : Z →ᵇ ℝ) (hu : ∀ z, 0 ≤ u z) (f : Z →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f z ∂((m j).withDensity fun z => ENNReal.ofReal (u z))) atTop
      (𝓝 (∫ z, f z ∂(m'.withDensity fun z => ENNReal.ofReal (u z)))) := by
  simp_rw [integral_withDensity_ofReal _ u.continuous hu]
  exact h (u * f)

lemma isFiniteMeasure_withDensity_bcf (m : Measure Z) [IsFiniteMeasure m] (u : Z →ᵇ ℝ) :
    IsFiniteMeasure (m.withDensity fun z => ENNReal.ofReal (u z)) :=
  isFiniteMeasure_withDensity_ofReal (u.integrable m).2

lemma hfun_eq_one_div {k : ℕ} {z : Z} (hz : dist z z₀ ≤ k) :
    hfun z₀ C k z = 1 / weight z₀ C z := by
  have h := hfun_mul_weight z₀ C hz
  have := weight_pos z₀ C z
  field_simp
  linarith

/-- A function vanishing off `ball z₀ k` integrates against `ν` as against the weighted measure. -/
lemma integral_eq_weighted (ν : Measure Z) (k : ℕ) (ψ : Z →ᵇ ℝ)
    (hψ : ∀ z, z ∉ ball z₀ (k : ℝ) → ψ z = 0) :
    ∫ z, ψ z ∂ν = ∫ z, (ψ * hbcf z₀ C k) z
      ∂(ν.withDensity fun z => ENNReal.ofReal (weight z₀ C z)) := by
  rw [integral_withDensity_ofReal ν (weight_continuous z₀ C) (fun z => (weight_pos z₀ C z).le)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball z₀ (k : ℝ)
  · have h := hfun_mul_weight z₀ C (mem_ball.1 hz).le
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, hbcf_apply]
    calc ψ z = ψ z * (weight z₀ C z * hfun z₀ C k z) := by rw [h, mul_one]
      _ = _ := by ring
  · simp [hψ z hz]

/-- The same for the limit measure `l'.withDensity (1/w)`. -/
lemma integral_limit_eq (l' : Measure Z) (k : ℕ) (ψ : Z →ᵇ ℝ)
    (hψ : ∀ z, z ∉ ball z₀ (k : ℝ) → ψ z = 0) :
    ∫ z, ψ z ∂(l'.withDensity fun z => ENNReal.ofReal (1 / weight z₀ C z))
      = ∫ z, (ψ * hbcf z₀ C k) z ∂l' := by
  rw [integral_withDensity_ofReal l' (u := fun z => 1 / weight z₀ C z)
    (continuous_const.div (weight_continuous z₀ C) fun z => (weight_pos z₀ C z).ne')
    (fun z => (one_div_pos.2 (weight_pos z₀ C z)).le)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball z₀ (k : ℝ)
  · simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, hbcf_apply]
    rw [hfun_eq_one_div z₀ C (mem_ball.1 hz).le]; ring
  · simp [hψ z hz]

lemma weighted_apply_eq (ν : Measure Z) (k : ℕ) {S : Set Z} (hS : MeasurableSet S)
    (hSk : S ⊆ ball z₀ (k : ℝ)) :
    ((ν.withDensity fun z => ENNReal.ofReal (weight z₀ C z)).withDensity
      fun z => ENNReal.ofReal (hbcf z₀ C k z)) S = ν S :=
  withDensity_withDensity_apply ν (weight_continuous z₀ C) (hbcf z₀ C k).continuous hS
    (fun z hz => hfun_mul_weight z₀ C (mem_ball.1 (hSk hz)).le) (fun z _ => (weight_pos z₀ C z).le)

lemma limit_apply_eq (l' : Measure Z) (k : ℕ) {S : Set Z} (hS : MeasurableSet S)
    (hSk : S ⊆ ball z₀ (k : ℝ)) :
    (l'.withDensity fun z => ENNReal.ofReal (1 / weight z₀ C z)) S
      = (l'.withDensity fun z => ENNReal.ofReal (hbcf z₀ C k z)) S := by
  rw [withDensity_apply _ hS, withDensity_apply _ hS]
  refine setLIntegral_congr_fun hS fun z hz => ?_
  rw [hbcf_apply, hfun_eq_one_div z₀ C (mem_ball.1 (hSk hz)).le]

end MeasuredCompactness
end RicciGeometry
