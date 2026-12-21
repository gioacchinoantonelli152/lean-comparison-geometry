module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Fast Cauchy sequences in `L²` (auxiliary for D4)

* `eLpNorm_two_le_of_integral_le`: `∫ ‖f‖² ≤ a` gives `‖f‖_{L²} ≤ √a`.
* `limUnder_ae_and_tendsto_eLpNorm`: a sequence with `∫ ‖f_k - f_l‖² ≤ a 4^{-N}` (`N ≤ k, l`)
  converges a.e. to its pointwise `limUnder`, and in `L²`.
* `tendsto_integral_mul_of_tendsto_eLpNorm`: `L²` convergence on a finite measure space implies
  convergence of integrals against bounded functions.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature.PDE

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]

theorem eLpNorm_two_le_of_integral_le {f : α → F} (hf : AEStronglyMeasurable f μ) {a : ℝ}
    (ha : 0 ≤ a)
    (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (√a) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  have h1 : ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ by positivity)]
    congr 1
    funext x
    rw [← ofReal_norm, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  rw [h1, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)

theorem sqrt_mul_quarter_pow {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    √(a * (1 / 4 : ℝ) ^ N) = √a * (1 / 2 : ℝ) ^ N := by
  rw [Real.sqrt_mul ha]
  congr 1
  rw [show (1 / 4 : ℝ) ^ N = ((1 / 2 : ℝ) ^ N) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact Real.sqrt_sq (by positivity)

variable [CompleteSpace F]

/-- A fast Cauchy sequence in `L²` converges a.e. to its pointwise limit, and in `L²`. -/
theorem limUnder_ae_and_tendsto_eLpNorm {f : ℕ → α → F}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ k l, Integrable (fun x ↦ ‖f k x - f l x‖ ^ 2) μ)
    (h : ∀ N k l, N ≤ k → N ≤ l → ∫ x, ‖f k x - f l x‖ ^ 2 ∂μ ≤ a * (1 / 4 : ℝ) ^ N) :
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (limUnder atTop fun k ↦ f k x))) ∧
      Tendsto (fun k ↦ eLpNorm (f k - fun x ↦ limUnder atTop fun k ↦ f k x) 2 μ) atTop
        (𝓝 0) := by
  set B : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((√a + 1) * (1 / 2 : ℝ) ^ N) with hB
  have hBsum : ∑' i, B i ≠ ∞ := by
    have hs : Summable fun N : ℕ ↦ (√a + 1) * (1 / 2 : ℝ) ^ N :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [hB, ← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (f n - f m) 2 μ < B N := by
    intro N n m hn hm
    have h1 := eLpNorm_two_le_of_integral_le (μ := μ) (f := f n - f m) ((hf n).sub (hf m))
      (by positivity) (hi n m)
      (h N n m hn hm)
    refine h1.trans_lt ?_
    rw [sqrt_mul_quarter_pow ha, hB, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : 0 < (1 / 2 : ℝ) ^ N := by positivity
    nlinarith
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm hf (by norm_num) hBsum hcau
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (limUnder atTop fun k ↦ f k x)) :=
    hae.mono fun x hx ↦ tendsto_nhds_limUnder hx
  exact ⟨hlim, Lp.cauchy_tendsto_of_tendsto hf _ hBsum hcau hlim⟩

/-- The limit of an `L²`-convergent sequence of `L²` functions is in `L²`. -/
theorem memLp_of_tendsto_eLpNorm {f : ℕ → α → F} {g : α → F} (hf : ∀ k, MemLp (f k) 2 μ)
    (hg : AEStronglyMeasurable g μ) (h : Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    MemLp g 2 μ := by
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
  have h1 : MemLp (f k - g) 2 μ := lt_trans hk ENNReal.one_lt_top
  have : g = f k - (f k - g) := by abel
  rw [this]
  exact (hf k).sub h1

/-- On a finite measure space, `L²` convergence implies convergence of the integrals of the
inner products against a bounded function. -/
theorem tendsto_integral_inner_of_tendsto_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] {f : ℕ → α → E} {g θ : α → E}
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ) (hθ : AEStronglyMeasurable θ μ) {Λ : ℝ}
    (hΛ : ∀ x, ‖θ x‖ ≤ Λ) (h : Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, ⟪f k x, θ x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g x, θ x⟫ ∂μ)) := by
  have hint : ∀ {u : α → E}, MemLp u 2 μ → Integrable (fun x ↦ ⟪u x, θ x⟫) μ := by
    intro u hu
    refine Integrable.mono' ((hu.integrable (by norm_num)).norm.mul_const Λ)
      (hu.aestronglyMeasurable.inner hθ) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hΛ x) (norm_nonneg _))
  refine tendsto_integral_of_L1 _ (hint hg).aestronglyMeasurable
    (Eventually.of_forall fun k ↦ hint (hf k)) ?_
  have h1 : Tendsto (fun k ↦ eLpNorm (f k - g) 1 μ) atTop (𝓝 0) := by
    have hle : ∀ k, eLpNorm (f k - g) 1 μ ≤
        eLpNorm (f k - g) 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
      fun k ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
        ((hf k).aestronglyMeasurable.sub hg.aestronglyMeasurable)
    have h2 : Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ *
        μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const h (Or.inr (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
        (measure_ne_top μ univ)))
      rwa [zero_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le) hle
  have h3 : Tendsto (fun k ↦ ENNReal.ofReal Λ * eLpNorm (f k - g) 1 μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal Λ)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun _ ↦ bot_le) fun k ↦ ?_
  rw [eLpNorm_one_eq_lintegral_enorm ((hf k).aestronglyMeasurable.sub hg.aestronglyMeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  simp only [Pi.sub_apply]
  rw [← inner_sub_left, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (le_trans (norm_nonneg _) (hΛ x))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hΛ x) (norm_nonneg _))

end IntermediateCurvature.PDE
