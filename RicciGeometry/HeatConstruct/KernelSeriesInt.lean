module

public import RicciGeometry.HeatConstruct.KernelSeries

/-!
# Integrals of the heat-kernel series (heat-kernel construction)

Interchange of sum and integral on a finite measure space, and the consequences: the expansion
`∫ H(x, z, t) ψ(z) dμ(z) = (μ univ)⁻¹ ∫ ψ + ∑ exp(-lam i t) φ i x ∫ φ i ψ` for bounded continuous `ψ`,
integrability, total mass `1` and the semigroup property.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Countable ι] {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}

theorem heatKer_integrable_tsum {f : ι → M → ℝ} {u : ι → ℝ} (hf : ∀ i, Continuous (f i))
    (hu : Summable u) (hb : ∀ i x, |f i x| ≤ u i) : Integrable (fun x => ∑' i, f i x) μ :=
  Integrable.of_bound
    (continuous_tsum hf hu (fun i x => by simpa using hb i x)).aestronglyMeasurable (∑' i, u i)
    (ae_of_all _ fun x => tsum_of_norm_bounded hu.hasSum fun i => by simpa using hb i x)

/-- Interchange of sum and integral for a uniformly summably bounded family of continuous
functions on a finite measure space. -/
theorem heatKer_integral_tsum {f : ι → M → ℝ} {u : ι → ℝ} (hf : ∀ i, Continuous (f i))
    (hu : Summable u) (hb : ∀ i x, |f i x| ≤ u i) :
    ∫ x, ∑' i, f i x ∂μ = ∑' i, ∫ x, f i x ∂μ := by
  have hint : ∀ i, Integrable (f i) μ := fun i =>
    Integrable.of_bound (hf i).aestronglyMeasurable (u i)
      (ae_of_all _ fun x => by simpa using hb i x)
  symm
  refine integral_tsum_of_summable_integral_norm hint ?_
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _)
    (fun i => ?_) (hu.mul_right (μ.real univ))
  calc ∫ x, ‖f i x‖ ∂μ ≤ ∫ _x, u i ∂μ :=
        integral_mono (hint i).norm (integrable_const _) fun x => by simpa using hb i x
    _ = u i * μ.real univ := by simp [mul_comm]

theorem heatKer_continuous_left (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (y : M) :
    Continuous (fun x => heatKer μ φ lam x y t) :=
  (heatKer_continuous h ht).comp (continuous_id.prodMk continuous_const)

theorem heatKer_continuous_right (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (fun y => heatKer μ φ lam x y t) :=
  (heatKer_continuous h ht).comp (continuous_const.prodMk continuous_id)

/-- Integrability of `H(·, y, t)`. -/
theorem heatKer_integrable (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (y : M) :
    Integrable (fun x => heatKer μ φ lam x y t) μ := by
  obtain ⟨K, hK⟩ := heatKer_bounded h ht
  exact Integrable.of_bound (heatKer_continuous_left h ht y).aestronglyMeasurable K
    (ae_of_all _ fun x => by simpa using hK x y)

theorem heatKer_integrable_right (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => heatKer μ φ lam x y t) μ := by
  obtain ⟨K, hK⟩ := heatKer_bounded h ht
  exact Integrable.of_bound (heatKer_continuous_right h ht x).aestronglyMeasurable K
    (ae_of_all _ fun y => by simpa using hK x y)

theorem heatKer_real_univ_pos (h : HeatKerEigenData μ φ lam) : 0 < μ.real univ :=
  ENNReal.toReal_pos h.vol_pos.ne' (measure_ne_top _ _)

theorem heatKer_integral_eig (h : HeatKerEigenData μ φ lam) (i : ι) :
    ∫ x, φ i x ∂μ = 0 := h.mean_zero i

/-- Expansion of the integral of the kernel against a bounded continuous function (second
variable integrated). -/
theorem heatKer_integral_mul (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (x : M)
    {ψ : M → ℝ} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ z, |ψ z| ≤ B) :
    ∫ z, heatKer μ φ lam x z t * ψ z ∂μ =
      (μ.real univ)⁻¹ * ∫ z, ψ z ∂μ +
        ∑' i, Real.exp (-lam i * t) * φ i x * ∫ z, φ i z * ψ z ∂μ := by
  obtain ⟨u, hu, hu0, hb⟩ := heatKer_summable_bound h ht
  have e : ∀ z, heatKer μ φ lam x z t * ψ z = (μ.real univ)⁻¹ * ψ z +
      ∑' i, Real.exp (-lam i * t) * (φ i x * φ i z) * ψ z := by
    intro z
    unfold heatKer
    rw [add_mul, ← tsum_mul_right]
  have hbd : ∀ i z, |Real.exp (-lam i * t) * (φ i x * φ i z) * ψ z| ≤ u i * |B| := fun i z => by
    rw [abs_mul]
    exact mul_le_mul (hb i x z) ((hB z).trans (le_abs_self B)) (abs_nonneg _) (hu0 i)
  have hfc : ∀ i, Continuous (fun z => Real.exp (-lam i * t) * (φ i x * φ i z) * ψ z) :=
    fun i => (continuous_const.mul (continuous_const.mul (h.cont i))).mul hψ
  have hint1 : Integrable (fun z => (μ.real univ)⁻¹ * ψ z) μ :=
    Integrable.of_bound (continuous_const.mul hψ).aestronglyMeasurable
      (|(μ.real univ)⁻¹| * |B|) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hB z).trans (le_abs_self B)) (abs_nonneg _))
  have hint2 := heatKer_integrable_tsum (μ := μ) hfc (hu.mul_right |B|) hbd
  simp_rw [e]
  rw [integral_add hint1 hint2, integral_const_mul,
    heatKer_integral_tsum hfc (hu.mul_right |B|) hbd]
  congr 1
  refine tsum_congr fun i => ?_
  have : ∀ z, Real.exp (-lam i * t) * (φ i x * φ i z) * ψ z =
      (Real.exp (-lam i * t) * φ i x) * (φ i z * ψ z) := fun z => by ring
  simp_rw [this]
  rw [integral_const_mul]

/-- Bound on an eigenfunction. -/
theorem heatKer_eig_bound (h : HeatKerEigenData μ φ lam) (i : ι) : ∃ B, ∀ z, |φ i z| ≤ B := by
  obtain ⟨C, j, hC, hS⟩ := h.sup
  refine ⟨1 + C ^ 2 * (1 + lam i) ^ (2 * j), fun z => ?_⟩
  have bx := heatCount_bessel hC hS (h.lam_pos i).le {i} (by simp) z
  simp only [Finset.sum_singleton] at bx
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (φ i z - 1), sq_nonneg (φ i z + 1)]

/-- Mass: `∫ H(x, y, t) dμ(y) = 1`. -/
theorem heatKer_mass_right (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (x : M) :
    ∫ y, heatKer μ φ lam x y t ∂μ = 1 := by
  have := heatKer_integral_mul h ht x (ψ := fun _ => 1) continuous_const (B := 1)
    (fun _ => by simp)
  simp only [mul_one] at this
  rw [this]
  simp only [h.mean_zero, mul_zero, tsum_zero, add_zero]
  rw [integral_const]
  have := (heatKer_real_univ_pos h).ne'
  simp [this]

/-- Mass: `∫ H(x, y, t) dμ(x) = 1`. -/
theorem heatKer_mass (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (y : M) :
    ∫ x, heatKer μ φ lam x y t ∂μ = 1 := by
  simp_rw [heatKer_symm (μ := μ) (φ := φ) (lam := lam) _ y t]
  exact heatKer_mass_right h ht y

/-- `∫ H(x, z, t) φ_k(z) dμ(z) = exp(-lam k t) φ_k(x)`. -/
theorem heatKer_integral_eig_right (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (x : M)
    (k : ι) :
    ∫ z, heatKer μ φ lam x z t * φ k z ∂μ = Real.exp (-lam k * t) * φ k x := by
  obtain ⟨B, hB⟩ := heatKer_eig_bound h k
  rw [heatKer_integral_mul h ht x (h.cont k) hB, h.mean_zero k, mul_zero, zero_add]
  rw [tsum_eq_single k]
  · rw [h.orthonormal k k]; simp [mul_comm]
  · intro i hik
    rw [h.orthonormal i k]; simp [hik]

/-- The semigroup property. -/
theorem heatKer_semigroup (h : HeatKerEigenData μ φ lam) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : M) :
    heatKer μ φ lam x y (t + s) = ∫ z, heatKer μ φ lam x z t * heatKer μ φ lam z y s ∂μ := by
  obtain ⟨K, hK⟩ := heatKer_bounded h hs
  have hc : Continuous (fun z => heatKer μ φ lam z y s) := heatKer_continuous_left h hs y
  rw [heatKer_integral_mul h ht x hc (B := K) (fun z => hK z y)]
  have e1 : ∫ z, heatKer μ φ lam z y s ∂μ = 1 := heatKer_mass h hs y
  have e2 : ∀ i, ∫ z, φ i z * heatKer μ φ lam z y s ∂μ = Real.exp (-lam i * s) * φ i y := by
    intro i
    have := heatKer_integral_eig_right h hs y i
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [heatKer_symm (μ := μ) (φ := φ) (lam := lam) z y s, mul_comm]
  rw [e1, mul_one]
  conv_lhs => unfold heatKer
  congr 1
  refine tsum_congr fun i => ?_
  rw [e2 i]
  have : Real.exp (-lam i * (t + s)) = Real.exp (-lam i * t) * Real.exp (-lam i * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  ring

end RicciGeometry
