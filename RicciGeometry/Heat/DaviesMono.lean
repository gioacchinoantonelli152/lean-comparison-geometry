module

public import RicciGeometry.Heat.DaviesEnergyStep

/-!
# Davies' weighted energy: monotonicity and the exponential decay on a far set

`daviesEnergyInf μ H A ρ s₀ τ = ∫ v(τ, x)² e^{ξ(τ, x)} dμ(x)` is the weighted energy without cutoff
(finite: `v² e^ξ ≤ e^{ρ²/(2 s₀)} v`, `∫ v ≤ μ(A)`).  From `daviesEnergy_le`:

* `tendsto_daviesEnergy_atTop`: `E_R(τ) → E_∞(τ)` as `R → ∞` (dominated convergence; `ψ_R = 1` eventually);
* **`daviesEnergyInf_le`**: `E_∞(t) ≤ E_∞(σ)` for `0 < σ ≤ t` (the error `err(ρ, s₀, R) μ(A) (t - σ) → 0`);
* **`setIntegral_daviesV_sq_le`**: if every point of `B` is at distance `≥ r` from `A`, then
  `∫_B v(t, x)² dμ ≤ exp (- min r ρ ^ 2 / (2 (s₀ + t))) · E_∞(σ)` for `0 < σ ≤ t`;
  with `ρ = r` this reads `exp (- r² / (2 (s₀ + t))) E_∞(σ)` (no limit `ρ → ∞` is needed).

The remaining ingredient of the Davies-Gaffney bound, `limsup_{σ → 0} E_∞(σ) ≤ μ(A)`, is the initial limit
(`davies_gaffney`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Mono

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}
  {ρ s₀ : ℝ} {p : M} {R : ℝ}

/-- The weighted energy without cutoff, `∫ v² e^ξ dμ`. -/
def daviesEnergyInf (μ : Measure M) (H : M → M → ℝ → ℝ) (A : Set M) (ρ s₀ τ : ℝ) : ℝ :=
  ∫ x, daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) ∂μ

theorem continuous_daviesV_sq_mul_exp (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun x ↦ daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) := by
  have h1 : Continuous (daviesV μ H A τ) :=
    (contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ).continuous
  have h3 : Continuous (daviesWeight A ρ s₀ τ) := by
    unfold daviesWeight
    exact ((lipschitzWith_daviesTrunc hAne ρ).continuous.pow 2).div_const _
  exact (h1.pow 2).mul (Real.continuous_exp.comp h3)

/-- The integrand of `daviesEnergyInf` is integrable. -/
theorem integrable_daviesV_sq_mul_exp (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ) (hs₀ : 0 < s₀) {τ : ℝ}
    (hτ : 0 < τ) :
    Integrable (fun x ↦ daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x)) μ := by
  have hs : 0 < s₀ + τ := by linarith
  have hv_int := integrable_daviesV hH hμ hA hτ
  have hvcont : Continuous (daviesV μ H A τ) :=
    (contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ).continuous
  refine (hv_int.const_mul (Real.exp (ρ ^ 2 / (2 * s₀)))).mono'
    (continuous_daviesV_sq_mul_exp hH hμ hA hAne hτ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hv0 := daviesV_nonneg hH A hτ x
  have hv1 := daviesV_le_one hH A hτ x
  have hW : Real.exp (daviesWeight A ρ s₀ τ x) ≤ Real.exp (ρ ^ 2 / (2 * s₀)) := by
    refine Real.exp_le_exp.mpr ((daviesWeight_le hρ hs x).trans ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x)
      ≤ daviesV μ H A τ x * Real.exp (ρ ^ 2 / (2 * s₀)) :=
        mul_le_mul (by nlinarith) hW (Real.exp_pos _).le hv0
    _ = Real.exp (ρ ^ 2 / (2 * s₀)) * daviesV μ H A τ x := by ring

/-- **`R → ∞`**: the localized energy converges to the energy without cutoff. -/
theorem tendsto_daviesEnergy_atTop (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ) (hs₀ : 0 < s₀) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun R ↦ daviesEnergy μ H A ρ s₀ p R τ) atTop (𝓝 (daviesEnergyInf μ H A ρ s₀ τ)) := by
  have hint := integrable_daviesV_sq_mul_exp hH hμ hA hAne hρ hs₀ hτ
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun x ↦ daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x)) ?_ ?_ hint ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 : Continuous (daviesV μ H A τ) :=
      (contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ).continuous
    have h3 : Continuous (daviesWeight A ρ s₀ τ) := by
      unfold daviesWeight
      exact ((lipschitzWith_daviesTrunc hAne ρ).continuous.pow 2).div_const _
    have h4 : Continuous (daviesCutoff p R) := continuous_daviesCutoff hR
    exact (((h1.pow 2).mul (Real.continuous_exp.comp h3)).mul (h4.pow 2)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine Eventually.of_forall fun x ↦ ?_
    have h0 : 0 ≤ daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hψ := daviesCutoff_mem_Icc p R x
    have : daviesCutoff p R x ^ 2 ≤ 1 := by nlinarith [hψ.1, hψ.2]
    calc daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2
        ≤ daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) * 1 :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := mul_one _
  · refine Eventually.of_forall fun x ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_daviesCutoff_eq_one p x] with R hR
    rw [hR]; ring

theorem tendsto_daviesErr_atTop (ρ s₀ : ℝ) :
    Tendsto (fun R ↦ daviesErr ρ s₀ R) atTop (𝓝 0) := by
  unfold daviesErr
  have h1 : Tendsto (fun R : ℝ ↦ 1 / R) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have h2 : Tendsto (fun R : ℝ ↦ 2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2) atTop (𝓝 0) := by
    have := (h1.const_mul (2 * (ρ / s₀))).add ((h1.pow 2).const_mul 2)
    simpa using this
  simpa using h2.const_mul (Real.exp (ρ ^ 2 / (2 * s₀)))

theorem integrable_daviesV_sq (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x ↦ daviesV μ H A τ x ^ 2) μ := by
  have hvcont : Continuous (daviesV μ H A τ) :=
    (contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ).continuous
  refine (integrable_daviesV hH hμ hA hτ).mono' (hvcont.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [daviesV_nonneg hH A hτ x, daviesV_le_one hH A hτ x]

/-- **Monotonicity of the weighted energy**: `E_∞(t) ≤ E_∞(σ)` for `0 < σ ≤ t`. -/
theorem daviesEnergyInf_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ)
    (hs₀ : 0 < s₀) {σ t : ℝ} (hσ : 0 < σ) (hσt : σ ≤ t) :
    daviesEnergyInf μ H A ρ s₀ t ≤ daviesEnergyInf μ H A ρ s₀ σ := by
  have hlim_t := tendsto_daviesEnergy_atTop (p := hAne.some) hH hμ hA hAne hρ hs₀
    (lt_of_lt_of_le hσ hσt)
  have hlim_σ := tendsto_daviesEnergy_atTop (p := hAne.some) hH hμ hA hAne hρ hs₀ hσ
  have h0 : Tendsto (fun R ↦ daviesErr ρ s₀ R * (μ.real A * (t - σ))) atTop (𝓝 0) := by
    simpa using (tendsto_daviesErr_atTop ρ s₀).mul_const (μ.real A * (t - σ))
  have h1 := hlim_σ.add h0
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto hlim_t h1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have := daviesEnergy_le (p := hAne.some) hH hμ hAm hA hAne hρ hs₀ hR hσ hσt
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **Exponential decay of the energy on a far set.**  If every point of the measurable set `B` is at
distance `≥ r` from `A`, then `∫_B v(t, x)² dμ ≤ exp (- min r ρ ^ 2 / (2 (s₀ + t))) · E_∞(σ)`
for `0 < σ ≤ t`. -/
theorem setIntegral_daviesV_sq_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ)
    (hs₀ : 0 < s₀) {B : Set M} (hBm : MeasurableSet B) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ x ∈ B, ∀ a ∈ A, r ≤ (edist x a).toReal) {σ t : ℝ} (hσ : 0 < σ) (hσt : σ ≤ t) :
    ∫ x in B, daviesV μ H A t x ^ 2 ∂μ ≤
      Real.exp (-(min r ρ ^ 2 / (2 * (s₀ + t)))) * daviesEnergyInf μ H A ρ s₀ σ := by
  have ht : 0 < t := lt_of_lt_of_le hσ hσt
  have hs : 0 < s₀ + t := by linarith
  have hint := integrable_daviesV_sq_mul_exp hH hμ hA hAne hρ hs₀ ht
  have hv2 := integrable_daviesV_sq hH hμ hA ht
  set m := min r ρ ^ 2 / (2 * (s₀ + t)) with hm
  have hnn : ∀ x, 0 ≤ daviesV μ H A t x ^ 2 * Real.exp (daviesWeight A ρ s₀ t x) := fun x ↦ by
    positivity
  calc ∫ x in B, daviesV μ H A t x ^ 2 ∂μ
      ≤ ∫ x in B, Real.exp (-m) * (daviesV μ H A t x ^ 2 * Real.exp (daviesWeight A ρ s₀ t x)) ∂μ := by
        refine setIntegral_mono_on hv2.integrableOn (hint.const_mul _).integrableOn hBm
          fun x hx ↦ ?_
        have hξ : m ≤ daviesWeight A ρ s₀ t x := le_daviesWeight hAne hρ hs hr (hB x hx)
        have h1 : 1 ≤ Real.exp (-m) * Real.exp (daviesWeight A ρ s₀ t x) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (daviesV μ H A t x))
        nlinarith [h2]
    _ = Real.exp (-m) * ∫ x in B, daviesV μ H A t x ^ 2 * Real.exp (daviesWeight A ρ s₀ t x) ∂μ :=
        integral_const_mul _ _
    _ ≤ Real.exp (-m) * daviesEnergyInf μ H A ρ s₀ t := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_le_integral hint (Eventually.of_forall hnn)
    _ ≤ Real.exp (-m) * daviesEnergyInf μ H A ρ s₀ σ :=
        mul_le_mul_of_nonneg_left
          (daviesEnergyInf_le hH hμ hAm hA hAne hρ hs₀ hσ hσt) (Real.exp_pos _).le

end Mono

end RicciGeometry
