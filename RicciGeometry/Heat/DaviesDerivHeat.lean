module

public import RicciGeometry.Heat.DaviesDerivBasic
public import IntermediateCurvature.Analysis.LipSmoothing3
public import IntermediateCurvature.PDE.Dirichlet3
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The heat equation and the mass bound for `v`

For `H` with `IsHeatKernel n μ H`, `μ` the Riemannian volume on a connected `M`, and a measurable set `A`
with compact closure:

* `integral_integral_swap_of_compact`: Fubini for a jointly continuous integrand vanishing outside
  `K × M` (`K` compact), integrating over `A` in the second variable;
* `integral_mul_rlap_swap`: `∫ φ ΔF = ∫ F Δφ` for `φ` smooth with compact support and `F` smooth;
* `daviesV_heat`: **the heat equation for `v`**, `∂_τ v(τ, x) = Δ v(τ, ·)(x)`, proved weakly
  (Fubini, Green, and the fundamental lemma of the calculus of variations) from the heat equation
  of `H`;
* `integrable_daviesV`, `integral_daviesV_le`: `∫ v(τ, x) dμ(x) ≤ μ(A)` (Tonelli, `mass_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Heat

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}

/-- **Fubini** for a jointly continuous integrand vanishing outside `K × M` (`K` compact), with the
second variable integrated over a measurable set with compact closure. -/
theorem integral_integral_swap_of_compact (hμ : IsRiemannianVolume n M μ) {f : M → M → ℝ}
    (hf : Continuous (uncurry f)) {K : Set M} (hK : IsCompact K) (hK0 : ∀ x ∉ K, ∀ z, f x z = 0)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) :
    ∫ x, (∫ z in A, f x z ∂μ) ∂μ = ∫ z in A, (∫ x, f x z ∂μ) ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hAfin : IsFiniteMeasure (μ.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hA.measure_lt_top⟩
  have hint : Integrable (uncurry f) ((μ.restrict K).prod (μ.restrict A)) := by
    obtain ⟨C, hC⟩ := (hK.prod hA).exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hK.measurableSet.prod hAm)] with q hq
    exact hC q ⟨hq.1, subset_closure hq.2⟩
  calc ∫ x, (∫ z in A, f x z ∂μ) ∂μ = ∫ x in K, (∫ z in A, f x z ∂μ) ∂μ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        simp [hK0 x hx]
    _ = ∫ z in A, (∫ x in K, f x z ∂μ) ∂μ := integral_integral_swap hint
    _ = ∫ z in A, (∫ x, f x z ∂μ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hK0 x hx z

/-- **Symmetric Green identity** `∫ φ ΔF = ∫ F Δφ` for `φ` smooth with compact support and `F` smooth. -/
theorem integral_mul_rlap_swap (hμ : IsRiemannianVolume n M μ) {φ F : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F) :
    ∫ x, φ x * rlap (𝔼 n) F x ∂μ = ∫ x, F x * rlap (𝔼 n) φ x ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨F', hF's, hF'c, -, hF'eq⟩ := exists_global_eq_near (n := n) isOpen_univ hφc.isCompact
    (subset_univ _) hF.contMDiffOn
  have h1 : ∫ x, φ x * rlap (𝔼 n) F x ∂μ = ∫ x, φ x * rlap (𝔼 n) F' x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [rlap_congr ((hF's y).of_le (by simp)) (hF'eq y hy).symm]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have h2 : ∫ x, F x * rlap (𝔼 n) φ x ∂μ = ∫ x, F' x * rlap (𝔼 n) φ x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [(hF'eq y hy).eq_of_nhds]
    · simp [PDE.rlap_eq_zero_of_notMem_tsupport hy]
  rw [h1, h2, integral_mul_rlap hμ (hφ.of_le (by simp)) (hF's.of_le (by simp)) hφc.isCompact
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz,
    integral_mul_rlap hμ (hF's.of_le (by simp)) (hφ.of_le (by simp)) hF'c.isCompact
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  exact real_inner_comm _ _

theorem continuous_heatKernel_slice (hH : IsHeatKernel n μ H) {t : ℝ} (ht : 0 < t) :
    Continuous (fun q : M × M ↦ H q.1 q.2 t) :=
  hH.continuousOn.comp_continuous (f := fun q : M × M ↦ ((q, t) : (M × M) × ℝ))
    (by fun_prop) (fun q ↦ ⟨trivial, ht⟩)

theorem continuous_timeDeriv_heatKernel_slice (hH : IsHeatKernel n μ H) {t : ℝ} (ht : 0 < t) :
    Continuous (fun q : M × M ↦ deriv (fun s ↦ H q.1 q.2 s) t) :=
  hH.continuousOn_timeDeriv.comp_continuous (f := fun q : M × M ↦ ((q, t) : (M × M) × ℝ))
    (by fun_prop) (fun q ↦ ⟨trivial, ht⟩)

/-- Tonelli bound `∫⁻ v(τ, x) dx ≤ μ(A)`. -/
theorem lintegral_ofReal_daviesV_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (daviesV μ H A t x) ∂μ ≤ μ A := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hc := continuous_heatKernel_slice hH ht
  have e1 : ∀ x, ENNReal.ofReal (daviesV μ H A t x) =
      ∫⁻ z in A, ENNReal.ofReal (H x z t) ∂μ := by
    intro x
    have hi : IntegrableOn (fun z ↦ H x z t) A μ :=
      ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        hA).mono_set subset_closure
    exact ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z ↦ (hH.pos x z t ht).le)
  simp_rw [e1]
  have hmeas : Measurable (fun q : M × M ↦ ENNReal.ofReal (H q.1 q.2 t)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [lintegral_lintegral_swap (f := fun x z ↦ ENNReal.ofReal (H x z t)) hmeas.aemeasurable]
  calc ∫⁻ z in A, ∫⁻ x, ENNReal.ofReal (H x z t) ∂μ ∂μ ≤ ∫⁻ z in A, 1 ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hH.integrable z t ht)
          (Eventually.of_forall fun x ↦ (hH.pos x z t ht).le)]
        exact ENNReal.ofReal_le_one.2 (hH.mass_le z t ht)
    _ = μ A := by simp

theorem integrable_daviesV (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {t : ℝ} (ht : 0 < t) :
    Integrable (daviesV μ H A t) μ := by
  have hcont : Continuous (daviesV μ H A t) :=
    (contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) ht).continuous
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ daviesV_nonneg hH A ht x)]
  exact (lintegral_ofReal_daviesV_le hH hμ hA ht).trans_lt
    (lt_top_iff_ne_top.2 (measure_ne_top_of_isCompact_closure hμ hA))

/-- `∫ v(τ, x) dμ(x) ≤ μ(A)`. -/
theorem integral_daviesV_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {t : ℝ} (ht : 0 < t) :
    ∫ x, daviesV μ H A t x ∂μ ≤ μ.real A := by
  have hcont : Continuous (daviesV μ H A t) :=
    (contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) ht).continuous
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ daviesV_nonneg hH A ht x)
    hcont.aestronglyMeasurable, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top_of_isCompact_closure hμ hA)
    (lintegral_ofReal_daviesV_le hH hμ hA ht)

/-- **The heat equation for `v`**: `∂_τ v(τ, x) = Δ v(τ, ·)(x)` for `τ > 0`.  Proved weakly from the heat
equation of `H`: `∂_τ v = ∫_A Δ_x H dz`, and `∫ φ ∫_A Δ_x H = ∫_A ∫ H Δφ = ∫ φ Δv` for every smooth compactly
supported `φ` (Fubini and symmetric Green), so the continuous function `∂_τ v - Δ v` vanishes. -/
theorem daviesV_heat (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s ↦ daviesV μ H A s x) (rlap (𝔼 n) (daviesV μ H A t) x) t := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hv := daviesV_contMDiffOn hH hμ hA
  set g : M → ℝ := fun y ↦ ∫ z in A, rlap (𝔼 n) (fun w ↦ H w z t) y ∂μ with hg
  have hD := fun y ↦ hasDerivAt_daviesV_rlap hH hμ hA ht y
  have hgc : Continuous g := by
    have : g = fun y ↦ deriv (fun s ↦ daviesV μ H A s y) t := funext fun y ↦ (hD y).deriv.symm
    rw [this]
    exact (contMDiff_spaceSlice (contMDiffOn_timeDeriv hv) ht).continuous
  have hvs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (daviesV μ H A t) := contMDiff_spaceSlice hv ht
  have hlapc : Continuous (rlap (𝔼 n) (daviesV μ H A t)) := continuous_rlap (hvs.of_le (by simp))
  have hDc : Continuous (fun q : M × M ↦ rlap (𝔼 n) (fun w ↦ H w q.2 t) q.1) := by
    have : (fun q : M × M ↦ rlap (𝔼 n) (fun w ↦ H w q.2 t) q.1) =
        fun q ↦ deriv (fun s ↦ H q.1 q.2 s) t :=
      funext fun q ↦ (hH.deriv_eq ht q.1 q.2).symm
    rw [this]
    exact continuous_timeDeriv_heatKernel_slice hH ht
  have hHc := continuous_heatKernel_slice hH ht
  have key : ∀ φ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ y, φ y * g y ∂μ = ∫ y, φ y * rlap (𝔼 n) (daviesV μ H A t) y ∂μ := by
    intro φ hφ hφc
    have hφΔ : Continuous (rlap (𝔼 n) φ) := continuous_rlap (hφ.of_le (by simp))
    calc ∫ y, φ y * g y ∂μ
        = ∫ y, ∫ z in A, φ y * rlap (𝔼 n) (fun w ↦ H w z t) y ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          exact (integral_const_mul _ _).symm
      _ = ∫ z in A, ∫ y, φ y * rlap (𝔼 n) (fun w ↦ H w z t) y ∂μ ∂μ :=
          integral_integral_swap_of_compact hμ
            (f := fun y z ↦ φ y * rlap (𝔼 n) (fun w ↦ H w z t) y)
            (hφ.continuous.comp continuous_fst |>.mul hDc) hφc.isCompact
            (fun y hy z ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) hAm hA
      _ = ∫ z in A, ∫ y, H y z t * rlap (𝔼 n) φ y ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          exact integral_mul_rlap_swap hμ hφ hφc
            (contMDiff_spaceSlice (hH.smooth_slice z) ht)
      _ = ∫ y, ∫ z in A, H y z t * rlap (𝔼 n) φ y ∂μ ∂μ :=
          (integral_integral_swap_of_compact hμ (f := fun y z ↦ H y z t * rlap (𝔼 n) φ y)
            (hHc.mul (hφΔ.comp continuous_fst)) hφc.isCompact
            (fun y hy z ↦ by simp [PDE.rlap_eq_zero_of_notMem_tsupport hy]) hAm hA).symm
      _ = ∫ y, daviesV μ H A t y * rlap (𝔼 n) φ y ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          exact integral_mul_const _ _
      _ = ∫ y, φ y * rlap (𝔼 n) (daviesV μ H A t) y ∂μ :=
          (integral_mul_rlap_swap hμ hφ hφc hvs).symm
  have hzero : ∀ y, g y = rlap (𝔼 n) (daviesV μ H A t) y := by
    have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, 𝔼 n) (μ := μ)
      (f := fun y ↦ g y - rlap (𝔼 n) (daviesV μ H A t) y)
      (hgc.sub hlapc).locallyIntegrable (fun φ hφ hφc ↦ by
        have h1 : Integrable (fun y ↦ φ y * g y) μ :=
          (hφ.continuous.mul hgc).integrable_of_hasCompactSupport hφc.mul_right
        have h2 : Integrable (fun y ↦ φ y * rlap (𝔼 n) (daviesV μ H A t) y) μ :=
          (hφ.continuous.mul hlapc).integrable_of_hasCompactSupport hφc.mul_right
        simp only [smul_eq_mul, mul_sub]
        rw [integral_sub h1 h2, key φ hφ hφc, sub_self])
    have := (Continuous.ae_eq_iff_eq μ (hgc.sub hlapc) continuous_const (f := _) (g := _)).1
      (hae.mono fun y hy ↦ hy)
    intro y
    exact sub_eq_zero.1 (congrFun this y)
  exact (hD x).congr_deriv (hzero x)

end Heat

end RicciGeometry
