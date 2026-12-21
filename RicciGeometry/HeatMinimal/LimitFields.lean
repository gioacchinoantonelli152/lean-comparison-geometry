module

public import RicciGeometry.HeatMinimal.Limit

/-!
# The minimal heat kernel: integrability, mass, semigroup

* `hm_integrable_tendsto_of_monotone`: monotone convergence for nonnegative integrable functions with
  bounded integrals (the limit is integrable and the integrals converge);
* `hmHeatKer_integrable`, `hmHeatKer_integral_le_one`, `hmHeatKer_mul_integrable`: the Dirichlet kernel
  of a precompact open set, extended by `0`, on all of `M` (the product of two kernel slices is
  integrable since both are `L²` kernel vectors);
* the fields `integrable`, `mass_le` and `semigroup` of `IsHeatKernel` for `minHeatKer`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Monotone convergence** for nonnegative integrable functions with integrals bounded by `C`: the
pointwise limit is integrable and the integrals converge. -/
theorem hm_integrable_tendsto_of_monotone {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ℕ → α → ℝ} {F : α → ℝ} {C : ℝ} (hf : ∀ k, Integrable (f k) ν)
    (hnn : ∀ k x, 0 ≤ f k x) (hmono : ∀ x, Monotone fun k ↦ f k x)
    (hlim : ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (F x))) (hC : ∀ k, ∫ x, f k x ∂ν ≤ C) :
    Integrable F ν ∧ Tendsto (fun k ↦ ∫ x, f k x ∂ν) atTop (𝓝 (∫ x, F x ∂ν)) := by
  have hFm : AEStronglyMeasurable F ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hf k).1) (ae_of_all _ hlim)
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ ge_of_tendsto' (hlim x) fun k ↦ hnn k x
  have hlin : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (f k x) ∂ν) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂ν)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun k ↦ (hf k).1.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun x _ _ hij ↦ ENNReal.ofReal_le_ofReal (hmono x hij))
      (ae_of_all _ fun x ↦ (ENNReal.continuous_ofReal.tendsto _).comp (hlim x))
  have hle : ∫⁻ x, ENNReal.ofReal (F x) ∂ν ≤ ENNReal.ofReal C := by
    refine le_of_tendsto' hlin fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf k) (ae_of_all _ (hnn k))]
    exact ENNReal.ofReal_le_ofReal (hC k)
  have hFi : Integrable F ν :=
    ⟨hFm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hFi, integral_tendsto_of_tendsto_of_monotone hf hFi (ae_of_all _ hmono)
    (ae_of_all _ hlim)⟩

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [ConnectedSpace M] [SigmaCompactSpace M]

/-! ### The Dirichlet kernel on all of `M` -/

/-- `x ↦ p_U(x, y, t)` is integrable on `M`. -/
theorem hmHeatKer_integrable (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (y : M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ hmHeatKer hμ U x y t) μ :=
  (hmHeatKer_integrableOn hμ hU hUc y ht).integrable_of_forall_notMem_eq_zero fun _ hx ↦
    hmHeatKer_eq_zero hμ fun h ↦ hx h.1

/-- `∫_M p_U(x, y, t) dx ≤ 1`. -/
theorem hmHeatKer_integral_le_one (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (y : M) {t : ℝ} (ht : 0 < t) :
    ∫ x, hmHeatKer hμ U x y t ∂μ ≤ 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun _ hx ↦
    hmHeatKer_eq_zero hμ fun h ↦ hx h.1]
  exact hmHeatKer_mass_le hμ hU hUc y ht

/-- `z ↦ p_U(x, z, t) p_U(z, y, s)` is integrable on `M` (a pairing of two `L²` kernel vectors). -/
theorem hmHeatKer_mul_integrable (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (x y : M) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable (fun z ↦ hmHeatKer hμ U x z t * hmHeatKer hμ U z y s) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ fun z hz ↦ by
    rw [hmHeatKer_eq_zero hμ (fun h ↦ hz h.2.1), zero_mul]
  rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc)]
  refine (L2.integrable_inner (hmKer (hmEigOf hμ hU hUc) t x)
    (hmKer (hmEigOf hμ hU hUc) s y)).congr ?_
  filter_upwards [hmHeatKerE_ae (hmEigOf hμ hU hUc) ht x,
    hmHeatKerE_ae (hmEigOf hμ hU hUc) hs y] with z h1 h2
  rw [hmHeatKerE_symm (hmEigOf hμ hU hUc) x z t, h1, h2, Real.inner_apply]

/-! ### Fields of `IsHeatKernel` for `minHeatKer` -/

variable {Ω : ℕ → Set M}

theorem minHeatKer_integrable_and_tendsto (hμ : IsRiemannianVolume n M μ)
    (hΩ : IsHmExhaustion Ω) (y : M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ minHeatKer hμ Ω x y t) μ ∧
      Tendsto (fun k ↦ ∫ x, hmHeatKer hμ (Ω k) x y t ∂μ) atTop
        (𝓝 (∫ x, minHeatKer hμ Ω x y t ∂μ)) :=
  hm_integrable_tendsto_of_monotone (f := fun k x ↦ hmHeatKer hμ (Ω k) x y t) (C := 1)
    (fun k ↦ hmHeatKer_integrable hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 y ht)
    (fun k x ↦ hmHeatKer_nonneg hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 x y t)
    (fun x ↦ hmHeatKer_exh_mono hμ hΩ x y t) (fun x ↦ minHeatKer_tendsto hμ hΩ x y t)
    (fun k ↦ hmHeatKer_integral_le_one hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 y ht)

/-- **Integrability** (field `integrable` of `IsHeatKernel`). -/
theorem minHeatKer_integrable (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ∀ y t, 0 < t → Integrable (fun x ↦ minHeatKer hμ Ω x y t) μ := fun y _ ht ↦
  (minHeatKer_integrable_and_tendsto hμ hΩ y ht).1

/-- **Mass bound** (field `mass_le` of `IsHeatKernel`). -/
theorem minHeatKer_mass_le (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ∀ y t, 0 < t → ∫ x, minHeatKer hμ Ω x y t ∂μ ≤ 1 := fun y _ ht ↦
  le_of_tendsto' (minHeatKer_integrable_and_tendsto hμ hΩ y ht).2 fun k ↦
    hmHeatKer_integral_le_one hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 y ht

/-- **Semigroup property** (field `semigroup` of `IsHeatKernel`): monotone convergence of the
nonnegative increasing integrands `p_k(x, z, t) p_k(z, y, s)`. -/
theorem minHeatKer_semigroup (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ∀ x y t s, 0 < t → 0 < s →
      minHeatKer hμ Ω x y (t + s) = ∫ z, minHeatKer hμ Ω x z t * minHeatKer hμ Ω z y s ∂μ := by
  intro x y t s ht hs
  have hp0 : ∀ k a b r, 0 ≤ hmHeatKer hμ (Ω k) a b r := fun k a b r ↦
    hmHeatKer_nonneg hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 a b r
  have hgint : ∀ k, ∫ z, hmHeatKer hμ (Ω k) x z t * hmHeatKer hμ (Ω k) z y s ∂μ =
      hmHeatKer hμ (Ω k) x y (t + s) := fun k ↦ by
    rw [hmHeatKer_semigroup hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 x y ht hs]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [hmHeatKer_eq_zero hμ (fun h ↦ hz h.2.1), zero_mul]).symm
  obtain ⟨-, hT⟩ := hm_integrable_tendsto_of_monotone
    (f := fun k z ↦ hmHeatKer hμ (Ω k) x z t * hmHeatKer hμ (Ω k) z y s)
    (F := fun z ↦ minHeatKer hμ Ω x z t * minHeatKer hμ Ω z y s)
    (C := minHeatKer hμ Ω x y (t + s))
    (fun k ↦ hmHeatKer_mul_integrable hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 x y ht hs)
    (fun k z ↦ mul_nonneg (hp0 k x z t) (hp0 k z y s))
    (fun z _ _ hij ↦ mul_le_mul (hmHeatKer_exh_mono hμ hΩ x z t hij)
      (hmHeatKer_exh_mono hμ hΩ z y s hij) (hp0 _ z y s) (hp0 _ x z t))
    (fun z ↦ (minHeatKer_tendsto hμ hΩ x z t).mul (minHeatKer_tendsto hμ hΩ z y s))
    (fun k ↦ (hgint k).trans_le (hmHeatKer_le_minHeatKer hμ hΩ k x y (t + s)))
  have hT' : Tendsto (fun k ↦ ∫ z, hmHeatKer hμ (Ω k) x z t * hmHeatKer hμ (Ω k) z y s ∂μ)
      atTop (𝓝 (minHeatKer hμ Ω x y (t + s))) := by
    simp_rw [hgint]
    exact minHeatKer_tendsto hμ hΩ x y (t + s)
  exact tendsto_nhds_unique hT' hT

end RicciGeometry
