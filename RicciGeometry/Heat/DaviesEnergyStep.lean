module

public import RicciGeometry.Heat.DaviesEnergyIneq

/-!
# The energy inequality with cutoff

* `integral_daviesEnergyDeriv_le`: `E_R'(τ) ≤ err(ρ, s₀, R) · μ(A)`: Green's identity for the Lipschitz test
  function `Φ = v e^ξ ψ_R²` against the smooth function `v(τ, ·)` turns `∫ 2 Φ Δv` into `-2 ∫ ⟨∇Φ, ∇v⟩`,
  then `ae_energy_integrand_le` and `∫ v² ≤ ∫ v ≤ μ(A)`;
* `daviesEnergy_le`: `E_R(t) ≤ E_R(σ) + err(ρ, s₀, R) μ(A) (t - σ)` for `0 < σ ≤ t`.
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

section Step

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}
  {ρ s₀ : ℝ} {p : M} {R : ℝ}

theorem continuous_daviesEnergyDeriv_slice (hH : IsHeatKernel n μ H)
    (hμ : IsRiemannianVolume n M μ) (hA : IsCompact (closure A)) (hAne : A.Nonempty)
    (hs₀ : 0 < s₀) (hR : 0 < R) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ) :=
  (continuousOn_daviesEnergyDeriv hH hμ hA hAne hs₀ hR (ρ := ρ) (p := p)).comp_continuous
    (f := fun x : M ↦ ((τ, x) : ℝ × M)) (by fun_prop) (fun x ↦ ⟨hτ, trivial⟩)

/-- **The derivative of the localized energy is controlled by the cutoff error**:
`∫ (2 v Δv + v² ∂_τ ξ) e^ξ ψ_R² ≤ err(ρ, s₀, R) μ(A)`. -/
theorem integral_daviesEnergyDeriv_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ) (hs₀ : 0 < s₀) (hR : 0 < R)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x ∂μ ≤ daviesErr ρ s₀ R * μ.real A := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hvs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (daviesV μ H A τ) :=
    contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ
  obtain ⟨vc, K₁, K₂, hvc, hvcc, hvceq, hLvc, hLΦ⟩ :=
    exists_lipschitz_daviesTest (p := p) hH hμ hA hAne hρ hs₀ hR hτ
  have hΦc := hasCompactSupport_daviesTest (μ := μ) (H := H) (A := A) (ρ := ρ) (s₀ := s₀) hK hR τ
  have hgreen := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hLΦ hΦc
    isOpen_univ (subset_univ _) hvs.contMDiffOn
  have hlapc : Continuous (rlap (𝔼 n) (daviesV μ H A τ)) := continuous_rlap (hvs.of_le (by simp))
  have hI2 : Integrable (fun x ↦ daviesTest μ H A ρ s₀ p R τ x * rlap (𝔼 n) (daviesV μ H A τ) x) μ :=
    (hLΦ.continuous.mul hlapc).integrable_of_hasCompactSupport hΦc.mul_right
  set b : M → ℝ := fun x ↦ daviesV μ H A τ x ^ 2 * (-(daviesTrunc A ρ x ^ 2) / (2 * (s₀ + τ) ^ 2)) *
    Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2 with hbdef
  have hdecomp : ∀ x, daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x =
      2 * (daviesTest μ H A ρ s₀ p R τ x * rlap (𝔼 n) (daviesV μ H A τ) x) + b x := fun x ↦ by
    simp only [daviesEnergyDeriv, daviesTest, hbdef]; ring
  have hbint : Integrable b μ := by
    have hb : b = fun x ↦ daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x -
        2 * (daviesTest μ H A ρ s₀ p R τ x * rlap (𝔼 n) (daviesV μ H A τ) x) :=
      funext fun x ↦ by rw [hdecomp x]; ring
    rw [hb]
    refine Integrable.sub ((continuous_daviesEnergyDeriv_slice hH hμ hA hAne hs₀ hR hτ
      (ρ := ρ) (p := p)).integrable_of_hasCompactSupport (HasCompactSupport.intro hK ?_))
      (hI2.const_mul 2)
    intro x hx
    simp [daviesEnergyDeriv, daviesCutoff_eq_zero_of_notMem hR hx]
  have hint1 : Integrable (fun x ↦ ⟪rgrad (E := 𝔼 n) (daviesTest μ H A ρ s₀ p R τ) x,
      rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫) μ := by
    refine (integrable_inner_rgrad_of_lipschitzWith hμ hLvc hLΦ hΦc).congr
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedEBall p (ENNReal.ofReal (2 * R))
    · simp only [rgrad_congr (hvceq x hx)]
      exact real_inner_comm _ _
    · have h0 := IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) (f := daviesTest μ H A ρ s₀ p R τ)
        (fun h ↦ hx (tsupport_daviesTest_subset hR τ h))
      simp [h0]
  have hv_int := integrable_daviesV hH hμ hA hτ
  have hvcont : Continuous (daviesV μ H A τ) := hvs.continuous
  have hv2 : Integrable (fun x ↦ daviesV μ H A τ x ^ 2) μ := by
    refine hv_int.mono' (hvcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [daviesV_nonneg hH A hτ x, daviesV_le_one hH A hτ x]
  have hv2le : ∫ x, daviesV μ H A τ x ^ 2 ∂μ ≤ μ.real A :=
    (integral_mono hv2 hv_int fun x ↦ by
      nlinarith [daviesV_nonneg hH A hτ x, daviesV_le_one hH A hτ x]).trans
      (integral_daviesV_le hH hμ hA hτ)
  have hmain : ∫ x, daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x ∂μ =
      ∫ x, (-2 * ⟪rgrad (E := 𝔼 n) (daviesTest μ H A ρ s₀ p R τ) x,
        rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫ + b x) ∂μ := by
    calc ∫ x, daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x ∂μ
        = ∫ x, (2 * (daviesTest μ H A ρ s₀ p R τ x * rlap (𝔼 n) (daviesV μ H A τ) x) + b x) ∂μ :=
          integral_congr_ae (Eventually.of_forall hdecomp)
      _ = 2 * ∫ x, daviesTest μ H A ρ s₀ p R τ x * rlap (𝔼 n) (daviesV μ H A τ) x ∂μ +
            ∫ x, b x ∂μ := by
          rw [integral_add (hI2.const_mul 2) hbint, integral_const_mul]
      _ = -2 * ∫ x, ⟪rgrad (E := 𝔼 n) (daviesTest μ H A ρ s₀ p R τ) x,
            rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫ ∂μ + ∫ x, b x ∂μ := by
          rw [hgreen]; ring
      _ = _ := by
          rw [integral_add (hint1.const_mul (-2)) hbint, integral_const_mul]
  rw [hmain]
  calc ∫ x, (-2 * ⟪rgrad (E := 𝔼 n) (daviesTest μ H A ρ s₀ p R τ) x,
        rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫ + b x) ∂μ
      ≤ ∫ x, daviesErr ρ s₀ R * daviesV μ H A τ x ^ 2 ∂μ :=
        integral_mono_ae ((hint1.const_mul (-2)).add hbint) (hv2.const_mul _)
          (ae_energy_integrand_le (p := p) hH hμ hA hAne hρ hs₀ hR hτ)
    _ = daviesErr ρ s₀ R * ∫ x, daviesV μ H A τ x ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ daviesErr ρ s₀ R * μ.real A :=
        mul_le_mul_of_nonneg_left hv2le (daviesErr_nonneg hρ hs₀ hR)

/-- **The energy inequality with cutoff**: for `0 < σ ≤ t`,
`E_R(t) ≤ E_R(σ) + err(ρ, s₀, R) μ(A) (t - σ)`. -/
theorem daviesEnergy_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ)
    (hs₀ : 0 < s₀) (hR : 0 < R) {σ t : ℝ} (hσ : 0 < σ) (hσt : σ ≤ t) :
    daviesEnergy μ H A ρ s₀ p R t ≤
      daviesEnergy μ H A ρ s₀ p R σ + daviesErr ρ s₀ R * μ.real A * (t - σ) := by
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (daviesEnergy μ H A ρ s₀ p R)
      (∫ x, daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x ∂μ) τ := fun τ hτ ↦
    hasDerivAt_daviesEnergy hH hμ hAm hA hAne hs₀ hR hτ
  have h := (convex_Ioi (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    (f := daviesEnergy μ H A ρ s₀ p R) (C := daviesErr ρ s₀ R * μ.real A)
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (by
      rw [interior_Ioi]
      exact fun τ hτ ↦ (hderiv τ hτ).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Ioi]
      intro τ hτ
      rw [(hderiv τ hτ).deriv]
      exact integral_daviesEnergyDeriv_le hH hμ hA hAne hρ hs₀ hR hτ)
    σ hσ t (lt_of_lt_of_le hσ hσt) hσt
  linarith

end Step

end RicciGeometry
