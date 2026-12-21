module

public import RicciGeometry.BV.PerimeterBallCalibrationAux
public import RicciGeometry.BV.PerimeterBallCutoff
public import RicciGeometry.BV.Subadditive
public import RicciGeometry.Analysis.SobolevDensity
public import RicciGeometry.Comparison.LaplacianComparisonDist
public import RicciGeometry.BV.PerimeterBallCalibrationDimOne
public import RicciGeometry.Comparison.PolarPerimeterPushforward

/-!
# The calibration inequality for one test function

Setting: `M` modelled on `𝔼 (m + 1)`, `m ≥ 0`, complete and connected, `Ric ≥ m κ`, `μ` the Riemannian
volume, `ρ = d(p, ·)`, `0 < 2η < r`, `sn κ > 0` on `[r - 2η, r + η]`.  For `u` locally Lipschitz with values in
`[0, 1]` the sharp distributional Laplacian comparison applied to the test function
`φ = h(ρ) (1 - u)`, `h = θ / S`, gives (a.e. `h' + m (cs/sn) h = (rise - fall) / S`, `|∇ρ| = 1`)

`∫ (1 - u) fall(ρ) / S(ρ) ≤ ∫ (1 - u) rise(ρ) / S(ρ) + ∫ h(ρ) |∇u|`

(`calibration_step`, in `ℝ≥0∞`).  Here `rise = η⁻¹ 1_{(r-2η, r-η)}`, `fall = η⁻¹ 1_{(r, r+η)}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology RealInnerProductSpace

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

theorem locallyLipschitzOn_one_sub {M : Type u} [EMetricSpace M] {A : Set M} {u : M → ℝ}
    (hu : LocallyLipschitzOn A u) : LocallyLipschitzOn A (fun x ↦ 1 - u x) := by
  intro x hx
  obtain ⟨K, s, hs, hK⟩ := hu hx
  refine ⟨K, s, hs, fun y hy z hz ↦ ?_⟩
  have e : edist (1 - u y) (1 - u z) = edist (u y) (u z) := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show 1 - u y - (1 - u z) = -(u y - u z) by ring, abs_neg]
  rw [e]
  exact hK hy hz

theorem calibRise_nonneg {r η : ℝ} (hη : 0 < η) (τ : ℝ) : 0 ≤ calibRise r η τ := by
  unfold calibRise
  exact Set.indicator_nonneg (fun _ _ ↦ (inv_pos.2 hη).le) τ

theorem calibFall_nonneg {r η : ℝ} (hη : 0 < η) (τ : ℝ) : 0 ≤ calibFall r η τ := by
  unfold calibFall
  exact Set.indicator_nonneg (fun _ _ ↦ (inv_pos.2 hη).le) τ

theorem calibRise_le {r η : ℝ} (hη : 0 < η) (τ : ℝ) : calibRise r η τ ≤ η⁻¹ := by
  unfold calibRise
  by_cases h : τ ∈ Ioo (r - 2 * η) (r - η)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; exact (inv_pos.2 hη).le

theorem calibFall_le {r η : ℝ} (hη : 0 < η) (τ : ℝ) : calibFall r η τ ≤ η⁻¹ := by
  unfold calibFall
  by_cases h : τ ∈ Ioo r (r + η)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; exact (inv_pos.2 hη).le

theorem calibRise_eq_zero {r η τ : ℝ} (h : r + η < τ) (hη : 0 < η) : calibRise r η τ = 0 := by
  unfold calibRise
  exact Set.indicator_of_notMem (fun h' ↦ by linarith [h'.2]) _

theorem calibFall_eq_zero {r η τ : ℝ} (h : r + η < τ) : calibFall r η τ = 0 := by
  unfold calibFall
  exact Set.indicator_of_notMem (fun h' ↦ by linarith [h'.2]) _

theorem measurable_calibRise (r η : ℝ) : Measurable (calibRise r η) :=
  measurable_const.indicator measurableSet_Ioo

theorem measurable_calibFall (r η : ℝ) : Measurable (calibFall r η) :=
  measurable_const.indicator measurableSet_Ioo

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- Distance spheres `{x | d(p, x) = t}` are null. -/
theorem measure_distFn_eq_zero (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) (t : ℝ) :
    μ {x | distFn p x = t} = 0 := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  refine measure_mono_null (fun x hx ↦ ?_) (measure_sphere_eq_zero hμ hL t)
  have hne := edist_ne_top_of_connectedSpace p x
  have h : ENNReal.ofReal (distFn p x) = edist p x := ENNReal.ofReal_toReal hne
  have hx' : distFn p x = t := hx
  rw [hx'] at h
  show edist x p = ENNReal.ofReal t
  rw [edist_comm]
  exact h.symm

/-- A bounded measurable function vanishing outside a compact ball is integrable. -/
theorem integrable_of_bdd_supp (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {R C : ℝ}
    {f : M → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hs : ∀ x, R < distFn p x → f x = 0) : Integrable f μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK := isCompact_closedEBall_of_complete (m + 1) p (ENNReal.ofReal_ne_top (r := R))
  have hKm : MeasurableSet (closedEBall p (ENNReal.ofReal R)) := isClosed_closedEBall.measurableSet
  have hfin : μ (closedEBall p (ENNReal.ofReal R)) ≠ ⊤ := hK.measure_lt_top.ne
  have hg : Integrable ((closedEBall p (ENNReal.ofReal R)).indicator fun _ ↦ C) μ :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hfin)
  refine hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ closedEBall p (ENNReal.ofReal R)
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]; exact hb x
  · rw [Set.indicator_of_notMem hx]
    have hR : R < distFn p x := by
      by_cases hR0 : 0 ≤ R
      · exact lt_distFn_of_notMem_closedEBall hR0 hx
      · exact lt_of_lt_of_le (not_le.1 hR0) (distFn_nonneg p x)
    rw [hs x hR]; simp

/-- **The calibration inequality for one test function** (see the module docstring). -/
theorem calibration_step {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r η c : ℝ} (hη : 0 < η) (hη2 : 2 * η < r)
    (hsn : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < sn κ τ) (hc : 0 < c)
    (hS : ∀ τ ∈ Icc (r - 2 * η) (r + η), c ≤ modelArea (m + 1) κ τ)
    {u : M → ℝ} (hu : LocallyLipschitzOn univ u) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal ((1 - u x) * (calibFall r η (distFn p x) *
        calibW m κ (r - 2 * η) (r + η) (distFn p x))) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal ((1 - u x) * (calibRise r η (distFn p x) *
        calibW m κ (r - 2 * η) (r + η) (distFn p x))) ∂μ +
      ∫⁻ x, ENNReal.ofReal (calibH m κ r η (distFn p x) * ‖rgrad (E := 𝔼 (m + 1)) u x‖) ∂μ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have hSpos : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < modelArea (m + 1) κ τ :=
    fun τ hτ ↦ hc.trans_le (hS τ hτ)
  have hab : r - 2 * η ≤ r + η := by linarith
  set ρ : M → ℝ := distFn p with hρ
  set W : ℝ → ℝ := calibW m κ (r - 2 * η) (r + η) with hW
  set H : ℝ → ℝ := calibH m κ r η with hH
  have hH0 : ∀ τ, 0 ≤ H τ := calibH_nonneg hη hη2 hSpos
  have hHc : ∀ τ, H τ ≤ c⁻¹ := calibH_le hη hc hS
  have hW0 : ∀ τ, 0 < W τ := calibW_pos hab hSpos
  obtain ⟨KH, hKH⟩ := lipschitzWith_calibH (m := m) (κ := κ) hη hη2 hSpos
  obtain ⟨KW, hKW⟩ := lipschitzWith_calibW (m := m) (κ := κ) hab hSpos
  have hρ1 : LipschitzWith 1 ρ := lipschitzWith_distFn p
  have hHρ : LipschitzWith (KH * 1) (fun x ↦ H (ρ x)) := hKH.comp hρ1
  have hu' : LocallyLipschitzOn univ (fun x ↦ 1 - u x) := locallyLipschitzOn_one_sub hu
  set φ : M → ℝ := fun x ↦ H (ρ x) * (1 - u x) with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg (hH0 _) (sub_nonneg.2 (hu1 x))
  have hφloc : LocallyLipschitzOn univ φ :=
    locallyLipschitzOn_mul_of_bounded hHρ (a := c⁻¹) (b := 1)
      (fun x ↦ by rw [abs_of_nonneg (hH0 _)]; exact hHc _) hu'
      (fun x ↦ by rw [abs_of_nonneg (sub_nonneg.2 (hu1 x))]; linarith [hu0 x])
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (K := closedEBall p (ENNReal.ofReal (r + η)))
      (isCompact_closedEBall_of_complete (m + 1) p ENNReal.ofReal_ne_top) fun x hx ↦ ?_
    have := lt_distFn_of_notMem_closedEBall (by linarith) hx
    have h0 : H (ρ x) = 0 := calibH_eq_zero_of_ge hη this.le
    show H (ρ x) * (1 - u x) = 0
    rw [h0, zero_mul]
  obtain ⟨KΦ, hΦ⟩ := exists_lipschitzWith_of_locallyLipschitzOn_of_hasCompactSupport hφloc hφc
  have hpφ : p ∉ tsupport φ := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hlt : ρ p < r - 2 * η := by
      have : ρ p = 0 := by simp [hρ, distFn]
      rw [this]; linarith
    filter_upwards [(continuous_distFn p).continuousAt.eventually (gt_mem_nhds hlt)] with x hx
    show H (ρ x) * (1 - u x) = 0
    have h0 : H (ρ x) = 0 := calibH_eq_zero_of_le hη hx.le
    rw [h0, zero_mul]
  obtain ⟨hmG0, hcmp0⟩ := laplacianComparison_distrib_of_notMem_tsupport hRic hμ p hΦ hφc hφ0 hpφ
  have hFint := integrable_inner_rgrad_of_lipschitzWith hμ hρ1 hΦ hφc
  set F : M → ℝ := fun y ↦ ⟪rgrad (E := 𝔼 (m + 1)) ρ y, rgrad (E := 𝔼 (m + 1)) φ y⟫ with hF
  set G : M → ℝ := fun y ↦ cs κ (ρ y) / sn κ (ρ y) * φ y with hG
  set A : M → ℝ := fun y ↦ -F y - m * G y with hA
  have hmG : Integrable (fun y ↦ (m : ℝ) * G y) μ := hmG0
  have hcmp : -∫ y, F y ∂μ ≤ ∫ y, (m : ℝ) * G y ∂μ := hcmp0
  have hnF : Integrable (fun y ↦ -F y) μ := hFint.neg
  have hAint : Integrable A μ := hnF.sub hmG
  have hA0 : ∫ y, A y ∂μ ≤ 0 := by
    have : ∫ y, A y ∂μ = -∫ y, F y ∂μ - ∫ y, (m : ℝ) * G y ∂μ := by
      simp only [hA]
      rw [integral_sub hnF hmG, integral_neg]
    linarith
  set Yr : M → ℝ := fun y ↦ (1 - u y) * (calibRise r η (ρ y) * W (ρ y)) with hYr
  set Yf : M → ℝ := fun y ↦ (1 - u y) * (calibFall r η (ρ y) * W (ρ y)) with hYf
  set X : M → ℝ := fun y ↦ H (ρ y) * ⟪rgrad (E := 𝔼 (m + 1)) ρ y, rgrad (E := 𝔼 (m + 1)) u y⟫
    with hX
  have hae : ∀ᵐ y ∂μ, A y = X y - Yr y + Yf y ∧
      ‖X y‖ ≤ H (ρ y) * ‖rgrad (E := 𝔼 (m + 1)) u y‖ := by
    have hk : ∀ t : ℝ, ∀ᵐ y ∂μ, ρ y ≠ t := fun t ↦ by
      rw [ae_iff]
      simpa using measure_distFn_eq_zero hμ p t
    have hud' : ∀ᵐ y ∂μ, MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) u y := by
      simpa [Measure.restrict_univ] using
        ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ hu
    filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ hρ1, hud',
      ae_norm_rgrad_distFn (Nat.add_one_pos m) hμ p, hk (r - 2 * η), hk (r - η), hk r,
      hk (r + η)] with y hρd hud hnorm k1 k2 k3 k4
    obtain ⟨D, hD, hDid⟩ := calibH_hasDerivAt hη hsn k1 k2 k3 k4
    have hHd : DifferentiableAt ℝ H (ρ y) := hD.differentiableAt
    have hHρd : MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (fun z ↦ H (ρ z)) y :=
      hHd.comp_mdifferentiableAt hρd
    have hud1 : MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (fun z ↦ 1 - u z) y :=
      (differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id).comp_mdifferentiableAt hud
    have hcomp : rgrad (E := 𝔼 (m + 1)) (fun z ↦ H (ρ z)) y = D • rgrad (E := 𝔼 (m + 1)) ρ y := by
      rw [rgrad_comp hHd hρd, hD.deriv]
    have h1u : rgrad (E := 𝔼 (m + 1)) (fun z ↦ 1 - u z) y = -rgrad (E := 𝔼 (m + 1)) u y := by
      rw [rgrad_comp (h := fun t : ℝ ↦ 1 - t)
        (differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id) hud]
      simp
    have hgφ : rgrad (E := 𝔼 (m + 1)) φ y =
        H (ρ y) • rgrad (E := 𝔼 (m + 1)) (fun z ↦ 1 - u z) y +
          (1 - u y) • rgrad (E := 𝔼 (m + 1)) (fun z ↦ H (ρ z)) y :=
      rgrad_mul hHρd hud1
    have hFy : F y = -(H (ρ y) * ⟪rgrad (E := 𝔼 (m + 1)) ρ y, rgrad (E := 𝔼 (m + 1)) u y⟫) +
        (1 - u y) * D := by
      simp only [hF]
      rw [hgφ, h1u, hcomp, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
      ring
    refine ⟨?_, ?_⟩
    · simp only [hA, hFy, hG, hφ, hX, hYr, hYf]
      linear_combination (-(1 - u y)) * hDid
    · simp only [hX]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hH0 _)]
      refine mul_le_mul_of_nonneg_left ?_ (hH0 _)
      calc ‖⟪rgrad (E := 𝔼 (m + 1)) ρ y, rgrad (E := 𝔼 (m + 1)) u y⟫‖
          ≤ ‖rgrad (E := 𝔼 (m + 1)) ρ y‖ * ‖rgrad (E := 𝔼 (m + 1)) u y‖ :=
            norm_inner_le_norm _ _
        _ = _ := by rw [hnorm, one_mul]
  -- integrability of the two bump terms
  have hum : Measurable u := (continuousOn_univ.1 hu.continuousOn).measurable
  have hρm : Measurable ρ := (continuous_distFn p).measurable
  have hWm : Measurable W := hKW.continuous.measurable
  have hWb : ∀ τ, W τ ≤ c⁻¹ := calibW_le hab hc hS
  have h1u0 : ∀ x, 0 ≤ 1 - u x := fun x ↦ sub_nonneg.2 (hu1 x)
  have h1u1 : ∀ x, 1 - u x ≤ 1 := fun x ↦ by linarith [hu0 x]
  have hint : ∀ b : ℝ → ℝ, Measurable b → (∀ τ, 0 ≤ b τ) → (∀ τ, b τ ≤ η⁻¹) →
      (∀ τ, r + η < τ → b τ = 0) →
      Integrable (fun y ↦ (1 - u y) * (b (ρ y) * W (ρ y))) μ ∧
        ∀ y, 0 ≤ (1 - u y) * (b (ρ y) * W (ρ y)) := by
    intro b hbm hb0 hb1 hbs
    have hnn : ∀ y, 0 ≤ (1 - u y) * (b (ρ y) * W (ρ y)) := fun y ↦
      mul_nonneg (h1u0 y) (mul_nonneg (hb0 _) (hW0 _).le)
    refine ⟨integrable_of_bdd_supp hμ p (R := r + η) (C := η⁻¹ * c⁻¹)
      (((measurable_const.sub hum).mul ((hbm.comp hρm).mul (hWm.comp hρm)))) (fun y ↦ ?_)
      (fun y hy ↦ by rw [hbs _ hy]; simp), hnn⟩
    rw [abs_of_nonneg (hnn y)]
    calc (1 - u y) * (b (ρ y) * W (ρ y)) ≤ 1 * (η⁻¹ * c⁻¹) :=
          mul_le_mul (h1u1 y) (mul_le_mul (hb1 _) (hWb _) (hW0 _).le (inv_pos.2 hη).le)
            (mul_nonneg (hb0 _) (hW0 _).le) zero_le_one
      _ = η⁻¹ * c⁻¹ := one_mul _
  obtain ⟨hYrint, hYr0⟩ := hint (calibRise r η) (measurable_calibRise r η) (calibRise_nonneg hη)
    (calibRise_le hη) (fun τ hτ ↦ calibRise_eq_zero hτ hη)
  obtain ⟨hYfint, hYf0⟩ := hint (calibFall r η) (measurable_calibFall r η) (calibFall_nonneg hη)
    (calibFall_le hη) (fun τ hτ ↦ calibFall_eq_zero hτ)
  have hAeq : A =ᵐ[μ] fun y ↦ X y - Yr y + Yf y := hae.mono fun y hy ↦ hy.1
  have hXint : Integrable X μ := by
    have : Integrable (fun y ↦ A y + (Yr y - Yf y)) μ := hAint.add (hYrint.sub hYfint)
    refine this.congr (hAeq.mono fun y hy ↦ ?_)
    simp only [hy]; ring
  have hI : ∫ y, X y ∂μ - ∫ y, Yr y ∂μ + ∫ y, Yf y ∂μ ≤ 0 := by
    have h1 : ∫ y, A y ∂μ = ∫ y, (X y - Yr y + Yf y) ∂μ := integral_congr_ae hAeq
    have a1 : Integrable (fun y ↦ X y - Yr y) μ := hXint.sub hYrint
    rw [integral_add a1 hYfint, integral_sub hXint hYrint] at h1
    linarith
  have hnX : -∫ y, X y ∂μ ≤ ∫ y, ‖X y‖ ∂μ := by
    have := norm_integral_le_integral_norm (μ := μ) X
    rw [Real.norm_eq_abs] at this
    linarith [neg_le_abs (∫ y, X y ∂μ)]
  have hreal : ∫ y, Yf y ∂μ ≤ ∫ y, Yr y ∂μ + ∫ y, ‖X y‖ ∂μ := by linarith
  have e1 : ENNReal.ofReal (∫ y, Yf y ∂μ) = ∫⁻ y, ENNReal.ofReal (Yf y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hYfint (ae_of_all _ hYf0)
  have e2 : ENNReal.ofReal (∫ y, Yr y ∂μ) = ∫⁻ y, ENNReal.ofReal (Yr y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hYrint (ae_of_all _ hYr0)
  have e3 : ENNReal.ofReal (∫ y, ‖X y‖ ∂μ) = ∫⁻ y, ‖X y‖ₑ ∂μ :=
    ofReal_integral_norm_eq_lintegral_enorm hXint
  have hn0 : 0 ≤ ∫ y, ‖X y‖ ∂μ := integral_nonneg fun y ↦ norm_nonneg _
  have hr0 : 0 ≤ ∫ y, Yr y ∂μ := integral_nonneg hYr0
  calc ∫⁻ y, ENNReal.ofReal (Yf y) ∂μ = ENNReal.ofReal (∫ y, Yf y ∂μ) := e1.symm
    _ ≤ ENNReal.ofReal (∫ y, Yr y ∂μ + ∫ y, ‖X y‖ ∂μ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (∫ y, Yr y ∂μ) + ENNReal.ofReal (∫ y, ‖X y‖ ∂μ) :=
        ENNReal.ofReal_add hr0 hn0
    _ = ∫⁻ y, ENNReal.ofReal (Yr y) ∂μ + ∫⁻ y, ‖X y‖ₑ ∂μ := by rw [e2, e3]
    _ ≤ ∫⁻ y, ENNReal.ofReal (Yr y) ∂μ +
        ∫⁻ y, ENNReal.ofReal (H (ρ y) * ‖rgrad (E := 𝔼 (m + 1)) u y‖) ∂μ := by
        refine add_le_add le_rfl (lintegral_mono_ae (hae.mono fun y hy ↦ ?_))
        rw [← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal hy.2

end RicciGeometry
