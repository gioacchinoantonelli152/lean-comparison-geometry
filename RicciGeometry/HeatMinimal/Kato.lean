module

public import RicciGeometry.HeatMinimal.MarkovChain
public import RicciGeometry.HeatMinimal.H10Bridge

/-!
# Kato-type inequality

For `p ≥ 0` smooth on `U` with `IsH10Limit p`, `∇p, Δp ∈ L²(U)` and `Δp = 0 = ∇p` on `{p = 0}`, and `h ≥ 0`
smooth and bounded with bounded gradient on `U`:
`∫_U h Δp ≤ -∫_U ⟨∇h, ∇p⟩` (`hmKato`).

Proof: test the pairing `hmPairing` with `h · G_c(p)`, `G_c(t) = smoothTransition(c t)`, drop the nonnegative
term `∫ h G_c'(p) |∇p|²`, and let `c → ∞`.

Honest extra hypothesis: `μ U < ⊤` (needed for the integrals to be meaningful, since `h` is only bounded and
`Δp` only `L²`).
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

/-- The cutoff `G_c(t) = smoothTransition (c t)` used in the Kato argument. -/
def hmKatoG (c t : ℝ) : ℝ := Real.smoothTransition (c * t)

theorem hmKatoG_contDiff (c : ℝ) : ContDiff ℝ ∞ (hmKatoG c) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem hmKatoG_zero (c : ℝ) : hmKatoG c 0 = 0 := by simp [hmKatoG]

theorem hmKatoG_nonneg (c t : ℝ) : 0 ≤ hmKatoG c t := Real.smoothTransition.nonneg _

theorem hmKatoG_le_one (c t : ℝ) : hmKatoG c t ≤ 1 := Real.smoothTransition.le_one _

theorem hmKatoG_monotone {c : ℝ} (hc : 0 ≤ c) : Monotone (hmKatoG c) :=
  Real.smoothTransition.monotone.comp fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc

theorem hmKatoG_eq_one {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hct : 1 ≤ c * t) :
    hmKatoG c t = 1 := by
  have := hc; have := ht
  exact Real.smoothTransition.one_of_one_le hct

theorem hm_smoothTransition_contDiff : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem hm_deriv_smoothTransition_bdd : ∃ D : ℝ, ∀ t, |deriv Real.smoothTransition t| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    hm_smoothTransition_contDiff.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have h1 := hD t ht
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.1 ht with h | h
      · have h' : t < 0 := not_le.1 h
        have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 :=
          (eventually_lt_nhds h').mono fun y hy ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have h' : 1 < t := not_le.1 h
        have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 :=
          (eventually_gt_nhds h').mono fun y hy ↦ Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [h0]; simp

theorem hmKatoG_deriv_bdd (c : ℝ) : ∃ L : ℝ, ∀ t, |deriv (hmKatoG c) t| ≤ L := by
  obtain ⟨D, hD⟩ := hm_deriv_smoothTransition_bdd
  refine ⟨|c| * D, fun t ↦ ?_⟩
  have hd : HasDerivAt (hmKatoG c) (deriv Real.smoothTransition (c * t) * c) t := by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (c * t)) (c * t) :=
      ((hm_smoothTransition_contDiff.differentiable (by simp)) (c * t)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    convert h1.scomp t h2 using 1
    · rfl
    · rw [smul_eq_mul, mul_comm]
  rw [hd.deriv, abs_mul]
  calc |deriv Real.smoothTransition (c * t)| * |c| ≤ D * |c| :=
        mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _)
    _ = |c| * D := mul_comm _ _

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Set M}

theorem hm_kato_int_of_sq {f : M → ℝ} (hm : AEStronglyMeasurable f (μ.restrict U))
    (hsq : IntegrableOn (fun x ↦ f x ^ 2) U μ) (hUf : μ U < ⊤) : IntegrableOn f U μ := by
  have hc : IntegrableOn (fun _ : M ↦ (1 : ℝ)) U μ := integrableOn_const hUf.ne
  refine (hc.add hsq).mono' hm (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1), abs_nonneg (f x)]

theorem hm_kato_int_mul (hUm : MeasurableSet U) {f w : M → ℝ} {B : ℝ}
    (hf : IntegrableOn f U μ) (hw : AEStronglyMeasurable w (μ.restrict U))
    (hb : ∀ x ∈ U, |w x| ≤ B) : IntegrableOn (fun x ↦ w x * f x) U μ := by
  refine (hf.norm.const_mul B).mono' (hw.mul hf.aestronglyMeasurable)
    ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_))
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

/-- Fixed-cutoff inequality: `∫_U h G(p) Δp ≤ -∫_U G(p) ⟨∇h,∇p⟩`. -/
theorem hm_kato_cutoff (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (hUf : μ U < ⊤)
    {p h : M → ℝ}
    (hp : IsH10Limit (n := n) μ U p) (hps : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ p U)
    (hgp : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖ ^ 2) U μ)
    (hΔp : IntegrableOn (fun x ↦ rlap (𝔼 n) p x ^ 2) U μ)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (hh0 : ∀ x, 0 ≤ h x) {B : ℝ}
    (hb : ∀ x ∈ U, |h x| ≤ B ∧ ‖rgrad (E := 𝔼 n) h x‖ ≤ B) (hB0 : 0 ≤ B) {c : ℝ}
    (hc : 0 ≤ c) :
    ∫ x in U, h x * hmKatoG c (p x) * rlap (𝔼 n) p x ∂μ ≤
      -∫ x in U, hmKatoG c (p x) * ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ ∂μ := by
  have hUm := hU.measurableSet
  have hGs := hmKatoG_contDiff c
  obtain ⟨L, hL⟩ := hmKatoG_deriv_bdd c
  have hgs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z ↦ hmKatoG c (p z)) U :=
    hGs.contMDiff.comp_contMDiffOn hps
  have hv : IsH10Limit (n := n) μ U (hmKatoG c ∘ p) :=
    hmIsH10Limit_comp_smooth hμ hU hp hps hGs (hmKatoG_zero c) hL
  have hv' : IsH10Limit (n := n) μ U (h * (hmKatoG c ∘ p)) :=
    hmIsH10Limit_mul_smooth hU hv hgs hh ⟨B, hb⟩
  have hpair := hmPairing hμ hU hv' hps hgp hΔp
  -- integrability
  have hΔm : AEStronglyMeasurable (fun x ↦ rlap (𝔼 n) p x) (μ.restrict U) :=
    ContinuousOn.aestronglyMeasurable (hm_continuousOn_rlap hU hps) hUm
  have hΔi : IntegrableOn (fun x ↦ rlap (𝔼 n) p x) U μ := hm_kato_int_of_sq hΔm hΔp hUf
  have hgm : AEStronglyMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖) (μ.restrict U) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_norm_rgrad_sq (n := n) p)).congr
      (Eventually.of_forall fun x ↦ Real.sqrt_sq (norm_nonneg _))
  have hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖) U μ := hm_kato_int_of_sq hgm
    (by simpa using hgp) hUf
  have hhm : AEStronglyMeasurable h (μ.restrict U) := hh.continuous.aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun x ↦ hmKatoG c (p x)) (μ.restrict U) :=
    hgs.continuousOn.aestronglyMeasurable hUm
  have hhGm : AEStronglyMeasurable (fun x ↦ h x * hmKatoG c (p x)) (μ.restrict U) := hhm.mul hGm
  have hI1 : IntegrableOn (fun x ↦ (h x * hmKatoG c (p x)) * rlap (𝔼 n) p x) U μ :=
    hm_kato_int_mul hUm hΔi hhGm (B := B) fun x hx ↦ by
      rw [abs_mul, abs_of_nonneg (hmKatoG_nonneg c (p x))]
      calc |h x| * hmKatoG c (p x) ≤ B * 1 :=
            mul_le_mul (hb x hx).1 (hmKatoG_le_one c _) (hmKatoG_nonneg c _) hB0
        _ = B := mul_one B
  have hinn : IntegrableOn (fun x ↦ ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫) U μ := by
    refine (hgi.const_mul B).mono'
      (aemeasurable_inner_rgrad (n := n) (μ := μ.restrict U) h p).aestronglyMeasurable
      ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb x hx).2 (norm_nonneg _))
  have hI2 : IntegrableOn (fun x ↦ hmKatoG c (p x) * ⟪rgrad (E := 𝔼 n) h x,
      rgrad (E := 𝔼 n) p x⟫) U μ :=
    hm_kato_int_mul hUm hinn hGm (B := 1) fun x _ ↦ by
      rw [abs_of_nonneg (hmKatoG_nonneg c _)]; exact hmKatoG_le_one c _
  have hGd : Continuous (deriv (hmKatoG c)) := hGs.continuous_deriv (by simp)
  have hwm : AEStronglyMeasurable (fun x ↦ h x * deriv (hmKatoG c) (p x)) (μ.restrict U) :=
    hhm.mul ((hGd.comp_continuousOn hps.continuousOn).aestronglyMeasurable hUm)
  have hA : IntegrableOn (fun x ↦ (h x * deriv (hmKatoG c) (p x)) *
      ‖rgrad (E := 𝔼 n) p x‖ ^ 2) U μ :=
    hm_kato_int_mul hUm hgp hwm (B := B * L) fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul (hb x hx).1 (hL _) (abs_nonneg _) hB0
  have hGmono := hmKatoG_monotone hc
  have hid : ∀ x ∈ U, ⟪rgrad (E := 𝔼 n) (h * (hmKatoG c ∘ p)) x, rgrad (E := 𝔼 n) p x⟫ =
      (h x * deriv (hmKatoG c) (p x)) * ‖rgrad (E := 𝔼 n) p x‖ ^ 2 +
        hmKatoG c (p x) * ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ := fun x hx ↦ by
    have hh1 : MDiffAt h x := (hh x).mdifferentiableAt (by simp)
    have hp1 : MDiffAt p x := (hps.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hg1 : MDiffAt (fun z ↦ hmKatoG c (p z)) x :=
      (hgs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have e := rgrad_mul (E := 𝔼 n) hh1 hg1
    have e2 := rgrad_comp (E := 𝔼 n) ((hGs.differentiable (by simp)) (p x)) hp1
    change ⟪rgrad (E := 𝔼 n) (fun z ↦ h z * hmKatoG c (p z)) x, _⟫ = _
    rw [e, e2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hsplit : ∫ x in U, ⟪rgrad (E := 𝔼 n) (h * (hmKatoG c ∘ p)) x, rgrad (E := 𝔼 n) p x⟫ ∂μ =
      (∫ x in U, (h x * deriv (hmKatoG c) (p x)) * ‖rgrad (E := 𝔼 n) p x‖ ^ 2 ∂μ) +
        ∫ x in U, hmKatoG c (p x) * ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ ∂μ := by
    rw [setIntegral_congr_fun hUm hid]
    exact integral_add hA hI2
  have hAnn : 0 ≤ ∫ x in U, (h x * deriv (hmKatoG c) (p x)) *
      ‖rgrad (E := 𝔼 n) p x‖ ^ 2 ∂μ :=
    setIntegral_nonneg hUm fun x _ ↦
      mul_nonneg (mul_nonneg (hh0 x) hGmono.deriv_nonneg) (sq_nonneg _)
  have hrhs : ∫ x in U, (h * (hmKatoG c ∘ p)) x * rlap (𝔼 n) p x ∂μ =
      ∫ x in U, h x * hmKatoG c (p x) * rlap (𝔼 n) p x ∂μ := rfl
  rw [hsplit, hrhs] at hpair
  linarith

/-- **Kato-type inequality.** -/
theorem hmKato (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (hUf : μ U < ⊤) {p h : M → ℝ}
    (hp : IsH10Limit (n := n) μ U p) (hps : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ p U)
    (hp0 : ∀ x ∈ U, 0 ≤ p x)
    (hgp : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖ ^ 2) U μ)
    (hΔp : IntegrableOn (fun x ↦ rlap (𝔼 n) p x ^ 2) U μ)
    (hzero : ∀ x ∈ U, p x = 0 → rlap (𝔼 n) p x = 0 ∧ rgrad (E := 𝔼 n) p x = 0)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (hh0 : ∀ x, 0 ≤ h x)
    (hb : ∃ B : ℝ, ∀ x ∈ U, |h x| ≤ B ∧ ‖rgrad (E := 𝔼 n) h x‖ ≤ B) :
    ∫ x in U, h x * rlap (𝔼 n) p x ∂μ ≤
      -∫ x in U, ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ ∂μ := by
  have hUm := hU.measurableSet
  obtain ⟨B0, hB0⟩ := hb
  set B := max B0 0 with hBdef
  have hBb : ∀ x ∈ U, |h x| ≤ B ∧ ‖rgrad (E := 𝔼 n) h x‖ ≤ B := fun x hx ↦
    ⟨(hB0 x hx).1.trans (le_max_left _ _), (hB0 x hx).2.trans (le_max_left _ _)⟩
  have hBn : 0 ≤ B := le_max_right _ _
  have hΔm : AEStronglyMeasurable (fun x ↦ rlap (𝔼 n) p x) (μ.restrict U) :=
    ContinuousOn.aestronglyMeasurable (hm_continuousOn_rlap hU hps) hUm
  have hΔi : IntegrableOn (fun x ↦ rlap (𝔼 n) p x) U μ := hm_kato_int_of_sq hΔm hΔp hUf
  have hgm : AEStronglyMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖) (μ.restrict U) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_norm_rgrad_sq (n := n) p)).congr
      (Eventually.of_forall fun x ↦ Real.sqrt_sq (norm_nonneg _))
  have hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖) U μ := hm_kato_int_of_sq hgm
    (by simpa using hgp) hUf
  have hhm : AEStronglyMeasurable h (μ.restrict U) := hh.continuous.aestronglyMeasurable
  have hinn : IntegrableOn (fun x ↦ ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫) U μ := by
    refine (hgi.const_mul B).mono'
      (aemeasurable_inner_rgrad (n := n) (μ := μ.restrict U) h p).aestronglyMeasurable
      ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hBb x hx).2 (norm_nonneg _))
  have hI1 : IntegrableOn (fun x ↦ h x * rlap (𝔼 n) p x) U μ :=
    hm_kato_int_mul hUm hΔi hhm (B := B) fun x hx ↦ (hBb x hx).1
  -- the cutoffs `c = k + 1`
  have hk : ∀ k : ℕ, ∫ x in U, h x * hmKatoG ((k : ℝ) + 1) (p x) * rlap (𝔼 n) p x ∂μ ≤
      -∫ x in U, hmKatoG ((k : ℝ) + 1) (p x) * ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ ∂μ :=
    fun k ↦ hm_kato_cutoff hμ hU hUf hp hps hgp hΔp hh hh0 hBb hBn (by positivity)
  -- pointwise limits
  have hlim : ∀ x ∈ U, Tendsto (fun k : ℕ ↦ hmKatoG ((k : ℝ) + 1) (p x)) atTop (𝓝 1) ∨
      (p x = 0) := fun x hx ↦ by
    by_cases h0 : p x = 0
    · exact Or.inr h0
    · left
      have hpos : 0 < p x := lt_of_le_of_ne (hp0 x hx) (Ne.symm h0)
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ k : ℕ in atTop, 1 / p x ≤ (k : ℝ) + 1 := by
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / p x)
        filter_upwards [eventually_ge_atTop N] with k hk
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      filter_upwards [this] with k hk
      refine (hmKatoG_eq_one (by positivity) hpos ?_).symm
      rwa [div_le_iff₀ hpos] at hk
  have hGmeas : ∀ c : ℝ, AEStronglyMeasurable (fun x ↦ hmKatoG c (p x)) (μ.restrict U) := fun c ↦
    ((hmKatoG_contDiff c).continuous.comp_continuousOn hps.continuousOn).aestronglyMeasurable hUm
  have hT1 : Tendsto (fun k : ℕ ↦ ∫ x in U, h x * hmKatoG ((k : ℝ) + 1) (p x) *
      rlap (𝔼 n) p x ∂μ) atTop (𝓝 (∫ x in U, h x * rlap (𝔼 n) p x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x * rlap (𝔼 n) p x‖)
      (fun k ↦ (hhm.mul (hGmeas _)).mul hΔm) hI1.norm (fun k ↦ ?_) ?_
    · refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
      have hG := hmKatoG_nonneg ((k : ℝ) + 1) (p x)
      have hG1 := hmKatoG_le_one ((k : ℝ) + 1) (p x)
      have e : h x * hmKatoG ((k : ℝ) + 1) (p x) * rlap (𝔼 n) p x =
          hmKatoG ((k : ℝ) + 1) (p x) * (h x * rlap (𝔼 n) p x) := by ring
      rw [e, norm_mul, Real.norm_eq_abs (hmKatoG _ _), abs_of_nonneg hG]
      calc hmKatoG ((k : ℝ) + 1) (p x) * ‖h x * rlap (𝔼 n) p x‖ ≤
          1 * ‖h x * rlap (𝔼 n) p x‖ := by gcongr
        _ = _ := one_mul _
    · refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
      rcases hlim x hx with hl | h0
      · simpa using (hl.const_mul (h x)).mul_const (rlap (𝔼 n) p x)
      · simp [(hzero x hx h0).1]
  have hT2 : Tendsto (fun k : ℕ ↦ ∫ x in U, hmKatoG ((k : ℝ) + 1) (p x) *
      ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ ∂μ) atTop
      (𝓝 (∫ x in U, ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫‖)
      (fun k ↦ (hGmeas _).mul hinn.aestronglyMeasurable) hinn.norm (fun k ↦ ?_) ?_
    · refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
      rw [norm_mul]
      have hG := hmKatoG_nonneg ((k : ℝ) + 1) (p x)
      have hG1 := hmKatoG_le_one ((k : ℝ) + 1) (p x)
      rw [Real.norm_eq_abs (hmKatoG _ _), abs_of_nonneg hG]
      calc hmKatoG ((k : ℝ) + 1) (p x) * ‖⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫‖ ≤
          1 * ‖⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫‖ := by gcongr
        _ = _ := one_mul _
    · refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
      rcases hlim x hx with hl | h0
      · simpa using hl.mul_const ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) p x⟫
      · simp [(hzero x hx h0).2]
  exact le_of_tendsto_of_tendsto' hT1 hT2.neg hk

end RicciGeometry
