module

public import RicciGeometry.Heat.DaviesMono

/-!
# The initial limit and the Davies–Gaffney estimate

For `H` with `IsHeatKernel n μ H` (`μ` the Riemannian volume, `M` complete and connected) and an **open**
set `A` with compact closure (no curvature hypothesis is used):

* `tendsto_setIntegral_compl_heatKernel`: for `z ∈ A`, `∫_{M ∖ A} H(x, z, σ) dμ(x) → 0` as `σ → 0⁺`
  (the weak initial condition tested against a smooth bump supported in `A` and equal to `1` at `z`,
  together with `H ≥ 0` and `∫ H ≤ 1`);
* `tendsto_setIntegral_compl_daviesV`: `∫_{M ∖ A} v(σ) dμ → 0` (Tonelli and dominated convergence in `z`);
* `eventually_daviesEnergyInf_le`: `limsup_{σ → 0⁺} E_∞(σ) ≤ μ(A)` (the weight vanishes on `A`, `v ≤ 1`,
  and the weight is bounded by `e^{ρ²/(2 s₀)}` off `A`);
* `davies_gaffney`: `∫_B ∫_A H(x, z, t) dμ(z) dμ(x) ≤ √(μ(A) μ(B)) exp (-r²/(4t))` when `B` is measurable,
  of finite measure, and at distance `≥ r` from `A` (take `ρ = r`, let `s₀ → 0`, then Cauchy–Schwarz on `B`).

The openness of `A` is the honest hypothesis of the limit: boundary points of `A` do not see the weak
initial condition.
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

section DaviesGaffney

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}
  {ρ s₀ : ℝ}

/-- A smooth compactly supported bump function, `0 ≤ φ ≤ 1`, equal to `1` at a point `z` of an open set
`A` and vanishing outside `A`. -/
theorem exists_bump_of_mem_isOpen (hAo : IsOpen A) {z : M} (hz : z ∈ A) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ φ z = 1 ∧ ∀ x, x ∉ A → φ x = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, 𝔼 n)) z).mem_iff.1
    (hAo.mem_nhds hz)
  refine ⟨f, f.contMDiff, f.hasCompactSupport, fun x ↦ ⟨f.nonneg, f.le_one⟩, f.eq_one, fun x hx ↦ ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hf h))

/-- **Initial limit, mass outside an open set**: for `z ∈ A` open, `∫_{M ∖ A} H(x, z, σ) dμ(x) → 0`
as `σ → 0⁺` (from the weak initial condition with a bump function, `0 ≤ H`, `∫ H ≤ 1`). -/
theorem tendsto_setIntegral_compl_heatKernel (hH : IsHeatKernel n μ H) (hAo : IsOpen A) {z : M}
    (hz : z ∈ A) :
    Tendsto (fun σ ↦ ∫ x in Aᶜ, H x z σ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨φ, hφs, hφc, hφ01, hφz, hφA⟩ := exists_bump_of_mem_isOpen (n := n) hAo hz
  have hini := hH.initial z φ hφs hφc
  have hlim : Tendsto (fun σ ↦ 1 - ∫ x, H x z σ * φ x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa [hφz] using (tendsto_const_nhds (x := (1 : ℝ))).sub hini
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun σ hσ ↦
    setIntegral_nonneg hAo.measurableSet.compl fun x _ ↦ (hH.pos x z σ hσ).le)
    (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_) hlim
  have hHi := hH.integrable z σ hσ
  have hbd : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2
  have hHφ : Integrable (fun x ↦ H x z σ * φ x) μ :=
    hHi.mul_bdd hφs.continuous.aestronglyMeasurable (Eventually.of_forall hbd)
  have hint : Integrable (fun x ↦ H x z σ * (1 - φ x)) μ := by
    have := hHi.sub hHφ
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  calc ∫ x in Aᶜ, H x z σ ∂μ = ∫ x in Aᶜ, H x z σ * (1 - φ x) ∂μ :=
        setIntegral_congr_fun hAo.measurableSet.compl fun x hx ↦ by simp [hφA x hx]
    _ ≤ ∫ x, H x z σ * (1 - φ x) ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall fun x ↦
          mul_nonneg (hH.pos x z σ hσ).le (by linarith [(hφ01 x).2]))
    _ = ∫ x, H x z σ ∂μ - ∫ x, H x z σ * φ x ∂μ := by
        rw [← integral_sub hHi hHφ]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only; ring
    _ ≤ 1 - ∫ x, H x z σ * φ x ∂μ := by linarith [hH.mass_le z σ hσ]

/-- Tonelli: `∫⁻_{x ∈ Aᶜ} v(σ, x) = ∫⁻_{z ∈ A} ∫⁻_{x ∈ Aᶜ} H(x, z, σ)`. -/
theorem lintegral_compl_daviesV_eq (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ x in Aᶜ, ENNReal.ofReal (daviesV μ H A σ x) ∂μ =
      ∫⁻ z in A, ∫⁻ x in Aᶜ, ENNReal.ofReal (H x z σ) ∂μ ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hc := continuous_heatKernel_slice hH hσ
  have e1 : ∀ x, ENNReal.ofReal (daviesV μ H A σ x) =
      ∫⁻ z in A, ENNReal.ofReal (H x z σ) ∂μ := by
    intro x
    have hi : IntegrableOn (fun z ↦ H x z σ) A μ :=
      ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        hA).mono_set subset_closure
    exact ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z ↦ (hH.pos x z σ hσ).le)
  simp_rw [e1]
  have hmeas : Measurable (fun q : M × M ↦ ENNReal.ofReal (H q.1 q.2 σ)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  exact lintegral_lintegral_swap (f := fun x z ↦ ENNReal.ofReal (H x z σ)) hmeas.aemeasurable

/-- **Initial limit for `v`**: `∫_{M ∖ A} v(σ) dμ → 0` as `σ → 0⁺`, for `A` open with compact closure. -/
theorem tendsto_setIntegral_compl_daviesV (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAo : IsOpen A) (hA : IsCompact (closure A)) :
    Tendsto (fun σ ↦ ∫ x in Aᶜ, daviesV μ H A σ x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hAm := hAo.measurableSet
  have hAfin : μ A ≠ ⊤ := measure_ne_top_of_isCompact_closure hμ hA
  have hL : Tendsto (fun σ ↦ ∫⁻ x in Aᶜ, ENNReal.ofReal (daviesV μ H A σ x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hcongr : (fun σ ↦ ∫⁻ z in A, ∫⁻ x in Aᶜ, ENNReal.ofReal (H x z σ) ∂μ ∂μ) =ᶠ[𝓝[>] 0]
        fun σ ↦ ∫⁻ x in Aᶜ, ENNReal.ofReal (daviesV μ H A σ x) ∂μ :=
      eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦
        (lintegral_compl_daviesV_eq hH hμ hA hσ).symm
    refine Tendsto.congr' hcongr ?_
    have hmeasF : ∀ᶠ σ in 𝓝[>] (0 : ℝ), Measurable
        (fun z ↦ ∫⁻ x in Aᶜ, ENNReal.ofReal (H x z σ) ∂μ) :=
      eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ by
        have hc := continuous_heatKernel_slice hH hσ
        exact (ENNReal.measurable_ofReal.comp hc.measurable).lintegral_prod_left'
    have hbd : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂(μ.restrict A),
        (∫⁻ x in Aᶜ, ENNReal.ofReal (H x z σ) ∂μ) ≤ 1 :=
      eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ Eventually.of_forall fun z ↦ by
        have hi : IntegrableOn (fun x ↦ H x z σ) Aᶜ μ := (hH.integrable z σ hσ).integrableOn
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x ↦ (hH.pos x z σ hσ).le)]
        refine ENNReal.ofReal_le_one.2 ?_
        exact (setIntegral_le_integral (hH.integrable z σ hσ)
          (Eventually.of_forall fun x ↦ (hH.pos x z σ hσ).le)).trans (hH.mass_le z σ hσ)
    have hfin : ∫⁻ z in A, (1 : ℝ≥0∞) ∂μ ≠ ⊤ := by simpa using hAfin
    have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := μ.restrict A)
      (l := 𝓝[>] (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ≥0∞))
      (F := fun σ z ↦ ∫⁻ x in Aᶜ, ENNReal.ofReal (H x z σ) ∂μ) (f := fun _ ↦ (0 : ℝ≥0∞))
      hmeasF hbd hfin ?_
    · simpa using hlim
    · refine (ae_restrict_iff' hAm).2 (Eventually.of_forall fun z hz ↦ ?_)
      have h := ENNReal.tendsto_ofReal (tendsto_setIntegral_compl_heatKernel hH hAo hz)
      rw [ENNReal.ofReal_zero] at h
      refine h.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_)
      exact ofReal_integral_eq_lintegral_ofReal (hH.integrable z σ hσ).integrableOn
        (Eventually.of_forall fun x ↦ (hH.pos x z σ hσ).le)
  have hreal : ∀ σ : ℝ, 0 < σ → ∫ x in Aᶜ, daviesV μ H A σ x ∂μ =
      (∫⁻ x in Aᶜ, ENNReal.ofReal (daviesV μ H A σ x) ∂μ).toReal := fun σ hσ ↦
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ daviesV_nonneg hH A hσ x)
      ((contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hσ).continuous.aestronglyMeasurable)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  rw [ENNReal.toReal_zero] at h2
  exact h2.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ (hreal σ hσ).symm)

/-- Splitting the weighted energy over `A` (where the weight is `0`) and `M ∖ A`. -/
theorem daviesEnergyInf_le_add (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ)
    (hs₀ : 0 < s₀) {σ : ℝ} (hσ : 0 < σ) :
    daviesEnergyInf μ H A ρ s₀ σ ≤
      μ.real A + Real.exp (ρ ^ 2 / (2 * s₀)) * ∫ x in Aᶜ, daviesV μ H A σ x ∂μ := by
  have hint := integrable_daviesV_sq_mul_exp hH hμ hA hAne hρ hs₀ hσ
  have hv := integrable_daviesV hH hμ hA hσ
  have hs : 0 < s₀ + σ := by linarith
  have hAfin : μ A ≠ ⊤ := measure_ne_top_of_isCompact_closure hμ hA
  have hsplit : daviesEnergyInf μ H A ρ s₀ σ =
      ∫ x in A, daviesV μ H A σ x ^ 2 * Real.exp (daviesWeight A ρ s₀ σ x) ∂μ +
      ∫ x in Aᶜ, daviesV μ H A σ x ^ 2 * Real.exp (daviesWeight A ρ s₀ σ x) ∂μ :=
    (integral_add_compl hAm hint).symm
  have h1 : ∫ x in A, daviesV μ H A σ x ^ 2 * Real.exp (daviesWeight A ρ s₀ σ x) ∂μ ≤ μ.real A := by
    calc _ ≤ ∫ x in A, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn (integrableOn_const hAfin) hAm fun x hx ↦ ?_
          rw [daviesWeight_of_mem hρ hx, Real.exp_zero, mul_one]
          have := daviesV_nonneg hH A hσ x
          nlinarith [daviesV_le_one hH A hσ x]
      _ = μ.real A := by simp
  have h2 : ∫ x in Aᶜ, daviesV μ H A σ x ^ 2 * Real.exp (daviesWeight A ρ s₀ σ x) ∂μ ≤
      Real.exp (ρ ^ 2 / (2 * s₀)) * ∫ x in Aᶜ, daviesV μ H A σ x ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint.integrableOn (hv.const_mul _).integrableOn hAm.compl fun x _ ↦ ?_
    have hv0 := daviesV_nonneg hH A hσ x
    have hv1 := daviesV_le_one hH A hσ x
    have hW : Real.exp (daviesWeight A ρ s₀ σ x) ≤ Real.exp (ρ ^ 2 / (2 * s₀)) := by
      refine Real.exp_le_exp.mpr ((daviesWeight_le hρ hs x).trans ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) (by linarith)
    calc daviesV μ H A σ x ^ 2 * Real.exp (daviesWeight A ρ s₀ σ x)
        ≤ daviesV μ H A σ x * Real.exp (ρ ^ 2 / (2 * s₀)) :=
          mul_le_mul (by nlinarith) hW (Real.exp_pos _).le hv0
      _ = _ := by ring
  linarith

/-- **`limsup_{σ → 0⁺} E_∞(σ) ≤ μ(A)`** for an open set `A` with compact closure. -/
theorem eventually_daviesEnergyInf_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAo : IsOpen A) (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ)
    (hs₀ : 0 < s₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), daviesEnergyInf μ H A ρ s₀ σ ≤ μ.real A + ε := by
  have h := (tendsto_setIntegral_compl_daviesV hH hμ hAo hA).const_mul (Real.exp (ρ ^ 2 / (2 * s₀)))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with σ hσ hσ0
  have := daviesEnergyInf_le_add hH hμ hAo.measurableSet hA hAne hρ hs₀ (σ := σ) hσ0
  linarith

/-- Cauchy–Schwarz on a set of finite measure: `(∫_B f)² ≤ μ(B) ∫_B f²`. -/
theorem sq_setIntegral_le {B : Set M} (hBm : MeasurableSet B) (hB : μ B ≠ ⊤) {f : M → ℝ}
    (hf : IntegrableOn f B μ) (hf2 : IntegrableOn (fun x ↦ f x ^ 2) B μ) :
    (∫ x in B, f x ∂μ) ^ 2 ≤ μ.real B * ∫ x in B, f x ^ 2 ∂μ := by
  have hc : IntegrableOn (fun _ : M ↦ (1 : ℝ)) B μ := integrableOn_const hB
  have key : ∀ c : ℝ, 0 ≤ (∫ x in B, f x ^ 2 ∂μ) - 2 * c * ∫ x in B, f x ∂μ +
      c ^ 2 * μ.real B := by
    intro c
    have hi : IntegrableOn (fun x ↦ (f x - c) ^ 2) B μ := by
      have := (hf2.sub (hf.const_mul (2 * c))).add (integrableOn_const (C := c ^ 2) hB)
      refine this.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h0 : 0 ≤ ∫ x in B, (f x - c) ^ 2 ∂μ := setIntegral_nonneg hBm fun x _ ↦ sq_nonneg _
    have e : ∫ x in B, (f x - c) ^ 2 ∂μ = (∫ x in B, f x ^ 2 ∂μ) - 2 * c * ∫ x in B, f x ∂μ +
        c ^ 2 * μ.real B := by
      have h1 : IntegrableOn (fun x ↦ f x ^ 2 - 2 * c * f x) B μ := hf2.sub (hf.const_mul (2 * c))
      have h2 : IntegrableOn (fun _ : M ↦ c ^ 2) B μ := integrableOn_const hB
      have hsub : ∫ x in B, (f x ^ 2 - 2 * c * f x) ∂μ =
          (∫ x in B, f x ^ 2 ∂μ) - 2 * c * ∫ x in B, f x ∂μ := by
        rw [integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul]
      have hadd := integral_add h1 h2
      rw [setIntegral_const, smul_eq_mul, hsub] at hadd
      rw [show (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * f x) + c ^ 2 from
        funext fun x ↦ by ring, hadd]
      ring
    linarith
  rcases (measureReal_nonneg (μ := μ) (s := B)).eq_or_lt with hm | hm
  · have hB0 : μ B = 0 := by
      rw [measureReal_def] at hm
      exact (ENNReal.toReal_eq_zero_iff _).1 hm.symm |>.resolve_right hB
    rw [setIntegral_measure_zero _ hB0, ← hm]; simp
  · have := key ((∫ x in B, f x ∂μ) / μ.real B)
    have e : (∫ x in B, f x ^ 2 ∂μ) - 2 * ((∫ x in B, f x ∂μ) / μ.real B) * ∫ x in B, f x ∂μ +
        ((∫ x in B, f x ∂μ) / μ.real B) ^ 2 * μ.real B =
        (∫ x in B, f x ^ 2 ∂μ) - (∫ x in B, f x ∂μ) ^ 2 / μ.real B := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hm] at this
    linarith

/-- **Davies–Gaffney estimate** for an open set `A` with compact closure and a measurable set `B` of
finite measure at distance `≥ r` from `A`:
`∫_B ∫_A H(x, z, t) dμ(z) dμ(x) ≤ √(μ(A) μ(B)) exp (-r²/(4t))`. -/
theorem davies_gaffney (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAo : IsOpen A) (hA : IsCompact (closure A)) (hAne : A.Nonempty) {B : Set M}
    (hBm : MeasurableSet B) (hB : μ B ≠ ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hAB : ∀ x ∈ B, ∀ a ∈ A, r ≤ (edist x a).toReal) {t : ℝ} (ht : 0 < t) :
    ∫ x in B, ∫ z in A, H x z t ∂μ ∂μ ≤
      √(μ.real A * μ.real B) * Real.exp (-(r ^ 2 / (4 * t))) := by
  have hAm := hAo.measurableSet
  have hs : ∀ s₀ : ℝ, 0 < s₀ → ∫ x in B, daviesV μ H A t x ^ 2 ∂μ ≤
      Real.exp (-(r ^ 2 / (2 * (s₀ + t)))) * μ.real A := by
    intro s₀ hs₀
    have hexp : 0 < Real.exp (-(min r r ^ 2 / (2 * (s₀ + t)))) := Real.exp_pos _
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_daviesEnergyInf_le hH hμ hAo hA hAne hr hs₀
      (div_pos hε hexp)
    obtain ⟨σ, hσ, hσ0, hσt⟩ := (hev.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds ht)))).exists
    have := setIntegral_daviesV_sq_le hH hμ hAm hA hAne hr hs₀ hBm hr hAB hσ0 hσt
    rw [min_self] at hexp this hσ
    calc _ ≤ _ := this
      _ ≤ Real.exp (-(r ^ 2 / (2 * (s₀ + t)))) * (μ.real A + ε / Real.exp (-(r ^ 2 / (2 * (s₀ + t))))) :=
          mul_le_mul_of_nonneg_left hσ hexp.le
      _ = _ := by field_simp
  have hlim : ∫ x in B, daviesV μ H A t x ^ 2 ∂μ ≤ Real.exp (-(r ^ 2 / (2 * t))) * μ.real A := by
    have hcont : ContinuousAt (fun s₀ : ℝ ↦ Real.exp (-(r ^ 2 / (2 * (s₀ + t)))) * μ.real A) 0 := by
      have : ContinuousAt (fun s₀ : ℝ ↦ r ^ 2 / (2 * (s₀ + t))) 0 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by simp; positivity)
      exact (Real.continuous_exp.continuousAt.comp this.neg).mul continuousAt_const
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_add] at h
    exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun s₀ hs₀ ↦ hs s₀ hs₀)
  have hvB : IntegrableOn (daviesV μ H A t) B μ := (integrable_daviesV hH hμ hA ht).integrableOn
  have hvB2 : IntegrableOn (fun x ↦ daviesV μ H A t x ^ 2) B μ :=
    (integrable_daviesV_sq hH hμ hA ht).integrableOn
  have hcs := sq_setIntegral_le hBm hB hvB hvB2
  have hnn : 0 ≤ ∫ x in B, daviesV μ H A t x ∂μ :=
    setIntegral_nonneg hBm fun x _ ↦ daviesV_nonneg hH A ht x
  have hsq : (∫ x in B, daviesV μ H A t x ∂μ) ^ 2 ≤
      (√(μ.real A * μ.real B) * Real.exp (-(r ^ 2 / (4 * t)))) ^ 2 := by
    have e : (√(μ.real A * μ.real B) * Real.exp (-(r ^ 2 / (4 * t)))) ^ 2 =
        μ.real B * (Real.exp (-(r ^ 2 / (2 * t))) * μ.real A) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg), ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * -(r ^ 2 / (4 * t)) = -(r ^ 2 / (2 * t)) := by
        push_cast; field_simp; ring
      rw [this]; ring
    rw [e]
    exact hcs.trans (mul_le_mul_of_nonneg_left hlim measureReal_nonneg)
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

end DaviesGaffney

end RicciGeometry
