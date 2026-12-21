module

public import RicciGeometry.Analysis.WeakSubsolAux

/-!
# Test-class extension: `η² H(u)` as a test function

For `u ∈ H^{1,2}_loc(Ω)` with `Δu ≥ -λu` weakly, `H` smooth, nonnegative with bounded derivative and `η`
a smooth function with compact support in `Ω`, the gradient form of the distributional inequality
holds with the test function `η² H(u)`:
`∫ (2 η H(u) ⟪V, ∇η⟫ + η² H'(u) |V|²) ≤ λ ∫ u η² H(u)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Test-class extension.** Gradient form of the weak inequality with the test function
`η² H(u)`, for `u` in the strong class. The measurability hypotheses `hu`, `hV`, `hVn` cannot be
derived from `IsH12LocLimit`. -/
theorem IsH12LocLimit.inner_rgrad_le_comp [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V)
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hV : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω))
    {lam : ℝ} (hs : IsWeakSubsolution (n := n) μ Ω u lam)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {L : ℝ≥0} (hL : ∀ t, ‖deriv H t‖ ≤ L)
    (hH0 : ∀ t, 0 ≤ H t) {η : M → ℝ} (hη : CMDiff ∞ η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) :
    ∫ x, (2 * η x * H (u x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫ +
        η x ^ 2 * deriv H (u x) * ‖V x‖ ^ 2) ∂μ ≤
      lam * ∫ x, u x * (η x ^ 2 * H (u x)) ∂μ := by
  have hfin := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hW := h.hasWeakGradOn hμ hu hV
  set K := tsupport η with hKdef
  have hK : IsCompact K := hηc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hmono : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hηΩ le_rfl
  have hη0 : ∀ x ∉ K, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hu' : AEStronglyMeasurable u (μ.restrict K) := hu.mono_measure hmono
  have hVn' : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K) := hVn.mono_measure hmono
  obtain ⟨w, hw, hlim⟩ := h
  obtain ⟨h1, h2⟩ := hlim K hK hηΩ
  obtain ⟨-, c2⟩ := comp_smooth_tendsto hK hw h1 h2 hu'.aemeasurable hVn' hH hL
  have hV2 := lintegral_enorm_sq_lt_top_of_tendsto hK hw h2
  have hu2 := lintegral_sq_lt_top_of_tendsto_continuous hK (fun k ↦ (hw k).continuous) h1
  have hη1 : CMDiff 1 η := hη.of_le (by simp)
  have hgη : CMDiff ∞ (T% (rgrad (E := 𝔼 n) η)) := cmdiff_infty_rgrad hη
  have hXη := isTestFieldOn_rgrad (n := n) hη hηc hηΩ
  -- bounds for η and ∇η
  obtain ⟨Cη, hCη0, hCη⟩ := exists_nonneg_bound_of_continuous hK hη.continuous
  obtain ⟨Cg, hCg0, hCg⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖rgrad (E := 𝔼 n) η x‖ ≤ C := by
    have hgr1 : CMDiff 1 (T% (rgrad (E := 𝔼 n) η)) := hgη.of_le (by simp)
    have e : (fun x ↦ ‖rgrad (E := 𝔼 n) η x‖) =
        fun x ↦ √⟪rgrad (E := 𝔼 n) η x, rgrad (E := 𝔼 n) η x⟫ :=
      funext fun x ↦ norm_eq_sqrt_real_inner _
    have hc : Continuous fun x ↦ ‖rgrad (E := 𝔼 n) η x‖ := by
      rw [e]; exact (continuous_inner_sections hgr1 hgr1).sqrt
    obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_continuous hK hc
    exact ⟨C, hC0, fun x hx ↦ by simpa using hC x hx⟩
  have hLip : ∀ s t : ℝ, ‖H s - H t‖ₑ ≤ L * ‖s - t‖ₑ := enorm_sub_le_of_deriv_le hH hL
  -- test fields
  set XA : ℕ → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
    fun k ↦ (fun y ↦ 2 * η y * H (w k y)) • rgrad (E := 𝔼 n) η with hXA
  set XB : ℕ → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
    fun k ↦ (fun y ↦ η y ^ 2) • rgrad (E := 𝔼 n) (fun y ↦ H (w k y)) with hXB
  have hHw : ∀ k, CMDiff ∞ (fun y ↦ H (w k y)) := fun k ↦ hH.comp_contMDiff (hw k)
  have tA : ∀ k, IsTestFieldOn Ω (XA k) := fun k ↦
    hXη.smul ((contMDiff_const.mul hη).mul (hHw k))
  have tB : ∀ k, IsTestFieldOn Ω (XB k) := fun k ↦
    IsTestFieldOn.smul_of_zero_off hK hηΩ (hη.pow 2) (cmdiff_infty_rgrad (hHw k))
      fun x hx ↦ by simp [hη0 x hx]
  -- the inequality for the smooth tests
  have key : ∀ k, (∫ x, ⟪V x, XA k x⟫ ∂μ) + (∫ x, ⟪V x, XB k x⟫ ∂μ) ≤
      lam * ∫ x, u x * (η x ^ 2 * H (w k x)) ∂μ := by
    intro k
    have hφ : CMDiff ∞ (fun y ↦ η y ^ 2 * H (w k y)) := (hη.pow 2).mul (hHw k)
    have hz : ∀ x ∉ K, η x ^ 2 * H (w k x) = 0 := fun x hx ↦ by simp [hη0 x hx]
    have hφc : HasCompactSupport (fun y ↦ η y ^ 2 * H (w k y)) := HasCompactSupport.intro hK hz
    have hφΩ : tsupport (fun y ↦ η y ^ 2 * H (w k y)) ⊆ Ω := by
      refine (closure_minimal (fun x hx ↦ ?_) hK.isClosed).trans hηΩ
      by_contra hc
      exact hx (hz x hc)
    have := (hW.inner_rgrad_le_of_isWeakSubsolution hs hφ hφc hφΩ
      fun x ↦ mul_nonneg (sq_nonneg _) (hH0 _))
    have hgφ : ∀ x, rgrad (E := 𝔼 n) (fun y ↦ η y ^ 2 * H (w k y)) x =
        XB k x + XA k x := fun x ↦ by
      have hd1 : MDiffAt (fun y ↦ η y ^ 2) x := ((hη.pow 2) x).mdifferentiableAt (by simp)
      have hd2 : MDiffAt (fun y ↦ H (w k y)) x := ((hHw k) x).mdifferentiableAt (by simp)
      have hd3 : MDiffAt η x := (hη x).mdifferentiableAt (by simp)
      rw [rgrad_mul hd1 hd2, rgrad_sq hd3]
      simp only [hXA, hXB, Pi.smul_apply', smul_smul]
      congr 2
      ring
    simp only [hgφ, inner_add_right] at this
    rwa [integral_add (hW _ (tB k)).1 (hW _ (tA k)).1, add_comm] at this
  -- measurability facts on `K`
  have hHu : AEStronglyMeasurable (fun x ↦ H (u x)) (μ.restrict K) :=
    hH.continuous.comp_aestronglyMeasurable hu'
  have hgm : AEStronglyMeasurable (fun x ↦ ⟪V x, rgrad (E := 𝔼 n) η x⟫) (μ.restrict K) :=
    (hV _ hXη).mono_measure hmono
  have hVr : AEStronglyMeasurable (fun x ↦ ‖V x‖) (μ.restrict K) := by
    simpa using hVn'.ennreal_toReal.aestronglyMeasurable
  have hdu : AEStronglyMeasurable (fun x ↦ deriv H (u x)) (μ.restrict K) :=
    (hH.continuous_deriv (by simp)).comp_aestronglyMeasurable hu'
  have hwc : ∀ k, Continuous (w k) := fun k ↦ (hw k).continuous
  have hwu : ∀ k, AEMeasurable (fun x ↦ ‖w k x - u x‖ₑ) (μ.restrict K) := fun k ↦
    ((hwc k).aestronglyMeasurable.sub hu').enorm
  -- Term A
  have hA : Integrable (fun x ↦ 2 * η x * H (u x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫) μ ∧
      Tendsto (fun k ↦ ∫ x, ⟪V x, XA k x⟫ ∂μ) atTop
        (𝓝 (∫ x, 2 * η x * H (u x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫ ∂μ)) := by
    refine tendsto_integral_of_enorm_le_mul (P := fun k x ↦ ⟪V x, XA k x⟫)
      (d := fun x ↦ ‖V x‖ₑ) (e := fun k x ↦ (ENNReal.ofReal (2 * Cη * Cg) * L) * ‖w k x - u x‖ₑ)
      hK hVn' hV2 (fun k ↦ (hwu k).const_mul _)
      (tendsto_lintegral_const_mul_sq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.coe_ne_top) h1) (fun k ↦ (hW _ (tA k)).1) ?_ ?_ ?_ ?_
    · refine aestronglyMeasurable_of_vanishing hKm ?_ fun x hx ↦ by simp [hη0 x hx]
      exact (((continuous_const.mul hη.continuous).aestronglyMeasurable.mul hHu).mul hgm)
    · intro k x hx; simp [hXA, hη0 x hx]
    · intro x hx; simp [hη0 x hx]
    · intro k x hx
      have e1 : ⟪V x, XA k x⟫ - 2 * η x * H (u x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫ =
          (2 * η x * ⟪V x, rgrad (E := 𝔼 n) η x⟫) * (H (w k x) - H (u x)) := by
        simp only [hXA, Pi.smul_apply', real_inner_smul_right]; ring
      rw [e1, enorm_mul]
      have hb : |⟪V x, rgrad (E := 𝔼 n) η x⟫| ≤ ‖V x‖ * Cg :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCg x hx) (norm_nonneg _))
      have hη' := hCη x hx
      have hn : ‖2 * η x * ⟪V x, rgrad (E := 𝔼 n) η x⟫‖ ≤ (2 * Cη * Cg) * ‖V x‖ := by
        calc ‖2 * η x * ⟪V x, rgrad (E := 𝔼 n) η x⟫‖
            = 2 * ‖η x‖ * |⟪V x, rgrad (E := 𝔼 n) η x⟫| := by
              simp [norm_mul, Real.norm_eq_abs]
          _ ≤ 2 * Cη * (‖V x‖ * Cg) :=
              mul_le_mul (by linarith) hb (abs_nonneg _) (by linarith [norm_nonneg (η x)])
          _ = _ := by ring
      calc _ ≤ (ENNReal.ofReal (2 * Cη * Cg) * ‖V x‖ₑ) * (L * ‖w k x - u x‖ₑ) :=
            mul_le_mul' (enorm_le_ofReal_mul_enorm hn) (hLip _ _)
        _ = _ := by ring
  -- Term B
  have hB : Integrable (fun x ↦ η x ^ 2 * ⟪V x, deriv H (u x) • V x⟫) μ ∧
      Tendsto (fun k ↦ ∫ x, ⟪V x, XB k x⟫ ∂μ) atTop
        (𝓝 (∫ x, η x ^ 2 * ⟪V x, deriv H (u x) • V x⟫ ∂μ)) := by
    refine tendsto_integral_of_enorm_le_mul (P := fun k x ↦ ⟪V x, XB k x⟫)
      (d := fun x ↦ ‖V x‖ₑ)
      (e := fun k x ↦ (ENNReal.ofReal Cη) ^ 2 *
        ‖rgrad (E := 𝔼 n) (fun y ↦ H (w k y)) x - deriv H (u x) • V x‖ₑ)
      hK hVn' hV2 (fun k ↦ (aemeasurable_enorm_sub_smul hΩ hK hηΩ hV hVn'
        (cmdiff_infty_rgrad (hHw k)) hdu).const_mul _)
      (tendsto_lintegral_const_mul_sq (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) c2)
      (fun k ↦ (hW _ (tB k)).1) ?_ ?_ ?_ ?_
    · refine aestronglyMeasurable_of_vanishing hKm ?_ fun x hx ↦ by simp [hη0 x hx]
      refine (hη.continuous.pow 2).aestronglyMeasurable.mul ?_
      exact (hdu.mul (hVr.pow 2)).congr (Eventually.of_forall fun x ↦ by
        simp [real_inner_smul_right])
    · intro k x hx; simp [hXB, hη0 x hx]
    · intro x hx; simp [hη0 x hx]
    · intro k x hx
      have e1 : ⟪V x, XB k x⟫ - η x ^ 2 * ⟪V x, deriv H (u x) • V x⟫ =
          η x ^ 2 * ⟪V x, rgrad (E := 𝔼 n) (fun y ↦ H (w k y)) x - deriv H (u x) • V x⟫ := by
        simp only [hXB, Pi.smul_apply', real_inner_smul_right, inner_sub_right]; ring
      rw [e1, enorm_mul]
      have hη2 : ‖η x ^ 2‖ₑ ≤ (ENNReal.ofReal Cη) ^ 2 := by
        rw [enorm_pow]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hCη x hx)
      calc _ ≤ (ENNReal.ofReal Cη) ^ 2 * (‖V x‖ₑ * ‖rgrad (E := 𝔼 n) (fun y ↦ H (w k y)) x -
            deriv H (u x) • V x‖ₑ) :=
            mul_le_mul' hη2 (enorm_inner_le_enorm (𝕜 := ℝ) _ _)
        _ = _ := by ring
  -- Term C
  have hint : IntegrableOn u K μ := by
    have : Integrable (K.indicator u) μ := by
      refine integrable_of_enorm_le_mul hK (d := fun x ↦ ‖u x‖ₑ) (c := 1) (by simp) hu2
        ((aestronglyMeasurable_indicator_iff hKm).2 hu' |>.mono_measure Measure.restrict_le_self)
        (fun x hx ↦ indicator_of_notMem hx _) fun x hx ↦ by simp [indicator_of_mem hx]
    exact (integrable_indicator_iff hKm).1 this
  have hQC : AEStronglyMeasurable (fun x ↦ u x * (η x ^ 2 * H (u x))) μ :=
    aestronglyMeasurable_of_vanishing hKm
      (hu'.mul ((hη.continuous.pow 2).aestronglyMeasurable.mul hHu)) fun x hx ↦ by
        simp [hη0 x hx]
  have hC : Integrable (fun x ↦ u x * (η x ^ 2 * H (u x))) μ ∧
      Tendsto (fun k ↦ ∫ x, u x * (η x ^ 2 * H (w k x)) ∂μ) atTop
        (𝓝 (∫ x, u x * (η x ^ 2 * H (u x)) ∂μ)) := by
    have hPi : ∀ k, Integrable (fun x ↦ u x * (η x ^ 2 * H (w k x))) μ := fun k ↦
      integrable_mul_of_vanishing hK hint
        ((hη.continuous.pow 2).mul (hH.continuous.comp (hwc k))) fun x hx ↦ by
          simp [hη0 x hx]
    refine tendsto_integral_of_enorm_le_mul (P := fun k x ↦ u x * (η x ^ 2 * H (w k x)))
      (d := fun x ↦ ‖u x‖ₑ)
      (e := fun k x ↦ ((ENNReal.ofReal Cη) ^ 2 * L) * ‖w k x - u x‖ₑ)
      hK hu'.enorm hu2 (fun k ↦ (hwu k).const_mul _)
      (tendsto_lintegral_const_mul_sq (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) h1) hPi hQC ?_ ?_ ?_
    · intro k x hx; simp [hη0 x hx]
    · intro x hx; simp [hη0 x hx]
    · intro k x hx
      have e1 : u x * (η x ^ 2 * H (w k x)) - u x * (η x ^ 2 * H (u x)) =
          u x * (η x ^ 2 * (H (w k x) - H (u x))) := by ring
      rw [e1, enorm_mul, enorm_mul]
      have hη2 : ‖η x ^ 2‖ₑ ≤ (ENNReal.ofReal Cη) ^ 2 := by
        rw [enorm_pow]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hCη x hx)
      calc _ ≤ ‖u x‖ₑ * ((ENNReal.ofReal Cη) ^ 2 * (L * ‖w k x - u x‖ₑ)) :=
            mul_le_mul' le_rfl (mul_le_mul' hη2 (hLip _ _))
        _ = _ := by ring
  -- conclusion
  have hfinal := le_of_tendsto_of_tendsto' (hA.2.add hB.2) (hC.2.const_mul lam) key
  rw [← integral_add hA.1 hB.1] at hfinal
  have e : (fun x ↦ 2 * η x * H (u x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫ +
      η x ^ 2 * deriv H (u x) * ‖V x‖ ^ 2) =
      fun x ↦ 2 * η x * H (u x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫ +
        η x ^ 2 * ⟪V x, deriv H (u x) • V x⟫ := funext fun x ↦ by
    simp [real_inner_smul_right]; ring
  rw [e]
  exact hfinal

end RicciGeometry
