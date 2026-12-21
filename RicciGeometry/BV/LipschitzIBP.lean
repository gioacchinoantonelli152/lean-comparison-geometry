module

public import RicciGeometry.BV.GradientBound
public import RicciGeometry.BV.Duality

/-!
# Integration by parts of a Lipschitz function against `h • ∇β`

`integral_mul_rdiv_smul_rgrad_eq`: for `g` Lipschitz, `β` smooth, `h` of class `C¹` with compact support,
`∫ g div (h ∇β) = -∫ h ⟪∇g, ∇β⟫`.  The proof smooths `g` on the support (`exists_smooth_approx_lipschitz`),
applies the landed smooth integration by parts `integral_mul_rdiv_eq_neg_integral_inner` and passes to the limit
with `le_of_forall_sqrt`.  No completeness of `M` is used.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **Integration by parts of a Lipschitz function against `h • ∇β`.** -/
theorem integral_mul_rdiv_smul_rgrad_eq (hμ : IsRiemannianVolume n M μ) {g : M → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {β h : M → ℝ} (hβ : CMDiff ∞ β) (hh : CMDiff 1 h) {S : Set M}
    (hS : IsCompact S) (hhS : ∀ z ∉ S, h z = 0) :
    ∫ z, g z * rdiv (h • rgrad (E := 𝔼 n) β) z ∂μ =
      -∫ z, h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := h • rgrad (E := 𝔼 n) β with hXdef
  have hXz : ∀ z, X z = h z • rgrad (E := 𝔼 n) β z := fun z ↦ rfl
  have hX : CMDiff 1 (T% X) := fun z ↦ (hh z).smul_section ((contMDiff_rgrad_nat hβ 1) z)
  have hXS : ∀ z ∉ S, X z = 0 := fun z hz ↦ by simp [hXz, hhS z hz]
  have hrw : ∀ z, h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫ =
      ⟪rgrad (E := 𝔼 n) g z, X z⟫ := fun z ↦ by rw [hXz, inner_smul_right]
  simp only [hrw]
  have hSm : MeasurableSet S := hS.measurableSet
  have hSfin : μ S ≠ ⊤ := hS.measure_ne_top
  have hdz : ∀ z ∉ S, rdiv X z = 0 := fun z hz ↦ rdiv_eq_zero_of_notMem hX hS.isClosed hXS hz
  have hcs : ∀ {c : ℝ}, Integrable (S.indicator fun _ : M ↦ c) μ := fun {c} ↦
    (integrableOn_const hSfin).integrable_indicator hSm
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (continuous_rdiv hX).continuousOn
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hXXc : Continuous (fun z : M ↦ ⟪X z, X z⟫) := (ContMDiff.inner_bundle hX hX).continuous
  obtain ⟨B2, hB2⟩ := hS.exists_bound_of_continuousOn hXXc.continuousOn
  set B := max B2 0 + 1 with hB
  have hB0 : 0 < B := by positivity
  have hXB : ∀ z, ‖X z‖ ≤ B := fun z ↦ by
    by_cases hz : z ∈ S
    · have h1 := hB2 z hz
      rw [Real.norm_eq_abs, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
      nlinarith [le_max_left B2 0, norm_nonneg (X z), sq_nonneg (‖X z‖ - 1)]
    · rw [hXS z hz, norm_zero]; exact hB0.le
  set μr := μ.real S with hμr
  have hμr0 : 0 ≤ μr := measureReal_nonneg
  have hgI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖) S μ :=
    Measure.integrableOn_of_bounded (M := (K : ℝ)) hSfin
      (aestronglyMeasurable_norm_rgrad (n := n) g) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_rgrad_le_of_lipschitzWith' hg y)
  have hmeas : AEStronglyMeasurable (fun z ↦ ⟪rgrad (E := 𝔼 n) g z, X z⟫) μ := by
    have := hh.continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_inner_rgrad (n := n) (μ := μ) g β)
    exact this.congr (Eventually.of_forall fun z ↦ (hrw z))
  have hinI : Integrable (fun z ↦ ⟪rgrad (E := 𝔼 n) g z, X z⟫) μ := by
    refine (Measure.integrableOn_of_bounded (M := (K : ℝ) * B) hSfin hmeas
      (Eventually.of_forall fun z ↦ ?_)).integrable_of_forall_notMem_eq_zero fun z hz ↦ by
        simp [hXS z hz]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (norm_rgrad_le_of_lipschitzWith' hg z) (hXB z) (norm_nonneg _) K.coe_nonneg
  have hga : Integrable (fun z ↦ g z * rdiv X z) μ :=
    (hg.continuous.mul (continuous_rdiv hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ by simp [hdz z hz])
  suffices hE : |∫ z, g z * rdiv X z ∂μ + ∫ z, ⟪rgrad (E := 𝔼 n) g z, X z⟫ ∂μ| ≤ 0 by
    have := abs_nonpos_iff.1 hE
    linarith
  refine le_of_forall_sqrt (D := C' * μr + B * ((1 + μr) / 2)) fun δ hδ hδ1 ↦ ?_
  obtain ⟨β', hβs, -, hβu, hβi, hβL⟩ := exists_smooth_approx_lipschitz hμ hg hS hδ
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hδs : δ ≤ √δ := by
    have h1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    nlinarith [Real.sq_sqrt hδ.le]
  have hβ1 : CMDiff 1 β' := hβs.of_le (by simp)
  have hβa : Integrable (fun z ↦ β' z * rdiv X z) μ :=
    (hβs.continuous.mul (continuous_rdiv hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ by simp [hdz z hz])
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) β')) := by simpa using contMDiff_rgrad_nat hβs 1
  have hβinc : Continuous (fun z : M ↦ ⟪rgrad (E := 𝔼 n) β' z, X z⟫) :=
    (ContMDiff.inner_bundle hgr hX).continuous
  have hβinI : Integrable (fun z ↦ ⟪rgrad (E := 𝔼 n) β' z, X z⟫) μ :=
    hβinc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ by simp [hXS z hz])
  have hIBP := integral_mul_rdiv_eq_neg_integral_inner hμ hβ1 hX hS hXS
  have hsplit : ∫ z, g z * rdiv X z ∂μ + ∫ z, ⟪rgrad (E := 𝔼 n) g z, X z⟫ ∂μ =
      ∫ z, (g z - β' z) * rdiv X z ∂μ +
        ∫ z, ⟪rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z, X z⟫ ∂μ := by
    have e1 : ∫ z, (g z - β' z) * rdiv X z ∂μ =
        ∫ z, g z * rdiv X z ∂μ - ∫ z, β' z * rdiv X z ∂μ := by
      rw [← integral_sub hga hβa]; congr 1; funext z; ring
    have e2 : ∫ z, ⟪rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z, X z⟫ ∂μ =
        ∫ z, ⟪rgrad (E := 𝔼 n) g z, X z⟫ ∂μ - ∫ z, ⟪rgrad (E := 𝔼 n) β' z, X z⟫ ∂μ := by
      rw [← integral_sub hinI hβinI]; congr 1; funext z; rw [inner_sub_left]
    rw [e1, e2]
    linarith
  rw [zero_add, hsplit]
  -- first term
  have h1 : |∫ z, (g z - β' z) * rdiv X z ∂μ| ≤ √δ * (C' * μr) := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun z ↦ abs_nonneg _) (hcs (c := δ * C'))
      (Eventually.of_forall fun z ↦ ?_)).trans ?_)
    · dsimp only
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, abs_mul, abs_sub_comm]
        exact mul_le_mul (hβu z hz) ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left _ _))
          (abs_nonneg _) hδ.le
      · simp [hdz z hz, indicator_of_notMem hz]
    · rw [integral_indicator_const _ hSm, smul_eq_mul]
      nlinarith [mul_nonneg hC'0 hμr0]
  -- second term
  have hvI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) β' z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ)) S μ :=
    hβi.div_const _
  have hBI : IntegrableOn (fun z ↦ B * (‖rgrad (E := 𝔼 n) β' z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ)
      + √δ / 2)) S μ := (hvI.add (integrableOn_const hSfin)).const_mul B
  have h2 : |∫ z, ⟪rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z, X z⟫ ∂μ| ≤
      √δ * (B * ((1 + μr) / 2)) := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun z ↦ abs_nonneg _) (hBI.integrable_indicator hSm)
      (Eventually.of_forall fun z ↦ ?_)).trans ?_)
    · dsimp only
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have he : ‖rgrad (E := 𝔼 n) β' z - rgrad (E := 𝔼 n) g z‖ =
            ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z‖ := norm_sub_rev _ _
        have h4 := le_sq_div_add (x := ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z‖) hs
        rw [he]
        have h6 := mul_le_mul_of_nonneg_left h4 hB0.le
        have h7 := mul_le_mul_of_nonneg_left (hXB z) (norm_nonneg (rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z))
        linarith
      · simp [hXS z hz, indicator_of_notMem hz]
    · rw [integral_indicator hSm, integral_const_mul, integral_add hvI (integrableOn_const hSfin),
        integral_div, setIntegral_const, smul_eq_mul]
      have h5 : (∫ z in S, ‖rgrad (E := 𝔼 n) β' z - rgrad (E := 𝔼 n) g z‖ ^ 2 ∂μ) / (2 * √δ) ≤
          √δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.mul_self_sqrt hδ.le]
      nlinarith [mul_nonneg hs.le hμr0]
  calc _ ≤ |∫ z, (g z - β' z) * rdiv X z ∂μ| +
        |∫ z, ⟪rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β' z, X z⟫ ∂μ| := abs_add_le _ _
    _ ≤ _ := by nlinarith

end RicciGeometry
