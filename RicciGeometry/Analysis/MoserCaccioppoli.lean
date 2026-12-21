module

public import RicciGeometry.Analysis.Sobolev
public import RicciGeometry.Analysis.MoserCutoff
public import IntermediateCurvature.Analysis.Green

/-!
# Caccioppoli inequality and the Moser step for positive subsolutions

Setting: `M` modelled on `𝔼 n`, Riemannian volume `μ`, `σ`-compact (e.g. connected). `F : M → ℝ`
is `C²` and positive on `M`, and `ΔF ≥ −λF` on a set `U` (`λ ≥ 0`).

* `inner_caccioppoli_pointwise`: the pointwise algebra of the Caccioppoli inequality;
* `integral_norm_rgrad_sq_le_caccioppoli` (**Caccioppoli inequality**, lecture notes, proof of
  Theorem 15.14, Step 2, inequality (14), with smooth test functions): for a smooth cutoff
  `0 ≤ η ≤ 1` with compact support in `U` and `β ≥ 2`,
  `∫ |∇(η F^{β/2})|² ≤ 10 ∫ |∇η|² F^β + 2βλ ∫ η² F^β`
  (test function `η² F^{β−1}` in Green's identity `IntermediateCurvature.integral_mul_rlap`);
* `moser_step` (Step 3, inequality (15)): with the local Sobolev inequality
  `RicciGeometry.integral_sq_rpow_le_sobolev` on `B = B_r(p)` (`k r² ≥ −1`, `λ r² ≤ 1`) and the
  cutoffs `RicciGeometry.exists_smooth_cutoff_between` (`|∇η| ≤ 4/(σ − ρ)`), for
  `r/2 ≤ ρ < σ < r` and `β ≥ 2`:
  `(|B|⁻¹ ∫_{B_ρ} F^{qβ})^{1/q} ≤ A β (r/(σ − ρ))² |B|⁻¹ ∫_{B_σ} F^β`, `A = moserA n`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The pointwise algebra of the Caccioppoli inequality: with `u = ∇η`, `v = ∇F`, `e = η`,
`P = F^{β/2}`, `Q = F^{β/2−1}`, `∇(ηF^{β/2}) = P u + e (β/2) Q v` and
`∇(η² F^{β−1}) = 2ePQ u + e²(β−1)Q² v`. -/
theorem inner_caccioppoli_pointwise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) {e P Q β : ℝ} (he : 0 ≤ e) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hβ : 2 ≤ β) :
    ‖P • u + (e * (β / 2) * Q) • v‖ ^ 2 ≤
      (2 + 2 * β ^ 2 / (β - 1) ^ 2) * (P ^ 2 * ‖u‖ ^ 2) +
        β ^ 2 / (β - 1) * ⟪(2 * e * P * Q) • u + (e ^ 2 * (β - 1) * Q ^ 2) • v, v⟫ := by
  have hβ1 : 0 < β - 1 := by linarith
  have h1 : ‖P • u + (e * (β / 2) * Q) • v‖ ^ 2 ≤
      2 * ‖P • u‖ ^ 2 + 2 * ‖(e * (β / 2) * Q) • v‖ ^ 2 := by
    have := norm_add_le (P • u) ((e * (β / 2) * Q) • v)
    have h0 := norm_nonneg (P • u + (e * (β / 2) * Q) • v)
    nlinarith [sq_nonneg (‖P • u‖ - ‖(e * (β / 2) * Q) • v‖), norm_nonneg (P • u),
      norm_nonneg ((e * (β / 2) * Q) • v)]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP,
    abs_of_nonneg (by positivity : 0 ≤ e * (β / 2) * Q)] at h1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hc : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫ := by
    have := abs_real_inner_le_norm u v
    linarith [neg_abs_le ⟪u, v⟫]
  set X := e * Q * ‖v‖ with hX
  set Y := P * ‖u‖ with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hinner : 2 * e * P * Q * ⟪u, v⟫ + e ^ 2 * (β - 1) * Q ^ 2 * ‖v‖ ^ 2 ≥
      -2 * X * Y + (β - 1) * X ^ 2 := by
    have h2 : 2 * e * P * Q * ⟪u, v⟫ ≥ 2 * e * P * Q * (-(‖u‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have e1 : 2 * e * P * Q * (-(‖u‖ * ‖v‖)) = -2 * X * Y := by rw [hX, hY]; ring
    have e2 : e ^ 2 * (β - 1) * Q ^ 2 * ‖v‖ ^ 2 = (β - 1) * X ^ 2 := by rw [hX]; ring
    linarith
  have key : β ^ 2 / 2 * X ^ 2 ≤ 2 * β ^ 2 / (β - 1) ^ 2 * Y ^ 2 +
      β ^ 2 / (β - 1) * (-2 * X * Y + (β - 1) * X ^ 2) := by
    have e3 : 2 * β ^ 2 / (β - 1) ^ 2 * Y ^ 2 + β ^ 2 / (β - 1) * (-2 * X * Y + (β - 1) * X ^ 2) -
        β ^ 2 / 2 * X ^ 2 = β ^ 2 / 2 * (X - 2 * Y / (β - 1)) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (X - 2 * Y / (β - 1))]
  have hβq : 0 ≤ β ^ 2 / (β - 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hinner hβq
  have e4 : (e * (β / 2) * Q) ^ 2 * ‖v‖ ^ 2 = β ^ 2 / 4 * X ^ 2 := by rw [hX]; ring
  have e5 : P ^ 2 * ‖u‖ ^ 2 = Y ^ 2 := by rw [hY]; ring
  rw [e5]
  nlinarith

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Powers of a positive `C²` function are `C²`. -/
theorem contMDiff_rpow_of_pos {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F)
    (hFpos : ∀ x, 0 < F x) (γ : ℝ) : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 fun x ↦ F x ^ γ := fun x ↦
  (Real.contDiffAt_rpow_const_of_ne (hFpos x).ne').comp_contMDiffAt (hF x)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `∇(F^γ) = γ F^{γ−1} ∇F` for `F > 0`. -/
theorem rgrad_rpow_of_pos {F : M → ℝ} {y : M} (hF : MDiffAt F y) (hFpos : 0 < F y) (γ : ℝ) :
    rgrad (E := 𝔼 n) (fun x ↦ F x ^ γ) y = (γ * F y ^ (γ - 1)) • rgrad (E := 𝔼 n) F y := by
  rw [rgrad_comp (h := fun s : ℝ ↦ s ^ γ)
    (Real.hasDerivAt_rpow_const (Or.inl hFpos.ne')).differentiableAt hF,
    (Real.hasDerivAt_rpow_const (Or.inl hFpos.ne')).deriv]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `∇(η²) = 2η ∇η`. -/
theorem rgrad_sq {η : M → ℝ} {y : M} (hη : MDiffAt η y) :
    rgrad (E := 𝔼 n) (fun x ↦ η x ^ 2) y = (2 * η y) • rgrad (E := 𝔼 n) η y := by
  rw [rgrad_comp (h := fun s : ℝ ↦ s ^ 2) (differentiableAt_pow 2) hη]
  congr 1
  simp

/-- Continuous functions vanishing off a compact set are integrable. -/
theorem integrable_of_continuous_of_eq_zero [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsLocallyFiniteMeasure μ] {f : M → ℝ} (hf : Continuous f) {K : Set M}
    (hK : IsCompact K) (hfK : ∀ x ∉ K, f x = 0) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hfK)

end Manifold

section Caccioppoli

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **Caccioppoli inequality** for positive `C²` subsolutions `ΔF ≥ −λF` on `U`, tested with
`η² F^{β−1}` (`η` smooth, `η ≥ 0`, compact support in `U`, `β ≥ 2`). -/
theorem integral_norm_rgrad_sq_le_caccioppoli [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F)
    (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam) {U : Set M}
    (hsub : ∀ y ∈ U, -(lam * F y) ≤ rlap (𝔼 n) F y) {η : M → ℝ}
    (hη : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ η) (hη0 : ∀ x, 0 ≤ η x) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) {β : ℝ} (hβ : 2 ≤ β) :
    ∫ x, ‖rgrad (E := 𝔼 n) (fun y ↦ η y * F y ^ (β / 2)) x‖ ^ 2 ∂μ ≤
      10 * ∫ x, ‖rgrad (E := 𝔼 n) η x‖ ^ 2 * F x ^ β ∂μ +
        2 * β * lam * ∫ x, η x ^ 2 * F x ^ β ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : T2Space M := inferInstance
  set K := tsupport η with hKd
  have hK : IsCompact K := hηc
  have hη2 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 η := hη.of_le (by simp)
  have hηK : ∀ x ∉ K, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  set ψ : M → ℝ := fun y ↦ η y ^ 2 * F y ^ (β - 1) with hψd
  set h : M → ℝ := fun y ↦ η y * F y ^ (β / 2) with hhd
  have hψs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 ψ := (hη2.pow 2).mul (contMDiff_rpow_of_pos hF hFpos _)
  have hhs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 h := hη2.mul (contMDiff_rpow_of_pos hF hFpos _)
  have hψK : ∀ x ∉ K, ψ x = 0 := fun x hx ↦ by simp [hψd, hηK x hx]
  have htψ : tsupport ψ ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
    by_contra hc
    exact hx (hψK x hc)
  have hth : tsupport h ⊆ K := tsupport_mul_subset_left
  have hdiff : ∀ y, MDiffAt F y := fun y ↦ (hF y).mdifferentiableAt (by norm_num)
  have hdη : ∀ y, MDiffAt η y := fun y ↦ (hη2 y).mdifferentiableAt (by norm_num)
  -- the gradients
  have hgψ : ∀ y, rgrad (E := 𝔼 n) ψ y =
      (2 * η y * F y ^ (β / 2) * F y ^ (β / 2 - 1)) • rgrad (E := 𝔼 n) η y +
        (η y ^ 2 * (β - 1) * (F y ^ (β / 2 - 1)) ^ 2) • rgrad (E := 𝔼 n) F y := by
    intro y
    have hp := hFpos y
    rw [hψd, rgrad_mul ((hη2.pow 2) y |>.mdifferentiableAt (by norm_num))
      ((contMDiff_rpow_of_pos hF hFpos _) y |>.mdifferentiableAt (by norm_num)),
      rgrad_sq (hdη y), rgrad_rpow_of_pos (hdiff y) hp, smul_smul, smul_smul, add_comm]
    congr 2
    · rw [show β - 1 = β / 2 + (β / 2 - 1) by ring, Real.rpow_add hp]; ring
    · have e : (F y ^ (β / 2 - 1)) ^ 2 = F y ^ (β - 1 - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
      rw [e]; ring
  have hgh : ∀ y, rgrad (E := 𝔼 n) h y = F y ^ (β / 2) • rgrad (E := 𝔼 n) η y +
      (η y * (β / 2) * F y ^ (β / 2 - 1)) • rgrad (E := 𝔼 n) F y := by
    intro y
    rw [hhd, rgrad_mul (hdη y) ((contMDiff_rpow_of_pos hF hFpos _) y |>.mdifferentiableAt
      (by norm_num)), rgrad_rpow_of_pos (hdiff y) (hFpos y), smul_smul, add_comm]
    congr 2
    ring
  -- the pointwise bound
  have hpt : ∀ y, ‖rgrad (E := 𝔼 n) h y‖ ^ 2 ≤
      (2 + 2 * β ^ 2 / (β - 1) ^ 2) * (‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β) +
        β ^ 2 / (β - 1) * ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ := by
    intro y
    have hp := hFpos y
    have h1 := inner_caccioppoli_pointwise (rgrad (E := 𝔼 n) η y) (rgrad (E := 𝔼 n) F y)
      (hη0 y) (Real.rpow_nonneg hp.le (β / 2)) (Real.rpow_nonneg hp.le (β / 2 - 1)) hβ
    rw [hgh y, hgψ y]
    have e : (F y ^ (β / 2)) ^ 2 * ‖rgrad (E := 𝔼 n) η y‖ ^ 2 =
        ‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num; ring
    rw [← e]
    exact h1
  -- integrability
  have hcont_inner : Continuous fun y ↦ ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ :=
    continuous_iff_continuousAt.2 fun y ↦
      (contMDiffAt_inner_two (contMDiffAt_rgrad (k := 1) le_rfl (hψs y))
        (contMDiffAt_rgrad (k := 1) le_rfl (hF y))).continuousAt
  have hiI : Integrable (fun y ↦ ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫) μ :=
    integrable_of_continuous_of_eq_zero hcont_inner hK fun x hx ↦ by
      rw [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hx (htψ h')),
        inner_zero_left]
  have hcη := continuous_norm_rgrad_of_two hη2
  have hFβ : ∀ γ : ℝ, Continuous fun y ↦ F y ^ γ := fun γ ↦
    (contMDiff_rpow_of_pos hF hFpos γ).continuous
  have hiZ : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β) μ :=
    integrable_of_continuous_of_eq_zero ((hcη.pow 2).mul (hFβ β)) hK fun x hx ↦ by
      rw [norm_rgrad_eq_zero_of_notMem_tsupport hx]; ring
  have hiΛ : Integrable (fun y ↦ η y ^ 2 * F y ^ β) μ :=
    integrable_of_continuous_of_eq_zero ((hη.continuous.pow 2).mul (hFβ β)) hK fun x hx ↦ by
      rw [hηK x hx]; ring
  have hih : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) h y‖ ^ 2) μ :=
    integrable_of_continuous_of_eq_zero ((continuous_norm_rgrad_of_two hhs).pow 2) hK
      fun x hx ↦ by rw [norm_rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hx (hth h'))]; ring
  have hiψΔ : Integrable (fun y ↦ ψ y * rlap (𝔼 n) F y) μ :=
    integrable_of_continuous_of_eq_zero (hψs.continuous.mul (continuous_rlap hF)) hK
      fun x hx ↦ by rw [hψK x hx, zero_mul]
  -- Green's identity and the subsolution property
  have hgreen := integral_mul_rlap hμ (hψs.of_le (by norm_num)) hF hK hψK
  have hI : ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ ∂μ ≤
      lam * ∫ y, η y ^ 2 * F y ^ β ∂μ := by
    have h1 : -(lam * ∫ y, η y ^ 2 * F y ^ β ∂μ) ≤ ∫ y, ψ y * rlap (𝔼 n) F y ∂μ := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono (hiΛ.const_mul lam).neg hiψΔ fun y ↦ ?_
      by_cases hy : y ∈ K
      · have hp := hFpos y
        have hψy : ψ y * F y = η y ^ 2 * F y ^ β := by
          rw [hψd]
          simp only
          rw [mul_assoc, ← Real.rpow_add_one hp.ne']; ring_nf
        have hψ0 : 0 ≤ ψ y := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp.le _)
        have := mul_le_mul_of_nonneg_left (hsub y (hηU hy)) hψ0
        simp only
        nlinarith
      · simp only [hψK y hy, hηK y hy, zero_mul]; norm_num
    linarith
  -- integrate the pointwise bound
  have hβ1 : 0 < β - 1 := by linarith
  have hc1 : 2 + 2 * β ^ 2 / (β - 1) ^ 2 ≤ 10 := by
    have : 2 * β ^ 2 / (β - 1) ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hc2 : β ^ 2 / (β - 1) ≤ 2 * β := by
    rw [div_le_iff₀ hβ1]; nlinarith
  have hZ0 : 0 ≤ ∫ y, ‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β ∂μ :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hFpos y).le _)
  have hΛ0 : 0 ≤ ∫ y, η y ^ 2 * F y ^ β ∂μ :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hFpos y).le _)
  have hint : ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ ≤ ∫ x,
      ((2 + 2 * β ^ 2 / (β - 1) ^ 2) * (‖rgrad (E := 𝔼 n) η x‖ ^ 2 * F x ^ β) +
        β ^ 2 / (β - 1) * ⟪rgrad (E := 𝔼 n) ψ x, rgrad (E := 𝔼 n) F x⟫) ∂μ :=
    integral_mono hih ((hiZ.const_mul _).add (hiI.const_mul _)) hpt
  rw [integral_add (hiZ.const_mul _) (hiI.const_mul _), integral_const_mul,
    integral_const_mul] at hint
  have hq0 : 0 ≤ β ^ 2 / (β - 1) := by positivity
  calc ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ
      ≤ (2 + 2 * β ^ 2 / (β - 1) ^ 2) * ∫ y, ‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β ∂μ +
        β ^ 2 / (β - 1) * ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ ∂μ := hint
    _ ≤ 10 * ∫ y, ‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β ∂μ +
        β ^ 2 / (β - 1) * (lam * ∫ y, η y ^ 2 * F y ^ β ∂μ) := by
        gcongr
    _ ≤ 10 * ∫ y, ‖rgrad (E := 𝔼 n) η y‖ ^ 2 * F y ^ β ∂μ +
        2 * β * lam * ∫ y, η y ^ 2 * F y ^ β ∂μ := by
        have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hlam hΛ0)
        nlinarith

end Caccioppoli

section Step

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- The constant of the Moser step. -/
def moserA (n : ℕ) : ℝ := max (164 * sobConst n) 1

theorem one_le_moserA (n : ℕ) : 1 ≤ moserA n := le_max_right _ _

/-- Continuous functions are integrable on balls (connected complete `M`). -/
theorem integrableOn_eball_of_continuous {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {f : M → ℝ} (hf : Continuous f) (p : M) (s : ℝ) :
    IntegrableOn f (eball p (ENNReal.ofReal s)) μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedEBall_of_isRiemannianManifold
    𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top)).mono_set eball_subset_closedEBall

/-- **The Moser step** (lecture notes, proof of Theorem 15.14, Step 3, inequality (15)), for
positive `C²` subsolutions `ΔF ≥ −λF` on `B_σ(p)` with `λ r² ≤ 1`, `k r² ≥ −1`:
for `0 ≤ ρ < σ < r` and `β ≥ 2`,
`(|B|⁻¹ ∫_{B_ρ} F^{qβ})^{1/q} ≤ A β (r/(σ − ρ))² |B|⁻¹ ∫_{B_σ} F^β`, `B = B_r(p)`. -/
theorem moser_step (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {p : M} {r : ℝ} (hr : 0 < r)
    (hkr : -1 ≤ k * r ^ 2) {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F)
    (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam) (hlamr : lam * r ^ 2 ≤ 1)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσr : σ < r)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal σ), -(lam * F y) ≤ rlap (𝔼 n) F y) {β : ℝ}
    (hβ : 2 ≤ β) :
    ((∫ x in eball p (ENNReal.ofReal ρ), F x ^ (sobExp n * β) ∂μ) /
        μ.real (eball p (ENNReal.ofReal r))) ^ (1 / sobExp n) ≤
      moserA n * β * (r / (σ - ρ)) ^ 2 *
        ((∫ x in eball p (ENNReal.ofReal σ), F x ^ β ∂μ) /
          μ.real (eball p (ENNReal.ofReal r))) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set q := sobExp n with hq
  have hq1 : 1 < q := one_lt_sobExp n
  have hq0 : 0 < q := by linarith
  set V := μ.real (eball p (ENNReal.ofReal r)) with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨η, hηs, hη01, hη1, hηsupp, hηc, hηgrad⟩ :=
    exists_smooth_cutoff_between (E := 𝔼 n) p hρ hρσ
  have hσsub : eball p (ENNReal.ofReal σ) ⊆ eball p (ENNReal.ofReal r) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal hσr.le)
  set h : M → ℝ := fun y ↦ η y * F y ^ (β / 2) with hhd
  have hhs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 h :=
    (hηs.of_le (by simp)).mul (contMDiff_rpow_of_pos hF hFpos _)
  have hhc : HasCompactSupport h := hηc.mul_right
  have hhB : tsupport h ⊆ eball p (ENNReal.ofReal r) :=
    tsupport_mul_subset_left.trans (hηsupp.trans hσsub)
  have hSob := integral_sq_rpow_le_sobolev hn hk hRic hμ hr hkr hhs hhc hhB
  have hcacc := integral_norm_rgrad_sq_le_caccioppoli hμ hF hFpos hlam hsub hηs
    (fun x ↦ (hη01 x).1) hηc hηsupp hβ
  set S := ∫ x in eball p (ENNReal.ofReal σ), F x ^ β ∂μ with hS
  have hFc : ∀ γ : ℝ, Continuous fun y ↦ F y ^ γ := fun γ ↦
    (contMDiff_rpow_of_pos hF hFpos γ).continuous
  have hS0 : 0 ≤ S := setIntegral_nonneg measurableSet_eball fun x _ ↦
    Real.rpow_nonneg (hFpos x).le _
  have hηK : ∀ x ∉ eball p (ENNReal.ofReal σ), η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hηsupp h')
  have hgK : ∀ x ∉ eball p (ENNReal.ofReal σ), ‖rgrad (E := 𝔼 n) η x‖ = 0 := fun x hx ↦
    norm_rgrad_eq_zero_of_notMem_tsupport fun h' ↦ hx (hηsupp h')
  have hσρ : 0 < σ - ρ := by linarith
  -- the gradient term
  have hZ : ∫ x, ‖rgrad (E := 𝔼 n) η x‖ ^ 2 * F x ^ β ∂μ ≤ (4 / (σ - ρ)) ^ 2 * S := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := eball p (ENNReal.ofReal σ))
      fun x hx ↦ by rw [hgK x hx]; ring, hS, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_eball_of_continuous hμ
      (((continuous_norm_rgrad_of_two (hηs.of_le (by simp))).pow 2).mul (hFc β)) p σ)
      ((integrableOn_eball_of_continuous hμ (hFc β) p σ).const_mul _) measurableSet_eball
      fun x _ ↦ ?_
    have := hηgrad x
    have h4 : ‖rgrad (E := 𝔼 n) η x‖ ^ 2 ≤ (4 / (σ - ρ)) ^ 2 := by
      gcongr
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (hFpos x).le _)
  -- the zero-order term
  have hΛ : ∫ x, η x ^ 2 * F x ^ β ∂μ ≤ S := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := eball p (ENNReal.ofReal σ))
      fun x hx ↦ by rw [hηK x hx]; ring, hS]
    refine setIntegral_mono_on (integrableOn_eball_of_continuous hμ
      ((hηs.continuous.pow 2).mul (hFc β)) p σ)
      (integrableOn_eball_of_continuous hμ (hFc β) p σ) measurableSet_eball fun x _ ↦ ?_
    have h1 : η x ^ 2 ≤ 1 := by
      have := hη01 x; nlinarith [this.1, this.2]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hFpos x).le _) h1
  have hh2 : ∀ x, h x ^ 2 = η x ^ 2 * F x ^ β := fun x ↦ by
    rw [hhd]; simp only
    rw [mul_pow, ← Real.rpow_natCast (F x ^ (β / 2)), ← Real.rpow_mul (hFpos x).le]
    norm_num
  -- the left side
  have hhq : Continuous fun x ↦ (h x ^ 2) ^ q :=
    (hhs.continuous.pow 2).rpow_const fun x ↦ Or.inr hq0.le
  have hhqi : Integrable (fun x ↦ (h x ^ 2) ^ q) μ :=
    integrable_of_continuous_of_eq_zero hhq (hηc) fun x hx ↦ by
      rw [hhd]; simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      rw [zero_pow two_ne_zero, Real.zero_rpow hq0.ne']
  have hL : ∫ x in eball p (ENNReal.ofReal ρ), F x ^ (q * β) ∂μ ≤ ∫ x, (h x ^ 2) ^ q ∂μ := by
    have e : ∫ x in eball p (ENNReal.ofReal ρ), F x ^ (q * β) ∂μ =
        ∫ x in eball p (ENNReal.ofReal ρ), (h x ^ 2) ^ q ∂μ := by
      refine setIntegral_congr_fun measurableSet_eball fun x hx ↦ ?_
      rw [hh2, hη1 x (eball_subset_closedEBall hx), one_pow, one_mul,
        ← Real.rpow_mul (hFpos x).le, mul_comm]
    rw [e]
    exact setIntegral_le_integral hhqi (Eventually.of_forall fun x ↦
      Real.rpow_nonneg (sq_nonneg _) _)
  have hint2 : ∫ x, h x ^ 2 ∂μ = ∫ x, η x ^ 2 * F x ^ β ∂μ := integral_congr_ae
    (Eventually.of_forall hh2)
  -- combine
  set T := (r / (σ - ρ)) ^ 2 with hT
  have hT1 : 1 ≤ T := by
    rw [hT]; exact one_le_pow₀ ((one_le_div hσρ).2 (by linarith))
  have hlamΛ : r ^ 2 * (2 * β * lam * ∫ x, η x ^ 2 * F x ^ β ∂μ) ≤ 2 * β * S := by
    have hΛ0 : 0 ≤ ∫ x, η x ^ 2 * F x ^ β ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hFpos x).le _)
    calc r ^ 2 * (2 * β * lam * ∫ x, η x ^ 2 * F x ^ β ∂μ)
        = 2 * β * (lam * r ^ 2) * ∫ x, η x ^ 2 * F x ^ β ∂μ := by ring
      _ ≤ 2 * β * 1 * S := by gcongr
      _ = 2 * β * S := by ring
  have hgradT : r ^ 2 * (10 * ((4 / (σ - ρ)) ^ 2 * S)) = 160 * T * S := by
    rw [hT]; field_simp; ring
  have hbound : r ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ + 2 * ∫ x, h x ^ 2 ∂μ ≤
      164 * β * T * S := by
    rw [hint2]
    have h1 : r ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ ≤ 160 * T * S + 2 * β * S := by
      calc r ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ
          ≤ r ^ 2 * (10 * ∫ x, ‖rgrad (E := 𝔼 n) η x‖ ^ 2 * F x ^ β ∂μ +
            2 * β * lam * ∫ x, η x ^ 2 * F x ^ β ∂μ) := by gcongr
        _ ≤ r ^ 2 * (10 * ((4 / (σ - ρ)) ^ 2 * S) +
            2 * β * lam * ∫ x, η x ^ 2 * F x ^ β ∂μ) := by gcongr
        _ = r ^ 2 * (10 * ((4 / (σ - ρ)) ^ 2 * S)) +
            r ^ 2 * (2 * β * lam * ∫ x, η x ^ 2 * F x ^ β ∂μ) := by ring
        _ ≤ 160 * T * S + 2 * β * S := by rw [hgradT]; linarith
    have h2 : 2 * ∫ x, η x ^ 2 * F x ^ β ∂μ ≤ 2 * S := by linarith
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ β) (by linarith : (0 : ℝ) ≤ T - 1)) hS0,
      mul_nonneg (by linarith : (0:ℝ) ≤ β - 2) hS0, mul_nonneg (by linarith : (0 : ℝ) ≤ T) hS0]
  have hCS := sobConst_nonneg n
  calc ((∫ x in eball p (ENNReal.ofReal ρ), F x ^ (q * β) ∂μ) / V) ^ (1 / q)
      ≤ ((∫ x, (h x ^ 2) ^ q ∂μ) / V) ^ (1 / q) := by
        refine Real.rpow_le_rpow (div_nonneg (setIntegral_nonneg measurableSet_eball fun x _ ↦
          Real.rpow_nonneg (hFpos x).le _) hV0) (div_le_div_of_nonneg_right hL hV0)
          (by positivity)
    _ ≤ sobConst n * ((r ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ + 2 * ∫ x, h x ^ 2 ∂μ) / V) :=
        hSob
    _ ≤ sobConst n * ((164 * β * T * S) / V) := by gcongr
    _ ≤ moserA n * β * T * (S / V) := by
        have hSV : 0 ≤ S / V := div_nonneg hS0 hV0
        have hA : 164 * sobConst n ≤ moserA n := le_max_left _ _
        rw [mul_div_assoc, show 164 * β * T * (S / V) = 164 * (β * T * (S / V)) by ring]
        have : 0 ≤ β * T * (S / V) := by positivity
        nlinarith

end Step

end RicciGeometry
