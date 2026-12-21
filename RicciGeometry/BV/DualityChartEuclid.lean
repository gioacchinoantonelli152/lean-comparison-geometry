module

public import RicciGeometry.Analysis.MollifyL1
public import IntermediateCurvature.PDE.ChartTransfer
public import IntermediateCurvature.PDE.WeakDeriv

/-!
# Euclidean adjoint and anisotropic norm bound for mollification

Euclidean ingredients of the chart step of the
duality formula, for the mollification `mollify j = ρ_j ⋆ ·` of `IntermediateCurvature.PDE`:

* `integral_mollify_mul_fderiv`: the adjoint identity with a derivative,
  `∫ (ρ_j ⋆ h) ∂_v g = ∫ h ∂_v (ρ_j ⋆ g)` for `h ∈ L¹` and `g` a `C¹` function of compact support.
* `norm_sum_mollify_smul_le`: anisotropic norm bound. For vectors `τ_i` of a normed space `N` and
  `L¹` coefficients `W_i`, if `‖∑ W_i(y - h) τ_i‖ ≤ B` for all `‖h‖ < 1/(j+1)`, then
  `‖∑ (ρ_j ⋆ W_i)(y) τ_i‖ ≤ B` (Minkowski for the norm of `N`, which in the application is the
  Riemannian norm at one fixed point).
* `exists_inner_le_of_dist_lt`, `exists_le_mul_of_dist_lt`: uniform control of the variation of a
  continuous positive definite operator family, respectively of a positive function, on a compact
  set: `⟪S y w, w⟫ ≤ (1 + η) ⟪S y' w, w⟫` and `p y ≤ (1 + η) p y'` for `dist y y' < r`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Metric Function
open scoped ENNReal Topology RealInnerProductSpace
open IntermediateCurvature.PDE

namespace RicciGeometry

namespace MollifyL1

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Adjoint identity with a derivative: `∫ (ρ_j ⋆ h) ∂_v g = ∫ h ∂_v (ρ_j ⋆ g)`. -/
theorem integral_mollify_mul_fderiv {h g : V → ℝ} (hh : Integrable h) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (j : ℕ) (v : V) :
    ∫ y, mollify j h y * fderiv ℝ g y v = ∫ y, h y * fderiv ℝ (mollify j g) y v := by
  have hGc : Continuous fun y ↦ fderiv ℝ g y v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGs : HasCompactSupport fun y ↦ fderiv ℝ g y v :=
    (hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : V →L[ℝ] ℝ ↦ L v) (by simp)
  obtain ⟨C, hC⟩ := hGc.bounded_above_of_compact_support hGs
  rw [integral_mollify_mul_eq hh hGc.aestronglyMeasurable ⟨C, fun y ↦ by simpa using hC y⟩ j]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [fderiv_mollify_apply (hasWeakLineDerivOn_of_contDiff hg univ v) j y]

theorem continuous_fderiv_apply {g : V → ℝ} (hg : ContDiff ℝ 1 g) (v : V) :
    Continuous fun y ↦ fderiv ℝ g y v :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_fderiv_apply {g : V → ℝ} (hgc : HasCompactSupport g) (v : V) :
    HasCompactSupport fun y ↦ fderiv ℝ g y v :=
  (hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : V →L[ℝ] ℝ ↦ L v) (by simp)

/-- Mollification preserves integrability. -/
theorem integrable_mollify {w : V → ℝ} (hw : Integrable w) (j : ℕ) : Integrable (mollify j w) :=
  ⟨(contDiff_mollify hw.locallyIntegrable j).continuous.aestronglyMeasurable,
    (lintegral_enorm_mollify_le hw j).trans_lt hw.hasFiniteIntegral⟩

end Adjoint

section Anisotropic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integrable_mollifier_mul_sub {w : V → ℝ} (hw : Integrable w) (j : ℕ) (x : V) :
    Integrable (fun h : V ↦ mollifier j h * w (x - h)) :=
  (integrable_mollifier_mul hw.locallyIntegrable j x).comp_sub_left x |>.congr
    (Eventually.of_forall fun h ↦ by simp)

/-- **Anisotropic norm bound.** For vectors `τ_i` of a complete normed space `N` and integrable
coefficients `W_i`: if `‖∑ W_i (y - h) • τ_i‖ ≤ B` whenever `‖h‖ < 1 / (j + 1)`, then
`‖∑ (ρ_j ⋆ W_i)(y) • τ_i‖ ≤ B`. -/
theorem norm_sum_mollify_smul_le {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [CompleteSpace N] {ι : Type*} [Fintype ι] {W : ι → V → ℝ} (hW : ∀ i, Integrable (W i))
    (τ : ι → N) (j : ℕ) (y : V) {B : ℝ}
    (hB : ∀ h : V, ‖h‖ < 1 / ((j : ℝ) + 1) → ‖∑ i, W i (y - h) • τ i‖ ≤ B) :
    ‖∑ i, mollify j (W i) y • τ i‖ ≤ B := by
  have hint : ∀ i, Integrable (fun h : V ↦ (mollifier j h * W i (y - h)) • τ i) := fun i ↦
    (integrable_mollifier_mul_sub (hW i) j y).smul_const _
  have e : ∑ i, mollify j (W i) y • τ i = ∫ h, mollifier j h • ∑ i, W i (y - h) • τ i := by
    have : ∀ h : V, mollifier j h • ∑ i, W i (y - h) • τ i
        = ∑ i, (mollifier j h * W i (y - h)) • τ i := fun h ↦ by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_const, mollify_apply_sub]
  rw [e]
  have hρB : Integrable (fun h : V ↦ mollifier j h * B) := (integrable_mollifier j).mul_const B
  refine (norm_integral_le_of_norm_le hρB (Eventually.of_forall fun h ↦ ?_)).trans
    (le_of_eq ?_)
  · rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg j h)]
    by_cases hh : ‖h‖ < 1 / ((j : ℝ) + 1)
    · exact mul_le_mul_of_nonneg_left (hB h hh) (mollifier_nonneg j h)
    · simp [mollifier_eq_zero j (not_lt.1 hh)]
  · rw [integral_mul_const, integral_mollifier, one_mul]

end Anisotropic

section Uniform

/-- **Variation of a positive definite operator family.** If `S` is continuous on the compact set `K`
of `𝔼 n` with `⟪S y ξ, ξ⟫ > 0` for `ξ ≠ 0`, then for every `η > 0` there is `r > 0` with
`⟪S y w, w⟫ ≤ (1 + η) ⟪S y' w, w⟫` for all `y, y' ∈ K` with `dist y y' < r` and all `w`. -/
theorem exists_inner_le_of_dist_lt {n : ℕ} {K : Set (𝔼 n)} (hK : IsCompact K)
    {S : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} (hS : ContinuousOn S K)
    (hpos : ∀ y ∈ K, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪S y ξ, ξ⟫) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ y ∈ K, ∀ y' ∈ K, dist y y' < r → ∀ w : 𝔼 n, ⟪S y w, w⟫ ≤ (1 + η) * ⟪S y' w, w⟫ := by
  obtain ⟨c, hc, hell⟩ := exists_elliptic_of_continuousOn hK hS hpos
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hS)
    (η * c) (by positivity)
  refine ⟨r, hr, fun y hy y' hy' hd w ↦ ?_⟩
  have h1 := hu y hy y' hy' hd
  rw [dist_eq_norm] at h1
  have h2 : ⟪S y w, w⟫ - ⟪S y' w, w⟫ ≤ η * c * ‖w‖ ^ 2 := by
    rw [← inner_sub_left, ← sub_apply]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖(S y - S y') w‖ * ‖w‖ ≤ ‖S y - S y'‖ * ‖w‖ * ‖w‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * c * ‖w‖ * ‖w‖ := by gcongr
      _ = η * c * ‖w‖ ^ 2 := by ring
  have h3 := hell y' hy' w
  nlinarith [mul_le_mul_of_nonneg_left h3 hη.le]

/-- **Variation of a positive function**: for `p` continuous and positive on the compact `K` and
`η > 0` there is `r > 0` with `p y ≤ (1 + η) p y'` for `y, y' ∈ K`, `dist y y' < r`. -/
theorem exists_le_mul_of_dist_lt {α : Type*} [PseudoMetricSpace α] {K : Set α} (hK : IsCompact K)
    {p : α → ℝ} (hp : ContinuousOn p K) (hpos : ∀ y ∈ K, 0 < p y) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ y ∈ K, ∀ y' ∈ K, dist y y' < r → p y ≤ (1 + η) * p y' := by
  by_cases hne : K.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hp
    have hc := hpos y₀ hy₀
    obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hp)
      (η * p y₀) (by positivity)
    refine ⟨r, hr, fun y hy y' hy' hd ↦ ?_⟩
    have h1 := hu y hy y' hy' hd
    rw [Real.dist_eq] at h1
    have h2 := (le_abs_self _).trans h1.le
    have h3 : p y₀ ≤ p y' := hmin hy'
    nlinarith [mul_le_mul_of_nonneg_left h3 hη.le]
  · exact ⟨1, one_pos, fun y hy ↦ absurd ⟨y, hy⟩ hne⟩

end Uniform

end MollifyL1

end RicciGeometry
