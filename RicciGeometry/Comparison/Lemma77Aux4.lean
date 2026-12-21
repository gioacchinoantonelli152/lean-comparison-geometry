module

public import RicciGeometry.Comparison.Lemma77Aux3
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete

/-!
# Lemma 7.7(A), support: small balls, `|∇r| = 1`, polarization

* `exists_eball_subset_image_segInt`: `B_R(p) ⊂ U_p` for some `R > 0` (`U_p = exp_p(seg°(p))`);
* `norm_rgrad_distFn`: `|∇r| = 1` on `U_p ∖ {p}`;
* `abs_inner_le_of_symm`: a symmetric endomorphism whose quadratic form is bounded by
  `ε |v|²` has operator-norm bilinear form bounded by `ε |a| |b|` (polarization).
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Polarization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Polarization.** If `S` is symmetric and `|⟪S v, v⟫| ≤ ε |v|²` for all `v`, then
`|⟪S a, b⟫| ≤ ε |a| |b|`. -/
theorem abs_inner_le_of_symm (S : V →L[ℝ] V) (hs : ∀ a b, ⟪S a, b⟫ = ⟪S b, a⟫) {ε : ℝ}
    (h : ∀ v, |⟪S v, v⟫| ≤ ε * ‖v‖ ^ 2) (a b : V) : |⟪S a, b⟫| ≤ ε * (‖a‖ * ‖b‖) := by
  have half : ∀ a b : V, |⟪S a, b⟫| ≤ ε / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have h1 : 4 * ⟪S a, b⟫ = ⟪S (a + b), a + b⟫ - ⟪S (a - b), a - b⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      rw [hs b a]
      ring
    have h2 := abs_le.1 (h (a + b))
    have h3 := abs_le.1 (h (a - b))
    have hpar := parallelogram_law_with_norm ℝ a b
    have hp2 : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      simp only [sq]; linarith
    have hq : ε * ‖a + b‖ ^ 2 + ε * ‖a - b‖ ^ 2 = ε * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
      rw [← mul_add, hp2]
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 := half (‖b‖ • a) (‖a‖ • b)
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_norm,
    mul_pow] at h1
  have h2 : ‖a‖ * (‖b‖ * |⟪S a, b⟫|) ≤ ε / 2 * (‖b‖ ^ 2 * ‖a‖ ^ 2 + ‖a‖ ^ 2 * ‖b‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hna, abs_of_pos hnb] at h1
    simpa [Real.norm_eq_abs, abs_of_pos hna, abs_of_pos hnb, mul_assoc] using h1
  have h3 : (‖a‖ * ‖b‖) * |⟪S a, b⟫| ≤ (‖a‖ * ‖b‖) * (ε * (‖a‖ * ‖b‖)) := by nlinarith
  exact le_of_mul_le_mul_left h3 (mul_pos hna hnb)

end Polarization

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Small balls lie in `U_p`.** -/
theorem exists_eball_subset_image_segInt [CompleteSpace M] (p : M) :
    ∃ R > (0 : ℝ), ∀ x : M, edist p x < ENNReal.ofReal R →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p := by
  obtain ⟨r0, hr0, e, he⟩ := exists_isNormalBall (E := 𝔼 (m + 1)) p
  refine ⟨r0 / 2, by positivity, fun x hx ↦ ?_⟩
  have hx' : x ∈ Metric.eball p (ENNReal.ofReal (r0 / 2)) := Metric.mem_eball'.2 hx
  rw [he.eball_eq_image (by positivity) (by linarith)] at hx'
  obtain ⟨u, hu, rfl⟩ := hx'
  have hun : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u < r0 / 2 :=
    mem_tangentBall_iff_norm.mp hu
  refine ⟨u, ⟨2, one_lt_two, ?_⟩, rfl⟩
  have h2 : ((2 : ℝ) • u : 𝔼 (m + 1)) ∈ tangentBall (𝔼 (m + 1)) p r0 := by
    refine mem_tangentBall_iff_norm.mpr ?_
    rw [tnorm_smul, abs_of_pos two_pos]
    linarith
  exact he.edist_expMap h2

/-- `|∇r| = 1` on `U_p ∖ {p}`. -/
theorem norm_rgrad_distFn [CompleteSpace M] [ConnectedSpace M] {p x : M}
    (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) : ‖rgrad (E := 𝔼 (m + 1)) (distFn p) x‖ = 1 := by
  obtain ⟨θ, t₀, hθ, ht₀, hmem, hxe, -, -, -, -⟩ := hessian_reduction hx hxp
  rw [hxe, (rgrad_distFn_expMap hθ ht₀ hmem).2]
  exact (norm_dExp_smul_self (by rw [geodesicDomain_eq_univ]; trivial)).trans hθ

end RicciGeometry
