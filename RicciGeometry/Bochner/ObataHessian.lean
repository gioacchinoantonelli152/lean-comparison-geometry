module

public import RicciGeometry.Bochner.Lichnerowicz
public import RicciGeometry.Bochner.Killing
public import RicciGeometry.Cone.AnnulusHessian

/-!
# Obata rigidity, Step 1: `Hess f = -k f g` (lecture notes, Theorem 5.6, p. 25)

* `obata_hessian`: on a closed connected manifold with `n ≥ 2` and `Ric ≥ (n-1)k`, `k > 0`, a
  nonconstant smooth `f` with `Δf = -n k f` satisfies `Hess f = -k f · id` at every point.

Proof: integrate the pointwise Bochner identity as in `lichnerowicz`. The sum of the two
pointwise defects `|Hess f|² - (Δf)²/n ≥ 0` and `Ric(∇f,∇f) - (n-1)k|∇f|² ≥ 0` equals the
continuous function `(1/2) Δ|∇f|² - n k² f² + k |∇f|²`, whose integral vanishes (Green, with
`∫|∇f|² = n k ∫ f²`). Hence the first defect vanishes identically, and the identity
`|A - c id|² = |A|² - 2 c tr A + c² n` with `c = tr A / n` shows that `Hess f` is a multiple of the
identity.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Pointwise algebra of Obata's equality case.** If `|Hess f|² = n k² f²` at `x` and
`Δ f = -n k f` at `x`, then `Hess f = (-k f) id` at `x`. -/
theorem rhess_eq_smul_id_of_hsNormSq {k : ℝ} {f : M → ℝ} {x : M}
    (hΔ : rlap (𝔼 n) f x = -((n : ℝ) * k) * f x)
    (hhs : hsNormSq (rhess (𝔼 n) f x) = n * k ^ 2 * f x ^ 2) :
    rhess (𝔼 n) f x = (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
  have h := hsNormSq_sub_smul_id (rhess (𝔼 n) f x) (-k * f x)
  rw [hdim, ← rlap_eq_trace_rhess, hΔ, hhs] at h
  have h0 : hsNormSq (rhess (𝔼 n) f x -
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) = 0 := by
    rw [h]; ring
  exact sub_eq_zero.1 (eq_zero_of_hsNormSq_eq_zero _ h0)

section Obata

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]

/-- **Obata, Step 1** (Theorem 5.6, equality case, p. 25): `Hess f = -k f g`. -/
theorem obata_hessian (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hlamf : ∀ x, rlap (𝔼 n) f x = -((n : ℝ) * k) * f x) (hnc : ∃ x y, f x ≠ f y)
    (x : M) :
    rhess (𝔼 n) f x = (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hf2 : CMDiff 2 f := hf.of_le (by simp)
  have hmd : ∀ z, MDiffAt f z := fun z ↦ (hf z).mdifferentiableAt (by simp)
  set g : M → ℝ := fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
    (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) with hg
  have hg2 : CMDiff 2 g := contMDiff_inner_rgrad_self hf
  have hgc : Continuous g := hg2.continuous
  have hlapf : rlap (𝔼 n) f = (-((n : ℝ) * k)) • f := by funext z; simp [hlamf z]
  have hgradΔ : ∀ z, rgrad (E := 𝔼 n) (rlap (𝔼 n) f) z = (-((n : ℝ) * k)) • rgrad (E := 𝔼 n) f z := by
    intro z; rw [hlapf]; exact PDE.rgrad_const_smul (hmd z) _
  have hcont : ∀ h : M → ℝ, Continuous h → Integrable h μ := fun h hc ↦
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  set A := ∫ z, f z ^ 2 ∂μ with hA
  set B := ∫ z, g z ∂μ with hB
  have hfc : Continuous f := hf.continuous
  have hBA : B = (n * k) * A := by
    have h := integral_mul_rlap hμ (hf.of_le (by simp : (1 : ℕ∞) ≤ ∞)) hf2
      (isCompact_univ) (K := univ) (fun z hz ↦ absurd (mem_univ z) hz)
    have e1 : (fun z ↦ f z * rlap (𝔼 n) f z) = fun z ↦ -((n : ℝ) * k) * f z ^ 2 := by
      funext z; rw [hlamf z]; ring
    rw [e1, integral_const_mul] at h
    have : (∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) f z) ∂μ) = B := rfl
    rw [this] at h
    linarith
  have hΔg : ∫ z, rlap (𝔼 n) g z ∂μ = 0 :=
    integral_rlap_eq_zero hμ hg2 (HasCompactSupport.of_compactSpace g)
  -- the sum of the two defects
  set W : M → ℝ := fun z ↦ (1 / 2 : ℝ) * rlap (𝔼 n) g z - n * k ^ 2 * f z ^ 2 + k * g z with hW
  have hWc : Continuous W :=
    (((continuous_const.mul (continuous_rlap hg2)).sub
      (continuous_const.mul (hfc.pow 2))).add (continuous_const.mul hgc))
  have hD : ∀ z, hsNormSq (rhess (𝔼 n) f z) - n * k ^ 2 * f z ^ 2 +
      ((curvTensor (E := 𝔼 n) z).ricci (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) -
        ((n - 1 : ℝ) * k) * g z) = W z := by
    intro z
    have hb := bochner_formula (n := n) (M := M) hf z
    rw [hgradΔ z, inner_smul_right] at hb
    have e : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) f z) = g z := rfl
    rw [e] at hb
    simp only [hW]
    linarith
  have hD1 : ∀ z, 0 ≤ hsNormSq (rhess (𝔼 n) f z) - n * k ^ 2 * f z ^ 2 := by
    intro z
    have h := sq_rlap_le (n := n) f z
    rw [hlamf z] at h
    have : (n : ℝ) * (n * k ^ 2 * f z ^ 2) ≤ n * hsNormSq (rhess (𝔼 n) f z) := by nlinarith
    have := le_of_mul_le_mul_left this hnR
    linarith
  have hD2 : ∀ z, 0 ≤ (curvTensor (E := 𝔼 n) z).ricci (rgrad (E := 𝔼 n) f z)
      (rgrad (E := 𝔼 n) f z) - ((n - 1 : ℝ) * k) * g z := by
    intro z
    have h := ricci_ge_of_ricciGE hRic z (rgrad (E := 𝔼 n) f z)
    have e : ‖rgrad (E := 𝔼 n) f z‖ ^ 2 = g z := by
      simp only [hg]; rw [real_inner_self_eq_norm_sq]
    rw [e] at h
    linarith
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by rw [← hD z]; linarith [hD1 z, hD2 z]
  have hWint : ∫ z, W z ∂μ = 0 := by
    have i1 : Integrable (fun z ↦ (1 / 2 : ℝ) * rlap (𝔼 n) g z) μ :=
      hcont _ (continuous_const.mul (continuous_rlap hg2))
    have i2 : Integrable (fun z ↦ (n : ℝ) * k ^ 2 * f z ^ 2) μ :=
      hcont _ (continuous_const.mul (hfc.pow 2))
    have i3 : Integrable (fun z ↦ k * g z) μ := hcont _ (continuous_const.mul hgc)
    have i12 : Integrable (fun z ↦ (1 / 2 : ℝ) * rlap (𝔼 n) g z - n * k ^ 2 * f z ^ 2) μ :=
      i1.sub i2
    simp only [hW]
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hΔg]
    change (1 / 2 : ℝ) * 0 - n * k ^ 2 * A + k * B = 0
    rw [hBA]; ring
  have hWz := eq_zero_of_integral_eq_zero_of_isRiemannianVolume hμ hWc hW0 hWint
  have h1 : hsNormSq (rhess (𝔼 n) f x) = n * k ^ 2 * f x ^ 2 := by
    have := hD x
    rw [hWz x] at this
    linarith [hD1 x, hD2 x]
  exact rhess_eq_smul_id_of_hsNormSq (hlamf x) h1

end Obata

end RicciGeometry
