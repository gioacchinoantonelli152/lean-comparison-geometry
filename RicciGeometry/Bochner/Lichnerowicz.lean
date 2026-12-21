module

public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Splitting.Hessian
public import IntermediateCurvature.PDE.Dirichlet2
public import RicciGeometry.Analysis.Liouville
public import RicciGeometry.Volume

/-!
# Bochner formula for functions and the Lichnerowicz inequality (lecture notes, pp. 22 and 25)

* `bochner_formula`: `(1/2) Δ|∇f|² = |Hess f|² + ⟨∇f, ∇Δf⟩ + Ric(∇f, ∇f)` for `f ∈ C^∞(M)`, any
  `M` (the printed boxed formula, p. 22; registration of the pointwise Bochner identity of
  `intermediate_curvature`);
* `lichnerowicz`: Theorem 5.6, inequality part. `M` closed and connected, `n ≥ 2`, `Ric ≥ (n-1)k`
  with `k > 0`, `f` smooth and nonconstant with `Δf = -λ f`; then `λ ≥ n k`. The hypotheses
  "connected", "`n ≥ 2`" and "`f` nonconstant" are needed (counterexamples to the
  literal print).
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

/-- **Bochner formula for functions** (p. 22, boxed), for `f ∈ C^∞(M)` on any Riemannian manifold:
`(1/2) Δ|∇f|² = |Hess f|² + ⟨∇f, ∇Δf⟩ + Ric(∇f, ∇f)`. -/
theorem bochner_formula {f : M → ℝ} (hf : CMDiff ∞ f) (p : M) :
    (1 / 2 : ℝ) * rlap (𝔼 n) (fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
        (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z)) p =
      hsNormSq (rhess (𝔼 n) f p) +
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (rgrad (E := 𝔼 n) f p)
          (rgrad (E := 𝔼 n) (rlap (𝔼 n) f) p) +
        (curvTensor (E := 𝔼 n) p).ricci (rgrad (E := 𝔼 n) f p) (rgrad (E := 𝔼 n) f p) := by
  have h := rlap_inner_rgrad_self (E := 𝔼 n) (M := M) (hf.of_le (by norm_cast)) p
  linarith

section Lichnerowicz

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] in
/-- A continuous nonnegative function with zero integral against the Riemannian volume vanishes. -/
theorem eq_zero_of_integral_eq_zero_of_isRiemannianVolume [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {h : M → ℝ} (hc : Continuous h)
    (h0 : ∀ z, 0 ≤ h z) (hi : ∫ z, h z ∂μ = 0) : ∀ z, h z = 0 := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have hint : Integrable h μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have hae : h =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg h0 hint).1 hi
  exact fun z ↦ congrFun ((Continuous.ae_eq_iff_eq μ hc continuous_zero).1 hae) z

/-- **Theorem 5.6 (Lichnerowicz), inequality** (p. 25). Let `M` be closed and connected, `n ≥ 2`,
`Ric ≥ (n-1)k` with `k > 0`, and `f ∈ C^∞(M)` nonconstant with `Δf = -λ f`. Then `λ ≥ n k`. -/
theorem lichnerowicz (hn : 2 ≤ n) {k : ℝ} (_hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {f : M → ℝ} {lam : ℝ} (hf : CMDiff ∞ f)
    (hlamf : ∀ x, rlap (𝔼 n) f x = -lam * f x) (hnc : ∃ x y, f x ≠ f y) :
    (n : ℝ) * k ≤ lam := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hf2 : CMDiff 2 f := hf.of_le (by simp)
  have hf3 : CMDiff 3 f := hf.of_le (by simp)
  have hmd : ∀ z, MDiffAt f z := fun z ↦ (hf z).mdifferentiableAt (by simp)
  set g : M → ℝ := fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
    (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) with hg
  have hg2 : CMDiff 2 g := contMDiff_inner_rgrad_self hf
  have hgc : Continuous g := hg2.continuous
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ by simp only [hg]; exact real_inner_self_nonneg
  have hlapf : rlap (𝔼 n) f = (-lam) • f := by funext x; simp [hlamf x]
  have hgradΔ : ∀ z, rgrad (E := 𝔼 n) (rlap (𝔼 n) f) z = (-lam) • rgrad (E := 𝔼 n) f z := by
    intro z; rw [hlapf]; exact PDE.rgrad_const_smul (hmd z) _
  have hcont : ∀ h : M → ℝ, Continuous h → Integrable h μ := fun h hc ↦
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  set A := ∫ z, f z ^ 2 ∂μ with hA
  set B := ∫ z, g z ∂μ with hB
  have hfc : Continuous f := hf.continuous
  -- Green: B = lam * A
  have hBA : B = lam * A := by
    have h := integral_mul_rlap hμ (hf.of_le (by simp : (1 : ℕ∞) ≤ ∞)) hf2
      (isCompact_univ) (K := univ) (fun z hz ↦ absurd (mem_univ z) hz)
    have e1 : (fun z ↦ f z * rlap (𝔼 n) f z) = fun z ↦ -lam * f z ^ 2 := by
      funext z; rw [hlamf z]; ring
    rw [e1, integral_const_mul] at h
    have : (∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) f z) ∂μ) = B := rfl
    rw [this] at h
    linarith
  -- A > 0
  have hA0 : 0 ≤ A := integral_nonneg fun z ↦ sq_nonneg _
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := eq_zero_of_integral_eq_zero_of_isRiemannianVolume hμ (hfc.pow 2)
        (fun z ↦ sq_nonneg _) h.symm
      obtain ⟨x, y, hxy⟩ := hnc
      exact hxy (by have h1 := this x; have h2 := this y; simp at h1 h2; rw [h1, h2])
  have hB0 : 0 ≤ B := integral_nonneg hg0
  -- integrate the Bochner inequality
  have hΔg : ∫ z, rlap (𝔼 n) g z ∂μ = 0 :=
    integral_rlap_eq_zero hμ hg2 (HasCompactSupport.of_compactSpace g)
  have hpt : ∀ z, 2 / (n : ℝ) * lam ^ 2 * f z ^ 2 + (-2 * lam + 2 * ((n - 1 : ℝ) * k)) * g z ≤
      rlap (𝔼 n) g z := by
    intro z
    have h := rlap_inner_rgrad_self_ge hn0 hRic (p := z) (hf3 z)
    rw [hlamf z, hgradΔ z] at h
    have e : ‖rgrad (E := 𝔼 n) f z‖ ^ 2 = g z := by
      simp only [hg]; rw [real_inner_self_eq_norm_sq]
    rw [e, inner_smul_right] at h
    have e2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) f z) = g z := rfl
    rw [e2] at h
    nlinarith [h]
  have hint1 : Integrable (fun z ↦ 2 / (n : ℝ) * lam ^ 2 * f z ^ 2) μ :=
    hcont _ (continuous_const.mul (hfc.pow 2))
  have hint2 : Integrable (fun z ↦ (-2 * lam + 2 * ((n - 1 : ℝ) * k)) * g z) μ :=
    hcont _ (continuous_const.mul hgc)
  have hsum : Integrable (fun z ↦ 2 / (n : ℝ) * lam ^ 2 * f z ^ 2 +
      (-2 * lam + 2 * ((n - 1 : ℝ) * k)) * g z) μ := hint1.add hint2
  have hmono := integral_mono hsum (hcont _ (continuous_rlap hg2)) hpt
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, hΔg] at hmono
  change 2 / (n : ℝ) * lam ^ 2 * A + (-2 * lam + 2 * ((n - 1 : ℝ) * k)) * B ≤ 0 at hmono
  rw [hBA] at hmono
  -- lam ≥ 0
  have hlam0 : 0 ≤ lam := by
    by_contra hneg
    push Not at hneg
    have : lam * A < 0 := mul_neg_of_neg_of_pos hneg hApos
    linarith
  -- lam ≠ 0
  have hlam : 0 < lam := by
    rcases hlam0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hB' : ∫ z, g z ∂μ = 0 := by rw [← h] at hBA; simpa using hBA
      have hz := eq_zero_of_integral_eq_zero_of_isRiemannianVolume hμ hgc hg0 hB'
      have hgr : ∀ z, rgrad (E := 𝔼 n) f z = 0 := fun z ↦ by
        have := hz z
        simp only [hg] at this
        exact inner_self_eq_zero.1 this
      obtain ⟨c, hc⟩ := eq_const_of_rgrad_eq_zero hmd hgr
      obtain ⟨x, y, hxy⟩ := hnc
      exact hxy (by rw [hc x, hc y])
  -- algebra
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : (n - 1 : ℝ) * (lam * (n * k - lam)) * A ≤ 0 := by
    have e : 2 / (n : ℝ) * lam ^ 2 * A + (-2 * lam + 2 * ((n - 1 : ℝ) * k)) * (lam * A) =
        (2 / n) * ((n - 1 : ℝ) * (lam * (n * k - lam)) * A) := by
      field_simp; ring
    rw [e] at hmono
    have h2n : 0 < 2 / (n : ℝ) := by positivity
    by_contra hcon; push Not at hcon
    nlinarith [mul_pos h2n hcon]
  have h2 : (n - 1 : ℝ) * (lam * (n * k - lam)) ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  have h3 : lam * (n * k - lam) ≤ 0 := by
    by_contra h; push Not at h
    have : 0 < (n - 1 : ℝ) := by linarith
    nlinarith
  by_contra h; push Not at h
  nlinarith

end Lichnerowicz

end RicciGeometry
