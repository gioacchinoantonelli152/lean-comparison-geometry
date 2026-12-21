module

public import RicciGeometry.Bochner.Lichnerowicz
public import RicciGeometry.Spectral.MinMaxBasic

/-!
# The `λ₁` part of Theorem 5.6 (conditional on solvability of the Poisson equation)

* `ClosedPoissonInput`: theorem-shaped hypothesis, solvability of `Δu = f` in `C^∞` for every
  smooth mean-zero `f` on a closed connected manifold with its Riemannian volume. It is used only
  as a hypothesis, so `lichnerowicz_lambda_one` is a conditional theorem.
* `poisson_rayleigh_bound`: if `Δu = f` with `u, f` smooth, `n ≥ 2`, `Ric ≥ (n-1)k`, `k > 0`,
  then `n k ∫ f² ≤ ∫ |∇f|²` (integrated Bochner for `u`, then Green).
* `exists_mean_zero_ne_zero`: a two-dimensional space of continuous functions contains a nonzero
  function of mean zero.
* `lichnerowicz_lambda_one`: `λ₁(-Δ) ≥ n k`, for the min–max value `minMaxEigenvalue n M μ 1`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Defs

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- Theorem-shaped input: on a closed connected Riemannian manifold, for the Riemannian
volume, every smooth function with mean zero is the Laplacian of a smooth function. Used only as a
hypothesis; it makes `lichnerowicz_lambda_one` a conditional statement. -/
def ClosedPoissonInput : Prop :=
  ∀ μ : Measure M, IsRiemannianVolume n M μ → ∀ f : M → ℝ, CMDiff ∞ f → ∫ z, f z ∂μ = 0 →
    ∃ u : M → ℝ, CMDiff ∞ u ∧ ∀ x, rlap (𝔼 n) u x = f x

end Defs

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- If `Δu = f` with `u, f` smooth on a closed manifold with `Ric ≥ (n-1)k`, `k > 0`, `n ≥ 2`,
then `n k ∫ f² ≤ ∫ |∇f|²`. -/
theorem poisson_rayleigh_bound (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {f u : M → ℝ} (hf : CMDiff ∞ f) (hu : CMDiff ∞ u) (hfu : ∀ x, rlap (𝔼 n) u x = f x) :
    (n : ℝ) * k * ∫ z, f z ^ 2 ∂μ ≤ ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hu2 : CMDiff 2 u := hu.of_le (by simp)
  have hu3 : CMDiff 3 u := hu.of_le (by simp)
  have hf1 : CMDiff 1 f := hf.of_le (by simp)
  have hcont : ∀ h : M → ℝ, Continuous h → Integrable h μ := fun h hc ↦
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  set g : M → ℝ := fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
    (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) u z) with hg
  have hg2 : CMDiff 2 g := contMDiff_inner_rgrad_self hu
  have hgc : Continuous g := hg2.continuous
  have hfc : Continuous f := hf.continuous
  have hfu' : rlap (𝔼 n) u = f := funext hfu
  have hgradf : ∀ z, rgrad (E := 𝔼 n) (rlap (𝔼 n) u) z = rgrad (E := 𝔼 n) f z := fun z ↦ by
    rw [hfu']
  have hcuf : Continuous fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z) :=
    PDE.continuous_inner_rgrad (E := 𝔼 n) hu hf
  have hcff : Continuous fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) :=
    PDE.continuous_inner_rgrad (E := 𝔼 n) hf hf
  set A := ∫ z, f z ^ 2 ∂μ with hA
  set B := ∫ z, g z ∂μ with hB
  set I := ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z) ∂μ with hI
  -- Green: I = -A
  have hIA : I = -A := by
    have h := integral_mul_rlap hμ hf1 hu2 (isCompact_univ) (K := univ)
      (fun z hz ↦ absurd (mem_univ z) hz)
    have e1 : (fun z ↦ f z * rlap (𝔼 n) u z) = fun z ↦ f z ^ 2 := by
      funext z; rw [hfu z]; ring
    rw [e1] at h
    have e2 : (∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) u z) ∂μ) = I := integral_congr_ae
          (Eventually.of_forall fun z ↦ real_inner_comm _ _)
    rw [e2] at h
    linarith
  -- integrated Bochner for u
  have hΔg : ∫ z, rlap (𝔼 n) g z ∂μ = 0 :=
    integral_rlap_eq_zero hμ hg2 (HasCompactSupport.of_compactSpace g)
  have hpt : ∀ z, 2 / (n : ℝ) * f z ^ 2 + 2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z) + 2 * ((n - 1 : ℝ) * k) * g z ≤
      rlap (𝔼 n) g z := by
    intro z
    have h := rlap_inner_rgrad_self_ge hn0 hRic (p := z) (hu3 z)
    rw [hgradf z, hfu z] at h
    have e : ‖rgrad (E := 𝔼 n) u z‖ ^ 2 = g z := by
      simp only [hg]; rw [real_inner_self_eq_norm_sq]
    rw [e] at h
    exact h
  have hint1 : Integrable (fun z ↦ 2 / (n : ℝ) * f z ^ 2) μ :=
    hcont _ (continuous_const.mul (hfc.pow 2))
  have hint2 : Integrable (fun z ↦ 2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z)) μ :=
    hcont _ (continuous_const.mul hcuf)
  have hint3 : Integrable (fun z ↦ 2 * ((n - 1 : ℝ) * k) * g z) μ :=
    hcont _ (continuous_const.mul hgc)
  have hmono := integral_mono ((hint1.add hint2).add hint3) (hcont _ (continuous_rlap hg2)) hpt
  have hs12 : Integrable (fun z ↦ 2 / (n : ℝ) * f z ^ 2 + 2 * @inner ℝ
      (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z)) μ :=
    hint1.add hint2
  simp only [Pi.add_apply] at hmono
  rw [integral_add hs12 hint3, integral_add hint1 hint2, integral_const_mul,
    integral_const_mul, integral_const_mul, hΔg] at hmono
  change 2 / (n : ℝ) * A + 2 * I + 2 * ((n - 1 : ℝ) * k) * B ≤ 0 at hmono
  rw [hIA] at hmono
  have hkB : (n : ℝ) * k * B ≤ A := by
    have e : (n : ℝ) / 2 * (2 / (n : ℝ) * A + 2 * -A + 2 * ((n - 1 : ℝ) * k) * B) =
        (n - 1 : ℝ) * ((n : ℝ) * k * B - A) := by
      field_simp; ring
    have h1 : (n - 1 : ℝ) * ((n : ℝ) * k * B - A) ≤ 0 := by
      rw [← e]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmono
    by_contra hcon; push Not at hcon
    have : 0 < (n - 1 : ℝ) * ((n : ℝ) * k * B - A) :=
      mul_pos (by linarith) (by linarith)
    linarith
  -- Cauchy–Schwarz step
  set c : ℝ := (n : ℝ) * k with hc
  have hcpos : 0 < c := by positivity
  have hpt2 : ∀ z, 2 * c * (-@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z)) ≤
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) +
        c ^ 2 * g z := by
    intro z
    have h := real_inner_self_nonneg
      (x := c • rgrad (E := 𝔼 n) u z + rgrad (E := 𝔼 n) f z)
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z)] at h
    simp only [hg]
    nlinarith [h]
  have hi1 : Integrable (fun z ↦ 2 * c * (-@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) u z) (rgrad (E := 𝔼 n) f z))) μ :=
    hcont _ (continuous_const.mul hcuf.neg)
  have hi2 : Integrable (fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
      (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z) + c ^ 2 * g z) μ :=
    hcont _ (hcff.add (continuous_const.mul hgc))
  have hm2 := integral_mono hi1 hi2 hpt2
  rw [integral_const_mul, integral_neg,
    integral_add (hcont _ hcff) (hcont (fun z ↦ c ^ 2 * g z) (continuous_const.mul hgc)),
    integral_const_mul] at hm2
  change 2 * c * -I ≤ _ + c ^ 2 * B at hm2
  rw [hIA] at hm2
  have : c * B ≤ A := hkB
  nlinarith [mul_le_mul_of_nonneg_left this hcpos.le]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- A two-dimensional space of continuous functions contains a nonzero function with zero mean. -/
theorem exists_mean_zero_ne_zero {μ : Measure M} [IsLocallyFiniteMeasure μ]
    (V : Submodule ℝ (M → ℝ)) (hV : Module.finrank ℝ V = 2)
    (hc : ∀ f ∈ V, Continuous f) : ∃ f ∈ V, f ≠ 0 ∧ ∫ z, f z ∂μ = 0 := by
  have hint : ∀ f ∈ V, Integrable f μ := fun f hf ↦
    (hc f hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by rw [hV]; omega)
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ z, (v : M → ℝ) z ∂μ
      map_add' := fun a b ↦ integral_add (hint _ a.2) (hint _ b.2)
      map_smul' := fun r a ↦ by simp [integral_const_mul] }
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range L)
  have h3 : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos h3
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker L)
  exact ⟨(v.1 : M → ℝ), v.1.2, fun h ↦ hv (Subtype.ext (Subtype.ext h)), v.2⟩

/-- **Theorem 5.6**, `λ₁(−Δ) ≥ nk`, min–max reading (conditional on `ClosedPoissonInput`). -/
theorem lichnerowicz_lambda_one [ConnectedSpace M] (hP : ClosedPoissonInput (n := n) (M := M))
    (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : (n : ℝ) * k ≤ minMaxEigenvalue n M μ 1 := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine le_minMaxEigenvalue_of_forall (by omega) hμ fun Λ V hV hsm hray ↦ ?_
  obtain ⟨f, hfV, hf0, hmean⟩ := exists_mean_zero_ne_zero (μ := μ) V hV
    (fun f hf ↦ (hsm f hf).continuous)
  obtain ⟨u, hu, hfu⟩ := hP μ hμ f (hsm f hfV) hmean
  have h1 := poisson_rayleigh_bound hn hk hRic hμ (hsm f hfV) hu hfu
  have h2 := hray f hfV
  have hpos := integral_sq_pos_of_ne_zero hμ (hsm f hfV).continuous hf0
  exact le_of_mul_le_mul_right (h1.trans h2) hpos

end Main

end RicciGeometry
