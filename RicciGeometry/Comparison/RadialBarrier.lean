module

public import RicciGeometry.Comparison.HessianComparisonUpper
public import RicciGeometry.Curvature.Sectional
public import IntermediateCurvature.Analysis.LaplacianComparison

/-!
# The local-radius Hessian bound for `K ≥ 0` (engine of Lemma 13.4 and Remark 13.5)

Lecture notes, Lecture 13 (soul theorem).
For a point `x = exp_q(t₀ θ)` at which `D exp_q` is injective and `t₀ θ ∈ seg(q)` (no cut-point
condition at `x`), a smooth local inverse `V` of `exp_q` near `x` gives the local radius
`ρ = ‖V ·‖_q`, which is `C^∞` near `x`, has `∇ρ(x) = γ′(t₀)` and, when `sect ≥ 0`,

  `⟨∇²ρ(x) z, z⟩ ≤ (|z|² − ⟨∇ρ(x), z⟩²) / t₀`.

* `hessian_reduction_localRadius` — reduction of `⟨∇²ρ z, z⟩` and of `|z|² − ⟨∇ρ, z⟩²` to the Jacobi
  Gram entry `G = |J_b|²` (a copy of the second half of `hessian_reduction` with `localRadius q V`
  in place of `distFn p`);
* **`exists_localRadius_hessian_le`** — the `k = 0` Riccati bound (`cs₀/sn₀ = 1/t`).

The hypothesis `0 ≤ sect` is stated unfolded.
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Reduction to Jacobi fields for the local radius.** Let `V` be a local inverse of `exp_q` near
`x = exp_q(t₀ θ)`, with `D exp_q(t₀ θ)` injective and `θ^⊥` having an orthonormal frame `w` with
positive Jacobi Gram determinant at `t₀`. Then `∇ρ(x) = γ′(t₀)` (`ρ = ‖V ·‖_q`) and every
`z ∈ T_xM` has a `b ⊥ θ` with `⟨∇²ρ(x) z, z⟩ = ½ G′(t₀)` and `|z|² − ⟨∇ρ(x), z⟩² = G(t₀)`,
`G = |J_b|²`. -/
theorem hessian_reduction_localRadius [CompleteSpace M] {q : M} {θ : 𝔼 (m + 1)} {t₀ : ℝ}
    {V : M → 𝔼 (m + 1)} (hLI : LocalExpInverse q θ t₀ V) {w : Fin m → 𝔼 (m + 1)}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ (w i) = 0)
    (hdet₀ : 0 < (jacobiGram (E := 𝔼 (m + 1)) q θ w t₀).det)
    (hinj₀ : Injective (dExp q (t₀ • θ : 𝔼 (m + 1)))) :
    rgrad (E := 𝔼 (m + 1)) (localRadius q V) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) =
        radialVel (E := 𝔼 (m + 1)) q θ t₀ ∧
      ∀ z : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))),
        ∃ b : 𝔼 (m + 1),
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ b = 0 ∧
        ⟪rhess (𝔼 (m + 1)) (localRadius q V)
            (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) z, z⟫ =
          1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) q θ b b) t₀ ∧
        ‖z‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (localRadius q V)
            (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))), z⟫ ^ 2 =
          jacobiGramEntry (E := 𝔼 (m + 1)) q θ b b t₀ := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have ht₀ : 0 < t₀ := hLI.pos
  have hθ := hLI.unit
  have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ θ = 1 := by
    have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ _ θ
    rw [hθ, one_pow] at h1
    exact h1
  set x := expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)) with hx
  have hgrad : rgrad (E := 𝔼 (m + 1)) (localRadius q V) x = radialVel (E := 𝔼 (m + 1)) q θ t₀ :=
    hLI.rgrad_eq hdim hwθ hdet₀
  refine ⟨hgrad, fun z ↦ ?_⟩
  have hhess : ∀ a c : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
      ⟪rhess (𝔼 (m + 1)) (localRadius q V) x a, c⟫ =
        chartHess (E := 𝔼 (m + 1)) (localRadius q V) x a c :=
    fun a c ↦ inner_rhess_eq_chart hLI.contMDiffAt_two a c
  set L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) := dExp q (t₀ • θ : 𝔼 (m + 1)) with hL
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (𝔼 (m + 1)) →ₗ[ℝ] (𝔼 (m + 1))))).mp hinj₀
  obtain ⟨u, hu⟩ := hsurj z
  set c : ℝ := @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ u with hc
  set b : 𝔼 (m + 1) := t₀⁻¹ • (u - c • θ) with hb
  have hθb : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ b = 0 := by
    rw [inner_eq_chartMetric_self, hb]
    simp only [map_smul, map_sub, smul_eq_mul]
    rw [← inner_eq_chartMetric_self, ← inner_eq_chartMetric_self, hθ', ← hc]
    ring
  refine ⟨b, hθb, ?_⟩
  set J : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x := jacobiVec (E := 𝔼 (m + 1)) q θ b t₀ with hJ
  set P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x := radialVel (E := 𝔼 (m + 1)) q θ t₀ with hP
  have hz : z = J + c • P := by
    have h1 : L (t₀ • b) + c • L θ = L u := by
      rw [hb, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul, map_sub, map_smul]
      abel
    rw [← hu]
    exact h1.symm
  have hPP : ⟪P, P⟫ = 1 := hLI.inner_radialVel_self
  have hPJ : ⟪P, J⟫ = 0 := hLI.inner_radialVel_jacobiVec hθb
  have hJP : ⟪J, P⟫ = 0 := (real_inner_comm P J).trans hPJ
  have hHJJ : chartHess (E := 𝔼 (m + 1)) (localRadius q V) x J J =
      1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) q θ b b) t₀ :=
    hLI.chartHess_jacobi hdim hwθ hdet₀ b hθb
  have hHJP : chartHess (E := 𝔼 (m + 1)) (localRadius q V) x J P = 0 :=
    chartHess_jacobiVec_radialVel hLI hdim hwθ hdet₀ b hθb
  have hHPJ : chartHess (E := 𝔼 (m + 1)) (localRadius q V) x P J = 0 :=
    (chartHess_symm hLI.contMDiffAt_two P J).trans hHJP
  have hHPP : chartHess (E := 𝔼 (m + 1)) (localRadius q V) x P P = 0 := hLI.chartHess_radial
  refine ⟨?_, ?_⟩
  · rw [hz]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    simp only [hhess, hHJJ, hHJP, hHPJ, hHPP]
    ring
  · have hJJ : ⟪J, J⟫ = jacobiGramEntry (E := 𝔼 (m + 1)) q θ b b t₀ := rfl
    rw [← real_inner_self_eq_norm_sq, hgrad, hz]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hPJ, hJP, hPP]
    rw [hJJ]
    ring

/-- **The `K ≥ 0` Hessian bound for the local radius** (Riccati with `k = 0`). Assume `sect ≥ 0`,
`θ` is a unit vector, `t₀ > 0`, `t₀ θ ∈ seg(q)` and `D exp_q(t₀ θ)` is injective (the point
`x = exp_q(t₀ θ)` need not lie in the interior of the segment domain). Then there is a local inverse
`V` of `exp_q` near `x` (`LocalExpInverse q θ t₀ V`, `exp_q (V y) = y` near `x`) whose local radius
`ρ = ‖V ·‖_q` satisfies `∇ρ(x) = γ′(t₀)` and, for every `z ∈ T_xM`,
`⟨∇²ρ(x) z, z⟩ ≤ (|z|² − ⟨∇ρ(x), z⟩²) / t₀`. -/
theorem exists_localRadius_hessian_le [CompleteSpace M]
    (hK : ∀ (y : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y), 0 ≤ sect y v w)
    {q : M} {θ : 𝔼 (m + 1)} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ = 1) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hseg : (t₀ • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) q)
    (hinj : Injective (dExp q (t₀ • θ : 𝔼 (m + 1)))) :
    ∃ V : M → 𝔼 (m + 1), LocalExpInverse q θ t₀ V ∧
      (∀ᶠ y in 𝓝 (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))),
        expMap (E := 𝔼 (m + 1)) q (V y) = y) ∧
      rgrad (E := 𝔼 (m + 1)) (localRadius q V)
          (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) =
        radialVel (E := 𝔼 (m + 1)) q θ t₀ ∧
      ∀ z : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))),
        ⟪rhess (𝔼 (m + 1)) (localRadius q V)
            (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) z, z⟫ ≤
          (‖z‖ ^ 2 - @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
              (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _
            (radialVel (E := 𝔼 (m + 1)) q θ t₀) z ^ 2) / t₀ := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨V, hVs, hVx, hVr, hVl⟩ := exists_expMap_localInverse hinj
  have hLI : LocalExpInverse q θ t₀ V := ⟨hθ, ht₀, hVs, hVx, hVl⟩
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame q hθ
  have hdet₀ : 0 < (jacobiGram (E := 𝔼 (m + 1)) q θ w t₀).det :=
    det_jacobiGram_pos_of_injective hw ht₀.ne' hinj
  have hinj' : ∀ τ ∈ Ioc 0 t₀, Injective (dExp q (τ • θ : 𝔼 (m + 1))) := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with h | h
    · exact injective_dExp_of_segDom hdim hθ hseg ⟨hτ.1, h⟩
    · rw [h]; exact hinj
  have hperp : ∀ τ ∈ Ioc 0 t₀, ∀ a : 𝔼 (m + 1),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ a = 0 →
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
            (expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)))) _
          (radialVel (E := 𝔼 (m + 1)) q θ τ) (jacobiVec (E := 𝔼 (m + 1)) q θ a τ) = 0 := by
    intro τ hτ a ha
    obtain ⟨V', hV's, hV'x, -, hV'l⟩ := exists_expMap_localInverse (hinj' τ hτ)
    exact (⟨hθ, hτ.1, hV's, hV'x, hV'l⟩ : LocalExpInverse q θ τ V').inner_radialVel_jacobiVec ha
  obtain ⟨hgrad, hred⟩ := hessian_reduction_localRadius hLI hwθ hdet₀ hinj
  refine ⟨V, hLI, hVr, hgrad, fun z ↦ ?_⟩
  obtain ⟨b, hθb, hq, hn⟩ := hred z
  have hR := jacobi_riccati_le (k := 0) hθ ht₀ (Or.inl le_rfl) hinj'
    (fun τ hτ a ha ↦ inner_curvVec_ge_of_sect_ge (hperp τ hτ a ha) (fun X _ _ ↦ hK _ _ _)) hθb
  rw [sn_zero_curv, cs_zero_curv] at hR
  have hR' : 1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) q θ b b) t₀ ≤
      t₀⁻¹ * jacobiGramEntry (E := 𝔼 (m + 1)) q θ b b t₀ := by
    simpa [one_div] using hR
  rw [hq]
  refine hR'.trans_eq ?_
  rw [div_eq_inv_mul]
  congr 1
  rw [← hn, hgrad]

end RicciGeometry
