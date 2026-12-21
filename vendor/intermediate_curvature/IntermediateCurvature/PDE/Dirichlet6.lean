module

public import IntermediateCurvature.PDE.Dirichlet5

/-!
# The Dirichlet problem given a Poincaré inequality

* `IsDirichletSeq.isH10Limit_glueFn`: `u - h ∈ H¹₀(U)` for the glued representative `u`, with the
  same approximating test functions `φ_k` (Fatou along the fast Cauchy sequence).
* **`exists_dirichlet_solution`**: given a Poincaré inequality on `U` (`closure U` compact), there
  is `u` smooth and harmonic on `U` with `u - h ∈ H¹₀(U)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {U : Set M} {h : M → ℝ} {C : ℝ} {φ : ℕ → M → ℝ} {ũ : M → (𝔼 n) → ℝ}

theorem tendsto_of_le_mul_quarter_pow {a : ℝ} {I : ℕ → ℝ} (h0 : ∀ k, 0 ≤ I k)
    (h : ∀ k, I k ≤ a * (1 / 4 : ℝ) ^ k) : Tendsto I atTop (𝓝 0) := by
  have hq : Tendsto (fun k : ℕ ↦ a * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq h0 h

/-- **`u - h ∈ H¹₀(U)`.** -/
theorem IsDirichletSeq.isH10Limit_glueFn [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h)
    (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) (hR : IsChartRep U (h + limFn φ) ũ) :
    IsH10Limit (n := n) μ U (glueFn ũ - h) := by
  -- values
  have hval := fatou_fast (μ := μ.restrict U) (g := fun k l x ↦ (φ k x - φ l x) ^ 2)
    (G := fun k x ↦ (φ k x - (glueFn ũ - h) x) ^ 2) (a := C)
    (fun _ _ _ ↦ sq_nonneg _)
    (fun k l ↦ (integrable_sq_sub_of_isTestFnOn hμ (hD.1 k) (hD.1 l)).restrict)
    (fun N k l hk hl ↦ (setIntegral_le_integral
      (integrable_sq_sub_of_isTestFnOn hμ (hD.1 k) (hD.1 l))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans (hD.2.1 N k l hk hl))
    (fun k ↦ by
      have hae := (hD.l2 hμ hC).1
      rw [ae_restrict_iff' hU.measurableSet]
      filter_upwards [hae, ae_glueFn hμ hR hU] with x hx hg hxU
      have e : (glueFn ũ - h) x = limFn φ x := by
        rw [Pi.sub_apply, hg hxU, Pi.add_apply]; ring
      rw [e]
      exact (tendsto_const_nhds.sub hx).pow 2)
  -- gradients
  have hgrad := fatou_fast (μ := μ.restrict U)
    (g := fun k l x ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (φ l) x‖ ^ 2)
    (G := fun k x ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (glueFn ũ - h) x‖ ^ 2)
    (a := 1) (fun _ _ _ ↦ sq_nonneg _)
    (fun k l ↦ by
      have hi : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2) μ :=
        integrable_norm_rgrad_sq_of_isTestFnOn hμ ((hD.1 k).1.sub (hD.1 l).1)
          ((hD.1 k).2.1.sub (hD.1 l).2.1)
      refine (hi.congr (Eventually.of_forall fun x ↦ ?_)).restrict
      simp only
      rw [rgrad_sub ((hD.1 k).mdifferentiableAt x) ((hD.1 l).mdifferentiableAt x)])
    (fun N k l hk hl ↦ by
      have hi : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2) μ :=
        integrable_norm_rgrad_sq_of_isTestFnOn hμ ((hD.1 k).1.sub (hD.1 l).1)
          ((hD.1 k).2.1.sub (hD.1 l).2.1)
      have e : ∀ x, ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (φ l) x‖ ^ 2 =
          ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 := fun x ↦ by
        rw [rgrad_sub ((hD.1 k).mdifferentiableAt x) ((hD.1 l).mdifferentiableAt x)]
      simp_rw [e]
      rw [one_mul]
      exact (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
        (hD.2.2.1 N k l hk hl))
    (fun k ↦ by
      rw [ae_restrict_iff' hU.measurableSet]
      filter_upwards [hD.ae_tendsto_norm_rgrad hμ hU hh hC hR] with x hx hxU
      exact hx hxU k)
  refine ⟨φ, hD.1, fun k ↦ (hval k).1, fun k ↦ (hgrad k).1, ?_, ?_⟩
  · exact tendsto_of_le_mul_quarter_pow (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun k ↦ (hval k).2
  · exact tendsto_of_le_mul_quarter_pow (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun k ↦ (hgrad k).2

/-- **The Dirichlet problem, given a Poincaré inequality.** On a σ-compact Riemannian manifold
with Riemannian volume `μ`, let `U` be open with compact closure and satisfy a Poincaré
inequality. For every smooth `h` there is `u`, smooth and harmonic on `U`, with
`u - h ∈ H¹₀(U)`. -/
theorem exists_dirichlet_solution [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hC : 0 ≤ C)
    (hP : DirichletPoincare (n := n) μ U C) (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) :
    ∃ u : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U ∧ (∀ x ∈ U, rlap (𝔼 n) u x = 0) ∧
      IsH10Limit (n := n) μ U (u - h) := by
  obtain ⟨φ, hD⟩ := exists_isDirichletSeq hμ hU hUc hP hC hh
  choose ũ hũ using fun x₀ ↦ hD.exists_smooth_chart hμ hU hh hC x₀
  have hR : IsChartRep U (h + limFn φ) ũ := fun x₀ ↦ hũ x₀
  exact ⟨glueFn ũ, contMDiffOn_glueFn hμ hR hU,
    rlap_eq_zero_of_weak hμ hU (contMDiffOn_glueFn hμ hR hU) (ae_glueFn hμ hR hU)
      fun f hf ↦ hD.integral_mul_rlap_eq_zero hμ hC hh hf,
    hD.isH10Limit_glueFn hμ hU hh hC hR⟩

end IntermediateCurvature.PDE
