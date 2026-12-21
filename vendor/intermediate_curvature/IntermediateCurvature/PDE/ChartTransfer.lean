module

public import IntermediateCurvature.Analysis.Jacobi
public import IntermediateCurvature.Analysis.Gradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Chart coefficients of the Laplace–Beltrami operator

In the preferred chart `φ = extChartAt x₀` of a Riemannian manifold modelled on `𝔼 n`, at a
coordinate point `y` of the chart target:

* `chartMetricOp x₀ y : 𝔼 n →L 𝔼 n` is the metric as an operator, `⟪S u, w⟫ = g_y(u, w)`
  (`inner_chartMetricOp`);
* `chartQ x₀ y := S⁻¹` is the inverse metric (`g^{ij}`), `chartA x₀ y := √det g · g^{ij}` is the
  coefficient field of the Laplace–Beltrami operator in divergence form.

Main results:
* smoothness on the chart target (`contDiffOn_chartQ`, `contDiffOn_chartA`), symmetry
  (`inner_chartQ_comm`, `inner_chartA_comm`), positivity, and uniform ellipticity on compact
  subsets of the target (`exists_elliptic_chartA`);
* **`rgrad_eq_chartFrame`**: `∇f(z) = Dφ⁻¹(y) (Q(y) ∇(f ∘ φ⁻¹)(y))` for `z = φ⁻¹ y`;
* **`inner_rgrad_eq_chart`**: `⟪∇f, ∇ψ⟫_g(z) = ⟪Q(y) ∇(f∘φ⁻¹)(y), ∇(ψ∘φ⁻¹)(y)⟫`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### A uniform ellipticity lemma -/

/-- A continuous family of operators that is positive definite at every point of a compact set
is uniformly elliptic there. -/
theorem exists_elliptic_of_continuousOn {n : ℕ} {K : Set (𝔼 n)} (hK : IsCompact K)
    {B : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} (hB : ContinuousOn B K)
    (hpos : ∀ y ∈ K, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪B y ξ, ξ⟫) :
    ∃ c > 0, ∀ y ∈ K, ∀ ξ : 𝔼 n, c * ‖ξ‖ ^ 2 ≤ ⟪B y ξ, ξ⟫ := by
  set S : Set ((𝔼 n) × (𝔼 n)) := K ×ˢ Metric.sphere (0 : 𝔼 n) 1 with hS
  have hSc : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hF : ContinuousOn (fun p : (𝔼 n) × (𝔼 n) ↦ ⟪B p.1 p.2, p.2⟫) S := by
    have h1 : ContinuousOn (fun p : (𝔼 n) × (𝔼 n) ↦ B p.1) S :=
      hB.comp continuousOn_fst (fun p hp ↦ hp.1)
    exact (h1.clm_apply continuousOn_snd).inner continuousOn_snd
  -- reduction to unit vectors
  have hscale : ∀ y ξ, ξ ≠ 0 → ⟪B y ξ, ξ⟫ = ‖ξ‖ ^ 2 * ⟪B y (‖ξ‖⁻¹ • ξ), ‖ξ‖⁻¹ • ξ⟫ := by
    intro y ξ hξ
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp
  have hunit : ∀ ξ : 𝔼 n, ξ ≠ 0 → ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : 𝔼 n) 1 := by
    intro ξ hξ
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hne hF
    have hp0 : p.2 ≠ 0 := by
      intro h; have := hp.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this; simp at this
    refine ⟨⟪B p.1 p.2, p.2⟫, hpos p.1 hp.1 p.2 hp0, fun y hy ξ ↦ ?_⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · rw [hscale y ξ hξ]
      have h2 : ⟪B p.1 p.2, p.2⟫ ≤ ⟪B y (‖ξ‖⁻¹ • ξ), ‖ξ‖⁻¹ • ξ⟫ :=
        hmin (show (y, ‖ξ‖⁻¹ • ξ) ∈ S from ⟨hy, hunit ξ hξ⟩)
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖ξ‖)
      linarith
  · refine ⟨1, one_pos, fun y hy ξ ↦ ?_⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · exact absurd ⟨(y, ‖ξ‖⁻¹ • ξ), hy, hunit ξ hξ⟩ hne

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### The metric operator and its inverse -/

/-- The metric in the chart at `x₀`, at the coordinate point `y`, as an operator:
`S u = Σ_i g_y(eᵢ, u) eᵢ`, so that `⟪S u, w⟫ = g_y(u, w)`. -/
def chartMetricOp (x₀ : M) (y : 𝔼 n) : (𝔼 n) →L[ℝ] (𝔼 n) :=
  ∑ i, (chartMetric (E := 𝔼 n) x₀ y (stdVec i)).smulRight (stdVec i)

/-- The inverse metric `g^{ij}` in the chart at `x₀`. -/
def chartQ (x₀ : M) (y : 𝔼 n) : (𝔼 n) →L[ℝ] (𝔼 n) :=
  (chartMetricOp x₀ y).inverse

theorem chartMetricOp_apply (x₀ : M) (y u : 𝔼 n) :
    chartMetricOp x₀ y u = ∑ i, chartMetric (E := 𝔼 n) x₀ y (stdVec i) u • stdVec i := by
  simp [chartMetricOp]

theorem eq_sum_stdVec (w : 𝔼 n) : w = ∑ i, w i • stdVec i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
  simp [stdVec]

/-- `⟪S u, w⟫ = g(u, w)`. -/
theorem inner_chartMetricOp (x₀ : M) (y u w : 𝔼 n) :
    ⟪chartMetricOp x₀ y u, w⟫ = chartMetric (E := 𝔼 n) x₀ y u w := by
  rw [chartMetricOp_apply, sum_inner]
  conv_rhs => rw [eq_sum_stdVec w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, map_smul, chartMetric_symm x₀ y (stdVec i) u, stdVec,
    EuclideanSpace.inner_single_left]
  simp [smul_eq_mul, mul_comm]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The coefficient field `√det g · g^{ij}` of the Laplace–Beltrami operator in divergence form,
in the chart at `x₀`. -/
def chartA (x₀ : M) (y : 𝔼 n) : (𝔼 n) →L[ℝ] (𝔼 n) :=
  √(chartGram x₀ y).det • chartQ x₀ y

theorem chartMetricOp_isInvertible {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : (chartMetricOp x₀ y).IsInvertible := by
  have hinj : Function.Injective (chartMetricOp x₀ y : (𝔼 n) →ₗ[ℝ] (𝔼 n)) := by
    intro u u' h
    by_contra hne
    have hpos := chartMetric_self_pos (E := 𝔼 n) hy (sub_ne_zero.mpr hne)
    have h0 : chartMetricOp x₀ y (u - u') = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    rw [← inner_chartMetricOp, h0, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  let L : (𝔼 n) ≃ₗ[ℝ] (𝔼 n) :=
    LinearEquiv.ofBijective (chartMetricOp x₀ y : (𝔼 n) →ₗ[ℝ] (𝔼 n)) ⟨hinj, hsurj⟩
  exact ⟨L.toContinuousLinearEquiv, by ext u; rfl⟩

theorem chartMetricOp_chartQ {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (v : 𝔼 n) : chartMetricOp x₀ y (chartQ x₀ y v) = v :=
  (chartMetricOp_isInvertible hy).self_apply_inverse v

theorem chartQ_chartMetricOp {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (v : 𝔼 n) : chartQ x₀ y (chartMetricOp x₀ y v) = v :=
  (chartMetricOp_isInvertible hy).inverse_apply_self v

/-- `⟪Q a, b⟫ = g(Q a, Q b)`. -/
theorem inner_chartQ_eq {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (a b : 𝔼 n) : ⟪chartQ x₀ y a, b⟫ = chartMetric (E := 𝔼 n) x₀ y (chartQ x₀ y b) (chartQ x₀ y a) := by
  conv_lhs => rw [← chartMetricOp_chartQ hy b, real_inner_comm, inner_chartMetricOp]

theorem inner_chartQ_comm {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (a b : 𝔼 n) : ⟪chartQ x₀ y a, b⟫ = ⟪a, chartQ x₀ y b⟫ := by
  rw [inner_chartQ_eq hy, real_inner_comm, inner_chartQ_eq hy, chartMetric_symm]

theorem inner_chartQ_self_pos {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {ξ : 𝔼 n} (hξ : ξ ≠ 0) : 0 < ⟪chartQ x₀ y ξ, ξ⟫ := by
  rw [inner_chartQ_eq hy]
  refine chartMetric_self_pos (E := 𝔼 n) hy fun h ↦ hξ ?_
  rw [← chartMetricOp_chartQ hy ξ, h, map_zero]

theorem inner_chartA_comm {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (a b : 𝔼 n) : ⟪chartA x₀ y a, b⟫ = ⟪a, chartA x₀ y b⟫ := by
  simp only [chartA, FunLike.coe_smul, Pi.smul_apply, inner_smul_left, inner_smul_right,
    conj_trivial, inner_chartQ_comm hy]

theorem inner_chartA_self_pos {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {ξ : 𝔼 n} (hξ : ξ ≠ 0) : 0 < ⟪chartA x₀ y ξ, ξ⟫ := by
  simp only [chartA, FunLike.coe_smul, Pi.smul_apply, inner_smul_left, conj_trivial]
  exact mul_pos (Real.sqrt_pos.mpr (det_chartGram_pos hy)) (inner_chartQ_self_pos hy hξ)

/-! ### Smoothness -/

theorem contDiffOn_chartMetricOp (x₀ : M) :
    ContDiffOn ℝ ∞ (chartMetricOp x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  have h : ∀ i, ContDiffOn ℝ ∞
      (fun y ↦ (chartMetric (E := 𝔼 n) x₀ y (stdVec i)).smulRight (stdVec i))
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun i ↦
    ((contDiffOn_chartMetric (E := 𝔼 n) x₀).clm_apply contDiffOn_const).smulRight
      contDiffOn_const
  have := ContDiffOn.sum (s := Finset.univ) fun i _ ↦ h i
  convert this using 1
  funext y
  simp [chartMetricOp]

theorem contDiffOn_chartQ (x₀ : M) :
    ContDiffOn ℝ ∞ (chartQ x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  intro y hy
  have hS := (contDiffOn_chartMetricOp x₀).contDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy)
  exact ((chartMetricOp_isInvertible hy).contDiffAt_map_inverse.comp y hS).contDiffWithinAt

theorem contDiffOn_chartA (x₀ : M) :
    ContDiffOn ℝ ∞ (chartA x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  fun y hy ↦ ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).smul
    (contDiffOn_chartQ x₀)) y hy

/-- Uniform ellipticity of `A = √det g · g^{ij}` on compact subsets of the chart target. -/
theorem exists_elliptic_chartA (x₀ : M) {K : Set (𝔼 n)} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ c > 0, ∀ y ∈ K, ∀ ξ : 𝔼 n, c * ‖ξ‖ ^ 2 ≤ ⟪chartA x₀ y ξ, ξ⟫ :=
  exists_elliptic_of_continuousOn hK ((contDiffOn_chartA x₀).continuousOn.mono hKT)
    fun y hy _ hξ ↦ inner_chartA_self_pos (hKT hy) hξ

/-- Uniform ellipticity of `Q = g^{ij}` on compact subsets of the chart target. -/
theorem exists_elliptic_chartQ (x₀ : M) {K : Set (𝔼 n)} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ c > 0, ∀ y ∈ K, ∀ ξ : 𝔼 n, c * ‖ξ‖ ^ 2 ≤ ⟪chartQ x₀ y ξ, ξ⟫ :=
  exists_elliptic_of_continuousOn hK ((contDiffOn_chartQ x₀).continuousOn.mono hKT)
    fun y hy _ hξ ↦ inner_chartQ_self_pos (hKT hy) hξ

/-! ### Gradients in the chart -/

set_option backward.isDefEq.respectTransparency false in
/-- Chain rule in the chart: `D(f ∘ φ⁻¹)(y) b = df_z(P b)` with `P = Dφ⁻¹(y)`. -/
theorem fderiv_comp_extChartAt_symm_apply {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {f : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (b : 𝔼 n) :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y b =
      mvfderiv 𝓘(ℝ, 𝔼 n) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
        (chartFrame (E := 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) b) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) hy
    rwa [show range (𝓘(ℝ, 𝔼 n)) = univ by simp, mdifferentiableWithinAt_univ] at h
  have h1 := mvfderiv_comp_apply y hf hφ b
  rw [mvfderiv_eq_fderiv] at h1
  rw [← mfderiv_extChartAt_symm_eq_chartFrame hy]
  exact h1

/-- The Riemannian gradient in the chart: `∇f(z) = P (Q ∇(f ∘ φ⁻¹)(y))`, `z = φ⁻¹ y`. -/
theorem rgrad_eq_chartFrame {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {f : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :
    rgrad (E := 𝔼 n) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      chartFrame (E := 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
        (chartQ x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y)) := by
  set z := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y with hz
  have hzs : z ∈ (chartAt (𝔼 n) x₀).source := symm_mem_chart_source (E := 𝔼 n) hy
  have hsurj : Function.Surjective (chartFrame (E := 𝔼 n) x₀ z) :=
    (LinearMap.injective_iff_surjective (f := (chartFrame (E := 𝔼 n) x₀ z : (𝔼 n) →ₗ[ℝ] (𝔼 n)))).mp
      (chartFrame_injective (E := 𝔼 n) hzs)
  symm
  refine eq_rgrad_iff.mpr fun v ↦ ?_
  obtain ⟨b, rfl⟩ := hsurj v
  rw [← fderiv_comp_extChartAt_symm_apply hy hf b]
  change chartMetric (E := 𝔼 n) x₀ y
    (chartQ x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y)) b = _
  rw [← inner_chartMetricOp, chartMetricOp_chartQ hy, gradient, InnerProductSpace.toDual_symm_apply]

/-- `⟪∇f, ∇ψ⟫_g(z) = ⟪Q(y) ∇(f∘φ⁻¹)(y), ∇(ψ∘φ⁻¹)(y)⟫`, `z = φ⁻¹ y`. -/
theorem inner_rgrad_eq_chart {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {f ψ : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (hψ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :
    ⟪rgrad (E := 𝔼 n) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y),
        rgrad (E := 𝔼 n) ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)⟫ =
      ⟪chartQ x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y),
        gradient (ψ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y⟫ := by
  rw [rgrad_eq_chartFrame hy hf, rgrad_eq_chartFrame hy hψ]
  change chartMetric (E := 𝔼 n) x₀ y _ _ = _
  rw [inner_chartQ_eq hy, chartMetric_symm]

end IntermediateCurvature.PDE
