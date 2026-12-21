module

public import RicciGeometry.BV.CoareaPointwise
public import RicciGeometry.Measure.ChartComparison
public import IntermediateCurvature.Analysis.LipMeasurable

/-!
# Local gradient bound for Lipschitz functions, without completeness

`norm_rgrad_le_of_lipschitzOnWith`: if `f` is `K`-Lipschitz on a neighbourhood of `y`, then `‖∇f(y)‖ ≤ K`.
Proof: at a point of non-differentiability `∇f = 0`; otherwise the derivative of `f` along the chart line
`s ↦ φ⁻¹(φ y + s w)` is bounded using the sharp comparison `d ≤ (1 + η) ‖·‖_{g(y)}` of the chart at `y`
(`exists_nhds_sharp_tangent_comparison`), for every `η > 0`.  No completeness of `M` is used (unlike
`IntermediateCurvature.norm_rgrad_le_of_lipschitzWith`, which uses the exponential map).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **BV-0 (local gradient bound, no completeness).** If `f` is `K`-Lipschitz on a neighbourhood `U` of
`y`, then `‖∇f(y)‖ ≤ K`. -/
theorem norm_rgrad_le_of_lipschitzOnWith {K : ℝ≥0} {f : M → ℝ} {U : Set M} {y : M}
    (hU : U ∈ 𝓝 y) (hf : LipschitzOnWith K f U) : ‖rgrad (E := 𝔼 n) f y‖ ≤ K := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f y
  swap
  · rw [rgrad_eq_zero_of_not_mdifferentiableAt' hd, norm_zero]; exact K.coe_nonneg
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) y with hφ
  set G : (𝔼 n) → ℝ := f ∘ φ.symm with hG
  have hy : y ∈ φ.source := mem_extChartAt_source y
  have hy' : y ∈ (chartAt (𝔼 n) y).source := mem_chart_source (𝔼 n) y
  have hGd : DifferentiableAt ℝ G (φ y) := by
    have hsymm : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm (φ y) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) (n := 1) y).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds (φ.map_source hy))).mdifferentiableAt one_ne_zero
    have hf' : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f (φ.symm (φ y)) := by
      rwa [φ.left_inv hy]
    exact mdifferentiableAt_iff_differentiableAt.mp (hf'.comp _ hsymm)
  have key : ∀ w : 𝔼 n, |mvfderiv 𝓘(ℝ, 𝔼 n) f y w| ≤ K * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w := by
    intro w
    rw [mvfderiv_eq_fderiv_extChartAt hy' f w,
      tangentCoordChange_self (mem_extChartAt_source y)]
    set c : ℝ := K * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w with hc
    have hc0 : 0 ≤ c := mul_nonneg K.coe_nonneg (tnorm_nonneg y w)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η : ℝ := ε / (c + 1) with hη
    have hη0 : 0 < η := by positivity
    have hcη : c * (1 + η) ≤ c + ε := by
      have : c * η ≤ ε := by
        rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    obtain ⟨W, hW, -, hWc⟩ := exists_nhds_sharp_tangent_comparison (n := n) y hη0
    -- the chart line
    have hline : HasDerivAt (fun s : ℝ ↦ G (φ y + s • w))
        (fderiv ℝ G (φ y) w) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ φ y + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ y)
      have h2 : HasFDerivAt G (fderiv ℝ G (φ y)) (φ y + (0 : ℝ) • w) := by
        simpa using hGd.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have h1 : Tendsto (fun s : ℝ ↦ φ y + s • w) (𝓝 0) (𝓝 (φ y)) := by
      have hc : Continuous (fun s : ℝ ↦ φ y + s • w) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    have hcont : Tendsto (fun s : ℝ ↦ φ.symm (φ y + s • w)) (𝓝 0) (𝓝 y) := by
      have h2 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) y).tendsto
      rw [extChartAt_to_inv] at h2
      exact h2.comp h1
    have htar : ∀ᶠ s : ℝ in 𝓝 0, φ y + s • w ∈ φ.target := by
      exact h1.eventually ((isOpen_extChartAt_target y).mem_nhds (φ.map_source hy))
    have hbound := hline.le_of_lip' (C := c * (1 + η)) (mul_nonneg hc0 (by linarith)) ?_
    · rw [Real.norm_eq_abs] at hbound; linarith
    filter_upwards [htar, hcont.eventually (inter_mem hW hU)] with s hs hsW
    obtain ⟨hsW, hsU⟩ := hsW
    set z := φ.symm (φ y + s • w) with hz
    have hφz : φ z = φ y + s • w := φ.right_inv hs
    have h1 := (hWc z hsW y (mem_of_mem_nhds hW)).2
    have h2 := hf hsU (mem_of_mem_nhds hU)
    rw [hφz, add_sub_cancel_left, tnorm_smul] at h1
    have h3 : edist (f z) (f y) ≤ ENNReal.ofReal (K * ((1 + η) * (|s| * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w))) := by
      refine h2.trans ?_
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      gcongr
    rw [edist_dist, Real.dist_eq] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg K.coe_nonneg (mul_nonneg (by linarith) (mul_nonneg (abs_nonneg s) (tnorm_nonneg y w))))).mp h3
    have hGs : G (φ y + s • w) = f z := rfl
    have hG0 : G (φ y + (0 : ℝ) • w) = f y := by simp [hG, φ.left_inv hy]
    have hG0' : G (φ y) = f y := by simp [hG, φ.left_inv hy]
    simp only [Real.norm_eq_abs, zero_smul, add_zero, sub_zero, hGs, hG0']
    calc |f z - f y| ≤ K * ((1 + η) * (|s| * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w)) := h4
      _ = c * (1 + η) * |s| := by rw [hc]; ring
  exact norm_rgrad_le_of_forall K.coe_nonneg key

/-- **Global gradient bound, no completeness**: a `K`-Lipschitz function has `‖∇f‖ ≤ K` everywhere. -/
theorem norm_rgrad_le_of_lipschitzWith' {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f) (y : M) :
    ‖rgrad (E := 𝔼 n) f y‖ ≤ K :=
  norm_rgrad_le_of_lipschitzOnWith univ_mem (hf.lipschitzOnWith)

end RicciGeometry
