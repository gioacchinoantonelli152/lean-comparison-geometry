module

public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.Analysis.LipSmoothing3
public import IntermediateCurvature.PDE.Dirichlet3

/-!
# Green's identity for the distance function against a smooth test function

Auxiliary file for Theorem 12.12 (lecture notes p. 66).  For a smooth `φ` with compact
support on a complete connected Riemannian manifold,
`∫ ⟪∇d_q, ∇φ⟫ = -∫ d_q Δφ`, where `d_q = distFn q`.  The distance function is only Lipschitz, so
it is first multiplied by a smooth cutoff `χ ≡ 1` near `tsupport φ` (and truncated at a level above
`d_q` on `tsupport φ`, to make the product globally Lipschitz); Green's identity for Lipschitz test
functions (`integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz`) then applies.

* `integral_inner_rgrad_distFn_eq_neg`: the identity above.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section CGBL

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Green's identity for `d_q`**: `∫ ⟪∇d_q, ∇φ⟫ = -∫ d_q Δφ` for `φ` smooth with compact
support. -/
theorem integral_inner_rgrad_distFn_eq_neg (hμ : IsRiemannianVolume n M μ) (q : M) {φ : M → ℝ}
    (hφ : CMDiff ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) φ y⟫ ∂μ =
      -∫ y, distFn q y * rlap (𝔼 n) φ y ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨R, hR⟩ := hφc.isCompact.bddAbove_image (continuous_distFn q).continuousOn
  set B : ℝ := max R 0 + 1 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ y ∈ tsupport φ, distFn q y < B := fun y hy ↦
    lt_of_le_of_lt ((hR ⟨y, hy, rfl⟩).trans (le_max_left _ _)) (by rw [hBdef]; linarith)
  obtain ⟨χ, hχ, hχc, -, hχeq⟩ := exists_global_eq_near (n := n) (V := (univ : Set M))
    (K := tsupport φ) isOpen_univ hφc.isCompact (subset_univ _) (F := fun _ ↦ (1 : ℝ))
    contMDiffOn_const
  obtain ⟨Kχ, hKχ⟩ := exists_lipschitzWith_of_contMDiff hχ hχc
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  set g : M → ℝ := fun y ↦ min (distFn q y) B with hgdef
  have hg : LipschitzWith 1 g :=
    (lipschitzWith_distFn q).min_const B
  have hgb : ∀ y, |g y| ≤ (⟨B, hB0⟩ : ℝ≥0) := fun y ↦ by
    rw [abs_of_nonneg (le_min (distFn_nonneg q y) hB0)]
    exact min_le_right _ _
  have hχb : ∀ y, |χ y| ≤ (C.toNNReal : ℝ≥0) := fun y ↦ by
    have := hC y
    rw [Real.norm_eq_abs] at this
    exact this.trans (Real.le_coe_toNNReal C)
  have hψL := lipschitzWith_mul_of_abs_le hKχ hg hχb hgb
  have hψc : HasCompactSupport (fun y ↦ χ y * g y) := hχc.mul_right
  have hG := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hψL hψc isOpen_univ
    (subset_univ _) (hφ.contMDiffOn (s := univ))
  have hloc : ∀ y ∈ tsupport φ, (fun z ↦ χ z * g z) =ᶠ[𝓝 y] distFn q := by
    intro y hy
    have h1 := hχeq y hy
    have h2 : ∀ᶠ z in 𝓝 y, distFn q z < B :=
      Filter.Tendsto.eventually (continuous_distFn q).continuousAt (eventually_lt_nhds (hB y hy))
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [hgdef, hz1, one_mul, min_eq_left hz2.le]
  have hX : ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) φ y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ χ z * g z) y, rgrad (E := 𝔼 n) φ y⟫ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [rgrad_congr_of_eventuallyEq (hloc y hy)]
    · simp only [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]
  have hY : ∫ y, (fun z ↦ χ z * g z) y * rlap (𝔼 n) φ y ∂μ =
      ∫ y, distFn q y * rlap (𝔼 n) φ y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [(hloc y hy).self_of_nhds]
    · simp only [PDE.rlap_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [hX, hG]
  exact congrArg Neg.neg hY

end CGBL

end RicciGeometry
