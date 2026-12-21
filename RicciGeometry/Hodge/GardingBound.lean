module

public import RicciGeometry.Hodge.Garding
public import RicciGeometry.Hodge.GardingAlg
public import RicciGeometry.Hodge.GardingCurv

/-!
# Gårding inequality for forms on closed manifolds

`M` closed, modelled on `𝔼 n`.

* `exists_weitz_bound_of_compact`: `∃ K ≥ 0, ∀ x (a : FormAt p x), |⟨R_p a, a⟩| ≤ K ⟨a, a⟩`
  (uniform curvature bound on a compact manifold, `GardingCurv`, and Petersen–Wink's
  Proposition 5.10 / identity (2), `GardingAlg`);
* `hodgeDirichlet μ p β`: `∫ |dβ|²` for `p = 0` and `∫ (|dβ|² + |δβ|²)` for `p ≥ 1`;
* `exists_garding`: `∃ K ≥ 0, ∀ smooth β, ∫ |∇β|² ≤ hodgeDirichlet μ p β + K ∫ |β|²`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume curvTensor weitzenbockCurvature)

universe u

set_option linter.unusedSectionVars false

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

/-- **Uniform bound for the curvature term of the Weitzenböck formula on a compact manifold**:
`|⟨R_p a, a⟩| ≤ K ⟨a, a⟩` for every `p`-covector `a` at every point. -/
theorem exists_weitz_bound_of_compact (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : M) (a : FormAt (𝔼 n) p x),
      |formInner (weitz p a) a| ≤ K * formInner a a := by
  obtain ⟨C, hC0, hC⟩ := exists_curvVec_bound_of_compact (n := n) (M := M)
  refine ⟨C * (Module.finrank ℝ (𝔼 n) : ℝ) / 2 * ((p : ℝ) * (Module.finrank ℝ (𝔼 n) : ℝ)),
    by positivity, fun x a ↦ ?_⟩
  have hC' : ∀ u v w z : TangentSpace 𝓘(ℝ, 𝔼 n) x,
      |⟪curvTensor x u v w, z⟫| ≤ C * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖) := fun u v w z ↦ hC x u v w z
  have h := abs_inner_weitzenbockCurvature_le (curvTensor x) C hC0 hC' p (formToVec a)
  have hN : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = Module.finrank ℝ (𝔼 n) := rfl
  rw [hN] at h
  have e1 : formInner (weitz p a) a = ⟪weitzenbockCurvature p (curvTensor x) (formToVec a),
      formToVec a⟫ := by
    show ⟪formToVec (weitz p a), formToVec a⟫ = _
    rw [formToVec_weitz]
  have e2 : formInner a a = ‖formToVec a‖ ^ 2 := by
    show ⟪formToVec a, formToVec a⟫ = _
    exact real_inner_self_eq_norm_sq _
  rw [e1, e2]
  exact h

/-- The Hodge Dirichlet form of a `p`-form: `∫ |dβ|²` for `p = 0` and `∫ (|dβ|² + |δβ|²)` for
`p ≥ 1` (there is no `δ` on functions). -/
def hodgeDirichlet (μ : Measure M) : (p : ℕ) → Form (𝔼 n) M p → ℝ
  | 0, β => ∫ x, formInner (formD β x) (formD β x) ∂μ
  | _ + 1, β => ∫ x, (formInner (formD β x) (formD β x) +
      formInner (codiff β x) (codiff β x)) ∂μ

/-- **Gårding inequality for forms of positive degree**: on a closed manifold there is `K ≥ 0` with
`∫ |∇β|² ≤ ∫ (|dβ|² + |δβ|²) + K ∫ |β|²` for every smooth `(p+1)`-form `β`. -/
theorem exists_garding_succ (hμ : IsRiemannianVolume n M μ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Form (𝔼 n) M (p + 1), IsSmoothForm β →
      ∫ x, covNormSq β x ∂μ ≤
        ∫ x, (formInner (formD β x) (formD β x) + formInner (codiff β x) (codiff β x)) ∂μ +
          K * ∫ x, formInner (β x) (β x) ∂μ := by
  obtain ⟨K, hK0, hK⟩ := exists_weitz_bound_of_compact (n := n) (M := M) (p + 1)
  refine ⟨K, hK0, fun β hβ ↦ ?_⟩
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hint := integral_integrated_weitzenbock_succ hμ β hβ
  have hW := integrable_weitz_inner_succ hμ β β hβ hβ
  have hB : Integrable (fun x ↦ formInner (β x) (β x)) μ :=
    (continuous_formInner hβ hβ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ x, (-K) * formInner (β x) (β x) ∂μ ≤
      ∫ x, formInner (weitz (p + 1) (β x)) (β x) ∂μ := by
    refine integral_mono (hB.const_mul _) hW fun x ↦ ?_
    have := (abs_le.1 (hK x (β x))).1
    simpa using this
  rw [integral_const_mul] at hle
  linarith

/-- **Gårding inequality in degree `0`**: `∫ |∇f|² = ∫ |df|²` (`K = 0` works). -/
theorem exists_garding_zero (hμ : IsRiemannianVolume n M μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Form (𝔼 n) M 0, IsSmoothForm β →
      ∫ x, covNormSq β x ∂μ ≤ ∫ x, formInner (formD β x) (formD β x) ∂μ +
        K * ∫ x, formInner (β x) (β x) ∂μ :=
  ⟨0, le_rfl, fun β hβ ↦ by
    rw [integral_integrated_weitzenbock_zero hμ β hβ]; simp⟩

/-- **Gårding inequality for forms** (all degrees): on a closed manifold,
`∫ |∇β|² ≤ hodgeDirichlet μ p β + K ∫ |β|²` for every smooth `p`-form `β`. -/
theorem exists_garding (hμ : IsRiemannianVolume n M μ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      ∫ x, covNormSq β x ∂μ ≤ hodgeDirichlet μ p β + K * ∫ x, formInner (β x) (β x) ∂μ := by
  cases p with
  | zero => exact exists_garding_zero hμ
  | succ p => exact exists_garding_succ hμ p

end RicciGeometry
