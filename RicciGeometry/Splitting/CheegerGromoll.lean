module

public import RicciGeometry.Splitting.CGClaims
public import RicciGeometry.Splitting.CGLemma52
public import RicciGeometry.Splitting.CGProduct

/-!
# Theorem 12.5 (Cheeger-Gromoll splitting theorem, lecture notes p. 64)

Printed: "Let `(M, g)` be complete, with `Ric ≥ 0`.  If `M` has a line, then
`(M, g) ≅_isom (ℝ × N, dt² + g_N)`."

`M` is connected (`ℝ ⊔ S²` is a counterexample otherwise).  Reading of the conclusion:
there is a smooth `u` (`u = -b₊`, `u (γ t) = t`) with `IsGradientSplitting u` (the flow of
`∇u` is the Riemannian isometry `ℝ × u⁻¹(0) → M`), and metrically
`M ≃ᵢ ℝ ×_{l²} u⁻¹(0)` with the level set carrying the induced distance.

* `cheeger_gromoll` — the Riemannian statement;
* `cheeger_gromoll_isometryEquiv` — also the metric isometry, which is the flow map;
* `cheeger_gromoll_of_isLine` — the same for a metric line on `MetricOf M`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- `u = -b₊` is smooth, harmonic, with `|∇u|² = 1` (from `cheeger_gromoll_busemann`). -/
theorem cg_exists_timeFunction (hRic : RicciGE n M 0) {γ : ℝ → M}
    (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ (∀ x, rlap (𝔼 n) u x = 0) ∧
      ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1 := by
  obtain ⟨-, hb, hΔ, hg⟩ := cheeger_gromoll_busemann hRic hγ
  set b : M → ℝ := busemann (fun t : ℝ≥0 ↦ γ t) with hbdef
  refine ⟨fun x ↦ -b x, hb.neg, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := rlap_sub_apply (n := n) (f := fun _ : M ↦ (0 : ℝ)) (g := b) (x := x)
      contMDiffAt_const ((hb.of_le (by simp)) x)
    simp only [zero_sub] at this
    rw [this, rlap_const, hΔ x]; simp
  · rw [rgrad_neg, norm_neg, hg x]; norm_num

/-- **Theorem 12.5** (Cheeger-Gromoll, p. 64).  A complete connected Riemannian manifold with
`Ric ≥ 0` and a line splits: there is a smooth `u` (the time coordinate) whose gradient flow gives
the Riemannian isometry `ℝ × u⁻¹(0) → M`. -/
theorem cheeger_gromoll (hRic : RicciGE n M 0) {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ IsGradientSplitting (n := n) u := by
  obtain ⟨u, hu, hΔ, hg⟩ := cg_exists_timeFunction hRic hγ
  exact ⟨u, hu, (lemma_5_2 hRic hu hΔ hg).2.2⟩

/-- **Theorem 12.5, metric form.**  `M ≃ᵢ ℝ ×_{l²} N`, `N = u⁻¹(0)` with the induced
distance, the isometry being `(t, x) ↦ Φ_t x` for the gradient flow `Φ`. -/
theorem cheeger_gromoll_isometryEquiv (hRic : RicciGE n M 0) {γ : ℝ → M}
    (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ IsGradientSplitting (n := n) u ∧
      ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
        ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = cgFlow n u t x := by
  obtain ⟨u, hu, hΔ, hg⟩ := cg_exists_timeFunction hRic hγ
  obtain ⟨e, he1, he2⟩ := cg_exists_isometryEquiv hRic hu hΔ hg
  exact ⟨u, hu, (lemma_5_2 hRic hu hΔ hg).2.2, e, he1, he2⟩

/-- **Theorem 12.5 for a metric line**: a line in the metric space `MetricOf M`. -/
theorem cheeger_gromoll_of_isLine (hRic : RicciGE n M 0) {γ : ℝ → MetricOf M}
    (hγ : IsLine γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ IsGradientSplitting (n := n) u ∧
      ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
        ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = cgFlow n u t x :=
  cheeger_gromoll_isometryEquiv hRic (γ := fun t ↦ ofMetricOf (γ t))
    (isGeodesicLine_iff.2 (by exact hγ))

end RicciGeometry
