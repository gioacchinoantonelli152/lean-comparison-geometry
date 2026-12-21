module
-- Verification only (not part of the library; nothing imports this file).
-- Composition lemmas behind entries of the statement catalogue whose printed statement
-- combines several library theorems. Each lemma uses only library declarations at the cited revision.

public import RicciGeometry.Splitting.CheegerGromoll

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry.CatalogueBridges

open IntermediateCurvature RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The body of `RicciGeometry.IsGradientSplitting` with the flow `Φ` as a parameter. -/
def IsGradientSplittingWith (u : M → ℝ) (Φ : ℝ → M → M) : Prop :=
    (∀ x, Φ 0 x = x) ∧
    (∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (rgrad (E := 𝔼 n) u)) ∧
    (∀ t x, u (Φ t x) = u x + t) ∧
    (∀ t, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (Φ t)) ∧
    Function.Bijective (fun p : ℝ × (u ⁻¹' {0}) ↦ Φ p.1 p.2.1) ∧
    (∀ p : M, Φ (-u p) p ∈ u ⁻¹' {0} ∧ Φ (u p) (Φ (-u p) p) = p) ∧
    (∀ t x (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x v)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w) ∧
    ∀ (t : ℝ) (x : M), u x = 0 → ∀ (a b : ℝ) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x) v = 0 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x) w = 0 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t x)) _
          (a • rgrad (E := 𝔼 n) u (Φ t x) + mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x v)
          (b • rgrad (E := 𝔼 n) u (Φ t x) + mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x w) =
        a * b + @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w

/-- `IsGradientSplitting u` is exactly the existence of a flow `Φ` with `IsGradientSplittingWith u Φ`. -/
theorem isGradientSplitting_iff (u : M → ℝ) :
    IsGradientSplitting (n := n) u ↔ ∃ Φ, IsGradientSplittingWith (n := n) u Φ := Iff.rfl

/-- The flow `cgFlow n u` itself satisfies the splitting clauses (the proof of `lemma_5_2`, with the flow named). -/
theorem isGradientSplittingWith_cgFlow [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    [ConnectedSpace M] (hRic : RicciGE n M 0) {u : M → ℝ}
    (hu : CMDiff ∞ u) (hΔ : ∀ x, rlap (𝔼 n) u x = 0)
    (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) :
    IsGradientSplittingWith (n := n) u (cgFlow n u) := by
  refine ⟨cgFlow_zero n u, cgFlow_isMIntegralCurve hRic hu hΔ hg, u_cgFlow hRic hu hΔ hg,
    fun t ↦ contMDiff_cgFlow (n := n) hu t, cgFlow_bijective hRic hu hΔ hg,
    fun p ↦ ⟨cgFlow_neg_mem hRic hu hΔ hg p, cgFlow_cgFlow_neg hRic hu hΔ hg p⟩,
    cgInner_mfderiv hRic hu hΔ hg, ?_⟩
  intro t x _ a b v w hv hw
  have hn : ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1 := hg x
  have hgg : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x)
      (rgrad (E := 𝔼 n) u x) = 1 := by
    rw [real_inner_self_eq_norm_sq]; exact hn
  rw [← cgMfderiv_rgrad hRic hu hΔ hg t x]
  have hA := cgInner_mfderiv hRic hu hΔ hg t x
  have hvg : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v (rgrad (E := 𝔼 n) u x) = 0 := by
    rw [real_inner_comm]; exact hv
  rw [cgi_add_left, cgi_add_right, cgi_add_right, cgi_smul_left, cgi_smul_left, cgi_smul_right,
    cgi_smul_right, hA, hA, hA, hA, hgg, hw, hvg]
  ring

/-- **Catalogue bridge for the Cheeger–Gromoll splitting theorem.** One flow `Φ` both satisfies the
splitting clauses and gives the metric isometry `M ≃ ℝ ×_{ℓ²} u⁻¹(0)`, `e⁻¹(t, x) = Φ_t(x)`. -/
theorem cheeger_gromoll_same_flow [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    [ConnectedSpace M] (hRic : RicciGE n M 0) {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ ∃ Φ : ℝ → M → M, IsGradientSplittingWith (n := n) u Φ ∧
      ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
        ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = Φ t x := by
  obtain ⟨u, hu, hΔ, hg⟩ := cg_exists_timeFunction hRic hγ
  obtain ⟨e, he1, he2⟩ := cg_exists_isometryEquiv hRic hu hΔ hg
  exact ⟨u, hu, cgFlow n u, isGradientSplittingWith_cgFlow hRic hu hΔ hg, e, he1, he2⟩

end RicciGeometry.CatalogueBridges
