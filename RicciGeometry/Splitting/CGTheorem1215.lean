module

public import RicciGeometry.Splitting.CGCoverCompact
public import RicciGeometry.Splitting.CGLemma52

/-!
# Theorem 12.15 (lecture notes pp. 67-68)

Let `M` be compact and connected with `Ric ≥ 0` and `M'` a simply connected Riemannian cover of `M`.
Then `Ric_{M'} ≥ 0` and `M'` splits isometrically as `N × ℝ^d`: a maximal splitting family
`u` has parallel orthonormal gradients, each giving a Riemannian splitting (`IsGradientSplitting`),
the curvature operator kills the gradients, `N = {u = 0}` is compact, and `M' ≃ᵢ N ×_{l²} 𝔼 d` with
`𝔼 d`-component `u`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- The data of Theorem 12.15 together with the splitting-family property of `u` (used by 12.16). -/
theorem cgCover_splitting_data [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M'] [CompleteSpace M']
    [ConnectedSpace M'] {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    ∃ d ≤ n, ∃ u : Fin d → M' → ℝ, IsSplittingFamily (n := n) u ∧
      (∀ i x, rhess (𝔼 n) (u i) x = 0) ∧
      (∀ i, IsGradientSplitting (n := n) (u i)) ∧
      (∀ i (x : M') (a b : TangentSpace 𝓘(ℝ, 𝔼 n) x),
        riemannCurvature x a b (rgrad (E := 𝔼 n) (u i) x) = 0) ∧
      IsCompact {x : M' | ∀ i, u i x = 0} ∧
      ∃ e : M' ≃ᵢ WithLp 2 ({x : M' | ∀ i, u i x = 0} × 𝔼 d),
        ∀ x, (e x).snd = WithLp.toLp 2 (fun i ↦ u i x) := by
  have : Nonempty M' := nonempty_of_simplyConnectedSpace M'
  have hRic' : RicciGE n M' 0 :=
    LocalIsometry.ricciGE_of_inner_mfderiv hpr.inner_mfderiv hpr.isLocalDiffeomorph.contMDiff hRic
  obtain ⟨d, u, hu, hmax⟩ := exists_maximal_splittingFamily (n := n) hRic'
  have hl : ∀ i, (∀ x, rhess (𝔼 n) (u i) x = 0) ∧ IsGradientSplitting (n := n) (u i) := fun i ↦ by
    have h := lemma_5_2 hRic' (hu.1 i) (hu.2.1 i) (fun x ↦ by
      have := hu.2.2 i i x
      rw [real_inner_self_eq_norm_sq] at this
      simpa using this)
    exact ⟨h.2.1, h.2.2⟩
  obtain ⟨e, he⟩ := hu.exists_isometryEquiv hRic'
  exact ⟨d, hu.card_le, u, hu, fun i ↦ (hl i).1, fun i ↦ (hl i).2,
    fun i x a b ↦ riemannCurvature_rgrad_eq_zero (hu.1 i) (hl i).1 x a b,
    hpr.isCompact_levelSet_of_maximal hRic hu hmax, e, he⟩

/-- **Theorem 12.15**: the universal Riemannian cover of a compact connected
manifold with `Ric ≥ 0` has `Ric ≥ 0` and splits as `N × ℝ^d` with `N` compact. -/
theorem theorem_12_15 [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M']
    {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    RicciGE n M' 0 ∧
    ∃ d ≤ n, ∃ u : Fin d → M' → ℝ,
      (∀ i, CMDiff ∞ (u i)) ∧ (∀ i x, rhess (𝔼 n) (u i) x = 0) ∧
      (∀ i j x, ⟪rgrad (E := 𝔼 n) (u i) x, rgrad (E := 𝔼 n) (u j) x⟫ = if i = j then 1 else 0) ∧
      (∀ i, IsGradientSplitting (n := n) (u i)) ∧
      (∀ i (x : M') (a b : TangentSpace 𝓘(ℝ, 𝔼 n) x),
        riemannCurvature x a b (rgrad (E := 𝔼 n) (u i) x) = 0) ∧
      IsCompact {x : M' | ∀ i, u i x = 0} ∧
      ∃ e : M' ≃ᵢ WithLp 2 ({x : M' | ∀ i, u i x = 0} × 𝔼 d),
        ∀ x, (e x).snd = WithLp.toLp 2 (fun i ↦ u i x) := by
  have : ConnectedSpace M' := connectedSpace_of_simplyConnectedSpace M'
  have : CompleteSpace M' := hpr.completeSpace
  refine ⟨LocalIsometry.ricciGE_of_inner_mfderiv hpr.inner_mfderiv
    hpr.isLocalDiffeomorph.contMDiff hRic, ?_⟩
  obtain ⟨d, hd, u, hu, h1, h2, h3, h4, e, he⟩ := cgCover_splitting_data hRic hpr
  exact ⟨d, hd, u, hu.1, h1, hu.2.2, h2, h3, h4, e, he⟩

end RicciGeometry
