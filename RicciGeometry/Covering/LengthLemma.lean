module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Length lemma

A `C¹` map with isometric differential between Riemannian manifolds (with `IsRiemannianManifold`
distance) is `1`-Lipschitz for `edist`: it maps `C¹` paths to `C¹` paths of the same length.
-/

@[expose] public section

noncomputable section

open MeasureTheory Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M']

/-- A linear map between inner product spaces preserving inner products preserves norms. -/
theorem norm_eq_of_inner_eq {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V → W)
    (h : ∀ v w : V, inner ℝ (L v) (L w) = inner ℝ v w) (v : V) : ‖L v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Length lemma.**  A `C¹` map with isometric differential between Riemannian manifolds is
`1`-Lipschitz for the Riemannian extended distance. -/
theorem edist_le_of_inner_mfderiv {F : M' → M} (hF : CMDiff 1 F)
    (hinner : ∀ (x : M') (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x v)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w)
    (a b : M') : edist (F a) (F b) ≤ edist a b := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n)), IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))]
  rw [riemannianEDist_def, riemannianEDist_def]
  refine le_iInf₂ fun γ hγ ↦ ?_
  refine (iInf₂_le (γ.map hF.continuous) ?_).trans_eq ?_
  · exact hF.comp hγ
  · refine lintegral_congr fun t ↦ ?_
    have hγt : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, 𝔼 n) γ t :=
      (hγ.mdifferentiable one_ne_zero) t
    have hFt : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F (γ t) :=
      (hF.mdifferentiable one_ne_zero) (γ t)
    have hc : mfderiv (𝓡∂ 1) 𝓘(ℝ, 𝔼 n) (F ∘ γ) t =
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F (γ t)).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ, 𝔼 n) γ t) :=
      mfderiv_comp t hFt hγt
    have hn := norm_eq_of_inner_eq (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F (γ t)) (hinner (γ t))
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, 𝔼 n) γ t 1)
    change ‖(mfderiv (𝓡∂ 1) 𝓘(ℝ, 𝔼 n) (F ∘ γ) t) 1‖ₑ = _
    rw [hc, ContinuousLinearMap.comp_apply, ← ofReal_norm, hn, ofReal_norm]

end RicciGeometry
