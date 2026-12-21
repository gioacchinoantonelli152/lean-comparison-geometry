module

public import RicciGeometry.BV.GradientBound
public import RicciGeometry.BV.DualityLimit

/-!
# Duality without completeness (primed copies of `BV/Duality.lean`, `BV/DualityLimit.lean`)

Primed aliases of `integral_mul_rdiv_le_integral_norm_rgrad`, `ofReal_integral_mul_rdiv_le_lintegral` and
`ofReal_integral_mul_rdiv_le_tvOpen`. The originals no longer assume `[CompleteSpace M]`: their
only use of completeness was `norm_rgrad_le_of_lipschitzWith`, replaced by the completeness-free
`norm_rgrad_le_of_lipschitzWith'` (`BV/GradientBound.lean`).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A S : Set M}

/-- Completeness-free duality for Lipschitz functions; now identical to
`integral_mul_rdiv_le_integral_norm_rgrad`, kept as an alias. -/
theorem integral_mul_rdiv_le_integral_norm_rgrad' (hμ : IsRiemannianVolume n M μ) {g : M → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : CMDiff 1 (T% X)) {S : Set M} (hS : IsCompact S) (hXS : ∀ z ∉ S, X z = 0)
    (hXb : ∀ z, ‖X z‖ ≤ 1) :
    ∫ z, g z * rdiv X z ∂μ ≤ ∫ z in S, ‖rgrad (E := 𝔼 n) g z‖ ∂μ :=
  integral_mul_rdiv_le_integral_norm_rgrad hμ hg hX hS hXS hXb

/-- Alias of `ofReal_integral_mul_rdiv_le_lintegral` (no completeness). -/
theorem ofReal_integral_mul_rdiv_le_lintegral' (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    (hS : IsCompact S) (hSA : S ⊆ A) {u : M → ℝ} (hu : LocallyLipschitzOn A u)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) (hXS : ∀ z ∉ S, X z = 0)
    (hXb : ∀ z, ‖X z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ :=
  ofReal_integral_mul_rdiv_le_lintegral hμ hA hS hSA hu hX hXS hXb

/-- Alias of `ofReal_integral_mul_rdiv_le_tvOpen` (no completeness). -/
theorem ofReal_integral_mul_rdiv_le_tvOpen' (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    (hS : IsCompact S) (hSA : S ⊆ A) {f : M → ℝ} (hf : LocallyIntegrable f μ)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) (hXS : ∀ z ∉ S, X z = 0)
    (hXb : ∀ z, ‖X z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) ≤ tvOpen n μ f A :=
  ofReal_integral_mul_rdiv_le_tvOpen hμ hA hS hSA hf hX hXS hXb

end RicciGeometry
