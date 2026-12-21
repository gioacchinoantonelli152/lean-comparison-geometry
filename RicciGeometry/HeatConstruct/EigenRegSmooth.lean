module

public import RicciGeometry.HeatConstruct.EigenRegMain

/-!
# Chart smoothness of eigenfunctions (heat-kernel construction)

An eigenvector `b` of the Green operator (`G b = ν b`, `ν ≠ 0`) lies in `H^k_loc` in every chart,
for every `k`, hence has a `C^∞` chart representative on every ball inside the chart target.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- An eigenvector of `G` with nonzero eigenvalue is in `H^k_loc` in every chart ball, all `k`. -/
theorem heatEig_eigen_regular (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {b : heatL2Zero hμ}
    {ν : ℝ} (hν : ν ≠ 0) (heig : heatGreenOp hn hμ b = ν • b) (U : M → ℝ)
    (hU : U =ᵐ[μ] ⇑((b : heatL2Zero hμ) : Lp ℝ 2 μ)) (x₀ : M) (y₀ : 𝔼 n) (ε : ℝ)
    (hball : ball y₀ ε ⊆ chartΩ (n := n) x₀ (univ : Set M)) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < ε)
    (k : ℕ) : MemWLoc (ball y₀ ρ) 2 k (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := by
  set j := k with hj
  have hp : ν ^ (j + 1) ≠ 0 := pow_ne_zero _ hν
  have hU' : (fun z ↦ ν ^ (j + 1) * U z) =ᵐ[μ]
      ⇑((((heatGreenOp hn hμ) ^ (j + 1)) b : heatL2Zero hμ) : Lp ℝ 2 μ) := by
    rw [heatEig_pow_eigen hn hμ heig, Submodule.coe_smul]
    filter_upwards [hU, Lp.coeFn_smul (ν ^ (j + 1)) ((b : heatL2Zero hμ) : Lp ℝ 2 μ)] with z h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]
  have h1 := heatEig_iter_regular hn hμ j b x₀ y₀ ε _ hU' hball ρ hρ hρε
  have hg := (h1.mono (show k ≤ 2 * j by omega))
  have hg' := hg.const_mul isOpen_ball ((ν ^ (j + 1))⁻¹)
  have e : (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) = fun y ↦ (ν ^ (j + 1))⁻¹ *
      ((fun z ↦ ν ^ (j + 1) * U z) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
    funext y
    simp only [Function.comp]
    rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  rw [e]
  exact hg'

end RicciGeometry
