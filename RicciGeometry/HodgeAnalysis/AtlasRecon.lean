module

public import RicciGeometry.HodgeAnalysis.AtlasComp

/-!
# Pointwise reconstruction: `⟪β, β⟫ = ∑_I β(e_I)²` in the orthonormal frame

On the chart domain of `x`, the orthonormal frame
`orthoFrame x k` (`k : Fin n`) is an orthonormal basis of each tangent space; hence
`formInner β β = ∑_I (β (e_I))²` (`formInner_eq_sum_orthoFrame`) and, in terms of the Euclidean
components, `∑_I (comp_i I β (φ_i z))² = χ_i(z)² ⟪β, β⟫(z)` (`atlasComp_sq_sum`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The orthonormal frame at `z` in the chart domain, as an orthonormal family. -/
theorem orthonormal_orthoFrame (x : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) :
    Orthonormal ℝ (fun k : Fin n ↦ orthoFrame x k z) := by
  rw [orthonormal_iff_ite]
  exact fun j k ↦ inner_orthoFrame x hz j k

/-- **Pointwise reconstruction.** For `z` in the chart domain of `x`,
`⟪β(z), β(z)⟫ = ∑_I (β(z)(e_I(z)))²`. -/
theorem formInner_eq_sum_orthoFrame (x : M) {z : M}
    (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) {p : ℕ} (α : FormAt (𝔼 n) p z) :
    formInner α α = ∑ s : Set.powersetCard (Fin n) p,
      (α (fun l ↦ orthoFrame x (emb s l) z)) ^ 2 := by
  have hfd : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) := by
    rw [Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have ho := orthonormal_orthoFrame x hz
  let OB : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
    OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hrepr : ∀ (i : Fin n) (w : TangentSpace 𝓘(ℝ, 𝔼 n) z),
      ⟪orthoFrame x i z, w⟫ = (OB.toBasis).repr w i := by
    intro i w
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp only [OB, OrthonormalBasis.coe_mk]
  have h := formInner_eq_sum_dual (OB.toBasis) (fun i ↦ orthoFrame x i z) hrepr α α
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sq]
  congr 2
  funext l
  rw [OrthonormalBasis.coe_toBasis]
  simp [OB]

/-- Sum of squared components: for `z` in the chart domain of `x_i`,
`∑_I (comp_i I β (φ_i z))² = χ_i(z)² ⟪β(z), β(z)⟫`. -/
theorem atlasComp_sq_sum (P : ChartPOU n M) (i : Fin P.N) {p : ℕ} (β : Form (𝔼 n) M p) {z : M}
    (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).source) :
    ∑ I : Set.powersetCard (Fin n) p,
        (atlasComp P i I β (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i) z)) ^ 2 =
      P.chi i z ^ 2 * formInner (β z) (β z) := by
  rw [formInner_eq_sum_orthoFrame (P.pt i) hz (β z), Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [atlasComp_apply P i I β hz, mul_pow]

end RicciGeometry
