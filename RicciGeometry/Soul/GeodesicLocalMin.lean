module

public import RicciGeometry.Soul.DistBdConcave
public import IntermediateCurvature.Geometry.CutLocus

/-!
# Geodesics are locally minimizing (uniformly in short windows)

`geodesicsLocallyMinimizing : GeodesicsLocallyMinimizing n M` for a complete Riemannian manifold.
Proof: uniform normal balls (`exists_uniform_isNormalBall`) near `γ(t₀)`; the re-based sub-segment
`[a, b]` is a radial geodesic of length `< ρ` from the centre `γ(a)` of a normal ball, hence minimizing
(`mem_segDom_of_isNormalBall`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Geodesics are locally minimizing**, uniformly on short parameter windows. -/
theorem geodesicsLocallyMinimizing : GeodesicsLocallyMinimizing n M := by
  intro x v t₀
  obtain ⟨ρ, hρ, hU⟩ := exists_uniform_isNormalBall (E := 𝔼 n) (geodesic x v t₀)
  have hγc := continuous_geodesic_curve (n := n) x v
  have hUt : ∀ᶠ s in 𝓝 t₀, ∃ e, IsNormalBall (𝔼 n) (geodesic x v s) ρ e :=
    hγc.continuousAt.eventually hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hUt
  set N : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  refine ⟨min δ (ρ / (2 * (N + 1))), lt_min hδ (by positivity), fun a b ha hab hb ↦ ?_⟩
  have hε1 : min δ (ρ / (2 * (N + 1))) ≤ δ := min_le_left _ _
  have hε2 : min δ (ρ / (2 * (N + 1))) ≤ ρ / (2 * (N + 1)) := min_le_right _ _
  have haδ : dist a t₀ < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨e, he⟩ := hδU haδ
  obtain ⟨w, hwn, hw⟩ := exists_rebase_geodesic x v a b
  have hba : b - a < 2 * (ρ / (2 * (N + 1))) := by linarith
  have hlt : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v a)) _ w < ρ := by
    rw [hwn, abs_of_nonneg (sub_nonneg.2 hab)]
    have h1 : (b - a) * N ≤ 2 * (ρ / (2 * (N + 1))) * N :=
      mul_le_mul_of_nonneg_right hba.le hN0
    have h2 : 2 * (ρ / (2 * (N + 1))) * N = ρ * (N / (N + 1)) := by
      field_simp
    have h3 : N / (N + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    calc (b - a) * N ≤ ρ * (N / (N + 1)) := h2 ▸ h1
      _ < ρ := by nlinarith
  have hseg := mem_segDom_of_isNormalBall (n := n) he (u := w) hlt
  have h1 : geodesic (geodesic x v a) w 1 = geodesic x v b := by
    rw [hw]; congr 1; ring
  have hseg' : edist (geodesic x v a) (expMap (E := 𝔼 n) (geodesic x v a) w) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v a)) _ w) := hseg
  have hexp : expMap (E := 𝔼 n) (geodesic x v a) w = geodesic x v b := h1
  rw [hexp, hwn, abs_of_nonneg (sub_nonneg.2 hab)] at hseg'
  exact hseg'

end RicciGeometry
