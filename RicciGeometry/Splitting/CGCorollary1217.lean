module

public import RicciGeometry.Splitting.CheegerGromoll

/-!
# Corollary 12.17 (A) (lecture notes pp. 68-69)

Printed: "Suppose that `Ric ≥ 0` everywhere on a complete `(M, g)` and that `Ric > 0` at one point.
Then (A) `M` has no lines."  `M` is connected.  `Ric > 0` at `p` is written in the
`RicciGE` convention (sum over every orthonormal basis).  Proof: a line gives `u` with `Hess u = 0`,
`|∇u| = 1`, `Δu = 0`; Bochner at `p` gives `Ric_p(∇u, ∇u) = 0`.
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

/-- **Corollary 12.17 (A)** (p. 69): a complete connected manifold with `Ric ≥ 0` and `Ric > 0`
at one point has no lines. -/
theorem corollary_12_17_a (hRic : RicciGE n M 0) (p : M)
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) :
    ¬ ∃ γ : ℝ → M, IsGeodesicLine (n := n) γ := by
  rintro ⟨γ, hγ⟩
  obtain ⟨u, hu, hΔ, hg⟩ := cg_exists_timeFunction hRic hγ
  have h0 := cgHsNormSq_rhess_eq_zero hRic hu hΔ hg p
  have hB := rlap_inner_rgrad_self (E := 𝔼 n) (hu.of_le (by norm_num)) p
  have hc : (fun z ↦ ⟪rgrad (E := 𝔼 n) u z, rgrad (E := 𝔼 n) u z⟫) = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ by rw [real_inner_self_eq_norm_sq, hg z]
  have hL : rlap (𝔼 n) u = fun _ ↦ (0 : ℝ) := funext hΔ
  rw [hc, rlap_const, h0, hL, rgrad_const] at hB
  simp only [inner_zero_right, mul_zero, zero_add] at hB
  have hric : (curvTensor (E := 𝔼 n) p).ricci (rgrad (E := 𝔼 n) u p) (rgrad (E := 𝔼 n) u p) = 0 := by
    linarith
  have hne : rgrad (E := 𝔼 n) u p ≠ 0 := by
    intro h
    have := hg p
    rw [h] at this
    simp at this
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) = n := finrank_euclideanSpace_fin
  set e := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p)).reindex (finCongr hdim)
  have := hp e _ hne
  rw [sum_inner_riemannCurvature_eq_ricci p e, hric] at this
  exact lt_irrefl _ this

end RicciGeometry
