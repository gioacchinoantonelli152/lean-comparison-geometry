module

public import RicciGeometry.Comparison.BonnetMyers

/-!
# Laplacian comparison: the domain of the exponential chart (Theorem 7.5, first item)

Lecture notes, Theorem 7.5 (p. 40), first item `U_p ⊂ B_{T_k}(p)`, with the corrections ruled by
the author on 2026-11-25 (`n ≥ 2`, `M` connected).

`U_p = exp_p(seg°(p))` (Def 3.1, p. 11) is `expMap p '' segInt (𝔼 (m + 1)) p`, with `segInt` the
radial interior of the segment domain (`intermediate_curvature`). `B_{T_k}(p)` is the open ball of
radius `T_k = π / √k` (`k > 0`), `∞` (`k ≤ 0`); membership is written
`k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)`, as in `BishopGromovAllK`.

* `laplacianComparison_domain` (**Theorem 7.5, `U_p ⊂ B_{T_k}(p)`**).
-/

public section

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Theorem 7.5, first item (`U_p ⊂ B_{T_k}(p)`)**, corrected as ruled on 2026-11-25
(`n ≥ 2`, `M` connected). Let `(Mⁿ, g)`, `n = m + 1 ≥ 2`, be a complete connected Riemannian
manifold with `Ric ≥ (n − 1) k`, `k ∈ ℝ`, and `p ∈ M`. Then the maximal domain of the exponential
chart `U_p = exp_p(seg°(p))` lies in the open ball `B_{T_k}(p)`. -/
theorem laplacianComparison_domain [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p : M) :
    (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ⊆
      {x | k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)} := by
  rintro _ ⟨v, hv, rfl⟩
  rcases le_or_gt k 0 with hk | hk
  · exact Or.inl hk
  refine Or.inr ?_
  have hd : edist p (expMap (E := 𝔼 (m + 1)) p v) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v) := segInt_subset_segDom hv
  rw [hd]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hk))).2
    (tnorm_lt_of_mem_segInt hm hk hRic hv)

end RicciGeometry
