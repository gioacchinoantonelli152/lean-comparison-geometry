module

public import RicciGeometry.Splitting.Thm171

/-!
# Theorem 16.16 = Theorem 17.6 at the printed radii `16 → 1`

Lecture notes, Theorem 16.16 (p. 99; restated verbatim as Theorem 17.6, p. 113): *For every
`ε > 0`, there exists `δ > 0` such that the following holds. If `(Mⁿ, g)` satisfies
`Ric ≥ -(n - 1)δ`, and `u : B_16(p) → ℝᵏ` is a `(k, δ)`-splitting map, then there is a complete
length metric space `Z` such that `d_pGH((B_1(p), p), (B_1((z, 0ᵏ)), (z, 0ᵏ))) < ε`.*

Formal reading: as
Theorem 17.1 with `RicciGE n M (-((n - 1) δ))`; fixed radii `16 → 1` (as ruled by the author); `δ = δ(n, ε)`
uniform in `k`; every `n`; no connectedness. Proof: Theorem 17.1 with `δ ↦ min δ 1`, since
`Ric ≥ -(n - 1)δ ≥ -(n - 1)` for `δ ≤ 1` and `n ≥ 1`; `n = 0` by `splitting_space_dim_zero`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- **Theorem 16.16 = Theorem 17.6** (lecture notes pp. 99, 113), at the printed radii
`16 → 1`: for every `n` and `ε > 0` there is `δ > 0` (uniform in `k`) such that for every complete
Riemannian `n`-manifold `M` with Riemannian volume `μ` and `Ric ≥ -(n - 1)δ` (not necessarily
connected), every `k`, `p` and every `(k, δ)`-splitting map `u` on `B_16(p)`, there are a complete
length metric space `Z` and `z ∈ Z` with `d_pGH((B_1(p), p), (B_1((z, 0)), (z, 0))) < ε`. -/
theorem splitting_space_of_splitting_map (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
          ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1 / 2, by norm_num, fun M _ _ _ _ _ _ _ _ _ μ hμ _ k p u hu ↦
      splitting_space_dim_zero hε M μ hμ k p u (by norm_num) hu⟩
  obtain ⟨δ, hδ, H⟩ := theorem_17_1.{u} n hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : -((n : ℝ) - 1) ≤ -(((n : ℝ) - 1) * min δ 1) := by
    have := min_le_right δ 1
    nlinarith
  exact H M μ hμ (fun x e w ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    (hRic x e w)) k p u (hu.mono (min_le_left _ _))

end RicciGeometry
