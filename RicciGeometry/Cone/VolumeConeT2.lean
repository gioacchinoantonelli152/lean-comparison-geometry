module

public import RicciGeometry.Cone.VolumeConeFixed

/-!
# The radius `1/16` statement and its small-radius version with the printed volume hypothesis, every `n`

Converse part of Theorem 16.18 (p. 100) with the
printed hypothesis `|Vol(B_1(p)) − V(n, 0, 1)| ≤ δ`, read with `V(n, 0, 1) = ω_n`
(`unitBallVolume n`), for every `n ∈ ℕ` (for `n = 0` the balls are points):

* `pghEDist_eball_dim_zero` — in a complete `0`-manifold, `d_pGH((B_r(p), p), (B_r(0), 0)) = 0`;
* **`theorem_16_18_gh_sixteenth`** — the statement at radius `c(n) = 1/16`, pointed at the centres,
  `∃ Λ > 0 ∃ δ > 0`;
* `exists_pghEDist_lt_of_volume_small_abs` — the weak intermediate (radius `r(ε, n)`, error `ε r`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- In a complete `0`-manifold every open ball is a point, as is every ball of `ℝ⁰`:
`d_pGH((B_r(p), p), (B_r(0), 0)) = 0`. -/
theorem pghEDist_eball_dim_zero {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 0) M]
    [IsManifold 𝓘(ℝ, 𝔼 0) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 0) ∞ (𝔼 0) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 0) M] [CompleteSpace M] (p : M) {r : ℝ} (hr : 0 < r) :
    pghEDist (EBall p r) (EBall (0 : 𝔼 0) r) (EBall.center p hr) (EBall.center 0 hr) = 0 := by
  have hp : ∀ a : EBall p r, a = EBall.center p hr := fun a ↦ Subtype.ext
    (eq_of_edist_ne_top_of_dim_zero (ne_top_of_lt (mem_eball.1 a.2)))
  have h0 : ∀ b : EBall (0 : 𝔼 0) r, b = EBall.center 0 hr := fun b ↦
    Subtype.ext (Subsingleton.elim _ _)
  let f : EBall p r ≃ᵢ EBall (0 : 𝔼 0) r :=
    { toFun := fun _ ↦ EBall.center 0 hr
      invFun := fun _ ↦ EBall.center p hr
      left_inv := fun a ↦ (hp a).symm
      right_inv := fun b ↦ (h0 b).symm
      isometry_toFun := fun a b ↦ by rw [hp a, hp b, edist_self, edist_self] }
  have := pghEDist_congr f (IsometryEquiv.refl (EBall (0 : 𝔼 0) r)) (EBall.center p hr)
    (EBall.center 0 hr)
  exact this.symm.trans (pghEDist_self _)

/-- **Volume close to Euclidean ⇒ GH close to Euclidean at the radius `1/16`** (an intermediate
statement for the converse part of Theorem 16.18, p. 100, radius
`c(n) = 1/16` in place of the printed `1/2`): for every `n ∈ ℕ` and `ε > 0` there are
`Λ > 0` and `δ > 0` such that for every complete Riemannian `n`-manifold `M` with Riemannian
volume `μ`, `Ric ≥ −Λ` and every `p` with `|Vol(B_1(p)) − ω_n| ≤ δ`,
`d_pGH((B_{1/16}(p), p), (B_{1/16}(0), 0)) < ε`. -/
theorem theorem_16_18_gh_sixteenth (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, |(μ (eball p (ENNReal.ofReal 1))).toReal - unitBallVolume n| ≤ δ →
          pghEDist (EBall p (1 / 16)) (EBall (0 : 𝔼 n) (1 / 16))
            (EBall.center p (by norm_num)) (EBall.center 0 (by norm_num)) < ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, 1, one_pos, fun M _ _ _ _ _ _ _ _ _ μ _ _ p _ ↦ ?_⟩
    rw [pghEDist_eball_dim_zero p]
    simpa using hε
  · obtain ⟨Λ, hΛ, δ, hδ, h⟩ := exists_pghEDist_lt_of_volume_sixteenth.{u} n hn hε
    refine ⟨Λ, hΛ, δ, hδ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp ↦ ?_⟩
    exact h M μ hμ hRic p (by linarith [(abs_le.1 hp).1])

/-- The small-radius intermediate (radius `r = r(ε, n)`, error `ε r`) with the printed
hypothesis `|Vol(B_1(p)) − ω_n| ≤ δ`, every `n`. -/
theorem exists_pghEDist_lt_of_volume_small_abs (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, |(μ (eball p (ENNReal.ofReal 1))).toReal - unitBallVolume n| ≤ δ →
          pghEDist (EBall p r) (EBall (0 : 𝔼 n) r) (EBall.center p hr) (EBall.center 0 hr) <
            ENNReal.ofReal (ε * r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, le_rfl, 1, one_pos, 1, one_pos, fun M _ _ _ _ _ _ _ _ _ μ _ _ p _ ↦ ?_⟩
    rw [pghEDist_eball_dim_zero p]
    simpa using hε
  · obtain ⟨r, hr, hr1, Λ, hΛ, δ, hδ, h⟩ := exists_pghEDist_lt_of_volume_small.{u} n hn hε
    refine ⟨r, hr, hr1, Λ, hΛ, δ, hδ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp ↦ ?_⟩
    exact h M μ hμ hRic p (by linarith [(abs_le.1 hp).1])

end RicciGeometry
