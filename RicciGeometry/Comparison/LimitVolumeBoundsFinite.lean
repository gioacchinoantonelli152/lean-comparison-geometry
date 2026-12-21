module

public import RicciGeometry.Comparison.LimitVolumeBoundsCover

/-!
# Local finiteness of `Hⁿ` on a noncollapsed Ricci limit

For complete Riemannian `n`-manifolds `M i` (`n ≥ 1`) with `Ric ≥ −1`, `Vol(B₁(p i)) ≥ v > 0`
(`notesVolume`) whose pointed components converge in the sense of Definition 9.6 to a proper space
`X`, the notes' `Hⁿ` on `X` is a locally finite measure. Unconditional (no singular-set input).

Route: Bishop–Gromov upper and relative lower ball bounds on the components
(`LimitVolumeBoundsBall`) give disjoint `ε/4`-balls of volume `≥ c(n,R,v)(ε/4)ⁿ` inside
`B_{R+3}`, so `ε`-separated sets of `B̄_R(x)` have `≤ K ε⁻ⁿ` points
(`card_le_of_separated_limit`); a maximal separated set is a cover by `ε`-balls with
`Σ (diam)ⁿ ≤ 2ⁿ K ε⁻ⁿ εⁿ`, uniformly in `ε`, so `μH[n](B̄_R(x)) < ∞`
(`hausdorffMeasure_lt_top_of_covers`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanLVBF (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Target e1.** Under `Ric ≥ −1` and noncollapsing, `Hⁿ` on the Ricci limit is locally finite. -/
theorem isLocallyFiniteMeasure_hausdorffMeasureNotes_of_noncollapsed (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    IsLocallyFiniteMeasure (hausdorffMeasureNotes (n : ℝ) : Measure X) := by
  obtain ⟨v, hv0, hvi⟩ := hv
  obtain ⟨Z, _, -, -, Ψi, Ψ, hΨi, hΨ, hclause⟩ := hconv
  let _ : ∀ i, MeasurableSpace (PointedComponent n (p i)) := fun _ ↦ borel _
  have : ∀ i, BorelSpace (PointedComponent n (p i)) := fun _ ↦ ⟨rfl⟩
  have hk := lvbK_nonpos hn
  have hω := unitBallVolume_pos (Nat.cast_nonneg (α := ℝ) n)
  -- finiteness on closed balls
  have hfin : ∀ R : ℝ, 0 < R → μH[(n : ℝ)] (closedBall x R) < ⊤ := by
    intro R hR
    set V : ℝ → ℝ := volModel n (lvbK n) with hV
    have hVρ : 0 < V (R + 1 + 2) := volModel_pos hn hk (by linarith)
    set c : ℝ := v * unitBallVolume n / V (R + 1 + 2) with hc
    have hc0 : 0 < c := by positivity
    set U : ℝ := V (R + 1 + 1) with hU
    have hU0 : 0 ≤ U := (volModel_pos hn hk (by linarith)).le
    have hup : ∀ i, (hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p i))) (ball (PointedComponent.base n (p i)) (R + 1 + 1)) ≤
        ENNReal.ofReal U := fun i ↦ hausdorffNotes_ball_le hn (hRic i) (p i) _ (by linarith)
    have hlow : ∀ i, ∀ b ∈ closedBall (PointedComponent.base n (p i)) (R + 1), ∀ t : ℝ, 0 < t →
        t ≤ 1 → ENNReal.ofReal (c * t ^ n) ≤
          (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))) (ball b t) := by
      intro i b hb t ht ht1
      have h := hausdorffNotes_ball_ge hn (hRic i) (p i) (hvi i) b (R := R + 1)
        (by rw [dist_comm]; exact mem_closedBall.1 hb) ht (by linarith)
      refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ h)
      have hVt : unitBallVolume n * t ^ n ≤ V t := by
        rw [← volModel_zero_curv_eq hn t]
        exact volModel_zero_le (by omega) hk ht.le
      rw [hc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hVt hv0.le) hVρ.le
    have hcard : ∀ ε : ℝ, 0 < ε → ε ≤ 4 → ∀ F : Finset X, ↑F ⊆ closedBall x R →
        (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y') →
        (F.card : ℝ) ≤ U / (c * (ε / 4) ^ n) := by
      intro ε hε hε4 F hF hsep
      have h := card_le_of_separated_limit hΨi hΨ hclause
        (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))))
        hR hU0 hup hlow hε hε4 F hF hsep
      rw [le_div_iff₀ (by positivity)]
      exact h
    refine hausdorffMeasure_lt_top_of_covers n (closedBall x R) (U * 8 ^ n / c) fun k ↦ ?_
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨S, -, hcov, hS⟩ := exists_finset_separated_cover (closedBall x R) hε0.le
      (U / (c * (ε / 4) ^ n)) (fun F hF hsep ↦ hcard ε hε0 (by linarith) F hF hsep)
    refine ⟨S, hcov, ?_⟩
    have hpos : 0 < c * (ε / 4) ^ n := by positivity
    calc (S.card : ℝ) * (2 * ε) ^ n ≤ U / (c * (ε / 4) ^ n) * (2 * ε) ^ n :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = U * 8 ^ n / c := by
          rw [div_mul_eq_mul_div, div_eq_div_iff hpos.ne' hc0.ne']
          have : (2 * ε) ^ n = 8 ^ n * (ε / 4) ^ n := by rw [← mul_pow]; congr 1; ring
          rw [this]; ring
  refine ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩⟩
  have hsub : ball z 1 ⊆ closedBall x (dist z x + 1) := fun y hy ↦ by
    rw [mem_ball] at hy
    rw [mem_closedBall]
    linarith [dist_triangle y z x]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [hausdorffMeasureNotes_apply_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin _ (by positivity))

end Main

end RicciGeometry
