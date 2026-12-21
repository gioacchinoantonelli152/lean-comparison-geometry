module

public import RicciGeometry.Comparison.LimitVolumeBoundsRegular
public import RicciGeometry.Comparison.Corollary1620

/-!
# Lower ball bound at regular points of a vague limit

`limit_ball_lower_regular`: let `μ` on the realization space `Z` satisfy the closed-set inequality
`limsup ν_j F ≤ μ F` (bounded closed `F`) along a subsequence, where `ν_j` are the push-forwards of
`Hⁿ` on the components. If `x' ∈ X` has a tangent cone `𝔼 n` (`IsTangentCone X x' (𝔼 n) 0`) then for
every `η > 0` there is `ρ > 0` with `(1 − η) ω_n rⁿ ≤ μ (B̄_r(Ψ x'))` for `0 < r < ρ`.

Route: `flat_limit_of_euclidean_tangent_cone` (flatness of the limit at `x'`),
`exists_ball_volume_lower_near` (recentring through the realization, scaled two-sided volume
estimate `exists_volume_ratio_close`), then the closed-set inequality and `ε → 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanLVBL (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i} [∀ i, MeasurableSpace (PointedComponent n (p i))]
  [∀ i, BorelSpace (PointedComponent n (p i))]
  {X : Type v} [MetricSpace X] [ProperSpace X] {x : X} {Z : Type w} [MetricSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]
  {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **Target e3.** Lower ball bound `(1 − η) ω_n rⁿ ≤ μ (B̄_r(Ψ x'))` at a point `x'` with a
Euclidean tangent cone, for small `r`, for a vague limit `μ` (closed-set inequality). `hconv` is the
convergence hypothesis (used for the flatness of the limit); `hΨi, hΨ, hclause` are the realization
data of Definition 9.6. -/
theorem limit_ball_lower_regular (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z}
    (hμ : ∀ F : Set Z, IsClosed F → Bornology.IsBounded F →
      limsup (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) F) atTop ≤ μ F)
    {x' : X} (hx' : IsTangentCone X x' (𝔼 n) 0) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ Ioo 0 ρ,
      ENNReal.ofReal ((1 - η) * unitBallVolume n * r ^ n) ≤ μ (closedBall (Ψ x') r) := by
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  have hXc := hconv.pointedGHCloseConverges
  have hXg : IsGeodesicSpace X :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hXc
  obtain ⟨q, hq, ε₀, hε₀, i₀, hi₀⟩ := exists_ball_volume_lower_near hn hRic hXg.hasApproxSegments
    hΨi hΨ hclause (x' := x')
    (fun ε₁ hε₁ ↦ flat_limit_of_euclidean_tangent_cone hn hRic p hconv x' hx'
      (IsometryEquiv.refl (𝔼 n)) hε₁) (η₁ := η * unitBallVolume n) (by positivity)
  refine ⟨q, hq, fun r hr ↦ ?_⟩
  -- for each small `ε`, a lower bound with `r - ε`
  have hbd : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε < r →
      ENNReal.ofReal ((unitBallVolume n - η * unitBallVolume n) * (r - ε) ^ n) ≤
        μ (closedBall (Ψ x') r) := by
    intro ε hε hεε₀ hεr
    refine le_trans ?_ (hμ _ isClosed_closedBall Metric.isBounded_closedBall)
    refine le_limsup_of_frequently_le' ?_
    have hnear := exists_near_of_clause hΨi hclause x' hε
    have hev : ∀ᶠ j in atTop, i₀ ≤ ms j ∧ ∃ b : PointedComponent n (p (ms j)),
        dist (Ψi (ms j) b) (Ψ x') ≤ ε :=
      ((hms.tendsto_atTop.eventually (eventually_ge_atTop i₀)).and (hms.tendsto_atTop.eventually hnear))
    refine (hev.mono fun j ⟨hj, b, hb⟩ ↦ ?_).frequently
    set m := (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p (ms j)))) with hm
    rw [Measure.map_apply (hΨi (ms j)).continuous.measurable isClosed_closedBall.measurableSet]
    have hsub : ball b (r - ε) ⊆ Ψi (ms j) ⁻¹' closedBall (Ψ x') r := by
      intro y hy
      rw [mem_ball] at hy
      rw [mem_preimage, mem_closedBall]
      have := dist_triangle (Ψi (ms j) y) (Ψi (ms j) b) (Ψ x')
      rw [(hΨi (ms j)).dist_eq] at this
      linarith
    refine le_trans ?_ (measure_mono hsub)
    have hv := hi₀ (ms j) hj b (hb.trans hεε₀) (r - ε) (by linarith) (by linarith [hr.2])
    have hfin : m (ball b (r - ε)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (hausdorffNotes_ball_le hn (hRic (ms j)) (p (ms j)) b (by linarith))
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [hm, hausdorffNotes_ball_eq]
    exact hv
  have hcont : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal
      ((unitBallVolume n - η * unitBallVolume n) * (r - ε) ^ n)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((unitBallVolume n - η * unitBallVolume n) * (r - 0) ^ n))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal
      ((unitBallVolume n - η * unitBallVolume n) * (r - ε) ^ n) ≤ μ (closedBall (Ψ x') r) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hr.1 : (0 : ℝ) < min ε₀ r)] with ε hε
    exact hbd ε hε.1 (hε.2.le.trans (min_le_left _ _)) (lt_of_lt_of_le hε.2 (min_le_right _ _))
  have := le_of_tendsto hcont hev
  rwa [sub_zero, show (unitBallVolume n - η * unitBallVolume n) * r ^ n =
    (1 - η) * unitBallVolume n * r ^ n by ring] at this

end Main

end RicciGeometry
