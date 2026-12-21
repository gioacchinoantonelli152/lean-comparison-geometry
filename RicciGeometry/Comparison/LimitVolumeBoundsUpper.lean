module

public import RicciGeometry.Comparison.LimitVolumeBoundsBall

/-!
# Upper ball bounds for vague limits of the component volumes

Let `ν_j = (Ψi (ms j))_# Hⁿ` be the push-forwards to a realization space `Z` (Definition 9.6) of the
notes' `Hⁿ` on the pointed components, and `μ` any measure on `Z` with the open-set inequality
`μ U ≤ liminf ν_j U` for bounded open `U`. Then, from Bishop–Gromov:

* `limit_ball_upper_small` — for every `η > 0` there is `r₀ > 0` with
  `μ (B_r(Ψ z)) ≤ (1+η) ω_n rⁿ` for all `z : X`, `0 < r ≤ r₀`;
* `limit_ball_upper_bounded` — for every `R`, `ν_i (B_R(w)) ≤ C(n, R)` for all `i` and all `w ∈ Z`;
  consequently `μ (B_R(w)) ≤ C(n, R)`.

The realization data enter only through `exists_near_of_clause` (the third clause of Definition 9.6).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanLVBU (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section Abstract

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {X : Type v} [MetricSpace X]
  {Z : Type w} [MetricSpace Z]

/-- **Near points.** From the third clause of Definition 9.6, every point of `Ψ(X)` is, for large
`i`, within `ε` of `Ψi i (A i)` (the spaces `A i` being proper). -/
theorem exists_near_of_clause [∀ i, ProperSpace (A i)] {a : ∀ i, A i} {x : X}
    {Ψi : ∀ i, A i → Z} {Ψ : X → Z} (hΨi : ∀ i, Isometry (Ψi i))
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    (z : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ b : A i, dist (Ψi i b) (Ψ z) ≤ ε := by
  obtain ⟨i₀, hi₀⟩ := hclause ε hε (dist z x + 1) (by positivity)
  refine eventually_atTop.2 ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨-, -, h3⟩ := hi₀ i hi
  have hmem : Ψ z ∈ cthickening ε (Ψi i '' closedBall (a i) (dist z x + 1 + ε)) :=
    h3 ⟨z, by rw [mem_closedBall]; linarith, rfl⟩
  rw [((isCompact_closedBall _ _).image (hΨi i).continuous).cthickening_eq_biUnion_closedBall
    hε.le] at hmem
  obtain ⟨w, ⟨b, -, rfl⟩, hw⟩ := mem_iUnion₂.1 hmem
  exact ⟨b, by rw [dist_comm]; exact mem_closedBall.1 hw⟩

variable {Ai : ℕ → Type u} [∀ i, MetricSpace (Ai i)] [∀ i, MeasurableSpace (Ai i)]
  [∀ i, BorelSpace (Ai i)] [MeasurableSpace Z] [BorelSpace Z]

/-- A ball of `Z` pulls back along an isometry into a ball of the domain around any of its points,
of radius enlarged by the distance of the centre to that point. -/
theorem map_ball_le_of_near {Ψi : ∀ i, Ai i → Z} (hΨi : ∀ i, Isometry (Ψi i))
    (m : ∀ i, Measure (Ai i)) (V : ℝ → ℝ≥0∞)
    (hm : ∀ i (a : Ai i) (s : ℝ), 0 ≤ s → m i (ball a s) ≤ V s) (i : ℕ) (w : Z) {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (b : Ai i) (hb : dist (Ψi i b) w ≤ ε) :
    (m i).map (Ψi i) (ball w r) ≤ V (r + ε) := by
  rw [Measure.map_apply (hΨi i).continuous.measurable measurableSet_ball]
  refine le_trans (measure_mono fun y hy ↦ ?_) (hm i b (r + ε) (by linarith))
  rw [mem_preimage, mem_ball] at hy
  rw [mem_ball, ← (hΨi i).dist_eq]
  have := dist_triangle (Ψi i y) w (Ψi i b)
  rw [dist_comm w] at this
  linarith

/-- **Open-set inequality bounds the limit measure of balls** by the uniform bound `V (r + ε)`. -/
theorem measure_ball_le_of_near {Ψi : ∀ i, Ai i → Z} (hΨi : ∀ i, Isometry (Ψi i))
    (m : ∀ i, Measure (Ai i)) (V : ℝ → ℝ≥0∞)
    (hm : ∀ i (a : Ai i) (s : ℝ), 0 ≤ s → m i (ball a s) ≤ V s) {ms : ℕ → ℕ}
    (hms : Tendsto ms atTop atTop) {μ : Measure Z}
    (hμ : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ (m (ms j)).map (Ψi (ms j)) U) atTop) (w : Z) {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hnear : ∀ᶠ i in atTop, ∃ b : Ai i, dist (Ψi i b) w ≤ ε) :
    μ (ball w r) ≤ V (r + ε) := by
  refine (hμ _ isOpen_ball Metric.isBounded_ball).trans (liminf_le_of_frequently_le' ?_)
  exact ((hms.eventually hnear).mono fun j ⟨b, hb⟩ ↦
    map_ball_le_of_near hΨi m V hm (ms j) w hr hε b hb).frequently

/-- Uniform bound for balls of any centre of `Z`: `ν_i (B_R(w)) ≤ V(2R)`. -/
theorem map_ball_le_of_bound {Ψi : ∀ i, Ai i → Z} (hΨi : ∀ i, Isometry (Ψi i))
    (m : ∀ i, Measure (Ai i)) (V : ℝ → ℝ≥0∞)
    (hm : ∀ i (a : Ai i) (s : ℝ), 0 ≤ s → m i (ball a s) ≤ V s) (i : ℕ) (w : Z) {R : ℝ}
    (hR : 0 ≤ R) : (m i).map (Ψi i) (ball w R) ≤ V (2 * R) := by
  rcases (Ψi i ⁻¹' ball w R).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · rw [Measure.map_apply (hΨi i).continuous.measurable measurableSet_ball, h]
    simp
  · have := map_ball_le_of_near hΨi m V hm i w hR hR b (by rw [mem_preimage, mem_ball] at hb; exact hb.le)
    rwa [show R + R = 2 * R by ring] at this

end Abstract

/-! ### The model volume near `0` -/

theorem exists_volModel_le_one_add {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ s : ℝ, 0 < s → s ≤ r₁ →
      volModel n (lvbK n) s ≤ (1 + η) * (unitBallVolume n * s ^ n) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s ↦ Real.cosh √(|lvbK n| * s ^ 2) ^ (n - 1) := ⟨_, rfl⟩
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hF0 : F 0 = 1 := by simp [hF]
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1
    ((hFc.tendsto 0).eventually (gt_mem_nhds (by rw [hF0]; linarith : F 0 < 1 + η)))
  have hk1 : |lvbK n| ≤ 1 := (model_curv_bounds hn (Λ := 1) zero_le_one).2
  refine ⟨min (δ / 2) 1, lt_min (by positivity) one_pos, fun s hs hsr ↦ ?_⟩
  have hs1 : s ≤ 1 := hsr.trans (min_le_right _ _)
  have hsδ : s < δ := by linarith [min_le_left (δ / 2) 1]
  have hκr : |lvbK n| * s ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hk1 (sq_nonneg s)).trans (by nlinarith)
  have h := (volModel_bounds_near_zero n hs.le hκr).2
  rw [volModel_zero_curv_eq hn] at h
  have hFs : Real.cosh √(|lvbK n| * s ^ 2) ^ (n - 1) < 1 + η := by
    have := hδF (y := s) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])
    rwa [hF] at this
  have hω : 0 ≤ unitBallVolume n * s ^ n := mul_nonneg (unitBallVolume_pos (Nat.cast_nonneg n)).le
    (pow_nonneg hs.le _)
  exact h.trans (mul_le_mul_of_nonneg_right hFs.le hω)

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i} [∀ i, MeasurableSpace (PointedComponent n (p i))]
  [∀ i, BorelSpace (PointedComponent n (p i))]
  {X : Type v} [MetricSpace X] {x : X} {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **Target e2, small balls.** For a vague limit `μ` (open-set inequality along a subsequence)
of the push-forwards of `Hⁿ`: for every `η > 0` there is `r₀ > 0` with
`μ (B_r(Ψ z)) ≤ (1+η) ω_n rⁿ` for every `z : X` and `0 < r ≤ r₀`. -/
theorem limit_ball_upper_small (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hΨi : ∀ i, Isometry (Ψi i))
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z}
    (hμ : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : X, ∀ r ∈ Ioc 0 r₀,
      μ (ball (Ψ z) r) ≤ ENNReal.ofReal ((1 + η) * unitBallVolume n * r ^ n) := by
  obtain ⟨r₁, hr₁, hV⟩ := exists_volModel_le_one_add hn hη
  refine ⟨r₁ / 2, by positivity, fun z r hr ↦ ?_⟩
  have hbd : ∀ ε : ℝ, 0 < ε → ε ≤ r₁ / 2 →
      μ (ball (Ψ z) r) ≤ ENNReal.ofReal ((1 + η) * (unitBallVolume n * (r + ε) ^ n)) := by
    intro ε hε hεr
    have h := measure_ball_le_of_near hΨi
      (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))))
      (fun s ↦ ENNReal.ofReal (volModel n (lvbK n) s))
      (fun i a s hs ↦ hausdorffNotes_ball_le hn (hRic i) (p i) a hs) hms.tendsto_atTop hμ
      (Ψ z) hr.1.le hε.le (exists_near_of_clause hΨi hclause z hε)
    exact h.trans (ENNReal.ofReal_le_ofReal (hV _ (by linarith [hr.1]) (by linarith [hr.2])))
  have hcont : Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal ((1 + η) * (unitBallVolume n * (r + ε) ^ n))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((1 + η) * (unitBallVolume n * (r + 0) ^ n)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ (ball (Ψ z) r) ≤ ENNReal.ofReal ((1 + η) * (unitBallVolume n * (r + ε) ^ n)) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₁ / 2)] with ε hε
    exact hbd ε hε.1 hε.2.le
  have := ge_of_tendsto hcont hev
  rwa [add_zero, ← mul_assoc] at this

/-- **Target e2, bounded balls.** For every `R ≥ 0`, with `C(n, R) = V(n, lvbK n, 2R)`: the
push-forward of `Hⁿ` of the `i`-th component of every ball of `Z` of radius `R` is `≤ C`; the limit
measure `μ` is bounded by the same constant. -/
theorem limit_ball_bounded (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hΨi : ∀ i, Isometry (Ψi i)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∀ w : Z,
      ((hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))).map (Ψi i))
        (ball w R) ≤ C := by
  refine ⟨ENNReal.ofReal (volModel n (lvbK n) (2 * R)), ENNReal.ofReal_ne_top, fun i w ↦ ?_⟩
  exact map_ball_le_of_bound hΨi
    (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))))
    (fun s ↦ ENNReal.ofReal (volModel n (lvbK n) s))
    (fun i a s hs ↦ hausdorffNotes_ball_le hn (hRic i) (p i) a hs) i w hR

/-- The limit measure of a ball is bounded by the same constant. -/
theorem limit_ball_bounded_limit (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hΨi : ∀ i, Isometry (Ψi i)) {ms : ℕ → ℕ} {μ : Measure Z}
    (hμ : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ w : Z, μ (ball w R) ≤ ENNReal.ofReal (volModel n (lvbK n) (2 * R)) := by
  intro w
  refine (hμ _ isOpen_ball Metric.isBounded_ball).trans (liminf_le_of_frequently_le' ?_)
  refine Frequently.of_forall fun j ↦ ?_
  exact map_ball_le_of_bound hΨi
    (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))))
    (fun s ↦ ENNReal.ofReal (volModel n (lvbK n) s))
    (fun i a s hs ↦ hausdorffNotes_ball_le hn (hRic i) (p i) a hs) (ms j) w hR

end Main

end RicciGeometry
