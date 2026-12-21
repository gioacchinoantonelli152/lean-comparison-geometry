module

public import RicciGeometry.Comparison.LimitMeasureBGDensity
public import RicciGeometry.Comparison.LimitMeasureBGLinks
public import RicciGeometry.Comparison.Corollary1621Subseq

/-!
# Bishop–Gromov package for the vague limit of the component volumes (assembly)

Concrete instance of the abstract package (`LimitMeasureBGCore`, `...Bounds`, `...Density`,
`...Links`) for the notes' `Hⁿ` on the pointed components `PointedComponent n (p i)` of complete
Riemannian `n`-manifolds with `Ric ≥ −1` and `Vol(B₁(p i)) ≥ v > 0`:

* `limitBGInput_hausdorffNotes` — `Hⁿ(B_s) ≤ V(s)` and the ratio monotonicity;
* `lowerInput_hausdorffNotes` — the noncollapsing lower bound near the base point;
* `exists_limitMeasure` — a subsequence and a locally finite vague limit `μ` on the
  realization space, carried by `range Ψ`, with the portmanteau inequalities; for `ν := μ.comap Ψ`
  (`ν (B_r(y)) = μ (B_r(Ψ y))`): the Bishop–Gromov package `IsBGMeasure`, local finiteness and
  uniform local doubling;
* `limit_links_hausdorffNotes` — the links with the volumes `Vol(B_t(pcVal b))` of the manifolds.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanLMBG (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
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
  {X : Type v} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
  {Z : Type w} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- Bishop–Gromov inputs for the notes' `Hⁿ` on the pointed components. -/
theorem limitBGInput_hausdorffNotes (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1)) :
    LimitBGInput n (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) := by
  refine ⟨fun i a s hs ↦ hausdorffNotes_ball_le hn (hRic i) (p i) a hs, ?_⟩
  intro i a r R hr hrR
  have hR : 0 < R := hr.trans_le hrR
  have hk := lvbK_nonpos hn
  have hRic' : RicciGE n (M i) (((n : ℝ) - 1) * lvbK n) := ricciGE_model_of_neg hn (hRic i)
  have h0r : ENNReal.ofReal (volModel n (lvbK n) r) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn hr)).ne'
  have h0R : ENNReal.ofReal (volModel n (lvbK n) R) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn hR)).ne'
  have hA := antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic'
    (notesVolume_isRiemannianVolume (M := M i)) (pcVal a)
    (show r ∈ {r : ℝ | 0 < r ∧ (lvbK n ≤ 0 ∨ r < π / √(lvbK n))} from ⟨hr, Or.inl hk⟩)
    (show R ∈ {r : ℝ | 0 < r ∧ (lvbK n ≤ 0 ∨ r < π / √(lvbK n))} from ⟨hR, Or.inl hk⟩) hrR
  simp only at hA
  rw [hausdorffNotes_ball_eq, hausdorffNotes_ball_eq]
  rw [ENNReal.div_le_iff h0R ENNReal.ofReal_ne_top] at hA
  calc notesVolume n (M i) (eball (pcVal a) (ENNReal.ofReal R)) *
        ENNReal.ofReal (volModel n (lvbK n) r)
      ≤ (notesVolume n (M i) (eball (pcVal a) (ENNReal.ofReal r)) /
          ENNReal.ofReal (volModel n (lvbK n) r) * ENNReal.ofReal (volModel n (lvbK n) R)) *
          ENNReal.ofReal (volModel n (lvbK n) r) := by gcongr
    _ = (notesVolume n (M i) (eball (pcVal a) (ENNReal.ofReal r)) /
          ENNReal.ofReal (volModel n (lvbK n) r) * ENNReal.ofReal (volModel n (lvbK n) r)) *
          ENNReal.ofReal (volModel n (lvbK n) R) := by ring
    _ = _ := by rw [ENNReal.div_mul_cancel h0r ENNReal.ofReal_ne_top]

/-- The noncollapsing lower bound near the base point. -/
theorem lowerInput_hausdorffNotes (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1)) {v : ℝ}
    (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i))
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε))) :
    LowerInput n (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi (Ψ x) := by
  intro D
  obtain ⟨i₀, hi₀⟩ := hclause 1 one_pos 1 one_pos
  set R : ℝ := |D| + 1 with hR
  have hVR : 0 < volModel n (lvbK n) (R + 2) := lvbVol_pos hn (by positivity)
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  refine ⟨v * unitBallVolume n / volModel n (lvbK n) (R + 2), by positivity, i₀,
    fun i hi b hb s hs hs1 ↦ ?_⟩
  have hdist : dist (PointedComponent.base n (p i)) b ≤ R := by
    obtain ⟨h1, -, -⟩ := hi₀ i hi
    rw [← (hΨi i).dist_eq]
    have := dist_triangle (Ψi i (PointedComponent.base n (p i))) (Ψ x) (Ψi i b)
    rw [dist_comm (Ψ x)] at this
    linarith [le_abs_self D]
  have hge := hausdorffNotes_ball_ge hn (hRic i) (p i) (hv i) b hdist hs (by linarith [abs_nonneg D])
  refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ hge)
  have h1 := unitBallVolume_mul_pow_le_lvbVol hn hs.le
  rw [show v * unitBallVolume n / volModel n (lvbK n) (R + 2) * s ^ n =
    v * (unitBallVolume n * s ^ n) / volModel n (lvbK n) (R + 2) by ring]
  gcongr

/-- **A0.** Subsequential vague limit of the pushed-forward component volumes, carried by
`range Ψ`, with the portmanteau inequalities. -/
theorem exists_limitMeasure (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε))) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ μ : Measure Z, IsLocallyFiniteMeasure μ ∧
      μ (range Ψ)ᶜ = 0 ∧
      IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p i)))) Ψi ms μ := by
  have hK : ∀ R : ℝ, IsCompact (Ψ '' closedBall x (R + 1)) :=
    fun R ↦ (isCompact_closedBall _ _).image hΨ.continuous
  have hbound : ∀ R : ℝ, ∃ C : ℝ≥0, ∀ i, ((hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i))).map (Ψi i)) (ball (Ψ x) R) ≤ C := by
    intro R
    obtain ⟨C, hC, hCb⟩ := limit_ball_bounded hn hRic hΨi (le_max_right R 0)
    refine ⟨C.toNNReal, fun i ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    exact (measure_mono (ball_subset_ball (le_max_left R 0))).trans (hCb i (Ψ x))
  have hconc : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ((hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i))).map (Ψi i))
        (ball (Ψ x) R \ cthickening ε (Ψ '' closedBall x (R + 1))) = 0 := by
    intro R ε hε
    filter_upwards [eventually_preimage_ball_diff_cthickening_eq_empty hΨi hΨ hclause R hε] with i hi
    rw [Measure.map_apply (hΨi i).continuous.measurable
      (isOpen_ball.measurableSet.diff isClosed_cthickening.measurableSet), hi, measure_empty]
  obtain ⟨ms, hms, μ, hμ, hcon, -, hopen, hclosed⟩ :=
    MeasuredCompactness.exists_subseq_vague_limit
      (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p i))).map (Ψi i))
      (Ψ x) (fun R ↦ Ψ '' closedBall x (R + 1)) hK hbound hconc
  exact ⟨ms, hms, μ, hμ,
    measure_compl_range_eq_zero_of_concentrated μ (Ψ x) _ (fun R ↦ image_subset_range _ _) hcon,
    ⟨hopen, hclosed⟩⟩

/-- **A0–A4.** The Bishop–Gromov package of `ν := μ.comap Ψ` for a vague limit `μ` of the pushed-forward
component volumes: `ν` is locally finite, satisfies `IsBGMeasure` (ratio monotonicity, `ν (B_r) ≤ V(r)`,
noncollapsing lower bound) and the uniform local doubling property. -/
theorem isBGMeasure_limit (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1)) {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ) :
    IsLocallyFiniteMeasure (μ.comap Ψ) ∧ IsBGMeasure n (μ.comap Ψ) x ∧
      IsUnifLocDoublingMeasure (μ.comap Ψ) := by
  have hBG : IsBGMeasure n (μ.comap Ψ) x := isBGMeasure_comap hΨi hΨ hms
    (limitBGInput_hausdorffNotes hn hRic) hL hconc
    (fun y ε hε ↦ exists_near_of_clause hΨi hclause y hε)
    (lowerInput_hausdorffNotes hn hRic hv0 hv hΨi hclause)
  exact ⟨isLocallyFiniteMeasure_comap_of_isometry hΨ μ, hBG, hBG.isUnifLocDoublingMeasure hn⟩

/-- **A6.** Links between `ν = μ.comap Ψ` and the volumes of the balls `B_t(pcVal b)` of the
manifolds (`Vol = notesVolume`). -/
theorem limit_links_hausdorffNotes (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ)
    (y : X) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ b : PointedComponent n (p (ms j)),
      dist (Ψi (ms j) b) (Ψ y) ≤ ε →
      ((μ.comap Ψ) (ball y (t - 2 * ε))).toReal - ε ≤
        (notesVolume n (M (ms j)) (eball (pcVal b) (ENNReal.ofReal t))).toReal ∧
      (notesVolume n (M (ms j)) (eball (pcVal b) (ENNReal.ofReal t))).toReal ≤
        ((μ.comap Ψ) (closedBall y (t + 2 * ε))).toReal + ε := by
  filter_upwards [limit_links hΨi hΨ hms (limitBGInput_hausdorffNotes hn hRic) hL hconc
    (fun y ε hε ↦ exists_near_of_clause hΨi hclause y hε) y t hε] with j hj b hb
  rw [← hausdorffNotes_ball_eq]
  exact hj b hb

end Main

end RicciGeometry
