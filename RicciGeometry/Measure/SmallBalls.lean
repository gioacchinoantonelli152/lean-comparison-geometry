module

public import RicciGeometry.Measure.RiemannianHausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Small-ball asymptotics of the Riemannian volume (lecture notes, Proposition 6.4(1))

Lecture notes, Proposition 6.4, p. 31: on a Riemannian manifold `(M, g)` and `p ∈ M`,
`m(B_r(p)) / (ω_n rⁿ) → 1` as `r → 0⁺`.

* `tendsto_measure_eball_div_unitBallVolume`: the statement for every Riemannian volume `μ`
  (`IsRiemannianVolume`), `n ≥ 1`, open balls, no completeness or connectedness;
* `tendsto_euclideanHausdorffMeasure_eball_div`: the same for `μHE[n]` of `(M, d_g)`;
* `eventually_measure_eball_bounds`: the quantitative form (for every `ε > 0`, eventually
  `(1 - ε) ω_n rⁿ ≤ μ(B_r(p)) ≤ (1 + ε) ω_n rⁿ`).

Proof (chart route, no exponential map): in the chart at `p`, by the sharp comparison
(`exists_ball_sharp_chart_comparison`) the image of `B_r(p)` lies between the ellipsoids
`{‖A(a - φ p)‖ < r/(1 ± η)}`, of Lebesgue measure `ω_n (r/(1 ± η))ⁿ / √det g_ij(φ p)`, and the
density `√det g_ij` is within a factor `1 ± η` of its value at `φ p`.

The second limit of Proposition 6.4 (`H^{n-1}(∂B_r(p))`) is not treated here.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-! ### Elementary limits -/

/-- `ω_n = √πⁿ / Γ(n/2 + 1)` for natural `n`. -/
theorem unitBallVolume_natCast (n : ℕ) :
    unitBallVolume n = √Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
  rw [unitBallVolume, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 2
  ring

/-- The Lebesgue measure of a Euclidean ball: `Lⁿ(B_r(x)) = ω_n rⁿ` (`n ≥ 1`, `r ≥ 0`). -/
theorem volume_ball_eq_unitBallVolume {n : ℕ} (hn : 0 < n) (x : 𝔼 n) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (unitBallVolume n * r ^ n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, unitBallVolume_natCast,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr, mul_comm]

/-- If `f r` lies between `(1 - ε) g r` and `(1 + ε) g r` for small `r > 0` (every `ε > 0`), with
`g r > 0`, then `f r / g r → 1` as `r → 0⁺`. -/
theorem tendsto_div_ofReal_of_bounds {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < g r)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((1 - ε) * g r) ≤ f r ∧ f r ≤ ENNReal.ofReal ((1 + ε) * g r)) :
    Tendsto (fun r ↦ f r / ENNReal.ofReal (g r)) (𝓝[>] 0) (𝓝 1) := by
  rw [ENNReal.tendsto_nhds ENNReal.one_ne_top]
  intro ε hε
  obtain ⟨ε', hε'pos, hε'le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  filter_upwards [hg, h ε' hε'pos] with r hgr hfr
  have hg0 : ENNReal.ofReal (g r) ≠ 0 := (ENNReal.ofReal_pos.2 hgr).ne'
  have hgt : ENNReal.ofReal (g r) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hg0) (Or.inl hgt)]
    calc (1 - ε) * ENNReal.ofReal (g r) ≤ ENNReal.ofReal (1 - ε') * ENNReal.ofReal (g r) := by
          gcongr
          rw [ENNReal.ofReal_sub _ hε'pos.le, ENNReal.ofReal_one]
          exact tsub_le_tsub_left hε'le 1
      _ = ENNReal.ofReal ((1 - ε') * g r) := (ENNReal.ofReal_mul' hgr.le).symm
      _ ≤ f r := hfr.1
  · refine ENNReal.div_le_of_le_mul ?_
    calc f r ≤ ENNReal.ofReal ((1 + ε') * g r) := hfr.2
      _ = ENNReal.ofReal (1 + ε') * ENNReal.ofReal (g r) := ENNReal.ofReal_mul (by linarith)
      _ ≤ (1 + ε) * ENNReal.ofReal (g r) := by
          gcongr
          rw [ENNReal.ofReal_add zero_le_one hε'pos.le, ENNReal.ofReal_one]
          gcongr

/-- A function continuous at `0` with value `1` is eventually `≤ 1 + ε` on `(0, ∞)`. -/
theorem eventually_le_one_add_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (h0 : f 0 = 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), f η ≤ 1 + ε :=
  nhdsWithin_le_nhds (Filter.Tendsto.eventually hf (ge_mem_nhds (by rw [h0]; linarith)))

/-- A function continuous at `0` with value `1` is eventually `≥ 1 - ε` on `(0, ∞)`. -/
theorem eventually_one_sub_le_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (h0 : f 0 = 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 - ε ≤ f η :=
  nhdsWithin_le_nhds (Filter.Tendsto.eventually hf (le_mem_nhds (by rw [h0]; linarith)))

/-! ### Balls in a chart -/

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Small balls, two-sided bounds with an explicit factor.** For a Riemannian volume `μ`, `n ≥ 1`,
`p ∈ M` and `0 < η < 1`, for small `r > 0`:
`(1 - η)/(1 + η)ⁿ · ω_n rⁿ ≤ μ(B_r(p)) ≤ (1 + η)/(1 - η)ⁿ · ω_n rⁿ`. -/
theorem eventually_measure_eball_bounds_eta (hn : 0 < n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((1 - η) / (1 + η) ^ n * (unitBallVolume n * r ^ n)) ≤
        μ (eball p (ENNReal.ofReal r)) ∧
      μ (eball p (ENNReal.ofReal r)) ≤
        ENNReal.ofReal ((1 + η) / (1 - η) ^ n * (unitBallVolume n * r ^ n)) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  have hp' : p ∈ φ.source := mem_extChartAt_source p
  set c := φ p with hcdef
  have hc : c ∈ φ.target := φ.map_source hp'
  obtain ⟨A, hA, hdet⟩ := exists_chartLinearIsometry p hc
  obtain ⟨ρ, hρ, hρsub, hcmp⟩ := exists_ball_sharp_chart_comparison p hc hη
  set g₀ := √(chartGram p c).det with hg₀
  have hg₀pos : 0 < g₀ := Real.sqrt_pos.2 (det_chartGram_pos hc)
  have hcont : ContinuousAt (fun y ↦ √(chartGram p y).det) c :=
    ((contDiffOn_sqrt_det_chartGram p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hc)).continuousAt
  obtain ⟨ρ', hρ', hρ'b⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (ball_mem_nhds g₀ (mul_pos hη hg₀pos)))
  set ρ₂ := min ρ ρ' with hρ₂
  have hρ₂pos : 0 < ρ₂ := lt_min hρ hρ'
  have hball : ball c ρ₂ ⊆ ball c ρ := ball_subset_ball (min_le_left _ _)
  set W := (chartAt (𝔼 n) p).source ∩ φ ⁻¹' ball c ρ₂ with hW
  have hWn : W ∈ 𝓝 p := inter_mem ((chartAt (𝔼 n) p).open_source.mem_nhds
      (mem_chart_source (𝔼 n) p))
    ((continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hρ₂pos))
  have hWsrc : ∀ q ∈ W, q ∈ φ.source := fun q hq ↦ by rw [extChartAt_source]; exact hq.1
  set A' : (𝔼 n) →L[ℝ] (𝔼 n) := (A : (𝔼 n) →L[ℝ] (𝔼 n)) with hA'
  have hsq : ∀ a b : 𝔼 n, √(chartMetric p c (a - b) (a - b)) = ‖A' (a - b)‖ := fun a b ↦ by
    rw [← hA, Real.sqrt_sq (norm_nonneg _)]
    rfl
  set K := ‖(A.symm : (𝔼 n) →L[ℝ] (𝔼 n))‖ with hKdef
  have hK : ∀ u, ‖u‖ ≤ K * ‖A' u‖ := fun u ↦ by
    have := (A.symm : (𝔼 n) →L[ℝ] (𝔼 n)).le_opNorm (A u)
    simpa [hA'] using this
  have hK0 : 0 ≤ K := norm_nonneg _
  obtain ⟨r₁, hr₁, hr₁W⟩ := EMetric.mem_nhds_iff.1 hWn
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ r₁ := by
    by_cases htop : r₁ = ⊤
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨r₁.toReal, ENNReal.toReal_pos hr₁.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  have hr₀ : 0 < min δ (ρ₂ / (K + 1)) := lt_min hδ (div_pos hρ₂pos (by linarith))
  have h1η : 0 < 1 - η := by linarith
  have hdetA : LinearMap.det (A' : (𝔼 n) →ₗ[ℝ] (𝔼 n)) ≠ 0 := by
    intro h0
    have : |(A : (𝔼 n) →L[ℝ] (𝔼 n)).det| = 0 := by
      rw [ContinuousLinearMap.det]; rw [hA'] at h0; rw [h0, abs_zero]
    rw [hdet] at this
    exact hg₀pos.ne' this
  have hvolE : ∀ s : ℝ, 0 ≤ s → volume (A' ⁻¹' ball (A' c) s) =
      ENNReal.ofReal (g₀⁻¹ * (unitBallVolume n * s ^ n)) := fun s hs ↦ by
    rw [addHaar_preimage_continuousLinearMap _ hdetA, volume_ball_eq_unitBallVolume hn _ hs,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, ← ContinuousLinearMap.det]
    rw [hA'] at *
    rw [hdet]
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  obtain ⟨hr0, hrlt⟩ := hr
  have hrδ : r < δ := hrlt.trans_le (min_le_left _ _)
  have hrK : r < ρ₂ / (K + 1) := hrlt.trans_le (min_le_right _ _)
  set S := eball p (ENNReal.ofReal r) with hSdef
  have hSW : S ⊆ W := fun q hq ↦ hr₁W (lt_of_lt_of_le hq
    ((ENNReal.ofReal_le_ofReal hrδ.le).trans hδr))
  have hSm : MeasurableSet S := isOpen_eball.measurableSet
  have hSsrc : S ⊆ φ.source := fun q hq ↦ hWsrc q (hSW hq)
  have hμS : μ S = ∫⁻ y in φ '' S, ENNReal.ofReal √(chartGram p y).det := hμ p S hSm hSsrc
  have hφS : MeasurableSet (φ '' S) := measurableSet_extChartAt_image p hSm hSsrc
  -- the image of the ball between two ellipsoids
  have hout : φ '' S ⊆ A' ⁻¹' ball (A' c) (r / (1 - η)) := by
    rintro _ ⟨q, hq, rfl⟩
    have hqW := hSW hq
    have h := (hcmp (φ q) (hball hqW.2) c (hball (mem_ball_self hρ₂pos))).1
    rw [hsq, φ.left_inv (hWsrc q hqW), show φ.symm c = p from φ.left_inv hp'] at h
    have h2 : ENNReal.ofReal ((1 - η) * ‖A' (φ q - c)‖) < ENNReal.ofReal r :=
      h.trans_lt hq
    have h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1
    rw [mem_preimage, mem_ball, dist_eq_norm, ← map_sub, lt_div_iff₀ h1η]
    linarith
  have hin : A' ⁻¹' ball (A' c) (r / (1 + η)) ⊆ φ '' S := by
    intro a ha
    rw [mem_preimage, mem_ball, dist_eq_norm, ← map_sub] at ha
    have h1 : ‖A' (a - c)‖ < r := ha.trans_le (div_le_self hr0.le (by linarith))
    have hac : a ∈ ball c ρ₂ := by
      rw [mem_ball, dist_eq_norm]
      calc ‖a - c‖ ≤ K * ‖A' (a - c)‖ := hK _
        _ ≤ (K + 1) * r := by nlinarith [norm_nonneg (A' (a - c))]
        _ < ρ₂ := by rwa [lt_div_iff₀ (by linarith), mul_comm] at hrK
    have hat : a ∈ φ.target := hρsub (hball hac)
    have hqsrc : φ.symm a ∈ φ.source := φ.map_target hat
    refine ⟨φ.symm a, ?_, φ.right_inv hat⟩
    have h := (hcmp a (hball hac) c (hball (mem_ball_self hρ₂pos))).2
    rw [hsq, show φ.symm c = p from φ.left_inv hp'] at h
    rw [hSdef, mem_eball]
    refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr0).2 ?_)
    rw [lt_div_iff₀ (by linarith)] at ha
    linarith
  -- the density
  have hdens : ∀ y ∈ φ '' S, |√(chartGram p y).det - g₀| < η * g₀ := by
    rintro _ ⟨q, hq, rfl⟩
    have := hρ'b (ball_subset_ball (min_le_right ρ ρ') (hSW hq).2)
    rwa [mem_preimage, mem_ball, Real.dist_eq] at this
  constructor
  · calc ENNReal.ofReal ((1 - η) / (1 + η) ^ n * (unitBallVolume n * r ^ n))
        = ENNReal.ofReal ((1 - η) * g₀) *
            volume (A' ⁻¹' ball (A' c) (r / (1 + η))) := by
          rw [hvolE _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow]
          field_simp
      _ ≤ ENNReal.ofReal ((1 - η) * g₀) * volume (φ '' S) := by gcongr
      _ = ∫⁻ _ in φ '' S, ENNReal.ofReal ((1 - η) * g₀) := (setLIntegral_const _ _).symm
      _ ≤ μ S := by
          rw [hμS]
          refine setLIntegral_mono' hφS fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have := hdens y hy
          rw [abs_lt] at this
          nlinarith
  · calc μ S = ∫⁻ y in φ '' S, ENNReal.ofReal √(chartGram p y).det := hμS
      _ ≤ ∫⁻ _ in φ '' S, ENNReal.ofReal ((1 + η) * g₀) := by
          refine setLIntegral_mono' hφS fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have := hdens y hy
          rw [abs_lt] at this
          nlinarith
      _ = ENNReal.ofReal ((1 + η) * g₀) * volume (φ '' S) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((1 + η) * g₀) * volume (A' ⁻¹' ball (A' c) (r / (1 - η))) := by
          gcongr
      _ = ENNReal.ofReal ((1 + η) / (1 - η) ^ n * (unitBallVolume n * r ^ n)) := by
          rw [hvolE _ (div_nonneg hr0.le h1η.le), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow]
          field_simp

/-- **Proposition 6.4(1), quantitative form.** For a Riemannian volume `μ`, `n ≥ 1`, `p ∈ M` and
`ε > 0`, for small `r > 0`: `(1 - ε) ω_n rⁿ ≤ μ(B_r(p)) ≤ (1 + ε) ω_n rⁿ`. -/
theorem eventually_measure_eball_bounds (hn : 0 < n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((1 - ε) * (unitBallVolume n * r ^ n)) ≤ μ (eball p (ENNReal.ofReal r)) ∧
      μ (eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal ((1 + ε) * (unitBallVolume n * r ^ n)) := by
  have hc1 : ContinuousAt (fun η : ℝ ↦ (1 - η) / (1 + η) ^ n) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hc2 : ContinuousAt (fun η : ℝ ↦ (1 + η) / (1 - η) ^ n) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨η, ⟨hη, hη1⟩, h1, h2⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1)
    ((eventually_one_sub_le_of_continuousAt hc1 (by norm_num) hε).and
      (eventually_le_one_add_of_continuousAt hc2 (by norm_num) hε))).exists
  filter_upwards [eventually_measure_eball_bounds_eta hn hμ p hη hη1, self_mem_nhdsWithin]
    with r hr hr0
  have hω : 0 ≤ unitBallVolume n * r ^ n :=
    mul_nonneg (unitBallVolume_pos (Nat.cast_nonneg n)).le (pow_nonneg (le_of_lt hr0) n)
  exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hω)).trans hr.1,
    hr.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 hω))⟩

/-- **Proposition 6.4(1)** (p. 31): for a Riemannian volume `μ` (`IsRiemannianVolume`)
on a Riemannian manifold of dimension `n ≥ 1` (no completeness, no connectedness) and `p ∈ M`,
`μ(B_r(p)) / (ω_n rⁿ) → 1` as `r → 0⁺` (open balls, `ω_n = π^{n/2} / Γ(n/2 + 1)`). -/
theorem tendsto_measure_eball_div_unitBallVolume (hn : 0 < n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    Tendsto (fun r ↦ μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (unitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_div_ofReal_of_bounds
    (eventually_nhdsWithin_of_forall fun _ hr ↦
      mul_pos (unitBallVolume_pos (Nat.cast_nonneg n)) (pow_pos hr n))
    (fun _ hε ↦ eventually_measure_eball_bounds hn hμ p hε)

/-- **Proposition 6.4(1) for `μHE[n]`**: `μHE[n](B_r(p)) / (ω_n rⁿ) → 1` as `r → 0⁺`
(Euclidean-normalized Hausdorff measure of `(M, d_g)`, `n ≥ 1`). -/
theorem tendsto_euclideanHausdorffMeasure_eball_div (hn : 0 < n) (p : M) :
    Tendsto (fun r ↦ (μHE[n] : Measure M) (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (unitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_measure_eball_div_unitBallVolume hn isRiemannianVolume_euclideanHausdorffMeasure p

end RicciGeometry
