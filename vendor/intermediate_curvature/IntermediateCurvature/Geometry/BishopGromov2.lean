module

public import IntermediateCurvature.Geometry.BishopGromov
public import IntermediateCurvature.Geometry.VolumeRatio

/-!
# Bishop–Gromov, part 2: volume comparison for balls

Setting: `M` modelled on `𝓘(ℝ, 𝔼 (m + 1))`, `m > 0`, complete, connected, distance = Riemannian
distance, `μ` the Riemannian volume, `Ric ≥ m κ` with `κ ≤ 0` (`RicciGE (m + 1) M (m * κ)`).

* `measure_eball_eq_polar_integral`: `μ(B_r(p)) = ∫⁻_θ ofReal (∫₀^r 1_{t < c θ} J θ t dt) dσ(θ)` for
  `0 < r ≤ R`, with `c θ = truncCutTime p (L θ) R` and `J = polarDensity p L`;
* **`antitoneOn_measure_eball_div_volModel`** (relative volume comparison, Bishop–Gromov):
  `r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, ∞)`;
* **`measure_eball_le_volModel`** (absolute Bishop bound): `μ(B_r(p)) ≤ V_κ(r)`;
* **`measure_closedEBall_le_volModel`**: `μ(B̄_r(p)) ≤ V_κ(r)` (continuity of `V_κ`);
* **`measure_closedEBall_le_mul_measure_eball`**: comparable radii,
  `μ(B̄_{ρ₂}) ≤ (V_κ(2ρ₂)/V_κ(ρ₁)) μ(B_{ρ₁})` for `0 < ρ₁ ≤ ρ₂`.

Here `V_κ(r) = volModel (m + 1) κ r` and balls are `Metric.eball`/`Metric.closedEBall` with
radius `ENNReal.ofReal r`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Real-analysis helpers -/

/-- `∫⁻_{(0,r)} ofReal f = ofReal (∫₀^r f)` for `f` continuous and nonnegative on `(0, r)`. -/
lemma lintegral_Ioo_ofReal_eq {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    (hf0 : ∀ t ∈ Ioo 0 r, 0 ≤ f t) :
    ∫⁻ t in Ioo 0 r, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in (0 : ℝ)..r, f t) := by
  rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hf0)

/-- `∫⁻_{(0, min c r)} ofReal J = ofReal (∫₀^r 1_{t < c} J t dt)` for `J` continuous and
nonnegative on `(0, ∞)`. -/
lemma lintegral_Ioo_min_eq {J : ℝ → ℝ} (hJ : Continuous J) (hJ0 : ∀ t, 0 < t → 0 ≤ J t)
    (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ t in Ioo 0 (min c r), ENNReal.ofReal (J t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..r, (Iio c).indicator J t) := by
  have hint : IntegrableOn ((Iio c).indicator J) (Ioc 0 r) :=
    ((hJ.integrableOn_Icc (a := 0) (b := r)).mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Iio
  rw [intervalIntegral.integral_of_le hr, ofReal_integral_eq_lintegral_ofReal hint]
  swap
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
    by_cases htc : t ∈ Iio c
    · simp only [Pi.zero_apply, indicator_of_mem htc]; exact hJ0 t ht.1
    · simp only [Pi.zero_apply, indicator_of_notMem htc, le_refl]
  have h1 : ∀ t, ENNReal.ofReal ((Iio c).indicator J t) =
      (Iio c).indicator (fun t ↦ ENNReal.ofReal (J t)) t := fun t ↦ by
    by_cases htc : t ∈ Iio c
    · rw [indicator_of_mem htc, indicator_of_mem htc]
    · rw [indicator_of_notMem htc, indicator_of_notMem htc, ENNReal.ofReal_zero]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  refine setLIntegral_congr ?_
  have h2 : Ioo 0 (min c r) = Ioo (0 : ℝ) r ∩ Iio c := by
    ext t; simp only [mem_Ioo, mem_inter_iff, mem_Iio, lt_min_iff]; tauto
  rw [h2, inter_comm (Iio c)]
  exact (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := r)).inter EventuallyEqSet.rfl

/-- The model volume is continuous in the radius. -/
lemma continuous_volModel (n : ℕ) (κ : ℝ) : Continuous (volModel n κ) := by
  unfold volModel
  exact continuous_const.mul (intervalIntegral.continuous_primitive
    (fun a b ↦ ((continuous_sn κ).pow (n - 1)).intervalIntegrable a b) 0)

/-- Total mass of the sphere measure: `σ(S^{n-1}) = sphereArea n`. -/
lemma toSphere_univ_eq (n : ℕ) :
    (volume : Measure (𝔼 n)).toSphere univ = ENNReal.ofReal (sphereArea n) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, sphereArea,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-! ### Volume comparison -/

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
lemma truncCutTime_le (p : M) (θ : 𝔼 (m + 1)) {R : ℝ} (hR : 0 ≤ R) :
    truncCutTime p θ R ≤ R := by
  unfold truncCutTime
  calc (min (cutTime p θ) (ENNReal.ofReal R)).toReal ≤ (ENNReal.ofReal R).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
    _ = R := ENNReal.toReal_ofReal hR

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
lemma truncCutTime_eq_min (p : M) (θ : 𝔼 (m + 1)) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    truncCutTime p θ r = min (truncCutTime p θ R) r := by
  unfold truncCutTime
  have h : min (cutTime p θ) (ENNReal.ofReal r) =
      min (min (cutTime p θ) (ENNReal.ofReal R)) (ENNReal.ofReal r) := by
    rw [min_assoc, min_eq_right (ENNReal.ofReal_le_ofReal hrR)]
  rw [h, ENNReal.toReal_min (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

theorem continuous_polarDensity [CompleteSpace M] (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)))
    (θ : 𝔼 (m + 1)) : Continuous (polarDensity p L θ) := by
  unfold polarDensity
  exact (continuous_pow _).mul ((continuous_orthoJac p L).comp (continuous_id.smul continuous_const))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
lemma polarDensity_nonneg (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))) (θ : 𝔼 (m + 1)) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ polarDensity p L θ t :=
  mul_nonneg (pow_nonneg ht _) (orthoJac_nonneg p L _)

variable [MeasurableSpace M] [BorelSpace M]

/-- Polar formula for balls (BG4 with `A = univ`). -/
theorem measure_eball_eq_polar' [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) (r : ℝ) :
    μ (Metric.eball p (ENNReal.ofReal r)) =
      ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) r),
        ENNReal.ofReal (polarDensity p L θ t)) ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
  have h := measure_inter_eball_eq_polar (Nat.add_one_pos m) hμ hL MeasurableSet.univ r
  rw [univ_inter] at h
  rw [h]
  refine lintegral_congr fun θ ↦ lintegral_congr fun t ↦ ?_
  rw [indicator_univ, Pi.one_apply, one_mul]

/-- Polar formula for balls in the form of BG2: for `0 < r ≤ R`,
`μ(B_r(p)) = ∫⁻_θ ofReal (∫₀^r 1_{t < c θ} J θ t dt)`, `c θ = truncCutTime p (L θ) R`. -/
theorem measure_eball_eq_polar_integral [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    μ (Metric.eball p (ENNReal.ofReal r)) =
      ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, ENNReal.ofReal (∫ t in (0 : ℝ)..r,
        (Iio (truncCutTime p (L θ) R)).indicator (polarDensity p L θ) t)
        ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
  rw [measure_eball_eq_polar' hμ hL r]
  refine lintegral_congr fun θ ↦ ?_
  rw [truncCutTime_eq_min p (L θ) hr hrR]
  exact lintegral_Ioo_min_eq (continuous_polarDensity p L θ)
    (fun t ht ↦ polarDensity_nonneg p L θ ht.le) _ hr

/-- **Relative volume comparison (Bishop–Gromov).** Under `Ric ≥ m κ`, `κ ≤ 0`, the ratio
`r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_measure_eball_div_volModel [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel (m + 1) κ r)) (Ioi 0) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  intro r hr s hs hrs
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  set c : sphere (0 : 𝔼 (m + 1)) 1 → ℝ := fun θ ↦ truncCutTime p (L θ) s with hc
  have hcs : ∀ θ, min (c θ) s = c θ := fun θ ↦ min_eq_left (truncCutTime_le p _ hs0)
  have hθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ‖(θ : 𝔼 (m + 1))‖ = 1 := fun θ ↦ by simp
  have hA := antitoneOn_polar_ratio_volModel (volume : Measure (𝔼 (m + 1))).toSphere
    (Nat.add_one_pos m) (κ := κ) (R := s) (J := fun θ ↦ polarDensity p L θ) (c := c)
    (fun t ht ↦ sn_pos_of_nonpos hκ ht.1)
    (fun θ ↦ (continuous_polarDensity p L θ).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun θ t ht ↦ polarDensity_nonneg p L θ ht.1.le)
    (fun θ ↦ by
      rw [hcs θ, Nat.add_sub_cancel]
      exact (polarDensity_comparison hm hRic hL (hθ θ) s).2.1)
  have h := hA ⟨hr, hrs⟩ ⟨hs, le_rfl⟩ hrs
  simp only at h
  rwa [← measure_eball_eq_polar_integral hμ hL hr.le hrs,
    ← measure_eball_eq_polar_integral hμ hL hs0 le_rfl] at h

/-- **Absolute Bishop bound.** Under `Ric ≥ m κ`, `κ ≤ 0`: `μ(B_r(p)) ≤ V_κ(r)` for `r ≥ 0`. -/
theorem measure_eball_le_volModel [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 ≤ r) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel (m + 1) κ r) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ‖(θ : 𝔼 (m + 1))‖ = 1 := fun θ ↦ by simp
  have hsn0 : ∀ t ∈ Ioo 0 r, 0 ≤ sn κ t ^ m := fun t ht ↦ pow_nonneg (sn_pos_of_nonpos hκ ht.1).le _
  rw [measure_eball_eq_polar' hμ hL r]
  calc ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) r),
        ENNReal.ofReal (polarDensity p L θ t)) ∂(volume : Measure (𝔼 (m + 1))).toSphere
      ≤ ∫⁻ _θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 r, ENNReal.ofReal (sn κ t ^ m))
          ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        refine lintegral_mono fun θ ↦ ?_
        have hle := (polarDensity_comparison hm hRic hL (hθ θ) r).2.2
        calc ∫⁻ t in Ioo 0 (truncCutTime p (L θ) r), ENNReal.ofReal (polarDensity p L θ t)
            ≤ ∫⁻ t in Ioo 0 (truncCutTime p (L θ) r), ENNReal.ofReal (sn κ t ^ m) :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal (hle t ht)
          _ ≤ ∫⁻ t in Ioo 0 r, ENNReal.ofReal (sn κ t ^ m) :=
              lintegral_mono_set (Ioo_subset_Ioo_right (truncCutTime_le p _ hr))
    _ = ENNReal.ofReal (volModel (m + 1) κ r) := by
        rw [lintegral_const, toSphere_univ_eq,
          lintegral_Ioo_ofReal_eq (f := fun t ↦ sn κ t ^ m) ((continuous_sn κ).pow m) hr hsn0, volModel,
          Nat.add_sub_cancel, ENNReal.ofReal_mul (sphereArea_pos (Nat.add_one_pos m)).le, mul_comm]

/-- **Absolute Bishop bound, closed balls.** Under `Ric ≥ m κ`, `κ ≤ 0`: `μ(B̄_r(p)) ≤ V_κ(r)`. -/
theorem measure_closedEBall_le_volModel [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 ≤ r) :
    μ (Metric.closedEBall p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel (m + 1) κ r) := by
  have ht : Tendsto (fun s ↦ ENNReal.ofReal (volModel (m + 1) κ s)) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal (volModel (m + 1) κ r))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_volModel (m + 1) κ)).tendsto r).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : r < s)
  refine (measure_mono fun x hx ↦ ?_).trans
    (measure_eball_le_volModel hm hκ hRic hμ p (hr.trans hs.le))
  exact lt_of_le_of_lt (Metric.mem_closedEBall.mp hx)
    ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs)).2 hs)

/-- **Bishop–Gromov at comparable radii.** Under `Ric ≥ m κ`, `κ ≤ 0`, for `0 < ρ₁ ≤ ρ₂`:
`μ(B̄_{ρ₂}(p)) ≤ (V_κ(2ρ₂) / V_κ(ρ₁)) μ(B_{ρ₁}(p))`. -/
theorem measure_closedEBall_le_mul_measure_eball [CompleteSpace M] [ConnectedSpace M]
    (hm : 0 < m) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) :
    μ (Metric.closedEBall p (ENNReal.ofReal ρ₂)) ≤
      ENNReal.ofReal (volModel (m + 1) κ (2 * ρ₂) / volModel (m + 1) κ ρ₁) *
        μ (Metric.eball p (ENNReal.ofReal ρ₁)) := by
  have h₂ : 0 < ρ₂ := h₁.trans_le h₁₂
  have hV1 := volModel_pos (Nat.add_one_pos m) hκ h₁
  have hV2 := volModel_pos (Nat.add_one_pos m) hκ (by linarith : (0 : ℝ) < 2 * ρ₂)
  have hsub : Metric.closedEBall p (ENNReal.ofReal ρ₂) ⊆ Metric.eball p (ENNReal.ofReal (2 * ρ₂)) :=
    fun x hx ↦ lt_of_le_of_lt (Metric.mem_closedEBall.mp hx)
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hA := antitoneOn_measure_eball_div_volModel hm hκ hRic hμ p (show ρ₁ ∈ Ioi 0 from h₁)
    (show 2 * ρ₂ ∈ Ioi 0 by simp only [mem_Ioi]; linarith) (by linarith)
  simp only at hA
  have ha0 : ENNReal.ofReal (volModel (m + 1) κ (2 * ρ₂)) ≠ 0 := (ENNReal.ofReal_pos.2 hV2).ne'
  rw [ENNReal.div_le_iff ha0 ENNReal.ofReal_ne_top] at hA
  refine (measure_mono hsub).trans (hA.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos hV1, div_eq_mul_inv, div_eq_mul_inv]
  ring

end IntermediateCurvature
