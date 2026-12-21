module

public import RicciGeometry.Comparison.BishopGromovAllK
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bishop–Gromov volume comparison in dimension one

Lecture notes, Thm 8.5(iii) (p. 46), case `n = 1`. Setting: `M` modelled on `𝔼 1`, complete,
connected, `μ` the Riemannian volume, `κ : ℝ` arbitrary. The curvature hypothesis
`Ric ≥ (n − 1) κ = 0 · κ` is vacuous in dimension one; it is kept (unused) in the main statements
so that they have the shape of the `n ≥ 2` results of `BishopGromovAllK.lean`.

* `volModel_one`: `V_κ(r) = sphereArea 1 · r = 2 r` in dimension one (`sphereArea_one`).
* `measure_eball_eq_dim_one`: `μ(B_r(p)) = ∫_θ min(c(θ), r) dσ(θ)` (polar coordinates with
  polar density `1`, `S⁰` with counting measure `σ`).
* `antitoneOn_measure_eball_div_volModel_dim_one`: `r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on
  `(0, T_κ)`;
* `measure_eball_le_volModel_dim_one`: `μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r`;
* `measure_closedEBall_le_volModel_dim_one`: `μ(B̄_r(p)) ≤ V_κ(r)` for `0 ≤ r`.

The radius conditions `κ ≤ 0 ∨ r < π / √κ` are not needed in dimension one (`V_κ(r) = 2 r` for
every `κ`); the theorems state the weaker unconditional forms where possible, and the
`n ≥ 1`-uniform statements (`…_of_one_le`) combine them with the `n ≥ 2` results.
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The area of the unit sphere `S⁰ ⊂ ℝ¹` is `2`. -/
lemma sphereArea_one : sphereArea 1 = 2 := by
  have h := InnerProductSpace.volume_ball_of_dim_odd (E := 𝔼 1) (k := 0)
    (by rw [finrank_euclideanSpace_fin]) 0 1
  rw [finrank_euclideanSpace_fin] at h
  rw [sphereArea, h]
  norm_num

/-- In dimension one the model volume does not depend on `κ`: `V_κ(r) = sphereArea 1 · r`. -/
lemma volModel_one (κ r : ℝ) : volModel 1 κ r = sphereArea 1 * r := by
  simp only [volModel, Nat.sub_self, pow_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]

/-- In dimension one, `V_κ(r) = 2 r` for every `κ`. -/
lemma volModel_one_eq_two_mul (κ r : ℝ) : volModel 1 κ r = 2 * r := by
  rw [volModel_one, sphereArea_one]

section DimOne

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M]

/-- In dimension one the polar density is `1` (empty Jacobi frame). -/
lemma polarDensity_eq_one_dim_one [CompleteSpace M] {p : M} {L : (𝔼 1) ≃L[ℝ] (𝔼 1)}
    (hL : IsOrthonormalCoord p L) {θ : 𝔼 1} (hθ : ‖θ‖ = 1) {t : ℝ} (ht : 0 < t) :
    polarDensity p L θ t = 1 := by
  rw [polarDensity_eq_jacobiDensity hL (m := 0) rfl hθ (w := Fin.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) ht]
  simp [jacobiDensity, Matrix.det_isEmpty]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] in
/-- The truncated cut time is at most the truncation radius. -/
lemma truncCutTime_le_dim_one (p : M) (θ : 𝔼 1) {r : ℝ} (hr : 0 ≤ r) :
    truncCutTime p θ r ≤ r := by
  rw [truncCutTime]
  calc (min (cutTime p θ) (ENNReal.ofReal r)).toReal ≤ (ENNReal.ofReal r).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
    _ = r := ENNReal.toReal_ofReal hr

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] in
/-- `truncCutTime p θ r = min (truncCutTime p θ R) r` for `0 ≤ r ≤ R`. -/
lemma truncCutTime_eq_min_dim_one (p : M) (θ : 𝔼 1) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    truncCutTime p θ r = min (truncCutTime p θ R) r := by
  unfold truncCutTime
  have h : min (cutTime p θ) (ENNReal.ofReal r) =
      min (min (cutTime p θ) (ENNReal.ofReal R)) (ENNReal.ofReal r) := by
    rw [min_assoc, min_eq_right (ENNReal.ofReal_le_ofReal hrR)]
  rw [h, ENNReal.toReal_min (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

variable [MeasurableSpace M] [BorelSpace M]

/-- **Polar coordinates in dimension one**: `μ(B_r(p)) = ∫_θ min(c(θ), r) dσ(θ)`. -/
lemma measure_eball_eq_dim_one [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume 1 M μ) {p : M} {L : (𝔼 1) ≃L[ℝ] (𝔼 1)}
    (hL : IsOrthonormalCoord p L) (r : ℝ) :
    μ (Metric.eball p (ENNReal.ofReal r)) =
      ∫⁻ θ : sphere (0 : 𝔼 1) 1, ENNReal.ofReal (truncCutTime p (L θ) r)
        ∂(volume : Measure (𝔼 1)).toSphere := by
  have h := measure_inter_eball_eq_polar one_pos hμ hL MeasurableSet.univ r
  rw [univ_inter] at h
  rw [h]
  refine lintegral_congr fun θ ↦ ?_
  have hθ : ‖(θ : 𝔼 1)‖ = 1 := by simp
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞)) (fun t ht ↦ by
    rw [indicator_univ, Pi.one_apply, one_mul, polarDensity_eq_one_dim_one hL hθ ht.1,
      ENNReal.ofReal_one]), setLIntegral_one, Real.volume_Ioo, sub_zero]

/-- **Dimension one, comparable radii**: `μ(B_s) ≤ (s / r) μ(B_r)` for `0 < r ≤ s`. -/
lemma measure_eball_le_div_mul_dim_one [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume 1 M μ) (p : M) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    μ (Metric.eball p (ENNReal.ofReal s)) ≤
      ENNReal.ofReal (s / r) * μ (Metric.eball p (ENNReal.ofReal r)) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  rw [measure_eball_eq_dim_one hμ hL, measure_eball_eq_dim_one hμ hL,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ ↦ ?_
  set c := truncCutTime p (L θ) s with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcs : c ≤ s := truncCutTime_le_dim_one p _ (hr.le.trans hrs)
  rw [truncCutTime_eq_min_dim_one p (L θ) hr.le hrs, ← hc,
    ← ENNReal.ofReal_mul (div_nonneg (hr.le.trans hrs) hr.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total c r with h | h
  · rw [min_eq_left h]
    have hq : 1 ≤ s / r := (one_le_div hr).2 hrs
    nlinarith
  · rw [min_eq_right h, div_mul_cancel₀ _ hr.ne']
    exact hcs

/-- **Absolute Bishop bound in dimension one** (no curvature or radius condition):
`μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r`. -/
theorem measure_eball_le_volModel_dim_one' [CompleteSpace M] [ConnectedSpace M] (κ : ℝ)
    {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ) (p : M) {r : ℝ} (hr : 0 ≤ r) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel 1 κ r) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  rw [measure_eball_eq_dim_one hμ hL]
  calc ∫⁻ θ : sphere (0 : 𝔼 1) 1, ENNReal.ofReal (truncCutTime p (L θ) r)
        ∂(volume : Measure (𝔼 1)).toSphere
      ≤ ∫⁻ _θ : sphere (0 : 𝔼 1) 1, ENNReal.ofReal r ∂(volume : Measure (𝔼 1)).toSphere :=
        lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (truncCutTime_le_dim_one p _ hr)
    _ = ENNReal.ofReal (volModel 1 κ r) := by
        rw [lintegral_const, toSphere_univ_eq, volModel_one,
          ENNReal.ofReal_mul (sphereArea_pos one_pos).le, mul_comm]

/-- **Relative volume comparison in dimension one** (no curvature or radius condition):
`r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_measure_eball_div_volModel_dim_one' [CompleteSpace M] [ConnectedSpace M]
    (κ : ℝ) {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel 1 κ r)) (Ioi 0) := by
  intro r (hr : 0 < r) s (hs : 0 < s) hrs
  simp only
  have hA := sphereArea_pos (n := 1) one_pos
  have hq : 0 < s / r := div_pos hs hr
  have hV : ENNReal.ofReal (volModel 1 κ s) =
      ENNReal.ofReal (s / r) * ENNReal.ofReal (volModel 1 κ r) := by
    rw [← ENNReal.ofReal_mul hq.le, volModel_one, volModel_one]
    congr 1
    field_simp
  rw [hV]
  calc μ (Metric.eball p (ENNReal.ofReal s)) /
        (ENNReal.ofReal (s / r) * ENNReal.ofReal (volModel 1 κ r))
      ≤ ENNReal.ofReal (s / r) * μ (Metric.eball p (ENNReal.ofReal r)) /
        (ENNReal.ofReal (s / r) * ENNReal.ofReal (volModel 1 κ r)) :=
        ENNReal.div_le_div_right (measure_eball_le_div_mul_dim_one hμ p hr hrs) _
    _ = μ (Metric.eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel 1 κ r) :=
        ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top

/-- **Relative volume comparison (Bishop–Gromov), `n = 1`, every `κ`.** Under the (vacuous)
`Ric ≥ 0 · κ`, `r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, T_κ)`. -/
theorem antitoneOn_measure_eball_div_volModel_dim_one [CompleteSpace M] [ConnectedSpace M]
    {κ : ℝ} (_hRic : RicciGE 1 M (0 * κ)) {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ)
    (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel 1 κ r)) {r | 0 < r ∧ (κ ≤ 0 ∨ r < π / √κ)} :=
  (antitoneOn_measure_eball_div_volModel_dim_one' κ hμ p).mono fun _ hr ↦ hr.1

/-- **Absolute Bishop bound, `n = 1`, every `κ`.** Under the (vacuous) `Ric ≥ 0 · κ`:
`μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r` with `κ ≤ 0` or `r ≤ π / √κ`. -/
theorem measure_eball_le_volModel_dim_one [CompleteSpace M] [ConnectedSpace M] {κ : ℝ}
    (_hRic : RicciGE 1 M (0 * κ)) {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ) (p : M)
    {r : ℝ} (hr : 0 ≤ r) (_hrκ : κ ≤ 0 ∨ r ≤ π / √κ) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel 1 κ r) :=
  measure_eball_le_volModel_dim_one' κ hμ p hr

/-- **Absolute Bishop bound, closed balls, `n = 1`, every `κ`.** Under the (vacuous)
`Ric ≥ 0 · κ`: `μ(B̄_r(p)) ≤ V_κ(r)` for `0 ≤ r` with `κ ≤ 0` or `r < π / √κ`. -/
theorem measure_closedEBall_le_volModel_dim_one [CompleteSpace M] [ConnectedSpace M] {κ : ℝ}
    (_hRic : RicciGE 1 M (0 * κ)) {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ) (p : M)
    {r : ℝ} (hr : 0 ≤ r) (_hrκ : κ ≤ 0 ∨ r < π / √κ) :
    μ (Metric.closedEBall p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel 1 κ r) := by
  have ht : Tendsto (fun s ↦ ENNReal.ofReal (volModel 1 κ s)) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal (volModel 1 κ r))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_volModel 1 κ)).tendsto r).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : r < s)
  refine (measure_mono fun x hx ↦ ?_).trans
    (measure_eball_le_volModel_dim_one' κ hμ p (hr.trans hs.le))
  exact lt_of_le_of_lt (Metric.mem_closedEBall.mp hx)
    ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs)).2 hs)

end DimOne

/-! ### Uniform statements for `n ≥ 1` -/

section Uniform

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [MeasurableSpace M] [BorelSpace M]

/-- `((m + 1 : ℕ) : ℝ) - 1 = m`. -/
lemma natCast_add_one_sub_one_mul (m : ℕ) (κ : ℝ) :
    (((m + 1 : ℕ) : ℝ) - 1) * κ = (m : ℝ) * κ := by
  push_cast; ring

/-- **Relative volume comparison (Bishop–Gromov), all `n ≥ 1`, every `κ`.** Under
`Ric ≥ (n − 1) κ`, `r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, T_κ)`. -/
theorem antitoneOn_measure_eball_div_volModel_of_one_le [CompleteSpace M] [ConnectedSpace M]
    (hn : 1 ≤ n) {κ : ℝ} (hRic : RicciGE n M (((n : ℝ) - 1) * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel n κ r)) {r | 0 < r ∧ (κ ≤ 0 ∨ r < π / √κ)} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [natCast_add_one_sub_one_mul] at hRic
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (antitoneOn_measure_eball_div_volModel_dim_one' κ hμ p).mono fun _ hr ↦ hr.1
  · exact antitoneOn_measure_eball_div_volModel_anyK hm hRic hμ p

/-- **Absolute Bishop bound, all `n ≥ 1`, every `κ`.** Under `Ric ≥ (n − 1) κ`:
`μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r` with `κ ≤ 0` or `r ≤ π / √κ`. -/
theorem measure_eball_le_volModel_of_one_le [CompleteSpace M] [ConnectedSpace M]
    (hn : 1 ≤ n) {κ : ℝ} (hRic : RicciGE n M (((n : ℝ) - 1) * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {r : ℝ} (hr : 0 ≤ r)
    (hrκ : κ ≤ 0 ∨ r ≤ π / √κ) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel n κ r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [natCast_add_one_sub_one_mul] at hRic
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact measure_eball_le_volModel_dim_one' κ hμ p hr
  · exact measure_eball_le_volModel_anyK hm hRic hμ p hr hrκ

end Uniform

end RicciGeometry
