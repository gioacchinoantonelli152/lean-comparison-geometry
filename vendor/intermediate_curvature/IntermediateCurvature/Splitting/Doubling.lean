module

public import IntermediateCurvature.Conditional.BGDischarge

/-!
# Volume doubling for all `n ≥ 1`

Setting: complete, connected Riemannian `n`-manifold `M`, `n ≥ 1`, `μ` the
Riemannian volume, `Ric ≥ -κ` with `κ ≥ 0`.

* `measure_eball_le_of_dim_one`: for `n = 1`, `μ(B_{ρ₂}(x)) ≤ (ρ₂/ρ₁) μ(B_{ρ₁}(x))` for
  `0 < ρ₁ ≤ ρ₂` (no curvature hypothesis). Proof: polar formula `measure_inter_eball_eq_polar`
  with `S⁰` and polar density `1` (`polarDensity_eq_jacobiDensity` with the empty frame, whose
  Gram determinant is `1`), so `μ(B_ρ) = ∫_θ min(c(θ), ρ) dσ(θ)`, and
  `min(c, ρ₂) ≤ (ρ₂/ρ₁) min(c, ρ₁)`.
* `measure_eball_le_mul_pow`: comparable radii for all `n ≥ 1`,
  `μ(B_{ρ₂}) ≤ bgDoublingConst n · (ρ₂/ρ₁)ⁿ · μ(B_{ρ₁})` if `κ ρ₂² ≤ 1`
  (`n ≥ 2`: `Conditional.bgCompareInput` with `Λ = 1`).
* **`measure_eball_le_doubling`**: `μ(B_{2ρ}) ≤ splitDoubling n · μ(B_ρ)` if `κ (2ρ)² ≤ 1`.

The constants `bgDoublingConst n = max (bgCompareConst n 1) 1` and
`splitDoubling n = bgDoublingConst n · 2ⁿ` depend only on `n` (universe-free).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The comparable-radii constant for all `n ≥ 1`: `max (bgCompareConst n 1) 1`. -/
def bgDoublingConst (n : ℕ) : ℝ := max (Conditional.bgCompareConst n 1) 1

/-- The doubling constant: `bgDoublingConst n · 2ⁿ`. -/
def splitDoubling (n : ℕ) : ℝ := bgDoublingConst n * 2 ^ n

theorem one_le_bgDoublingConst (n : ℕ) : 1 ≤ bgDoublingConst n := le_max_right _ _

theorem bgDoublingConst_pos (n : ℕ) : 0 < bgDoublingConst n :=
  zero_lt_one.trans_le (one_le_bgDoublingConst n)

theorem splitDoubling_pos (n : ℕ) : 0 < splitDoubling n := by
  unfold splitDoubling
  have := bgDoublingConst_pos n
  positivity

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- `truncCutTime p θ r = min (truncCutTime p θ R) r` for `0 ≤ r ≤ R` (any `n`). -/
lemma truncCutTime_eq_min_of_le (p : M) (θ : 𝔼 n) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    truncCutTime p θ r = min (truncCutTime p θ R) r := by
  unfold truncCutTime
  have h : min (cutTime p θ) (ENNReal.ofReal r) =
      min (min (cutTime p θ) (ENNReal.ofReal R)) (ENNReal.ofReal r) := by
    rw [min_assoc, min_eq_right (ENNReal.ofReal_le_ofReal hrR)]
  rw [h, ENNReal.toReal_min (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- In dimension one the polar density is `1` (empty Jacobi frame). -/
lemma polarDensity_eq_one_of_dim_one [CompleteSpace M] (hn : n = 1) {p : M}
    {L : (𝔼 n) ≃L[ℝ] (𝔼 n)} (hL : IsOrthonormalCoord p L) {θ : 𝔼 n} (hθ : ‖θ‖ = 1) {t : ℝ}
    (ht : 0 < t) : polarDensity p L θ t = 1 := by
  rw [polarDensity_eq_jacobiDensity hL (m := 0) hn hθ (w := Fin.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) ht]
  simp [jacobiDensity, Matrix.det_isEmpty]

variable [MeasurableSpace M] [BorelSpace M]

/-- Dimension one: `μ(B_ρ(p)) = ∫_θ min(c(θ), ρ) dσ(θ)`. -/
lemma measure_eball_eq_of_dim_one [CompleteSpace M] [ConnectedSpace M] (hn : n = 1)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {p : M} {L : (𝔼 n) ≃L[ℝ] (𝔼 n)}
    (hL : IsOrthonormalCoord p L) (ρ : ℝ) :
    μ (Metric.eball p (ENNReal.ofReal ρ)) =
      ∫⁻ θ : sphere (0 : 𝔼 n) 1, ENNReal.ofReal (truncCutTime p (L θ) ρ)
        ∂(volume : Measure (𝔼 n)).toSphere := by
  have h := measure_inter_eball_eq_polar (by omega) hμ hL MeasurableSet.univ ρ
  rw [univ_inter] at h
  rw [h]
  refine lintegral_congr fun θ ↦ ?_
  have hθ : ‖(θ : 𝔼 n)‖ = 1 := by simp
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞)) (fun t ht ↦ by
    rw [indicator_univ, Pi.one_apply, one_mul, polarDensity_eq_one_of_dim_one hn hL hθ ht.1,
      ENNReal.ofReal_one]), setLIntegral_one, Real.volume_Ioo, sub_zero]

/-- **Dimension one, comparable radii**: `μ(B_{ρ₂}) ≤ (ρ₂/ρ₁) μ(B_{ρ₁})` for `0 < ρ₁ ≤ ρ₂`. -/
theorem measure_eball_le_of_dim_one [CompleteSpace M] [ConnectedSpace M] (hn : n = 1)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (x : M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁)
    (h₁₂ : ρ₁ ≤ ρ₂) :
    μ (Metric.eball x (ENNReal.ofReal ρ₂)) ≤
      ENNReal.ofReal (ρ₂ / ρ₁) * μ (Metric.eball x (ENNReal.ofReal ρ₁)) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := n) x
  rw [measure_eball_eq_of_dim_one hn hμ hL, measure_eball_eq_of_dim_one hn hμ hL,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ ↦ ?_
  have hq : 1 ≤ ρ₂ / ρ₁ := (one_le_div h₁).2 h₁₂
  set c := truncCutTime x (L θ) ρ₂ with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc2 : c ≤ ρ₂ := by
    rw [hc, truncCutTime]
    calc (min (cutTime x (L θ)) (ENNReal.ofReal ρ₂)).toReal ≤ (ENNReal.ofReal ρ₂).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
      _ = ρ₂ := ENNReal.toReal_ofReal (h₁.le.trans h₁₂)
  rw [truncCutTime_eq_min_of_le x (L θ) h₁.le h₁₂, ← hc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total c ρ₁ with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h, div_mul_cancel₀ _ h₁.ne']
    exact hc2

/-- **Comparable radii, all `n ≥ 1`.** Under `Ric ≥ -κ`, `κ ≥ 0`, for `0 < ρ₁ ≤ ρ₂` with
`κ ρ₂² ≤ 1`: `μ(B_{ρ₂}(x)) ≤ bgDoublingConst n · (ρ₂/ρ₁)ⁿ · μ(B_{ρ₁}(x))`. -/
theorem measure_eball_le_mul_pow [CompleteSpace M] [ConnectedSpace M] (hn : 1 ≤ n)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-κ)) (x : M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂)
    (hκρ : κ * ρ₂ ^ 2 ≤ 1) :
    μ (Metric.eball x (ENNReal.ofReal ρ₂)) ≤
      ENNReal.ofReal (bgDoublingConst n * (ρ₂ / ρ₁) ^ n) *
        μ (Metric.eball x (ENNReal.ofReal ρ₁)) := by
  have hq : 0 ≤ (ρ₂ / ρ₁) ^ n := pow_nonneg (div_nonneg (h₁.le.trans h₁₂) h₁.le) n
  rcases eq_or_lt_of_le hn with h | h
  · have h1 := measure_eball_le_of_dim_one h.symm hμ x h₁ h₁₂
    refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    subst h
    rw [pow_one]
    have := one_le_bgDoublingConst 1
    nlinarith [div_nonneg (h₁.le.trans h₁₂) h₁.le]
  · have hB := ((Conditional.bgCompareInput.{u} n h 1 zero_le_one).2 M μ hμ κ hκ hRic x ρ₁ ρ₂
      h₁ h₁₂ hκρ)
    refine (measure_mono Metric.eball_subset_closedEBall).trans
      (hB.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq

/-- **Volume doubling** (S0): under `Ric ≥ -κ`, `κ ≥ 0`, `κ (2ρ)² ≤ 1`, `ρ > 0`:
`μ(B_{2ρ}(x)) ≤ splitDoubling n · μ(B_ρ(x))`, for all `n ≥ 1`. -/
theorem measure_eball_le_doubling [CompleteSpace M] [ConnectedSpace M] (hn : 1 ≤ n)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {κ ρ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-κ)) (hρ : 0 < ρ) (hκρ : κ * (2 * ρ) ^ 2 ≤ 1) (x : M) :
    μ (Metric.eball x (ENNReal.ofReal (2 * ρ))) ≤
      ENNReal.ofReal (splitDoubling n) * μ (Metric.eball x (ENNReal.ofReal ρ)) := by
  have h := measure_eball_le_mul_pow hn hμ hκ hRic x hρ (by linarith) hκρ
  rwa [mul_div_assoc, div_self hρ.ne', mul_one] at h

end IntermediateCurvature
