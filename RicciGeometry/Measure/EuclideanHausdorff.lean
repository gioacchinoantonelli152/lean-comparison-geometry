module

public import RicciGeometry.Measure.Isodiametric
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# The normalized Hausdorff measure of `ℝⁿ` is Lebesgue measure

Lecture notes, Proposition 6.5(1), Euclidean part (`Hⁿ_E = Lⁿ`): on `ℝⁿ = EuclideanSpace ℝ (Fin n)`
the normalized Hausdorff measure `Hⁿ = ω_n 2^{-n} μH[n]` of Definition 6.1 is Lebesgue measure
(`hausdorffMeasureNotes_eq_volume`). Equivalently, the nonconstructive scalar defining Mathlib's
Euclidean Hausdorff measure `μHE[n]` is `ω_n 2^{-n}`
(`addHaarScalarFactor_volume_hausdorffMeasure`), and `μHE[n] = Hⁿ` on every extended metric space
(`euclideanHausdorffMeasure_eq_hausdorffMeasureNotes`); this settles the TODO of
`Mathlib/Geometry/Euclidean/Volume/Measure.lean` for the integer dimension `n`.

Route.
* `Lⁿ ≤ Hⁿ` on every set (`volume_le_hausdorffMeasureNotes`): the isodiametric inequality
  `Lⁿ(E) ≤ ω_n 2^{-n} (diam E)ⁿ` (`Isodiametric.lean`) and `le_hausdorffMeasure`.
* `Hⁿ(B) ≤ Lⁿ(B)` for the open unit ball `B` (`hausdorffMeasureNotes_ball_le`): for every
  `δ`, Besicovitch's covering theorem gives disjoint closed balls of radii `< δ` inside `B`
  covering `B` up to an `Lⁿ`-null set; `μH[n]` is a multiple of `Lⁿ` (uniqueness of Haar measure),
  so the remainder is `μH[n]`-null, and `ω_n 2^{-n} (diam B̄_r)ⁿ ≤ ω_n rⁿ = Lⁿ(B̄_r)`.
* Both measures are Haar measures, so equality on `B` gives equality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem ofReal_hausdorffNormalization_ne_zero (n : ℕ) :
    ENNReal.ofReal (hausdorffNormalization n) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (hausdorffNormalization_pos (Nat.cast_nonneg n))).ne'

/-- **Isodiametric inequality**, normalized form: `Lⁿ(E) ≤ ω_n 2^{-n} (diam E)ⁿ`. -/
theorem volume_le_hausdorffNormalization_mul_ediam_rpow {n : ℕ} (hn : 0 < n) (E : Set (𝔼 n)) :
    volume E ≤ ENNReal.ofReal (hausdorffNormalization n) * ediam E ^ (n : ℝ) := by
  refine (volume_le_unitBallVolume_mul_ediam_div_two_pow hn E).trans_eq ?_
  rw [hausdorffNormalization, ENNReal.ofReal_mul (unitBallVolume_pos (Nat.cast_nonneg n)).le,
    mul_assoc]
  congr 1
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.rpow_natCast, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_comm]

/-- `Lⁿ ≤ Hⁿ` on every subset of `ℝⁿ` (`n ≥ 1`). -/
theorem volume_le_hausdorffMeasureNotes {n : ℕ} (hn : 0 < n) (A : Set (𝔼 n)) :
    volume A ≤ hausdorffMeasureNotes n A := by
  set κ := ENNReal.ofReal (hausdorffNormalization n)
  have hκ0 : κ ≠ 0 := ofReal_hausdorffNormalization_ne_zero n
  have hκt : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : (κ⁻¹ • volume : Measure (𝔼 n)) ≤ μH[n] := by
    refine le_hausdorffMeasure _ _ 1 one_pos fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    calc κ⁻¹ * volume s ≤ κ⁻¹ * (κ * ediam s ^ (n : ℝ)) := by
          gcongr
          exact volume_le_hausdorffNormalization_mul_ediam_rpow hn s
      _ = ediam s ^ (n : ℝ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
  have hA := Measure.le_iff'.1 hle A
  rw [smul_apply, smul_eq_mul] at hA
  rw [hausdorffMeasureNotes_apply_eq]
  calc volume A = κ * (κ⁻¹ * volume A) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκt, one_mul]
    _ ≤ κ * μH[n] A := by gcongr

theorem ediam_closedBall_le_ofReal {n : ℕ} (x : 𝔼 n) (r : ℝ) :
    ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) :=
  ediam_le_of_forall_dist_le fun y hy z hz ↦ by
    have := dist_triangle_right y z x
    rw [mem_closedBall] at hy hz
    linarith

/-- `(diam B̄_ρ(x))ⁿ ≤ (ω_n 2^{-n})⁻¹ Lⁿ(B̄_ρ(x))`. -/
theorem ediam_closedBall_rpow_le {n : ℕ} (hn : 0 < n) (x : 𝔼 n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ediam (closedBall x ρ) ^ (n : ℝ) ≤
      (ENNReal.ofReal (hausdorffNormalization n))⁻¹ * volume (closedBall x ρ) := by
  set κ := ENNReal.ofReal (hausdorffNormalization n)
  have hκ0 : κ ≠ 0 := ofReal_hausdorffNormalization_ne_zero n
  have hκt : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : κ * ediam (closedBall x ρ) ^ (n : ℝ) ≤ volume (closedBall x ρ) := by
    calc κ * ediam (closedBall x ρ) ^ (n : ℝ) ≤ κ * ENNReal.ofReal (2 * ρ) ^ (n : ℝ) := by
          gcongr
          exact ediam_closedBall_le_ofReal x ρ
      _ = volume (closedBall x ρ) := by
        rw [volume_closedBall_eq_unitBallVolume hn, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hρ,
          ← ENNReal.ofReal_mul (hausdorffNormalization_pos (Nat.cast_nonneg n)).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hausdorffNormalization, Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_pow]
        field_simp
  calc ediam (closedBall x ρ) ^ (n : ℝ) = κ⁻¹ * (κ * ediam (closedBall x ρ) ^ (n : ℝ)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
    _ ≤ κ⁻¹ * volume (closedBall x ρ) := by gcongr

/-- Lebesgue-null sets of `ℝⁿ` are `μH[n]`-null (both are Haar measures). -/
theorem hausdorffMeasure_eq_zero_of_volume_eq_zero {n : ℕ} {N : Set (𝔼 n)}
    (hN : volume N = 0) : (μH[n] : Measure (𝔼 n)) N = 0 := by
  have h := isAddLeftInvariant_eq_smul (volume : Measure (𝔼 n)) (μH[n] : Measure (𝔼 n))
  rw [h] at hN
  simpa [addHaarScalarFactor_volume_hausdorffMeasure_ne_zero] using hN

/-- `Hⁿ(B) ≤ Lⁿ(B)` for the open unit ball `B` of `ℝⁿ` (Besicovitch covering). -/
theorem hausdorffMeasureNotes_ball_le {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (hausdorffNormalization n) * μH[n] (ball (0 : 𝔼 n) 1) ≤
      volume (ball (0 : 𝔼 n) 1) := by
  set U := ball (0 : 𝔼 n) 1 with hU
  set κ := ENNReal.ofReal (hausdorffNormalization n)
  have hκ0 : κ ≠ 0 := ofReal_hausdorffNormalization_ne_zero n
  have hκt : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR : ∀ k : ℕ, ∀ x ∈ U, 0 < min (1 / ((k : ℝ) + 1)) (1 - ‖x‖) := fun k x hx ↦
    lt_min (by positivity) (by rw [hU, mem_ball_zero_iff] at hx; linarith)
  have hf : ∀ x ∈ U, ∀ δ > 0, (Ioi (0 : ℝ) ∩ Ioo 0 δ).Nonempty := fun x _ δ hδ ↦
    ⟨δ / 2, by simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; exact ⟨by linarith, by linarith,
      by linarith⟩⟩
  choose t r ht_count ht_sub ht_r ht_null ht_disj using fun k : ℕ ↦
    Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure (𝔼 n))
      (fun _ ↦ Ioi (0 : ℝ)) U hf (fun x ↦ min (1 / ((k : ℝ) + 1)) (1 - ‖x‖)) (hR k)
  have hr : ∀ k, ∀ x ∈ t k, 0 < r k x ∧ r k x < min (1 / ((k : ℝ) + 1)) (1 - ‖x‖) :=
    fun k x hx ↦ (ht_r k x hx).2
  have hsub : ∀ k, ∀ x ∈ t k, closedBall x (r k x) ⊆ U := by
    intro k x hx y hy
    have h2 : r k x < 1 - ‖x‖ := (hr k x hx).2.trans_le (min_le_right _ _)
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [hU, mem_ball_zero_iff]
    have := norm_add_le (y - x) x
    rw [sub_add_cancel] at this
    linarith
  set V := ⋂ k, ⋃ x ∈ t k, closedBall x (r k x)
  have hUV : volume (U \ V) = 0 := by
    rw [sdiff_iInter]
    exact measure_iUnion_null fun k ↦ ht_null k
  have hμU : (μH[n] : Measure (𝔼 n)) U ≤ μH[n] V :=
    calc (μH[n] : Measure (𝔼 n)) U ≤ μH[n] ((U \ V) ∪ V) := measure_mono (subset_sdiff_union U V)
      _ ≤ μH[n] (U \ V) + μH[n] V := measure_union_le _ _
      _ = μH[n] V := by rw [hausdorffMeasure_eq_zero_of_volume_eq_zero hUV, zero_add]
  have hcount : ∀ k, Countable (t k) := fun k ↦ (ht_count k).to_subtype
  have hV : (μH[n] : Measure (𝔼 n)) V ≤
      liminf (fun k ↦ ∑' x : t k, ediam (closedBall (x : 𝔼 n) (r k x)) ^ (n : ℝ)) atTop := by
    refine hausdorffMeasure_le_liminf_tsum (n : ℝ) V
      (fun k : ℕ ↦ ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)))) ?_
      (fun k (x : t k) ↦ closedBall (x : 𝔼 n) (r k x)) ?_ ?_
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
    · refine Eventually.of_forall fun k x ↦ (ediam_closedBall_le_ofReal _ _).trans ?_
      gcongr
      exact (hr k x x.2).2.le.trans (min_le_left _ _)
    · refine Eventually.of_forall fun k y hy ↦ ?_
      have := mem_iInter.1 hy k
      simp only [mem_iUnion] at this ⊢
      obtain ⟨x, hx, hyx⟩ := this
      exact ⟨⟨x, hx⟩, hyx⟩
  have hsum : ∀ k, ∑' x : t k, ediam (closedBall (x : 𝔼 n) (r k x)) ^ (n : ℝ) ≤
      κ⁻¹ * volume U := by
    intro k
    calc ∑' x : t k, ediam (closedBall (x : 𝔼 n) (r k x)) ^ (n : ℝ)
        ≤ ∑' x : t k, κ⁻¹ * volume (closedBall (x : 𝔼 n) (r k x)) :=
          tsum_le_tsum fun x ↦ ediam_closedBall_rpow_le hn _ (hr k x x.2).1.le
      _ = κ⁻¹ * volume (⋃ x ∈ t k, closedBall x (r k x)) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion (ht_count k) (ht_disj k)
            fun x _ ↦ measurableSet_closedBall]
      _ ≤ κ⁻¹ * volume U := by
          gcongr
          exact iUnion₂_subset (hsub k)
  have hlim : liminf (fun k ↦ ∑' x : t k, ediam (closedBall (x : 𝔼 n) (r k x)) ^ (n : ℝ))
      atTop ≤ κ⁻¹ * volume U :=
    liminf_le_of_frequently_le' (Frequently.of_forall hsum)
  calc κ * (μH[n] : Measure (𝔼 n)) U ≤ κ * (κ⁻¹ * volume U) := by
        gcongr
        exact hμU.trans (hV.trans hlim)
    _ = volume U := by rw [← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκt, one_mul]

/-- **The scalar of Mathlib's `μHE[n]` is `ω_n 2^{-n}`**: the Haar scalar factor between Lebesgue
measure and `μH[n]` on `ℝⁿ` is the normalizing constant of Definition 6.1. -/
theorem addHaarScalarFactor_volume_hausdorffMeasure (n : ℕ) :
    ((addHaarScalarFactor (volume : Measure (𝔼 n)) μH[n] : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (hausdorffNormalization n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := congrArg (fun μ : Measure (𝔼 0) ↦ μ {0})
      (euclideanHausdorffMeasure_zero (X := 𝔼 0))
    simp only [euclideanHausdorffMeasure_def, smul_apply, Nat.cast_zero,
      hausdorffMeasure_zero_singleton] at h
    simp only [Nat.cast_zero, hausdorffNormalization_zero, ENNReal.ofReal_one]
    simpa using h
  · set U := ball (0 : 𝔼 n) 1
    set c := addHaarScalarFactor (volume : Measure (𝔼 n)) μH[n]
    set κ := ENNReal.ofReal (hausdorffNormalization n)
    have hκ0 : κ ≠ 0 := ofReal_hausdorffNormalization_ne_zero n
    have hvol := isAddLeftInvariant_eq_smul (volume : Measure (𝔼 n)) (μH[n] : Measure (𝔼 n))
    have h1 : volume U = (c : ℝ≥0∞) * μH[n] U := by
      conv_lhs => rw [hvol]
      simp [c]
    have h2 : volume U = κ * μH[n] U :=
      le_antisymm ((volume_le_hausdorffMeasureNotes hn U).trans_eq
        (hausdorffMeasureNotes_apply_eq _ _)) (hausdorffMeasureNotes_ball_le hn)
    have hU0 : volume U ≠ 0 := (measure_ball_pos volume (0 : 𝔼 n) one_pos).ne'
    have hUt : volume U ≠ ⊤ := measure_ball_lt_top.ne
    have hμ0 : (μH[n] : Measure (𝔼 n)) U ≠ 0 := fun h ↦ hU0 (by rw [h2, h, mul_zero])
    have hμt : (μH[n] : Measure (𝔼 n)) U ≠ ⊤ := fun h ↦ hUt (by rw [h2, h, ENNReal.mul_top hκ0])
    calc (c : ℝ≥0∞) = (c : ℝ≥0∞) * μH[n] U * (μH[n] U)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hμ0 hμt, mul_one]
      _ = κ * μH[n] U * (μH[n] U)⁻¹ := by rw [← h1, h2]
      _ = κ := by rw [mul_assoc, ENNReal.mul_inv_cancel hμ0 hμt, mul_one]

/-- **Mathlib's Euclidean Hausdorff measure is the notes' normalized Hausdorff measure**: on every
extended metric space, `μHE[n] = Hⁿ = ω_n 2^{-n} μH[n]` (Definition 6.1). -/
theorem euclideanHausdorffMeasure_eq_hausdorffMeasureNotes {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    (μHE[n] : Measure X) = hausdorffMeasureNotes n := by
  ext s
  rw [euclideanHausdorffMeasure_def, hausdorffMeasureNotes, smul_apply,
    smul_apply, ← addHaarScalarFactor_volume_hausdorffMeasure n]
  rfl

/-- **Proposition 6.5(1), Euclidean part: `Hⁿ_E = Lⁿ`.** On `ℝⁿ = EuclideanSpace ℝ (Fin n)`, the
normalized Hausdorff measure `ω_n 2^{-n} μH[n]` of Definition 6.1 is Lebesgue measure. -/
theorem hausdorffMeasureNotes_eq_volume (n : ℕ) :
    (hausdorffMeasureNotes n : Measure (𝔼 n)) = volume := by
  rw [← euclideanHausdorffMeasure_eq_hausdorffMeasureNotes,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- `Hⁿ_E = Lⁿ` on every finite-dimensional real inner product space of dimension `n`. -/
theorem hausdorffMeasureNotes_finrank_eq_volume {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (hausdorffMeasureNotes (Module.finrank ℝ V) : Measure V) = volume := by
  rw [← euclideanHausdorffMeasure_eq_hausdorffMeasureNotes,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

end RicciGeometry
