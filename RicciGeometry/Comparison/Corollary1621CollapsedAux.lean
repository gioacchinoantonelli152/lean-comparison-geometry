module

public import RicciGeometry.Comparison.QuantStratumDimBlowup
public import RicciGeometry.Measure.HausdorffContentLimit
public import RicciGeometry.GromovHausdorff.ProductLine

/-!
# Corollary 16.21(b): content of blow-ups and null fibres

* `hausdorffContent_univ_ne_zero_of_blowup`: if `A ⊆ X` has content density `2^{-σ-1}` along radii
  `s_j → 0` at `x` and `(X, s_j⁻¹ d, x) → (C, o)`, then `H^σ_∞(C) ≠ 0` (the proof of
  `exists_compact_blowup` without the stratum condition);
* `hausdorffMeasure_fibre_eq_zero`: the fibre `{z | (e z).2 = w₀}` of a splitting `C ≃ᵢ 𝔼 k × W` is
  `μH[s]`-null for `s > k`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

universe w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Content of the blow-up (no stratum condition).** If `A ⊆ X` has content density `2^{-σ-1}`
along radii `s_j → 0` at `x` and `(X, s_j⁻¹ d, x) → (C, o)` (Definition 9.6), then `H^σ_∞(C) ≠ 0`. -/
theorem hausdorffContent_univ_ne_zero_of_blowup {X C : Type w} [MetricSpace X] [ProperSpace X]
    [MetricSpace C] [ProperSpace C] {A : Set X} {σ : ℝ} (hσ : 0 ≤ σ) {x : X} {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hd : ∀ j, ENNReal.ofReal ((2 : ℝ) ^ (-σ - 1)) * ENNReal.ofReal (s j) ^ σ ≤
      hausdorffContent X σ (A ∩ closedBall x (s j))) {o : C}
    (hconv : PointedGHConverges (fun j ↦ toRescaled (s j) x) o) :
    hausdorffContent C σ (univ : Set C) ≠ 0 := by
  classical
  obtain ⟨Z, _, hcZ, hsepZ, Ψi, Ψ, hΨi, hΨ, hclause⟩ := hconv
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let _ : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  set c0 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-σ - 1)) with hc0def
  have hc0 : c0 ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  let Kj : ∀ j, Set (Rescaled (s j) X) := fun j ↦ toRescaled (s j) '' (A ∩ closedBall x (s j))
  let S : ℕ → Set Z := fun j ↦ Ψi j '' Kj j
  have hc : ∀ j, c0 ≤ hausdorffContent (Rescaled (s j) X) σ (Kj j) := fun j ↦
    le_hausdorffContent_rescaled hσ (hs j) (hd j)
  have hKball : ∀ j, Kj j ⊆ closedBall (toRescaled (s j) x) 1 := fun j ↦
    toRescaled_image_subset_closedBall (hs j) x A
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_forall_subset (T := Ψ '' closedBall o 2)
    ((isCompact_closedBall o 2).image hΨ.continuous)
    (B := fun j ↦ Ψi j '' closedBall (toRescaled (s j) x) 1)
    (fun j ↦ (isCompact_closedBall _ _).image (hΨi j).continuous) (fun ε hε ↦ by
      obtain ⟨i₀, hi₀⟩ := hclause (min ε 1) (lt_min hε one_pos) 1 one_pos
      filter_upwards [eventually_ge_atTop i₀] with i hi
      exact (hi₀ i hi).2.1.trans ((cthickening_subset_of_subset _ (image_mono
        (closedBall_subset_closedBall (by linarith [min_le_right ε 1])))).trans
        (cthickening_mono (min_le_left ε 1) _)))
  have hSL : ∀ j, S j ⊆ L := fun j ↦ (image_mono (hKball j)).trans (hL j)
  have hne : μH[σ] (limsetOf S) ≠ 0 :=
    hausdorffMeasure_limsetOf_image_ne_zero hσ hΨi (K := Kj) hLc hSL hc0
      (Frequently.of_forall hc)
  have hsub : limsetOf S ⊆ Ψ '' closedBall o 1 := by
    refine limsetOf_subset_image_closedBall hΨ o 1 fun ε hε ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hclause ε hε 1 one_pos
    filter_upwards [eventually_ge_atTop i₀] with i hi
    exact (image_mono (hKball i)).trans (hi₀ i hi).2.1
  have hsubr : limsetOf S ⊆ range Ψ := hsub.trans (image_subset_range _ _)
  intro h0
  have h1 : hausdorffContent C σ (Ψ ⁻¹' limsetOf S) = 0 :=
    le_antisymm ((hausdorffContent_mono σ (subset_univ _)).trans h0.le) bot_le
  exact hausdorffMeasure_preimage_ne_zero_of_isometry hσ hΨ hsubr hne
    ((hausdorffContent_eq_zero_iff hσ _).1 h1)

/-- The fibre `{z | (e z).2 = w₀}` of a splitting `C ≃ᵢ 𝔼 k × W` is `μH[s]`-null for `s > k`. -/
theorem hausdorffMeasure_fibre_eq_zero {k : ℕ} {C W : Type w} [MetricSpace C] [MetricSpace W]
    [MeasurableSpace C] [BorelSpace C] (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) (w₀ : W) {s : ℝ}
    (hs : (k : ℝ) < s) : μH[s] {z : C | (e z).snd = w₀} = 0 := by
  set ι : (𝔼 k) → C := fun v ↦ e.symm (WithLp.toLp 2 (v, w₀)) with hι
  have hιi : Isometry ι := Isometry.of_dist_eq fun v v' ↦ by
    simp only [hι, e.symm.dist_eq]
    exact dist_toLp_same_snd _ _ _
  have hsub : {z : C | (e z).snd = w₀} ⊆ ι '' univ := by
    intro z hz
    refine ⟨(e z).fst, mem_univ _, ?_⟩
    simp only [hι]
    have : WithLp.toLp 2 ((e z).fst, w₀) = e z := by
      rw [← hz]; rfl
    rw [this, IsometryEquiv.symm_apply_apply]
  have hdim : dimH (ι '' (univ : Set (𝔼 k))) ≤ k := by
    refine (hιi.lipschitzWith.dimH_image_le (s := univ)).trans ?_
    rw [Real.dimH_univ_eq_finrank]
    simp
  have hlt : dimH (ι '' (univ : Set (𝔼 k))) < (s.toNNReal : ℝ≥0∞) := by
    refine hdim.trans_lt ?_
    have : ((k : ℝ≥0) : ℝ) < s := by simpa using hs
    rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe]
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (Nat.cast_nonneg k)).2 hs |>.trans_eq' (by simp) 
  have h0 := hausdorffMeasure_of_dimH_lt hlt
  rw [Real.coe_toNNReal _ (le_trans (Nat.cast_nonneg k) hs.le)] at h0
  exact measure_mono_null hsub h0

end RicciGeometry
