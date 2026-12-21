module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff content `H^s_∞`

`hausdorffContent X s` is the outer measure `A ↦ inf { ∑ᵢ diam(Eᵢ)^s : A ⊆ ⋃ᵢ Eᵢ }`, covers by
countably many sets of arbitrary diameter, in Mathlib's (unnormalized) normalization. It is
Mathlib's `OuterMeasure.mkMetric'.pre` at diameter bound `⊤`.

* `hausdorffContent_le_mkMetric`, `hausdorffContent_le_hausdorffMeasure`: `H^s_∞ ≤ μH[s]`.
* `hausdorffContent_eq_zero_iff` (`0 ≤ s`): `H^s_∞ A = 0 ↔ μH[s] A = 0`.
* `dimH_le_of_hausdorffContent_eq_zero`: `dimH A ≤ s` if `H^t_∞ A = 0` for every `t > s`.
* `hausdorffContent_image_isometry`: intrinsic (invariant under isometric embeddings).
* `hausdorffContent_image_of_edist_eq_mul`: scaling by `c` multiplies the content by `c^s`.

The content of a set is **not** the content of its closure in general (`A = ℚ ∩ [0,1]`,
`s > 0`); only `H^s_∞ A ≤ H^s_∞ (closure A)` holds, which is monotonicity.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric OuterMeasure
open scoped ENNReal NNReal Topology

namespace RicciGeometry

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- Hausdorff content `H^s_∞` (covers of any diameter, gauge `diam^s`, Mathlib normalization). -/
noncomputable def hausdorffContent (X : Type*) [EMetricSpace X] (s : ℝ) : OuterMeasure X :=
  OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) ⊤

theorem hausdorffContent_le_gauge (s : ℝ) (A : Set X) :
    hausdorffContent X s A ≤ Metric.ediam A ^ s :=
  OuterMeasure.mkMetric'.pre_le le_top

theorem hausdorffContent_mono (s : ℝ) {A B : Set X} (h : A ⊆ B) :
    hausdorffContent X s A ≤ hausdorffContent X s B :=
  measure_mono h

/-- `H^s_∞ ≤ μH[s]` on the outer-measure level. -/
theorem hausdorffContent_le_mkMetric (s : ℝ) (A : Set X) :
    hausdorffContent X s A ≤ OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) A := by
  have : (OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) : OuterMeasure X) =
      ⨆ r > 0, OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r := rfl
  rw [this]
  simp only [OuterMeasure.iSup_apply]
  exact le_iSup₂_of_le 1 one_pos
    (OuterMeasure.mkMetric'.mono_pre _ le_top A)

theorem hausdorffContent_le_hausdorffMeasure [MeasurableSpace X] [BorelSpace X] (s : ℝ)
    (A : Set X) : hausdorffContent X s A ≤ μH[s] A := by
  have h := hausdorffContent_le_mkMetric s A
  rwa [← Measure.mkMetric_toOuterMeasure (X := X)] at h

/-- Covers with total cost `< δ^s` use only sets of diameter `< δ`, so the content and the
`δ`-restricted content agree below `δ^s`. -/
theorem pre_le_hausdorffContent_of_lt {s : ℝ} (hs : 0 ≤ s) {δ : ℝ≥0∞} (A : Set X)
    (h : hausdorffContent X s A < δ ^ s) :
    OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) δ A ≤
      hausdorffContent X s A := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  set c' := min c (δ ^ s) with hc'
  have hc'1 : hausdorffContent X s A < c' := lt_min hc h
  unfold hausdorffContent at hc'1
  simp only [OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply, extend] at hc'1
  simp only [iInf_lt_iff] at hc'1
  obtain ⟨t, ht, hlt⟩ := hc'1
  have hall : ∀ n, (t n).Nonempty → Metric.ediam (t n) ≤ δ := by
    intro n hn
    by_contra hcon
    push Not at hcon
    have h1 : δ ^ s ≤ Metric.ediam (t n) ^ s := ENNReal.rpow_le_rpow hcon.le hs
    have h2 : ⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ ⊤, Metric.ediam (t n) ^ s) ≤
        ∑' k, ⨆ _ : (t k).Nonempty, (⨅ _ : Metric.ediam (t k) ≤ ⊤, Metric.ediam (t k) ^ s) :=
      le_tsum (fun k ↦ ⨆ _ : (t k).Nonempty, (⨅ _ : Metric.ediam (t k) ≤ ⊤,
        Metric.ediam (t k) ^ s)) n
    have h3 : (⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ ⊤, Metric.ediam (t n) ^ s))
        = Metric.ediam (t n) ^ s := by simp [hn]
    rw [h3] at h2
    have := (h1.trans h2).trans_lt hlt
    exact absurd this (not_lt.2 (min_le_right _ _))
  have hpre : OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) δ A ≤
      ∑' n, ⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ ⊤, Metric.ediam (t n) ^ s) := by
    simp only [OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply, extend]
    refine iInf₂_le_of_le t ht (tsum_le_tsum fun n ↦ ?_)
    refine iSup_le fun hn ↦ le_iSup_of_le hn ?_
    simp [hall n hn]
  exact (hpre.trans hlt.le).trans (min_le_left _ _)

/-- `H^s_∞ A = 0 ↔ μH[s] A = 0` for `s ≥ 0`. -/
theorem hausdorffContent_eq_zero_iff [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s)
    (A : Set X) : hausdorffContent X s A = 0 ↔ μH[s] A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ((hausdorffContent_le_hausdorffMeasure s A).trans
    h.le) bot_le⟩
  have h1 : μH[s] A = OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) A := by
    rw [← Measure.mkMetric_toOuterMeasure (X := X)]; rfl
  have h2 : (OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) : OuterMeasure X) =
      ⨆ r > 0, OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r := rfl
  rw [h1, h2]
  simp only [OuterMeasure.iSup_apply]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
  have hpos : 0 < r ^ s := ENNReal.rpow_pos_of_nonneg hr hs
  exact (pre_le_hausdorffContent_of_lt hs A (h ▸ hpos)).trans h.le

/-- `dimH A ≤ s` if `H^t_∞ A = 0` for every `t > s`. -/
theorem dimH_le_of_hausdorffContent_eq_zero [MeasurableSpace X] [BorelSpace X] {s : ℝ≥0}
    (A : Set X) (h : ∀ t : ℝ≥0, s < t → hausdorffContent X (t : ℝ) A = 0) :
    dimH A ≤ s := by
  refine dimH_le fun d hd ↦ ?_
  by_contra hlt
  push Not at hlt
  have h0 := (hausdorffContent_eq_zero_iff (X := X) (NNReal.coe_nonneg d) A).1
    (h d (by exact_mod_cast hlt))
  rw [h0] at hd
  exact absurd hd ENNReal.zero_ne_top

/-- The content is invariant under isometric embeddings (`0 ≤ s`). -/
theorem hausdorffContent_image_isometry {s : ℝ} (hs : 0 ≤ s) {f : X → Y} (hf : Isometry f)
    (A : Set X) : hausdorffContent Y s (f '' A) = hausdorffContent X s A := by
  apply le_antisymm
  · have : OuterMeasure.comap f (hausdorffContent Y s) ≤ hausdorffContent X s := by
      refine OuterMeasure.mkMetric'.le_pre.2 fun t _ ↦ ?_
      rw [OuterMeasure.comap_apply, ← hf.ediam_image t]
      exact hausdorffContent_le_gauge s _
    simpa [OuterMeasure.comap_apply] using this A
  · have h1 : OuterMeasure.map f (hausdorffContent X s) ≤ hausdorffContent Y s := by
      refine OuterMeasure.mkMetric'.le_pre.2 fun u _ ↦ ?_
      rw [OuterMeasure.map_apply]
      refine (hausdorffContent_le_gauge s _).trans (ENNReal.rpow_le_rpow ?_ hs)
      calc Metric.ediam (f ⁻¹' u) = Metric.ediam (f '' (f ⁻¹' u)) := (hf.ediam_image _).symm
        _ ≤ Metric.ediam u := Metric.ediam_mono (image_preimage_subset f u)
    calc hausdorffContent X s A ≤ hausdorffContent X s (f ⁻¹' (f '' A)) :=
          hausdorffContent_mono s (subset_preimage_image f A)
      _ = OuterMeasure.map f (hausdorffContent X s) (f '' A) := by
          rw [OuterMeasure.map_apply]
      _ ≤ hausdorffContent Y s (f '' A) := h1 _

theorem ediam_image_of_edist_eq_mul {f : X → Y} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hf : ∀ x y, edist (f x) (f y) = c * edist x y) (t : Set X) :
    Metric.ediam (f '' t) = c * Metric.ediam t := by
  apply le_antisymm
  · refine Metric.ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hf]
    exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hx hy) c
  · have h1 : Metric.ediam t ≤ c⁻¹ * Metric.ediam (f '' t) := by
      refine Metric.ediam_le fun x hx y hy ↦ ?_
      calc edist x y = c⁻¹ * edist (f x) (f y) := by
            rw [hf, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
        _ ≤ c⁻¹ * Metric.ediam (f '' t) :=
            mul_le_mul_right (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx)
              (mem_image_of_mem f hy)) _
    calc c * Metric.ediam t ≤ c * (c⁻¹ * Metric.ediam (f '' t)) := mul_le_mul_right h1 c
      _ = Metric.ediam (f '' t) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- Scaling: if `f` multiplies `edist` by `c ∈ (0, ∞)` then
`H^s_∞(f '' A) = c^s H^s_∞(A)` (`0 ≤ s`). For `Rescaled r X = (X, r⁻¹ d)` take
`f = toRescaled r` and `c = ofReal r⁻¹` (`dist_toRescaled`). -/
theorem hausdorffContent_image_of_edist_eq_mul {s : ℝ} (hs : 0 ≤ s) {f : X → Y} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) (hf : ∀ x y, edist (f x) (f y) = c * edist x y) (A : Set X) :
    hausdorffContent Y s (f '' A) = c ^ s * hausdorffContent X s A := by
  have hcs : c ^ s * (c⁻¹) ^ s = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_inv_cancel hc0 hc, ENNReal.one_rpow]
  apply le_antisymm
  · have h1 : (c⁻¹) ^ s • OuterMeasure.comap f (hausdorffContent Y s) ≤
        hausdorffContent X s := by
      refine OuterMeasure.mkMetric'.le_pre.2 fun t _ ↦ ?_
      rw [smul_apply, OuterMeasure.comap_apply, smul_eq_mul]
      calc (c⁻¹) ^ s * hausdorffContent Y s (f '' t)
          ≤ (c⁻¹) ^ s * Metric.ediam (f '' t) ^ s :=
            mul_le_mul_right (hausdorffContent_le_gauge s _) _
        _ = (c⁻¹ * (c * Metric.ediam t)) ^ s := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ediam_image_of_edist_eq_mul hc0 hc hf]
        _ = Metric.ediam t ^ s := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
    have h2 := h1 A
    rw [smul_apply, OuterMeasure.comap_apply, smul_eq_mul] at h2
    calc hausdorffContent Y s (f '' A)
        = c ^ s * ((c⁻¹) ^ s * hausdorffContent Y s (f '' A)) := by rw [← mul_assoc, hcs, one_mul]
      _ ≤ c ^ s * hausdorffContent X s A := mul_le_mul_right h2 _
  · have h1 : c ^ s • OuterMeasure.map f (hausdorffContent X s) ≤ hausdorffContent Y s := by
      refine OuterMeasure.mkMetric'.le_pre.2 fun u _ ↦ ?_
      rw [smul_apply, OuterMeasure.map_apply, smul_eq_mul]
      calc c ^ s * hausdorffContent X s (f ⁻¹' u)
          ≤ c ^ s * Metric.ediam (f ⁻¹' u) ^ s :=
            mul_le_mul_right (hausdorffContent_le_gauge s _) _
        _ = Metric.ediam (f '' (f ⁻¹' u)) ^ s := by
            rw [ediam_image_of_edist_eq_mul hc0 hc hf, ENNReal.mul_rpow_of_nonneg _ _ hs]
        _ ≤ Metric.ediam u ^ s :=
            ENNReal.rpow_le_rpow (Metric.ediam_mono (image_preimage_subset f u)) hs
    calc c ^ s * hausdorffContent X s A
        ≤ c ^ s * hausdorffContent X s (f ⁻¹' (f '' A)) :=
          mul_le_mul_right (hausdorffContent_mono s (subset_preimage_image f A)) _
      _ = (c ^ s • OuterMeasure.map f (hausdorffContent X s)) (f '' A) := by
          rw [smul_apply, OuterMeasure.map_apply, smul_eq_mul]
      _ ≤ hausdorffContent Y s (f '' A) := h1 _

end RicciGeometry
