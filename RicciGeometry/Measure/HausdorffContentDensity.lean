module

public import RicciGeometry.Measure.HausdorffContent

/-!
# The density lemma for Hausdorff content

If `μH[s] A ≠ 0` and `A` is separable, there is a point `x ∈ A` and radii `ρ_j ↓ 0` with
`H^s_∞(A ∩ B̄_{ρ_j}(x)) ≥ c ρ_j^s`, `c = 2^{-s-1}`. No finiteness of `μH[s] A` is needed
(elementary, no Vitali covering), and no measurable structure on the ambient space either
(`exists_content_density_core` is stated with the outer measure `OuterMeasure.mkMetric`).

Proof. `Bad δ` is the set of points `x ∈ A` with `H^s_∞(A ∩ B̄_ρ(x)) < c ρ^s` for all
`ρ < δ`. On `E ⊆ Bad δ` of diameter `< δ`, `H^s_∞(E) ≤ c·diam(E)^s` (`E ⊆ A ∩ B̄_ρ(x)`,
`ρ ↓ diam E`). A cover of costs `< r^s` uses only sets of diameter `< r`, so on pieces of diameter
`≤ r < δ` the `r`-content is at most `c·diam^s`; summing over a cover, `H^s_r(B) ≤ c H^s_r(B)` and
`H^s_r(B) ≤ r^s < ∞`, so `H^s_r(B) = 0` for `B ⊆ Bad δ` of diameter `≤ r`. Separability gives a
countable cover of `Bad δ` by such `B`, and `A ⊆ ⋃_m Bad (1/(m+1))` otherwise.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric OuterMeasure
open scoped ENNReal NNReal Topology

namespace RicciGeometry

variable {X : Type*} [EMetricSpace X]

/-- The points of `A` at which the content density is small below scale `δ`. -/
def contentSparse (s : ℝ) (c : ℝ≥0∞) (A : Set X) (δ : ℝ) : Set X :=
  {x ∈ A | ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    hausdorffContent X s (A ∩ closedEBall x (ENNReal.ofReal ρ)) < c * ENNReal.ofReal ρ ^ s}

theorem mul_lt_self_of_lt_one {c y : ℝ≥0∞} (hc : c < 1) (h0 : y ≠ 0) (htop : y ≠ ⊤) :
    c * y < y := by
  calc c * y < 1 * y := (ENNReal.mul_lt_mul_iff_left h0 htop).2 hc
    _ = y := one_mul y

/-- On a subset of `contentSparse` of diameter `< δ`, the content is at most `c·diam^s`. -/
theorem content_le_of_subset_contentSparse {s : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {A : Set X} {δ : ℝ} {E : Set X} (hE : E ⊆ contentSparse s c A δ)
    (hd : Metric.ediam E < ENNReal.ofReal δ) :
    hausdorffContent X s E ≤ c * Metric.ediam E ^ s := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hxs := hE hx
  have htop : Metric.ediam E ≠ ⊤ := (hd.trans_le le_top).ne
  set e := (Metric.ediam E).toReal with he
  have hee : ENNReal.ofReal e = Metric.ediam E := ENNReal.ofReal_toReal htop
  have hlt : e < δ := by
    have h' : ENNReal.ofReal e < ENNReal.ofReal δ := by rwa [hee]
    have hδ : 0 < δ := by
      by_contra hcon
      push Not at hcon
      rw [ENNReal.ofReal_of_nonpos hcon] at h'
      exact absurd h' (not_lt_zero)
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 h'
  have hcont : Tendsto (fun ε : ℝ ↦ c * ENNReal.ofReal (e + ε) ^ s) (𝓝[>] 0)
      (𝓝 (c * Metric.ediam E ^ s)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (e + ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal e)) := by
      have : Tendsto (fun ε : ℝ ↦ e + ε) (𝓝 0) (𝓝 (e + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact (ENNReal.continuous_ofReal.tendsto e).comp (this.mono_left nhdsWithin_le_nhds)
    have h2 := ((ENNReal.continuous_rpow_const (y := s)).tendsto _).comp h1
    rw [hee] at h2
    exact ENNReal.Tendsto.const_mul h2 (Or.inr hc)
  refine ge_of_tendsto hcont ?_
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ - e := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < δ - e))
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  have hsub : E ⊆ A ∩ closedEBall x (ENNReal.ofReal (e + ε)) := by
    intro y hy
    refine ⟨(hE hy).1, ?_⟩
    rw [Metric.mem_closedEBall]
    calc edist y x ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hy hx
      _ = ENNReal.ofReal e := hee.symm
      _ ≤ ENNReal.ofReal (e + ε) := ENNReal.ofReal_le_ofReal (by linarith)
  have hepos : 0 ≤ e := ENNReal.toReal_nonneg
  exact ((hausdorffContent_mono s hsub).trans (hxs.2 (e + ε) (by linarith) (by linarith)).le)

/-- Below scale `r < δ`, on a piece `E ⊆ contentSparse` of diameter `≤ r` the `r`-content is at
most `c·diam^s`. -/
theorem pre_le_of_subset_contentSparse {s : ℝ} (hs : 0 ≤ s) {c : ℝ≥0∞} (hc : c < 1)
    {A : Set X} {δ : ℝ} {r : ℝ≥0∞} (hr0 : 0 < r) (hrδ : r < ENNReal.ofReal δ) {E : Set X}
    (hE : E ⊆ contentSparse s c A δ) (hd : Metric.ediam E ≤ r) :
    OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r E ≤
      c * Metric.ediam E ^ s := by
  have h1 := content_le_of_subset_contentSparse hc.ne_top hE (hd.trans_lt hrδ)
  have hrtop : r ≠ ⊤ := (hrδ.trans_le le_top).ne
  have hrs0 : r ^ s ≠ 0 := (ENNReal.rpow_pos_of_nonneg hr0 hs).ne'
  have hrs : r ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs hrtop
  have h2 : hausdorffContent X s E < r ^ s :=
    h1.trans_lt ((mul_le_mul_right (ENNReal.rpow_le_rpow hd hs) c).trans_lt
      (mul_lt_self_of_lt_one hc hrs0 hrs))
  exact (pre_le_hausdorffContent_of_lt hs E h2).trans h1

/-- A piece of `contentSparse` of diameter `≤ r < δ` has vanishing `r`-content. -/
theorem pre_eq_zero_of_piece {s : ℝ} (hs : 0 ≤ s) {c : ℝ≥0∞} (hc : c < 1) (hc0 : c ≠ 0)
    {A : Set X} {δ : ℝ} {r : ℝ≥0∞} (hr0 : 0 < r) (hrδ : r < ENNReal.ofReal δ) {B : Set X}
    (hB : B ⊆ contentSparse s c A δ) (hd : Metric.ediam B ≤ r) :
    OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r B = 0 := by
  set P := OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r with hP
  have hrtop : r ≠ ⊤ := (hrδ.trans_le le_top).ne
  have hfin : P B ≠ ⊤ :=
    ((OuterMeasure.mkMetric'.pre_le hd).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hs (hd.trans_lt (lt_top_iff_ne_top.2 hrtop)).ne)).ne
  have hcP : c * P B = ⨅ (t : ℕ → Set X) (_ : B ⊆ iUnion t),
      c * ∑' n, ⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ r, Metric.ediam (t n) ^ s) := by
    simp only [hP, OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply, extend]
    rw [ENNReal.mul_iInf_of_ne hc0 hc.ne_top]
    congr 1; ext t
    rw [ENNReal.mul_iInf_of_ne hc0 hc.ne_top]
  have key : ∀ t : ℕ → Set X, B ⊆ iUnion t →
      P B ≤ c * ∑' n, ⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ r,
        Metric.ediam (t n) ^ s) := by
    intro t ht
    calc P B ≤ P (⋃ n, B ∩ t n) := measure_mono (fun x hx ↦ by
            obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
            exact mem_iUnion.2 ⟨n, hx, hn⟩)
      _ ≤ ∑' n, P (B ∩ t n) := measure_iUnion_le _
      _ ≤ ∑' n, c * ⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ r,
            Metric.ediam (t n) ^ s) := by
          refine tsum_le_tsum fun n ↦ ?_
          rcases (t n).eq_empty_or_nonempty with h | h
          · simp [h]
          · by_cases hdn : Metric.ediam (t n) ≤ r
            · have h1 := pre_le_of_subset_contentSparse hs hc hr0 hrδ
                (E := B ∩ t n) (inter_subset_left.trans hB)
                ((Metric.ediam_mono inter_subset_right).trans hdn)
              have h2 : c * Metric.ediam (B ∩ t n) ^ s ≤ c * Metric.ediam (t n) ^ s :=
                mul_le_mul_right (ENNReal.rpow_le_rpow
                  (Metric.ediam_mono inter_subset_right) hs) c
              simpa [h, hdn] using h1.trans h2
            · simp [h, hdn, hc0]
      _ = c * ∑' n, ⨆ _ : (t n).Nonempty, (⨅ _ : Metric.ediam (t n) ≤ r,
            Metric.ediam (t n) ^ s) := ENNReal.tsum_mul_left
  have hle : P B ≤ c * P B := by
    rw [hcP]
    exact le_iInf₂ key
  by_contra h0
  exact absurd hle (not_le.2 (mul_lt_self_of_lt_one hc h0 hfin))

/-- `contentSparse` has vanishing `r`-content for `0 < r < δ`, when `A` is separable. -/
theorem pre_contentSparse_eq_zero {s : ℝ} (hs : 0 ≤ s) {c : ℝ≥0∞} (hc : c < 1) (hc0 : c ≠ 0)
    {A : Set X} (hA : TopologicalSpace.IsSeparable A) {δ : ℝ} {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrδ : r < ENNReal.ofReal δ) :
    OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r
      (contentSparse s c A δ) = 0 := by
  obtain ⟨u, hu, hAu⟩ := hA
  have hcov : contentSparse s c A δ ⊆
      ⋃ d ∈ u, (contentSparse s c A δ ∩ Metric.eball d (r / 2)) := by
    intro x hx
    obtain ⟨d, hd, hxd⟩ := EMetric.mem_closure_iff.1 (hAu hx.1) (r / 2)
      (ENNReal.half_pos hr0.ne')
    exact mem_biUnion hd ⟨hx, hxd⟩
  refine measure_mono_null hcov ((measure_biUnion_null_iff hu).2 fun d _ ↦ ?_)
  refine pre_eq_zero_of_piece hs hc hc0 hr0 hrδ inter_subset_left ?_
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  have hx' : edist x d < r / 2 := hx.2
  have hy' : edist y d < r / 2 := hy.2
  calc edist x y ≤ edist x d + edist d y := edist_triangle _ _ _
    _ ≤ r / 2 + r / 2 := by
        rw [edist_comm d y]; exact add_le_add hx'.le hy'.le
    _ = r := ENNReal.add_halves r

/-- `contentSparse` is `μH[s]`-null (outer-measure form). -/
theorem mkMetric_contentSparse_eq_zero {s : ℝ} (hs : 0 ≤ s) {c : ℝ≥0∞} (hc : c < 1)
    (hc0 : c ≠ 0) {A : Set X} (hA : TopologicalSpace.IsSeparable A) {δ : ℝ} (hδ : 0 < δ) :
    OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) (contentSparse s c A δ) = 0 := by
  have h2 : (OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) : OuterMeasure X) =
      ⨆ r > 0, OuterMeasure.mkMetric'.pre (fun t : Set X ↦ Metric.ediam t ^ s) r := rfl
  rw [h2]
  simp only [OuterMeasure.iSup_apply]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
  have hr1 : 0 < min r (ENNReal.ofReal (δ / 2)) :=
    lt_min hr (ENNReal.ofReal_pos.2 (half_pos hδ))
  have hr2 : min r (ENNReal.ofReal (δ / 2)) < ENNReal.ofReal δ :=
    (min_le_right _ _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ))
  exact ((OuterMeasure.mkMetric'.mono_pre _ (min_le_left _ _) _).trans
    (pre_contentSparse_eq_zero hs hc hc0 hA hr1 hr2).le)

/-- **Density lemma (core).** `A` separable and `μH[s] A ≠ 0` (outer-measure form), `0 ≤ s`,
`0 < c < 1`: there is `x ∈ A` such that for every `δ > 0` some radius `ρ ∈ (0, δ)` has
`c ρ^s ≤ H^s_∞(A ∩ B̄_ρ(x))`. -/
theorem exists_content_density_core {s : ℝ} (hs : 0 ≤ s) {c : ℝ≥0∞} (hc : c < 1) (hc0 : c ≠ 0)
    {A : Set X} (hA : TopologicalSpace.IsSeparable A)
    (h : OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) A ≠ 0) :
    ∃ x ∈ A, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ ∧
      c * ENNReal.ofReal ρ ^ s ≤
        hausdorffContent X s (A ∩ closedEBall x (ENNReal.ofReal ρ)) := by
  by_contra hno
  push Not at hno
  apply h
  have hcov : A ⊆ ⋃ m : ℕ, contentSparse s c A (1 / ((m : ℝ) + 1)) := by
    intro x hx
    obtain ⟨δ, hδ, hρ⟩ := hno x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.2 ⟨m, hx, fun ρ hρ0 hρm ↦ hρ ρ hρ0 (hρm.trans hm)⟩
  refine measure_mono_null hcov ((measure_iUnion_null_iff).2 fun m ↦ ?_)
  exact mkMetric_contentSparse_eq_zero hs hc hc0 hA (by positivity)

/-- **Density lemma**, `μH[s]` form, with `c = 2^{-s-1}`: if `A` is separable and
`μH[s] A ≠ 0` then some `x ∈ A` has radii `ρ_j → 0`, `ρ_j > 0`, with
`2^{-s-1} ρ_j^s ≤ H^s_∞(A ∩ B̄_{ρ_j}(x))`. -/
theorem exists_content_density [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s)
    {A : Set X} (hA : TopologicalSpace.IsSeparable A) (h : μH[s] A ≠ 0) :
    ∃ x ∈ A, ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ ∀ j,
      ENNReal.ofReal ((2 : ℝ) ^ (-s - 1)) * ENNReal.ofReal (ρ j) ^ s ≤
        hausdorffContent X s (A ∩ closedEBall x (ENNReal.ofReal (ρ j))) := by
  have hc1 : ENNReal.ofReal ((2 : ℝ) ^ (-s - 1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ (-s - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have h' : OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) A ≠ 0 := by
    have h1 : μH[s] A = OuterMeasure.mkMetric (fun d : ℝ≥0∞ ↦ d ^ s) A := by
      rw [← Measure.mkMetric_toOuterMeasure (X := X)]; rfl
    rwa [h1] at h
  obtain ⟨x, hx, hρ⟩ := exists_content_density_core hs hc1 hc0 hA h'
  choose ρ hρ0 hρδ hρc using fun j : ℕ ↦ hρ (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, hx, ρ, hρ0, ?_, hρc⟩
  exact squeeze_zero (fun j ↦ (hρ0 j).le) (fun j ↦ (hρδ j).le) tendsto_one_div_add_atTop_nhds_zero_nat

end RicciGeometry
