module

public import RicciGeometry.Measure.Hausdorff
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# The density lemma `t · Hⁿ(A) ≤ ν(V)`

On a proper metric space with a Borel measure `ν` and `Hⁿ = hausdorffMeasureNotes n` (lecture notes,
Definition 6.1): if `t > 0`, `A ⊆ V` with `V` open, and every `y ∈ A` has arbitrarily small `r` with
`ν (B̄_r(y)) ≥ t ω_n rⁿ`, then `t · Hⁿ(A) ≤ ν(V)`.

Proof (Vitali selection with a remainder estimate). If `ν V = ∞` there is nothing to prove. Otherwise
fix `δ > 0`, let `T` be the admissible closed balls `B̄_r(y) ⊆ V`, `y ∈ A`, `r < δ`, and select with
`Vitali.exists_disjoint_subfamily_covering_enlargement` (`τ = 2`) a countable disjoint subfamily `u`
with `Σ ν(B_i) ≤ ν(V)`. For a finite `F ⊆ u`, a point of `A` outside `⋃_F B_i` has an admissible ball
missing `⋃_F B_i` and so lies in `3B_i` for some `i ∉ F`. The cover `{B_i}_F ∪ {3B_i}_{F^c}` has
`Σ diam^n ≤ 2ⁿ Σ rᵢⁿ + 6ⁿ Σ_{F^c} rᵢⁿ`, and the tail is small for large `F`. Since `ω_n 2⁻ⁿ (2r)ⁿ =
ω_n rⁿ`, this is exactly the sharp constant of the notes' normalization.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace RicciGeometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem ediam_closedBall_le_ofReal_two_mul (x : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ediam (closedBall x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine ediam_le fun a ha b hb => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mem_closedBall.1 ha
  have h2 := mem_closedBall.1 hb
  linarith [dist_triangle_right a b x]

theorem ediam_rpow_le_ofReal_mul {s : Set X} {n r k : ℝ} (hn : 0 < n) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (h : ediam s ≤ ENNReal.ofReal (k * r)) :
    ediam s ^ n ≤ ENNReal.ofReal (k ^ n) * ENNReal.ofReal (r ^ n) :=
  calc ediam s ^ n ≤ ENNReal.ofReal (k * r) ^ n := ENNReal.rpow_le_rpow h hn.le
    _ = ENNReal.ofReal ((k * r) ^ n) := ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hk hr) hn.le |>.symm.symm
    _ = ENNReal.ofReal (k ^ n) * ENNReal.ofReal (r ^ n) := by
      rw [Real.mul_rpow hk hr, ENNReal.ofReal_mul (Real.rpow_nonneg hk n)]


variable [ProperSpace X]

/-- The admissible closed balls of the density lemma. -/
def densityFamily (ν : Measure X) (n t δ : ℝ) (A V : Set X) : Set (X × ℝ) :=
  {p | p.1 ∈ A ∧ 0 < p.2 ∧ p.2 < δ ∧ closedBall p.1 p.2 ⊆ V ∧
    ENNReal.ofReal (t * unitBallVolume n * p.2 ^ n) ≤ ν (closedBall p.1 p.2)}

theorem exists_small_mem_densityFamily (ν : Measure X) {n t δ : ℝ} (hδ : 0 < δ) {A V : Set X}
    (hV : IsOpen V) (hAV : A ⊆ V)
    (h : ∀ y ∈ A, ∀ τ > 0, ∃ r ∈ Ioo (0 : ℝ) τ,
      ENNReal.ofReal (t * unitBallVolume n * r ^ n) ≤ ν (closedBall y r))
    {y : X} (hy : y ∈ A) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r, (y, r) ∈ densityFamily ν n t δ A V ∧ r < τ := by
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hV y (hAV hy)
  obtain ⟨r, ⟨hr0, hrlt⟩, hν⟩ :=
    h y hy (min τ (min δ (e / 2))) (lt_min hτ (lt_min hδ (half_pos he)))
  have h1 : r < τ := hrlt.trans_le (min_le_left _ _)
  have h2 : r < δ := hrlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : r < e / 2 := hrlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨r, ⟨hy, hr0, h2, (closedBall_subset_ball (by linarith)).trans hball, hν⟩, h1⟩

/-- The covering step: for `ν V < ∞`, `δ, ε > 0`, a countable cover of `A` by sets of diameter
`≤ 6δ` with `Σ diamⁿ ≤ 2ⁿ (t ω_n)⁻¹ ν(V) + ε`. -/
theorem exists_cover_density (ν : Measure X) {n t : ℝ} (hn : 0 < n) (ht : 0 < t) {A V : Set X}
    (hV : IsOpen V) (hAV : A ⊆ V) (hfin : ν V ≠ ⊤)
    (h : ∀ y ∈ A, ∀ τ > 0, ∃ r ∈ Ioo (0 : ℝ) τ,
      ENNReal.ofReal (t * unitBallVolume n * r ^ n) ≤ ν (closedBall y r))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (u : Set (X × ℝ)) (_ : u.Countable) (E : u → Set X), A ⊆ ⋃ i, E i ∧
      (∀ i, ediam (E i) ≤ ENNReal.ofReal (6 * δ)) ∧
      ∑' i, ediam (E i) ^ n ≤ ENNReal.ofReal (2 ^ n) *
        ((ENNReal.ofReal (t * unitBallVolume n))⁻¹ * ν V) + ENNReal.ofReal ε := by
  classical
  set T := densityFamily ν n t δ A V with hT
  have hω : 0 < unitBallVolume n := unitBallVolume_pos hn.le
  set c := ENNReal.ofReal (t * unitBallVolume n) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos ht hω)).ne'
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : X × ℝ => closedBall p.1 p.2) T (fun p => p.2) 2 one_lt_two
    (fun p hp => hp.2.1.le) δ (fun p hp => hp.2.2.1.le)
    (fun p hp => ⟨p.1, mem_closedBall_self hp.2.1.le⟩)
  have hucount : u.Countable :=
    (hdisj.mono fun p => ball_subset_closedBall).countable_of_isOpen (fun p _ => isOpen_ball)
      (fun p hp => ⟨p.1, mem_ball_self (huT hp).2.1⟩)
  haveI : Countable u := hucount.to_subtype
  let g : u → ℝ≥0∞ := fun i => ENNReal.ofReal (i.1.2 ^ n)
  have hS : c * ∑' i, g i ≤ ν V := by
    calc c * ∑' i, g i = ∑' i : u, ENNReal.ofReal (t * unitBallVolume n * i.1.2 ^ n) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          rw [hc, ENNReal.ofReal_mul (mul_pos ht hω).le]
      _ ≤ ∑' i : u, ν (closedBall i.1.1 i.1.2) := tsum_le_tsum fun i => (huT i.2).2.2.2.2
      _ = ν (⋃ i : u, closedBall i.1.1 i.1.2) :=
          (measure_iUnion (hdisj.subtype _ _) fun i => measurableSet_closedBall).symm
      _ ≤ ν V := measure_mono (iUnion_subset fun i => (huT i.2).2.2.2.1)
  have hSle : ∑' i, g i ≤ c⁻¹ * ν V :=
    calc ∑' i, g i = c⁻¹ * (c * ∑' i, g i) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ c⁻¹ * ν V := mul_le_mul' le_rfl hS
  have hSfin : ∑' i, g i ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) hfin) hSle
  have h6 : (0 : ℝ) < 6 ^ n := Real.rpow_pos_of_pos (by norm_num) n
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 6 ^ n) := ENNReal.ofReal_pos.2 (div_pos hε h6)
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hSfin).eventually
    (gt_mem_nhds hη)).exists
  refine ⟨u, hucount, fun i => if i ∈ F then closedBall i.1.1 i.1.2
    else closedBall i.1.1 (3 * i.1.2), ?_, ?_, ?_⟩
  · intro y hy
    by_cases hy1 : ∃ i ∈ F, y ∈ closedBall i.1.1 i.1.2
    · obtain ⟨i, hiF, hyi⟩ := hy1
      exact mem_iUnion.2 ⟨i, by simpa [hiF] using hyi⟩
    · push Not at hy1
      have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ i ∈ F, ρ < dist y i.1.1 - i.1.2 :=
        (Filter.eventually_all_finset F).2 fun i hi =>
          eventually_lt_nhds (sub_pos.2 (not_le.1 (mem_closedBall.not.1 (hy1 i hi))))
      obtain ⟨ε', hε', H⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨r, hrT, hrε⟩ := exists_small_mem_densityFamily ν hδ hV hAV h hy hε'
      obtain ⟨b, hbu, ⟨z, hz1, hz2⟩, hrb⟩ := hcov (y, r) hrT
      have hr0 : 0 < r := hrT.2.1
      have h1 : dist z y ≤ r := mem_closedBall.1 hz1
      have h2 : dist z b.1 ≤ b.2 := mem_closedBall.1 hz2
      have hb0 : 0 < b.2 := (huT hbu).2.1
      have hbF : (⟨b, hbu⟩ : u) ∉ F := by
        intro hbF
        have h3 : r < dist y b.1 - b.2 :=
          H (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrε) _ hbF
        linarith [dist_triangle y z b.1, dist_comm y z]
      refine mem_iUnion.2 ⟨⟨b, hbu⟩, ?_⟩
      simp only [hbF, ite_false, mem_closedBall]
      linarith [dist_triangle y z b.1, dist_comm y z]
  · intro i
    have hi0 := (huT i.2).2.1
    have hi2 := (huT i.2).2.2.1
    by_cases hiF : i ∈ F
    · simp only [hiF, ite_true]
      refine (ediam_closedBall_le_ofReal_two_mul _ hi0.le).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
    · simp only [hiF, ite_false]
      refine (ediam_closedBall_le_ofReal_two_mul _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
  · have hterm : ∀ i : u, ediam (if i ∈ F then closedBall i.1.1 i.1.2
        else closedBall i.1.1 (3 * i.1.2)) ^ n ≤ ENNReal.ofReal (2 ^ n) * g i +
          ENNReal.ofReal (6 ^ n) * (if i ∈ F then 0 else g i) := by
      intro i
      have hi0 := (huT i.2).2.1
      by_cases hiF : i ∈ F
      · simp only [hiF, ite_true, mul_zero, add_zero]
        exact ediam_rpow_le_ofReal_mul hn (by norm_num) hi0.le
          (ediam_closedBall_le_ofReal_two_mul _ hi0.le)
      · simp only [hiF, ite_false]
        refine (ediam_rpow_le_ofReal_mul hn (by norm_num : (0 : ℝ) ≤ 6) hi0.le ?_).trans
          le_add_self
        refine (ediam_closedBall_le_ofReal_two_mul _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
        linarith
    calc ∑' i : u, ediam (if i ∈ F then closedBall i.1.1 i.1.2
          else closedBall i.1.1 (3 * i.1.2)) ^ n
        ≤ ∑' i : u, (ENNReal.ofReal (2 ^ n) * g i +
            ENNReal.ofReal (6 ^ n) * (if i ∈ F then 0 else g i)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 ^ n) * ∑' i, g i +
            ENNReal.ofReal (6 ^ n) * ∑' x : {x // x ∉ F}, g x := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          congr 2
          have e1 : ∑' x : {x // x ∉ F}, g x = ∑' i, {x : u | x ∉ F}.indicator g i :=
            tsum_subtype {x : u | x ∉ F} g
          rw [e1]
          refine tsum_congr fun i => ?_
          by_cases hiF : i ∈ F <;> simp [Set.indicator, hiF]
      _ ≤ ENNReal.ofReal (2 ^ n) * (c⁻¹ * ν V) + ENNReal.ofReal ε := by
          gcongr
          calc ENNReal.ofReal (6 ^ n) * ∑' x : {x // x ∉ F}, g x
              ≤ ENNReal.ofReal (6 ^ n) * ENNReal.ofReal (ε / 6 ^ n) := by gcongr
            _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_mul h6.le]; congr 1; field_simp

/-- **Density lemma** (Federer 2.10.19(3)-type, sharp constant, notes' normalization). On a proper
metric space, if `t > 0`, `A ⊆ V` with `V` open, `n > 0`, and every `y ∈ A` has, for every `τ > 0`, some
`r ∈ (0, τ)` with `t ω_n rⁿ ≤ ν (B̄_r(y))`, then `t · Hⁿ(A) ≤ ν(V)`
(`Hⁿ = hausdorffMeasureNotes n`). Local finiteness of `ν` is not needed. -/
theorem hausdorffMeasureNotes_le_of_forall_frequently_measure_closedBall_ge (ν : Measure X)
    {n t : ℝ} (hn : 0 < n) (ht : 0 < t) {A V : Set X} (hV : IsOpen V) (hAV : A ⊆ V)
    (h : ∀ y ∈ A, ∀ τ > 0, ∃ r ∈ Ioo (0 : ℝ) τ,
      ENNReal.ofReal (t * unitBallVolume n * r ^ n) ≤ ν (closedBall y r)) :
    ENNReal.ofReal t * hausdorffMeasureNotes n A ≤ ν V := by
  by_cases hfin : ν V = ⊤
  · simp [hfin]
  have hω : 0 < unitBallVolume n := unitBallVolume_pos hn.le
  set c := ENNReal.ofReal (t * unitBallVolume n) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos ht hω)).ne'
  set D : ℝ≥0∞ := ENNReal.ofReal (2 ^ n) * (c⁻¹ * ν V) with hD
  have hDfin : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) hfin)
  have hcover := fun m : ℕ => exists_cover_density ν hn ht hV hAV hfin h
    (δ := 1 / (6 * ((m : ℝ) + 1))) (ε := 1 / ((m : ℝ) + 1)) (by positivity) (by positivity)
  choose u hu E hcov hdiam hsum using hcover
  haveI : ∀ m, Countable (u m) := fun m => (hu m).to_subtype
  have hr : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hH : μH[n] A ≤ liminf (fun m : ℕ => ∑' i : u m, ediam (E m i) ^ n) atTop :=
    hausdorffMeasure_le_liminf_tsum n A _ hr E
      (Eventually.of_forall fun m i => by
        refine (hdiam m i).trans (le_of_eq ?_)
        congr 1; field_simp)
      (Eventually.of_forall hcov)
  have hlim : liminf (fun m : ℕ => ∑' i : u m, ediam (E m i) ^ n) atTop ≤ D := by
    calc liminf (fun m : ℕ => ∑' i : u m, ediam (E m i) ^ n) atTop
        ≤ liminf (fun m : ℕ => D + ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum)
      _ = D := by
          refine Tendsto.liminf_eq ?_
          simpa using (tendsto_const_nhds (x := D)).add hr
  have hnorm : ENNReal.ofReal t * ENNReal.ofReal (hausdorffNormalization n) *
      ENNReal.ofReal (2 ^ n) = c := by
    rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (mul_pos ht
      (hausdorffNormalization_pos hn.le)).le, hc]
    congr 1
    unfold hausdorffNormalization
    rw [Real.rpow_neg two_pos.le]
    have : (2 : ℝ) ^ n ≠ 0 := (Real.rpow_pos_of_pos two_pos n).ne'
    field_simp
  rw [hausdorffMeasureNotes_apply_eq]
  calc ENNReal.ofReal t * (ENNReal.ofReal (hausdorffNormalization n) * μH[n] A)
      ≤ ENNReal.ofReal t * (ENNReal.ofReal (hausdorffNormalization n) * D) := by
        gcongr; exact hH.trans hlim
    _ = (ENNReal.ofReal t * ENNReal.ofReal (hausdorffNormalization n) * ENNReal.ofReal (2 ^ n)) *
          (c⁻¹ * ν V) := by rw [hD]; ring
    _ = ν V := by
        rw [hnorm, ← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

end RicciGeometry
