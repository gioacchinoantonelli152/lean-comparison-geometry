module

public import IntermediateCurvature.Splitting.QSAssembly

/-!
# The finite product approximation

Let `M` be complete,
connected, of dimension `n ≥ 2`, `Ric ≥ -α/t²`, `u : Fin k → M → ℝ` harmonic on
`B_{R₀ t}(q)` (`R₀ = qsRad5 k K R Rg`) with `|∇uᵃ| ≤ K`, `u(q) = 0` and
`∫_{B_{R₀ t}} splitDefect1 u t ≤ α μ(B_{R₀ t})`, `α ≤ qsAlpha5 n k K R Rg ε`. Then
**`exists_finite_product_approx`** gives a finite `Y₀ ⊂ M` (induced metric), `a₀ ∈ Y₀` and
`f : M → ℝᵏ × Y₀` with

* `GHClose f q (0, a₀) (R t) (ε t)`;
* `|pr₁ f - u| ≤ ε t` on `B̄_{R t}(q)`;
* `Y₀` has `ε t`-midpoints on `B̄_{Rg t}(a₀)`;
* `CoveredBy a₀ (R', θ') ↦ qsCover n (R'/t) (θ'/t)` (the rescaled covering of GEO).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

attribute [local irreducible] qsFlow

open QSSetup (qsBack)

/-- The covering function of the fibre (Q-5: centres moved into `Y₀` double `θ`). -/
def qsCover (n : ℕ) (R θ : ℝ) : ℕ := coverNum n R (θ / 2)

/-- The error arithmetic of the net map. -/
theorem qsNetErr_le {k : ℕ} {K R Rg ε t : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) :
    qsNetErr (qsL k K) ((qsL k K + 1) * qsCell k K R Rg ε * t) ((qsCell k K R Rg ε * t) ^ 2)
      (qsW k K R Rg * t) (qsCell k K R Rg ε * t) ≤ ε * t := by
  set r := qsCell k K R Rg ε
  set W := qsW k K R Rg
  set L := qsL k K
  have hr : 0 < r := qsCell_pos hK hR hRg hε
  have hr1 : (L + 1) * r ≤ 1 / 4000 := qsCell_le_one hK hR hRg hε hε1
  have hL : 0 ≤ L := qsL_nonneg hK
  have hW : 1 ≤ W := one_le_qsW hK hR hRg
  have hmul : r * (4000 * W * (L + 1) ^ 2) = ε ^ 2 := qsCell_mul hK hR hRg hε hε1
  have hr' : r ≤ 1 := by nlinarith
  have hWL : 1 ≤ W * (L + 1) := by nlinarith
  have hy0 : 0 ≤ W * (L + 1) * r := by positivity
  have h1 : 2 * r ^ 2 ≤ 2 * (W * (L + 1) * r) := by
    have := mul_le_mul_of_nonneg_left (hr'.trans hWL) hr.le
    nlinarith
  have h2 : 10 * (W * (L + 1) * r) ≤ ε ^ 2 / 400 := by
    have e : W * (L + 1) * r * (4000 * (L + 1)) = ε ^ 2 := by rw [← hmul]; ring
    have := mul_le_mul_of_nonneg_left (show (4000 : ℝ) ≤ 4000 * (L + 1) by linarith) hy0
    linarith
  have hin : 2 * (r * t) ^ 2 + 8 * (W * t) * ((L + 1) * r * t) ≤ (ε * t / 20) ^ 2 := by
    have key : 2 * r ^ 2 + 8 * (W * (L + 1) * r) ≤ ε ^ 2 / 400 := by linarith
    calc 2 * (r * t) ^ 2 + 8 * (W * t) * ((L + 1) * r * t)
        = t ^ 2 * (2 * r ^ 2 + 8 * (W * (L + 1) * r)) := by ring
      _ ≤ t ^ 2 * (ε ^ 2 / 400) := mul_le_mul_of_nonneg_left key (sq_nonneg t)
      _ = (ε * t / 20) ^ 2 := by ring
  have hs : √(2 * (r * t) ^ 2 + 8 * (W * t) * ((L + 1) * r * t)) ≤ ε * t / 20 :=
    (Real.sqrt_le_sqrt hin).trans (Real.sqrt_sq (by positivity)).le
  have hlin : (L + 1) * r ≤ ε / 4000 := by
    have e : (L + 1) * r * (4000 * (W * (L + 1))) = ε ^ 2 := by rw [← hmul]; ring
    have hx : 0 ≤ (L + 1) * r := by positivity
    have := mul_le_mul_of_nonneg_left (show (4000 : ℝ) ≤ 4000 * (W * (L + 1)) by linarith) hx
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    linarith
  have hlt := mul_le_mul_of_nonneg_right hlin ht.le
  have hεt := mul_pos hε ht
  unfold qsNetErr
  have e : (L + 1) * r * t + (L + 1) * (r * t) = 2 * ((L + 1) * r * t) := by ring
  rw [e]
  linarith

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Uniform covering of a bounded finite subset** (BG nets, Q-5). -/
theorem coveredBy_of_bounded (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE (m + 1) M (-κ)) {Y₀ : Finset (MetricOf M)} {a₀ : MetricOf M}
    (ha₀ : a₀ ∈ Y₀) {ρ t : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (hY : ∀ y ∈ Y₀, dist y a₀ ≤ ρ)
    (hκρ : κ * (3 * ρ) ^ 2 ≤ 1) :
    CoveredBy (⟨a₀, ha₀⟩ : Y₀) (fun R' θ' ↦ qsCover (m + 1) (R' / t) (θ' / t)) := by
  classical
  intro R' θ' hR' hθ'
  have hscale : qsCover (m + 1) (R' / t) (θ' / t) = coverNum (m + 1) R' (θ' / 2) := by
    rw [qsCover, ← coverNum_mul (m + 1) ht (by positivity : 0 < θ' / t / 2)]
    congr 1
    · field_simp
    · field_simp
  dsimp only
  rw [hscale]
  by_cases hθρ : ρ < θ' / 2
  · refine ⟨{⟨a₀, ha₀⟩}, ?_, fun y _ ↦ ?_⟩
    · rw [Finset.card_singleton]; exact one_le_coverNum _ hR'.le (by positivity)
    · refine mem_iUnion₂.2 ⟨⟨a₀, ha₀⟩, Finset.mem_singleton_self _, ?_⟩
      rw [mem_closedBall, Subtype.dist_eq]
      linarith [hY y.1 y.2]
  push Not at hθρ
  set R'' := min R' ρ with hR''
  have hR''0 : 0 ≤ R'' := le_min hR'.le hρ
  have hκR : κ * (2 * R'' + θ' / 2) ^ 2 ≤ 1 := by
    have h1 : 2 * R'' + θ' / 2 ≤ 3 * ρ := by
      have := min_le_right R' ρ; linarith
    have h2 : (2 * R'' + θ' / 2) ^ 2 ≤ (3 * ρ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  obtain ⟨s, hs, -, hcov⟩ := exists_finset_cover_closedEBall (n := m + 1) (M := M) (by omega) hμ hR''0
    (by positivity : 0 < θ' / 2) hκ hκR hRic (ofMetricOf a₀)
  have hs' : closedBall a₀ R' ∩ (Y₀ : Set (MetricOf M)) ⊆
      ⋃ c ∈ s.image toMetricOf, closedBall c (θ' / 2) := by
    rintro y ⟨hy, hyY⟩
    rw [mem_closedBall] at hy
    have hyR : dist y a₀ ≤ R'' := le_min hy (hY y hyY)
    have hy' : ofMetricOf y ∈ closedEBall (ofMetricOf a₀) (ENNReal.ofReal R'') :=
      (mem_closedEBall_ofReal_iff_dist (M := M) hR''0).2 hyR
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (hcov hy')
    refine mem_iUnion₂.2 ⟨toMetricOf w, Finset.mem_image_of_mem _ hw, ?_⟩
    rw [mem_closedBall]
    exact (mem_closedEBall_ofReal_iff_dist (M := M) (by positivity)).1 hyw
  obtain ⟨s'', hcard, hcov''⟩ := exists_cover_fibre Y₀ ha₀ _ hs'
  refine ⟨s'', hcard.trans (Finset.card_image_le.trans (hs.trans ?_)), hcov''⟩
  exact coverNum_mono _ (by positivity) hR''0 (min_le_left _ _)

/-- **The finite product approximation** (Q5), in dimension `m + 1`. -/
theorem exists_finite_product_approx_succ (hm : 0 < m) (hμ : IsRiemannianVolume (m + 1) M μ)
    {k : ℕ} {K R Rg ε t α : ℝ} (hK : 0 < K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (ht : 0 < t) (hα0 : 0 ≤ α) (hα : α ≤ qsAlpha5 (m + 1) k K R Rg ε)
    (hRic : RicciGE (m + 1) M (-(α / t ^ 2))) {q : M} {u : Fin k → M → ℝ}
    (hu : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (u a)
      (eball q (ENNReal.ofReal (qsRad5 k K R Rg * t))))
    (harm : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal (qsRad5 k K R Rg * t)),
      rlap (𝔼 (m + 1)) (u a) y = 0)
    (hgrad : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal (qsRad5 k K R Rg * t)),
      ‖rgrad (E := 𝔼 (m + 1)) (u a) y‖ ≤ K)
    (hq : ∀ a, u a q = 0)
    (hdef : ∫⁻ y in eball q (ENNReal.ofReal (qsRad5 k K R Rg * t)),
        ENNReal.ofReal (splitDefect1 (n := m + 1) u t y) ∂μ ≤
      ENNReal.ofReal α * μ (eball q (ENNReal.ofReal (qsRad5 k K R Rg * t)))) :
    ∃ (Y₀ : Finset (MetricOf M)) (a₀ : MetricOf M) (ha₀ : a₀ ∈ Y₀)
      (f : MetricOf M → WithLp 2 ((𝔼 k) × Y₀)),
      GHClose f (toMetricOf q) (WithLp.toLp 2 (0, ⟨a₀, ha₀⟩)) (R * t) (ε * t) ∧
      (∀ z ∈ closedEBall q (ENNReal.ofReal (R * t)),
        ‖(f (toMetricOf z)).fst - qsVec u z‖ ≤ ε * t) ∧
      HasMidpointsOn (closedBall (⟨a₀, ha₀⟩ : Y₀) (Rg * t)) (ε * t) ∧
      CoveredBy (⟨a₀, ha₀⟩ : Y₀) (fun R' θ' ↦ qsCover (m + 1) (R' / t) (θ' / t)) := by
  classical
  set r := qsCell k K R Rg ε with hr_def
  set W := qsW k K R Rg with hW_def
  set Rn := qsRn k K R Rg with hRn_def
  set Rp := qsRp k K R Rg with hRp_def
  set L := qsL k K with hL_def
  set N := qsGridN k K R Rg ε with hN_def
  have hr : 0 < r := qsCell_pos hK.le hR hRg hε
  have hr1 : (L + 1) * r ≤ 1 / 4000 := qsCell_le_one hK.le hR hRg hε hε1
  have hL : 0 ≤ L := qsL_nonneg hK.le
  have hW1 : 1 ≤ W := one_le_qsW hK.le hR hRg
  have hRp2 : 2 ≤ Rp := two_le_qsRp hK.le hR hRg
  have hRpe : Rp = Rn + 2 + 2 * L * W := rfl
  have hWe : W = k * (R + 1) + L * (Rn + 1) + 1 := rfl
  have hRne : Rn = 2 * (Rg + R) + 2 * (L + 1) ^ 2 * (R + 1) := rfl
  have hLK : (k : ℝ) * K = L := rfl
  have hRn : 0 ≤ Rn := qsRn_nonneg hK.le hR hRg
  have hr' : r ≤ 1 / 4000 := by nlinarith
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hLWt : 0 ≤ L * W * t := mul_nonneg (mul_nonneg hL hW0) ht.le
  have hRnRp : Rn ≤ Rp := by rw [hRpe]; linarith only [mul_nonneg hL hW0]
  have hrt0 : 0 ≤ r * t := by positivity
  have hrtt : r * t ≤ t := by nlinarith only [hr', ht, hr]
  have hR5 : qsRad5 k K R Rg * t = 2 * (2 * (Rp * t)) := by
    rw [qsRad5, hRp_def]; ring
  have hα1 : α ≤ 1 / (4 * qsRad5 k K R Rg ^ 2) := hα.trans (min_le_left _ _)
  rw [qsRad5, le_div_iff₀ (by positivity), ← hRp_def] at hα1
  -- the cut-off
  have hsubB : eball q (ENNReal.ofReal (2 * (Rp * t))) ⊆
      eball q (ENNReal.ofReal (qsRad5 k K R Rg * t)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by rw [hR5]; nlinarith))
  obtain ⟨ũ, hS⟩ := exists_qsSetup (n := m + 1) (q := q) (u := u) (K := K)
    (ρ₁ := 2 * (Rp * t)) (by positivity) (fun a ↦ by rw [← hR5]; exact hu a)
    (fun a y hy ↦ harm a y (hsubB hy)) (fun a y hy ↦ hgrad a y (hsubB hy))
  -- the net
  have hκR : α / t ^ 2 * (2 * (Rn * t) + r / 2 * t) ^ 2 ≤ 1 := by
    have e : α / t ^ 2 * (2 * (Rn * t) + r / 2 * t) ^ 2 = α * (2 * Rn + r / 2) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    rw [e]
    have hb : 2 * Rn + r / 2 ≤ 8 * Rp := by linarith only [hRnRp, hr', hRp2, hRn]
    have hb2 : (2 * Rn + r / 2) ^ 2 ≤ (8 * Rp) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    linarith only [mul_le_mul_of_nonneg_left hb2 hα0, hα1]
  obtain ⟨s, hs, hsmem, hcov⟩ := exists_finset_cover_closedEBall (n := m + 1) (by omega) hμ
    (by positivity : 0 ≤ Rn * t) (by positivity : 0 < r / 2 * t) (by positivity) hκR hRic q
  rw [coverNum_mul _ ht (by positivity)] at hs
  have hcov' : closedEBall q (ENNReal.ofReal (Rn * t)) ⊆
      ⋃ w ∈ s, closedEBall w (ENNReal.ofReal (r * t / 2)) := by
    rw [show r * t / 2 = r / 2 * t by ring]; exact hcov
  -- the directions
  set h := r * t / (k + 1) with hh
  have hh0 : 0 < h := by positivity
  set D : Finset (𝔼 k) := qsGrid k N h ∪ Finset.univ.image (fun i : s ↦ qsVec u i) with hD
  have hvD : ∀ i : s, qsVec u i ∈ D := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hNh : R * t ≤ N * h := by
    have h1 : R * (k + 1) / r ≤ N := Nat.le_ceil _
    rw [hh]
    calc R * t = R * (k + 1) / r * (r * t / (k + 1)) := by field_simp
      _ ≤ N * (r * t / (k + 1)) := by gcongr
  have hNh' : (k : ℝ) * N * h ≤ k * (R + 1) * t := by
    have h1 : (N : ℝ) < R * (k + 1) / r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (N : ℝ) * h ≤ R * t + h := by
      have := mul_lt_mul_of_pos_right h1 hh0
      calc (N : ℝ) * h ≤ (R * (k + 1) / r + 1) * h := this.le
        _ = R * t + h := by rw [hh]; field_simp
    have h3 : h ≤ t := by
      rw [hh, div_le_iff₀ (by positivity)]
      have hk0 : (0 : ℝ) ≤ k * t := by positivity
      linarith only [hrtt, hk0]
    calc (k : ℝ) * N * h = k * (N * h) := by ring
      _ ≤ k * (R * t + t) := by gcongr; linarith
      _ = k * (R + 1) * t := by ring
  have hDnet : ∀ w : 𝔼 k, ‖w‖ ≤ R * t → ∃ w' ∈ D, ‖w - w'‖ ≤ r * t := by
    intro w hw
    obtain ⟨g, hg, hwg⟩ := exists_mem_qsGrid hh0 (hw.trans hNh)
    refine ⟨g, Finset.mem_union_left _ hg, hwg.trans ?_⟩
    rw [hh, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith only [hrt0]
  have hqball : q ∈ eball q (ENNReal.ofReal ((Rn + 2) * t)) :=
    mem_eball_self (by simp; positivity)
  have hDW : ∀ w ∈ D, ‖w‖ ≤ W * t := by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · refine (norm_le_of_mem_qsGrid hh0.le hw).trans (hNh'.trans ?_)
      rw [hWe]
      linarith only [mul_nonneg (mul_nonneg hL (by linarith : (0 : ℝ) ≤ Rn + 1)) ht.le, ht.le]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      have hi : (i : M) ∈ eball q (ENNReal.ofReal ((Rn + 2) * t)) := by
        have := (mem_closedEBall_ofReal_iff_dist (by positivity)).1 (hsmem i i.2)
        rw [mem_eball_ofReal_iff_dist]; linarith only [this, ht]
      have h1 := hS.norm_qsVec_sub_le hK.le (by rw [hRpe]; linarith only [hLWt]) hi hqball
      have hq0 : qsVec u q = 0 := by ext a; simp [qsVec, hq]
      rw [hq0, sub_zero] at h1
      have h2 := (mem_closedEBall_ofReal_iff_dist (by positivity)).1 (hsmem i i.2)
      have h3 : (k : ℝ) * K * (edist (i : M) q).toReal ≤ L * (Rn * t) := by
        rw [hLK]; exact mul_le_mul_of_nonneg_left h2 hL
      rw [hWe]
      have hkR : (0 : ℝ) ≤ k * (R + 1) * t := by positivity
      linarith only [h1, h3, mul_nonneg hL ht.le, hkR, ht.le]
  have hDcard : D.card ≤ qsNdir (m + 1) k K R Rg ε := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [qsNdir]
    gcongr
    · exact card_qsGrid_le k N h
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe]; exact hs)
  -- good samples and the net structure
  obtain ⟨z, hz, hcl1, hcl2, hgram⟩ := exists_good_samples hm hμ hK hR hRg hε hε1 ht hα0 hα
    hRic hS hdef s hs hsmem (fun i ↦ qsVec u i) D hvD hDcard hDW
  obtain ⟨hnet, hpos⟩ := isQSNet_of_samples hK hR hRg hε hε1 ht hS hq s hsmem hcov' D hvD
    hDnet hDW z hz hcl1 hcl2 hgram
  have hX : HasApproxSegments (MetricOf M) :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 (m + 1)) M).hasApproxSegments
  have hrt : 0 < r * t := by positivity
  have he : 0 ≤ (L + 1) * r * t := by positivity
  have hsmall : L * ((L + 1) * r * t + L * (r * t)) + r * t ≤ (L + 1) * t := by
    have h1 : L * ((L + 1) * r) ≤ L * (1 / 4000) := mul_le_mul_of_nonneg_left hr1 hL
    have hLr : L * r ≤ 1 / 4000 := by linarith only [hr1, hr.le]
    have h2 : L * (L * r) ≤ L * (1 / 4000) := mul_le_mul_of_nonneg_left hLr hL
    have hsum : L * ((L + 1) * r) + L * (L * r) + r ≤ L + 1 := by
      linarith only [h1, h2, hr', hL]
    calc L * ((L + 1) * r * t + L * (r * t)) + r * t
        = (L * ((L + 1) * r) + L * (L * r) + r) * t := by ring
      _ ≤ (L + 1) * t := mul_le_mul_of_nonneg_right hsum ht.le
  have hq1 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
  have hq3 : 2 * (L + 1) * (R + 1) * t ≤ 2 * (L + 1) ^ 2 * (R + 1) * t := by
    have := mul_le_mul_of_nonneg_right hq1 (by positivity : (0 : ℝ) ≤ 2 * (R + 1) * t)
    linarith only [this]
  have hLr' : L * (R * t + r * t) ≤ L * (R * t) + L * t := by
    have := mul_le_mul_of_nonneg_left hrtt hL
    linarith only [this]
  have hpos3 := mul_nonneg (mul_nonneg hL hR) ht.le
  have hpos4 := mul_nonneg hRg ht.le
  have hpos5 := mul_nonneg hR ht.le
  obtain ⟨a₀, ha₀, f, hd₀, hGH, hfst, hmid⟩ := hnet.exists_map hX (Rg := Rg * t) hrt hL he
    (sq_nonneg _) (by positivity) (by positivity)
    (by rw [← hRn_def, ← hL_def, ← hr_def, hRne]; linarith only [hsmall, hq3, hLr', hpos3, hpos4, hpos5, ht.le,
      mul_nonneg hL ht.le])
    (by rw [← hRn_def, ← hL_def, ← hr_def, hRne]; linarith only [hsmall, hq3, hpos3, hpos4, hpos5, ht.le, mul_nonneg hL ht.le])
  have herr := qsNetErr_le (k := k) hK.le hR hRg hε hε1 ht
  refine ⟨qsFibre (fun i : s ↦ toMetricOf (qsBack m ũ (qsVec u i) (z i))), a₀, ha₀, f,
    ⟨hGH.dist_base.trans herr, hGH.distortion.mono subset_rfl herr,
      fun y hy ↦ (hGH.dense y hy).imp fun x hx ↦ ⟨hx.1, hx.2.trans herr⟩⟩,
    fun x hx ↦ (hfst (toMetricOf x) ((mem_closedEBall_iff_toMetricOf (by positivity)).1 hx)).trans
      herr, hmid.mono subset_rfl herr, ?_⟩
  -- the covering
  have hκ : 0 ≤ α / t ^ 2 := by positivity
  refine coveredBy_of_bounded hμ hκ hRic ha₀ ht (ρ := 2 * (Rp * t)) (by positivity)
    (fun y hy ↦ ?_) ?_
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_qsFibre _ hy
    obtain ⟨j, rfl⟩ := exists_eq_of_mem_qsFibre _ ha₀
    have h1 := hpos i
    have h2 := hpos j
    have h3 := dist_triangle (toMetricOf (qsBack m ũ (qsVec u i) (z i))) (toMetricOf q)
      (toMetricOf (qsBack m ũ (qsVec u j) (z j)))
    have h4 := dist_comm (toMetricOf q) (toMetricOf (qsBack m ũ (qsVec u j) (z j)))
    linarith only [h1, h2, h3, h4]
  · have e : α / t ^ 2 * (3 * (2 * (Rp * t))) ^ 2 = α * (36 * Rp ^ 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    rw [e]; linarith only [hα1, mul_nonneg hα0 (sq_nonneg Rp)]

end IntermediateCurvature
