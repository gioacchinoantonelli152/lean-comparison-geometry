module

public import RicciGeometry.Comparison.TangentConeDimensionEuclid
public import RicciGeometry.Comparison.TangentConeDimensionTransfer
public import RicciGeometry.Comparison.TangentConeDimensionPacking
public import RicciGeometry.Comparison.LimitConstantDensityModel
public import RicciGeometry.Comparison.LimitConstantDensityLower

/-!
# The dimension count for tangent cones

Let `ν` be a measure on a proper metric space `X` with the Bishop–Gromov package
`IsBGMeasure n ν x₀` (`n ≥ 1`), let `x ∈ X` and let `(C, o)` be a tangent cone of `X` at `x`
(`IsTangentCone X x C o`).  The packing is done in `X` at the scales `r_j` of the blow-up
sequence (no manifolds, no good point):

* `IsTangentCone.succ_le_of_isometryEquiv_withLp` — if `C ≃ᵢ ℝᵏ × W` (`ℓ²` product) with
  `W` a geodesic space having two distinct points, then `k + 1 ≤ n`
  (a segment of `W` gives `≳ ε^{-(k+1)}` points that are `4ε`-separated in `B̄_R(o)`; their
  transfer to `X` gives `≳ ε^{-(k+1)}` disjoint balls of radius `ε r_j` in `B̄_{R' r_j}(x)`, and
  `card · εⁿ ≤ K`);
* `IsTangentCone.le_of_isometryEquiv_euclidean` — if `C ≃ᵢ ℝᵏ` then `n ≤ k`
  (`B̄_{r_j}(x)` is covered by `≲ δ^{-k}` balls of radius `3 δ r_j`, hence
  `limitDensity n ν x ≤ K δ^{n-k}` for all small `δ`, and `limitDensity n ν x > 0`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A tangent cone gives a blow-up sequence `r_j > 0`, `r_j ↓ 0` with weak convergence. -/
theorem exists_blowup_close {X : Type w} [MetricSpace X] [ProperSpace X] {C : Type v}
    [MetricSpace C] [ProperSpace C] {x : X} {o : C} (hC : IsTangentCone X x C o) :
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝[>] 0) ∧
      PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) X) (fun j ↦ toRescaled (r j) x) o := by
  obtain ⟨r, hr0, hrt, φ, hφ, hconv⟩ := hC
  exact ⟨fun j ↦ r (φ j), fun j ↦ hr0 _, tendsto_nhdsWithin_iff.2
    ⟨hrt.comp hφ.tendsto_atTop, Eventually.of_forall fun j ↦ hr0 _⟩,
    hconv.pointedGHCloseConverges⟩

/-- **H1.** If a tangent cone of `X` at `x` is isometric to `ℝᵏ × W` (`ℓ²` product) with `W` a
geodesic space with two distinct points, then `k + 1 ≤ n`. -/
theorem IsTangentCone.succ_le_of_isometryEquiv_withLp
    {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x₀ x : X} (hν : IsBGMeasure n ν x₀)
    {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x C o)
    {k : ℕ} {W : Type u} [MetricSpace W] (hW : IsGeodesicSpace W)
    (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {w w' : W} (hww : w ≠ w') : k + 1 ≤ n := by
  classical
  by_contra hlt
  have hnk : n ≤ k := by omega
  obtain ⟨r, hr0, hrt, hconv⟩ := exists_blowup_close hC
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : W, w₁ ≠ (e o).snd := by
    by_cases h : w = (e o).snd
    · exact ⟨w', by rw [← h]; exact hww.symm⟩
    · exact ⟨w, h⟩
  set L : ℝ := dist (e o).snd w₁ with hL
  have hLpos : 0 < L := dist_pos.2 hw₁.symm
  obtain ⟨γ, hγ0, -, hγ⟩ := hW (e o).snd w₁
  obtain ⟨K, hK⟩ := hν.card_mul_pow_le hn x (R := (2 + L) + 1) (by positivity)
  set A : ℝ := L / (5 * 4 ^ k) with hA
  have hApos : 0 < A := by positivity
  set ε : ℝ := min (1 / 2) (A / (|K| + 1)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεA : ε ≤ A / (|K| + 1) := min_le_right _ _
  obtain ⟨S, hS, hsepS, -, hS1, -⟩ := exists_euclid_net k (e o).fst (δ := 4 * ε) (by positivity)
    (by linarith)
  set m : ℕ := ⌊L / (5 * ε)⌋₊ + 1 with hm
  let pt : (𝔼 k) × ℕ → C := fun p ↦ e.symm (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
  have hγmem : ∀ i : ℕ, i < m → 5 * ε * (i : ℝ) ∈ Icc 0 L := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    have h1 : (i : ℝ) ≤ L / (5 * ε) := (Nat.cast_le.2 (by omega : i ≤ ⌊L / (5 * ε)⌋₊)).trans
      (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hdist : ∀ p ∈ S ×ˢ Finset.range m, ∀ q ∈ S ×ˢ Finset.range m, p ≠ q →
      4 * ε < dist (pt p) (pt q) := by
    intro p hp q hq hpq
    rw [Finset.mem_product, Finset.mem_range] at hp hq
    have hd : dist (pt p) (pt q) = dist (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
        (WithLp.toLp 2 (q.1, γ (5 * ε * q.2))) := by
      simp only [pt]; exact e.symm.dist_eq _ _
    rw [hd]
    by_cases hs : p.1 = q.1
    · have hne : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hs h)
      have h1 := WithLp.dist_snd_le (p := 2) (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
        (WithLp.toLp 2 (q.1, γ (5 * ε * q.2)))
      have h2 : dist (γ (5 * ε * p.2)) (γ (5 * ε * q.2)) = |5 * ε * p.2 - 5 * ε * q.2| :=
        hγ _ (hγmem _ hp.2) _ (hγmem _ hq.2)
      have h3 : (1 : ℝ) ≤ |(p.2 : ℝ) - q.2| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : (q.2 : ℝ) + 1 ≤ p.2 := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      have h4 : |5 * ε * p.2 - 5 * ε * q.2| = 5 * ε * |(p.2 : ℝ) - q.2| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * ε)]
      have h1' : dist (γ (5 * ε * p.2)) (γ (5 * ε * q.2)) ≤ dist
          (WithLp.toLp 2 (p.1, γ (5 * ε * p.2))) (WithLp.toLp 2 (q.1, γ (5 * ε * q.2))) := h1
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 5 * ε)]
    · have h1 := WithLp.dist_fst_le (p := 2) (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
        (WithLp.toLp 2 (q.1, γ (5 * ε * q.2)))
      have h1' : dist p.1 q.1 ≤ dist
          (WithLp.toLp 2 (p.1, γ (5 * ε * p.2))) (WithLp.toLp 2 (q.1, γ (5 * ε * q.2))) := h1
      have := hsepS p.1 hp.1 q.1 hq.1 hs
      linarith
  have hinj : Set.InjOn pt ↑(S ×ˢ Finset.range m) := fun p hp q hq hpq ↦ by
    by_contra hne
    have := hdist p hp q hq hne
    rw [hpq, dist_self] at this
    linarith
  have hmem : ↑((S ×ˢ Finset.range m).image pt) ⊆ closedBall o (2 + L) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [Finset.mem_product, Finset.mem_range] at hp
    rw [mem_closedBall]
    have hd : dist (pt p) o = dist (WithLp.toLp 2 (p.1, γ (5 * ε * p.2))) (e o) := by
      simp only [pt]
      rw [← e.dist_eq]; simp
    rw [hd]
    have h1 : dist p.1 (e o).fst ≤ 2 := mem_closedBall.1 (hS (Finset.mem_coe.2 hp.1))
    have h2 : dist (γ (5 * ε * p.2)) (e o).snd ≤ L := by
      have := hγ _ (hγmem _ hp.2) 0 ⟨le_rfl, hLpos.le⟩
      rw [hγ0] at this
      rw [this, sub_zero, abs_of_nonneg (hγmem _ hp.2).1]
      exact (hγmem _ hp.2).2
    exact (dist_withLp_le _ _).trans (add_le_add h1 h2)
  have hsepP : ∀ a ∈ (S ×ˢ Finset.range m).image pt, ∀ b ∈ (S ×ˢ Finset.range m).image pt,
      a ≠ b → 4 * ε < dist a b := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact hdist p hp q hq (fun h ↦ hab (by rw [h]))
  have hcardP : ((S ×ˢ Finset.range m).image pt).card = S.card * m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have hrt' : Tendsto r atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hrt
  obtain ⟨j, ⟨F, hFsub, hFsep, hFcard⟩, hrj⟩ := ((eventually_exists_separated hr0 hconv hε
    (by linarith) _ hmem hsepP).and (hrt'.eventually (ge_mem_nhds one_pos))).exists
  have hKF := hK (r j) (hr0 j) hrj ε hε (by linarith) F hFsub hFsep
  have hFc : (S.card : ℝ) * m ≤ F.card := by
    rw [hcardP] at hFcard; exact_mod_cast hFcard
  have hmL : L / (5 * ε) ≤ m := by
    rw [hm]; push_cast
    exact (Nat.lt_floor_add_one _).le
  have hεn : ε ^ k ≤ ε ^ n := pow_le_pow_of_le_one hε.le (by linarith) hnk
  have hcard0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h1 : (S.card : ℝ) * (L / (5 * ε)) * ε ^ k ≤ K := by
    calc _ ≤ (S.card : ℝ) * m * ε ^ n := by gcongr
      _ ≤ (F.card : ℝ) * ε ^ n := by gcongr
      _ ≤ K := hKF
  have h2 : (S.card : ℝ) * (L / (5 * ε)) * ε ^ k =
      ((S.card : ℝ) * (4 * ε) ^ k) * (A / ε) := by
    rw [hA, mul_pow]; field_simp
  have h3 : A / ε ≤ ((S.card : ℝ) * (4 * ε) ^ k) * (A / ε) :=
    le_mul_of_one_le_left (by positivity) hS1
  have h4 : |K| + 1 ≤ A / ε := by
    rw [le_div_iff₀ hε]; rw [le_div_iff₀ (by positivity)] at hεA; linarith
  linarith [le_abs_self K]

/-- **H2.** If a tangent cone of `X` at `x` is isometric to `ℝᵏ`, then `n ≤ k`. -/
theorem IsTangentCone.le_of_isometryEquiv_euclidean
    {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x₀ x : X} (hν : IsBGMeasure n ν x₀)
    {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x C o)
    {k : ℕ} (e : C ≃ᵢ 𝔼 k) : n ≤ k := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr0, hrt, hconv⟩ := exists_blowup_close hC
  have hθpos := limitDensity_pos hν x
  have hθtop := limitDensity_ne_top hν x
  set θ := limitDensity n ν x with hθ
  have hlim : Tendsto (fun j ↦ ν (ball x (r j)) /
      ENNReal.ofReal (volModel n (lvbK n) (r j))) atTop (𝓝 θ) :=
    (tendsto_ratio_limitDensity hν hn x).comp hrt
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → θ.toReal ≤ 6 ^ k * 4 ^ n * δ := by
    intro δ hδ hδ1
    obtain ⟨S, -, -, hcov, -, hcard⟩ := exists_euclid_net k (e o) hδ (by linarith)
    have hcovC : closedBall o (1 + 1) ⊆ ⋃ s ∈ S.image e.symm, closedBall s δ := by
      intro z hz
      have hz' : e z ∈ closedBall (e o) 2 := by
        rw [mem_closedBall, e.dist_eq]; rw [mem_closedBall] at hz; linarith
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hcov hz')
      refine mem_iUnion₂.2 ⟨e.symm s, Finset.mem_image_of_mem _ hs, ?_⟩
      rw [mem_closedBall, ← e.dist_eq]
      simpa using mem_closedBall.1 hzs
    have hev := eventually_exists_cover hr0 hconv (R := 1) zero_le_one hδ (S.image e.symm) hcovC
    have hg : Tendsto (fun j ↦ (S.card : ℝ≥0∞) * (ENNReal.ofReal (volModel n (lvbK n) (4 * δ * r j)) /
        ENNReal.ofReal (volModel n (lvbK n) (1 * r j)))) atTop
        (𝓝 ((S.card : ℝ≥0∞) * ENNReal.ofReal ((4 * δ / 1) ^ n))) :=
      ENNReal.Tendsto.const_mul
        ((tendsto_ofReal_lvbVol_div hn (c := 4 * δ) (d := 1) (by positivity) one_pos).comp hrt)
        (Or.inr (ENNReal.natCast_ne_top _))
    have hle : ∀ᶠ j in atTop, ν (ball x (r j)) /
        ENNReal.ofReal (volModel n (lvbK n) (r j)) ≤ (S.card : ℝ≥0∞) *
        (ENNReal.ofReal (volModel n (lvbK n) (4 * δ * r j)) /
          ENNReal.ofReal (volModel n (lvbK n) (1 * r j))) := by
      filter_upwards [hev, eventually_mem_of_tendsto_nhdsWithin hrt] with j hj hrj
      obtain ⟨S', hS'cov, hS'card⟩ := hj
      have hrj : 0 < r j := hrj
      rw [one_mul, ← mul_div_assoc]
      refine ENNReal.div_le_div_right ?_ _
      calc ν (ball x (r j)) ≤ ν (closedBall x (1 * r j)) :=
            measure_mono (by rw [one_mul]; exact ball_subset_closedBall)
        _ ≤ ν (⋃ y ∈ S', closedBall y (3 * δ * r j)) := measure_mono hS'cov
        _ ≤ ∑ y ∈ S', ν (closedBall y (3 * δ * r j)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ y ∈ S', ENNReal.ofReal (volModel n (lvbK n) (4 * δ * r j)) :=
            Finset.sum_le_sum fun y _ ↦ (measure_mono (closedBall_subset_ball (by
              nlinarith [mul_pos hδ hrj]))).trans (hν.ball_le y _ (by positivity))
        _ = S'.card * ENNReal.ofReal (volModel n (lvbK n) (4 * δ * r j)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S.card * ENNReal.ofReal (volModel n (lvbK n) (4 * δ * r j)) := by
            gcongr
            exact hS'card.trans Finset.card_image_le
    have hθle := le_of_tendsto_of_tendsto hlim hg hle
    have hreal : θ.toReal ≤ (S.card : ℝ) * (4 * δ) ^ n := by
      have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hθle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        div_one] at this
    have hS6 : (S.card : ℝ) * δ ^ k ≤ 6 ^ k := by
      have h := mul_le_mul_of_nonneg_right hcard (pow_nonneg (two_pos (α := ℝ)).le k)
      have e1 : (S.card : ℝ) * (δ / 2) ^ k * 2 ^ k = S.card * δ ^ k := by
        rw [div_pow]; field_simp
      have e2 : (3 : ℝ) ^ k * 2 ^ k = 6 ^ k := by rw [← mul_pow]; norm_num
      rwa [e1, e2] at h
    have hδn : δ ^ n ≤ δ ^ k * δ := by
      calc δ ^ n = δ ^ k * δ ^ (n - k) := by rw [← pow_add]; congr 1; omega
        _ ≤ δ ^ k * δ := by
            gcongr
            exact pow_le_of_le_one hδ.le hδ1 (by omega)
    calc θ.toReal ≤ (S.card : ℝ) * (4 * δ) ^ n := hreal
      _ = 4 ^ n * ((S.card : ℝ) * δ ^ n) := by rw [mul_pow]; ring
      _ ≤ 4 ^ n * ((S.card : ℝ) * (δ ^ k * δ)) := by gcongr
      _ = 4 ^ n * (((S.card : ℝ) * δ ^ k) * δ) := by ring
      _ ≤ 4 ^ n * (6 ^ k * δ) := by gcongr
      _ = _ := by ring
  have hθ0 : 0 < θ.toReal := ENNReal.toReal_pos hθpos.ne' hθtop
  set B : ℝ := 6 ^ k * 4 ^ n with hB
  have hBpos : 0 < B := by positivity
  have := key (min 1 (θ.toReal / (2 * B))) (lt_min one_pos (by positivity)) (min_le_left _ _)
  have h2 : min 1 (θ.toReal / (2 * B)) ≤ θ.toReal / (2 * B) := min_le_right _ _
  rw [mul_comm B] at this
  have h3 : B * min 1 (θ.toReal / (2 * B)) ≤ θ.toReal / 2 := by
    calc _ ≤ B * (θ.toReal / (2 * B)) := by gcongr
      _ = _ := by field_simp
  rw [hB] at h3
  nlinarith

end RicciGeometry
