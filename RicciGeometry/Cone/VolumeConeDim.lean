module

public import RicciGeometry.Cone.VolumeConeBlowup
public import RicciGeometry.Cone.VolumeConeGrid
public import RicciGeometry.Cone.VolumeConePack

/-!
# The Euclidean blow-up limit has dimension `n`

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100). In the setting of `VolumeConeBlowup.lean` (complete
`n`-manifolds with `Ric ≥ −(n − 1)`, scales `s_i → 0`, `θ_{p_i}(R s_i) → 1`), if the rescaled
components converge weakly to `(T, o)` and `T ≃ᵢ ℝᵏ` with `o ↦ 0`, then `k = n`:

* `k < n` is impossible: the grid covers `B̄_2(0) ⊂ ℝᵏ` by `≲ r⁻ᵏ` balls of radius `r`, which lift
  to a cover of `B_{s_i}(p_i)` by `≲ r⁻ᵏ` balls of radius `4 r s_i`; Bishop–Gromov bounds their total
  volume by `≲ r^{n−k} V(n, −1, s_i)`, against `θ_{p_i}(s_i) → 1`;
* `k > n` is impossible: a grid packing of `B̄_1(0) ⊂ ℝᵏ` by `≳ r⁻ᵏ` points at mutual distance
  `≥ 4r` lifts to `≳ r⁻ᵏ` disjoint balls `B_{r s_i}(a) ⊂ B_{3 s_i}(p_i)`, each of volume
  `≳ rⁿ V(n, −1, s_i)` (Bishop–Gromov from `p_i`).

* **`eq_dim_of_blowup`** (grid packing and model bounds in `VolumeConePack.lean`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **The dimension of a Euclidean blow-up limit is `n`.** -/
theorem eq_dim_of_blowup (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p : ∀ i, M i} {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0))
    (hpinch : ∀ R > 0, Tendsto (fun i ↦ bgRatio n (μ i) (p i) (R * s i)) atTop (𝓝 1))
    {T : Type v} [MetricSpace T] {o : T}
    (hconv : PointedGHCloseConverges (X := fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
      (fun i ↦ toRescaled (s i) (PointedComponent.base n (p i))) o)
    {k : ℕ} (e : T ≃ᵢ 𝔼 k) (he : e o = 0) : k = n := by
  classical
  have hn0 : 0 < n := hn
  obtain ⟨Tn, εn, f, hT, hε, hev⟩ := hconv
  -- the maps into `ℝᵏ`
  set g : ∀ i, Rescaled (s i) (PointedComponent n (p i)) → 𝔼 k := fun i a ↦ e (f i a) with hg
  set base : ∀ i, Rescaled (s i) (PointedComponent n (p i)) :=
    fun i ↦ toRescaled (s i) (PointedComponent.base n (p i)) with hbase
  set pt : ∀ i, Rescaled (s i) (PointedComponent n (p i)) → M i :=
    fun i a ↦ pcVal (ofRescaled a) with hpt
  have hdist : ∀ i (a b : Rescaled (s i) (PointedComponent n (p i))),
      dist a b = (s i)⁻¹ * (edist (pt i a) (pt i b)).toReal := fun i a b ↦ by
    rw [dist_rescaled (hs i), dist_pc]
  have hfin : ∀ i (a b : Rescaled (s i) (PointedComponent n (p i))), edist (pt i a) (pt i b) ≠ ⊤ :=
    fun i a b ↦ edist_pc_ne_top _ _
  have hptb : ∀ i, pt i (base i) = p i := fun i ↦ rfl
  -- edist in `M` from rescaled distances
  have hball : ∀ i (a b : Rescaled (s i) (PointedComponent n (p i))) (ρ : ℝ),
      dist a b < ρ → pt i b ∈ eball (pt i a) (ENNReal.ofReal (s i * ρ)) := by
    intro i a b ρ h
    rw [hdist, inv_mul_lt_iff₀ (hs i)] at h
    rw [mem_eball', ← ENNReal.ofReal_toReal (hfin i a b)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 h
  -- points of `B_{ρ s}(p)` come from the rescaled component
  have hlift : ∀ i (x : M i) (ρ : ℝ), x ∈ eball (p i) (ENNReal.ofReal (s i * ρ)) →
      ∃ z : Rescaled (s i) (PointedComponent n (p i)), pt i z = x ∧ dist (base i) z < ρ := by
    intro i x ρ hx
    have hx' : edist (p i) x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx)
    refine ⟨toRescaled (s i) (toPC (n := n) hx'), rfl, ?_⟩
    rw [hdist, hptb, inv_mul_lt_iff₀ (hs i)]
    have := mem_eball'.1 hx
    show (edist (p i) x).toReal < s i * ρ
    exact ENNReal.toReal_lt_of_lt_ofReal this
  -- properties of the maps `g i`, eventually
  have hgood : ∀ᶠ i in atTop, ‖g i (base i)‖ ≤ εn i ∧
      (∀ a ∈ closedBall (base i) (Tn i), ∀ b ∈ closedBall (base i) (Tn i),
        |‖g i a - g i b‖ - dist a b| ≤ εn i) ∧
      ∀ w : 𝔼 k, ‖w‖ ≤ Tn i - εn i → ∃ a ∈ closedBall (base i) (Tn i), ‖g i a - w‖ ≤ εn i := by
    filter_upwards [hev] with i ⟨h1, h2, h3⟩
    refine ⟨?_, fun a ha b hb ↦ ?_, fun w hw ↦ ?_⟩
    · have : dist (e (f i (base i))) (e o) ≤ εn i := by rw [e.dist_eq]; exact h1
      rwa [he, dist_zero_right] at this
    · rw [← dist_eq_norm, e.dist_eq]; exact h2 a ha b hb
    · obtain ⟨a, ha, haw⟩ := h3 (e.symm w) (by
        rw [mem_closedBall, ← e.dist_eq, he, e.apply_symm_apply, dist_zero_right]; exact hw)
      refine ⟨a, ha, ?_⟩
      rw [← dist_eq_norm, ← e.apply_symm_apply w, e.dist_eq]
      exact haw
  have hθ1 : Tendsto (fun i ↦ bgRatio n (μ i) (p i) (1 * s i)) atTop (𝓝 1) := hpinch 1 one_pos
  have hcosh : ∀ c : ℝ, Tendsto (fun i ↦ Real.cosh (c * s i) ^ (n - 1)) atTop (𝓝 1) := by
    intro c
    have h1 : Tendsto (fun i ↦ c * s i) atTop (𝓝 0) := by simpa using hs0.const_mul c
    simpa [Real.cosh_zero] using ((Real.continuous_cosh.tendsto 0).comp h1).pow (n - 1)
  rcases lt_trichotomy k n with hkn | hkn | hkn
  · ---------------- `k < n`: covering
    exfalso
    obtain ⟨d, hd⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
    set Q : ℝ := (8 * (k + 1)) ^ k * 4 ^ n with hQ
    have hQ0 : 0 < Q := by positivity
    set r : ℝ := min (1 / 4) (1 / (8 * Q)) with hr
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hr4 : r ≤ 1 / 4 := min_le_left _ _
    have hrQ : r ≤ 1 / (8 * Q) := min_le_right _ _
    obtain ⟨F, hFc, hFcov⟩ := exists_finset_cover_euclideanSpace k hr0 (by linarith)
    obtain ⟨i, hi, hTi, hεi, hθi, hci⟩ := (hgood.and ((hT.eventually_ge_atTop 4).and
      ((hε.eventually (ge_mem_nhds hr0)).and ((hθ1.eventually (lt_mem_nhds
        (show (1 : ℝ) / 2 < 1 by norm_num))).and ((hcosh (4 * r)).eventually
          (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num))))))).exists
    obtain ⟨hgb, hgd, hgs⟩ := hi
    have hε0 : 0 ≤ εn i := (norm_nonneg _).trans hgb
    -- lifts of the grid points
    have hex : ∀ y : 𝔼 k, ∃ a : Rescaled (s i) (PointedComponent n (p i)), ‖y‖ ≤ 3 →
        a ∈ closedBall (base i) (Tn i) ∧ ‖g i a - y‖ ≤ εn i := by
      intro y
      by_cases hy : ‖y‖ ≤ 3
      · obtain ⟨a, ha, hay⟩ := hgs y (by linarith)
        exact ⟨a, fun _ ↦ ⟨ha, hay⟩⟩
      · exact ⟨base i, fun h ↦ absurd h hy⟩
    choose a ha using hex
    set F' := F.filter (fun y ↦ ‖y‖ ≤ 3) with hF'
    -- the cover of `B_{s}(p)`
    have hcov : eball (p i) (ENNReal.ofReal (s i * 1)) ⊆
        ⋃ y ∈ F', eball (pt i (a y)) (ENNReal.ofReal (s i * (4 * r))) := by
      intro x hx
      obtain ⟨z, rfl, hz⟩ := hlift i x 1 hx
      have hzT : z ∈ closedBall (base i) (Tn i) := by
        rw [mem_closedBall, dist_comm]; linarith
      have hbT : base i ∈ closedBall (base i) (Tn i) := mem_closedBall_self (by linarith)
      have hgz : ‖g i z‖ ≤ 2 := by
        have h1 := hgd z hzT (base i) hbT
        have h2 : ‖g i z - g i (base i)‖ ≤ dist z (base i) + εn i := by
          linarith [le_abs_self (‖g i z - g i (base i)‖ - dist z (base i))]
        have h3 := norm_le_insert' (g i z) (g i (base i))
        rw [dist_comm] at hz
        linarith
      obtain ⟨y, hyF, hy⟩ := hFcov _ hgz
      have hy3 : ‖y‖ ≤ 3 := by
        have := norm_le_insert' y (g i z)
        rw [norm_sub_rev] at hy
        linarith
      obtain ⟨haT, hay⟩ := ha y hy3
      refine mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hyF, hy3⟩, ?_⟩
      apply hball
      have h1 := hgd (a y) haT z hzT
      have h2 : ‖g i (a y) - g i z‖ ≤ ‖g i (a y) - y‖ + ‖y - g i z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev y] at h2
      have : dist (a y) z ≤ ‖g i (a y) - g i z‖ + εn i := by
        linarith [neg_abs_le (‖g i (a y) - g i z‖ - dist (a y) z)]
      linarith
    -- volume bound
    have hV4 : 0 < volModel n (-1) (s i * (4 * r)) :=
      volModel_pos hn0 (by norm_num) (by have := hs i; positivity)
    have hmeas : μ i (eball (p i) (ENNReal.ofReal (s i * 1))) ≤
        F'.card * ENNReal.ofReal (volModel n (-1) (s i * (4 * r))) := by
      calc μ i (eball (p i) (ENNReal.ofReal (s i * 1)))
          ≤ μ i (⋃ y ∈ F', eball (pt i (a y)) (ENNReal.ofReal (s i * (4 * r)))) :=
            measure_mono hcov
        _ ≤ ∑ y ∈ F', μ i (eball (pt i (a y)) (ENNReal.ofReal (s i * (4 * r)))) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _y ∈ F', ENNReal.ofReal (volModel n (-1) (s i * (4 * r))) :=
            Finset.sum_le_sum fun y _ ↦ measure_eball_le_volModel_of_ricciGE hn (hRic i) (hμ i)
              _ (by have := hs i; positivity) (Or.inl (by norm_num))
        _ = F'.card * ENNReal.ofReal (volModel n (-1) (s i * (4 * r))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hbv : ballVolume (μ i) (p i) (1 * s i) ≤
        F'.card * volModel n (-1) (s i * (4 * r)) := by
      have hbv1 : ballVolume (μ i) (p i) (1 * s i) =
          (μ i (eball (p i) (ENNReal.ofReal (s i * 1)))).toReal := by
        rw [ballVolume, one_mul, mul_one]
      rw [hbv1]
      have := ENNReal.toReal_mono (by
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hmeas
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hV4.le] at this
    have hF'c : (F'.card : ℝ) ≤ (8 * (k + 1) / r) ^ k :=
      (by exact_mod_cast Finset.card_filter_le F _ : (F'.card : ℝ) ≤ F.card).trans hFc
    have hVs : 0 < volModel n (-1) (1 * s i) := volModel_pos hn0 (by norm_num) (by
      have := hs i; positivity)
    have hratio := volModel_neg_one_div_le hn (a := s i * (4 * r)) (b := 1 * s i)
      (by have := hs i; positivity) (by have := hs i; positivity)
    rw [show s i * (4 * r) / (1 * s i) = 4 * r by field_simp [(hs i).ne']] at hratio
    have hbg : bgRatio n (μ i) (p i) (1 * s i) ≤ (8 * (k + 1) / r) ^ k * (2 * (4 * r) ^ n) := by
      unfold bgRatio
      rw [div_le_iff₀ hVs]
      calc ballVolume (μ i) (p i) (1 * s i) ≤ F'.card * volModel n (-1) (s i * (4 * r)) := hbv
        _ ≤ (8 * (k + 1) / r) ^ k * volModel n (-1) (s i * (4 * r)) :=
            mul_le_mul_of_nonneg_right hF'c hV4.le
        _ ≤ (8 * (k + 1) / r) ^ k * (Real.cosh (s i * (4 * r)) ^ (n - 1) * (4 * r) ^ n *
              volModel n (-1) (1 * s i)) := by
            gcongr
            rwa [div_le_iff₀ hVs] at hratio
        _ ≤ (8 * (k + 1) / r) ^ k * (2 * (4 * r) ^ n) * volModel n (-1) (1 * s i) := by
            rw [mul_comm (s i) (4 * r)]
            have : Real.cosh (4 * r * s i) ^ (n - 1) ≤ 2 := hci
            have h4 : 0 ≤ (4 * r) ^ n := by positivity
            have h8 : 0 ≤ (8 * (k + 1) / r) ^ k := by positivity
            nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg h4 hVs.le)]
    have hval : (8 * (k + 1) / r) ^ k * (2 * (4 * r) ^ n) = 2 * Q * r ^ (d + 1) := by
      rw [hQ, hd, div_pow, mul_pow, pow_add, pow_add]
      field_simp
      ring
    have hrd : r ^ (d + 1) ≤ r := by
      calc r ^ (d + 1) = r ^ d * r := pow_succ r d
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le (by linarith)) hr0.le
        _ = r := one_mul r
    have : 2 * Q * r ^ (d + 1) ≤ 1 / 4 := by
      calc 2 * Q * r ^ (d + 1) ≤ 2 * Q * r := by gcongr
        _ ≤ 2 * Q * (1 / (8 * Q)) := by gcongr
        _ = 1 / 4 := by field_simp; ring
    linarith
  · exact hkn
  · ---------------- `k > n`: packing
    exfalso
    have hk1 : 1 ≤ k := by omega
    have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    obtain ⟨d, hd⟩ : ∃ d, k = n + d + 1 := ⟨k - n - 1, by omega⟩
    set Q : ℝ := (4 * k) ^ k * 9 ^ n with hQ
    have hQ0 : 0 < Q := by positivity
    set r : ℝ := min (1 / (4 * k)) (1 / (32 * Q)) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have hrk : r ≤ 1 / (4 * k) := min_le_left _ _
    have hrQ : r ≤ 1 / (32 * Q) := min_le_right _ _
    have hr1 : r ≤ 1 / 4 := hrk.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith)
    obtain ⟨P, hPc, hPn, hPs⟩ := exists_finset_packing_euclideanSpace hk1 hr0
    obtain ⟨i, hi, hTi, hεi, hθi, hci⟩ := (hgood.and ((hT.eventually_ge_atTop 4).and
      ((hε.eventually (ge_mem_nhds (show 0 < r / 2 by positivity))).and
        ((hθ1.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))).and
          ((hcosh 3).eventually (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num))))))).exists
    obtain ⟨hgb, hgd, hgs⟩ := hi
    have hε0 : 0 ≤ εn i := (norm_nonneg _).trans hgb
    have hex : ∀ y : 𝔼 k, ∃ a : Rescaled (s i) (PointedComponent n (p i)), ‖y‖ ≤ 1 →
        a ∈ closedBall (base i) (Tn i) ∧ ‖g i a - y‖ ≤ εn i := by
      intro y
      by_cases hy : ‖y‖ ≤ 1
      · obtain ⟨a, ha, hay⟩ := hgs y (by linarith)
        exact ⟨a, fun _ ↦ ⟨ha, hay⟩⟩
      · exact ⟨base i, fun h ↦ absurd h hy⟩
    choose a ha using hex
    have hbT : base i ∈ closedBall (base i) (Tn i) := mem_closedBall_self (by linarith)
    -- the lifted points are at distance `≤ 2` from the base and `≥ 2r` from each other
    have hnear : ∀ y ∈ P, dist (base i) (a y) ≤ 2 := by
      intro y hy
      obtain ⟨haT, hay⟩ := ha y (hPn y hy)
      have h1 := hgd (base i) hbT (a y) haT
      have h2 : ‖g i (base i) - g i (a y)‖ ≤ ‖g i (base i)‖ + ‖g i (a y)‖ := norm_sub_le _ _
      have h3 : ‖g i (a y)‖ ≤ ‖g i (a y) - y‖ + ‖y‖ := norm_le_insert' _ _ |>.trans_eq
        (by rw [add_comm])
      linarith [neg_abs_le (‖g i (base i) - g i (a y)‖ - dist (base i) (a y)), hPn y hy]
    have hsep : ∀ y ∈ P, ∀ y' ∈ P, y ≠ y' → 2 * r ≤ dist (a y) (a y') := by
      intro y hy y' hy' hne
      obtain ⟨haT, hay⟩ := ha y (hPn y hy)
      obtain ⟨haT', hay'⟩ := ha y' (hPn y' hy')
      have h1 := hgd (a y) haT (a y') haT'
      have h2 : ‖y - y'‖ ≤ ‖y - g i (a y)‖ + ‖g i (a y) - g i (a y')‖ + ‖g i (a y') - y'‖ := by
        calc ‖y - y'‖ ≤ ‖y - g i (a y)‖ + ‖g i (a y) - y'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ _ := by linarith [norm_sub_le_norm_sub_add_norm_sub (g i (a y)) (g i (a y')) y']
      rw [norm_sub_rev y (g i (a y))] at h2
      have := hPs y hy y' hy' hne
      linarith [le_abs_self (‖g i (a y) - g i (a y')‖ - dist (a y) (a y'))]
    -- disjoint balls in `M`
    set B : (𝔼 k) → Set (M i) := fun y ↦ eball (pt i (a y)) (ENNReal.ofReal (s i * r)) with hB
    have hsi := hs i
    have hdisj : (P : Set (𝔼 k)).PairwiseDisjoint B := by
      intro y hy y' hy' hne
      refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
      have h := hsep y hy y' hy' hne
      rw [hdist] at h
      have e1 := mem_eball'.1 hx
      have e2 := mem_eball'.1 hx'
      have htri : edist (pt i (a y)) (pt i (a y')) < ENNReal.ofReal (s i * r) +
          ENNReal.ofReal (s i * r) :=
        (edist_triangle_right _ _ x).trans_lt (ENNReal.add_lt_add e1 e2)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htri
      have := (ENNReal.toReal_lt_toReal (hfin i _ _) ENNReal.ofReal_ne_top).2 htri
      rw [ENNReal.toReal_ofReal (by positivity)] at this
      rw [le_inv_mul_iff₀ hsi] at h
      linarith
    have hsub : (⋃ y ∈ P, B y) ⊆ eball (p i) (ENNReal.ofReal (s i * 3)) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
      have h := hnear y hy
      rw [hdist, hptb, inv_mul_le_iff₀ hsi] at h
      rw [mem_eball']
      calc edist (p i) x ≤ edist (p i) (pt i (a y)) + edist (pt i (a y)) x := edist_triangle _ _ _
        _ < ENNReal.ofReal (s i * 2) + ENNReal.ofReal (s i * r) := by
            have hf : edist (p i) (pt i (a y)) ≠ ⊤ := hfin i (base i) (a y)
            refine ENNReal.add_lt_add_of_le_of_lt hf ?_ (mem_eball'.1 hxy)
            rw [← ENNReal.ofReal_toReal hf]
            exact ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal (s i * 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith)
    -- volume of each small ball, from `p`
    have hVs : 0 < volModel n (-1) (1 * s i) := volModel_pos hn0 (by norm_num) (by positivity)
    have hV3 : 0 < volModel n (-1) (s i * 3) := volModel_pos hn0 (by norm_num) (by positivity)
    have hVr : 0 < volModel n (-1) (s i * r) := volModel_pos hn0 (by norm_num) (by positivity)
    have hsmall : ∀ y ∈ P, bgRatio n (μ i) (p i) (1 * s i) *
        (volModel n (-1) (1 * s i) / volModel n (-1) (s i * 3)) * volModel n (-1) (s i * r) ≤
        (μ i (B y)).toReal := by
      intro y hy
      have h := hnear y hy
      rw [hdist, hptb, inv_mul_le_iff₀ hsi] at h
      have key := bgRatio_ge_of_near hn (hRic i) (hμ i) (p := p i) (q := pt i (a y))
        (D := s i * 2) (t := s i * r) (t' := s i * 3) (by rw [edist_comm]; exact (hfin i (base i) (a y) : edist (p i) (pt i (a y)) ≠ ⊤))
        (by rw [edist_comm]; exact h) (by positivity) (by nlinarith) (by nlinarith)
      rw [show s i * 3 - s i * 2 = 1 * s i by ring] at key
      have hbg : bgRatio n (μ i) (pt i (a y)) (s i * r) * volModel n (-1) (s i * r) =
          (μ i (B y)).toReal := by
        unfold bgRatio ballVolume; rw [div_mul_cancel₀ _ hVr.ne']
      rw [← hbg]
      exact mul_le_mul_of_nonneg_right key hVr.le
    have hsum : ∑ y ∈ P, (μ i (B y)).toReal ≤ volModel n (-1) (s i * 3) := by
      have hU : μ i (⋃ y ∈ P, B y) = ∑ y ∈ P, μ i (B y) :=
        measure_biUnion_finset hdisj fun y _ ↦ measurableSet_eball
      have hle : μ i (⋃ y ∈ P, B y) ≤ ENNReal.ofReal (volModel n (-1) (s i * 3)) :=
        (measure_mono hsub).trans (measure_eball_le_volModel_of_ricciGE hn (hRic i) (hμ i) _
          (by positivity) (Or.inl (by norm_num)))
      rw [← ENNReal.toReal_sum fun y _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((measure_mono (subset_biUnion_of_mem (u := B) ‹y ∈ P›)).trans hle), ← hU]
      exact ENNReal.toReal_le_of_le_ofReal hV3.le hle
    have htot : (P.card : ℝ) * (bgRatio n (μ i) (p i) (1 * s i) *
        (volModel n (-1) (1 * s i) / volModel n (-1) (s i * 3)) * volModel n (-1) (s i * r)) ≤
        volModel n (-1) (s i * 3) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum hsmall).trans hsum
    -- model volume bounds
    have hrat1 := div_pow_div_cosh_le_volModel_div hn (a := 1 * s i) (b := s i * 3)
      (by positivity) (by nlinarith)
    have hrat2 := volModel_neg_one_div_le hn (a := s i * 3) (b := s i * r) (by positivity)
      (by positivity)
    rw [show 1 * s i / (s i * 3) = 1 / 3 by field_simp] at hrat1
    rw [show s i * 3 / (s i * r) = 3 / r by field_simp] at hrat2
    rw [mul_comm (s i) 3] at hrat1 hrat2
    have hc3 : Real.cosh (3 * s i) ^ (n - 1) ≤ 2 := hci
    have hc0 : 0 < Real.cosh (3 * s i) ^ (n - 1) := pow_pos (Real.cosh_pos _) _
    -- combine: `card · θ · (1/3)ⁿ/2 ≤ 2 (3/r)ⁿ`
    have hθpos : 0 < bgRatio n (μ i) (p i) (1 * s i) := by linarith
    set θ := bgRatio n (μ i) (p i) (1 * s i) with hθdef
    set A := volModel n (-1) (1 * s i) / volModel n (-1) (3 * s i) with hA
    set W := volModel n (-1) (3 * s i) / volModel n (-1) (s i * r) with hW
    have hWpos : 0 < W := by rw [hW, mul_comm 3]; positivity
    have hA1 : (1 / 3) ^ n / 2 ≤ A := (div_le_div_of_nonneg_left (by positivity) hc0 hc3).trans
      hrat1
    have hW1 : W ≤ 2 * (3 / r) ^ n := hrat2.trans (by gcongr)
    have hcard : (P.card : ℝ) * θ * A ≤ W := by
      rw [hW, le_div_iff₀ hVr]
      rw [mul_comm (s i) 3] at htot
      calc (P.card : ℝ) * θ * A * volModel n (-1) (s i * r) =
          (P.card : ℝ) * (θ * A * volModel n (-1) (s i * r)) := by ring
        _ ≤ _ := htot
    have hP : (1 / (4 * r * k)) ^ k * (1 / 2) * ((1 / 3) ^ n / 2) ≤ 2 * (3 / r) ^ n := by
      calc (1 / (4 * r * k)) ^ k * (1 / 2) * ((1 / 3) ^ n / 2) ≤ (P.card : ℝ) * θ * A :=
            mul_le_mul (mul_le_mul hPc hθi.le (by norm_num) (Nat.cast_nonneg _)) hA1
              (by positivity) (by positivity)
      _ ≤ W := hcard
      _ ≤ _ := hW1
    -- but the left side is `≫` the right side for small `r`
    have hval : (1 / (4 * r * k)) ^ k * (1 / 2) * ((1 / 3) ^ n / 2) =
        (2 * (3 / r) ^ n) * (1 / (8 * Q * r ^ (d + 1))) := by
      rw [hQ]
      set K : ℝ := (k : ℝ) with hK
      have hK0 : K ≠ 0 := hkr.ne'
      have hr0' : r ≠ 0 := hr0.ne'
      rw [hd]
      simp only [div_pow, one_pow, mul_pow]
      rw [show r ^ (n + d + 1) = r ^ n * r ^ (d + 1) by ring,
        show (9 : ℝ) ^ n = 3 ^ n * 3 ^ n by rw [← mul_pow]; norm_num]
      have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ (n + d + 1) ≠ 0 := by positivity
      have hKp : K ^ (n + d + 1) ≠ 0 := pow_ne_zero _ hK0
      have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr0'
      have hrd : r ^ (d + 1) ≠ 0 := pow_ne_zero _ hr0'
      field_simp
      ring
    rw [hval] at hP
    have hrd : r ^ (d + 1) ≤ r := by
      calc r ^ (d + 1) = r ^ d * r := pow_succ r d
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le (by linarith)) hr0.le
        _ = r := one_mul r
    have hbig : 1 < 1 / (8 * Q * r ^ (d + 1)) := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      calc 8 * Q * r ^ (d + 1) ≤ 8 * Q * r := by gcongr
        _ ≤ 8 * Q * (1 / (32 * Q)) := by gcongr
        _ = 1 / 4 := by field_simp; ring
        _ < 1 := by norm_num
    have hX : 0 < 2 * (3 / r) ^ n := by positivity
    have := mul_lt_mul_of_pos_left hbig hX
    linarith

end Sequence

end RicciGeometry
