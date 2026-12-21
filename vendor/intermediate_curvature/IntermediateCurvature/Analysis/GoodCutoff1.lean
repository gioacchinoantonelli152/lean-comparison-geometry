module

public import IntermediateCurvature.Analysis.GoodCutoff

/-!
# Good cutoffs II: inner and outer barriers

For the annulus data `IsGcPoisson μ x R χ U` (`Analysis/GoodCutoff.lean`):
* (B3) `IsGcPoisson.half_lt`: `U > R²/2` on the collar `R < d_x < R(1 + gcEta n / 2)` — interior
  ball barrier `A_p max(d_p, R/2)^{-n} + C_p` centred at the point `p` at distance `R/2` from `x`
  on a minimizing path from `x` (Hopf–Rinow, `exists_shortestPath_of_isRiemannianManifold`);
* (B4) `IsGcPoisson.le_sq_div_nine`: `U ≤ d_q²/9` on the annulus near any `q` with `d_x q ≥ 4R`
  (`d_q ≤ 2R`) — exterior quadratic barrier `min(d_q, 10R)²/9`;
* **`exists_annulus_poisson`**: the construction with all bounds.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `n · gcM n · gcEta n = 1/2`. -/
lemma gcEta_mul {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * gcM n * gcEta n = 1 / 2 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := two_le_gcM n
  unfold gcEta
  field_simp

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
variable (n) in
include n in
/-- A point at distance `t` from `x` on a minimizing path from `x` to `z`. -/
lemma exists_point_on_segment (x z : M) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ distFn x z) :
    ∃ p : M, distFn x p = t ∧ distFn p z = distFn x z - t := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_shortestPath_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x z
  have hmem : t ∈ Icc 0 (edist x z).toReal := ⟨ht0, ht⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (edist x z).toReal := ⟨le_rfl, ENNReal.toReal_nonneg⟩
  have h1 : (edist x z).toReal ∈ Icc 0 (edist x z).toReal := ⟨ENNReal.toReal_nonneg, le_rfl⟩
  refine ⟨γ t, ?_, ?_⟩
  · have := hγ 0 h0 t hmem
    rw [hγ0] at this
    simp only [distFn, this, zero_sub, abs_neg, abs_of_nonneg ht0, ENNReal.toReal_ofReal ht0]
  · have := hγ t hmem _ h1
    rw [hγ1] at this
    simp only [distFn] at ht ⊢
    rw [this, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonpos (by linarith)]
    ring

namespace IsGcPoisson

variable {x : M} {R : ℝ} {χ U : M → ℝ}

/-- (B3) `U > R²/2` on the collar `R < d_x < R(1 + gcEta n / 2)`. -/
theorem half_lt (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκR : κ * R ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (hR : 0 < R)
    (hP : IsGcPoisson (n := n) μ x R χ U) {z : M} (hz1 : R < distFn x z)
    (hz2 : distFn x z < R * (1 + gcEta n / 2)) : R ^ 2 / 2 < U z := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hη := gcEta_pos hn
  have hη4 := gcEta_le hn
  have hM2 := two_le_gcM n
  have hR2 : 0 < R / 2 := half_pos hR
  obtain ⟨p, hxp, hpz⟩ := exists_point_on_segment n x z hR2.le (by linarith)
  set Ap := gcM n * R ^ 2 * (R / 2) ^ n with hAp
  set Cp := R ^ 2 - gcM n * R ^ 2 with hCp
  set W : M → ℝ := fun y ↦ radialBarrier n Ap Cp (max (R / 2) (distFn p y)) with hW
  have hAp0 : 0 ≤ Ap := by positivity
  have hApR : Ap / (R / 2) ^ n = gcM n * R ^ 2 := by rw [hAp]; field_simp
  have hA : gcMu n * (5 * R) ^ (n + 2) ≤ n * Ap := by
    have e1 : gcMu n * (5 * R) ^ (n + 2) =
        ((n : ℝ) * (gcMu n * 5 ^ (n + 2) * 2 ^ n / n)) * (R ^ 2 * (R / 2) ^ n) := by
      rw [div_pow, mul_pow]; field_simp; ring
    have e2 : (n : ℝ) * Ap = ((n : ℝ) * gcM n) * (R ^ 2 * (R / 2) ^ n) := by rw [hAp]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
      (by positivity)
  have hsub : IsDistSubsolOn (n := n) μ (gcAnnulus x R) W (gcMu n) :=
    isDistSubsolOn_radialBarrier (p := p) (A := Ap) (C := Cp) (b := 5 * R) hn hμ hκ hRic hR2
      (by linarith)
      (gc_kappa_bound' hn hκ hκR (by norm_num)) hA (gcMu_pos n).le (isOpen_gcAnnulus x R)
      fun y hy ↦ by
        have t1 := distFn_triangle x p y
        have t2 := distFn_triangle p x y
        rw [distFn_symm p x] at t2
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨LW, hLW⟩ := lipschitzWith_radialBarrier hn hR2 Ap Cp p
  obtain ⟨Lh, hLh⟩ := hP.bdry_lipschitz
  have hWmax : ∀ y, W y ≤ R ^ 2 := fun y ↦ by
    have h1 : (R / 2) ^ n ≤ (max (R / 2) (distFn p y)) ^ n :=
      pow_le_pow_left₀ hR2.le (le_max_left _ _) n
    have h2 : Ap / (max (R / 2) (distFn p y)) ^ n ≤ Ap / (R / 2) ^ n :=
      div_le_div_of_nonneg_left hAp0 (by positivity) h1
    simp only [hW, radialBarrier, hCp]
    linarith
  have hb : ∀ y ∈ frontier (gcAnnulus x R), W y ≤ R ^ 2 * χ y := fun y hy ↦ by
    rcases frontier_gcAnnulus hy with h | h
    · rw [hP.χone y h, mul_one]; exact hWmax y
    · rw [hP.χzero y (by linarith), mul_zero]
      have t1 := distFn_triangle x p y
      have hρ : 7 * R / 2 ≤ max (R / 2) (distFn p y) := le_max_of_le_right (by linarith)
      have h1 : (7 * R / 2) ^ n ≤ (max (R / 2) (distFn p y)) ^ n :=
        pow_le_pow_left₀ (by positivity) hρ n
      have h2 : Ap / (max (R / 2) (distFn p y)) ^ n ≤ Ap / (7 * R / 2) ^ n :=
        div_le_div_of_nonneg_left hAp0 (by positivity) h1
      have h3 : Ap / (7 * R / 2) ^ n = gcM n * R ^ 2 * (1 / 7) ^ n := by
        rw [hAp, show (7 * R / 2 : ℝ) = 7 * (R / 2) by ring, mul_pow, one_div, inv_pow]
        field_simp
      have h4 : (1 / 7 : ℝ) ^ n ≤ 1 / 7 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have h5 : gcM n * R ^ 2 * (1 / 7) ^ n ≤ gcM n * R ^ 2 * (1 / 7) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : 2 * R ^ 2 ≤ gcM n * R ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg R)
      have h7 := sq_nonneg R
      simp only [hW, radialBarrier, hCp]
      linarith
  have hcmp := le_of_isDistSubsolOn_of_poisson hμ (isOpen_gcAnnulus x R)
    (isCompact_closure_gcAnnulus n x hR) (closure_gcAnnulus_ne_univ x hR) hP.smooth hP.lap
    hP.h10 hP.bdry_smooth hLh hLW hsub hb
  have hz4 : R * (1 + gcEta n / 2) ≤ 4 * R := by nlinarith
  have hzA : z ∈ gcAnnulus x R := ⟨hz1, by linarith⟩
  refine lt_of_lt_of_le ?_ (hcmp z hzA)
  -- the value of the barrier at `z`
  set ρ := distFn p z with hρ
  have hρ1 : R / 2 < ρ := by rw [hpz]; linarith
  have hρ2 : ρ - R / 2 < gcEta n * (R / 2) := by rw [hpz]; nlinarith
  have hρ0 : 0 < ρ := hR2.trans hρ1
  set s := (R / 2) / ρ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : 1 - s < gcEta n := by
    have e : 1 - s = (ρ - R / 2) / ρ := by rw [hs, sub_div, div_self hρ0.ne']
    rw [e]
    calc (ρ - R / 2) / ρ ≤ (ρ - R / 2) / (R / 2) :=
          div_le_div_of_nonneg_left (by linarith) hR2 hρ1.le
      _ < gcEta n := by rw [div_lt_iff₀ hR2]; exact hρ2
  have hbern : 1 + (n : ℝ) * (s - 1) ≤ s ^ n := by
    have h := one_add_mul_le_pow (a := s - 1) (by linarith) n
    have e : 1 + (s - 1) = s := by ring
    rwa [e] at h
  have hWz : radialBarrier n Ap Cp (max (R / 2) ρ) = gcM n * R ^ 2 * s ^ n + Cp := by
    rw [max_eq_right hρ1.le]
    simp only [radialBarrier]
    rw [hs, div_pow, hAp]; ring
  rw [hWz, hCp]
  have key : gcM n * R ^ 2 * (1 - (n : ℝ) * gcEta n) < gcM n * R ^ 2 * s ^ n := by
    have h7 : (n : ℝ) * (1 - s) < n * gcEta n := mul_lt_mul_of_pos_left hs1 (by linarith)
    have : 1 - (n : ℝ) * gcEta n < s ^ n := by linarith
    exact mul_lt_mul_of_pos_left this (by positivity)
  have e2 : gcM n * R ^ 2 * (1 - (n : ℝ) * gcEta n) = gcM n * R ^ 2 - R ^ 2 / 2 := by
    have := gcEta_mul hn
    linear_combination (-R ^ 2) * this
  linarith

/-- (B4) `U ≤ d_q²/9` on the annulus, for `d_x q ≥ 4R` and `d_q ≤ 2R`. -/
theorem le_sq_div_nine (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκR : κ * R ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (hR : 0 < R)
    (hP : IsGcPoisson (n := n) μ x R χ U) {y₀ q : M} (hy₀ : y₀ ∈ gcAnnulus x R)
    (hq : 4 * R ≤ distFn x q) (hqy : distFn q y₀ ≤ 2 * R) : U y₀ ≤ distFn q y₀ ^ 2 / 9 := by
  have hxq : distFn x q < 6 * R := by
    have := distFn_triangle x y₀ q
    rw [distFn_symm y₀ q] at this
    linarith [hy₀.2]
  have hqA : ∀ y ∈ gcAnnulus x R, distFn q y < 10 * R := fun y hy ↦ by
    have := distFn_triangle q x y
    rw [distFn_symm q x] at this
    linarith [hy.2]
  set g : M → ℝ := fun z ↦ min (distFn q z) (10 * R) with hg
  have hgL : LipschitzWith 1 g := (lipschitzWith_distFn q).min_const _
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ le_min (distFn_nonneg q z) (by linarith)
  have hgb : ∀ z, |g z| ≤ ((⟨10 * R, by linarith⟩ : ℝ≥0) : ℝ) := fun z ↦ by
    rw [abs_of_nonneg (hg0 z)]; exact min_le_right _ _
  have hggL := lipschitzWith_mul_of_abs_le hgL hgL hgb hgb
  have hggb : ∀ z, |g z * g z| ≤ ((⟨100 * R ^ 2, by positivity⟩ : ℝ≥0) : ℝ) := fun z ↦ by
    have h1 : |g z| ≤ 10 * R := hgb z
    show |g z * g z| ≤ 100 * R ^ 2
    rw [abs_mul]
    nlinarith [abs_nonneg (g z)]
  have hVL := lipschitzWith_mul_of_abs_le (f := fun _ : M ↦ (1 / 9 : ℝ))
    (A := (⟨1 / 9, by positivity⟩ : ℝ≥0)) (LipschitzWith.const _) hggL
    (fun _ ↦ by show |(1 / 9 : ℝ)| ≤ 1 / 9; norm_num) hggb
  set V : M → ℝ := fun z ↦ 1 / 9 * (g z * g z) with hV
  have hS := isDistSubsolOn_neg_distFn_sq hn hμ hκ hRic (q := q) (b := 10 * R) (c₀ := gcMu n)
    (by linarith) (gcMu_pos n).le (gc_kappa_bound hκ hκR (by norm_num))
    (isOpen_gcAnnulus x R) fun y hy ↦ (hqA y hy).le
  have hsub : IsDistSubsolOn (n := n) μ (gcAnnulus x R) (fun y ↦ -V y) (-gcMu n) := by
    refine hS.congr_rgrad fun y hy ↦ rgrad_congr ?_
    have hopen : IsOpen {z | distFn q z < 10 * R} := isOpen_lt (continuous_distFn q)
      continuous_const
    have e : gcMu n / (2 * (n : ℝ) + 1) = 1 / 9 := by unfold gcMu; field_simp
    filter_upwards [hopen.mem_nhds (hqA y hy)] with z hz
    simp only [hV, hg, min_eq_left (le_of_lt (show distFn q z < 10 * R from hz)), e]
    ring
  obtain ⟨Lh, hLh⟩ := hP.bdry_lipschitz
  have hb : ∀ y ∈ frontier (gcAnnulus x R), R ^ 2 * χ y ≤ V y := fun y hy ↦ by
    rcases frontier_gcAnnulus hy with h | h
    · have t := distFn_triangle x y q
      rw [distFn_symm y q] at t
      have hg3 : 3 * R ≤ g y := le_min (by linarith) (by linarith)
      have h1 : R ^ 2 * χ y ≤ R ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hP.χmem y).2 (sq_nonneg R)
        linarith
      have h2 : 3 * R * (3 * R) ≤ g y * g y := mul_le_mul hg3 hg3 (by linarith) (by linarith)
      simp only [hV]
      linarith
    · rw [hP.χzero y (by linarith), mul_zero]
      exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  have hcmp := le_of_isDistSubsolOn_neg_of_poisson hμ (isOpen_gcAnnulus x R)
    (isCompact_closure_gcAnnulus n x hR) (closure_gcAnnulus_ne_univ x hR) hP.smooth hP.lap
    hP.h10 hP.bdry_smooth hLh hVL hsub hb y₀ hy₀
  have hgy : g y₀ = distFn q y₀ := min_eq_left (by linarith)
  simp only [hV, hgy] at hcmp
  linarith

end IsGcPoisson

/-- **The annulus Poisson problem with the four barrier bounds** (good cutoffs, step 1). Under
`Ric ≥ -κ`, `κR² ≤ gcKappa n`, there is `U`, smooth on the annulus `A = {R < d_x < 4R}`, with
`ΔU = gcMu n` and `|U| ≤ gcLow n · R²` on `A`, `U > R²/2` on the collar
`R < d_x < R(1 + gcEta n/2)`, and `U ≤ d_q²/9` on `A` whenever `d_x q ≥ 4R`, `d_q ≤ 2R`. -/
theorem exists_annulus_poisson (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ R : ℝ}
    (hR : 0 < R) (hκ : 0 ≤ κ) (hκR : κ * R ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (x : M) :
    ∃ U : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ U (gcAnnulus x R) ∧
      (∀ y ∈ gcAnnulus x R, rlap (𝔼 n) U y = gcMu n ∧ |U y| ≤ gcLow n * R ^ 2) ∧
      (∀ y, R < distFn x y → distFn x y < R * (1 + gcEta n / 2) → R ^ 2 / 2 < U y) ∧
      (∀ y ∈ gcAnnulus x R, ∀ q, 4 * R ≤ distFn x q → distFn q y ≤ 2 * R →
        U y ≤ distFn q y ^ 2 / 9) := by
  obtain ⟨χ, hχs, hχmem, hχ1, hχsupp, hχc, -⟩ := exists_smooth_cutoff (E := 𝔼 n) x hR
  have hχ0 : ∀ y, 2 * R ≤ distFn x y → χ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := mem_eball_ofReal_iff.1 (hχsupp h); linarith
  obtain ⟨U, hU, hΔ, hUh⟩ := PDE.exists_poisson_dirichlet hμ (isOpen_gcAnnulus x R)
    (isCompact_closure_gcAnnulus n x hR) (closure_gcAnnulus_ne_univ x hR)
    (h := fun y ↦ R ^ 2 * χ y) (contMDiff_const.mul hχs) (gcMu n)
  have hP : IsGcPoisson (n := n) μ x R χ U :=
    ⟨hU, hΔ, hUh, hχs, hχc, hχmem, fun y hy ↦ hχ1 y ((mem_closedEBall_ofReal_iff hR.le).2 hy),
      hχ0⟩
  refine ⟨U, hU, fun y hy ↦ ⟨hΔ y hy, abs_le.2 ⟨hP.neg_le hn hμ hκ hκR hRic hR y hy, ?_⟩⟩,
    fun y h1 h2 ↦ hP.half_lt hn hμ hκ hκR hRic hR h1 h2,
    fun y hy q hq hqy ↦ hP.le_sq_div_nine hn hμ hκ hκR hRic hR hy hq hqy⟩
  exact (hP.le_sq hμ hR y hy).trans (le_mul_of_one_le_left (sq_nonneg R) (one_le_gcLow n))

end IntermediateCurvature
