module

public import IntermediateCurvature.Conditional.Inputs

/-!
# CONDITIONAL: Proposition 4.5 (rank improvement) from the named inputs

**CONDITIONAL**: proved from `Lemma41Input`, `Prop44Input`,
`BGCompareInput` (see `Conditional/Inputs.lean`) and the proved metric lemmas
(`GHClose.recenter` with `C₁ = 6`, `GHClose.restrict`, `GHClose.fst`, Hopf–Rinow for the residual
factor). Never the completed result.

`prop45_of_inputs`: for `n ≥ 2`, `0 ≤ k ≤ m ≤ n - 2`, `0 < ε < 1`, with the explicit constants
`δ = delta45 n k ε ∈ (0,1)` and `c = c45 n k ε > 0` (paper (24), (25)): if `Ric ≥ -δ r⁻²` and
`B_r(p)` is `(k,δ)`-split, there are `q ∈ M`, `0 < s ≤ r` with `B_s(q)` `(k+1,ε)`-split and
`Ex_m(q,s) ≥ c Ex_m(p,r)` (closed-ball volume ratios). Proved at an arbitrary scale `r` (no
rescaling of the metric is needed), following the paper's two cases:

* Case 1 (`case1`): a point `z'` of `Z` with `d(z,z') ≥ d₀ r`; Lemma 4.1 at the midpoint of a
  segment of half-length `L s₀ r = d₀ r/4`, after recentering (`C₁ = 6`).
* Case 2 (`case2`): `Z` is macroscopically small; projection gives a `δ_c r`-closeness to `ℝᵏ`,
  Proposition 4.4 gives the cells, pigeonhole selects a heavy cell, Lemma 4.1 on the segment in
  `Y_j` after recentering.
-/

@[expose] public section

open Set Metric Bundle Manifold MeasureTheory
open scoped ENNReal Manifold ContDiff

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Elementary helpers -/

theorem ricciGE_mono {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    {κ κ' : ℝ} (h : RicciGE n M κ) (hκ : κ' ≤ κ) : RicciGE n M κ' := fun x e v =>
  le_trans (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)) (h x e v)

theorem ofReal_mul_chain {X Y : ℝ≥0∞} {α β γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hXY : X ≤ ENNReal.ofReal γ * Y) (h : α * γ * β ≤ δ) :
    ENNReal.ofReal α * (X * ENNReal.ofReal β) ≤ Y * ENNReal.ofReal δ := by
  calc ENNReal.ofReal α * (X * ENNReal.ofReal β)
      ≤ ENNReal.ofReal α * (ENNReal.ofReal γ * Y * ENNReal.ofReal β) := by gcongr
    _ ≤ Y * (ENNReal.ofReal (α * γ) * ENNReal.ofReal β) := by
        rw [ENNReal.ofReal_mul hα]; exact le_of_eq (by ring)
    _ = Y * ENNReal.ofReal (α * γ * β) := by rw [ENNReal.ofReal_mul (mul_nonneg hα hγ)]
    _ ≤ Y * ENNReal.ofReal δ := by gcongr

theorem le_ofReal_mul_of_ofReal_mul_le {X Y : ℝ≥0∞} {a b : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a * X ≤ Y * ENNReal.ofReal b) : X ≤ ENNReal.ofReal (a⁻¹ * b) * Y := by
  calc X = ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * X) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal a⁻¹ * (Y * ENNReal.ofReal b) := by gcongr
    _ = ENNReal.ofReal (a⁻¹ * b) * Y := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]; ring

/-- Pigeonhole for a finite family: some `j` carries at least the average proportion. -/
theorem exists_sum_mul_le {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ≥0∞) (w : Fin N → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    ∃ j, (∑ i, a i) * ENNReal.ofReal (w j) ≤ a j * ENNReal.ofReal (∑ i, w i) := by
  by_contra hcon
  push Not at hcon
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have := ENNReal.sum_lt_sum_of_nonempty hne (fun j _ => hcon j)
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j)] at this
  exact lt_irrefl _ this

/-! ### Numerical facts about the constants (24)–(25) -/

namespace InputConstants

variable (K : InputConstants)

/-- The positivity/range facts of the inputs used by the constants of Proposition 4.5. -/
structure Facts (n k : ℕ) (ε : ℝ) : Prop where
  L_gt : 1 < K.L n k ε
  δs_pos : 0 < K.δs n k ε
  δs_lt : K.δs n k ε < 1
  c₀_pos : 0 < K.c₀ n
  δc_pos : 0 < K.deltaC n k ε
  δc_lt : K.deltaC n k ε < 1

variable {K} {n k : ℕ} {ε : ℝ} (hK : K.Facts n k ε)
include hK

theorem Facts.L_pos : 0 < K.L n k ε := zero_lt_one.trans hK.L_gt

theorem Facts.theta_pos : 0 < K.theta n k ε :=
  lt_min (div_pos hK.c₀_pos (by linarith [hK.L_gt])) one_pos

omit hK in
theorem Facts.theta_le_one (_hK : K.Facts n k ε) : K.theta n k ε ≤ 1 := min_le_right _ _

theorem Facts.L_mul_theta_le : K.L n k ε * K.theta n k ε ≤ K.c₀ n / 32 := by
  have h := min_le_left (K.c₀ n / (32 * K.L n k ε)) 1
  have hL := hK.L_pos
  calc K.L n k ε * K.theta n k ε ≤ K.L n k ε * (K.c₀ n / (32 * K.L n k ε)) :=
        mul_le_mul_of_nonneg_left h hL.le
    _ = K.c₀ n / 32 := by field_simp

theorem Facts.eta_pos : 0 < K.eta n k ε :=
  lt_min (by norm_num) (div_pos (mul_pos hK.δs_pos hK.theta_pos) (by norm_num [recenterConst]))

omit hK in
theorem Facts.eta_le_half (_hK : K.Facts n k ε) : K.eta n k ε ≤ 1 / 2 := min_le_left _ _

omit hK in
theorem Facts.six_eta_le (_hK : K.Facts n k ε) : recenterConst * K.eta n k ε ≤ K.δs n k ε * K.theta n k ε := by
  have h := min_le_right (1 / 2 : ℝ) (K.δs n k ε * K.theta n k ε / recenterConst)
  have : (0 : ℝ) < recenterConst := by norm_num [recenterConst]
  calc recenterConst * K.eta n k ε
      ≤ recenterConst * (K.δs n k ε * K.theta n k ε / recenterConst) :=
        mul_le_mul_of_nonneg_left h this.le
    _ = _ := by field_simp

theorem Facts.bigA_pos : 0 < K.bigA n k ε := by
  unfold bigA
  have := mul_pos hK.L_pos hK.theta_pos
  have := hK.c₀_pos
  positivity

theorem Facts.d₀_pos : 0 < K.d₀ n k ε := by unfold d₀; linarith [hK.δc_pos]

theorem Facts.d₀_lt : K.d₀ n k ε < 1 / 20 := by unfold d₀; linarith [hK.δc_lt]

theorem Facts.s₀_pos : 0 < K.s₀ n k ε := div_pos hK.d₀_pos (by linarith [hK.L_pos])

theorem Facts.s₀_lt_one : K.s₀ n k ε < 1 := by
  unfold s₀
  rw [div_lt_one (by linarith [hK.L_pos])]
  linarith [hK.d₀_lt, hK.L_gt]

theorem Facts.L_mul_s₀ : K.L n k ε * K.s₀ n k ε = K.d₀ n k ε / 4 := by
  unfold s₀; have := hK.L_pos; field_simp

theorem Facts.delta45_pos : 0 < K.delta45 n k ε := by
  unfold delta45
  have := hK.δs_pos; have := hK.d₀_pos; have := hK.L_pos; have := hK.δc_pos
  simp only [recenterConst]
  positivity

theorem Facts.delta45_le_seg :
    recenterConst * K.delta45 n k ε ≤ K.δs n k ε * K.d₀ n k ε / (4 * K.L n k ε) := by
  have h : K.delta45 n k ε ≤ K.δs n k ε * K.d₀ n k ε / (4 * K.L n k ε * recenterConst) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have : (0 : ℝ) < recenterConst := by norm_num [recenterConst]
  have hL := hK.L_pos
  calc recenterConst * K.delta45 n k ε
      ≤ recenterConst * (K.δs n k ε * K.d₀ n k ε / (4 * K.L n k ε * recenterConst)) :=
        mul_le_mul_of_nonneg_left h this.le
    _ = _ := by field_simp

omit hK in
theorem Facts.delta45_le_δc12 (_hK : K.Facts n k ε) : recenterConst * K.delta45 n k ε ≤ K.deltaC n k ε / 2 := by
  have h : K.delta45 n k ε ≤ K.deltaC n k ε / (2 * recenterConst) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have : (0 : ℝ) < recenterConst := by norm_num [recenterConst]
  calc recenterConst * K.delta45 n k ε
      ≤ recenterConst * (K.deltaC n k ε / (2 * recenterConst)) :=
        mul_le_mul_of_nonneg_left h this.le
    _ = _ := by field_simp

omit hK in
theorem Facts.delta45_le_δc10 (_hK : K.Facts n k ε) : K.delta45 n k ε ≤ K.deltaC n k ε / 10 :=
  (min_le_right _ _).trans (min_le_left _ _)

omit hK in
theorem Facts.delta45_le_half (_hK : K.Facts n k ε) : K.delta45 n k ε ≤ 1 / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem Facts.delta45_lt_one : K.delta45 n k ε < 1 := by linarith [hK.delta45_le_half]

theorem Facts.delta45_le_δc : K.delta45 n k ε ≤ K.deltaC n k ε := by
  linarith [hK.delta45_le_δc10, hK.δc_pos]

theorem Facts.delta45_le_δs : K.delta45 n k ε ≤ K.δs n k ε := by
  have h := hK.delta45_le_seg
  have hL := hK.L_gt
  have hd := hK.d₀_lt
  have hd0 := hK.d₀_pos
  have hs := hK.δs_pos
  have : K.δs n k ε * K.d₀ n k ε / (4 * K.L n k ε) ≤ K.δs n k ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold recenterConst at h
  linarith [hK.delta45_pos]

theorem Facts.two_le_inv_delta45 : 2 ≤ (K.delta45 n k ε)⁻¹ := by
  have := inv_anti₀ hK.delta45_pos hK.delta45_le_half
  norm_num at this; exact this

theorem Facts.ten_inv_le_inv_delta45 : 10 * (K.deltaC n k ε)⁻¹ ≤ (K.delta45 n k ε)⁻¹ := by
  have := inv_anti₀ hK.delta45_pos hK.delta45_le_δc10
  rwa [inv_div, div_eq_mul_inv] at this

theorem Facts.one_le_inv_δc : 1 ≤ (K.deltaC n k ε)⁻¹ :=
  (one_le_inv₀ hK.δc_pos).2 hK.δc_lt.le

end InputConstants


/-! ### Case 2, Euclidean step: projection onto `ℝᵏ` when `Z` is macroscopically small -/

theorem ghClose_euclid_of_small {X Z : Type*} [PseudoMetricSpace X] [MetricSpace Z]
    (hZ : HasApproxSegments Z) {k : ℕ} {Φ : X → WithLp 2 ((𝔼 k) × Z)} {a : X} {z : Z}
    {δ δc r : ℝ} (hδ : 0 < δ) (hδc : 0 < δc) (hδc1 : δc < 1) (hr : 0 < r) (h10 : δ ≤ δc / 10)
    (h6 : recenterConst * δ ≤ δc / 2)
    (hΦ : IsPointedApprox Φ a (WithLp.toLp 2 (0, z)) (δ⁻¹ * r) (δ * r))
    (hsmall : ∀ z' : Z, dist z z' < 4 * δc⁻¹ * r → dist z z' < δc / 20 * r) :
    GHClose (fun x => (Φ x).fst) a 0 (δc⁻¹ * r) (δc * r) := by
  have hT : 0 ≤ δ⁻¹ * r := by positivity
  have hΦc := hΦ.ghClose hT
  have hY : HasApproxSegments (WithLp 2 ((𝔼 k) × Z)) :=
    hasApproxSegments_of_normedSpace.withLp hZ
  have hinv : 10 * δc⁻¹ ≤ δ⁻¹ := by
    have := inv_anti₀ hδ h10; rwa [inv_div, div_eq_mul_inv] at this
  have hc1 : 1 ≤ δc⁻¹ := (one_le_inv₀ hδc).2 hδc1.le
  have hTT : δc⁻¹ * r ≤ δ⁻¹ * r := by nlinarith
  have hR := hΦc.restrict hY (S := δc⁻¹ * r) (by positivity) (by
    have key : δc⁻¹ + 3 * δ ≤ δ⁻¹ := by linarith
    nlinarith)
  have hfst := hR.fst (ρ := δc / 20 * r) (by positivity) ?_
  · refine hfst.mono ?_
    have h6' := h6
    unfold recenterConst at h6' ⊢
    nlinarith
  · intro x hx
    have hxT : x ∈ closedBall a (δ⁻¹ * r) := closedBall_subset_closedBall hTT hx
    have h1 := hΦ.distortion.dist_map_le hxT (mem_closedBall_self hT)
    rw [hΦ.map_base] at h1
    have h2 := dist_snd_le_withLp_two (Φ x) (WithLp.toLp 2 (0, z))
    simp only [WithLp.toLp_snd] at h2
    rw [mem_closedBall] at hx
    have h3 : dist z (Φ x).snd < 4 * δc⁻¹ * r := by
      rw [dist_comm]; nlinarith
    rw [dist_comm]; exact (hsmall _ h3).le

section Cases

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]

/-- The numerical inequalities used in Case 1 (paper (24), (25) at scale `r`). -/
theorem _root_.IntermediateCurvature.Conditional.InputConstants.Facts.case1_numbers
    {K : InputConstants} {n k : ℕ} {ε : ℝ} (hK : K.Facts n k ε) {r : ℝ} (hr : 0 < r) :
    K.L n k ε * (K.s₀ n k ε * r) = K.d₀ n k ε / 4 * r ∧
    K.d₀ n k ε / 4 * r ≤ K.d₀ n k ε * r / 2 ∧
    K.d₀ n k ε * r / 2 + K.d₀ n k ε / 4 * r ≤ K.d₀ n k ε * r ∧
    K.d₀ n k ε * r / 2 ≤ (K.delta45 n k ε)⁻¹ * r ∧
    K.d₀ n k ε * r / 2 + K.d₀ n k ε / 4 * r + 3 * (K.delta45 n k ε * r) ≤
      (K.delta45 n k ε)⁻¹ * r ∧
    K.s₀ n k ε * r ≤ r ∧
    recenterConst * (K.delta45 n k ε * r) ≤ K.δs n k ε * (K.s₀ n k ε * r) ∧
    K.d₀ n k ε * r / 2 + 3 * (K.delta45 n k ε * r) ≤ r ∧
    K.delta45 n k ε / r ^ 2 * (2 * r) ^ 2 ≤ 4 ∧
    K.delta45 n k ε / r ^ 2 ≤ K.δs n k ε / (K.s₀ n k ε * r) ^ 2 := by
  have hδ := hK.delta45_pos
  have hd₀ := hK.d₀_pos
  have hd₀1 := hK.d₀_lt
  have hs₀ := hK.s₀_pos
  have hs₀1 := hK.s₀_lt_one
  have hLs₀ := hK.L_mul_s₀
  have hδinv := hK.two_le_inv_delta45
  have hδseg := hK.delta45_le_seg
  have hδδs := hK.delta45_le_δs
  have hδc12 := hK.delta45_le_δc12
  have hδc1 := hK.δc_lt
  have hδs := hK.δs_pos
  have hL := hK.L_pos
  unfold recenterConst at hδseg hδc12 ⊢
  have h3δ : 3 * K.delta45 n k ε ≤ 1 / 4 := by linarith
  have hinvr : 2 * r ≤ (K.delta45 n k ε)⁻¹ * r := mul_le_mul_of_nonneg_right hδinv hr.le
  have hs₀eq : K.δs n k ε * K.d₀ n k ε / (4 * K.L n k ε) = K.δs n k ε * K.s₀ n k ε := by
    unfold InputConstants.s₀; ring
  refine ⟨by rw [← mul_assoc, hLs₀], by linarith [mul_pos hd₀ hr], by linarith [mul_pos hd₀ hr],
    by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith, ?_, ?_⟩
  · rw [hs₀eq] at hδseg
    calc 6 * (K.delta45 n k ε * r) = (6 * K.delta45 n k ε) * r := by ring
      _ ≤ (K.δs n k ε * K.s₀ n k ε) * r := mul_le_mul_of_nonneg_right hδseg hr.le
      _ = _ := by ring
  · have : K.delta45 n k ε / r ^ 2 * (2 * r) ^ 2 = 4 * K.delta45 n k ε := by field_simp; ring
    rw [this]; linarith
  · have hsr : (K.s₀ n k ε * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    calc K.delta45 n k ε / r ^ 2 ≤ K.δs n k ε / r ^ 2 := by gcongr
      _ ≤ K.δs n k ε / (K.s₀ n k ε * r) ^ 2 := by gcongr

/-- CONDITIONAL. **Case 1 of Proposition 4.5**: a point `z'` with `d(z,z') ≥ d₀ r`. -/
theorem case1 [MeasurableSpace M] [BorelSpace M] {K : InputConstants}
    (h41 : Lemma41Input.{u} K.L K.δs) (hBG : BGCompareInput.{u} K.D)
    (hn : 2 ≤ n) {k : ℕ} (m : ℕ) (hkn : k < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK : K.Facts n k ε) (μ : Measure M) (hμ : IsRiemannianVolume n M μ) {p : M} {r : ℝ}
    (hr : 0 < r) (hRic : RicciGE n M (-(K.delta45 n k ε / r ^ 2)))
    {Z : Type u} [MetricSpace Z] [ProperSpace Z] (hZ : IsLengthSpace Z) {z z' : Z}
    {Φ : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hΦ : IsPointedApprox Φ (toMetricOf p) (WithLp.toLp 2 (0, z)) ((K.delta45 n k ε)⁻¹ * r)
      (K.delta45 n k ε * r))
    (hz' : K.d₀ n k ε * r ≤ dist z z') :
    ∃ (q : M) (s : ℝ), 0 < s ∧ s ≤ r ∧ IsSplitBall (k + 1) ε s q ∧
      ENNReal.ofReal (K.s₀ n k ε ^ n / (K.D n 4 * 2 ^ n)) * volRatio μ m p r ≤
        volRatio μ m q s := by
  obtain ⟨N1, N2, N3, N4, N5, N6, N7, N8, N9, N10⟩ := hK.case1_numbers hr
  have hδ := hK.delta45_pos
  have hs₀ := hK.s₀_pos
  have hT : 0 ≤ (K.delta45 n k ε)⁻¹ * r := by positivity
  have hΦc := hΦ.ghClose hT
  have hZg : IsGeodesicSpace Z := hZ.isGeodesicSpace
  have hY : HasApproxSegments (WithLp 2 ((𝔼 k) × Z)) :=
    hasApproxSegments_of_normedSpace.withLp hZg.hasApproxSegments
  -- the segment of half-length `L s₀ r = d₀ r / 4` centred at distance `d₀ r / 2` from `z`
  obtain ⟨zb, hzzb, γ, hγ0, hγ⟩ := hZg.exists_centered_segment z z'
    (a := K.d₀ n k ε * r / 2) (h := K.L n k ε * (K.s₀ n k ε * r))
    (by rw [N1]; exact mul_nonneg (div_nonneg hK.d₀_pos.le (by norm_num)) hr.le)
    (by rw [N1]; exact N2) (by rw [N1]; linarith)
  have hbc : dist (WithLp.toLp 2 ((0 : 𝔼 k), z)) (WithLp.toLp 2 ((0 : 𝔼 k), zb)) =
      K.d₀ n k ε * r / 2 := by
    rw [dist_toLp_same_fst, hzzb]
  have hc : WithLp.toLp 2 ((0 : 𝔼 k), zb) ∈
      closedBall (WithLp.toLp 2 ((0 : 𝔼 k), z)) ((K.delta45 n k ε)⁻¹ * r) := by
    rw [mem_closedBall, dist_comm, hbc]; exact N4
  obtain ⟨q', hq', hq'c⟩ := hΦc.dense _ hc
  obtain ⟨hGH, hqp⟩ := hΦc.recenter hY hq' hq'c (S := K.L n k ε * (K.s₀ n k ε * r))
    (by rw [N1]; exact mul_nonneg (div_nonneg hK.d₀_pos.le (by norm_num)) hr.le)
    (by rw [hbc, N1]; exact N5)
  rw [hbc] at hqp
  -- Lemma 4.1
  have hsplit : IsSplitBall (k + 1) ε (K.s₀ n k ε * r) (ofMetricOf q') := by
    obtain ⟨-, -, -, h⟩ := h41 n k (by omega) hkn ε hε0 hε1
    exact h M (ofMetricOf q') (K.s₀ n k ε * r) (by positivity)
      (ricciGE_mono hRic (neg_le_neg N10)) Z inferInstance hZg zb ⟨Φ, hGH.mono N7⟩
      ⟨γ, hγ0, hγ⟩
  refine ⟨ofMetricOf q', K.s₀ n k ε * r, by positivity, N6, hsplit, ?_⟩
  -- volume comparison
  have hsub : Metric.closedEBall p (ENNReal.ofReal r) ⊆
      Metric.closedEBall (ofMetricOf q') (ENNReal.ofReal (2 * r)) := by
    intro y hy
    rw [mem_closedEBall_iff_toMetricOf hr.le, mem_closedBall] at hy
    rw [mem_closedEBall_iff_toMetricOf (by positivity), mem_closedBall, toMetricOf_ofMetricOf]
    have := dist_triangle (toMetricOf y) (toMetricOf p) q'
    rw [dist_comm (toMetricOf p) q'] at this
    linarith
  obtain ⟨hD4, hBG4⟩ := hBG n hn 4 (by norm_num)
  have hbg := hBG4 M μ hμ (K.delta45 n k ε / r ^ 2) (by positivity) hRic (ofMetricOf q')
    (K.s₀ n k ε * r) (2 * r) (by positivity) (by linarith) N9
  have hX : μ (Metric.closedEBall p (ENNReal.ofReal r)) ≤
      ENNReal.ofReal (K.D n 4 * (2 * r / (K.s₀ n k ε * r)) ^ n) *
        μ (Metric.closedEBall (ofMetricOf q') (ENNReal.ofReal (K.s₀ n k ε * r))) :=
    (measure_mono hsub).trans (hbg.trans (by gcongr; exact Metric.eball_subset_closedEBall))
  unfold volRatio
  refine ofReal_mul_chain (div_pos (pow_pos hs₀ n) (mul_pos hD4 (by positivity))).le
    (mul_nonneg hD4.le (by positivity)) hX ?_
  have e1 : 2 * r / (K.s₀ n k ε * r) = 2 / K.s₀ n k ε := by field_simp
  have hP : K.s₀ n k ε ^ n / (K.D n 4 * 2 ^ n) * (K.D n 4 * (2 / K.s₀ n k ε) ^ n) = 1 := by
    rw [div_pow]; field_simp
  rw [e1, hP, one_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) N6 m)

/-- CONDITIONAL. **Case 2, one cell**: Lemma 4.1 on the segment of `Y_j` after recentering. -/
theorem cell_step {K : InputConstants} (h41 : Lemma41Input.{u} K.L K.δs) (hn : 2 ≤ n) {k : ℕ}
    (hkn : k < n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : K.Facts n k ε) {r t : ℝ} (ht : 0 < t)
    (htr : t ≤ r) (hRic : RicciGE n M (-(K.delta45 n k ε / r ^ 2))) {qj : M} {Y : Type u}
    [MetricSpace Y] (hYp : ProperSpace Y) (hYg : IsGeodesicSpace Y) {y a : Y}
    (hya : K.c₀ n * t ≤ dist y a) {f : MetricOf M → WithLp 2 ((𝔼 k) × Y)}
    (hf : GHClose f (toMetricOf qj) (WithLp.toLp 2 (0, y)) (K.bigA n k ε * t)
      (K.eta n k ε * t)) :
    ∃ q : M, IsSplitBall (k + 1) ε (K.theta n k ε * t) q ∧
      dist (toMetricOf q) (toMetricOf qj) ≤ K.c₀ n * t / 4 + 3 * (K.eta n k ε * t) := by
  set L := K.L n k ε with hLdef
  set ϑ := K.theta n k ε with hϑdef
  set η := K.eta n k ε with hηdef
  set A := K.bigA n k ε with hAdef
  set c₀ := K.c₀ n with hc₀def
  set δs := K.δs n k ε with hδsdef
  set δ := K.delta45 n k ε with hδdef
  have hAeq : A = c₀ / 4 + L * ϑ + 3 := rfl
  have hϑ := hK.theta_pos
  have hϑ1 := hK.theta_le_one
  have hLϑ := hK.L_mul_theta_le
  have hη := hK.eta_pos
  have hη2 := hK.eta_le_half
  have h6η := hK.six_eta_le
  have hc₀ := hK.c₀_pos
  have hL := hK.L_pos
  have hδ := hK.delta45_pos
  have hδδs := hK.delta45_le_δs
  unfold recenterConst at h6η
  have hr : 0 < r := ht.trans_le htr
  have hLϑt : L * (ϑ * t) = L * ϑ * t := by ring
  obtain ⟨yb, hyyb, γ, hγ0, hγ⟩ := hYg.exists_centered_segment y a (a := c₀ * t / 4)
    (h := L * (ϑ * t)) (by positivity) (by rw [hLϑt]; nlinarith) (by rw [hLϑt]; nlinarith)
  have hbc : dist (WithLp.toLp 2 ((0 : 𝔼 k), y)) (WithLp.toLp 2 ((0 : 𝔼 k), yb)) =
      c₀ * t / 4 := by
    rw [dist_toLp_same_fst, hyyb]
  have hc : WithLp.toLp 2 ((0 : 𝔼 k), yb) ∈ closedBall (WithLp.toLp 2 ((0 : 𝔼 k), y)) (A * t) := by
    rw [mem_closedBall, dist_comm, hbc, hAeq]; nlinarith [mul_pos hL hϑ]
  obtain ⟨q', hq', hq'c⟩ := hf.dense _ hc
  have hY2 : HasApproxSegments (WithLp 2 ((𝔼 k) × Y)) :=
    hasApproxSegments_of_normedSpace.withLp hYg.hasApproxSegments
  obtain ⟨hGH, hdist⟩ := hf.recenter hY2 hq' hq'c (S := L * (ϑ * t)) (by positivity)
    (by rw [hbc, hLϑt, hAeq]; nlinarith)
  rw [hbc] at hdist
  refine ⟨ofMetricOf q', ?_, hdist⟩
  obtain ⟨-, -, -, h⟩ := h41 n k hn hkn ε hε0 hε1
  refine h M (ofMetricOf q') (ϑ * t) (by positivity) ?_ Y hYp hYg yb ⟨f, hGH.mono ?_⟩
    ⟨γ, hγ0, hγ⟩
  · refine ricciGE_mono hRic (neg_le_neg ?_)
    have hsr : (ϑ * t) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    calc δ / r ^ 2 ≤ δs / r ^ 2 := by gcongr
      _ ≤ δs / (ϑ * t) ^ 2 := by
        gcongr
        · exact hK.δs_pos.le
  · unfold recenterConst
    nlinarith

/-- The numerical inequalities used in the volume part of Case 2. -/
theorem _root_.IntermediateCurvature.Conditional.InputConstants.Facts.case2_numbers
    {K : InputConstants} {n k : ℕ} {ε : ℝ} (hK : K.Facts n k ε) (hC : 0 < K.C n k) {r t : ℝ}
    (ht : 0 < t) (htr : t ≤ r) :
    1 ≤ K.rho2 n k ε ∧ K.theta n k ε * t ≤ r ∧ K.theta n k ε * t ≤ K.rho2 n k ε * t ∧
    K.delta45 n k ε / r ^ 2 * (K.rho2 n k ε * t) ^ 2 ≤ K.rho2 n k ε ^ 2 ∧
    K.delta45 n k ε / r ^ 2 * r ^ 2 ≤ 1 ∧
    K.rho2 n k ε * t = K.C n k * t + (K.c₀ n * t / 4 + 3 * (K.eta n k ε * t)) + t := by
  have hϑ1 := hK.theta_le_one
  have hϑ := hK.theta_pos
  have hη := hK.eta_pos
  have hc₀ := hK.c₀_pos
  have hδ := hK.delta45_pos
  have hδ1 := hK.delta45_le_half
  have hr : 0 < r := ht.trans_le htr
  have hρ : 1 ≤ K.rho2 n k ε := by unfold InputConstants.rho2; linarith
  have hϑt : K.theta n k ε * t ≤ t := by nlinarith
  refine ⟨hρ, hϑt.trans htr, hϑt.trans (by nlinarith), ?_, ?_, by unfold InputConstants.rho2; ring⟩
  · have h1 : (K.rho2 n k ε * t) ^ 2 ≤ (K.rho2 n k ε * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have e : K.delta45 n k ε / r ^ 2 * (K.rho2 n k ε * r) ^ 2 = K.delta45 n k ε * K.rho2 n k ε ^ 2 := by
      field_simp
    calc K.delta45 n k ε / r ^ 2 * (K.rho2 n k ε * t) ^ 2
        ≤ K.delta45 n k ε / r ^ 2 * (K.rho2 n k ε * r) ^ 2 := by gcongr
      _ = K.delta45 n k ε * K.rho2 n k ε ^ 2 := e
      _ ≤ 1 * K.rho2 n k ε ^ 2 := by gcongr; linarith
      _ = _ := one_mul _
  · rw [div_mul_cancel₀ _ (by positivity)]; linarith

/-- The final real inequality of Case 2. -/
theorem case2_real {c D₁ C D₂ ρ ϑ r T : ℝ} {m n : ℕ} (hc : 0 < c) (hD₁ : 0 < D₁) (hC : 0 < C)
    (hD₂ : 0 < D₂) (hρ : 0 < ρ) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hr : 0 < r) (hT : 0 < T) :
    c / (D₁ * C * D₂ * (ρ / ϑ) ^ n) *
        ((c * T ^ m)⁻¹ * (D₁ * (r / r) ^ n * (D₂ * (ρ * T / (ϑ * T)) ^ n) * (C * r ^ m))) *
        (r ^ m)⁻¹ ≤ ((ϑ * T) ^ m)⁻¹ := by
  have e1 : ρ * T / (ϑ * T) = ρ / ϑ := mul_div_mul_right _ _ hT.ne'
  rw [div_self hr.ne', one_pow, mul_one, e1]
  have e2 : c / (D₁ * C * D₂ * (ρ / ϑ) ^ n) *
      ((c * T ^ m)⁻¹ * (D₁ * (D₂ * (ρ / ϑ) ^ n) * (C * r ^ m))) * (r ^ m)⁻¹ = (T ^ m)⁻¹ := by
    have : (ρ / ϑ) ^ n ≠ 0 := by positivity
    field_simp
  rw [e2]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) m)

/-- CONDITIONAL. **Case 2 of Proposition 4.5**: the residual factor is macroscopically small. -/
theorem case2 [MeasurableSpace M] [BorelSpace M] {K : InputConstants}
    (h41 : Lemma41Input.{u} K.L K.δs) (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C)
    (hBG : BGCompareInput.{u} K.D) (hn : 2 ≤ n) {k m : ℕ} (hkn : k < n) (hkm : k ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hK : K.Facts n k ε) (μ : Measure M)
    (hμ : IsRiemannianVolume n M μ) {p : M} {r : ℝ} (hr : 0 < r)
    (hRic : RicciGE n M (-(K.delta45 n k ε / r ^ 2)))
    {Z : Type u} [MetricSpace Z] [ProperSpace Z] (hZ : IsLengthSpace Z) {z : Z}
    {Φ : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hΦ : IsPointedApprox Φ (toMetricOf p) (WithLp.toLp 2 (0, z)) ((K.delta45 n k ε)⁻¹ * r)
      (K.delta45 n k ε * r))
    (hsmall : ∀ z' : Z, dist z z' < K.R₀ n k ε * r → dist z z' < K.d₀ n k ε * r) :
    ∃ (q : M) (s : ℝ), 0 < s ∧ s ≤ r ∧ IsSplitBall (k + 1) ε s q ∧
      ENNReal.ofReal (K.c n / (K.D n 1 * K.C n k * K.D n (K.rho2 n k ε ^ 2) *
        (K.rho2 n k ε / K.theta n k ε) ^ n)) * volRatio μ m p r ≤ volRatio μ m q s := by
  have hδ := hK.delta45_pos
  -- closeness to `ℝᵏ` at scale `δ_c⁻¹ r`
  have heuc := ghClose_euclid_of_small hZ.isGeodesicSpace.hasApproxSegments hδ hK.δc_pos
    hK.δc_lt hr hK.delta45_le_δc10 hK.delta45_le_δc12 hΦ hsmall
  -- Proposition 4.4
  obtain ⟨-, -, hc0, hC0, -, h44M⟩ := h44 n k (by omega) hkn (K.bigA n k ε) (K.eta n k ε)
    hK.bigA_pos hK.eta_pos (by linarith [hK.eta_le_half])
  obtain ⟨N, G, q, t, E, hN, -, -, hEm, hdisj, hGE, hvolG, hsum, hj⟩ :=
    h44M M μ hμ p r hr (ricciGE_mono hRic (neg_le_neg (by gcongr; exact hK.delta45_le_δc)))
      ⟨_, heuc⟩
  -- pigeonhole: a heavy cell
  obtain ⟨j, hjpig⟩ := exists_sum_mul_le hN (fun j => μ (E j)) (fun j => t j ^ m)
    (fun j => pow_nonneg (hj j).2.1.le m)
  have hμG : μ G = ∑ j, μ (E j) := by rw [hGE, measure_iUnion hdisj hEm, tsum_fintype]
  rw [← hμG] at hjpig
  have hS : ∑ i, t i ^ m ≤ K.C n k * r ^ m := by
    calc ∑ i, t i ^ m ≤ ∑ i, t i ^ k * r ^ (m - k) := Finset.sum_le_sum fun i _ => by
          have h0 := (hj i).2.1.le
          have h1 := (hj i).2.2.1
          calc t i ^ m = t i ^ k * t i ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
            _ ≤ t i ^ k * r ^ (m - k) := by gcongr
      _ = (∑ i, t i ^ k) * r ^ (m - k) := by rw [Finset.sum_mul]
      _ ≤ K.C n k * r ^ k * r ^ (m - k) := by gcongr
      _ = K.C n k * r ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm]
  obtain ⟨-, htj, htjr, hEj, Y, _, hYp, hYg, y, a, hya, f, hf⟩ := hj j
  obtain ⟨qq, hsplit, hdist⟩ := cell_step h41 hn hkn hε0 hε1 hK htj htjr hRic hYp hYg hya hf
  obtain ⟨P1, P2, P3, P4, P5, P6⟩ := hK.case2_numbers hC0 htj htjr
  refine ⟨qq, K.theta n k ε * t j, mul_pos hK.theta_pos htj, P2, hsplit, ?_⟩
  -- the heavy cell lies in a ball of comparable radius around `qq`
  have hEsub : E j ⊆ Metric.closedEBall qq (ENNReal.ofReal (K.rho2 n k ε * t j)) := by
    intro x hx
    have hx' := hEj hx
    rw [mem_eball_iff_toMetricOf, mem_ball] at hx'
    rw [mem_closedEBall_iff_toMetricOf (by positivity), mem_closedBall]
    have := dist_triangle (toMetricOf x) (toMetricOf (q j)) (toMetricOf qq)
    rw [dist_comm (toMetricOf (q j))] at this
    rw [P6]
    linarith
  have hκ : 0 ≤ K.delta45 n k ε / r ^ 2 := by positivity
  obtain ⟨hD2, hBG2⟩ := hBG n hn (K.rho2 n k ε ^ 2) (sq_nonneg _)
  have hbg2 := hBG2 M μ hμ _ hκ hRic qq (K.theta n k ε * t j) (K.rho2 n k ε * t j)
    (mul_pos hK.theta_pos htj) P3 P4
  obtain ⟨hD1, hBG1⟩ := hBG n hn 1 zero_le_one
  have hbg1 := hBG1 M μ hμ _ hκ hRic p r r hr le_rfl P5
  have hX : μ (Metric.closedEBall p (ENNReal.ofReal r)) ≤
      ENNReal.ofReal ((K.c n * t j ^ m)⁻¹ * (K.D n 1 * (r / r) ^ n *
        (K.D n (K.rho2 n k ε ^ 2) * (K.rho2 n k ε * t j / (K.theta n k ε * t j)) ^ n) *
        (K.C n k * r ^ m))) *
      μ (Metric.closedEBall qq (ENNReal.ofReal (K.theta n k ε * t j))) := by
    apply le_ofReal_mul_of_ofReal_mul_le (mul_pos hc0 (pow_pos htj m))
    have hD1' : 0 ≤ K.D n 1 * (r / r) ^ n := (mul_pos hD1 (by positivity)).le
    have hD2' : 0 ≤ K.D n (K.rho2 n k ε ^ 2) *
        (K.rho2 n k ε * t j / (K.theta n k ε * t j)) ^ n :=
      mul_nonneg hD2.le (pow_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans P1) htj.le)
        (mul_pos hK.theta_pos htj).le) n)
    calc ENNReal.ofReal (K.c n * t j ^ m) * μ (Metric.closedEBall p (ENNReal.ofReal r))
        ≤ ENNReal.ofReal (K.c n) * ENNReal.ofReal (t j ^ m) *
            (ENNReal.ofReal (K.D n 1 * (r / r) ^ n) *
              μ (Metric.eball p (ENNReal.ofReal r))) := by
          rw [ENNReal.ofReal_mul hc0.le]; gcongr
      _ = ENNReal.ofReal (K.D n 1 * (r / r) ^ n) *
            ((ENNReal.ofReal (K.c n) * μ (Metric.eball p (ENNReal.ofReal r))) *
              ENNReal.ofReal (t j ^ m)) := by ring
      _ ≤ ENNReal.ofReal (K.D n 1 * (r / r) ^ n) * (μ G * ENNReal.ofReal (t j ^ m)) := by
          gcongr
      _ ≤ ENNReal.ofReal (K.D n 1 * (r / r) ^ n) *
            (μ (E j) * ENNReal.ofReal (∑ i, t i ^ m)) := by gcongr
      _ ≤ ENNReal.ofReal (K.D n 1 * (r / r) ^ n) *
            (μ (E j) * ENNReal.ofReal (K.C n k * r ^ m)) := by gcongr
      _ ≤ ENNReal.ofReal (K.D n 1 * (r / r) ^ n) *
            ((ENNReal.ofReal (K.D n (K.rho2 n k ε ^ 2) *
                (K.rho2 n k ε * t j / (K.theta n k ε * t j)) ^ n) *
              μ (Metric.closedEBall qq (ENNReal.ofReal (K.theta n k ε * t j)))) *
              ENNReal.ofReal (K.C n k * r ^ m)) := by
          gcongr
          exact (measure_mono hEsub).trans
            (hbg2.trans (by gcongr; exact Metric.eball_subset_closedEBall))
      _ = μ (Metric.closedEBall qq (ENNReal.ofReal (K.theta n k ε * t j))) *
            ENNReal.ofReal (K.D n 1 * (r / r) ^ n *
              (K.D n (K.rho2 n k ε ^ 2) *
                (K.rho2 n k ε * t j / (K.theta n k ε * t j)) ^ n) * (K.C n k * r ^ m)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hD1' hD2'), ENNReal.ofReal_mul hD1']; ring
  have hρϑ : 0 < (K.rho2 n k ε / K.theta n k ε) ^ n :=
    pow_pos (div_pos (zero_lt_one.trans_le P1) hK.theta_pos) n
  have hγ : 0 ≤ (K.c n * t j ^ m)⁻¹ * (K.D n 1 * (r / r) ^ n *
      (K.D n (K.rho2 n k ε ^ 2) * (K.rho2 n k ε * t j / (K.theta n k ε * t j)) ^ n) *
      (K.C n k * r ^ m)) := by
    refine mul_nonneg (inv_nonneg.2 (mul_pos hc0 (pow_pos htj m)).le) (mul_nonneg (mul_nonneg
      (mul_pos hD1 (by positivity)).le (mul_nonneg hD2.le (pow_nonneg (div_nonneg
        (mul_nonneg (zero_le_one.trans P1) htj.le) (mul_pos hK.theta_pos htj).le) n)))
      (mul_pos hC0 (pow_pos hr m)).le)
  unfold volRatio
  exact ofReal_mul_chain (div_pos hc0 (mul_pos (mul_pos (mul_pos hD1 hC0) hD2) hρϑ)).le hγ hX
    (case2_real hc0 hD1 hC0 hD2 (zero_lt_one.trans_le P1) hK.theta_pos hK.theta_le_one hr htj)

end Cases

/-! ### Proposition 4.5 -/

/-- The range facts of the constants, from the inputs. -/
theorem facts_of_inputs {K : InputConstants} (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) {n k : ℕ} (hn : 2 ≤ n) (hkn : k < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : K.Facts n k ε := by
  obtain ⟨hL, hδs0, hδs1, -⟩ := h41 n k hn hkn ε hε0 hε1
  have hL1 : 1 < K.L n k ε := ((one_lt_inv₀ hε0).2 hε1).trans hL
  obtain ⟨-, -, -, -, hc₀, -⟩ := h44 n k hn hkn 1 (1 / 2) one_pos (by norm_num) (by norm_num)
  have hϑ : 0 < K.theta n k ε := lt_min (div_pos hc₀ (by linarith)) one_pos
  have hη : 0 < K.eta n k ε :=
    lt_min (by norm_num) (div_pos (mul_pos hδs0 hϑ) (by norm_num [recenterConst]))
  have hη1 : K.eta n k ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hA : 0 < K.bigA n k ε := by
    unfold InputConstants.bigA
    have := mul_pos (zero_lt_one.trans hL1) hϑ
    positivity
  obtain ⟨hδc0, hδc1, -⟩ := h44 n k hn hkn _ _ hA hη hη1
  exact ⟨hL1, hδs0, hδs1, hc₀, hδc0, hδc1⟩

/-- CONDITIONAL. **Proposition 4.5** (rank improvement), from `Lemma41Input`, `Prop44Input` and
`BGCompareInput`, with the explicit constants `δ = delta45 n k ε`, `c = c45 n k ε` (paper (24),
(25)). Volume ratios are closed-ball ratios `Ex_m(x,r) = Vol B̄_r(x) / r^m`. -/
theorem prop45_of_inputs {K : InputConstants} (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (hBG : BGCompareInput.{u} K.D)
    {n m k : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n - 2) (hkm : k ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    0 < K.delta45 n k ε ∧ K.delta45 n k ε < 1 ∧ 0 < K.c45 n k ε ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ → ∀ (p : M) (r : ℝ), 0 < r →
      RicciGE n M (-(K.delta45 n k ε / r ^ 2)) → IsSplitBall k (K.delta45 n k ε) r p →
      ∃ (q : M) (s : ℝ), 0 < s ∧ s ≤ r ∧ IsSplitBall (k + 1) ε s q ∧
        ENNReal.ofReal (K.c45 n k ε) * volRatio μ m p r ≤ volRatio μ m q s := by
  have hkn : k < n := by omega
  have hK := facts_of_inputs h41 h44 (by omega) hkn hε0 hε1
  obtain ⟨-, -, hc0, hC0, -, -⟩ := h44 n k (by omega) hkn _ _ hK.bigA_pos hK.eta_pos
    (by linarith [hK.eta_le_half])
  have hD4 := (hBG n hn 4 (by norm_num)).1
  have hD1 := (hBG n hn 1 zero_le_one).1
  have hD2 := (hBG n hn (K.rho2 n k ε ^ 2) (sq_nonneg _)).1
  have hρ : 1 ≤ K.rho2 n k ε := by
    unfold InputConstants.rho2; linarith [hK.c₀_pos, hK.eta_pos]
  refine ⟨hK.delta45_pos, hK.delta45_lt_one, lt_min
    (div_pos (pow_pos hK.s₀_pos n) (mul_pos hD4 (by positivity)))
    (div_pos hc0 (mul_pos (mul_pos (mul_pos hD1 hC0) hD2)
      (pow_pos (div_pos (zero_lt_one.trans_le hρ) hK.theta_pos) n))), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ p r hr hRic hsplit
  obtain ⟨Z, _, hZp, hZl, z, Φ, hΦ⟩ := hsplit
  by_cases hcase : ∃ z' : Z, dist z z' < K.R₀ n k ε * r ∧ K.d₀ n k ε * r ≤ dist z z'
  · -- Case 1: a long enough segment through `z`
    obtain ⟨z', -, hz'⟩ := hcase
    obtain ⟨q, s, hs, hsr, hspl, hvol⟩ := case1 h41 hBG hn m hkn hε0 hε1 hK μ hμ hr hRic hZl hΦ hz'
    exact ⟨q, s, hs, hsr, hspl, le_trans (by gcongr; exact min_le_left _ _) hvol⟩
  · -- Case 2: the residual factor is macroscopically small
    push Not at hcase
    obtain ⟨q, s, hs, hsr, hspl, hvol⟩ :=
      case2 h41 h44 hBG hn hkn hkm hε0 hε1 hK μ hμ hr hRic hZl hΦ hcase
    exact ⟨q, s, hs, hsr, hspl, le_trans (by gcongr; exact min_le_right _ _) hvol⟩

end IntermediateCurvature.Conditional
