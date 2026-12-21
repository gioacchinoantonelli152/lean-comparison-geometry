module

public import RicciGeometry.Cone.VolumeConeDim
public import RicciGeometry.Cone.VolumeConeBalls
public import RicciGeometry.Cone.PointedBalls
public import RicciGeometry.Comparison.BishopGromovLimit
public import RicciGeometry.Splitting.AlmostSplittingConnected
public import RicciGeometry.Measure.Hausdorff

/-!
# Volume close to Euclidean ⇒ GH close to Euclidean at a small radius

Converse part of Theorem 16.18 (p. 100), a **weak intermediate statement**: the radius `r = r(ε, n)` depends on `ε` (and the error is relative, `ε r`).
This is not the statement with radius `c(n)` independent of `ε`.

* `tendsto_bgRatio_of_volume` — `Vol(B_1(p_i)) ≥ ω_n − δ_i`, `Ric ≥ −Λ_i`, `δ_i, Λ_i → 0` give
  `θ_{p_i}(R s_i) → 1` for `s_i → 0` (Bishop–Gromov with the model `−Λ_i/(n − 1)`);
* **`exists_pghEDist_lt_of_volume_small`** — for `n ≥ 1` and `ε > 0` there are `0 < r ≤ 1`, `Λ > 0`
  and `δ > 0` such that `Ric ≥ −Λ` (`RicciGE n M (-Λ)`) and `Vol(B_1(p)) ≥ ω_n − δ` imply
  `d_pGH((B_r(p), p), (B_r(0), 0)) < ε r` (contradiction, rescaling by `r_i → 0`, Gromov
  precompactness, Euclidean blow-up limit `ℝⁿ`, convergence of balls).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Ric ≥ −Λ` is `Ric ≥ (n − 1)κ` for some `κ ∈ [−Λ, 0]`. -/
theorem exists_model_curv (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : RicciGE n M (-Λ)) :
    ∃ κ : ℝ, -Λ ≤ κ ∧ κ ≤ 0 ∧ RicciGE n M (((n : ℝ) - 1) * κ) := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    refine ⟨0, by linarith, le_rfl, ?_⟩
    simpa using (ricciGE_zero_of_dim_one (M := M))
  · have hn2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    refine ⟨-Λ / ((n : ℝ) - 1), ?_, ?_, ?_⟩
    · rw [neg_div, neg_le_neg_iff]; exact div_le_self hΛ hn2
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rwa [mul_div_cancel₀ _ (by linarith : (n : ℝ) - 1 ≠ 0)]

end Single

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Almost maximal volume gives asymptotically maximal volume ratios at small scales.** -/
theorem tendsto_bgRatio_of_volume (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i)) {Λ δ s : ℕ → ℝ} (hΛ0 : ∀ i, 0 ≤ Λ i)
    (hΛ : Tendsto Λ atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciGE n (M i) (-(Λ i)))
    (hRic1 : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p : ∀ i, M i}
    (hvol : ∀ i, unitBallVolume n - δ i ≤ ballVolume (μ i) (p i) 1) (hs : ∀ i, 0 < s i)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    ∀ R > 0, Tendsto (fun i ↦ bgRatio n (μ i) (p i) (R * s i)) atTop (𝓝 1) := by
  intro R hR
  have hn0 : 0 < n := hn
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  have hV01 : volModel n 0 1 = unitBallVolume n := by
    rw [volModel_zero_curv hn0, sphereArea_eq_mul_unitBallVolume hn0, one_pow, mul_one]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp
  set L : ℕ → ℝ := fun i ↦ (unitBallVolume n - δ i) /
    (Real.cosh √(Λ i) ^ (n - 1) * unitBallVolume n) / Real.cosh (R * s i) ^ (n - 1) with hLdef
  have hL : Tendsto L atTop (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ Real.cosh √(Λ i) ^ (n - 1)) atTop (𝓝 1) := by
      have := ((Real.continuous_cosh.comp Real.continuous_sqrt).tendsto 0).comp hΛ
      simpa [Real.cosh_zero] using this.pow (n - 1)
    have h2 : Tendsto (fun i ↦ Real.cosh (R * s i) ^ (n - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun i ↦ R * s i) atTop (𝓝 0) := by simpa using hs0.const_mul R
      simpa [Real.cosh_zero] using ((Real.continuous_cosh.tendsto 0).comp h0).pow (n - 1)
    have h3 := ((tendsto_const_nhds (x := (unitBallVolume n : ℝ))).sub hδ).div
      (h1.mul (tendsto_const_nhds (x := (unitBallVolume n : ℝ)))) (by simp [hω.ne'])
    have h4 := h3.div h2 one_ne_zero
    simp only [sub_zero, one_mul, div_self hω.ne', div_one] at h4
    exact h4
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun i ↦
    (bgRatio_le_one hn (hRic1 i) (hμ i) _ (mul_pos hR (hs i))).trans_lt ha⟩
  filter_upwards [hL.eventually (lt_mem_nhds ha),
    (hs0.const_mul R).eventually (ge_mem_nhds (show R * 0 < 1 by simp)),
    hδ.eventually (ge_mem_nhds hω)] with i hLi hRi hδi
  refine hLi.trans_le ?_
  set t := R * s i with ht
  have ht0 : 0 < t := mul_pos hR (hs i)
  obtain ⟨κ, hκΛ, hκ0, hRκ⟩ := exists_model_curv hn (hΛ0 i) (hRic i)
  have hBG := ballVolume_div_volModel_antitone hn hκ0 hRκ (hμ i) (p i) ht0 hRi
  have hVκ1 : volModel n κ 1 ≤ Real.cosh √(Λ i) ^ (n - 1) * volModel n 0 1 :=
    volModel_le_mul_volModel_zero hκ0 zero_le_one (by linarith)
  rw [hV01] at hVκ1
  have hVκt : volModel n 0 t ≤ volModel n κ t := volModel_zero_le hn0 hκ0 ht0.le
  have hV1t : volModel n (-1) t ≤ Real.cosh √(t ^ 2) ^ (n - 1) * volModel n 0 t :=
    volModel_le_mul_volModel_zero (by norm_num) ht0.le (by linarith)
  rw [Real.sqrt_sq ht0.le] at hV1t
  have hVκ1p : 0 < volModel n κ 1 := volModel_pos hn0 hκ0 one_pos
  have hVκtp : 0 < volModel n κ t := volModel_pos hn0 hκ0 ht0
  have hVm1 : 0 < volModel n (-1) t := volModel_pos hn0 (by norm_num) ht0
  have hc1 : 0 < Real.cosh √(Λ i) ^ (n - 1) := pow_pos (Real.cosh_pos _) _
  have hct : 0 < Real.cosh t ^ (n - 1) := pow_pos (Real.cosh_pos _) _
  have hnum : 0 ≤ unitBallVolume n - δ i := by linarith
  -- `Vol(B_1)/V(κ,1) ≥ (ω − δ)/(cosh^{n−1} ω)`
  have hA : (unitBallVolume n - δ i) / (Real.cosh √(Λ i) ^ (n - 1) * unitBallVolume n) ≤
      ballVolume (μ i) (p i) 1 / volModel n κ 1 :=
    (div_le_div_of_nonneg_left hnum hVκ1p hVκ1).trans
      (div_le_div_of_nonneg_right (hvol i) hVκ1p.le)
  -- `V(κ, t) ≥ V(−1, t)/cosh^{n−1}`
  have hB : volModel n (-1) t / Real.cosh t ^ (n - 1) ≤ volModel n κ t := by
    rw [div_le_iff₀ hct]; nlinarith
  unfold bgRatio
  rw [le_div_iff₀ hVm1]
  have hball : ballVolume (μ i) (p i) 1 / volModel n κ 1 * volModel n κ t ≤
      ballVolume (μ i) (p i) t := by
    have := mul_le_mul_of_nonneg_right hBG hVκtp.le
    rwa [div_mul_cancel₀ _ hVκtp.ne'] at this
  have hA0 : 0 ≤ (unitBallVolume n - δ i) / (Real.cosh √(Λ i) ^ (n - 1) * unitBallVolume n) :=
    by positivity
  calc L i * volModel n (-1) t
      = (unitBallVolume n - δ i) / (Real.cosh √(Λ i) ^ (n - 1) * unitBallVolume n) *
          (volModel n (-1) t / Real.cosh t ^ (n - 1)) := by
        rw [hLdef]; ring
    _ ≤ ballVolume (μ i) (p i) 1 / volModel n κ 1 * volModel n κ t :=
        mul_le_mul hA hB (div_nonneg hVm1.le hct.le)
          (div_nonneg ENNReal.toReal_nonneg hVκ1p.le)
    _ ≤ ballVolume (μ i) (p i) t := hball

end Sequence

/-- **Volume close to Euclidean ⇒ GH close to Euclidean at a small radius** (labelled weak
intermediate for the converse part of Theorem 16.18, p. 100; the radius depends on `ε`). For
`n ≥ 1` and `ε > 0` there are `0 < r ≤ 1`, `Λ > 0` and `δ > 0` such that for every complete
Riemannian `n`-manifold `M` with Riemannian volume `μ`, `Ric ≥ −Λ` and every `p` with
`Vol(B_1(p)) ≥ ω_n − δ`, `d_pGH((B_r(p), p), (B_r(0), 0)) < ε r`. -/
theorem exists_pghEDist_lt_of_volume_small_le (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ r₀ ∧ r ≤ 1 ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, unitBallVolume n - δ ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
          pghEDist (EBall p r) (EBall (0 : 𝔼 n) r) (EBall.center p hr) (EBall.center 0 hr) <
            ENNReal.ofReal (ε * r) := by
  by_contra hcon
  push Not at hcon
  set a : ℕ → ℝ := fun j ↦ min r₀ 1 / ((j : ℝ) + 2) with ha
  have hm0 : 0 < min r₀ 1 := lt_min hr₀ one_pos
  have ha0 : ∀ j, 0 < a j := fun j ↦ by positivity
  have ham : ∀ j, a j ≤ min r₀ 1 := fun j ↦ by
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have ha1 : ∀ j, a j ≤ 1 := fun j ↦ (ham j).trans (min_le_right _ _)
  have har : ∀ j, a j ≤ r₀ := fun j ↦ (ham j).trans (min_le_left _ _)
  have hat : Tendsto a atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h2
  choose M i1 i2 i3 i4 i5 i6 i7 i8 i9 μ hμ hRic p hvol hfar using
    fun j : ℕ ↦ hcon (a j) (ha0 j) (har j) (ha1 j) (a j) (ha0 j) (a j) (ha0 j)
  have hRic1 : ∀ j, RicciGE n (M j) (((n : ℝ) - 1) * (-1)) := fun j ↦ by
    refine ricciGE_normalize hn fun x e v ↦ le_trans ?_ (hRic j x e v)
    exact mul_le_mul_of_nonneg_right (by linarith [ha1 j]) (sq_nonneg _)
  have hpinch := tendsto_bgRatio_of_volume hn hμ (fun j ↦ (ha0 j).le) hat hat hRic hRic1
    (p := p) (fun j ↦ hvol j) ha0 hat
  obtain ⟨φ, hφ, Y, _, _, y, hYg, hconv⟩ :=
    exists_subseq_pointedGHConverges_rescaled hn hRic1 p ha0 ha1
  have hφt := hφ.tendsto_atTop
  have hpinchφ : ∀ R > 0, Tendsto (fun j ↦ bgRatio n (μ (φ j)) (p (φ j)) (R * a (φ j)))
      atTop (𝓝 1) := fun R hR ↦ (hpinch R hR).comp hφt
  have hconvc := hconv.pointedGHCloseConverges
  obtain ⟨k, e, he⟩ := exists_isometryEquiv_euclideanSpace_of_blowup (M := fun j ↦ M (φ j))
    hn (fun j ↦ hμ (φ j)) (fun j ↦ hRic1 (φ j)) (fun j ↦ ha0 (φ j)) (hat.comp hφt) hpinchφ hconvc
  have hk := eq_dim_of_blowup (M := fun j ↦ M (φ j)) hn (fun j ↦ hμ (φ j))
    (fun j ↦ hRic1 (φ j)) (fun j ↦ ha0 (φ j)) (hat.comp hφt) hpinchφ hconvc e he
  subst hk
  -- convergence of the unit balls
  have hballs := tendsto_pghEDist_eball_of_pointedGHConverges hconv
    (fun j ↦ (isGeodesicSpace_rescaled (isGeodesicSpace_pointedComponent (p (φ j)))).hasApproxSegments)
    hYg.hasApproxSegments one_pos
  have h0 : pghEDist (EBall y 1) (EBall (e y) 1) (EBall.center y one_pos)
      (EBall.center (e y) one_pos) = 0 := by
    have := pghEDist_congr (IsometryEquiv.refl (EBall y 1)) (EBall.isometryEquiv e rfl 1)
      (EBall.center y one_pos) (EBall.center y one_pos)
    exact this.trans (pghEDist_self _)
  rw [he] at h0
  have hlim : Tendsto (fun j ↦ pghEDist (EBall (toRescaled (a (φ j))
      (PointedComponent.base k (p (φ j)))) 1) (EBall (0 : 𝔼 k) 1) (EBall.center _ one_pos)
      (EBall.center _ one_pos)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hballs (fun _ ↦ bot_le)
      fun j ↦ ?_
    refine (pghEDist_triangle _ (EBall.center y one_pos) _).trans ?_
    rw [h0, add_zero]
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by
    simpa using hε))).exists
  have hf := hfar (φ j)
  rw [pghEDist_eball_manifold_rescaled (p (φ j)) (ha0 (φ j)), ENNReal.ofReal_mul hε.le,
    mul_comm (ENNReal.ofReal ε)] at hf
  have hpos : ENNReal.ofReal (a (φ j)) ≠ 0 := by simpa using ha0 (φ j)
  have h' : (ENNReal.ofReal (a (φ j)))⁻¹ * (ENNReal.ofReal (a (φ j)) * ENNReal.ofReal ε) ≤
      (ENNReal.ofReal (a (φ j)))⁻¹ * (ENNReal.ofReal (a (φ j)) * pghEDist (EBall (toRescaled
        (a (φ j)) (PointedComponent.base k (p (φ j)))) 1) (EBall (0 : 𝔼 k) 1)
        (EBall.center _ one_pos) (EBall.center _ one_pos)) := by gcongr
  simp only [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul] at h'
  have := h'
  exact absurd hj (not_lt.2 this)

/-- **Volume close to Euclidean ⇒ GH close to Euclidean at a small radius** (labelled weak
intermediate for the converse part of Theorem 16.18, p. 100; the radius depends on `ε`): the case
`r₀ = 1` of `exists_pghEDist_lt_of_volume_small_le`. -/
theorem exists_pghEDist_lt_of_volume_small (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, unitBallVolume n - δ ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
          pghEDist (EBall p r) (EBall (0 : 𝔼 n) r) (EBall.center p hr) (EBall.center 0 hr) <
            ENNReal.ofReal (ε * r) := by
  obtain ⟨r, hr, -, hr1, h⟩ := exists_pghEDist_lt_of_volume_small_le.{u} n hn hε one_pos
  exact ⟨r, hr, hr1, h⟩

end RicciGeometry
