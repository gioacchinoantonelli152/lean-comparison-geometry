module

public import RicciGeometry.Comparison.VolumeConvergenceLowerScaled
public import RicciGeometry.Comparison.VolumeConvergencePinching
public import RicciGeometry.Cone.VolumeConeT2
public import RicciGeometry.Topology.DegreeCovering

/-!
# Small scales in Corollary 16.19

Lecture notes, Corollary 16.19 (p. 100).

* `pghEDist_eball_radius_congr` — transport of `d_pGH((B_r(x), x), (B_r(0), 0))` along `r = r'`;
* **`exists_pghEDist_lt_of_volume_scaled`** — `theorem_16_18_gh_sixteenth` rescaled at
  `(z, 16 r)`: if `Ric ≥ −Λ'` with `Λ' ≤ Λ`, `r ≤ 1/16` and `|(16 r)⁻ⁿ Vol(B_{16r}(z)) − ω_n| ≤ η`,
  then `d_pGH((B_r(z), z), (B_r(0), 0)) < ε r`;
* **`exists_volume_ratio_close`** — the local volume lower bound at a fixed scale `s/4`
  (`exists_local_volume_lower_scaled` with the proved covering lemma) and Bishop–Gromov
  monotonicity give `|ρ⁻ⁿ Vol(B_ρ(z)) − ω_n| ≤ η` for every `ρ ≤ s/4`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `d_pGH((B_r(x), x), (B_r(0), 0))` depends only on the value of `r`. -/
theorem pghEDist_eball_radius_congr {M : Type u} [EMetricSpace M] {n : ℕ} (x : M) {r r' : ℝ}
    (h : r = r') (hr : 0 < r) (hr' : 0 < r') :
    pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) =
      pghEDist (EBall x r') (EBall (0 : 𝔼 n) r') (EBall.center x hr') (EBall.center 0 hr') := by
  subst h
  rfl

/-- **T2′ at scale `16 r`.** For every `n` and `ε > 0` there are `Λ > 0` and `η > 0` such that for
every complete Riemannian `n`-manifold `M` with Riemannian volume `μ` and `Ric ≥ −Λ'`, `0 ≤ Λ' ≤ Λ`,
every `z` and `0 < r ≤ 1/16` with `|(16 r)⁻ⁿ Vol(B_{16 r}(z)) − ω_n| ≤ η`,
`d_pGH((B_r(z), z), (B_r(0), 0)) < ε r`. -/
theorem exists_pghEDist_lt_of_volume_scaled (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ Λ' : ℝ, 0 ≤ Λ' → Λ' ≤ Λ → RicciGE n M (-Λ') →
        ∀ (z : M) (r : ℝ) (hr : 0 < r), r ≤ 1 / 16 →
        |(16 * r)⁻¹ ^ n * ballVolume μ z (16 * r) - unitBallVolume n| ≤ η →
        pghEDist (EBall z r) (EBall (0 : 𝔼 n) r) (EBall.center z hr) (EBall.center 0 hr) <
          ENNReal.ofReal (ε * r) := by
  obtain ⟨Λ, hΛ, η, hη, H⟩ := theorem_16_18_gh_sixteenth.{u} n (ε := ε / 16) (by positivity)
  refine ⟨Λ, hΛ, η, hη, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ Λ' hΛ'0 hΛ' hRic z r hr hr16 hvol
  set ρ : ℝ := 16 * r with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by linarith
  have : Fact (0 < ρ⁻¹) := ⟨inv_pos.2 hρ⟩
  have hRic' : RicciGE n (Rescale ρ⁻¹ M) (-Λ) := by
    have h1 := (ricciGE_rescale_iff (n := n) (c := ρ⁻¹) (-Λ')).2 hRic
    refine ricciGE_of_le h1 ?_
    rw [inv_pow, div_inv_eq_mul]
    have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    nlinarith
  have hv' : |(rescaleMeasure n ρ⁻¹ μ (eball (toRescale ρ⁻¹ z) (ENNReal.ofReal 1))).toReal -
      unitBallVolume n| ≤ η := by
    have e := rescale_ballVolume (n := n) hρ μ z 1
    rw [mul_one] at e
    show |ballVolume (rescaleMeasure n ρ⁻¹ μ) (toRescale ρ⁻¹ z) 1 - _| ≤ _
    rw [e]
    exact hvol
  have h := H (Rescale ρ⁻¹ M) (rescaleMeasure n ρ⁻¹ μ) (isRiemannianVolume_rescale hμ) hRic'
    (toRescale ρ⁻¹ z) hv'
  have key := (pghEDist_eball_toRescale n z hρ (R := 1 / 16) (by norm_num)).symm.trans_lt h
  have hrad : ρ * (1 / 16) = r := by rw [hρdef]; ring
  rw [pghEDist_eball_radius_congr z hrad (mul_pos hρ (by norm_num)) hr] at key
  have hρ0 : ENNReal.ofReal ρ ≠ 0 := by simpa using hρ
  have key2 := (ENNReal.mul_lt_mul_iff_right hρ0 ENNReal.ofReal_ne_top).2 key
  rw [← mul_assoc, ← ENNReal.ofReal_mul hρ.le, mul_inv_cancel₀ hρ.ne', ENNReal.ofReal_one,
    one_mul, ← ENNReal.ofReal_mul hρ.le] at key2
  refine key2.trans_le (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [hρdef]
  ring

/-- **Volume ratio at all small scales.** For every `m` and `η > 0` there are `R₀ > 0`,
`0 < s ≤ 1` with `s R₀ ≤ 1/4`, `δ₀ > 0` and `Λ > 0` such that for every complete Riemannian
`(m+1)`-manifold `M` with Riemannian volume `μ` and `Ric ≥ −Λ'`, `0 ≤ Λ' ≤ Λ`, and every `z` with
`d_pGH((B_{sR₀}(z), z), (B_{sR₀}(0), 0)) < s δ₀`: `|ρ⁻ⁿ Vol(B_ρ(z)) − ω_n| ≤ η` for all
`0 < ρ ≤ s/4` (`n = m + 1`). -/
theorem exists_volume_ratio_close (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀, ∃ s : ℝ, ∃ hs : 0 < s, s ≤ 1 ∧ s * R₀ ≤ 1 / 4 ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Λ : ℝ, 0 < Λ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [MeasurableSpace M]
        [BorelSpace M] (μ : Measure M), IsRiemannianVolume (m + 1) M μ →
        ∀ Λ' : ℝ, 0 ≤ Λ' → Λ' ≤ Λ → RicciGE (m + 1) M (-Λ') →
        ∀ z : M, pghEDist (EBall z (s * R₀)) (EBall (0 : 𝔼 (m + 1)) (s * R₀))
            (EBall.center z (mul_pos hs hR₀)) (EBall.center 0 (mul_pos hs hR₀)) <
          ENNReal.ofReal (s * δ₀) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 4 →
        |ρ⁻¹ ^ (m + 1) * ballVolume μ z ρ - unitBallVolume ((m + 1 : ℕ) : ℝ)| ≤ η := by
  set W : ℝ := unitBallVolume ((m + 1 : ℕ) : ℝ) with hWdef
  have hW : 0 < W := unitBallVolume_pos (Nat.cast_nonneg _)
  have hWc : unitBallVolume ((m : ℝ) + 1) = W := by rw [hWdef]; push_cast; rfl
  -- choice of the small parameter `t₀`
  let g₁ : ℝ → ℝ := fun t ↦ W * ((1 - t) * (1 - t / 6) ^ m / Real.cosh (√t) ^ m)
  let g₂ : ℝ → ℝ := fun t ↦ W * Real.cosh (√t) ^ m
  have hg₁ : Continuous g₁ := by
    refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_)
    exact (pow_pos (Real.cosh_pos _) _).ne'
  have hg₂ : Continuous g₂ := by fun_prop
  have hg₁0 : g₁ 0 = W := by simp [g₁]
  have hg₂0 : g₂ 0 = W := by simp [g₂]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), W - η < g₁ t ∧ g₂ t < W + η :=
    ((hg₁.tendsto 0).eventually (lt_mem_nhds (by rw [hg₁0]; linarith))).and
      ((hg₂.tendsto 0).eventually (gt_mem_nhds (by rw [hg₂0]; linarith)))
  obtain ⟨ε', hε', hP⟩ := Metric.eventually_nhds_iff.1 hev
  set t₀ : ℝ := min (ε' / 2) 1 with ht₀def
  have ht₀ : 0 < t₀ := lt_min (by positivity) one_pos
  have ht₀1 : t₀ ≤ 1 := min_le_right _ _
  obtain ⟨hP1, hP2⟩ := hP (y := t₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]
    exact (min_le_left _ _).trans_lt (by linarith))
  -- the local volume lower bound
  obtain ⟨R₀, hR₀, δ₀, hδ₀, Λ₀, hΛ₀, H⟩ := exists_local_volume_lower_scaled.{u} m ht₀ ht₀1
  set s : ℝ := min 1 (1 / (4 * R₀)) with hsdef
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsR : s * R₀ ≤ 1 / 4 := by
    have : s ≤ 1 / (4 * R₀) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨R₀, hR₀, s, hs, hs1, hsR, δ₀, hδ₀, min Λ₀ t₀, lt_min hΛ₀ ht₀, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ Λ' hΛ'0 hΛ' hRic z hz ρ hρ hρs
  have hΛ'0' : Λ' ≤ Λ₀ := hΛ'.trans (min_le_left _ _)
  have hΛ't : Λ' ≤ t₀ := hΛ'.trans (min_le_right _ _)
  have hn : 1 ≤ m + 1 := by omega
  set k : ℝ := -Λ' / (((m + 1 : ℕ) : ℝ) - 1) with hkdef
  have hRicM : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * k) := ricciGE_model_of_neg hn hRic
  obtain ⟨hk0, hkabs⟩ := model_curv_bounds hn hΛ'0
  have hcast : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hRicm : RicciGE (m + 1) M (m * k) := by rw [← hcast]; exact hRicM
  have hkΛ : -Λ₀ ≤ k := by linarith [(abs_le.1 hkabs).1]
  have hlow := H M μ coveringLemmaInput.{u} hμ k hkΛ hk0 hRicm z s hs hs1 hz
  rw [hWc] at hlow
  -- finiteness and the real form of the lower bound
  have hs4 : 0 < s / 4 := by positivity
  have hfin : μ (eball z (ENNReal.ofReal (s / 4))) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (measure_eball_le_volModel_of_ricciGE_of_le hn hRicM hμ z hs4.le (Or.inl hk0))
  have hlow' : (1 - t₀) * (W * (s / 4) ^ (m + 1)) ≤ ballVolume μ z (s / 4) :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlow
  -- Bishop–Gromov
  have hBG := ballVolume_div_volModel_antitone hn hk0 hRicM hμ z hρ hρs
  have hρ1 : ρ ≤ 1 := by linarith
  have hkr : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |k| * r ^ 2 ≤ t₀ := fun r hr0 hr1 ↦ by
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith [abs_nonneg k]
  have hmod : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (1 - t₀ / 6) ^ m * (W * r ^ (m + 1)) ≤ volModel (m + 1) k r ∧
        volModel (m + 1) k r ≤ Real.cosh √t₀ ^ m * (W * r ^ (m + 1)) := fun r hr0 hr1 ↦ by
    have hb := volModel_bounds_near_zero (m + 1) (κ := k) hr0 ((hkr r hr0 hr1).trans ht₀1)
    rw [volModel_zero_curv_eq hn, Nat.add_sub_cancel] at hb
    have hkr' := hkr r hr0 hr1
    constructor
    · refine le_trans ?_ hb.1
      gcongr
      linarith
    · refine hb.2.trans ?_
      gcongr
      rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hkr'
  obtain ⟨hVρl, hVρu⟩ := hmod ρ hρ.le hρ1
  obtain ⟨-, hVsu⟩ := hmod (s / 4) hs4.le (by linarith)
  have hVρ : 0 < volModel (m + 1) k ρ := volModel_pos hn hk0 hρ
  have hVs : 0 < volModel (m + 1) k (s / 4) := volModel_pos hn hk0 hs4
  have hBρ : ballVolume μ z ρ ≤ volModel (m + 1) k ρ := by
    have := ratio_le_one hn hk0 hRicM hμ z hρ
    rwa [div_le_one hVρ] at this
  have ha : 0 < ρ ^ (m + 1) := by positivity
  have hb : 0 < (s / 4) ^ (m + 1) := by positivity
  have hC : 0 < Real.cosh √t₀ ^ m := pow_pos (Real.cosh_pos _) _
  have hL : 0 ≤ (1 - t₀ / 6) ^ m := pow_nonneg (by linarith) _
  -- lower bound for `Vol(B_ρ(z))`
  have hratio : (1 - t₀) / Real.cosh √t₀ ^ m ≤
      ballVolume μ z (s / 4) / volModel (m + 1) k (s / 4) := by
    rw [div_le_div_iff₀ hC hVs]
    calc (1 - t₀) * volModel (m + 1) k (s / 4)
        ≤ (1 - t₀) * (Real.cosh √t₀ ^ m * (W * (s / 4) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hVsu (by linarith)
      _ = (1 - t₀) * (W * (s / 4) ^ (m + 1)) * Real.cosh √t₀ ^ m := by ring
      _ ≤ ballVolume μ z (s / 4) * Real.cosh √t₀ ^ m :=
          mul_le_mul_of_nonneg_right hlow' hC.le
  have hBρl : ρ ^ (m + 1) * g₁ t₀ ≤ ballVolume μ z ρ := by
    have h1 : (1 - t₀) / Real.cosh √t₀ ^ m ≤ ballVolume μ z ρ / volModel (m + 1) k ρ :=
      hratio.trans hBG
    rw [le_div_iff₀ hVρ] at h1
    have h2 : 0 ≤ (1 - t₀) / Real.cosh √t₀ ^ m := div_nonneg (by linarith) hC.le
    calc ρ ^ (m + 1) * g₁ t₀
        = (1 - t₀) / Real.cosh √t₀ ^ m * ((1 - t₀ / 6) ^ m * (W * ρ ^ (m + 1))) := by
          simp only [g₁]; ring
      _ ≤ (1 - t₀) / Real.cosh √t₀ ^ m * volModel (m + 1) k ρ :=
          mul_le_mul_of_nonneg_left hVρl h2
      _ ≤ ballVolume μ z ρ := h1
  have hBρu : ballVolume μ z ρ ≤ ρ ^ (m + 1) * g₂ t₀ := by
    refine hBρ.trans (hVρu.trans (le_of_eq ?_))
    simp only [g₂]; ring
  have e : ρ⁻¹ ^ (m + 1) * ballVolume μ z ρ = ballVolume μ z ρ / ρ ^ (m + 1) := by
    rw [inv_pow, inv_mul_eq_div]
  rw [e, abs_le]
  constructor
  · have : g₁ t₀ ≤ ballVolume μ z ρ / ρ ^ (m + 1) := by
      rw [le_div_iff₀ ha, mul_comm]; exact hBρl
    linarith
  · have : ballVolume μ z ρ / ρ ^ (m + 1) ≤ g₂ t₀ := by
      rw [div_le_iff₀ ha, mul_comm]; exact hBρu
    linarith

end RicciGeometry
