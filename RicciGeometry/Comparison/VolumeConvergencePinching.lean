module

public import RicciGeometry.Comparison.VolumeConvergenceUpper
public import RicciGeometry.Cone.AlmostCone
public import RicciGeometry.Cone.RescaleManifold

/-!
# Pinching from almost maximal volume

Supporting results for Theorem 16.18, second part (lecture notes, p. 100): if `Ric ≥ (n − 1)k` with `k ≤ 0` small and
`Vol(B_1(p)) ≥ ω_n − δ`, then the Bishop–Gromov ratio `θ_x(t) = Vol(B_t(x))/V(n, k, t)` is
`δ`-pinched (`1 − η < θ_x(t) ≤ 1`) at **every scale** `0 < t ≤ 1` and at every point `x` with
`d(x, p) < δ`. After the rescaling `g ↦ s⁻² g` (`IntermediateCurvature.Rescale s⁻¹ M`), this gives
exactly the hypotheses of the uniform almost-cone theorem `almost_metric_cone_uniform` at the
point `x`, for every `0 < s ≤ 1/16`.

Conventions: `Vol` the Riemannian volume (`IsRiemannianVolume`), `M` complete, not necessarily
connected; `V(n, k, r) = volModel n k r`; `ω_n = unitBallVolume n = V(n, 0, 1)`;
`|·|` read as `ballVolume` (`toReal`).

* `ratio_ge_of_ball_one` — `θ_x(t) ≥ Vol(B_1(p))/V(n, k, d(x, p) + 1)` for `t ≤ d(x, p) + 1`;
* `ratio_le_one` — `θ_x(t) ≤ 1` (Bishop–Gromov);
* **`exists_ratio_pinching_of_volume`** — the quantitative pinching at all scales `≤ 1` and all
  points `δ`-close to `p`;
* `rescale_ratio_curv` — `θ` is scale invariant: the ratio of `(M, s⁻² g)` at radius `t` with model
  curvature `k s²` is `θ_x(s t)`;
* **`almost_metric_cone_of_volume`** — composite: `Ric ≥ −δ`, `Vol(B_1(p)) ≥ ω_n − δ`,
  `d(x, p) < δ`, `0 < s ≤ 1/16` ⇒ `B_1(x)` in `(M, s⁻² g)` is `ε`-close to the unit ball of a
  metric cone over a space of diameter `≤ π`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature Rescale MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Scale invariance of the Bishop–Gromov ratio**: for `s > 0`, `k ≤ 0`, `t > 0`,
`Vol_{s⁻²g}(B_t(x))/V(n, k s², t) = Vol_g(B_{st}(x))/V(n, k, s t)`. -/
theorem rescale_ratio_curv (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) [Fact (0 < s⁻¹)] (μ : Measure M)
    (x : M) {k : ℝ} (hk : k ≤ 0) {t : ℝ} (ht : 0 < t) :
    ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) t / volModel n (k * s ^ 2) t =
      ballVolume μ x (s * t) / volModel n k (s * t) := by
  have hV := volModel_mul_sq n k hs t
  have hVpos : 0 < volModel n k (s * t) := volModel_pos hn hk (by positivity)
  have hsn : 0 < s ^ n := by positivity
  have hV' : volModel n (k * s ^ 2) t = volModel n k (s * t) / s ^ n := by
    rw [← hV]; field_simp
  rw [rescale_ballVolume hs, hV', inv_pow]
  field_simp

variable [CompleteSpace M]

/-- Bishop–Gromov: `θ_x(t) = Vol(B_t(x))/V(n, k, t) ≤ 1` (`n ≥ 1`, `k ≤ 0`, `t > 0`). -/
theorem ratio_le_one (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (x : M) {t : ℝ} (ht : 0 < t) :
    ballVolume μ x t / volModel n k t ≤ 1 := by
  have hV := volModel_pos hn hk ht
  rw [div_le_one hV]
  exact ENNReal.toReal_le_of_le_ofReal hV.le
    (measure_eball_le_volModel_of_ricciGE hn hRic hμ x ht (Or.inl hk))

/-- Bishop–Gromov from a unit ball at a nearby point: if `d(x, p) < ∞` and
`0 < t ≤ d(x, p) + 1`, then `θ_x(t) ≥ Vol(B_1(p))/V(n, k, d(x, p) + 1)`. -/
theorem ratio_ge_of_ball_one (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p x : M} (hfin : edist x p ≠ ⊤) {t : ℝ} (ht : 0 < t) (htD : t ≤ (edist x p).toReal + 1) :
    ballVolume μ p 1 / volModel n k ((edist x p).toReal + 1) ≤ ballVolume μ x t / volModel n k t := by
  set D := (edist x p).toReal + 1 with hD
  have hD0 : 0 < D := ht.trans_le htD
  have hsub : eball p (ENNReal.ofReal 1) ⊆ eball x (ENNReal.ofReal D) := by
    intro z hz
    rw [mem_eball'] at hz ⊢
    calc edist x z ≤ edist x p + edist p z := edist_triangle _ _ _
      _ < edist x p + ENNReal.ofReal 1 := ENNReal.add_lt_add_left hfin hz
      _ = ENNReal.ofReal D := by
          rw [hD, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin]
  have hfinD : μ (eball x (ENNReal.ofReal D)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (measure_eball_le_volModel_of_ricciGE hn hRic hμ x hD0 (Or.inl hk))
  have hpD : ballVolume μ p 1 ≤ ballVolume μ x D := ENNReal.toReal_mono hfinD (measure_mono hsub)
  exact (div_le_div_of_nonneg_right hpD (volModel_pos hn hk hD0).le).trans
    (ballVolume_div_volModel_antitone hn hk hRic hμ x ht htD)

end Single

/-- The function `δ ↦ (Ω − δ)/(cosh(√(δ(1+δ)²))^{n−1} Ω (1+δ)ⁿ)` tends to `1` at `0` (`Ω > 0`). -/
theorem exists_small_volume_threshold (n : ℕ) {Ω η : ℝ} (hΩ : 0 < Ω) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < Ω ∧
      1 - η < (Ω - δ) / (Real.cosh √(δ * (1 + δ) ^ 2) ^ (n - 1) * (Ω * (1 + δ) ^ n)) := by
  have hcont : ContinuousAt (fun δ : ℝ ↦
      (Ω - δ) / (Real.cosh √(δ * (1 + δ) ^ 2) ^ (n - 1) * (Ω * (1 + δ) ^ n))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hΩ.ne'])
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      1 - η < (Ω - δ) / (Real.cosh √(δ * (1 + δ) ^ 2) ^ (n - 1) * (Ω * (1 + δ) ^ n)) :=
    hcont.eventually (lt_mem_nhds (by simpa [hΩ.ne'] using (by linarith : 1 - η < 1)))
  have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      1 - η < (Ω - δ) / (Real.cosh √(δ * (1 + δ) ^ 2) ^ (n - 1) * (Ω * (1 + δ) ^ n)) :=
    nhdsWithin_le_nhds hev
  obtain ⟨δ, hδG, hδ⟩ := (hev'.and
    (Ioo_mem_nhdsGT (lt_min one_pos hΩ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min 1 Ω))).exists
  exact ⟨δ, hδ.1, (hδ.2.trans_le (min_le_left _ _)).le, hδ.2.trans_le (min_le_right _ _), hδG⟩

/-- **Pinching from almost maximal volume, at all scales `≤ 1` and nearby points.** For `n ≥ 1`
and `η > 0` there is `δ ∈ (0, 1]` such that for every complete Riemannian `n`-manifold `M` with
Riemannian volume `μ`, every `k ∈ [−δ, 0]` with `Ric ≥ (n − 1)k`, every `p` with
`Vol(B_1(p)) ≥ ω_n − δ`, every `x` with `d(x, p) < δ` and every `0 < t ≤ 1`:
`1 − η < Vol(B_t(x))/V(n, k, t)` (and `≤ 1`, `ratio_le_one`). -/
theorem exists_ratio_pinching_of_volume {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → ∀ k : ℝ, -δ ≤ k → k ≤ 0 →
        RicciGE n M (((n : ℝ) - 1) * k) →
        ∀ p : M, unitBallVolume n - δ ≤ ballVolume μ p 1 →
        ∀ x : M, edist x p < ENNReal.ofReal δ →
        ∀ t : ℝ, 0 < t → t ≤ 1 → 1 - η < ballVolume μ x t / volModel n k t := by
  have hΩ : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  obtain ⟨δ, hδ, hδ1, hδω, hG⟩ := exists_small_volume_threshold n hΩ hη
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ k hkδ hk0 hRic p hp x hx t ht ht1
  have hfin : edist x p ≠ ⊤ := ne_top_of_lt hx
  have hd0 : 0 ≤ (edist x p).toReal := ENNReal.toReal_nonneg
  have hdδ : (edist x p).toReal < δ := ENNReal.toReal_lt_of_lt_ofReal hx
  have h1 := ratio_ge_of_ball_one hn hk0 hRic hμ hfin ht (by linarith)
  generalize (edist x p).toReal = d at hd0 hdδ h1
  -- the model volume at radius `d + 1`
  have hVD : 0 < volModel n k (d + 1) := volModel_pos hn hk0 (by linarith)
  have hmono : volModel n k (d + 1) ≤ volModel n k (1 + δ) := by
    have := volModel_sub_nonneg n hk0 (by linarith : (0 : ℝ) ≤ d + 1) (by linarith : d + 1 ≤ 1 + δ)
    linarith
  have hL : -k * (1 + δ) ^ 2 ≤ δ * (1 + δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hcosh := volModel_le_mul_volModel_zero (n := n) hk0 (by linarith : (0 : ℝ) ≤ 1 + δ) hL
  rw [volModel_zero_curv_eq hn] at hcosh
  have hnum : 0 ≤ unitBallVolume n - δ := by linarith
  calc 1 - η < (unitBallVolume n - δ) /
        (Real.cosh √(δ * (1 + δ) ^ 2) ^ (n - 1) * (unitBallVolume n * (1 + δ) ^ n)) := hG
    _ ≤ (unitBallVolume n - δ) / volModel n k (d + 1) :=
        div_le_div_of_nonneg_left hnum hVD (hmono.trans hcosh)
    _ ≤ ballVolume μ p 1 / volModel n k (d + 1) :=
        div_le_div_of_nonneg_right hp hVD.le
    _ ≤ ballVolume μ x t / volModel n k t := h1

/-- **Almost maximal volume gives almost metric cones at all small scales near `p`** (composite of
`exists_ratio_pinching_of_volume`, the rescaling `g ↦ s⁻² g` and the uniform Theorem 18.7
`almost_metric_cone_uniform`). For `n ≥ 1` and `ε > 0` there is `δ > 0` such that for every
complete Riemannian `n`-manifold `M` with Riemannian volume `μ` and `Ric ≥ −δ`, every `p` with
`Vol(B_1(p)) ≥ ω_n − δ`, every `x` with `d(x, p) < δ` and every `0 < s ≤ 1/16`, the unit ball
`B_1(x)` of `(M, s⁻² g)` is `ε`-close (`pghEDist`, centres) to the unit ball of a metric cone
`C(Z)` at its tip, with `diam Z ≤ π`. -/
theorem almost_metric_cone_of_volume {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, unitBallVolume n - δ ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x : M, edist x p < ENNReal.ofReal δ →
        ∀ (s : ℝ) [Fact (0 < s⁻¹)], 16 * s ≤ 1 →
        ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
          pghEDist (EBall (toRescale s⁻¹ x) 1) (EBall (tip : MetricCone Z) 1)
            (EBall.center _ one_pos) (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  have hΩ : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  obtain ⟨δc, hδc, Hc⟩ := almost_metric_cone_uniform.{u} n hε (half_pos hΩ)
  obtain ⟨δp, hδp, -, Hp⟩ :=
    exists_ratio_pinching_of_volume.{u} hn (η := min δc (1 / 2)) (lt_min hδc (by norm_num))
  refine ⟨min δp δc, lt_min hδp hδc, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp x hx s _ hs16
  have hs : 0 < s := inv_pos.1 (Fact.out)
  have hδ0 : 0 ≤ min δp δc := (lt_min hδp hδc).le
  have hRic' := ricciGE_model_of_neg hn hRic
  obtain ⟨hk0, hkabs⟩ := model_curv_bounds hn hδ0
  generalize -min δp δc / ((n : ℝ) - 1) = k at hRic' hk0 hkabs
  have hθ : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 - min δc (1 / 2) < ballVolume μ x t / volModel n k t :=
    Hp M μ hμ k (by linarith [neg_abs_le k, min_le_left δp δc]) hk0 hRic' p
      (by show _ ≤ (μ (eball p (ENNReal.ofReal 1))).toReal; linarith [min_le_left δp δc]) x
      (hx.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hs1 : s ≤ 1 := by linarith
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  -- the rescaled curvature `δ' = −k s² ∈ [0, δc]`
  have hδ'0 : 0 ≤ -k * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
  have hδ'c : -k * s ^ 2 ≤ δc := by
    have : -k * s ^ 2 ≤ -k := mul_le_of_le_one_right (by linarith) hs2
    linarith [neg_abs_le k, min_le_right δp δc]
  have hRicN : RicciGE n (Rescale s⁻¹ M) (-(((n : ℝ) - 1) * (-k * s ^ 2))) := by
    have := (ricciGE_rescale_iff (c := s⁻¹) (((n : ℝ) - 1) * k)).2 hRic'
    rwa [show ((n : ℝ) - 1) * k / s⁻¹ ^ 2 = -(((n : ℝ) - 1) * (-k * s ^ 2)) by
      rw [inv_pow, div_inv_eq_mul]; ring] at this
  have hmodel : ∀ t : ℝ, volModel n (-(-k * s ^ 2)) t = volModel n (k * s ^ 2) t := fun t ↦ by
    rw [show -(-k * s ^ 2) = k * s ^ 2 by ring]
  -- `ν = ω_n/2` at `x` in the rescaled metric
  have hν : unitBallVolume n / 2 ≤
      ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) 1 := by
    have hr := rescale_ballVolume (n := n) hs μ x 1
    rw [mul_one] at hr
    rw [hr]
    have hVs : 0 < volModel n k s := volModel_pos hn hk0 hs
    have h1 := hθ s hs hs1
    have h2 : 1 / 2 * volModel n k s ≤ ballVolume μ x s := by
      rw [lt_div_iff₀ hVs] at h1
      nlinarith [min_le_right δc (1 / 2)]
    have h3 : unitBallVolume n * s ^ n ≤ volModel n k s := by
      rw [← volModel_zero_curv_eq hn]; exact volModel_zero_le hn hk0 hs.le
    have hsn : 0 < s ^ n := by positivity
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hsn]
    nlinarith
  -- the pinching at radii `8, 16` of the rescaled metric
  have hpin : ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) 8 / volModel n (-(-k * s ^ 2)) 8 -
      ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) 16 /
        volModel n (-(-k * s ^ 2)) 16 < δc := by
    rw [hmodel, hmodel, rescale_ratio_curv hn hs μ x hk0 (t := 8) (by norm_num),
      rescale_ratio_curv hn hs μ x hk0 (t := 16) (by norm_num)]
    have h8 := ratio_le_one hn hk0 hRic' hμ x (by positivity : 0 < s * 8)
    have h16 := hθ (s * 16) (by positivity) (by linarith)
    linarith [min_le_left δc (1 / 2)]
  exact Hc (-k * s ^ 2) hδ'0 hδ'c (Rescale s⁻¹ M) (rescaleMeasure n s⁻¹ μ)
    (isRiemannianVolume_rescale hμ) hRicN (toRescale s⁻¹ x) hν hpin

end RicciGeometry
