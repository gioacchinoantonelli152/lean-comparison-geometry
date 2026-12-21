module

public import RicciGeometry.Cone.ConeLimitManifold
public import RicciGeometry.Cone.Rescale
public import RicciGeometry.Analysis.MeanValue
public import IntermediateCurvature.Metric.RescaleCurvature

/-!
# Rescaled manifolds in the proof of Theorem 18.6 (p. 121)

At scale `s > 0` a complete manifold with `Ric ≥ −(n − 1)` becomes, after the rescaling
`g ↦ s⁻² g` (`IntermediateCurvature.Rescale s⁻¹ M`), a manifold with
`Ric ≥ −(n − 1)s²`, Riemannian volume `s⁻ⁿ μ`, and model volumes `V(n, −s², t) = s⁻ⁿ V(n, −1, s t)`
(`volModel_mul_sq`). Its volume pinching at radii `8, 16` is the pinching of `M` at radii
`8s, 16s` for the model `V(n, −1, ·)`. Hence the uniform Lemma 18.10 and (37)
(`lemma_18_10_uniform`, `colding_37_uniform`) apply to the spaces `(PointedComponent, s⁻¹ d)`.

* `volModel_mul_sq` — `V(n, κ s², t) sⁿ = V(n, κ, s t)`;
* `bgRatio n μ x t = |B_t(x)| / V(n, −1, t)` and its Bishop–Gromov properties;
* `noncollapsed_of_bg` — uniform lower bound of `|B_s(x)|/sⁿ` for `s ≤ D` from `|B_1(p)| ≥ v`;
* `h1810_rescaled`, `h37_rescaled` — the hypotheses of `isConeLimitData_of_pointedGHCloseConverges`
  for rescaled pointed components with pinching tending to `0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Scaling of the model volume -/

theorem sn_mul_sq (κ : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) : sn (κ * s ^ 2) t = sn κ (s * t) / s := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have h' : κ * s ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    have hsq : √(-(κ * s ^ 2)) = √(-κ) * s := by
      rw [show -(κ * s ^ 2) = -κ * s ^ 2 by ring, Real.sqrt_mul (by linarith), Real.sqrt_sq hs.le]
    simp only [sn_of_neg h', sn_of_neg h, hsq]
    rw [mul_assoc, div_div]
  · simp [sn_zero_curv, hs.ne']
  · have h' : 0 < κ * s ^ 2 := by positivity
    have hsq : √(κ * s ^ 2) = √κ * s := by
      rw [Real.sqrt_mul h.le, Real.sqrt_sq hs.le]
    simp only [sn_of_pos h', sn_of_pos h, hsq]
    rw [mul_assoc, div_div]

/-- **Scaling of the model volume**: `V(n, κ s², t) sⁿ = V(n, κ, s t)` for `s > 0`. -/
theorem volModel_mul_sq (n : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    volModel n (κ * s ^ 2) t * s ^ n = volModel n κ (s * t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [volModel, sphereArea]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold volModel
  have key : ∫ x in (0 : ℝ)..t, sn κ (s * x) ^ m = s⁻¹ * ∫ x in (0 : ℝ)..s * t, sn κ x ^ m := by
    have := intervalIntegral.integral_comp_mul_left (fun u ↦ sn κ u ^ m) hs.ne' (a := 0) (b := t)
    simpa only [mul_zero, smul_eq_mul] using this
  simp only [Nat.add_sub_cancel, sn_mul_sq κ hs, div_pow, intervalIntegral.integral_div, key]
  field_simp
  ring

/-! ### Bishop–Gromov ratios with model curvature `−1` -/

/-- `θ(t) = |B_t(x)| / V(n, −1, t)`. -/
def bgRatio (n : ℕ) {M : Type u} [EMetricSpace M] [MeasurableSpace M] (μ : Measure M) (x : M)
    (t : ℝ) : ℝ :=
  ballVolume μ x t / volModel n (-1) t

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Ric ≥ −1` gives `Ric ≥ (n − 1)·(−1)` for `n ≥ 1` (for `n = 1` the Ricci curvature vanishes). -/
theorem ricciGE_normalize (hn : 1 ≤ n) (h : RicciGE n M (-1)) :
    RicciGE n M (((n : ℝ) - 1) * (-1)) := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    have := ricciGE_zero_of_dim_one (M := M)
    simpa using this
  · intro x e v
    have hle : ((n : ℝ) - 1) * (-1) ≤ -1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (h x e v)

/-- Ricci curvature of the rescaled manifold `(M, s⁻² g)`. -/
theorem ricciGE_rescale_sq {s : ℝ} [Fact (0 < s⁻¹)] (hRic : RicciGE n M (((n : ℝ) - 1) * (-1))) :
    RicciGE n (Rescale s⁻¹ M) (-(((n : ℝ) - 1) * s ^ 2)) := by
  have := (ricciGE_rescale_iff (c := s⁻¹) (((n : ℝ) - 1) * (-1))).2 hRic
  rwa [show ((n : ℝ) - 1) * (-1) / s⁻¹ ^ 2 = -(((n : ℝ) - 1) * s ^ 2) by
    rw [inv_pow, div_inv_eq_mul]; ring] at this

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem rescale_ballVolume {s : ℝ} (hs : 0 < s) [Fact (0 < s⁻¹)] (μ : Measure M) (x : M) (t : ℝ) :
    ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) t = (s⁻¹) ^ n * ballVolume μ x (s * t) := by
  have h := rescaleMeasure_eball (n := n) (c := s⁻¹) μ x (s * t)
  rw [inv_mul_cancel_left₀ hs.ne'] at h
  rw [ballVolume, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem rescale_ratio (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) [Fact (0 < s⁻¹)] (μ : Measure M) (x : M)
    {t : ℝ} (ht : 0 < t) :
    ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) t / volModel n (-(s ^ 2)) t =
      bgRatio n μ x (s * t) := by
  have hV := volModel_mul_sq n (-1) hs t
  rw [neg_one_mul] at hV
  have hVpos : 0 < volModel n (-1) (s * t) := volModel_pos hn (by norm_num) (by positivity)
  have hsn : 0 < s ^ n := by positivity
  have hV' : volModel n (-(s ^ 2)) t = volModel n (-1) (s * t) / s ^ n := by
    rw [← hV]; field_simp
  rw [rescale_ballVolume hs, hV', bgRatio, inv_pow]
  field_simp

omit [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [BorelSpace M] in
theorem bgRatio_nonneg (hn : 1 ≤ n) (μ : Measure M) (x : M) {t : ℝ} (ht : 0 < t) :
    0 ≤ bgRatio n μ x t :=
  div_nonneg ENNReal.toReal_nonneg (volModel_pos hn (by norm_num) ht).le

variable [CompleteSpace M]

theorem bgRatio_le_one (hn : 1 ≤ n) (hRic : RicciGE n M (((n : ℝ) - 1) * (-1))) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (x : M) {t : ℝ} (ht : 0 < t) : bgRatio n μ x t ≤ 1 := by
  have hV := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) ht
  rw [bgRatio, div_le_one hV]
  exact ENNReal.toReal_le_of_le_ofReal hV.le
    (measure_eball_le_volModel_of_ricciGE hn hRic hμ x ht (Or.inl (by norm_num)))

theorem bgRatio_anti (hn : 1 ≤ n) (hRic : RicciGE n M (((n : ℝ) - 1) * (-1))) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (x : M) {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    bgRatio n μ x t' ≤ bgRatio n μ x t :=
  ballVolume_div_volModel_antitone hn (by norm_num) hRic hμ x ht htt

/-- **Noncollapsing at every scale** (Bishop–Gromov): if `|B_1(p)| ≥ v` and `d(x, p) + 1 ≤ D`, then
`|B_s(x)|/sⁿ ≥ V(n, 0, 1) v / V(n, −1, D)` for `0 < s ≤ D`. -/
theorem noncollapsed_of_bg (hn : 1 ≤ n) (hRic : RicciGE n M (((n : ℝ) - 1) * (-1)))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {p x : M} {v D : ℝ}
    (hv : v ≤ ballVolume μ p 1) (hfin : edist x p ≠ ⊤) (hD : (edist x p).toReal + 1 ≤ D)
    {s : ℝ} (hs : 0 < s) (hsD : s ≤ D) :
    volModel n 0 1 * v / volModel n (-1) D ≤ ballVolume μ x s / s ^ n := by
  have hD0 : 0 < D := hs.trans_le hsD
  have hsub : eball p (ENNReal.ofReal 1) ⊆ eball x (ENNReal.ofReal D) := by
    intro z hz
    rw [mem_eball'] at hz ⊢
    calc edist x z ≤ edist x p + edist p z := edist_triangle _ _ _
      _ < edist x p + ENNReal.ofReal 1 := ENNReal.add_lt_add_left hfin hz
      _ = ENNReal.ofReal ((edist x p).toReal + 1) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hD
  have hfinD : μ (eball x (ENNReal.ofReal D)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (measure_eball_le_volModel_of_ricciGE hn hRic hμ x hD0 (Or.inl (by norm_num)))
  have hpD : ballVolume μ p 1 ≤ ballVolume μ x D := ENNReal.toReal_mono hfinD (measure_mono hsub)
  have hBG := ballVolume_div_volModel_antitone hn (by norm_num) hRic hμ x hs hsD
  have hVD := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) hD0
  have hVs := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) hs
  have hV01 := volModel_pos hn (le_refl (0 : ℝ)) one_pos
  have hsn : 0 < s ^ n := by positivity
  have h0s : volModel n 0 1 * s ^ n ≤ volModel n (-1) s := by
    have := volModel_mul_sq n 0 hs 1
    rw [zero_mul, mul_one] at this
    rw [this]
    exact volModel_zero_le hn (by norm_num) hs.le
  have hr : v / volModel n (-1) D ≤ ballVolume μ x s / volModel n (-1) s :=
    (div_le_div_of_nonneg_right (hv.trans hpD) hVD.le).trans hBG
  have hrs0 : 0 ≤ ballVolume μ x s / volModel n (-1) s :=
    div_nonneg ENNReal.toReal_nonneg hVs.le
  have hRHS : ballVolume μ x s / s ^ n =
      (volModel n (-1) s / s ^ n) * (ballVolume μ x s / volModel n (-1) s) := by
    field_simp
  rcases le_or_gt v 0 with hv0 | hv0
  · have : volModel n 0 1 * v / volModel n (-1) D ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hV01.le hv0) hVD.le
    exact this.trans (div_nonneg ENNReal.toReal_nonneg hsn.le)
  rw [hRHS, mul_div_assoc]
  exact mul_le_mul ((le_div_iff₀ hsn).2 h0s) hr (div_nonneg hv0.le hVD.le)
    (div_nonneg hVs.le hsn.le)

end Single

/-! ### Distances in rescaled pointed components -/

section Dist

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]

/-- The point of `(M, s⁻² g)` underlying a point of `(PointedComponent n p, s⁻¹ d)`. -/
def rsVal {p : M} {s : ℝ} (a : Rescaled s (PointedComponent n p)) : Rescale s⁻¹ M :=
  toRescale s⁻¹ (pcVal (ofRescaled a))

theorem dist_rsVal {p : M} {s : ℝ} (hs : 0 < s) [Fact (0 < s⁻¹)]
    (a b : Rescaled s (PointedComponent n p)) : dist a b = (edist (rsVal a) (rsVal b)).toReal := by
  rw [dist_rescaled hs, dist_pc, rsVal, rsVal, edist_toRescale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.2 hs).le]

theorem edist_rsVal_ne_top {p : M} {s : ℝ} [Fact (0 < s⁻¹)]
    (a b : Rescaled s (PointedComponent n p)) : edist (rsVal a) (rsVal b) ≠ ⊤ := by
  rw [rsVal, rsVal, edist_toRescale]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_pc_ne_top _ _)

theorem mem_annulus_of_toReal {N : Type u} [EMetricSpace N] {P z : N} (hne : edist P z ≠ ⊤)
    {ε : ℝ} (h1 : ε < (edist P z).toReal) (h2 : (edist P z).toReal < 1) : z ∈ annulus P ε 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [mem_eball']
    exact (ENNReal.lt_ofReal_iff_toReal_lt hne).2 h2
  · rw [mem_eball'] at h
    have := (ENNReal.lt_ofReal_iff_toReal_lt hne).1 h
    linarith

end Dist

/-! ### Lemma 18.10 and (37) along rescaled sequences -/

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {μ : ∀ i, Measure (M i)} {p : ∀ i, M i} {q : ∀ i, PointedComponent n (p i)} {s : ℕ → ℝ}
  {ν : ℝ}

/-- **Lemma 18.10 along rescaled pointed components** (uniform version). -/
theorem h1810_rescaled (hn : 1 ≤ n) (hν : 0 < ν) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) (hs : ∀ i, 0 < s i)
    (hs0 : Tendsto s atTop (𝓝 0))
    (hnc : ∀ᶠ i in atTop, ν ≤ ballVolume (μ i) (pcVal (q i)) (s i) / s i ^ n)
    (hpinch : Tendsto (fun i ↦ bgRatio n (μ i) (pcVal (q i)) (8 * s i) -
      bgRatio n (μ i) (pcVal (q i)) (16 * s i)) atTop (𝓝 0)) :
    ∀ τ > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ i in atTop, ∀ a b c : Rescaled (s i) (PointedComponent n (p i)),
      ε < dist (toRescaled (s i) (q i)) a → dist (toRescaled (s i) (q i)) a < 1 →
      ε < dist (toRescaled (s i) (q i)) b → dist (toRescaled (s i) (q i)) b < 1 →
      ε < dist (toRescaled (s i) (q i)) c → dist (toRescaled (s i) (q i)) c < 1 →
      |dist (toRescaled (s i) (q i)) c - (dist (toRescaled (s i) (q i)) a + dist a c)| < η →
      |cosAngle (toRescaled (s i) (q i)) b a - cosAngle (toRescaled (s i) (q i)) b c| ≤ τ := by
  intro τ hτ ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := lemma_18_10_uniform.{u} n hν hε hτ
  refine ⟨δ₀, hδ₀, ?_⟩
  have hs2 : ∀ᶠ i in atTop, s i ^ 2 ≤ δ₀ := by
    have : Tendsto (fun i ↦ s i ^ 2) atTop (𝓝 0) := by simpa using hs0.pow 2
    exact this.eventually (ge_mem_nhds hδ₀)
  filter_upwards [hnc, hs2, hpinch.eventually (gt_mem_nhds hδ₀)] with i hνi hs2i hpi a b c ha1 ha2
    hb1 hb2 hc1 hc2 hal
  have : Fact (0 < (s i)⁻¹) := ⟨inv_pos.2 (hs i)⟩
  have hd := dist_rsVal (n := n) (p := p i) (hs i)
  set P : Rescale (s i)⁻¹ (M i) := toRescale (s i)⁻¹ (pcVal (q i)) with hP
  have hPq : rsVal (toRescaled (s i) (q i)) = P := rfl
  have hpin : ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 8 / volModel n (-(s i ^ 2)) 8 -
      ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 16 / volModel n (-(s i ^ 2)) 16 < δ₀ := by
    rw [hP, rescale_ratio hn (hs i) _ _ (by norm_num), rescale_ratio hn (hs i) _ _ (by norm_num),
      mul_comm (s i) 8, mul_comm (s i) 16]
    exact hpi
  have hvol : ν ≤ ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 1 := by
    rw [hP, rescale_ballVolume (hs i), mul_one, inv_pow, ← div_eq_inv_mul]
    exact hνi
  have hmem : ∀ z : Rescaled (s i) (PointedComponent n (p i)),
      ε < dist (toRescaled (s i) (q i)) z → dist (toRescaled (s i) (q i)) z < 1 →
      rsVal z ∈ annulus P ε 1 := fun z h1 h2 ↦ by
    rw [hd, hPq] at h1 h2
    exact mem_annulus_of_toReal (hPq ▸ edist_rsVal_ne_top _ z) h1 h2
  rw [hd, hd, hd, hPq] at hal
  have key := H δ₀ hδ₀ le_rfl (s i ^ 2) (sq_nonneg _) hs2i (Rescale (s i)⁻¹ (M i))
    (rescaleMeasure n (s i)⁻¹ (μ i)) (isRiemannianVolume_rescale (hμ i))
    (ricciGE_rescale_sq (hRic i)) P hpin hvol (rsVal b) (hmem b hb1 hb2) (rsVal a)
    (hmem a ha1 ha2) (rsVal c) (hmem c hc1 hc2) hal
  unfold cosAngle
  simp only [hd, hPq]
  rw [cosAngle_eq_neg, cosAngle_eq_neg, neg_sub_neg, abs_sub_comm]
  rw [edist_comm (rsVal b) P, edist_comm (rsVal a) P, edist_comm (rsVal c) P] at key
  exact key

/-- **(37) along rescaled pointed components** (uniform version). -/
theorem h37_rescaled (hn : 1 ≤ n) (hν : 0 < ν) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) (hs : ∀ i, 0 < s i)
    (hs0 : Tendsto s atTop (𝓝 0))
    (hnc : ∀ᶠ i in atTop, ν ≤ ballVolume (μ i) (pcVal (q i)) (s i) / s i ^ n)
    (hpinch : Tendsto (fun i ↦ bgRatio n (μ i) (pcVal (q i)) (8 * s i) -
      bgRatio n (μ i) (pcVal (q i)) (16 * s i)) atTop (𝓝 0)) :
    ∀ τ > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ a : Rescaled (s i) (PointedComponent n (p i)),
      ε < dist (toRescaled (s i) (q i)) a → dist (toRescaled (s i) (q i)) a < 1 →
      ∃ w : Rescaled (s i) (PointedComponent n (p i)),
        |dist (toRescaled (s i) (q i)) a + dist a w - dist (toRescaled (s i) (q i)) w| +
          |dist a w - (1 - dist (toRescaled (s i) (q i)) a)| < τ := by
  intro τ hτ ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := colding_37_uniform.{u} n hν hε (lt_min hτ one_pos)
  have hs2 : ∀ᶠ i in atTop, s i ^ 2 ≤ δ₀ := by
    have : Tendsto (fun i ↦ s i ^ 2) atTop (𝓝 0) := by simpa using hs0.pow 2
    exact this.eventually (ge_mem_nhds hδ₀)
  filter_upwards [hnc, hs2, hpinch.eventually (gt_mem_nhds hδ₀)] with i hνi hs2i hpi a ha1 ha2
  have : Fact (0 < (s i)⁻¹) := ⟨inv_pos.2 (hs i)⟩
  have hd := dist_rsVal (n := n) (p := p i) (hs i)
  set P : Rescale (s i)⁻¹ (M i) := toRescale (s i)⁻¹ (pcVal (q i)) with hP
  have hPq : rsVal (toRescaled (s i) (q i)) = P := rfl
  have hpin : ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 8 / volModel n (-(s i ^ 2)) 8 -
      ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 16 / volModel n (-(s i ^ 2)) 16 < δ₀ := by
    rw [hP, rescale_ratio hn (hs i) _ _ (by norm_num), rescale_ratio hn (hs i) _ _ (by norm_num),
      mul_comm (s i) 8, mul_comm (s i) 16]
    exact hpi
  have hvol : ν ≤ ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 1 := by
    rw [hP, rescale_ballVolume (hs i), mul_one, inv_pow, ← div_eq_inv_mul]
    exact hνi
  have hPa : edist P (rsVal a) ≠ ⊤ := hPq ▸ edist_rsVal_ne_top _ a
  rw [hd, hPq] at ha1 ha2
  obtain ⟨y, hy⟩ := H δ₀ hδ₀ le_rfl (s i ^ 2) (sq_nonneg _) hs2i (Rescale (s i)⁻¹ (M i))
    (rescaleMeasure n (s i)⁻¹ (μ i)) (isRiemannianVolume_rescale (hμ i))
    (ricciGE_rescale_sq (hRic i)) P hpin hvol (rsVal a) (mem_annulus_of_toReal hPa ha1 ha2)
  by_cases hPy : edist P y = ⊤
  · exfalso
    have hay : edist (rsVal a) y = ⊤ := by
      by_contra hne
      exact (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hPa, hne⟩)
        (edist_triangle P (rsVal a) y)) hPy
    rw [hPy, hay, ENNReal.toReal_top] at hy
    have h0 : 0 ≤ (edist P (rsVal a)).toReal := ENNReal.toReal_nonneg
    rw [add_zero, sub_zero, abs_of_nonneg h0, zero_sub, abs_neg, abs_of_pos (by linarith)] at hy
    linarith [min_le_right τ 1]
  -- `y` lies in the component of `p i`
  have hqy : edist (pcVal (q i)) (ofRescale y) ≠ ⊤ := by
    intro h
    apply hPy
    rw [hP, edist_rescale, ofRescale_toRescale, h, ENNReal.mul_top (ofReal_ne_zero)]
  have hpq : edist (p i) (pcVal (q i)) ≠ ⊤ := edist_pc_ne_top (PointedComponent.base n (p i)) (q i)
  have hpy : edist (p i) (ofRescale y) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hpq, hqy⟩) (edist_triangle _ _ _)
  refine ⟨toRescaled (s i) (toPC (n := n) hpy), ?_⟩
  have hyw : rsVal (toRescaled (s i) (toPC (n := n) hpy)) = y := rfl
  rw [hd, hd, hd, hPq, hyw]
  exact hy.trans_le (min_le_left _ _)

end Sequence

end RicciGeometry
