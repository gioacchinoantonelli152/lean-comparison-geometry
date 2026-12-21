module

public import RicciGeometry.Cone.VolumeConeEuclid
public import RicciGeometry.Cone.TangentCone

/-!
# Blow-up limits at points of asymptotically maximal volume ratio are Euclidean

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100).

Setting: complete Riemannian `n`-manifolds `M_i` with `Ric ≥ −(n − 1)`, points `p_i`, scales
`s_i → 0`, and Bishop–Gromov ratios `θ_i(t) = |B_t(p_i)|/V(n, −1, t)` with `θ_i(R s_i) → 1` for
every `R > 0` (the volume ratio is asymptotically maximal at all scales comparable to `s_i`). If
the rescaled pointed components `(M_i, s_i⁻¹ d, p_i)` converge weakly to a proper space `(T, o)`,
then:

* `tendsto_bgRatio_of_near` — the same holds at points `q_i` with `d(p_i, q_i) ≤ D s_i`
  (Bishop–Gromov and the inclusion `B_{t − D s}(p) ⊆ B_t(q)`);
* `isConeData_of_blowup` — `T` is a global metric cone (`IsConeData`) with respect to **every**
  point: Lemma 18.10 and (37) along the recentred, rescaled sequences (`h1810_rescaled`,
  `h37_rescaled`) and the limit cone construction (`isConeLimitData_of_pointedGHCloseConverges`,
  `isConeData_of_rescaled`);
* **`exists_isometryEquiv_euclideanSpace_of_blowup`** — hence `T ≃ᵢ ℝᵏ` for some `k`, with `o ↦ 0`
  (`exists_isometryEquiv_euclideanSpace_of_isConeData`).

The dimension `k` is not identified here (`k = n` needs a separate volume/packing argument).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Weak convergence `(A_j, r_j⁻¹ d, a_j) → (Y, y)` gives `(A_j, (R r_j)⁻¹ d, a_j) → (Y, R⁻¹ d, y)`
(sequence version of `PointedGHCloseConverges.rescale_rescaled`). -/
theorem PointedGHCloseConverges.rescale_seq {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    {Y : Type v} [MetricSpace Y] {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) {a : ∀ i, A i} {y : Y}
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) (A j))
      (fun j ↦ toRescaled (r j) (a j)) y)
    {R : ℝ} (hR : 0 < R) :
    PointedGHCloseConverges (X := fun j ↦ Rescaled (R * r j) (A j))
      (fun j ↦ toRescaled (R * r j) (a j)) (toRescaled R y) := by
  refine h.of_scale (inv_pos.2 hR) (fun j z ↦ toRescaled (r j) (ofRescaled z))
    (fun _ ↦ fun z ↦ ⟨toRescaled _ (ofRescaled z), rfl⟩) (fun j z z' ↦ ?_) (toRescaled R)
    toRescaled_surjective (fun z z' ↦ dist_toRescaled hR z z') _ (fun _ ↦ rfl)
  rw [dist_rescaled (mul_pos hR (hr j)), dist_toRescaled (hr j), mul_inv, mul_assoc]

/-- Ratio of model volumes: `(a/b)ⁿ / cosh(b)ⁿ⁻¹ ≤ V(n, −1, a)/V(n, −1, b)` for `0 < a ≤ b`. -/
theorem div_pow_div_cosh_le_volModel_div {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    (a / b) ^ n / Real.cosh b ^ (n - 1) ≤ volModel n (-1) a / volModel n (-1) b := by
  have hn0 : 0 < n := hn
  have hb : 0 < b := ha.trans_le hab
  have hA : 0 < sphereArea n := sphereArea_pos hn0
  have h1 : volModel n 0 a ≤ volModel n (-1) a := volModel_zero_le hn0 (by norm_num) ha.le
  have h2 : volModel n (-1) b ≤ Real.cosh √(b ^ 2) ^ (n - 1) * volModel n 0 b :=
    volModel_le_mul_volModel_zero (by norm_num) hb.le (by linarith)
  rw [Real.sqrt_sq hb.le] at h2
  rw [volModel_zero_curv hn0] at h1 h2
  have hVb : 0 < volModel n (-1) b := volModel_pos hn0 (by norm_num) hb
  have hc : 0 < Real.cosh b ^ (n - 1) := pow_pos (Real.cosh_pos b) _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_le_div_iff₀ hc hVb]
  calc (a / b) ^ n * volModel n (-1) b
      ≤ (a / b) ^ n * (Real.cosh b ^ (n - 1) * (sphereArea n * b ^ n / n)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = sphereArea n * a ^ n / n * Real.cosh b ^ (n - 1) := by
        rw [div_pow]; field_simp
    _ ≤ volModel n (-1) a * Real.cosh b ^ (n - 1) := mul_le_mul_of_nonneg_right h1 hc.le

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]

/-- **Transfer of the volume ratio to a nearby point**: if `d(q, p) ≤ D < t'` and `0 < t ≤ t'`,
then `θ_p(t' − D) · V(n, −1, t' − D)/V(n, −1, t') ≤ θ_q(t)`. -/
theorem bgRatio_ge_of_near (hn : 1 ≤ n) (hRic : RicciGE n M (((n : ℝ) - 1) * (-1)))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {p q : M} {D t t' : ℝ}
    (hfin : edist q p ≠ ⊤) (hD : (edist q p).toReal ≤ D) (ht : 0 < t) (htt : t ≤ t')
    (hDt : D < t') :
    bgRatio n μ p (t' - D) * (volModel n (-1) (t' - D) / volModel n (-1) t') ≤
      bgRatio n μ q t := by
  have ht' : 0 < t' := ht.trans_le htt
  have hsub : eball p (ENNReal.ofReal (t' - D)) ⊆ eball q (ENNReal.ofReal t') := by
    intro z hz
    rw [mem_eball'] at hz ⊢
    calc edist q z ≤ edist q p + edist p z := edist_triangle _ _ _
      _ < edist q p + ENNReal.ofReal (t' - D) := ENNReal.add_lt_add_left hfin hz
      _ = ENNReal.ofReal ((edist q p).toReal + (t' - D)) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith),
            ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal t' := ENNReal.ofReal_le_ofReal (by linarith)
  have hfint : μ (eball q (ENNReal.ofReal t')) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (measure_eball_le_volModel_of_ricciGE hn hRic hμ q ht' (Or.inl (by norm_num)))
  have hvol : ballVolume μ p (t' - D) ≤ ballVolume μ q t' :=
    ENNReal.toReal_mono hfint (measure_mono hsub)
  have hV : 0 < volModel n (-1) (t' - D) := volModel_pos hn (by norm_num) (by linarith)
  have hV' : 0 < volModel n (-1) t' := volModel_pos hn (by norm_num) ht'
  calc bgRatio n μ p (t' - D) * (volModel n (-1) (t' - D) / volModel n (-1) t')
      = ballVolume μ p (t' - D) / volModel n (-1) t' := by
        unfold bgRatio; field_simp
    _ ≤ ballVolume μ q t' / volModel n (-1) t' := div_le_div_of_nonneg_right hvol hV'.le
    _ = bgRatio n μ q t' := rfl
    _ ≤ bgRatio n μ q t := bgRatio_anti hn hRic hμ q ht htt

end Single

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Asymptotically maximal volume ratio passes to nearby points**: if `θ_{p_i}(R s_i) → 1` for
every `R > 0` and `d(q_i, p_i) ≤ D s_i` eventually, then `θ_{q_i}(R s_i) → 1` for every `R > 0`. -/
theorem tendsto_bgRatio_of_near (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p q : ∀ i, M i} {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0))
    (hpinch : ∀ R > 0, Tendsto (fun i ↦ bgRatio n (μ i) (p i) (R * s i)) atTop (𝓝 1)) {D : ℝ}
    (hD : ∀ᶠ i in atTop, edist (q i) (p i) ≠ ⊤ ∧ (edist (q i) (p i)).toReal ≤ D * s i) :
    ∀ R > 0, Tendsto (fun i ↦ bgRatio n (μ i) (q i) (R * s i)) atTop (𝓝 1) := by
  intro R hR
  have hD0 : 0 ≤ D := by
    obtain ⟨i, -, hi⟩ := hD.exists
    have h0 : 0 ≤ D * s i := ENNReal.toReal_nonneg.trans hi
    by_contra hneg
    have : D * s i < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (hs i)
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun i ↦
    (bgRatio_le_one hn (hRic i) (hμ i) _ (mul_pos hR (hs i))).trans_lt ha⟩
  have hε0 : 0 < 1 - a := by linarith
  obtain ⟨R', hRR', hR'D, hc⟩ : ∃ R' : ℝ, R ≤ R' ∧ D < R' ∧
      1 - (1 - a) / 2 ≤ ((R' - D) / R') ^ n := by
    refine ⟨R + D + 1 + 2 * n * D / (1 - a), ?_, ?_, ?_⟩
    · have : 0 ≤ 2 * n * D / (1 - a) := by positivity
      linarith
    · have : 0 ≤ 2 * n * D / (1 - a) := by positivity
      linarith
    · set R' := R + D + 1 + 2 * n * D / (1 - a) with hR'
      have hq : 0 ≤ 2 * n * D / (1 - a) := by positivity
      have hR'0 : 0 < R' := by linarith
      have hDR : D / R' ≤ 1 := (div_le_one hR'0).2 (by linarith)
      have hBern := one_add_mul_le_pow (a := -(D / R')) (by linarith) n
      have he : 1 + -(D / R') = (R' - D) / R' := by field_simp; ring
      rw [he] at hBern
      have hnD : (n : ℝ) * (D / R') ≤ (1 - a) / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hR'0]
        have : 2 * n * D / (1 - a) * ((1 - a) / 2) = n * D := by field_simp
        nlinarith
      linarith
  have hR'0 : 0 < R' := hR.trans_le hRR'
  have hcosh : Tendsto (fun i ↦ Real.cosh (R' * s i) ^ (n - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ R' * s i) atTop (𝓝 0) := by simpa using hs0.const_mul R'
    have h2 := ((Real.continuous_cosh.tendsto 0).comp h1).pow (n - 1)
    simpa [Real.cosh_zero] using h2
  have hg : Tendsto (fun i ↦ bgRatio n (μ i) (p i) ((R' - D) * s i) *
      (((R' - D) / R') ^ n / Real.cosh (R' * s i) ^ (n - 1))) atTop
      (𝓝 (1 * (((R' - D) / R') ^ n / 1))) :=
    (hpinch _ (by linarith)).mul (tendsto_const_nhds.div hcosh one_ne_zero)
  rw [one_mul, div_one] at hg
  filter_upwards [hg.eventually (lt_mem_nhds (show a < ((R' - D) / R') ^ n by linarith)), hD]
    with i hi hDi
  refine hi.trans_le ?_
  obtain ⟨hfin, hdi⟩ := hDi
  have hsi := hs i
  have key := bgRatio_ge_of_near hn (hRic i) (hμ i) hfin hdi (mul_pos hR hsi)
    (mul_le_mul_of_nonneg_right hRR' hsi.le) (by nlinarith : D * s i < R' * s i)
  rw [show R' * s i - D * s i = (R' - D) * s i by ring] at key
  have hratio := div_pow_div_cosh_le_volModel_div hn (a := (R' - D) * s i) (b := R' * s i)
    (mul_pos (by linarith) hsi) (by nlinarith)
  rw [show (R' - D) * s i / (R' * s i) = (R' - D) / R' by field_simp] at hratio
  exact (mul_le_mul_of_nonneg_left hratio
    (bgRatio_nonneg hn _ _ (mul_pos (by linarith) hsi))).trans key

/-- **Blow-up limits at points of asymptotically maximal volume ratio are metric cones with
respect to every point.** -/
theorem isConeData_of_blowup (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p : ∀ i, M i} {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0))
    (hpinch : ∀ R > 0, Tendsto (fun i ↦ bgRatio n (μ i) (p i) (R * s i)) atTop (𝓝 1))
    {T : Type v} [MetricSpace T] [ProperSpace T] {o : T}
    (hconv : PointedGHCloseConverges (X := fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
      (fun i ↦ toRescaled (s i) (PointedComponent.base n (p i))) o) (z : T) :
    IsConeData z := by
  have hTg : IsGeodesicSpace T := isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_rescaled (isGeodesicSpace_pointedComponent (p i))) hconv
  obtain ⟨q', hq', hqd⟩ := PointedConverges.exists_recenter hTg (hconv.pointedConverges hTg) z
  let q : ∀ i, PointedComponent n (p i) := fun i ↦ ofRescaled (q' i)
  have hqc : PointedGHCloseConverges (X := fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
      (fun i ↦ toRescaled (s i) (q i)) z := pointedGHCloseConverges_of_pointedConverges hq'
  have hnear : ∀ᶠ i in atTop, edist (pcVal (q i)) (p i) ≠ ⊤ ∧
      (edist (pcVal (q i)) (p i)).toReal ≤ (dist o z + 1) * s i := by
    filter_upwards [hqd] with i hi
    refine ⟨edist_pc_ne_top (q i) (PointedComponent.base n (p i)), ?_⟩
    rw [dist_rescaled (hs i), ofRescaled_toRescaled, dist_pc, pcVal_base] at hi
    rw [mul_comm]
    exact (inv_mul_le_iff₀ (hs i)).1 hi
  have hpq := tendsto_bgRatio_of_near hn hμ hRic (q := fun i ↦ pcVal (q i)) hs hs0 hpinch hnear
  have hn0 : 0 < n := hn
  have hν : 0 < sphereArea n / n / 2 := by
    have := sphereArea_pos hn0
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    positivity
  refine isConeData_of_rescaled hTg fun R hR ↦ ?_
  have hsR : ∀ i, 0 < R * s i := fun i ↦ mul_pos hR (hs i)
  have hsR0 : Tendsto (fun i ↦ R * s i) atTop (𝓝 0) := by simpa using hs0.const_mul R
  have hconvR := hqc.rescale_seq hs hR
  have hpinchR : Tendsto (fun i ↦ bgRatio n (μ i) (pcVal (q i)) (8 * (R * s i)) -
      bgRatio n (μ i) (pcVal (q i)) (16 * (R * s i))) atTop (𝓝 0) := by
    have h8 := hpq (8 * R) (by positivity)
    have h16 := hpq (16 * R) (by positivity)
    simpa [mul_assoc] using h8.sub h16
  have hnc : ∀ᶠ i in atTop, sphereArea n / n / 2 ≤
      ballVolume (μ i) (pcVal (q i)) (R * s i) / (R * s i) ^ n := by
    filter_upwards [(hpq R hR).eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))]
      with i hi
    have ht := hsR i
    have hV := volModel_pos hn0 (by norm_num : (-1 : ℝ) ≤ 0) ht
    have h0 : sphereArea n * (R * s i) ^ n / n ≤ volModel n (-1) (R * s i) := by
      rw [← volModel_zero_curv hn0]
      exact volModel_zero_le hn0 (by norm_num) ht.le
    have hb : volModel n (-1) (R * s i) / 2 < ballVolume (μ i) (pcVal (q i)) (R * s i) := by
      unfold bgRatio at hi
      rw [lt_div_iff₀ hV] at hi
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc sphereArea n / n / 2 * (R * s i) ^ n = sphereArea n * (R * s i) ^ n / n / 2 := by ring
      _ ≤ volModel n (-1) (R * s i) / 2 := by linarith
      _ ≤ _ := hb.le
  exact isConeLimitData_of_pointedGHCloseConverges (isGeodesicSpace_rescaled hTg) hconvR
    (h1810_rescaled (q := q) (s := fun i ↦ R * s i) hn hν hμ hRic hsR hsR0 hnc hpinchR)
    (h37_rescaled (q := q) (s := fun i ↦ R * s i) hn hν hμ hRic hsR hsR0 hnc hpinchR)

/-- **Blow-up limits at points of asymptotically maximal volume ratio are Euclidean**: under the
hypotheses of `isConeData_of_blowup`, `T ≃ᵢ ℝᵏ` for some `k`, with `o ↦ 0`. -/
theorem exists_isometryEquiv_euclideanSpace_of_blowup (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p : ∀ i, M i} {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0))
    (hpinch : ∀ R > 0, Tendsto (fun i ↦ bgRatio n (μ i) (p i) (R * s i)) atTop (𝓝 1))
    {T : Type v} [MetricSpace T] [ProperSpace T] {o : T}
    (hconv : PointedGHCloseConverges (X := fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
      (fun i ↦ toRescaled (s i) (PointedComponent.base n (p i))) o) :
    ∃ (k : ℕ) (e : T ≃ᵢ EuclideanSpace ℝ (Fin k)), e o = 0 :=
  exists_isometryEquiv_euclideanSpace_of_isConeData
    (isConeData_of_blowup hn hμ hRic hs hs0 hpinch hconv) o

end Sequence

end RicciGeometry
