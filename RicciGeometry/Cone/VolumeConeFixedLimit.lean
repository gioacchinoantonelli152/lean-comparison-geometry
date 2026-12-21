module

public import RicciGeometry.Cone.TangentCone

/-!
# Lemma 18.10 and (37) along rescaled components with curvature `κ_i → 0`

Supporting infrastructure for the converse part of Theorem 16.18 at the fixed radius `1/16`
(p. 100). The bridges `h1810_rescaled`,
`h37_rescaled` (`RescaleManifold.lean`) need scales `s_i → 0` because their curvature bound is
`Ric ≥ −(n − 1)`. Here the curvature bound is `Ric ≥ (n − 1)κ_i` with `κ_i ≤ 0`, `κ_i → 0`, and the
scales `0 < s_i ≤ 1` are arbitrary (e.g. constant); the pinching is measured with the model `κ_i`.

* `ricciGE_rescale_curv`, `rescale_ratio_curv'` — curvature and volume ratios of `(M, s⁻² g)`;
* `h1810_rescaled_curv`, `h37_rescaled_curv` — the hypotheses of
  `isConeLimitData_of_pointedGHCloseConverges` along such sequences.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Ricci curvature of `(M, s⁻² g)` from `Ric ≥ (n − 1)κ`. -/
theorem ricciGE_rescale_curv {s κ : ℝ} [Fact (0 < s⁻¹)]
    (hRic : RicciGE n M (((n : ℝ) - 1) * κ)) :
    RicciGE n (Rescale s⁻¹ M) (-(((n : ℝ) - 1) * (-κ * s ^ 2))) := by
  have := (ricciGE_rescale_iff (c := s⁻¹) (((n : ℝ) - 1) * κ)).2 hRic
  rwa [show ((n : ℝ) - 1) * κ / s⁻¹ ^ 2 = -(((n : ℝ) - 1) * (-κ * s ^ 2)) by
    rw [inv_pow, div_inv_eq_mul]; ring] at this

variable [MeasurableSpace M] [BorelSpace M]

/-- Volume ratios of `(M, s⁻² g)` with the model `κ s²`. -/
theorem rescale_ratio_curv' (hn : 1 ≤ n) {s κ : ℝ} (hs : 0 < s) [Fact (0 < s⁻¹)] (hκ : κ ≤ 0)
    (μ : Measure M) (x : M) {t : ℝ} (ht : 0 < t) :
    ballVolume (rescaleMeasure n s⁻¹ μ) (toRescale s⁻¹ x) t / volModel n (-(-κ * s ^ 2)) t =
      ballVolume μ x (s * t) / volModel n κ (s * t) := by
  have hV := volModel_mul_sq n κ hs t
  have hVpos : 0 < volModel n κ (s * t) := volModel_pos hn hκ (by positivity)
  have hsn : 0 < s ^ n := by positivity
  have hV' : volModel n (-(-κ * s ^ 2)) t = volModel n κ (s * t) / s ^ n := by
    rw [show -(-κ * s ^ 2) = κ * s ^ 2 by ring, ← hV]; field_simp
  rw [rescale_ballVolume hs, hV', inv_pow]
  field_simp

end Single

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {μ : ∀ i, Measure (M i)} {p : ∀ i, M i} {q : ∀ i, PointedComponent n (p i)} {s κ : ℕ → ℝ}
  {ν : ℝ}

omit [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] in
/-- `0 ≤ −κ_i s_i² ≤ δ₀` eventually. -/
theorem eventually_curv_small (hκ0 : ∀ i, κ i ≤ 0) (hκ : Tendsto κ atTop (𝓝 0))
    (hs1 : ∀ i, s i ≤ 1) (hs : ∀ i, 0 < s i) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ i in atTop, -κ i * s i ^ 2 ≤ δ₀ := by
  filter_upwards [hκ.eventually (Ioi_mem_nhds (show -δ₀ < 0 by linarith))] with i hi
  have hs2 : s i ^ 2 ≤ 1 := pow_le_one₀ (hs i).le (hs1 i)
  have : -κ i * s i ^ 2 ≤ -κ i := by
    have := hκ0 i
    nlinarith [sq_nonneg (s i)]
  have hi' : -δ₀ < κ i := hi
  linarith

/-- **Lemma 18.10 along rescaled pointed components, curvature `κ_i → 0`.** -/
theorem h1810_rescaled_curv (hn : 1 ≤ n) (hν : 0 < ν) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hκ0 : ∀ i, κ i ≤ 0) (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * κ i)) (hs : ∀ i, 0 < s i)
    (hs1 : ∀ i, s i ≤ 1)
    (hnc : ∀ᶠ i in atTop, ν ≤ ballVolume (μ i) (pcVal (q i)) (s i) / s i ^ n)
    (hpinch : Tendsto (fun i ↦ ballVolume (μ i) (pcVal (q i)) (8 * s i) / volModel n (κ i) (8 * s i) -
      ballVolume (μ i) (pcVal (q i)) (16 * s i) / volModel n (κ i) (16 * s i)) atTop (𝓝 0)) :
    ∀ τ > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ i in atTop, ∀ a b c : Rescaled (s i) (PointedComponent n (p i)),
      ε < dist (toRescaled (s i) (q i)) a → dist (toRescaled (s i) (q i)) a < 1 →
      ε < dist (toRescaled (s i) (q i)) b → dist (toRescaled (s i) (q i)) b < 1 →
      ε < dist (toRescaled (s i) (q i)) c → dist (toRescaled (s i) (q i)) c < 1 →
      |dist (toRescaled (s i) (q i)) c - (dist (toRescaled (s i) (q i)) a + dist a c)| < η →
      |cosAngle (toRescaled (s i) (q i)) b a - cosAngle (toRescaled (s i) (q i)) b c| ≤ τ := by
  intro τ hτ ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := lemma_18_10_uniform.{u} n hν hε hτ
  refine ⟨δ₀, hδ₀, ?_⟩
  filter_upwards [hnc, eventually_curv_small hκ0 hκ hs1 hs hδ₀,
    hpinch.eventually (gt_mem_nhds hδ₀)] with i hνi hs2i hpi a b c ha1 ha2 hb1 hb2 hc1 hc2 hal
  have : Fact (0 < (s i)⁻¹) := ⟨inv_pos.2 (hs i)⟩
  have hd := dist_rsVal (n := n) (p := p i) (hs i)
  set P : Rescale (s i)⁻¹ (M i) := toRescale (s i)⁻¹ (pcVal (q i)) with hP
  have hPq : rsVal (toRescaled (s i) (q i)) = P := rfl
  have hδ'0 : 0 ≤ -κ i * s i ^ 2 := mul_nonneg (by linarith [hκ0 i]) (sq_nonneg _)
  have hpin : ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 8 /
        volModel n (-(-κ i * s i ^ 2)) 8 -
      ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 16 /
        volModel n (-(-κ i * s i ^ 2)) 16 < δ₀ := by
    rw [hP, rescale_ratio_curv' hn (hs i) (hκ0 i) _ _ (by norm_num),
      rescale_ratio_curv' hn (hs i) (hκ0 i) _ _ (by norm_num), mul_comm (s i) 8,
      mul_comm (s i) 16]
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
  have key := H δ₀ hδ₀ le_rfl (-κ i * s i ^ 2) hδ'0 hs2i (Rescale (s i)⁻¹ (M i))
    (rescaleMeasure n (s i)⁻¹ (μ i)) (isRiemannianVolume_rescale (hμ i))
    (ricciGE_rescale_curv (hRic i)) P hpin hvol (rsVal b) (hmem b hb1 hb2) (rsVal a)
    (hmem a ha1 ha2) (rsVal c) (hmem c hc1 hc2) hal
  unfold cosAngle
  simp only [hd, hPq]
  rw [cosAngle_eq_neg, cosAngle_eq_neg, neg_sub_neg, abs_sub_comm]
  rw [edist_comm (rsVal b) P, edist_comm (rsVal a) P, edist_comm (rsVal c) P] at key
  exact key

/-- **(37) along rescaled pointed components, curvature `κ_i → 0`.** -/
theorem h37_rescaled_curv (hn : 1 ≤ n) (hν : 0 < ν) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hκ0 : ∀ i, κ i ≤ 0) (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * κ i)) (hs : ∀ i, 0 < s i)
    (hs1 : ∀ i, s i ≤ 1)
    (hnc : ∀ᶠ i in atTop, ν ≤ ballVolume (μ i) (pcVal (q i)) (s i) / s i ^ n)
    (hpinch : Tendsto (fun i ↦ ballVolume (μ i) (pcVal (q i)) (8 * s i) / volModel n (κ i) (8 * s i) -
      ballVolume (μ i) (pcVal (q i)) (16 * s i) / volModel n (κ i) (16 * s i)) atTop (𝓝 0)) :
    ∀ τ > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ a : Rescaled (s i) (PointedComponent n (p i)),
      ε < dist (toRescaled (s i) (q i)) a → dist (toRescaled (s i) (q i)) a < 1 →
      ∃ w : Rescaled (s i) (PointedComponent n (p i)),
        |dist (toRescaled (s i) (q i)) a + dist a w - dist (toRescaled (s i) (q i)) w| +
          |dist a w - (1 - dist (toRescaled (s i) (q i)) a)| < τ := by
  intro τ hτ ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := colding_37_uniform.{u} n hν hε (lt_min hτ one_pos)
  filter_upwards [hnc, eventually_curv_small hκ0 hκ hs1 hs hδ₀,
    hpinch.eventually (gt_mem_nhds hδ₀)] with i hνi hs2i hpi a ha1 ha2
  have : Fact (0 < (s i)⁻¹) := ⟨inv_pos.2 (hs i)⟩
  have hd := dist_rsVal (n := n) (p := p i) (hs i)
  set P : Rescale (s i)⁻¹ (M i) := toRescale (s i)⁻¹ (pcVal (q i)) with hP
  have hPq : rsVal (toRescaled (s i) (q i)) = P := rfl
  have hδ'0 : 0 ≤ -κ i * s i ^ 2 := mul_nonneg (by linarith [hκ0 i]) (sq_nonneg _)
  have hpin : ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 8 /
        volModel n (-(-κ i * s i ^ 2)) 8 -
      ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 16 /
        volModel n (-(-κ i * s i ^ 2)) 16 < δ₀ := by
    rw [hP, rescale_ratio_curv' hn (hs i) (hκ0 i) _ _ (by norm_num),
      rescale_ratio_curv' hn (hs i) (hκ0 i) _ _ (by norm_num), mul_comm (s i) 8,
      mul_comm (s i) 16]
    exact hpi
  have hvol : ν ≤ ballVolume (rescaleMeasure n (s i)⁻¹ (μ i)) P 1 := by
    rw [hP, rescale_ballVolume (hs i), mul_one, inv_pow, ← div_eq_inv_mul]
    exact hνi
  have hPa : edist P (rsVal a) ≠ ⊤ := hPq ▸ edist_rsVal_ne_top _ a
  rw [hd, hPq] at ha1 ha2
  obtain ⟨y, hy⟩ := H δ₀ hδ₀ le_rfl (-κ i * s i ^ 2) hδ'0 hs2i (Rescale (s i)⁻¹ (M i))
    (rescaleMeasure n (s i)⁻¹ (μ i)) (isRiemannianVolume_rescale (hμ i))
    (ricciGE_rescale_curv (hRic i)) P hpin hvol (rsVal a) (mem_annulus_of_toReal hPa ha1 ha2)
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
