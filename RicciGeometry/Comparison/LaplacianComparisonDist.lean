module

public import RicciGeometry.Comparison.LaplacianComparisonRay
public import IntermediateCurvature.Analysis.LaplacianComparisonDist
public import IntermediateCurvature.Analysis.LipMeasurable
public import IntermediateCurvature.Geometry.BishopGromov2

/-!
# Laplacian comparison, distributional form (Theorem 7.5(B))

Lecture notes, Theorem 7.5(B) (p. 40; proof p. 44), with the corrections ruled by the author on
2026-11-25 (`n ≥ 2`, `M` connected, integrability of
`(sn_k′ / sn_k)(r) φ` part of the conclusion).

Setting: `M` modelled on `𝔼 (m + 1)` (`n = m + 1`, `m > 0`), complete, connected, `μ` the
Riemannian volume, `Ric ≥ (n − 1) k` written `RicciGE (m + 1) M (m * k)`, `k : ℝ` arbitrary,
`r = distFn p = d(p, ·)`, `sn_k = sn k`, `sn_k′ = cs k`.

* `integrable_cs_div_sn_distFn_mul`: `(sn_k′ / sn_k)(r) φ ∈ L¹(μ)` for `φ` continuous with
  compact support;
* `laplacianComparison_distrib` (**Theorem 7.5(B)**): for every Lipschitz `φ ≥ 0` with compact
  support, `(sn_k′ / sn_k)(r) φ` is integrable and
  `-∫ ⟨∇r, ∇φ⟩ dμ ≤ (n − 1) ∫ (sn_k′ / sn_k)(r) φ dμ`.

The value of the integrand on `{r = 0}` and on `{sn_k(r) = 0}` (Lean's `x / 0 = 0`) is irrelevant:
these sets are `μ`-null (the proof only sees the rays of polar coordinates strictly before the cut
time, where `0 < r < T_k`).

Proof: polar coordinates at `p` (`lintegral_eball_eq_polar`, `neg_integral_le_integral_of_rays`
of `intermediate_curvature`); on each ray the polar density `J` satisfies `J′ = J H` with the sharp
bound `H ≤ m cs_k / sn_k` (`polarDensity_ray_sharp`), `J ≤ sn_k^m`, and `J(0) = 0` because
`n ≥ 2`, so the one-sided integration by parts `neg_integral_le_integral_of_ray` applies on the
whole ray, the pole included.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

omit [CompleteSpace M] in
lemma measurable_cs_div_sn_distFn_mul (k : ℝ) (p : M) {φ : M → ℝ} (hφ : Continuous φ) :
    Measurable (fun y ↦ cs k (distFn p y) / sn k (distFn p y) * φ y) :=
  ((((continuous_cs k).comp (continuous_distFn p)).measurable).div
    (((continuous_sn k).comp (continuous_distFn p)).measurable)).mul hφ.measurable

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
lemma polarDensity_zero (hm : 0 < m) (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)))
    (θ : 𝔼 (m + 1)) : polarDensity p L θ 0 = 0 := by
  simp [polarDensity, zero_pow hm.ne']

/-- **Integrability of the comparison term.** Under `Ric ≥ m k`, `n = m + 1 ≥ 2`, for `φ`
continuous with compact support, `(cs_k / sn_k)(r) φ` is `μ`-integrable. -/
theorem integrable_cs_div_sn_distFn_mul (hm : 0 < m) {k : ℝ} (hRic : RicciGE (m + 1) M (m * k))
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {φ : M → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun y ↦ cs k (distFn p y) / sn k (distFn p y) * φ y) μ := by
  set g : M → ℝ := fun y ↦ cs k (distFn p y) / sn k (distFn p y) * φ y with hgdef
  have hgm : Measurable g := measurable_cs_div_sn_distFn_mul k p hφ
  obtain ⟨R₀, hR₀⟩ := exists_tsupport_subset_eball p hφc
  set R := max R₀ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : tsupport φ ⊆ eball p (ENNReal.ofReal R) :=
    hR₀.trans (eball_subset_eball (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨Φ, hΦ⟩ := hφ.bounded_above_of_compact_support hφc
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ p)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (((continuous_cs k).mul ((continuous_sn k).pow (m - 1))).continuousOn)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR0⟩)
  refine ⟨hgm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hsupp : (fun y ↦ ‖g y‖ₑ).support ⊆ eball p (ENNReal.ofReal R) := by
    intro y hy
    by_contra hy'
    apply hy
    have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hR h)
    simp [hgdef, this]
  rw [← setLIntegral_eq_of_support_subset hsupp,
    lintegral_eball_eq_polar (Nat.add_one_pos m) hμ hL hgm.enorm R]
  have hpt : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ∀ t ∈ Ioo 0 (truncCutTime p (L θ) R),
      ‖g (expMap (E := 𝔼 (m + 1)) p (t • L θ))‖ₑ * ENNReal.ofReal (polarDensity p L θ t) ≤
        ENNReal.ofReal (B * Φ) := by
    intro θ t ht
    have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
    have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
    have hd : distFn p (expMap (E := 𝔼 (m + 1)) p (t • L θ)) = t :=
      distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
    obtain ⟨hsn, -, hJle⟩ := polarDensity_comparison hm hRic hL hθ R
    have hs := hsn t ht
    have hJ := hJle t ht
    have hJ0 : 0 ≤ polarDensity p L θ t := polarDensity_nonneg' p L θ ht.1.le
    have htR : t ≤ R := ht.2.le.trans (truncCutTime_le p _ hR0)
    have hBt := hB t ⟨ht.1.le, htR⟩
    rw [Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs] at hBt
    set y := expMap (E := 𝔼 (m + 1)) p (t • L θ) with hy
    have hφy : |φ y| ≤ Φ := hΦ y
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hgdef]
    rw [hd, abs_mul, abs_div, abs_of_pos hs]
    have hpow : sn k t ^ m = sn k t ^ (m - 1) * sn k t := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc |cs k t| / sn k t * |φ y| * polarDensity p L θ t
        ≤ |cs k t| / sn k t * Φ * sn k t ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφy (by positivity)) hJ hJ0 (by positivity)
      _ = |cs k t| * sn k t ^ (m - 1) * Φ := by
          rw [hpow]; field_simp
      _ ≤ B * Φ := mul_le_mul_of_nonneg_right hBt hΦ0
  calc ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        ‖g (expMap (E := 𝔼 (m + 1)) p (t • L θ))‖ₑ * ENNReal.ofReal (polarDensity p L θ t))
          ∂(volume : Measure (𝔼 (m + 1))).toSphere
      ≤ ∫⁻ _θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ _t in Ioo 0 R, ENNReal.ofReal (B * Φ))
          ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        refine lintegral_mono fun θ ↦ ?_
        calc ∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
              ‖g (expMap (E := 𝔼 (m + 1)) p (t • L θ))‖ₑ * ENNReal.ofReal (polarDensity p L θ t)
            ≤ ∫⁻ _t in Ioo 0 (truncCutTime p (L θ) R), ENNReal.ofReal (B * Φ) :=
              setLIntegral_mono' measurableSet_Ioo (hpt θ)
          _ ≤ ∫⁻ _t in Ioo 0 R, ENNReal.ofReal (B * Φ) :=
              lintegral_mono_set (Ioo_subset_Ioo_right (truncCutTime_le p _ hR0))
    _ < ⊤ := by
        rw [lintegral_const, setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (measure_lt_top _ _)

/-- **Theorem 7.5(B) (Laplacian comparison, distributional form)**, corrected as ruled on
2026-11-25 (`n ≥ 2`, `M` connected, integrability in the conclusion). Let `(Mⁿ, g)`,
`n = m + 1 ≥ 2`, be a complete connected Riemannian manifold with `Ric ≥ (n − 1) k`, `k ∈ ℝ`,
`μ` its Riemannian volume, `p ∈ M`, `r = d(p, ·)`. For every Lipschitz `φ ≥ 0` with compact
support, `(sn_k′(r) / sn_k(r)) φ` is `μ`-integrable and
`-∫_M ⟨∇r, ∇φ⟩ dμ ≤ (n − 1) ∫_M (sn_k′(r) / sn_k(r)) φ dμ`. -/
theorem laplacianComparison_distrib (hm : 0 < m) {k : ℝ} (hRic : RicciGE (m + 1) M (m * k))
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {φ : M → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y) :
    Integrable (fun y ↦ cs k (distFn p y) / sn k (distFn p y) * φ y) μ ∧
      -∫ y, ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) y, rgrad (E := 𝔼 (m + 1)) φ y⟫ ∂μ ≤
        m * ∫ y, cs k (distFn p y) / sn k (distFn p y) * φ y ∂μ := by
  have hn0 : 0 < m + 1 := Nat.add_one_pos m
  have hint0 := integrable_cs_div_sn_distFn_mul hm hRic hμ p hφ.continuous hφc
  refine ⟨hint0, ?_⟩
  set G : M → ℝ := fun y ↦ (m : ℝ) * (cs k (distFn p y) / sn k (distFn p y) * φ y) with hGdef
  set F : M → ℝ := fun y ↦
    ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) y, rgrad (E := 𝔼 (m + 1)) φ y⟫ with hFdef
  have hGint : Integrable G μ := hint0.const_mul _
  have hFint : Integrable F μ :=
    integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn p) hφ hφc
  have hGeq : ∫ y, G y ∂μ = m * ∫ y, cs k (distFn p y) / sn k (distFn p y) * φ y ∂μ :=
    integral_const_mul _ _
  suffices h : -∫ y, G y ∂μ ≤ ∫ y, F y ∂μ by
    show -∫ y, F y ∂μ ≤ _
    rw [← hGeq]; linarith
  obtain ⟨R, hR⟩ := exists_tsupport_subset_eball p hφc
  have hφq : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hdiff : ∀ᵐ y ∂μ, MDiffAt (distFn p) y ∧ MDiffAt φ y :=
    (ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn p)).and
      (ae_mdifferentiableAt_of_lipschitzWith hμ hφ)
  refine neg_integral_le_integral_of_rays hn0 hμ hL R hFint hGint (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) ?_
  · simp [hFdef, rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy (hR h))]
  · simp [hGdef, hφq y (fun h ↦ hy (hR h))]
  filter_upwards [ae_ray_of_ae hn0 hμ hL hdiff R] with θ hθd hθF hθG
  have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  set T := truncCutTime p (L θ) R with hT
  set J := polarDensity p L θ with hJ
  rcases le_or_gt T 0 with hT0 | hT0
  · simp [Ioo_eq_empty (not_lt.mpr hT0)]
  obtain ⟨H, hHc, hH⟩ := polarDensity_ray_sharp hm hRic hL hθ R
  set f : ℝ → ℝ := fun t ↦ φ (expMap (E := 𝔼 (m + 1)) p (t • L θ)) with hf
  have hflip : LipschitzWith (K * 1) f := hφ.comp (lipschitzWith_ray hu)
  have hJ0 : ∀ t ∈ Ioo 0 T, 0 ≤ J t := fun t ht ↦ polarDensity_nonneg' p L θ ht.1.le
  have hg : ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt f (F (expMap (E := 𝔼 (m + 1)) p (t • L θ))) t := by
    filter_upwards [hθd] with t ht htI
    obtain ⟨h1, h2⟩ := ht htI (polarDensity_pos hn0 hL hθ htI).ne'
    exact hasDerivAt_comp_ray hu htI.1 (mem_segDom_of_mem_Ioo_truncCutTime htI) h1 h2
  have hrw : ∀ t ∈ Ioo 0 T, G (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * J t =
      f t * ((m : ℝ) * (cs k t / sn k t) * J t) := by
    intro t ht
    have hd : distFn p (expMap (E := 𝔼 (m + 1)) p (t • L θ)) = t :=
      distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
    simp only [hGdef, hf]
    rw [hd]
    ring
  have hVi : IntegrableOn (fun t ↦ f t * ((m : ℝ) * (cs k t / sn k t) * J t)) (Ioo 0 T) :=
    hθG.congr_fun (fun t ht ↦ hrw t ht) measurableSet_Ioo
  have hJV : ∀ t ∈ Ioo 0 T, f t * (J t * H t) ≤ f t * ((m : ℝ) * (cs k t / sn k t) * J t) := by
    intro t ht
    refine mul_le_mul_of_nonneg_left ?_ (hφ0 _)
    have h1 := mul_le_mul_of_nonneg_left (hH t ht).2.2 (hJ0 t ht)
    rw [mul_div_assoc] at h1
    linarith
  have hb0 : f 0 * J 0 = 0 := by rw [hJ, polarDensity_zero hm, mul_zero]
  have key := neg_integral_le_integral_of_ray (J' := fun t ↦ J t * H t)
    (V := fun t ↦ (m : ℝ) * (cs k t / sn k t) * J t)
    (g := fun t ↦ F (expMap (E := 𝔼 (m + 1)) p (t • L θ))) hT0 hflip
    (fun t _ ↦ hφ0 _) (continuous_polarDensity_ray p L θ).continuousOn
    (fun t ht ↦ (hH t ht).1)
    ((continuous_polarDensity_ray p L θ).continuousOn.mul hHc) hJ0 hJV hb0 hg hθF hVi
  refine le_of_eq_of_le ?_ (key.trans_eq rfl)
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hrw t ht

end RicciGeometry
