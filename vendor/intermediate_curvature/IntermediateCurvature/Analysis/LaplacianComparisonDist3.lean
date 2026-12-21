module

public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.Analysis.LipNullSet

/-!
# The radial barrier `A max(d_p, a)^{-n} + C`

**`isDistSubsolOn_radialBarrier`**: under `Ric ≥ -κ`, on an open `Ω ⊆ {a ≤ d_p ≤ b}` with
`(n - 1) κ b² ≤ 1` and `c₀ b^{n+2} ≤ n A`, the function `A max(d_p, a)^{-n} + C` satisfies
`Δ ≥ c₀` weakly.

Proof along the rays of polar coordinates at `p` (as for `integral_inner_rgrad_distFn_ge`):
with `G(ρ) = A ρ^{-n} + C`, `∇(G ∘ d_p) = G'(d_p) ∇d_p`, and on a ray with density `J` and mean
curvature `H ≤ (n - 1)/t + √((n - 1) κ)` the function `J̃ = -G'(t) J = n A t^{-n-1} J ≥ 0` satisfies
`J̃' = n A t^{-n-2} J (t H - (n + 1)) ≤ -n A t^{-n-2} J ≤ -c₀ J` for `a ≤ t ≤ b`; the one-sided
integration by parts `neg_integral_le_integral_of_ray` on `(a/2, T)` concludes.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The radial barrier profile `A ρ^{-n} + C`. -/
def radialBarrier (n : ℕ) (A C ρ : ℝ) : ℝ := A / ρ ^ n + C

/-- `(A ρ^{-(m+1)} + C)' = -(m+1) A ρ^{-(m+2)}` for `ρ > 0`. -/
lemma hasDerivAt_radialBarrier (m : ℕ) (A C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (radialBarrier (m + 1) A C) (-((m + 1) * A / ρ ^ (m + 2))) ρ := by
  have h := ((hasDerivAt_const ρ A).div (hasDerivAt_pow (m + 1) ρ)
    (pow_ne_zero _ hρ.ne')).add_const C
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  have hρ' : ρ ≠ 0 := hρ.ne'
  field_simp
  push_cast
  ring

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The radial barrier**: `Δ (A max(d_p, a)^{-n} + C) ≥ c₀` weakly on `Ω ⊆ {a ≤ d_p ≤ b}`. -/
theorem isDistSubsolOn_radialBarrier (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) {p : M} {a b A C c₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hκb : ((n : ℝ) - 1) * κ * b ^ 2 ≤ 1) (hA : c₀ * b ^ (n + 2) ≤ n * A) (hc₀ : 0 ≤ c₀)
    {Ω : Set M} (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, a ≤ distFn p y ∧ distFn p y ≤ b) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ radialBarrier n A C (max a (distFn p y))) c₀ := by
  rintro ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  have hn0 : 0 < n := hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨c, hc⟩ : ∃ c, c = √((m : ℝ) * κ) := ⟨_, rfl⟩
  have hm1 : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg _
  have hcb : c * b ≤ 1 := by
    have h1 : (c * b) ^ 2 ≤ 1 := by
      rw [hm1] at hκb
      rw [mul_pow, hc, Real.sq_sqrt (by positivity)]; linarith
    nlinarith [mul_nonneg hc0 hb.le]
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ c₀ * b ^ (m + 1 + 2) := mul_nonneg hc₀ (pow_nonneg hb.le _)
    have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  set Φ : M → ℝ := fun y ↦ radialBarrier (m + 1) A C (max a (distFn p y)) with hΦ
  set k : ℝ → ℝ := fun ρ ↦ -((m + 1) * A / ρ ^ (m + 2)) with hk
  set F₁ : M → ℝ := fun y ↦
    ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) y, rgrad (E := 𝔼 (m + 1)) ψ y⟫ with hF₁
  set F : M → ℝ := fun y ↦
    ⟪rgrad (E := 𝔼 (m + 1)) Φ y, rgrad (E := 𝔼 (m + 1)) ψ y⟫ with hF
  have hψq : ∀ y, y ∉ tsupport ψ → ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hsuppd : ∀ y ∈ tsupport ψ, a ≤ distFn p y ∧ distFn p y ≤ b := fun y hy ↦ hΩ y (hψΩ hy)
  have hoff : ∀ y, y ∉ tsupport ψ → F y = 0 ∧ F₁ y = 0 := fun y hy ↦ by
    simp [hF, hF₁, rgrad_eq_zero_of_notMem_tsupport hy]
  -- the chain rule `∇Φ = G'(d) ∇d` at differentiability points
  have hchain : ∀ y, MDiffAt (distFn p) y → F y = k (distFn p y) * F₁ y := by
    intro y hdy
    by_cases hy : y ∈ tsupport ψ
    · have hpos : 0 < distFn p y := ha.trans_le (hsuppd y hy).1
      have hev : Φ =ᶠ[𝓝 y] fun z ↦ radialBarrier (m + 1) A C (distFn p z) := by
        filter_upwards [hΩo.mem_nhds (hψΩ hy)] with z hz
        simp only [hΦ, max_eq_right (hΩ z hz).1]
      have hG := hasDerivAt_radialBarrier m A C hpos
      have h1 := rgrad_comp (E := 𝔼 (m + 1)) hG.differentiableAt hdy
      rw [hG.deriv] at h1
      simp only [hF, hF₁, rgrad_congr_of_eventuallyEq hev, h1, real_inner_smul_left, hk]
    · rw [(hoff y hy).1, (hoff y hy).2, mul_zero]
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hdiff : ∀ᵐ y ∂μ, MDiffAt (distFn p) y ∧ MDiffAt ψ y :=
    (ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn p)).and
      (ae_mdifferentiableAt_of_lipschitzWith hμ hψ)
  -- integrability of `⟪∇Φ, ∇ψ⟫`
  have hF₁i : Integrable F₁ μ :=
    integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn p) hψ hψc
  have hmax : ∀ y, 0 < max a (distFn p y) := fun y ↦ lt_max_of_lt_left ha
  have hkc : Continuous fun y ↦ k (max a (distFn p y)) :=
    (continuous_const.div ((continuous_const.max (continuous_distFn p)).pow _)
      fun y ↦ pow_ne_zero _ (hmax y).ne').neg
  have hkb : ∀ y, ‖k (max a (distFn p y))‖ ≤ (m + 1) * A / a ^ (m + 2) := fun y ↦ by
    rw [Real.norm_eq_abs, hk, abs_neg, abs_of_nonneg (by have := hmax y; positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos ha _)
      (pow_le_pow_left₀ ha.le (le_max_left _ _) _)
  have hFi : Integrable F μ := by
    refine (hF₁i.bdd_mul hkc.aestronglyMeasurable (Eventually.of_forall hkb)).congr ?_
    filter_upwards [hdiff] with y hy
    by_cases hyt : y ∈ tsupport ψ
    · rw [hchain y hy.1, max_eq_right (hsuppd y hyt).1]
    · rw [(hoff y hyt).1, (hoff y hyt).2, mul_zero]
  obtain ⟨R, hR⟩ := exists_tsupport_subset_eball p hψc
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hψi : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  suffices key : -∫ y, -(c₀ * ψ y) ∂μ ≤ ∫ y, -F y ∂μ by
    rw [integral_neg, integral_neg, integral_const_mul, neg_neg] at key
    show ∫ y, F y ∂μ ≤ -(c₀ * ∫ y, ψ y ∂μ)
    linarith
  refine neg_integral_le_integral_of_rays hn0 hμ hL R (F := fun y ↦ -F y)
    (G := fun y ↦ -(c₀ * ψ y)) hFi.neg (hψi.const_mul c₀).neg
    (fun y hy ↦ by simp [(hoff y (fun h ↦ hy (hR h))).1])
    (fun y hy ↦ by simp [hψq y (fun h ↦ hy (hR h))]) ?_
  filter_upwards [ae_ray_of_ae hn0 hμ hL hdiff R] with θ hθd hθF hθG
  have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  set T := truncCutTime p (L θ) R with hT
  set J := polarDensity p L θ with hJ
  set f : ℝ → ℝ := fun t ↦ ψ (expMap (E := 𝔼 (m + 1)) p (t • L θ)) with hf
  set t₀ := a / 2 with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have hdray : ∀ t ∈ Ioo 0 T, distFn p (expMap (E := 𝔼 (m + 1)) p (t • L θ)) = t := fun t ht ↦
    distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
  have hnear : ∀ t ∈ Ioo 0 T, t < a → expMap (E := 𝔼 (m + 1)) p (t • L θ) ∉ tsupport ψ :=
    fun t ht hta hmem ↦ by have := (hsuppd _ hmem).1; erw [hdray t ht] at this; linarith
  have hsub : Ioo t₀ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ht₀pos.le
  have hdiffset : ∀ t ∈ Ioo 0 T \ Ioo t₀ T, t < a := fun t ht ↦ by
    have : ¬ t₀ < t := fun h ↦ ht.2 ⟨h, ht.1.2⟩
    linarith
  -- reduce both ray integrals to `(t₀, T)`
  have hL1 : ∫ t in Ioo 0 T, (fun y ↦ -(c₀ * ψ y)) (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * J t =
      ∫ t in Ioo t₀ T, f t * (-c₀ * J t) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
      simp [hψq _ (hnear t ht.1 (hdiffset t ht))]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [hf]; ring
  have hR1 : ∫ t in Ioo 0 T, (fun y ↦ -F y) (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * J t =
      ∫ t in Ioo t₀ T, (fun y ↦ -F y) (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * J t :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
      simp [(hoff _ (hnear t ht.1 (hdiffset t ht))).1]
  rw [hL1, hR1]
  rcases le_or_gt T t₀ with hTt | hTt
  · simp [Ioo_eq_empty (not_lt.mpr hTt)]
  obtain ⟨H, hHc, hH⟩ := polarDensity_ray hn0 hκ hRic hL hθ R
  set rb : ℝ → ℝ := radialBarrier (m + 1 + 1) ((m + 1) * A) 0 with hrb
  have hJc := continuous_polarDensity_ray p L θ
  have hrbc : ContinuousOn rb (Icc t₀ T) :=
    (continuousOn_const.div (continuousOn_pow _) fun t (ht : t ∈ Icc t₀ T) ↦
      pow_ne_zero _ (ht₀pos.trans_le ht.1).ne').add continuousOn_const
  have hJ0 : ∀ t ∈ Ioo t₀ T, 0 ≤ rb t * J t := fun t ht ↦ by
    have ht0 : 0 < t := ht₀pos.trans ht.1
    exact mul_nonneg (by simp only [hrb, radialBarrier, add_zero]; positivity)
      (polarDensity_nonneg' p L θ ht0.le)
  -- the differential inequality where `f > 0`
  have hJV : ∀ t ∈ Ioo t₀ T, f t * (-((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1) * A) /
      t ^ (m + 1 + 2)) * J t + rb t * (J t * H t)) ≤ f t * (-c₀ * J t) := by
    intro t ht
    have ht0 : 0 < t := ht₀pos.trans ht.1
    rcases (hψ0 (expMap (E := 𝔼 (m + 1)) p (t • L θ))).eq_or_lt with hft | hft
    · simp only [hf, ← hft, zero_mul, le_refl]
    refine mul_le_mul_of_nonneg_left ?_ hft.le
    have hmem : expMap (E := 𝔼 (m + 1)) p (t • L θ) ∈ tsupport ψ :=
      subset_tsupport _ (ne_of_gt hft)
    obtain ⟨hta, htb⟩ := hsuppd _ hmem
    erw [hdray t (hsub ht)] at hta htb
    have hJt : 0 ≤ J t := polarDensity_nonneg' p L θ ht0.le
    set P := ((m : ℝ) + 1) * A / t ^ (m + 3) with hP
    have hP0 : 0 ≤ P := by positivity
    have hPc : c₀ ≤ P := by
      rw [hP, le_div_iff₀ (pow_pos ht0 _)]
      calc c₀ * t ^ (m + 3) ≤ c₀ * b ^ (m + 3) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htb _) hc₀
        _ ≤ ((m + 1 : ℕ) : ℝ) * A := by simpa using hA
        _ = ((m : ℝ) + 1) * A := by push_cast; ring
    have hrbt : rb t = P * t := by
      simp only [hrb, hP, radialBarrier, add_zero]; field_simp; ring
    have hd2 : (((m + 1 : ℕ) : ℝ) + 1) * (((m : ℝ) + 1) * A) / t ^ (m + 1 + 2) =
        P * ((m : ℝ) + 2) := by
      rw [hP]; push_cast; field_simp; ring
    have hHt := (hH t (hsub ht)).2
    rw [hm1, ← hc] at hHt
    have htH : t * H t ≤ m + t * c := by
      have := mul_le_mul_of_nonneg_left hHt ht0.le
      rwa [mul_add, mul_div_cancel₀ _ ht0.ne'] at this
    have htc : t * c ≤ 1 := (mul_le_mul_of_nonneg_right htb hc0).trans (by linarith [hcb])
    have hPJ : 0 ≤ P * J t := mul_nonneg hP0 hJt
    have e1 := mul_le_mul_of_nonneg_left htH hPJ
    have e2 := mul_le_mul_of_nonneg_left htc hPJ
    have e3 := mul_le_mul_of_nonneg_right hPc hJt
    rw [hrbt, hd2]
    nlinarith
  have hb0 : f t₀ * (rb t₀ * J t₀) = 0 := by
    simp [hf, hψq _ (hnear t₀ ⟨ht₀pos, hTt⟩ (by linarith))]
  have hg : ∀ᵐ t, t ∈ Ioo t₀ T → HasDerivAt f (F₁ (expMap (E := 𝔼 (m + 1)) p (t • L θ))) t := by
    filter_upwards [hθd] with t ht htI
    obtain ⟨h1, h2⟩ := ht (hsub htI) (polarDensity_pos hn0 hL hθ (hsub htI)).ne'
    exact hasDerivAt_comp_ray hu (ht₀pos.trans htI.1)
      (mem_segDom_of_mem_Ioo_truncCutTime (hsub htI)) h1 h2
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo t₀ T)),
      (fun y ↦ -F y) (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * J t =
        F₁ (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * (rb t * J t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hθd] with t ht htI
    obtain ⟨h1, -⟩ := ht (hsub htI) (polarDensity_pos hn0 hL hθ (hsub htI)).ne'
    beta_reduce
    erw [hchain _ h1, hdray t (hsub htI)]
    simp only [hk, hrb, radialBarrier]
    ring
  have hgi : IntegrableOn (fun t ↦ F₁ (expMap (E := 𝔼 (m + 1)) p (t • L θ)) * (rb t * J t))
      (Ioo t₀ T) := (hθF.mono_set hsub).congr_fun_ae hae
  have hVi : IntegrableOn (fun t ↦ f t * (-c₀ * J t)) (Ioo t₀ T) := by
    refine (hθG.mono_set hsub).congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp only [hf]; ring
  have hstep := neg_integral_le_integral_of_ray (f := f) (J := fun t ↦ rb t * J t)
    (J' := fun t ↦ -((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1) * A) / t ^ (m + 1 + 2)) * J t +
      rb t * (J t * H t))
    (V := fun t ↦ -c₀ * J t) (g := fun t ↦ F₁ (expMap (E := 𝔼 (m + 1)) p (t • L θ)))
    hTt (hψ.comp (lipschitzWith_ray hu)) (fun t _ ↦ hψ0 _) (hrbc.mul hJc.continuousOn)
    (fun t ht ↦ (hasDerivAt_radialBarrier (m + 1) ((m + 1) * A) 0 (ht₀pos.trans ht.1)).mul
      (hH t (hsub ht)).1)
    (((continuousOn_const.div (continuousOn_pow _) fun t (ht : t ∈ Ioo t₀ T) ↦
      pow_ne_zero _ (ht₀pos.trans ht.1).ne').neg.mul hJc.continuousOn).add
      ((hrbc.mono Ioo_subset_Icc_self).mul (hJc.continuousOn.mul (hHc.mono hsub))))
    hJ0 hJV hb0 hg hgi hVi
  exact hstep.trans_eq (setIntegral_congr_ae measurableSet_Ioo
    ((ae_restrict_iff' measurableSet_Ioo).mp hae)).symm

end IntermediateCurvature
