module

public import RicciGeometry.Analysis.SobolevDirichletAnnulus
public import RicciGeometry.Analysis.SobolevPoincareLocal

/-!
# Exercise 15.9 and Theorem 15.8 (Sobolev inequality for compactly supported functions)

Lecture notes, pp. 88–89. For `M` complete and connected, `n ≥ 2`,
`Ric ≥ (n−1)k`, `k ≤ 0`, and `y` with `d(p,y) = 3R/2`, every smooth `u` with compact support in
`B_R(p)` satisfies `(⨍_{B_R} |u|^{n/(n−1)})^{(n−1)/n} ≤ C(n,kR²) R ⨍_{B_R} |∇u|`, with
`C = dirichletSobConst n (kR²)` (Exercise 15.9); Theorem 15.8 is the instance `R = 1`.

Proof as printed: extend by zero, apply the local Sobolev–Poincaré inequality on `B_{2R}(p)` and
the vanishing of `u` on `B_{R/4}(y) ⊆ B_{2R}(p) ∖ B_R(p)` (`dirichlet_core`), then pass from
`B_{2R}` to `B_R` (`u` and `∇u` vanish off `B_R`, `|B_R| ≤ |B_{2R}|`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- Rescaling `B_{2R} → B_R`: if `(a⁻¹ I)^s ≤ A a⁻¹ G` and `0 < b ≤ a`, `0 ≤ s ≤ 1`, then
`(b⁻¹ I)^s ≤ A b⁻¹ G`. -/
theorem rescale_avg_aux {s a b I G A : ℝ} (hs1 : s ≤ 1) (hb : 0 < b) (hba : b ≤ a)
    (hA : 0 ≤ A) (hI : 0 ≤ I) (hG : 0 ≤ G) (h : (a⁻¹ * I) ^ s ≤ A * (a⁻¹ * G)) :
    (b⁻¹ * I) ^ s ≤ A * (b⁻¹ * G) := by
  have ha : 0 < a := hb.trans_le hba
  set r := a / b with hr
  have hr1 : 1 ≤ r := (one_le_div hb).2 hba
  have hr0 : 0 < r := by linarith
  have e : b⁻¹ * I = r * (a⁻¹ * I) := by rw [hr]; field_simp
  have e' : b⁻¹ * G = r * (a⁻¹ * G) := by rw [hr]; field_simp
  rw [e, e', Real.mul_rpow hr0.le (by positivity)]
  have h1 : r ^ s ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_le hr1 hs1
    simpa using this
  have h2 : 0 ≤ (a⁻¹ * I) ^ s := Real.rpow_nonneg (by positivity) _
  calc r ^ s * (a⁻¹ * I) ^ s ≤ r ^ s * (A * (a⁻¹ * G)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr0.le _)
    _ ≤ r * (A * (a⁻¹ * G)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = A * (r * (a⁻¹ * G)) := by ring

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Exercise 15.9** (lecture notes, p. 89): the scaling version of (10) on `B_R(p)`:
`(⨍_{B_R(p)} |u|^{n/(n-1)})^{(n-1)/n} ≤ C(n, kR²) R ⨍_{B_R(p)} |∇u|` for smooth `u` with compact
support in `B_R(p)`, when `d(p,y) = 3R/2` for some `y`. -/
theorem sobolev_dirichlet_of_annulus [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R)
    (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 * R / 2))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (hus : HasCompactSupport u)
    (hsupp : tsupport u ⊆ eball p (ENNReal.ofReal R)) :
    (⨍ x in eball p (ENNReal.ofReal R), |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
        ^ (((n : ℝ) - 1) / n) ≤
      dirichletSobConst n (k * R ^ 2) * R *
        ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  obtain ⟨y, hy⟩ := hy
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hq : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have hq0 : 0 < (n : ℝ) / ((n : ℝ) - 1) := by linarith
  set q := (n : ℝ) / ((n : ℝ) - 1) with hqd
  set B1 := eball p (ENNReal.ofReal R) with hB1
  set B2 := eball p (ENNReal.ofReal (2 * R)) with hB2
  have hB1m : MeasurableSet B1 := isOpen_eball.measurableSet
  have hB2m : MeasurableSet B2 := isOpen_eball.measurableSet
  have hB12 : B1 ⊆ B2 := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hu0 : ∀ z, z ∉ B1 → u z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hsupp h))
  have hg0 : ∀ z, z ∉ B1 → rgrad (E := 𝔼 n) u z = 0 := fun z hz ↦ by
    have h := notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hz (hsupp h))
    rw [rgrad_congr (g := fun _ ↦ (0 : ℝ)) h]
    exact rgrad_const 0 z
  have hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))) :=
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hint : ∀ {F : M → ℝ}, Continuous F → IntegrableOn F B2 μ := fun hF ↦
    (hF.continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall
  have hw0 : ∀ z ∈ eball y (ENNReal.ofReal (R / 4)), u z = 0 := fun z hz ↦ by
    refine hu0 z fun hzB ↦ ?_
    have h1 := lt_edist_of_mem_eball_quarter hy hR hz
    have h2 : edist p z < ENNReal.ofReal R := by rw [edist_comm]; exact mem_eball.1 hzB
    exact absurd (h1.trans h2) (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith)))
  have hP := sobolev_poincare hn hk hRic hμ hu p (R := 2 * R) (by positivity)
  have hcore := dirichlet_core hn hk hRic hμ hR hy hu.continuous.aestronglyMeasurable hw0
    (hint ((hu.continuous.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hq0.le)) hP
  -- pass from `B₂` to `B₁`
  have hI : ∫ x in B2, |u x| ^ q ∂μ = ∫ x in B1, |u x| ^ q ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB2m hB12 fun x hx ↦ by
      simp [hu0 x hx.2, Real.zero_rpow hq0.ne']
  have hG : ∫ x in B2, ‖rgrad (E := 𝔼 n) u x‖ ∂μ = ∫ x in B1, ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB2m hB12 fun x hx ↦ by
      simp [hg0 x hx.2]
  have hV1 : 0 < μ.real B1 :=
    ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' (measure_eball_lt_top_of_connected hμ p R)
  have hV12 : μ.real B1 ≤ μ.real B2 :=
    measureReal_mono hB12 (measure_eball_lt_top_of_connected hμ p (2 * R))
  simp only [setAverage_eq, smul_eq_mul] at hcore ⊢
  rw [hI, hG] at hcore
  have hs1 : ((n : ℝ) - 1) / n ≤ 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]; linarith
  exact rescale_avg_aux hs1 hV1 hV12
    (mul_nonneg (dirichletSobConst_pos n _).le hR.le)
    (setIntegral_nonneg hB1m fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (setIntegral_nonneg hB1m fun x _ ↦ norm_nonneg _) hcore

/-- **Theorem 15.8** (lecture notes, p. 88): for `M` complete and connected, `n ≥ 2`,
`Ric ≥ (n−1)k`, `k ≤ 0`, and `d(p,y) = 3/2` for some `y`,
`(⨍_{B_1(p)} |u|^{n/(n−1)})^{(n−1)/n} ≤ C(n,k) ⨍_{B_1(p)} |∇u|` for every smooth `u` with compact
support in `B_1(p)`. The case `R = 1` of Exercise 15.9. -/
theorem sobolev_dirichlet [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 / 2))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (hus : HasCompactSupport u)
    (hsupp : tsupport u ⊆ eball p 1) :
    (⨍ x in eball p 1, |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
      dirichletSobConst n k * ⨍ x in eball p 1, ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have hy' : ∃ y : M, edist p y = ENNReal.ofReal (3 * 1 / 2) := by
    obtain ⟨y, hy⟩ := hy
    exact ⟨y, by rw [hy]; norm_num⟩
  have h := sobolev_dirichlet_of_annulus hn hk hRic hμ p one_pos hy' hu hus (by simpa using hsupp)
  simpa using h

end RicciGeometry
