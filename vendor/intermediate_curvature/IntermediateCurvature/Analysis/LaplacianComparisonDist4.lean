module

public import IntermediateCurvature.Analysis.LaplacianComparisonDist3
public import IntermediateCurvature.Analysis.LipSmoothing3

/-!
# Calculus of weak subsolutions

* **`isDistSubsolOn_of_rlap_ge`**: a function smooth on an open `Ω` with `Δ F ≥ c` pointwise satisfies
  `Δ F ≥ c` weakly (Green's identity for Lipschitz test functions);
  `isDistSubsolOn_neg_of_rlap_le`: the same for `-F` when `Δ F ≤ c`;
* `IsDistSubsolOn.mono_const`, `.mono_set`, `.congr_rgrad`, `.const_mul`, `.neg_of_eq`;
* **`IsDistSubsolOn.add`**: `Δ F ≥ c`, `Δ G ≥ c'` weakly ⇒ `Δ (F + G) ≥ c + c'` weakly, when `F`
  and `G` are differentiable a.e. on `Ω` and their gradient pairings with test functions are
  integrable; these hypotheses hold for Lipschitz functions (`IsDistSubsolOn.add_lipschitz`) and for
  functions smooth on `Ω` (`ae_mdifferentiableAt_of_contMDiffOn`,
  `integrable_inner_rgrad_of_contMDiffOn`).

Typical use (exterior radial barrier): `Q` smooth on `Ω` with `ΔQ = -1` and
`W = A max(d_p, a)^{-n} + C` with `ΔW ≥ 1` weakly give `Δ(Q + W) ≥ 0` weakly.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem IsDistSubsolOn.mono_set {Ω Ω' : Set M} {F : M → ℝ} {c : ℝ}
    (h : IsDistSubsolOn (n := n) μ Ω F c) (hΩ : Ω' ⊆ Ω) : IsDistSubsolOn (n := n) μ Ω' F c :=
  fun ψ hψ hψc hψΩ hψ0 ↦ h ψ hψ hψc (hψΩ.trans hΩ) hψ0

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem IsDistSubsolOn.mono_const {Ω : Set M} {F : M → ℝ} {c c' : ℝ}
    (h : IsDistSubsolOn (n := n) μ Ω F c') (hc : c ≤ c') : IsDistSubsolOn (n := n) μ Ω F c := by
  intro ψ hψ hψc hψΩ hψ0
  have h0 : 0 ≤ ∫ y, ψ y ∂μ := integral_nonneg hψ0
  exact (h ψ hψ hψc hψΩ hψ0).trans (by nlinarith)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Weak subsolutions only depend on the gradient on `Ω`. -/
theorem IsDistSubsolOn.congr_rgrad {Ω : Set M} {F G : M → ℝ} {c : ℝ}
    (h : IsDistSubsolOn (n := n) μ Ω F c)
    (hFG : ∀ y ∈ Ω, rgrad (E := 𝔼 n) G y = rgrad (E := 𝔼 n) F y) :
    IsDistSubsolOn (n := n) μ Ω G c := by
  intro ψ hψ hψc hψΩ hψ0
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) (h ψ hψ hψc hψΩ hψ0)
  by_cases hy : y ∈ tsupport ψ
  · simp only [hFG y (hψΩ hy)]
  · simp only [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem IsDistSubsolOn.const_mul {Ω : Set M} {F : M → ℝ} {c a : ℝ}
    (h : IsDistSubsolOn (n := n) μ Ω F c) (ha : 0 ≤ a) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ a * F y) (a * c) := by
  intro ψ hψ hψc hψΩ hψ0
  have h1 := h ψ hψ hψc hψΩ hψ0
  simp only [rgrad_const_mul, real_inner_smul_left, integral_const_mul]
  nlinarith

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- From an exact weak equation `Δ F = c` (tested against nonnegative functions), `Δ(-F) ≥ -c`
weakly. -/
theorem IsDistSubsolOn.neg_of_eq {Ω : Set M} {F : M → ℝ} {c : ℝ}
    (h : ∀ ψ : M → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∀ y, 0 ≤ ψ y) →
        ∫ y, ⟪rgrad (E := 𝔼 n) F y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ = -(c * ∫ y, ψ y ∂μ)) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ -F y) (-c) := by
  intro ψ hψ hψc hψΩ hψ0
  have h1 := h ψ hψ hψc hψΩ hψ0
  simp only [rgrad_neg, inner_neg_left, integral_neg, h1]
  linarith

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem ae_mdifferentiableAt_of_contMDiffOn {Ω : Set M} (hΩ : IsOpen Ω) {F : M → ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F Ω) :
    ∀ᵐ y ∂μ, y ∈ Ω → MDiffAt F y :=
  Eventually.of_forall fun y hy ↦ (hF.contMDiffAt (hΩ.mem_nhds hy)).mdifferentiableAt (by simp)

/-- The pairing of the gradient of a function smooth on `Ω` with that of a Lipschitz function with
compact support in `Ω` is integrable. -/
theorem integrable_inner_rgrad_of_contMDiffOn (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F Ω) {ψ : M → ℝ}
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    Integrable (fun y ↦ ⟪rgrad (E := 𝔼 n) F y, rgrad (E := 𝔼 n) ψ y⟫) μ := by
  obtain ⟨F', hF's, hF'c, -, hF'eq⟩ := exists_global_eq_near hΩ hψc hψΩ hF
  obtain ⟨KF, hKF⟩ := exists_lipschitzWith_of_contMDiff hF's hF'c
  refine (integrable_inner_rgrad_of_lipschitzWith hμ hKF hψ hψc).congr
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport ψ
  · simp only [rgrad_congr_of_eventuallyEq (hF'eq y hy)]
  · simp only [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem integrable_mul_rlap_of_contMDiffOn {Ω : Set M} (hΩ : IsOpen Ω) {F : M → ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F Ω) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) [IsLocallyFiniteMeasure μ] :
    Integrable (fun y ↦ ψ y * rlap (𝔼 n) F y) μ := by
  obtain ⟨F', hF's, -, -, hF'eq⟩ := exists_global_eq_near hΩ hψc hψΩ hF
  refine ((hψ.mul (continuous_rlap (n := n) (hF's.of_le (by simp)))).integrable_of_hasCompactSupport
    hψc.mul_right).congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport ψ
  · simp only [Pi.mul_apply, rlap_congr ((hF's y).of_le (by simp)) (hF'eq y hy).symm]
  · simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- **Pointwise ⇒ weak**: `Δ F ≥ c` on an open `Ω` for `F` smooth on `Ω`. -/
theorem isDistSubsolOn_of_rlap_ge (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F Ω) {c : ℝ}
    (hc : ∀ y ∈ Ω, c ≤ rlap (𝔼 n) F y) : IsDistSubsolOn (n := n) μ Ω F c := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  rintro ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  have hG := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hψ hψc hΩ hψΩ hF
  have h1 : ∫ y, ⟪rgrad (E := 𝔼 n) F y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ ∂μ := by
    congr 1; funext y; exact real_inner_comm _ _
  rw [h1, hG, neg_le_neg_iff, ← integral_const_mul]
  refine integral_mono ((hψ.continuous.integrable_of_hasCompactSupport hψc).const_mul c)
    (integrable_mul_rlap_of_contMDiffOn hΩ hF hψ.continuous hψc hψΩ) fun y ↦ ?_
  by_cases hy : y ∈ tsupport ψ
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hc y (hψΩ hy)) (hψ0 y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **Pointwise ⇒ weak** for supersolutions: `Δ F ≤ c` on `Ω` gives `Δ(-F) ≥ -c` weakly. -/
theorem isDistSubsolOn_neg_of_rlap_le (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F Ω) {c : ℝ}
    (hc : ∀ y ∈ Ω, rlap (𝔼 n) F y ≤ c) : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -F y) (-c) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  rintro ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  have hG := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hψ hψc hΩ hψΩ hF
  have h1 : ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ -F z) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      -∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ ∂μ := by
    rw [← integral_neg]; congr 1; funext y; rw [rgrad_neg, inner_neg_left, real_inner_comm]
  rw [h1, hG, neg_neg, neg_mul, neg_neg, ← integral_const_mul]
  refine integral_mono (integrable_mul_rlap_of_contMDiffOn hΩ hF hψ.continuous hψc hψΩ)
    ((hψ.continuous.integrable_of_hasCompactSupport hψc).const_mul c) fun y ↦ ?_
  by_cases hy : y ∈ tsupport ψ
  · rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (hc y (hψΩ hy)) (hψ0 y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Sum of weak subsolutions.** -/
theorem IsDistSubsolOn.add {Ω : Set M} {F G : M → ℝ} {c c' : ℝ}
    (hF : IsDistSubsolOn (n := n) μ Ω F c) (hG : IsDistSubsolOn (n := n) μ Ω G c')
    (hFd : ∀ᵐ y ∂μ, y ∈ Ω → MDiffAt F y) (hGd : ∀ᵐ y ∂μ, y ∈ Ω → MDiffAt G y)
    (hFi : ∀ ψ : M → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      Integrable (fun y ↦ ⟪rgrad (E := 𝔼 n) F y, rgrad (E := 𝔼 n) ψ y⟫) μ)
    (hGi : ∀ ψ : M → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      Integrable (fun y ↦ ⟪rgrad (E := 𝔼 n) G y, rgrad (E := 𝔼 n) ψ y⟫) μ) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ F y + G y) (c + c') := by
  intro ψ hψ hψc hψΩ hψ0
  have heq : ∫ y, ⟪rgrad (E := 𝔼 n) (fun y ↦ F y + G y) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) F y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ +
        ∫ y, ⟪rgrad (E := 𝔼 n) G y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
    rw [← integral_add (hFi ψ hψ hψc hψΩ) (hGi ψ hψ hψc hψΩ)]
    refine integral_congr_ae ?_
    filter_upwards [hFd, hGd] with y hFy hGy
    by_cases hy : y ∈ tsupport ψ
    · have := PDE.rgrad_add (E := 𝔼 n) (hFy (hψΩ hy)) (hGy (hψΩ hy))
      simp only [Pi.add_def] at this
      rw [this, inner_add_left]
    · simp only [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right, add_zero]
  rw [heq]
  have h1 := hF ψ hψ hψc hψΩ hψ0
  have h2 := hG ψ hψ hψc hψΩ hψ0
  linarith

/-- Sum of a weak subsolution smooth on `Ω` and a Lipschitz weak subsolution (the form used
with radial barriers). -/
theorem IsDistSubsolOn.add_of_contMDiffOn_of_lipschitzWith (hμ : IsRiemannianVolume n M μ)
    {Ω : Set M} (hΩ : IsOpen Ω) {F G : M → ℝ} {c c' : ℝ} (hF : IsDistSubsolOn (n := n) μ Ω F c)
    (hFs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F Ω) (hG : IsDistSubsolOn (n := n) μ Ω G c')
    {L : ℝ≥0} (hGL : LipschitzWith L G) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ F y + G y) (c + c') :=
  hF.add hG (ae_mdifferentiableAt_of_contMDiffOn hΩ hFs)
    ((ae_mdifferentiableAt_of_lipschitzWith hμ hGL).mono fun _ h _ ↦ h)
    (fun _ ⟨_, hψ⟩ hψc hψΩ ↦ integrable_inner_rgrad_of_contMDiffOn hμ hΩ hFs hψ hψc hψΩ)
    (fun _ ⟨_, hψ⟩ hψc _ ↦ integrable_inner_rgrad_of_lipschitzWith hμ hGL hψ hψc)

/-- Sum of two Lipschitz weak subsolutions. -/
theorem IsDistSubsolOn.add_lipschitz (hμ : IsRiemannianVolume n M μ) {Ω : Set M} {F G : M → ℝ}
    {c c' : ℝ} (hF : IsDistSubsolOn (n := n) μ Ω F c) (hG : IsDistSubsolOn (n := n) μ Ω G c')
    {L L' : ℝ≥0} (hFL : LipschitzWith L F) (hGL : LipschitzWith L' G) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ F y + G y) (c + c') :=
  hF.add hG ((ae_mdifferentiableAt_of_lipschitzWith hμ hFL).mono fun _ h _ ↦ h)
    ((ae_mdifferentiableAt_of_lipschitzWith hμ hGL).mono fun _ h _ ↦ h)
    (fun _ ⟨_, hψ⟩ hψc _ ↦ integrable_inner_rgrad_of_lipschitzWith hμ hFL hψ hψc)
    (fun _ ⟨_, hψ⟩ hψc _ ↦ integrable_inner_rgrad_of_lipschitzWith hμ hGL hψ hψc)

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The radial barrier `A max(d_p, a)^{-n} + C` is Lipschitz (`a > 0`). -/
theorem lipschitzWith_radialBarrier (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (A C : ℝ) (p : M) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ radialBarrier n A C (max a (distFn p y))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set C' : ℝ≥0 := ⟨((m : ℝ) + 1) * |A| / a ^ (m + 2), by positivity⟩ with hC'
  have hon : LipschitzOnWith C' (radialBarrier (m + 1) A C) (Ici a) := by
    refine (convex_Ici a).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx ↦ (hasDerivAt_radialBarrier m A C (ha.trans_le hx)).hasDerivWithinAt)
      fun x hx ↦ ?_
    have hx0 : 0 < x := ha.trans_le hx
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), abs_of_pos (pow_pos hx0 _)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ ha.le hx _)
  have hmax : LipschitzWith 1 (fun y ↦ max a (distFn p y)) := (lipschitzWith_distFn p).const_max a
  refine ⟨C' * 1, fun y z ↦ ?_⟩
  calc edist (radialBarrier (m + 1) A C (max a (distFn p y)))
        (radialBarrier (m + 1) A C (max a (distFn p z)))
      ≤ C' * edist (max a (distFn p y)) (max a (distFn p z)) :=
        hon (le_max_left _ _) (le_max_left _ _)
    _ ≤ C' * (1 * edist y z) := by gcongr; exact hmax y z
    _ = ((C' * 1 : ℝ≥0) : ℝ≥0∞) * edist y z := by push_cast; ring

end IntermediateCurvature
