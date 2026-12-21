module

public import IntermediateCurvature.Splitting.Excess

/-!
# Step A of Prop 2.2: the excess energy estimate

If `Δ d_i ≤ τ` weakly on `B_{32r}(x)` (`d_i = distFn q_i`) and `0 ≤ e ≤ Ψ r` there
(`e = excessFn q₁ q₂`), then **`∫_{B_{16r}} ‖∇e‖² ≤ Ψ (2 τ r + 1) μ(B_{32r})`**
(`setIntegral_norm_rgrad_excessFn_le`). Proof: `Δe ≤ 2τ` weakly; test with
`ψ = φ² (Ψ r - min(Ψ r, e))` (`φ` the smooth cutoff of `B_{16r}`, `‖∇φ‖ ≤ 1/(4r)`):
`∫ φ² ‖∇e‖² = ∫ 2 φ g ⟪∇e, ∇φ⟫ - ∫⟪∇e, ∇ψ⟫ ≤ Ψ μ(B_{32r}) + 2 τ Ψ r μ(B_{32r})`.
`setIntegral_norm_rgrad_excessFn_le_of_far` is the form with far points and `Ric ≥ -ε/r²`.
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

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- `∇(c - f) = -∇f` at differentiability points of `f`. -/
theorem rgrad_const_sub {f : M → ℝ} (c : ℝ) {y : M} (hf : MDiffAt f y) :
    rgrad (E := 𝔼 n) (fun z ↦ c - f z) y = -rgrad (E := 𝔼 n) f y := by
  have e : (fun z ↦ c - f z) = fun z ↦ -(f z - c) := funext fun z ↦ by ring
  rw [e, rgrad_neg, rgrad_sub_const c hf]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
/-- A bounded a.e.-strongly measurable function vanishing off a compact `tsupport φ` is
integrable. -/
theorem integrable_of_abs_le_of_tsupport (hμ : IsRiemannianVolume n M μ) {F φ : M → ℝ}
    (hF : AEStronglyMeasurable F μ) {C : ℝ} (hC : ∀ y, |F y| ≤ C) (hφc : HasCompactSupport φ)
    (hFφ : ∀ y, y ∉ tsupport φ → F y = 0) : Integrable F μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have h : IntegrableOn F (tsupport φ) μ :=
    Measure.integrableOn_of_bounded (M := C) hφc.isCompact.measure_ne_top hF
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
  exact h.integrable_of_forall_notMem_eq_zero hFφ

/-- **Excess energy estimate.** -/
theorem setIntegral_norm_rgrad_excessFn_le (hμ : IsRiemannianVolume n M μ) {x q₁ q₂ : M}
    {r Ψ τ : ℝ} (hr : 0 < r) (hΨ : 0 ≤ Ψ) (hτ : 0 ≤ τ)
    (hd₁ : IsDistSubsolOn (n := n) μ (eball x (ENNReal.ofReal (32 * r)))
      (fun y ↦ -distFn q₁ y) (-τ))
    (hd₂ : IsDistSubsolOn (n := n) μ (eball x (ENNReal.ofReal (32 * r)))
      (fun y ↦ -distFn q₂ y) (-τ))
    (he : ∀ y ∈ eball x (ENNReal.ofReal (32 * r)), excessFn q₁ q₂ y ≤ Ψ * r) :
    ∫ y in eball x (ENNReal.ofReal (16 * r)), ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2 ∂μ ≤
      Ψ * (2 * τ * r + 1) * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set Ω := eball x (ENNReal.ofReal (32 * r)) with hΩ
  set e := excessFn q₁ q₂ with he_def
  have hΩo : IsOpen Ω := isOpen_eball
  have hΩf : μ Ω < ⊤ := ((isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
    (r := ENNReal.ofReal (32 * r)) ENNReal.ofReal_ne_top).measure_lt_top).trans_le'
      (measure_mono eball_subset_closedEBall)
  obtain ⟨φ, hφs, hφI, hφ1, hφsupp, hφc, hφg⟩ :=
    exists_smooth_cutoff (E := 𝔼 n) x (r := 16 * r) (by positivity)
  rw [show 2 * (16 * r) = 32 * r by ring] at hφsupp
  have hφ0 : ∀ y, 0 ≤ φ y := fun y ↦ (hφI y).1
  have hφle : ∀ y, φ y ≤ 1 := fun y ↦ (hφI y).2
  have hφφ1 : ∀ y, φ y * φ y ≤ 1 := fun y ↦ by nlinarith [hφ0 y, hφle y]
  have hφz : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hrg : ∀ y, ‖rgrad (E := 𝔼 n) φ y‖ ≤ 1 / (4 * r) := fun y ↦
    (hφg y).trans_eq (by rw [div_eq_div_iff (by positivity) (by positivity)]; ring)
  have hreg : ∀ y, ‖rgrad (E := 𝔼 n) e y‖ ≤ 2 := fun y ↦ by
    have := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) (lipschitzWith_excessFn q₁ q₂) y
    simpa using this
  have hΨr : 0 ≤ Ψ * r := by positivity
  set g : M → ℝ := fun y ↦ Ψ * r - min (Ψ * r) (e y) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ by
    simp only [hg]; linarith [min_le_left (Ψ * r) (e y)]
  have hgle : ∀ y, g y ≤ Ψ * r := fun y ↦ by
    simp only [hg]; linarith [le_min hΨr (excessFn_nonneg q₁ q₂ y)]
  have hgΩ : ∀ y ∈ Ω, g =ᶠ[𝓝 y] fun z ↦ Ψ * r - e z := fun y hy ↦ by
    filter_upwards [hΩo.mem_nhds hy] with z hz
    simp only [hg, min_eq_right (he z hz)]
  have hgL : LipschitzWith (0 + 2) g :=
    (LipschitzWith.const (Ψ * r)).sub ((lipschitzWith_excessFn q₁ q₂).const_min (Ψ * r))
  obtain ⟨Kφ, hKφ⟩ := exists_lipschitzWith_of_contMDiff hφs hφc
  have hφA : ∀ y, |φ y| ≤ ((1 : ℝ≥0) : ℝ) := fun y ↦ by
    rw [NNReal.coe_one, abs_of_nonneg (hφ0 y)]; exact hφle y
  have hφφL : LipschitzWith (1 * Kφ + 1 * Kφ) (fun y ↦ φ y * φ y) :=
    lipschitzWith_mul_of_abs_le hKφ hKφ hφA hφA
  set ψ : M → ℝ := fun y ↦ φ y * φ y * g y with hψ
  have hψL : LipschitzWith (1 * (0 + 2) + (Ψ * r).toNNReal * (1 * Kφ + 1 * Kφ)) ψ :=
    lipschitzWith_mul_of_abs_le hφφL hgL (A := 1) (B := (Ψ * r).toNNReal)
      (fun y ↦ by
        rw [NNReal.coe_one, abs_of_nonneg (mul_nonneg (hφ0 y) (hφ0 y))]
        exact hφφ1 y)
      (fun y ↦ by rw [Real.coe_toNNReal _ hΨr, abs_of_nonneg (hg0 y)]; exact hgle y)
  have hψc : HasCompactSupport ψ := by
    have : HasCompactSupport (φ * φ * g) := hφc.mul_right.mul_right
    exact this
  have hψsupp : tsupport ψ ⊆ tsupport φ :=
    (tsupport_mul_subset_left (f := fun y ↦ φ y * φ y) (g := g)).trans
      (tsupport_mul_subset_left (f := φ) (g := φ))
  have hψΩ : tsupport ψ ⊆ Ω := hψsupp.trans hφsupp
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ mul_nonneg (mul_nonneg (hφ0 y) (hφ0 y)) (hg0 y)
  -- the Laplacian comparison, summed
  have h1 := neg_integral_inner_rgrad_distFn_le hd₁ hψL hψc hψΩ hψ0
  have h2 := neg_integral_inner_rgrad_distFn_le hd₂ hψL hψc hψΩ hψ0
  have hJ := integral_inner_rgrad_excessFn (q₁ := q₁) (q₂ := q₂) hμ hψL hψc
  -- the pointwise identity `⟪∇e, ∇ψ⟫ = F₂ - F₁`
  set F1 : M → ℝ := fun y ↦ φ y * φ y * ‖rgrad (E := 𝔼 n) e y‖ ^ 2 with hF1
  set F2 : M → ℝ := fun y ↦ 2 * φ y * g y * ⟪rgrad (E := 𝔼 n) e y, rgrad (E := 𝔼 n) φ y⟫
    with hF2
  have hid : ∀ᵐ y ∂μ, ⟪rgrad (E := 𝔼 n) e y, rgrad (E := 𝔼 n) ψ y⟫ = F2 y - F1 y := by
    filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_excessFn q₁ q₂)]
      with y hey
    by_cases hy : y ∈ tsupport φ
    · have hyΩ := hφsupp hy
      have hφd : MDiffAt φ y := (hφs y).mdifferentiableAt (by simp)
      have hcd : MDiffAt (fun z ↦ Ψ * r - e z) y := mdifferentiableAt_const.sub hey
      have hgd : MDiffAt g y := hcd.congr_of_eventuallyEq (hgΩ y hyΩ)
      have hgg : rgrad (E := 𝔼 n) g y = -rgrad (E := 𝔼 n) e y := by
        rw [rgrad_congr_of_eventuallyEq (hgΩ y hyΩ), rgrad_const_sub _ hey]
      have hφφd : MDiffAt (fun z ↦ φ z * φ z) y := hφd.mul hφd
      have hψg : rgrad (E := 𝔼 n) ψ y = (φ y * φ y) • rgrad (E := 𝔼 n) g y +
          g y • rgrad (E := 𝔼 n) (fun z ↦ φ z * φ z) y :=
        rgrad_mul (E := 𝔼 n) (a := fun z ↦ φ z * φ z) (b := g) hφφd hgd
      have hφφg : rgrad (E := 𝔼 n) (fun z ↦ φ z * φ z) y =
          φ y • rgrad (E := 𝔼 n) φ y + φ y • rgrad (E := 𝔼 n) φ y := rgrad_mul hφd hφd
      rw [hψg, hgg, hφφg]
      simp only [hF1, hF2, inner_add_right, inner_smul_right, inner_neg_right,
        real_inner_self_eq_norm_sq]
      ring
    · have hψy : y ∉ tsupport ψ := fun h ↦ hy (hψsupp h)
      simp only [hF1, hF2, rgrad_eq_zero_of_notMem_tsupport hψy,
        rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right, hφz y hy]
      ring
  -- integrability
  have hF1b : ∀ y, |F1 y| ≤ 4 := fun y ↦ by
    have h4 : ‖rgrad (E := 𝔼 n) e y‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hreg y) 2
    have hφφ : φ y * φ y ≤ 1 := hφφ1 y
    rw [abs_of_nonneg (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))]
    calc φ y * φ y * ‖rgrad (E := 𝔼 n) e y‖ ^ 2 ≤ 1 * 2 ^ 2 :=
          mul_le_mul hφφ h4 (sq_nonneg _) zero_le_one
      _ = 4 := by norm_num
  have hF2b : ∀ y, |F2 y| ≤ Ψ := fun y ↦ by
    have hin : |⟪rgrad (E := 𝔼 n) e y, rgrad (E := 𝔼 n) φ y⟫| ≤ 2 * (1 / (4 * r)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hreg y) (hrg y) (norm_nonneg _)
        (by norm_num))
    have hab : |F2 y| = 2 * φ y * g y * |⟪rgrad (E := 𝔼 n) e y, rgrad (E := 𝔼 n) φ y⟫| := by
      simp only [hF2, abs_mul, abs_of_nonneg (hφ0 y), abs_of_nonneg (hg0 y),
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [hab]
    calc 2 * φ y * g y * |⟪rgrad (E := 𝔼 n) e y, rgrad (E := 𝔼 n) φ y⟫|
        ≤ 2 * 1 * (Ψ * r) * (2 * (1 / (4 * r))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hφle y) two_pos.le) (hgle y)
            (hg0 y) (by norm_num)) hin (abs_nonneg _) (by positivity)
      _ = Ψ := by field_simp; ring
  have hF1z : ∀ y, y ∉ tsupport φ → F1 y = 0 := fun y hy ↦ by simp [hF1, hφz y hy]
  have hF2z : ∀ y, y ∉ tsupport φ → F2 y = 0 := fun y hy ↦ by simp [hF2, hφz y hy]
  have hF1m : AEStronglyMeasurable F1 μ :=
    (hφs.continuous.mul hφs.continuous).aestronglyMeasurable.mul
      (aestronglyMeasurable_norm_rgrad_sq e)
  have hF2m : AEStronglyMeasurable F2 μ :=
    (((continuous_const.mul hφs.continuous).mul hgL.continuous).aestronglyMeasurable).mul
      (aestronglyMeasurable_inner_rgrad e φ)
  have hF1i := integrable_of_abs_le_of_tsupport hμ hF1m hF1b hφc hF1z
  have hF2i := integrable_of_abs_le_of_tsupport hμ hF2m hF2b hφc hF2z
  have hJeq : ∫ y, ⟪rgrad (E := 𝔼 n) e y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      ∫ y, F2 y ∂μ - ∫ y, F1 y ∂μ := by
    rw [← integral_sub hF2i hF1i]; exact integral_congr_ae hid
  -- upper bounds by indicators of `Ω`
  have hind : ∀ c : ℝ, Integrable (Ω.indicator fun _ ↦ c) μ := fun c ↦
    (integrableOn_const (C := c) hΩf.ne).integrable_indicator hΩo.measurableSet
  have hF2le : ∫ y, F2 y ∂μ ≤ μ.real Ω * Ψ := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hΩo.measurableSet]
    refine integral_mono hF2i (hind Ψ) fun y ↦ ?_
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]; exact (le_abs_self _).trans (hF2b y)
    · rw [indicator_of_notMem hy, hF2z y fun h ↦ hy (hφsupp h)]
  have hψle : ∫ y, ψ y ∂μ ≤ μ.real Ω * (Ψ * r) := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hΩo.measurableSet]
    refine integral_mono (hψL.continuous.integrable_of_hasCompactSupport hψc) (hind _)
      fun y ↦ ?_
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      calc ψ y = φ y * φ y * g y := rfl
        _ ≤ 1 * (Ψ * r) := mul_le_mul (hφφ1 y) (hgle y)
            (hg0 y) zero_le_one
        _ = Ψ * r := one_mul _
    · rw [indicator_of_notMem hy]
      have : y ∉ tsupport φ := fun h ↦ hy (hφsupp h)
      simp [hψ, hφz y this]
  -- the lower bound by the energy on `B_{16r}`
  have hlow : ∫ y in eball x (ENNReal.ofReal (16 * r)), ‖rgrad (E := 𝔼 n) e y‖ ^ 2 ∂μ ≤
      ∫ y, F1 y ∂μ := by
    calc ∫ y in eball x (ENNReal.ofReal (16 * r)), ‖rgrad (E := 𝔼 n) e y‖ ^ 2 ∂μ
        = ∫ y in eball x (ENNReal.ofReal (16 * r)), F1 y ∂μ := by
          refine setIntegral_congr_fun isOpen_eball.measurableSet fun y hy ↦ ?_
          simp [hF1, hφ1 y (eball_subset_closedEBall hy)]
      _ ≤ ∫ y, F1 y ∂μ := setIntegral_le_integral hF1i
          (Eventually.of_forall fun y ↦ mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
  have hτP := mul_le_mul_of_nonneg_left hψle hτ
  rw [measureReal_def] at hF2le hτP
  nlinarith [hF2le, hτP, hlow, hJeq, hJ, h1, h2]

/-- **Excess energy estimate for far points** (the data of `exists_split_points` /
`IsSplitFrame`): `d(x, q_i) ≥ L r / 2`, `L ≥ 128`, `e ≤ Ψ r` on `B̄_{40r}(x)`,
`Ric ≥ -ε / r²`. -/
theorem setIntegral_norm_rgrad_excessFn_le_of_far (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {ε r L Ψ : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hL : 128 ≤ L) (hΨ : 0 ≤ Ψ)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {x q₁ q₂ : M}
    (hq₁ : L * r / 2 ≤ distFn x q₁) (hq₂ : L * r / 2 ≤ distFn x q₂)
    (he : ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)), excessFn q₁ q₂ y ≤ Ψ * r) :
    ∫ y in eball x (ENNReal.ofReal (16 * r)), ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2 ∂μ ≤
      Ψ * (2 * splitTau n ε L + 1) * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal := by
  have h := setIntegral_norm_rgrad_excessFn_le hμ hr hΨ
    (div_nonneg (splitTau_nonneg hn ε (by linarith)) hr.le)
    (isDistSubsolOn_neg_distFn_of_far hn hμ hε hr hL hRic hq₁)
    (isDistSubsolOn_neg_distFn_of_far hn hμ hε hr hL hRic hq₂)
    (fun y hy ↦ he y ((eball_subset_closedEBall.trans
      (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)))) hy))
  have e : 2 * (splitTau n ε L / r) * r = 2 * splitTau n ε L := by field_simp
  rwa [e] at h

end IntermediateCurvature
