module

public import IntermediateCurvature.Analysis.LipSmoothing

/-!
# Smoothing of Lipschitz functions on `M`: the chart step

**`exists_smooth_approx_chart`**: every point `p` has a relatively compact neighbourhood `W`
(inside any prescribed neighbourhood `O`) such that every Lipschitz `h` with `tsupport h ⊆ W` is
approximated by smooth functions with compact support in `O`, uniformly and with
`∫ ‖∇β - ∇h‖² ≤ δ`, preserving signs.

Proof: in a good chart ball `B(c, ρ)` at `p` (metric within a factor `2` of `g_p`), `h ∘ φ⁻¹`
extended by `0` is a Lipschitz function `H` on `ℝⁿ` (`exists_chartRep`); the lifts of its
mollifications `lipMollify k H` converge uniformly, and their gradients converge a.e. with a
uniform bound (`norm_rgrad_sub_le_chart`, `ae_tendsto_fderiv_lipMollify`), so dominated
convergence applies.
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The chart representative of a Lipschitz function supported in `φ⁻¹(B(c, ρ/2))`. -/
theorem exists_chartRep {p : M} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target)
    (hmet : ∀ a ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ, ∀ v : 𝔼 n,
      chartMetric p a v v ≤ 2 * cutNorm p v ^ 2)
    {h : M → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) (hhc : HasCompactSupport h)
    (hhW : tsupport h ⊆ (chartAt (𝔼 n) p).source ∩
      extChartAt 𝓘(ℝ, 𝔼 n) p ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) (ρ / 2)) :
    ∃ H : (𝔼 n) → ℝ, (∃ L : ℝ≥0, LipschitzWith L H) ∧
      (∀ y ∈ (chartAt (𝔼 n) p).source, h y = H (extChartAt 𝓘(ℝ, 𝔼 n) p y)) ∧
      (∀ y ∉ (chartAt (𝔼 n) p).source, h y = 0) ∧
      (∀ a, ρ / 2 < dist a (extChartAt 𝓘(ℝ, 𝔼 n) p p) → H a = 0) ∧
      ((∀ y, 0 ≤ h y) → ∀ a, 0 ≤ H a) := by
  classical
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set c := φ p with hc
  set H : (𝔼 n) → ℝ := fun a ↦ if a ∈ ball c ρ then h (φ.symm a) else 0 with hHdef
  have hsrc : ∀ y, y ∈ (chartAt (𝔼 n) p).source ↔ y ∈ φ.source := fun y ↦ by
    rw [hφ, extChartAt_source]
  have h0 : ∀ y, y ∉ (chartAt (𝔼 n) p).source ∩ φ ⁻¹' ball c (ρ / 2) → h y = 0 :=
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hhW h')
  have hHz : ∀ a, ρ / 2 < dist a c → H a = 0 := by
    intro a ha
    simp only [hHdef]
    split_ifs with hab
    · refine h0 _ fun hm ↦ ?_
      have hm2 := hm.2
      rw [mem_preimage, φ.right_inv (hsub hab), mem_ball] at hm2
      exact absurd hm2 (not_lt.2 ha.le)
    · rfl
  obtain ⟨B, hB⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨K', hK', hK'v⟩ := exists_tnorm_le (E := 𝔼 n) (M := M) p
  have hin : ∀ a ∈ ball c ρ, ∀ b ∈ ball c ρ, |H a - H b| ≤ K * √2 * K' * dist a b := by
    intro a ha b hb
    simp only [hHdef, ha, hb, ↓reduceIte]
    have hd := edist_extChartAt_symm_le hsub (fun a ha v ↦ hmet a ha v) ha hb
    have h1 : ENNReal.ofReal |h (φ.symm a) - h (φ.symm b)| ≤
        ENNReal.ofReal (K * (√2 * cutNorm p (b - a))) := by
      rw [← Real.dist_eq, ← edist_dist, ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (hh.edist_le_mul _ _).trans (by gcongr)
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (cutNorm_nonneg _ _)))).1 h1
    calc |h (φ.symm a) - h (φ.symm b)| ≤ K * (√2 * cutNorm p (b - a)) := h2
      _ ≤ K * (√2 * (K' * ‖b - a‖)) := by gcongr; exact hK'v _
      _ = K * √2 * K' * dist a b := by rw [dist_comm, dist_eq_norm]; ring
  set L : ℝ := max (K * √2 * K') (2 * B / ρ) with hL
  have hL0 : 0 ≤ L := le_max_of_le_left (by positivity)
  have hout : ∀ a b, a ∈ ball c ρ → b ∉ ball c ρ → |H a - H b| ≤ L * dist a b := by
    intro a b ha hb
    have hHb : H b = 0 := by simp only [hHdef, hb, ↓reduceIte]
    rw [hHb, sub_zero]
    by_cases hac : dist a c ≤ ρ / 2
    · have hbc : ρ ≤ dist b c := not_lt.1 hb
      have hab : ρ / 2 ≤ dist a b := by linarith [dist_triangle b a c, dist_comm a b]
      have hHa : |H a| ≤ B := by
        simp only [hHdef, ha, ↓reduceIte]; exact (Real.norm_eq_abs _ ▸ hB _)
      have hB0 : 0 ≤ B := (abs_nonneg _).trans hHa
      calc |H a| ≤ B := hHa
        _ = 2 * B / ρ * (ρ / 2) := by field_simp
        _ ≤ L * dist a b := mul_le_mul (le_max_right _ _) hab (by positivity) hL0
    · rw [hHz a (not_le.1 hac), abs_zero]; positivity
  refine ⟨H, ⟨⟨L, hL0⟩, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩, fun y hy ↦ ?_, fun y hy ↦ ?_,
    hHz, fun hnn a ↦ ?_⟩
  · rw [Real.dist_eq]
    show |H a - H b| ≤ L * dist a b
    by_cases ha : a ∈ ball c ρ <;> by_cases hb : b ∈ ball c ρ
    · exact (hin a ha b hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · exact hout a b ha hb
    · rw [abs_sub_comm, dist_comm]; exact hout b a hb ha
    · simp only [hHdef, ha, hb, ↓reduceIte, sub_zero, abs_zero]; positivity
  · have hy' := (hsrc y).1 hy
    by_cases hyB : φ y ∈ ball c ρ
    · simp only [hHdef, hyB, ↓reduceIte, φ.left_inv hy']
    · simp only [hHdef, hyB, ↓reduceIte]
      exact h0 y fun hm ↦ hyB (ball_subset_ball (by linarith) hm.2)
  · exact h0 y fun hm ↦ hy hm.1
  · simp only [hHdef]; split_ifs
    · exact hnn _
    · exact le_rfl

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Smoothing in a chart.** Every point has a relatively compact neighbourhood `W` inside `O`
on which Lipschitz functions supported in `W` are approximated by smooth functions with compact
support in `O`: uniformly, with sign preserved, and with `∫ ‖∇β - ∇h‖² ≤ δ`. -/
theorem exists_smooth_approx_chart (hμ : IsRiemannianVolume n M μ) (p : M) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ (∃ C : Set M, IsCompact C ∧ W ⊆ C) ∧
      ∀ (h : M → ℝ) (K : ℝ≥0), LipschitzWith K h → tsupport h ⊆ W → ∀ δ : ℝ, 0 < δ →
        ∃ β : M → ℝ, CMDiff ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ O ∧
          (∀ y, |β y - h y| ≤ δ) ∧ ((∀ y, 0 ≤ h y) → ∀ y, 0 ≤ β y) ∧
          Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) h y‖ ^ 2) μ ∧
          ∫ y, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) h y‖ ^ 2 ∂μ ≤ δ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨ρ, hρ, hsub, hO', hmet⟩ := exists_ball_chart_good (E := 𝔼 n) p hO
  obtain ⟨K₀, hK₀, hK₀v⟩ := exists_norm_le_norm_tangentSpace (E := 𝔼 n) (M := M) p
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set c := φ p with hc
  have hsrc : ∀ y, y ∈ (chartAt (𝔼 n) p).source ↔ y ∈ φ.source := fun y ↦ by
    rw [hφ, extChartAt_source]
  set W := (chartAt (𝔼 n) p).source ∩ φ ⁻¹' ball c (ρ / 2) with hW
  have hWo : IsOpen W := by
    have := (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) (isOpen_ball (x := c) (ε := ρ / 2))
    rwa [extChartAt_source] at this
  set r : ℝ := 3 * ρ / 4 with hr
  set S := φ.symm '' closedBall c r with hS
  have hrsub : closedBall c r ⊆ ball c ρ := closedBall_subset_ball (by linarith)
  have hSc : IsCompact S := isCompact_chart_image p (hrsub.trans hsub)
  have hWS : W ⊆ S := fun y hy ↦
    ⟨φ y, ball_subset_closedBall (ball_subset_ball (by linarith) hy.2),
      φ.left_inv ((hsrc y).1 hy.1)⟩
  have hSO : S ⊆ O := by rintro _ ⟨a, ha, rfl⟩; exact hO' a (hrsub ha)
  have hSsrc : ∀ y ∈ S, y ∈ (chartAt (𝔼 n) p).source ∧ φ y ∈ ball c ρ := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(hsrc _).2 (φ.map_target (hsub (hrsub ha))), ?_⟩
    rw [φ.right_inv (hsub (hrsub ha))]; exact hrsub ha
  refine ⟨W, hWo, ⟨mem_chart_source _ p, mem_ball_self (by positivity)⟩, ⟨S, hSc, hWS⟩, ?_⟩
  intro h K hh hhW δ hδ
  have hhc : HasCompactSupport h := hSc.of_isClosed_subset (isClosed_tsupport _) (hhW.trans hWS)
  obtain ⟨H, ⟨L, hHL⟩, hHeq, hH0, hHz, hHnn⟩ :=
    exists_chartRep hρ hsub (fun a ha v ↦ (hmet a ha v).1) hh hhc hhW
  set β : ℕ → M → ℝ := fun k ↦ chartLift p (lipMollify k H) with hβ
  have hR : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev : ∀ᶠ k : ℕ in atTop, 2 / ((k : ℝ) + 2) ≤ ρ / 4 :=
    ((tendsto_order.1 hR).2 _ (by positivity)).mono fun k hk ↦ hk.le
  have hspec : ∀ k : ℕ, 2 / ((k : ℝ) + 2) ≤ ρ / 4 → CMDiff ∞ (β k) ∧ tsupport (β k) ⊆ S :=
    fun k hk ↦ chartLift_spec p (contDiff_lipMollify k hHL.continuous) (hrsub.trans hsub)
      fun a ha ↦ lipMollify_eq_zero k hHL.continuous hHz (by linarith)
  have hhS : tsupport h ⊆ S := hhW.trans hWS
  -- the gradient differences
  set F : ℕ → M → ℝ := fun k y ↦ ‖rgrad (E := 𝔼 n) (β k) y - rgrad (E := 𝔼 n) h y‖ ^ 2 with hF
  have hkey : ∀ k y, y ∈ S → DifferentiableAt ℝ H (φ y) →
      ‖rgrad (E := 𝔼 n) (β k) y - rgrad (E := 𝔼 n) h y‖ ≤
        √2 * K₀ * ‖fderiv ℝ (lipMollify k H) (φ y) - fderiv ℝ H (φ y)‖ := by
    intro k y hy hd
    obtain ⟨hys, hyB⟩ := hSsrc y hy
    have hso := (chartAt (𝔼 n) p).open_source.mem_nhds hys
    refine norm_rgrad_sub_le_chart (fun a ha v ↦ (hmet a ha v).2) hK₀.le hK₀v hys hyB
      (((contDiff_lipMollify k hHL.continuous).differentiable (by simp)) _) hd ?_ ?_
    · filter_upwards [hso] with z hz using chartLift_of_mem _ hz
    · filter_upwards [hso] with z hz using hHeq z hz
  have hzero : ∀ k : ℕ, 2 / ((k : ℝ) + 2) ≤ ρ / 4 → ∀ y ∉ S, F k y = 0 := by
    intro k hk y hy
    simp only [hF, rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hy ((hspec k hk).2 h')),
      rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hy (hhS h')), sub_zero, norm_zero]
    norm_num
  have hae : ∀ᵐ y ∂μ, y ∈ φ.source → DifferentiableAt ℝ H (φ y) ∧
      Tendsto (fun k ↦ fderiv ℝ (lipMollify k H) (φ y)) atTop (𝓝 (fderiv ℝ H (φ y))) := by
    refine PDE.ae_source_of_ae_chart hμ p ?_
    filter_upwards [hHL.ae_differentiableAt (μ := volume), ae_tendsto_fderiv_lipMollify hHL]
      with u h1 h2 hut
    rw [φ.right_inv hut]; exact ⟨h1, h2⟩
  set bnd : M → ℝ := S.indicator fun _ ↦ (√2 * K₀ * (2 * L)) ^ 2 with hbnd
  have hbndi : Integrable bnd μ :=
    (integrableOn_const hSc.measure_lt_top.ne).integrable_indicator hSc.measurableSet
  have hFb : ∀ k : ℕ, 2 / ((k : ℝ) + 2) ≤ ρ / 4 → ∀ᵐ y ∂μ, ‖F k y‖ ≤ bnd y := by
    intro k hk
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hyS : y ∈ S
    · rw [hbnd, indicator_of_mem hyS]
      have hd := (hy ((hsrc y).1 (hSsrc y hyS).1)).1
      refine pow_le_pow_left₀ (norm_nonneg _) ((hkey k y hyS hd).trans ?_) 2
      gcongr
      exact (norm_sub_le _ _).trans (by
        linarith [norm_fderiv_lipMollify_le k hHL (φ y), norm_fderiv_le_of_lipschitz ℝ hHL
          (x₀ := φ y)])
    · rw [hzero k hk y hyS, hbnd, indicator_of_notMem hyS]
  have hFm : ∀ k, AEStronglyMeasurable (F k) μ := fun k ↦
    aestronglyMeasurable_norm_rgrad_sub_sq _ _
  have hlim : Tendsto (fun k ↦ ∫ y, F k y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := F) (f := fun _ ↦ (0 : ℝ)) bnd (Eventually.of_forall hFm)
      (hev.mono fun k hk ↦ hFb k hk) hbndi ?_
    · simpa using h
    filter_upwards [hae] with y hy
    by_cases hyS : y ∈ S
    · have hy' := hy ((hsrc y).1 (hSsrc y hyS).1)
      have hup : Tendsto (fun k ↦ (√2 * K₀ *
          ‖fderiv ℝ (lipMollify k H) (φ y) - fderiv ℝ H (φ y)‖) ^ 2) atTop (𝓝 0) := by
        have := ((tendsto_iff_norm_sub_tendsto_zero.1 hy'.2).const_mul (√2 * K₀)).pow 2
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun k ↦ by positivity) fun k ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hkey k y hyS hy'.1) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk using (hzero k hk y hyS).symm
  have hLk : Tendsto (fun k : ℕ ↦ (L : ℝ) * (2 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using hR.const_mul (L : ℝ)
  obtain ⟨k, hk1, hk2, hk3⟩ := (((tendsto_order.1 hlim).2 δ hδ).and
    ((((tendsto_order.1 hLk).2 δ hδ)).and hev)).exists
  obtain ⟨hβs, hβS⟩ := hspec k hk3
  refine ⟨β k, hβs, hSc.of_isClosed_subset (isClosed_tsupport _) hβS, hβS.trans hSO,
    fun y ↦ ?_, fun hnn y ↦ ?_, ?_, hk1.le⟩
  · show |chartLift p (lipMollify k H) y - h y| ≤ δ
    by_cases hy : y ∈ (chartAt (𝔼 n) p).source
    · rw [chartLift_of_mem _ hy, hHeq y hy]
      exact (abs_lipMollify_sub_le k hHL _).trans hk2.le
    · simp only [chartLift, hy, ↓reduceIte, hH0 y hy, sub_zero, abs_zero]; exact hδ.le
  · simp only [hβ, chartLift]; split_ifs
    · exact lipMollify_nonneg k (hHnn hnn) _
    · exact le_rfl
  · exact hbndi.mono' (hFm k) (hFb k hk3)

/-! ### Gluing -/

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Products of bounded Lipschitz functions are Lipschitz. -/
theorem lipschitzWith_mul_of_abs_le {X : Type*} [PseudoEMetricSpace X] {f g : X → ℝ}
    {K₁ K₂ A B : ℝ≥0} (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g)
    (hfA : ∀ x, |f x| ≤ A) (hgB : ∀ x, |g x| ≤ B) :
    LipschitzWith (A * K₂ + B * K₁) (fun x ↦ f x * g x) := by
  intro x y
  have h1 := hf x y
  have h2 := hg x y
  have hpt : |f x * g x - f y * g y| ≤ A * |g x - g y| + B * |f x - f y| := by
    have : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hfA x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hgB y) (abs_nonneg _))
  calc edist (f x * g x) (f y * g y) = ENNReal.ofReal |f x * g x - f y * g y| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (A * |g x - g y| + B * |f x - f y|) := ENNReal.ofReal_le_ofReal hpt
    _ = A * edist (g x) (g y) + B * edist (f x) (f y) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul A.coe_nonneg,
          ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    _ ≤ A * (K₂ * edist x y) + B * (K₁ * edist x y) :=
        by gcongr
    _ = ((A * K₂ + B * K₁ : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring

omit [MeasurableSpace M] [BorelSpace M] in
/-- Smooth functions with compact support are Lipschitz. -/
theorem exists_lipschitzWith_of_contMDiff {f : M → ℝ} (hf : CMDiff ∞ f)
    (hfc : HasCompactSupport f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_mvfderiv (E := 𝔼 n) (hf.of_le (by simp)) hfc
  exact ⟨⟨B, hB0⟩, lipschitzWith_of_norm_rgrad_le (hf.of_le (by simp))
    fun y ↦ norm_rgrad_le_of_forall hB0 (hB y)⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Gradient of a finite sum at a point where every summand is differentiable. -/
theorem rgrad_finset_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {y : M}
    (hf : ∀ i ∈ s, MDiffAt (f i) y) :
    rgrad (E := 𝔼 n) (∑ i ∈ s, f i) y = ∑ i ∈ s, rgrad (E := 𝔼 n) (f i) y ∧
      MDiffAt (∑ i ∈ s, f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rgrad_eq_zero_of_notMem_tsupport (by simp), mdifferentiableAt_const⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PDE.rgrad_add hfa h2, h1]
    exact ⟨rfl, hfa.add h2⟩

/-- **Smoothing of compactly supported Lipschitz functions** (L1): uniform approximation by test
functions on `V`, preserving signs, with `∫ ‖∇β - ∇f‖² ≤ δ`. -/
theorem exists_smooth_approx_lipschitz_of_tsupport (hμ : IsRiemannianVolume n M μ) {K : ℝ≥0}
    {f : M → ℝ} (hf : LipschitzWith K f) (hfc : HasCompactSupport f) {V : Set M}
    (hV : IsOpen V) (hfV : tsupport f ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : M → ℝ, PDE.IsTestFnOn (𝔼 n) V β ∧ (∀ y, |β y - f y| ≤ δ) ∧
      ((∀ y, 0 ≤ f y) → ∀ y, 0 ≤ β y) ∧
      Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f y‖ ^ 2) μ ∧
      ∫ y, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f y‖ ^ 2 ∂μ ≤ δ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  choose W hWo hpW hWC happ using fun p : V ↦ exists_smooth_approx_chart hμ p.1 (hV.mem_nhds p.2)
  obtain ⟨t, ht⟩ := hfc.elim_finite_subcover (fun p : V ↦ W p) (fun p ↦ hWo p)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hfV hy⟩, hpW _⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, 𝔼 n) (isClosed_tsupport f)
    (fun i : t ↦ W i.1) (fun i ↦ hWo _) fun y hy ↦ by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hfB : ∀ y, |f y| ≤ B.toNNReal := fun y ↦ (Real.norm_eq_abs _ ▸ hB y).trans (Real.le_coe_toNNReal _)
  -- the pieces `χ_i f`
  set g : t → M → ℝ := fun i y ↦ χ i y * f y with hg
  have hχc : ∀ i : t, HasCompactSupport (χ i) := fun i ↦ by
    obtain ⟨C, hC, hWC'⟩ := hWC i.1
    exact hC.of_isClosed_subset (isClosed_tsupport _) ((hχ i).trans hWC')
  have hglip : ∀ i : t, ∃ L : ℝ≥0, LipschitzWith L (g i) := fun i ↦ by
    obtain ⟨Kχ, hKχ⟩ := exists_lipschitzWith_of_contMDiff (χ i).contMDiff (hχc i)
    exact ⟨_, lipschitzWith_mul_of_abs_le hKχ hf (A := 1) (B := B.toNNReal)
      (fun y ↦ by rw [abs_of_nonneg (χ.nonneg i y)]; exact_mod_cast χ.le_one i y) hfB⟩
  have hgW : ∀ i : t, tsupport (g i) ⊆ W i.1 := fun i ↦
    (tsupport_mul_subset_left (f := χ i) (g := f)).trans (hχ i)
  have hgsum : ∀ y, ∑ i, g i y = f y := by
    intro y
    by_cases hy : y ∈ tsupport f
    · simp only [hg, ← Finset.sum_mul]
      rw [← finsum_eq_sum_of_fintype, χ.sum_eq_one hy, one_mul]
    · simp [hg, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (Finset.univ : Finset t).card = N := ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ / ((N : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hNδ : (N : ℝ) * δ' ≤ δ := by
    rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((N : ℝ) - 1), hδ.le]
  have hNNδ : (N : ℝ) * (N * δ') ≤ δ := by
    rw [hδ', mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hδ.le]
  have hsumδ : ∑ _i : t, δ' = N * δ' := by rw [Finset.sum_const, nsmul_eq_mul, hN]
  choose L hL using hglip
  choose β hβs hβc hβO hβu hβn hβi hβL using fun i : t ↦
    happ i.1 (g i) (L i) (hL i) (hgW i) δ' hδ'0
  refine ⟨∑ i, β i, ?_, fun y ↦ ?_, fun hnn y ↦ ?_, ?_⟩
  · exact (PDE.mTestSubmodule (𝔼 n) V).sum_mem fun i _ ↦ ⟨hβs i, hβc i, hβO i⟩
  · rw [Finset.sum_apply, ← hgsum y, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |β i y - g i y| ≤ ∑ _i : t, δ' := Finset.sum_le_sum fun i _ ↦ hβu i y
      _ ≤ δ := hsumδ ▸ hNδ
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hβn i (fun z ↦ mul_nonneg (χ.nonneg i z) (hnn z)) y
  -- the gradient estimate
  have hfeq : f = ∑ i, g i := funext fun y ↦ by rw [Finset.sum_apply, hgsum]
  have hdiff : ∀ᵐ y ∂μ, ∀ i : t, MDiffAt (g i) y :=
    ae_all_iff.2 fun i ↦ ae_mdifferentiableAt_of_lipschitzWith hμ (hL i)
  have hpt : ∀ᵐ y ∂μ, ‖rgrad (E := 𝔼 n) (∑ i, β i) y - rgrad (E := 𝔼 n) f y‖ ^ 2 ≤
      N * ∑ i, ‖rgrad (E := 𝔼 n) (β i) y - rgrad (E := 𝔼 n) (g i) y‖ ^ 2 := by
    filter_upwards [hdiff] with y hy
    have e1 := (rgrad_finset_sum (n := n) Finset.univ (f := β) (y := y) fun i _ ↦
      ((hβs i) y).mdifferentiableAt (by simp)).1
    have e2 := (rgrad_finset_sum (n := n) Finset.univ (f := g) (y := y) fun i _ ↦ hy i).1
    rw [hfeq, e1, e2, ← Finset.sum_sub_distrib]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    rw [← hN]; exact sq_sum_le_card_mul_sum_sq
  have hRi : Integrable (fun y ↦ (N : ℝ) *
      ∑ i, ‖rgrad (E := 𝔼 n) (β i) y - rgrad (E := 𝔼 n) (g i) y‖ ^ 2) μ :=
    (integrable_finsetSum _ fun i _ ↦ hβi i).const_mul _
  refine ⟨hRi.mono' (aestronglyMeasurable_norm_rgrad_sub_sq _ _) ?_, ?_⟩
  · filter_upwards [hpt] with y hy
    rwa [Real.norm_of_nonneg (by positivity)]
  calc ∫ y, ‖rgrad (E := 𝔼 n) (∑ i, β i) y - rgrad (E := 𝔼 n) f y‖ ^ 2 ∂μ
      ≤ ∫ y, (N : ℝ) * ∑ i, ‖rgrad (E := 𝔼 n) (β i) y - rgrad (E := 𝔼 n) (g i) y‖ ^ 2 ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity) hRi hpt
    _ = N * ∑ i, ∫ y, ‖rgrad (E := 𝔼 n) (β i) y - rgrad (E := 𝔼 n) (g i) y‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hβi i]
    _ ≤ N * ∑ _i : t, δ' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hβL i) (Nat.cast_nonneg _)
    _ ≤ δ := hsumδ ▸ hNNδ

end IntermediateCurvature
