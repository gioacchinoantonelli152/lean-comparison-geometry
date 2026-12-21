module

public import IntermediateCurvature.Analysis.WeakMaxPrinciple3

/-!
# Calculus of `H¹₀` limits

For `PDE.IsH10Limit μ U v` (`v` is an `H¹(U)`-limit of test functions on `U`):
* `PDE.IsH10Limit.exists_test`: a test function `δ`-close in both `L²(U)` norms;
* linearity: `PDE.IsH10Limit.add`, `.sub`, `.const_smul` (`.neg` is in `WeakMaxPrinciple3`);
* `PDE.IsH10Limit.integrableOn_norm_rgrad_sq`, `PDE.IsH10Limit.integrableOn`: `∇v ∈ L²(U)`,
  `v ∈ L¹(U)`;
* **`PDE.IsH10Limit.setIntegral_inner_rgrad_eq`**: pairing with a solution of `Δu = c`,
  `∫_U ⟪∇v, ∇u⟫ = -c ∫_U v`;
* **`PDE.IsH10Limit.abs_setIntegral_inner_rgrad_le`**: a bound
  `|∫⟪∇b, ∇φ⟫| ≤ A ∫|φ| + ∫ G ‖∇φ‖` on test functions passes to `H¹₀` limits in Young form.
All limit passages are done with one approximant at a time and `le_of_forall_sqrt`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Real inequalities -/

/-- Young's inequality for an absolute value: `|a| ≤ (a² / s + s) / 2`. -/
theorem abs_le_young (a : ℝ) {s : ℝ} (hs : 0 < s) : |a| ≤ (a ^ 2 / s + s) / 2 := by
  have h := sq_nonneg (|a| - s)
  have e : (a ^ 2 / s + s) / 2 - |a| = (|a| - s) ^ 2 / (2 * s) := by
    field_simp
    rw [sub_sq, sq_abs]
    ring
  have := div_nonneg h (by positivity : (0 : ℝ) ≤ 2 * s)
  linarith

/-- Two reals that are `√δ`-close for every `δ ∈ (0, 1]` are equal. -/
theorem eq_of_forall_sqrt {x y D : ℝ} (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |x - y| ≤ √δ * D) :
    x = y := by
  have h1 : x ≤ y := le_of_forall_sqrt (D := D) fun δ h0 h1 ↦ by
    have := h δ h0 h1; linarith [le_abs_self (x - y)]
  have h2 : y ≤ x := le_of_forall_sqrt (D := D) fun δ h0 h1 ↦ by
    have := h δ h0 h1; linarith [neg_abs_le (x - y)]
  linarith

/-- `δ / √δ + √δ m = √δ (1 + m)`. -/
theorem div_sqrt_add_sqrt_mul (δ m : ℝ) : δ / √δ + √δ * m = √δ * (1 + m) := by
  rw [Real.div_sqrt]; ring

/-- `δ ≤ √δ` for `δ ∈ [0, 1]`. -/
theorem le_sqrt_self_of_le_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : δ ≤ √δ := by
  have hs : √δ ≤ 1 := Real.sqrt_le_one.2 h1
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg δ]

/-- `∫_S |F| ≤ √δ (1 + μ(S)) / 2` when `∫_S F² ≤ δ` (`0 < δ`, `μ S < ∞`). -/
theorem setIntegral_abs_le_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
    {S : Set X} (hS : μ S < ⊤) (hF2 : IntegrableOn (fun y ↦ F y ^ 2) S μ)
    {δ : ℝ} (hδ : 0 < δ) (hFδ : ∫ y in S, F y ^ 2 ∂μ ≤ δ) :
    ∫ y in S, |F y| ∂μ ≤ √δ * (1 + μ.real S) / 2 := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hc : IntegrableOn (fun _ : X ↦ √δ) S μ := integrableOn_const hS.ne
  calc ∫ y in S, |F y| ∂μ ≤ ∫ y in S, (F y ^ 2 / √δ + √δ) / 2 ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _)
          (((hF2.div_const _).add hc).div_const 2)
          (Eventually.of_forall fun y ↦ abs_le_young (F y) hs)
    _ = ((∫ y in S, F y ^ 2 ∂μ) / √δ + √δ * μ.real S) / 2 := by
        rw [integral_div, integral_add (hF2.div_const _) hc, integral_div, setIntegral_const,
          smul_eq_mul]
        ring
    _ ≤ (δ / √δ + √δ * μ.real S) / 2 := by gcongr
    _ = √δ * (1 + μ.real S) / 2 := by rw [div_sqrt_add_sqrt_mul]

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### Measurability and integrability helpers -/

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem aestronglyMeasurable_norm_rgrad (f : M → ℝ) {ν : Measure M} :
    AEStronglyMeasurable (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖) ν :=
  (Real.continuous_sqrt.comp_aestronglyMeasurable
    (aestronglyMeasurable_norm_rgrad_sq (n := n) f)).congr
    (Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _))

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- `⟪∇f, ∇g⟫ ∈ L¹(S)` when `∇f, ∇g ∈ L²(S)`. -/
theorem integrableOn_inner_rgrad_of_sq {f g : M → ℝ} {S : Set M}
    (hf : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ ^ 2) S μ)
    (hg : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y‖ ^ 2) S μ) :
    IntegrableOn (fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) g y⟫) S μ := by
  refine Integrable.mono' ((hf.add hg).div_const 2) (aestronglyMeasurable_inner_rgrad f g)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have := abs_inner_le_sq (rgrad (E := 𝔼 n) f y) (rgrad (E := 𝔼 n) g y) one_pos
  simp only [Pi.add_apply]
  linarith

/-- Test functions have square-integrable gradients. -/
theorem PDE.IsTestFnOn.integrable_norm_rgrad_sq (hμ : IsRiemannianVolume n M μ) {U : Set M}
    {φ : M → ℝ} (hφ : PDE.IsTestFnOn (𝔼 n) U φ) :
    Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) φ y‖ ^ 2) μ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contMDiff hφ.1 hφ.2.1
  exact integrable_norm_rgrad_sq_of_lipschitzWith hμ hK hφ.2.1

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
/-- Integrals of functions vanishing off `tsupport φ ⊆ U` are integrals over `U`. -/
theorem integral_eq_setIntegral_of_tsupport {U : Set M} {φ F : M → ℝ} (hφU : tsupport φ ⊆ U)
    (hF : ∀ y, y ∉ tsupport φ → F y = 0) : ∫ y, F y ∂μ = ∫ y in U, F y ∂μ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hF y fun h ↦ hy (hφU h)).symm

/-! ### Approximants -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
/-- A test function `δ`-close to an `H¹₀` limit. -/
theorem PDE.IsH10Limit.exists_test {U : Set M} {v : M → ℝ} (h : PDE.IsH10Limit (n := n) μ U v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : M → ℝ, PDE.IsTestFnOn (𝔼 n) U φ ∧ IntegrableOn (fun y ↦ (φ y - v y) ^ 2) U μ ∧
      IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) v y‖ ^ 2) U μ ∧
      ∫ y in U, (φ y - v y) ^ 2 ∂μ ≤ δ ∧
      ∫ y in U, ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) v y‖ ^ 2 ∂μ ≤ δ := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨k, hk⟩ := ((h4.eventually (gt_mem_nhds hδ)).and (h5.eventually (gt_mem_nhds hδ))).exists
  exact ⟨φ k, h1 k, h2 k, h3 k, hk.1.le, hk.2.le⟩

/-- `∇v ∈ L²(U)` for an `H¹₀` limit `v`. -/
theorem PDE.IsH10Limit.integrableOn_norm_rgrad_sq (hμ : IsRiemannianVolume n M μ) {U : Set M}
    {v : M → ℝ} (h : PDE.IsH10Limit (n := n) μ U v) :
    IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) v y‖ ^ 2) U μ := by
  obtain ⟨φ, hφ, -, hi, -, -⟩ := h.exists_test one_pos
  refine Integrable.mono' (((hφ.integrable_norm_rgrad_sq hμ).integrableOn.const_mul 2).add
    (hi.const_mul 2)) (aestronglyMeasurable_norm_rgrad_sq v) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := norm_sq_le_of_sub (rgrad (E := 𝔼 n) v y) (rgrad (E := 𝔼 n) φ y) one_pos
  rw [norm_sub_rev] at this
  simp only [Pi.add_apply]
  linarith

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
/-- `v ∈ L²(U)` and `v ∈ L¹(U)` for an `H¹₀` limit continuous on `U` (`μ U < ∞`). -/
theorem PDE.IsH10Limit.integrableOn (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {v : M → ℝ} (hv : ContinuousOn v U)
    (h : PDE.IsH10Limit (n := n) μ U v) :
    IntegrableOn (fun y ↦ v y ^ 2) U μ ∧ IntegrableOn v U μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUf : μ U < ⊤ := (hUc.measure_lt_top).trans_le' (measure_mono subset_closure)
  obtain ⟨φ, hφ, h2, -, -, -⟩ := h.exists_test one_pos
  have hφc2 : HasCompactSupport (fun y ↦ φ y ^ 2) :=
    hφ.2.1.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ2 : Integrable (fun y ↦ φ y ^ 2) μ :=
    (hφ.1.continuous.pow 2).integrable_of_hasCompactSupport hφc2
  have hm : AEStronglyMeasurable v (μ.restrict U) := hv.aestronglyMeasurable hU.measurableSet
  have hsq : IntegrableOn (fun y ↦ v y ^ 2) U μ := by
    refine Integrable.mono' ((hφ2.integrableOn.const_mul 2).add (h2.const_mul 2))
      (hm.pow 2) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (φ y + (φ y - v y)), sq_nonneg (φ y - 2 * (φ y - v y))]
  refine ⟨hsq, Integrable.mono' ((hsq.add (integrableOn_const (C := (1 : ℝ)) hUf.ne)).div_const 2) hm
    (Eventually.of_forall fun y ↦ ?_)⟩
  have := abs_le_young (v y) one_pos
  simp only [Real.norm_eq_abs, Pi.add_apply, div_one] at this ⊢
  linarith

/-! ### Linearity -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
theorem PDE.IsH10Limit.const_smul {U : Set M} {v : M → ℝ} (h : PDE.IsH10Limit (n := n) μ U v)
    (c : ℝ) : PDE.IsH10Limit (n := n) μ U (fun y ↦ c * v y) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  have p1 : ∀ k y, (c * φ k y - c * v y) ^ 2 = c ^ 2 * (φ k y - v y) ^ 2 := fun k y ↦ by ring
  have p2 : ∀ k y, ‖rgrad (E := 𝔼 n) (fun z ↦ c * φ k z) y -
      rgrad (E := 𝔼 n) (fun z ↦ c * v z) y‖ ^ 2 =
      c ^ 2 * ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y‖ ^ 2 := fun k y ↦ by
    rw [rgrad_const_mul, rgrad_const_mul, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  refine ⟨fun k z ↦ c * φ k z, fun k ↦ (h1 k).const_smul c, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · simp only [p1]; exact (h2 k).const_mul _
  · simp only [p2]; exact (h3 k).const_mul _
  · simp only [p1, integral_const_mul]
    simpa using h4.const_mul (c ^ 2)
  · simp only [p2, integral_const_mul]
    simpa using h5.const_mul (c ^ 2)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem PDE.IsH10Limit.add {U : Set M} (hU : IsOpen U) {v w : M → ℝ}
    (hv : PDE.IsH10Limit (n := n) μ U v) (hw : PDE.IsH10Limit (n := n) μ U w)
    (hvc : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 v U) (hwc : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 w U) :
    PDE.IsH10Limit (n := n) μ U (fun y ↦ v y + w y) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨ψ, k1, k2, k3, k4, k5⟩ := hw
  have hdv : ∀ y ∈ U, MDiffAt v y := fun y hy ↦
    (hvc.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hdw : ∀ y ∈ U, MDiffAt w y := fun y hy ↦
    (hwc.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hgr : ∀ k, ∀ y ∈ U, rgrad (E := 𝔼 n) (fun z ↦ φ k z + ψ k z) y -
      rgrad (E := 𝔼 n) (fun z ↦ v z + w z) y =
      (rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y) +
        (rgrad (E := 𝔼 n) (ψ k) y - rgrad (E := 𝔼 n) w y) := fun k y hy ↦ by
    have e1 := PDE.rgrad_add (E := 𝔼 n) ((h1 k).mdifferentiableAt y) ((k1 k).mdifferentiableAt y)
    have e2 := PDE.rgrad_add (E := 𝔼 n) (hdv y hy) (hdw y hy)
    simp only [Pi.add_def] at e1 e2
    rw [e1, e2]; abel
  have hb1 : ∀ k, ∀ y ∈ U, ((φ k y + ψ k y) - (v y + w y)) ^ 2 ≤
      2 * (φ k y - v y) ^ 2 + 2 * (ψ k y - w y) ^ 2 := fun k y _ ↦ by
    nlinarith [sq_nonneg ((φ k y - v y) - (ψ k y - w y))]
  have hb2 : ∀ k, ∀ y ∈ U, ‖rgrad (E := 𝔼 n) (fun z ↦ φ k z + ψ k z) y -
      rgrad (E := 𝔼 n) (fun z ↦ v z + w z) y‖ ^ 2 ≤
      2 * ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y‖ ^ 2 +
        2 * ‖rgrad (E := 𝔼 n) (ψ k) y - rgrad (E := 𝔼 n) w y‖ ^ 2 := fun k y hy ↦ by
    rw [hgr k y hy]
    have := norm_add_le (rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y)
      (rgrad (E := 𝔼 n) (ψ k) y - rgrad (E := 𝔼 n) w y)
    nlinarith [norm_nonneg (rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y +
      (rgrad (E := 𝔼 n) (ψ k) y - rgrad (E := 𝔼 n) w y)),
      sq_nonneg (‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y‖ -
        ‖rgrad (E := 𝔼 n) (ψ k) y - rgrad (E := 𝔼 n) w y‖)]
  have hm1 : ∀ k, AEStronglyMeasurable (fun y ↦ ((φ k y + ψ k y) - (v y + w y)) ^ 2)
      (μ.restrict U) := fun k ↦
    ((((h1 k).1.continuous.continuousOn.add (k1 k).1.continuous.continuousOn).sub
      (hvc.continuousOn.add hwc.continuousOn)).pow 2).aestronglyMeasurable hU.measurableSet
  have hi1 : ∀ k, IntegrableOn (fun y ↦ ((φ k y + ψ k y) - (v y + w y)) ^ 2) U μ := fun k ↦
    Integrable.mono' (((h2 k).const_mul 2).add ((k2 k).const_mul 2)) (hm1 k)
      ((ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb1 k y hy))
  have hi2 : ∀ k, IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) (fun z ↦ φ k z + ψ k z) y -
      rgrad (E := 𝔼 n) (fun z ↦ v z + w z) y‖ ^ 2) U μ := fun k ↦
    Integrable.mono' (((h3 k).const_mul 2).add ((k3 k).const_mul 2))
      (aestronglyMeasurable_norm_rgrad_sub_sq _ _)
      ((ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb2 k y hy))
  refine ⟨fun k z ↦ φ k z + ψ k z, fun k ↦ (h1 k).add (k1 k), hi1, hi2, ?_, ?_⟩
  · refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (h4.const_mul 2).add (k4.const_mul 2))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h2 k).const_mul 2)
      ((k2 k).const_mul 2)]
    exact setIntegral_mono_on (hi1 k) (((h2 k).const_mul 2).add ((k2 k).const_mul 2))
      hU.measurableSet (hb1 k)
  · refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (h5.const_mul 2).add (k5.const_mul 2))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h3 k).const_mul 2)
      ((k3 k).const_mul 2)]
    exact setIntegral_mono_on (hi2 k) (((h3 k).const_mul 2).add ((k3 k).const_mul 2))
      hU.measurableSet (hb2 k)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem PDE.IsH10Limit.sub {U : Set M} (hU : IsOpen U) {v w : M → ℝ}
    (hv : PDE.IsH10Limit (n := n) μ U v) (hw : PDE.IsH10Limit (n := n) μ U w)
    (hvc : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 v U) (hwc : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 w U) :
    PDE.IsH10Limit (n := n) μ U (fun y ↦ v y - w y) := by
  have h := hv.add hU hw.neg hvc hwc.neg
  simpa only [← sub_eq_add_neg] using h

end IntermediateCurvature
