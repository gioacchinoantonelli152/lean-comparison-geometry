module

public import IntermediateCurvature.PDE.H10Calculus

/-!
# Calculus of `H¹₀` limits II: pairings

* **`PDE.IsH10Limit.setIntegral_inner_rgrad_eq`**: for `v ∈ H¹₀(U)` continuous on `U` and `u`
  smooth on `U` with `Δu = c` and `∇u ∈ L²(U)`: `∫_U ⟪∇v, ∇u⟫ = -c ∫_U v`.
* **`PDE.IsH10Limit.abs_setIntegral_inner_rgrad_le`**: if `‖∇b‖ ≤ B` and
  `|∫⟪∇b, ∇φ⟫| ≤ A ∫|φ| + ∫ G ‖∇φ‖` for all test functions `φ` on `U`, then for `v ∈ H¹₀(U)`
  and `s > 0`: `|∫_U ⟪∇b, ∇v⟫| ≤ A ∫_U |v| + ∫_U G² / (2s) + (s/2) ∫_U ‖∇v‖²`.
Both are proved with one approximant `δ`-close in `H¹(U)` and `le_of_forall_sqrt`.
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

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- `‖∇f - ∇g‖² ∈ L¹(S)` when `∇f, ∇g ∈ L²(S)`. -/
theorem integrableOn_norm_rgrad_sub_sq {f g : M → ℝ} {S : Set M}
    (hf : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ ^ 2) S μ)
    (hg : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y‖ ^ 2) S μ) :
    IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) f y - rgrad (E := 𝔼 n) g y‖ ^ 2) S μ := by
  refine Integrable.mono' ((hf.const_mul 2).add (hg.const_mul 2))
    (aestronglyMeasurable_norm_rgrad_sub_sq f g) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := norm_sub_le (rgrad (E := 𝔼 n) f y) (rgrad (E := 𝔼 n) g y)
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (rgrad (E := 𝔼 n) f y - rgrad (E := 𝔼 n) g y),
    sq_nonneg (‖rgrad (E := 𝔼 n) f y‖ - ‖rgrad (E := 𝔼 n) g y‖)]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- Young's inequality for gradient pairings on a set:
`|∫_S ⟪∇f, ∇h⟫ - ∫_S ⟪∇g, ∇h⟫| ≤ ∫_S ‖∇f - ∇g‖² / (2s) + (s/2) ∫_S ‖∇h‖²`. -/
theorem abs_setIntegral_inner_rgrad_sub_le {f g h : M → ℝ} {S : Set M}
    (hf : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ ^ 2) S μ)
    (hg : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y‖ ^ 2) S μ)
    (hh : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) h y‖ ^ 2) S μ) {s : ℝ} (hs : 0 < s) :
    |∫ y in S, ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) h y⟫ ∂μ -
        ∫ y in S, ⟪rgrad (E := 𝔼 n) g y, rgrad (E := 𝔼 n) h y⟫ ∂μ| ≤
      (∫ y in S, ‖rgrad (E := 𝔼 n) f y - rgrad (E := 𝔼 n) g y‖ ^ 2 ∂μ) / (2 * s) +
        s / 2 * ∫ y in S, ‖rgrad (E := 𝔼 n) h y‖ ^ 2 ∂μ := by
  have hfg := integrableOn_norm_rgrad_sub_sq hf hg
  rw [← integral_sub (integrableOn_inner_rgrad_of_sq hf hh) (integrableOn_inner_rgrad_of_sq hg hh),
    ← integral_div, ← integral_const_mul, ← integral_add (hfg.div_const _) (hh.const_mul _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((integrableOn_inner_rgrad_of_sq hf hh).sub (integrableOn_inner_rgrad_of_sq hg hh)).abs
    ((hfg.div_const _).add (hh.const_mul _)) fun y ↦ ?_)
  have := abs_inner_le_sq (rgrad (E := 𝔼 n) f y - rgrad (E := 𝔼 n) g y)
    (rgrad (E := 𝔼 n) h y) hs
  rw [inner_sub_left] at this
  linarith

/-- **Pairing of an `H¹₀` limit with a solution of `Δu = c`**:
`∫_U ⟪∇v, ∇u⟫ = -c ∫_U v`. -/
theorem PDE.IsH10Limit.setIntegral_inner_rgrad_eq (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) {v u : M → ℝ} (hvc : ContinuousOn v U)
    (h : PDE.IsH10Limit (n := n) μ U v) (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U)
    (hu2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ ^ 2) U μ) {c : ℝ}
    (hΔ : ∀ y ∈ U, rlap (𝔼 n) u y = c) :
    ∫ y in U, ⟪rgrad (E := 𝔼 n) v y, rgrad (E := 𝔼 n) u y⟫ ∂μ = -(c * ∫ y in U, v y ∂μ) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUf : μ U < ⊤ := (hUc.measure_lt_top).trans_le' (measure_mono subset_closure)
  have hv2 := h.integrableOn_norm_rgrad_sq hμ
  obtain ⟨-, hv1⟩ := h.integrableOn hμ hU hUc hvc
  refine eq_of_forall_sqrt (D := (1 + ∫ y in U, ‖rgrad (E := 𝔼 n) u y‖ ^ 2 ∂μ) / 2 +
    |c| * (1 + μ.real U) / 2) fun δ hδ _ ↦ ?_
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  obtain ⟨φ, hφ, hi0, hi1, hφ0, hφ1⟩ := h.exists_test hδ
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contMDiff hφ.1 hφ.2.1
  have hφ2 := (hφ.integrable_norm_rgrad_sq hμ).integrableOn (s := U)
  have hφi : Integrable φ μ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  -- Green's identity for the approximant
  have hgreen := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hK hφ.2.1 hU
    hφ.2.2 hu
  have hgU : ∫ y, ⟪rgrad (E := 𝔼 n) φ y, rgrad (E := 𝔼 n) u y⟫ ∂μ =
      ∫ y in U, ⟪rgrad (E := 𝔼 n) φ y, rgrad (E := 𝔼 n) u y⟫ ∂μ :=
    integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_left]
  have hcU : ∫ y, φ y * rlap (𝔼 n) u y ∂μ = c * ∫ y in U, φ y ∂μ := by
    rw [integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul], ← integral_const_mul]
    exact setIntegral_congr_fun hU.measurableSet fun y hy ↦ by
      simp only [hΔ y hy]; ring
  -- the two error terms
  have hA := abs_setIntegral_inner_rgrad_sub_le hv2 hφ2 hu2 hs
  have hvφ : ∫ y in U, ‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ ≤ δ := by
    simpa only [norm_sub_rev] using hφ1
  have hB : |∫ y in U, v y ∂μ - ∫ y in U, φ y ∂μ| ≤ √δ * (1 + μ.real U) / 2 := by
    have e : ∀ y, (v y - φ y) ^ 2 = (φ y - v y) ^ 2 := fun y ↦ by ring
    rw [← integral_sub hv1 hφi.integrableOn]
    refine (abs_integral_le_integral_abs).trans (setIntegral_abs_le_of_sq (F := fun y ↦ v y - φ y)
      hUf ?_ hδ ?_)
    · simp only [e]; exact hi0
    · simp only [e]; exact hφ0
  have hA' : (∫ y in U, ‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ) / (2 * √δ) +
      √δ / 2 * ∫ y in U, ‖rgrad (E := 𝔼 n) u y‖ ^ 2 ∂μ ≤
        √δ * (1 + ∫ y in U, ‖rgrad (E := 𝔼 n) u y‖ ^ 2 ∂μ) / 2 := by
    have : (∫ y in U, ‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ) / (2 * √δ) ≤
        δ / (2 * √δ) := by gcongr
    have e : δ / (2 * √δ) = √δ / 2 := by
      rw [div_mul_eq_div_div_swap, Real.div_sqrt]
    nlinarith
  have hcB : |c * (∫ y in U, v y ∂μ - ∫ y in U, φ y ∂μ)| ≤ |c| * (√δ * (1 + μ.real U) / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  rw [hgU] at hgreen
  rw [hcU] at hgreen
  rw [abs_le] at hA hcB ⊢
  constructor <;> nlinarith [hA.1, hA.2, hcB.1, hcB.2, abs_nonneg c]

/-- `a b ≤ a² / (2s) + s b² / 2`. -/
theorem mul_le_young_half (a b : ℝ) {s : ℝ} (hs : 0 < s) : a * b ≤ a ^ 2 / (2 * s) + s * b ^ 2 / 2 := by
  have key : a ^ 2 / (2 * s) + s * b ^ 2 / 2 - a * b = (a - s * b) ^ 2 / (2 * s) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg (a - s * b)) (by positivity : (0 : ℝ) ≤ 2 * s)
  linarith

/-- **Passing a test-function bound to `H¹₀` limits** (Young form). -/
theorem PDE.IsH10Limit.abs_setIntegral_inner_rgrad_le (hμ : IsRiemannianVolume n M μ)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U)) {b : M → ℝ} {B : ℝ}
    (hb : ∀ y, ‖rgrad (E := 𝔼 n) b y‖ ≤ B) {G : M → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hG2 : IntegrableOn (fun y ↦ G y ^ 2) U μ) {A : ℝ}
    (hA : 0 ≤ A)
    (htest : ∀ φ : M → ℝ, PDE.IsTestFnOn (𝔼 n) U φ →
      |∫ y, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) φ y⟫ ∂μ| ≤
        A * ∫ y, |φ y| ∂μ + ∫ y, G y * ‖rgrad (E := 𝔼 n) φ y‖ ∂μ)
    {v : M → ℝ} (hvc : ContinuousOn v U) (h : PDE.IsH10Limit (n := n) μ U v) {s : ℝ}
    (hs : 0 < s) :
    |∫ y in U, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) v y⟫ ∂μ| ≤
      A * ∫ y in U, |v y| ∂μ + (∫ y in U, G y ^ 2 ∂μ) / (2 * s) +
        s / 2 * ∫ y in U, ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUf : μ U < ⊤ := (hUc.measure_lt_top).trans_le' (measure_mono subset_closure)
  have hv2 := h.integrableOn_norm_rgrad_sq hμ
  obtain ⟨-, hv1⟩ := h.integrableOn hμ hU hUc hvc
  have hb2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) b y‖ ^ 2) U μ :=
    Measure.integrableOn_of_bounded (M := B ^ 2) hUf.ne (aestronglyMeasurable_norm_rgrad_sq b)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb y) 2)
  set m := μ.real U with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set X := ∫ y in U, ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ∂μ with hX
  have hX0 : 0 ≤ X := setIntegral_nonneg hU.measurableSet fun y _ ↦ sq_nonneg _
  have hc : ∀ c : ℝ, IntegrableOn (fun _ : M ↦ c) U μ := fun c ↦ integrableOn_const hUf.ne
  refine le_of_forall_sqrt (D := B * (1 + m) / 2 + A * (1 + m) / 2 + s * (X + 2) / 2)
    fun δ hδ hδ1 ↦ ?_
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hδs : δ ≤ √δ := le_sqrt_self_of_le_one hδ.le hδ1
  obtain ⟨φ, hφ, hi0, hi1, hφ0, hφ1⟩ := h.exists_test hδ
  have hφ2 := (hφ.integrable_norm_rgrad_sq hμ).integrableOn (s := U)
  have hφi : Integrable φ μ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hd := integrableOn_norm_rgrad_sub_sq (μ := μ) hv2 hφ2
  have hvφ : ∫ y in U, ‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ ≤ δ := by
    simpa only [norm_sub_rev] using hφ1
  -- (a) replacing `φ` by `v` in the pairing with `b`
  have hbU : ∫ y, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) φ y⟫ ∂μ =
      ∫ y in U, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) φ y⟫ ∂μ :=
    integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]
  have ha : |∫ y in U, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) v y⟫ ∂μ -
      ∫ y in U, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) φ y⟫ ∂μ| ≤
        B * (√δ * (1 + m) / 2) := by
    rw [← integral_sub (integrableOn_inner_rgrad_of_sq hb2 hv2)
      (integrableOn_inner_rgrad_of_sq hb2 hφ2)]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y in U, |⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) v y⟫ -
          ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) φ y⟫| ∂μ
        ≤ ∫ y in U, B * ((‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ ^ 2 / √δ + √δ) / 2) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _)
            ((((hd.div_const _).add (hc _)).div_const 2).const_mul B)
            (Eventually.of_forall fun y ↦ by
              dsimp only
              rw [← inner_sub_right]
              refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb y) ?_ (norm_nonneg _)
                ((norm_nonneg _).trans (hb y)))
              have := abs_le_young ‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ hsδ
              rwa [abs_norm] at this)
      _ = B * (((∫ y in U, ‖rgrad (E := 𝔼 n) v y - rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ) / √δ +
            √δ * m) / 2) := by
          rw [integral_const_mul, integral_div, integral_add (hd.div_const _) (hc _),
            integral_div, setIntegral_const, smul_eq_mul]
          ring
      _ ≤ B * ((δ / √δ + √δ * m) / 2) := by
          have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb (Classical.arbitrary M))
          gcongr
      _ = B * (√δ * (1 + m) / 2) := by rw [div_sqrt_add_sqrt_mul]
  -- (b) `∫ |φ| ≤ ∫_U |v| + √δ (1 + m) / 2`
  have hb' : ∫ y, |φ y| ∂μ ≤ ∫ y in U, |v y| ∂μ + √δ * (1 + m) / 2 := by
    have hφv := setIntegral_abs_le_of_sq (F := fun y ↦ φ y - v y) hUf hi0 hδ hφ0
    rw [integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]]
    calc ∫ y in U, |φ y| ∂μ ≤ ∫ y in U, (|v y| + |φ y - v y|) ∂μ :=
          integral_mono hφi.integrableOn.abs (hv1.abs.add (hφi.integrableOn.sub hv1).abs)
            fun y ↦ by simpa using abs_add_le (v y) (φ y - v y)
      _ = ∫ y in U, |v y| ∂μ + ∫ y in U, |φ y - v y| ∂μ :=
          integral_add hv1.abs (hφi.integrableOn.sub hv1).abs
      _ ≤ ∫ y in U, |v y| ∂μ + √δ * (1 + m) / 2 := by linarith
  -- (c) `∫ G ‖∇φ‖ ≤ ∫_U G² / (2s) + (s/2) (X + √δ (X + 2))`
  have hφX : ∫ y in U, ‖rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ ≤ X + √δ * (X + 2) := by
    calc ∫ y in U, ‖rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ
        ≤ ∫ y in U, ((1 + √δ) * ‖rgrad (E := 𝔼 n) v y‖ ^ 2 +
            (1 + 1 / √δ) * ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) v y‖ ^ 2) ∂μ :=
          integral_mono hφ2 ((hv2.const_mul _).add (hi1.const_mul _))
            fun y ↦ norm_sq_le_of_sub _ _ hsδ
      _ = (1 + √δ) * X + (1 + 1 / √δ) *
            ∫ y in U, ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) v y‖ ^ 2 ∂μ := by
          rw [integral_add (hv2.const_mul _) (hi1.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ (1 + √δ) * X + (1 + 1 / √δ) * δ := by gcongr
      _ ≤ X + √δ * (X + 2) := by
          have e : (1 + 1 / √δ) * δ = δ + √δ := by
            rw [add_mul, one_mul, one_div, inv_mul_eq_div, Real.div_sqrt]
          rw [e]; nlinarith
  have hc' : ∫ y, G y * ‖rgrad (E := 𝔼 n) φ y‖ ∂μ ≤
      (∫ y in U, G y ^ 2 ∂μ) / (2 * s) + s / 2 * (X + √δ * (X + 2)) := by
    rw [integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [rgrad_eq_zero_of_notMem_tsupport hy, norm_zero, mul_zero]]
    calc ∫ y in U, G y * ‖rgrad (E := 𝔼 n) φ y‖ ∂μ
        ≤ ∫ y in U, (G y ^ 2 / (2 * s) + s * ‖rgrad (E := 𝔼 n) φ y‖ ^ 2 / 2) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun y ↦
              mul_nonneg (hG0 y) (norm_nonneg _))
            ((hG2.div_const _).add ((hφ2.const_mul s).div_const 2))
            (Eventually.of_forall fun y ↦ mul_le_young_half _ _ hs)
      _ = (∫ y in U, G y ^ 2 ∂μ) / (2 * s) +
            s / 2 * ∫ y in U, ‖rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ := by
          rw [integral_add (hG2.div_const _) ((hφ2.const_mul s).div_const 2), integral_div,
            integral_div, integral_const_mul]
          ring
      _ ≤ _ := by gcongr
  have ht := htest φ hφ
  rw [hbU] at ht
  have hAb := mul_le_mul_of_nonneg_left hb' hA
  rw [abs_le] at ha ht ⊢
  constructor <;> nlinarith [ha.1, ha.2, ht.1, ht.2, hAb, hc', hsδ, hs]

end IntermediateCurvature
