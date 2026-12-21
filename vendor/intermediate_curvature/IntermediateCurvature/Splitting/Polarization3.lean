module

public import IntermediateCurvature.Splitting.Polarization2

/-!
# Step E of Prop 2.2, part 3: the polarization estimates

See `Splitting/Polarization2.lean` for the statement of the two main results
**`setIntegral_norm_rgrad_polar_le`** and **`setIntegral_abs_inner_rgrad_le_polar`**.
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
/-- The polarization difference `H = u₃ - (u₁ + u₂)/√2` of three replacements is a harmonic
replacement of `β₃ - (β₁ + β₂)/√2`, with gradient `∇u₃ - (∇u₁ + ∇u₂)/√2` on `U`. -/
theorem IsHarmonicRepl.polar {U : Set M} (hU : IsOpen U) {β₁ β₂ β₃ u₁ u₂ u₃ : M → ℝ}
    (h₁ : IsHarmonicRepl (n := n) μ U β₁ u₁) (h₂ : IsHarmonicRepl (n := n) μ U β₂ u₂)
    (h₃ : IsHarmonicRepl (n := n) μ U β₃ u₃) :
    IsHarmonicRepl (n := n) μ U (fun y ↦ β₃ y - (β₁ y + β₂ y) / √2)
      (fun y ↦ u₃ y - (u₁ y + u₂ y) / √2) ∧
    ∀ y ∈ U, rgrad (E := 𝔼 n) (fun y ↦ u₃ y - (u₁ y + u₂ y) / √2) y =
      rgrad (E := 𝔼 n) u₃ y - (√2)⁻¹ • (rgrad (E := 𝔼 n) u₁ y + rgrad (E := 𝔼 n) u₂ y) := by
  set c : ℝ := (√2)⁻¹ with hc
  have eH : (fun y ↦ u₃ y - (u₁ y + u₂ y) / √2) =
      u₃ + (fun y ↦ -c * u₁ y) + (fun y ↦ -c * u₂ y) := funext fun y ↦ by
    simp only [Pi.add_apply, hc]; ring
  have eh : (fun y ↦ β₃ y - (β₁ y + β₂ y) / √2) =
      β₃ + (fun y ↦ -c * β₁ y) + (fun y ↦ -c * β₂ y) := funext fun y ↦ by
    simp only [Pi.add_apply, hc]; ring
  have hat : ∀ {u β : M → ℝ}, IsHarmonicRepl (n := n) μ U β u → ∀ y ∈ U, CMDiffAt ∞ u y :=
    fun h y hy ↦ h.smooth.contMDiffAt (hU.mem_nhds hy)
  have hsm : ∀ {u β : M → ℝ}, IsHarmonicRepl (n := n) μ U β u →
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 (u - β) U := fun h ↦
    (h.smooth.sub h.smooth_data.contMDiffOn).of_le (by simp)
  have hsm' : ∀ {u β : M → ℝ}, IsHarmonicRepl (n := n) μ U β u →
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 (fun y ↦ -c * (u - β) y) U := fun h ↦
    contMDiffOn_const.mul (hsm h)
  refine ⟨⟨?_, ?_, ?_, fun y hy ↦ ?_, ?_⟩, fun y hy ↦ ?_⟩
  · rw [eh]
    exact (h₃.smooth_data.add (contMDiff_const.mul h₁.smooth_data)).add
      (contMDiff_const.mul h₂.smooth_data)
  · rw [eh]
    exact (h₃.supp_data.add h₁.supp_data.mul_left).add h₂.supp_data.mul_left
  · rw [eH]
    exact (h₃.smooth.add (contMDiffOn_const.mul h₁.smooth)).add (contMDiffOn_const.mul h₂.smooth)
  · have a₁ : CMDiffAt 2 u₁ y := (hat h₁ y hy).of_le (by simp)
    have a₂ : CMDiffAt 2 u₂ y := (hat h₂ y hy).of_le (by simp)
    have a₃ : CMDiffAt 2 u₃ y := (hat h₃ y hy).of_le (by simp)
    have b₁ : CMDiffAt 2 (fun z ↦ -c * u₁ z) y := contMDiffAt_const.mul a₁
    have b₂ : CMDiffAt 2 (fun z ↦ -c * u₂ z) y := contMDiffAt_const.mul a₂
    rw [eH, PDE.rlap_add_apply (a₃.add b₁) b₂, PDE.rlap_add_apply a₃ b₁, rlap_const_mul_apply _ a₁,
      rlap_const_mul_apply _ a₂, h₁.harm y hy, h₂.harm y hy, h₃.harm y hy]
    ring
  · have h := (h₃.h10.add hU (h₁.h10.const_smul (-c)) (hsm h₃) (hsm' h₁)).add hU
      (h₂.h10.const_smul (-c)) ((hsm h₃).add (hsm' h₁)) (hsm' h₂)
    convert h using 1
    funext y
    simp only [Pi.sub_apply, hc]
    ring
  · have d₁ := ((hat h₁ y hy).mdifferentiableAt (by simp))
    have d₂ := ((hat h₂ y hy).mdifferentiableAt (by simp))
    have d₃ := ((hat h₃ y hy).mdifferentiableAt (by simp))
    have e₁ : MDiffAt (fun z ↦ -c * u₁ z) y := mdifferentiableAt_const.mul d₁
    have e₂ : MDiffAt (fun z ↦ -c * u₂ z) y := mdifferentiableAt_const.mul d₂
    rw [eH, PDE.rgrad_add (f := u₃ + fun z ↦ -c * u₁ z) (g := fun z ↦ -c * u₂ z) (d₃.add e₁) e₂,
      PDE.rgrad_add (f := u₃) (g := fun z ↦ -c * u₁ z) d₃ e₁, rgrad_const_mul, rgrad_const_mul]
    module

/-- **The polarization error is small in `L²`**: `∫_{B_{8r}} ‖∇u₃ - (∇u₁ + ∇u₂)/√2‖² ≤ (A/r)² μ(U)`
for three harmonic replacements on `U = B_{16r}(x)` with `|β₃ - (β₁ + β₂)/√2| ≤ A` on `B̄_{16r}`. -/
theorem setIntegral_norm_rgrad_polar_le (hμ : IsRiemannianVolume n M μ) {x z : M} {r A : ℝ}
    (hr : 0 < r) (hz : 16 * r < distFn x z) {β₁ β₂ β₃ u₁ u₂ u₃ : M → ℝ}
    (h₁ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₁ u₁)
    (h₂ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₂ u₂)
    (h₃ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₃ u₃)
    (hβ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₃ y - (β₁ y + β₂ y) / √2| ≤ A) :
    ∫ y in eball x (ENNReal.ofReal (8 * r)), ‖rgrad (E := 𝔼 n) u₃ y -
        (√2)⁻¹ • (rgrad (E := 𝔼 n) u₁ y + rgrad (E := 𝔼 n) u₂ y)‖ ^ 2 ∂μ ≤
      (A / r) ^ 2 * (μ (eball x (ENNReal.ofReal (16 * r)))).toReal := by
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set S := closedEBall x (ENNReal.ofReal (16 * r)) with hS
  have hUo : IsOpen U := isOpen_eball
  have hSc : IsCompact S := isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
    ENNReal.ofReal_ne_top
  have hUS : closure U ⊆ S := closure_minimal eball_subset_closedEBall isClosed_closedEBall
  have hUc : IsCompact (closure U) := hSc.of_isClosed_subset isClosed_closure hUS
  have hUM : closure U ≠ univ := fun h ↦ by
    have hzS : z ∈ S := hUS (h ▸ mem_univ z)
    have := distFn_le_of_mem_closedEBall (by positivity) hzS
    linarith
  obtain ⟨hH, hgH⟩ := IsHarmonicRepl.polar hUo h₁ h₂ h₃
  have hbd := abs_le_of_harmonic_of_isH10Limit hμ hUo hUc hUM hH.smooth hH.harm hH.smooth_data
    hH.h10 fun y hy ↦ hβ y (hUS (frontier_subset_closure hy))
  have e16 : (2 : ℝ) * (8 * r) = 16 * r := by ring
  have hcac := setIntegral_norm_rgrad_sq_le_of_harmonic (μ := μ) hμ (x := x)
    (by positivity : (0 : ℝ) < 8 * r) (A := A) (H := fun y ↦ u₃ y - (u₁ y + u₂ y) / √2)
    (by rw [e16]; exact hH.smooth) (by rw [e16]; exact hH.harm) (by rw [e16]; exact hbd)
  rw [e16] at hcac
  have hB8U : eball x (ENNReal.ofReal (8 * r)) ⊆ U :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  calc _ = ∫ y in eball x (ENNReal.ofReal (8 * r)),
        ‖rgrad (E := 𝔼 n) (fun y ↦ u₃ y - (u₁ y + u₂ y) / √2) y‖ ^ 2 ∂μ :=
        setIntegral_congr_fun isOpen_eball.measurableSet fun y hy ↦ by rw [hgH y (hB8U hy)]
    _ ≤ _ := hcac
    _ = (A / r) ^ 2 * (μ U).toReal := by
        rw [show 64 / (8 * r) ^ 2 * A ^ 2 = (A / r) ^ 2 by field_simp; ring]

/-- **Orthogonality by polarization** (Step E of Prop 2.2): for three harmonic replacements on
`U = B_{16r}(x)` with `|β₃ - (β₁ + β₂)/√2| ≤ A` on `B̄_{16r}` (`A > 0`) and `‖∇u₃‖ ≤ C` on
`B_{8r}`, the off-diagonal Gram entry `⟪∇u₁, ∇u₂⟫` is controlled by the three diagonal defects. -/
theorem setIntegral_abs_inner_rgrad_le_polar (hμ : IsRiemannianVolume n M μ) {x z : M}
    {r A C : ℝ} (hr : 0 < r) (hA : 0 < A) (hC : 0 ≤ C) (hz : 16 * r < distFn x z)
    {β₁ β₂ β₃ u₁ u₂ u₃ : M → ℝ}
    (h₁ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₁ u₁)
    (h₂ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₂ u₂)
    (h₃ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₃ u₃)
    (hβ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₃ y - (β₁ y + β₂ y) / √2| ≤ A)
    (hgrad : ∀ y ∈ eball x (ENNReal.ofReal (8 * r)), ‖rgrad (E := 𝔼 n) u₃ y‖ ≤ C) :
    ∫ y in eball x (ENNReal.ofReal (8 * r)),
        |⟪rgrad (E := 𝔼 n) u₁ y, rgrad (E := 𝔼 n) u₂ y⟫| ∂μ ≤
      ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u₃ y‖ ^ 2 - 1| ∂μ +
        (∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u₁ y‖ ^ 2 - 1| ∂μ +
          ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u₂ y‖ ^ 2 - 1| ∂μ) / 2 +
        (2 * C * (A / r) + (A / r) ^ 2) * (μ (eball x (ENNReal.ofReal (16 * r)))).toReal := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set B8 := eball x (ENNReal.ofReal (8 * r)) with hB8
  set K8 := closedEBall x (ENNReal.ofReal (8 * r)) with hK8
  have hUo : IsOpen U := isOpen_eball
  have hK8c : IsCompact K8 :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x ENNReal.ofReal_ne_top
  have hK8U : K8 ⊆ U := fun y hy ↦ by
    rw [hK8, mem_closedEBall_ofReal_iff (by positivity)] at hy
    rw [hU, mem_eball_ofReal_iff]; linarith
  have hB8K : B8 ⊆ K8 := eball_subset_closedEBall
  have hB8U : B8 ⊆ U := hB8K.trans hK8U
  have hUf : μ U < ⊤ := measure_eball_lt_top hμ x (16 * r)
  have hInt : ∀ {F : M → ℝ}, ContinuousOn F U → IntegrableOn F B8 μ := fun hF ↦
    ((hF.mono hK8U).integrableOn_compact hK8c).mono_set hB8K
  obtain ⟨hH, hgH⟩ := IsHarmonicRepl.polar hUo h₁ h₂ h₃
  have hP := setIntegral_norm_rgrad_polar_le hμ hr hz h₁ h₂ h₃ hβ
  set D := A / r with hD
  have hD0 : 0 < D := div_pos hA hr
  set Q : M → ℝ := fun y ↦ ‖rgrad (E := 𝔼 n) u₃ y -
    (√2)⁻¹ • (rgrad (E := 𝔼 n) u₁ y + rgrad (E := 𝔼 n) u₂ y)‖ ^ 2 with hQ
  set T : (M → ℝ) → M → ℝ := fun u y ↦ |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1| with hT
  have iT : ∀ {u β : M → ℝ}, IsHarmonicRepl (n := n) μ U β u → IntegrableOn (T u) B8 μ :=
    fun h ↦ hInt (((continuousOn_norm_rgrad_sq hUo h.smooth).sub continuousOn_const).abs)
  have iQ : IntegrableOn Q B8 μ := hInt ((continuousOn_norm_rgrad_sq hUo hH.smooth).congr
    fun y hy ↦ by simp only [hQ, hgH y hy])
  have iL : IntegrableOn (fun y ↦ |⟪rgrad (E := 𝔼 n) u₁ y, rgrad (E := 𝔼 n) u₂ y⟫|) B8 μ :=
    hInt (continuousOn_inner_rgrad hUo h₁.smooth h₂.smooth).abs
  have iC : IntegrableOn (fun _ : M ↦ C * D) B8 μ :=
    integrableOn_const ((measure_mono hB8U).trans_lt hUf).ne
  -- pointwise bound
  have hpt : ∀ y ∈ B8, |⟪rgrad (E := 𝔼 n) u₁ y, rgrad (E := 𝔼 n) u₂ y⟫| ≤
      T u₃ y + T u₁ y / 2 + T u₂ y / 2 + C * D + (C / D + 1) * Q y := fun y hy ↦ by
    have hpol := abs_inner_le_polar (rgrad (E := 𝔼 n) u₁ y) (rgrad (E := 𝔼 n) u₂ y)
      (rgrad (E := 𝔼 n) u₃ y)
    set d := ‖rgrad (E := 𝔼 n) u₃ y - (√2)⁻¹ • (rgrad (E := 𝔼 n) u₁ y + rgrad (E := 𝔼 n) u₂ y)‖
      with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    have hQd : Q y = d ^ 2 := rfl
    have hyc := hgrad y hy
    have hAM : 2 * d ≤ D + d ^ 2 / D := by
      have e : D + d ^ 2 / D - 2 * d = (d - D) ^ 2 / D := by field_simp; ring
      have := div_nonneg (sq_nonneg (d - D)) hD0.le
      linarith
    have h1 : 2 * ‖rgrad (E := 𝔼 n) u₃ y‖ * d ≤ C * (D + d ^ 2 / D) := by
      calc 2 * ‖rgrad (E := 𝔼 n) u₃ y‖ * d = ‖rgrad (E := 𝔼 n) u₃ y‖ * (2 * d) := by ring
        _ ≤ C * (D + d ^ 2 / D) := mul_le_mul hyc hAM (by positivity) hC
    have e2 : C * (D + d ^ 2 / D) = C * D + C / D * d ^ 2 := by ring
    simp only [hT, hQd]
    linarith
  -- integrate
  set R1 : M → ℝ := fun y ↦ T u₃ y + T u₁ y / 2 + T u₂ y / 2 with hR1
  have iR1 : IntegrableOn R1 B8 μ := ((iT h₃).add ((iT h₁).div_const 2)).add ((iT h₂).div_const 2)
  have hmono := setIntegral_mono_on (g := fun y ↦ R1 y + C * D + (C / D + 1) * Q y) iL
    ((iR1.add iC).add (iQ.const_mul (C / D + 1))) isOpen_eball.measurableSet hpt
  have eR : ∫ y in B8, (R1 y + C * D + (C / D + 1) * Q y) ∂μ =
      ∫ y in B8, R1 y ∂μ + μ.real B8 * (C * D) + (C / D + 1) * ∫ y in B8, Q y ∂μ := by
    rw [integral_add (f := fun y ↦ R1 y + C * D) (g := fun y ↦ (C / D + 1) * Q y) (iR1.add iC)
      (iQ.const_mul _), integral_add (f := R1) (g := fun _ ↦ C * D) iR1 iC, integral_const_mul (C / D + 1),
      setIntegral_const, smul_eq_mul]
  have eR1 : ∫ y in B8, R1 y ∂μ = ∫ y in B8, T u₃ y ∂μ +
      (∫ y in B8, T u₁ y ∂μ + ∫ y in B8, T u₂ y ∂μ) / 2 := by
    rw [hR1, integral_add (f := fun y ↦ T u₃ y + T u₁ y / 2) (g := fun y ↦ T u₂ y / 2)
      ((iT h₃).add ((iT h₁).div_const 2)) ((iT h₂).div_const 2),
      integral_add (f := T u₃) (g := fun y ↦ T u₁ y / 2) (iT h₃) ((iT h₁).div_const 2),
      integral_div, integral_div]
    ring
  rw [eR, eR1] at hmono
  -- constants
  rw [← measureReal_def] at hP ⊢
  have hV : μ.real B8 ≤ μ.real U := measureReal_mono hB8U hUf.ne
  have f1 : μ.real B8 * (C * D) ≤ μ.real U * (C * D) :=
    mul_le_mul_of_nonneg_right hV (by positivity)
  have f2 : (C / D + 1) * ∫ y in B8, Q y ∂μ ≤ (C / D + 1) * (D ^ 2 * μ.real U) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have f3 : (C / D + 1) * (D ^ 2 * μ.real U) = (C * D + D ^ 2) * μ.real U := by
    field_simp
  simp only [hT] at hmono
  linarith

end IntermediateCurvature
