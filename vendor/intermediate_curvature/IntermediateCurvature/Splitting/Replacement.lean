module

public import IntermediateCurvature.Splitting.Excess2
public import IntermediateCurvature.PDE.H10Calculus2

/-!
# Step B of Prop 2.2: harmonic replacement

`U = B_{16r}(x)`. For a Lipschitz `b` with `|b| ≤ 16 r` on `B̄_{16r}` that is almost harmonic in
the sense (★) `|∫⟪∇b, ∇ψ⟫| ≤ τ ∫|ψ| + ∫ G ‖∇ψ‖` (test functions `ψ` on `U`):
smooth compactly supported `β` with `|β - b| ≤ δ` on `B̄_{16r}` and `∫‖∇β - ∇b‖² ≤ δ` (`exists_smooth_approx_lipschitz`),
`u` harmonic on `U` with `u - β ∈ H¹₀(U)` (`exists_harmonic_dirichlet`), `|u| ≤ 17 r` (maximum
principle), and the energy pairing with `w = u - β`
`∫_U ‖∇w‖² = -∫_U ⟪∇β, ∇w⟫ ≤ τ ∫_U |w| + ∫_U G² + ‖∇w‖²_{L²(U)}/2 + δ` gives
**`∫_U ‖∇u - ∇b‖² ≤ 136 τ r μ(U) + 4 ∫_U G² + 6 δ`**
(`exists_harmonic_replacement_of_almostHarmonic`). `exists_harmonic_replacement` is the form for
`b = halfDiffFn q₁ q₂ x` with far points (`IsSplitFrame` data), where `4 ∫_U G² = ∫_U ‖∇e‖²` is
bounded by the excess energy estimate.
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

/-- **Harmonic replacement of an almost harmonic Lipschitz function** on `B_{16r}(x)`. -/
theorem exists_harmonic_replacement_of_almostHarmonic (hμ : IsRiemannianVolume n M μ)
    {x z : M} {r δ τ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r) (hτ : 0 ≤ τ)
    (hz : 16 * r < distFn x z) {b : M → ℝ} {Kb : ℝ≥0} (hbL : LipschitzWith Kb b)
    (hbB : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |b y| ≤ 16 * r)
    {G : M → ℝ} (hG0 : ∀ y, 0 ≤ G y)
    (hG2 : IntegrableOn (fun y ↦ G y ^ 2) (eball x (ENNReal.ofReal (16 * r))) μ)
    (htest : ∀ ψ : M → ℝ, PDE.IsTestFnOn (𝔼 n) (eball x (ENNReal.ofReal (16 * r))) ψ →
      |∫ y, ⟪rgrad (E := 𝔼 n) b y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ| ≤
        τ * ∫ y, |ψ y| ∂μ + ∫ y, G y * ‖rgrad (E := 𝔼 n) ψ y‖ ∂μ) :
    ∃ β u : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ β ∧ HasCompactSupport β ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β y - b y| ≤ δ) ∧
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball x (ENNReal.ofReal (16 * r))) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), rlap (𝔼 n) u y = 0) ∧
      PDE.IsH10Limit (n := n) μ (eball x (ENNReal.ofReal (16 * r))) (u - β) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), |u y| ≤ 17 * r) ∧
      ∫ y in eball x (ENNReal.ofReal (16 * r)),
          ‖rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) b y‖ ^ 2 ∂μ ≤
        136 * τ * r * (μ (eball x (ENNReal.ofReal (16 * r)))).toReal +
          4 * ∫ y in eball x (ENNReal.ofReal (16 * r)), G y ^ 2 ∂μ + 6 * δ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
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
  have hUf : μ U < ⊤ := (hUc.measure_lt_top).trans_le' (measure_mono subset_closure)
  -- smoothing and the Dirichlet problem
  obtain ⟨β, hβs, hβc, hβb, hβi, hβδ⟩ := exists_smooth_approx_lipschitz hμ hbL hSc hδ
  obtain ⟨u, hus, harm, huβ⟩ := PDE.exists_harmonic_dirichlet hμ hUo hUc hUM hβs
  have hβS : ∀ y ∈ S, |β y| ≤ 17 * r := fun y hy ↦ by
    have h1 := hβb y hy
    have h2 := hbB y hy
    calc |β y| = |(β y - b y) + b y| := by ring_nf
      _ ≤ |β y - b y| + |b y| := abs_add_le _ _
      _ ≤ 17 * r := by linarith
  have hu17 : ∀ y ∈ U, |u y| ≤ 17 * r := abs_le_of_harmonic_of_isH10Limit hμ hUo hUc hUM hus harm
    hβs huβ fun y hy ↦ hβS y (hUS (frontier_subset_closure hy))
  refine ⟨β, u, hβs, hβc, hβb, hus, harm, huβ, hu17, ?_⟩
  -- the energy argument with `w = u - β`
  set w : M → ℝ := u - β with hw
  have hwc : ContinuousOn w U := hus.continuousOn.sub hβs.continuous.continuousOn
  have hw34 : ∀ y ∈ U, |w y| ≤ 34 * r := fun y hy ↦ by
    have h1 := hu17 y hy
    have h2 := hβS y (hUS (subset_closure hy))
    calc |w y| = |u y - β y| := rfl
      _ ≤ |u y| + |β y| := abs_sub _ _
      _ ≤ 34 * r := by linarith
  have hw2 := huβ.integrableOn_norm_rgrad_sq hμ
  obtain ⟨Kβ, hKβ⟩ := exists_lipschitzWith_of_contMDiff hβs hβc
  have hβ2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) β y‖ ^ 2) U μ :=
    (integrable_norm_rgrad_sq_of_lipschitzWith hμ hKβ hβc).integrableOn
  have hb2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) b y‖ ^ 2) U μ :=
    Measure.integrableOn_of_bounded (M := (Kb : ℝ) ^ 2) hUf.ne
      (aestronglyMeasurable_norm_rgrad_sq b) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rgrad_le_of_lipschitzWith hbL y) 2)
  have hgw : ∀ y ∈ U, rgrad (E := 𝔼 n) w y = rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) β y :=
    fun y hy ↦ PDE.rgrad_sub (E := 𝔼 n)
      ((hus.contMDiffAt (hUo.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hβs y).mdifferentiableAt (by simp))
  have hu2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ ^ 2) U μ := by
    refine Integrable.mono' ((hw2.const_mul 2).add (hβ2.const_mul 2))
      (aestronglyMeasurable_norm_rgrad_sq u)
      ((ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have e : rgrad (E := 𝔼 n) u y = rgrad (E := 𝔼 n) w y + rgrad (E := 𝔼 n) β y := by
      rw [hgw y hy, sub_add_cancel]
    have := norm_add_le (rgrad (E := 𝔼 n) w y) (rgrad (E := 𝔼 n) β y)
    rw [← e] at this
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (rgrad (E := 𝔼 n) u y),
      sq_nonneg (‖rgrad (E := 𝔼 n) w y‖ - ‖rgrad (E := 𝔼 n) β y‖)]
  -- pairing with the harmonic `u`
  have hpair := huβ.setIntegral_inner_rgrad_eq hμ hUo hUc hwc hus hu2 harm
  rw [zero_mul, neg_zero] at hpair
  set X := ∫ y in U, ‖rgrad (E := 𝔼 n) w y‖ ^ 2 ∂μ with hX
  have hX0 : 0 ≤ X := setIntegral_nonneg hUo.measurableSet fun y _ ↦ sq_nonneg _
  have hXeq : X = -∫ y in U, ⟪rgrad (E := 𝔼 n) β y, rgrad (E := 𝔼 n) w y⟫ ∂μ := by
    have h1 : X = ∫ y in U, (⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) u y⟫ -
        ⟪rgrad (E := 𝔼 n) β y, rgrad (E := 𝔼 n) w y⟫) ∂μ := by
      refine setIntegral_congr_fun hUo.measurableSet fun y hy ↦ ?_
      rw [← real_inner_self_eq_norm_sq, real_inner_comm (rgrad (E := 𝔼 n) w y) (rgrad (E := 𝔼 n) β y), ← inner_sub_right,
        ← hgw y hy]
    rw [h1, integral_sub (integrableOn_inner_rgrad_of_sq hw2 hu2)
      (integrableOn_inner_rgrad_of_sq hβ2 hw2), hpair, zero_sub]
  -- the two error terms
  have hstar := huβ.abs_setIntegral_inner_rgrad_le hμ hUo hUc
    (fun y ↦ norm_rgrad_le_of_lipschitzWith hbL y) hG0 hG2 hτ htest hwc
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hβb' : ∫ y in U, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y‖ ^ 2 ∂μ ≤ δ :=
    (setIntegral_mono_set hβi (Eventually.of_forall fun y ↦ sq_nonneg _)
      (Eventually.of_forall eball_subset_closedEBall)).trans hβδ
  have hsub := abs_setIntegral_inner_rgrad_sub_le (h := w) hβ2 hb2 hw2
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hW : ∫ y in U, |w y| ∂μ ≤ 34 * r * μ.real U := by
    calc ∫ y in U, |w y| ∂μ ≤ ∫ y in U, 34 * r ∂μ :=
          setIntegral_mono_on ((huβ.integrableOn hμ hUo hUc hwc).2.abs)
            (integrableOn_const (C := 34 * r) hUf.ne) hUo.measurableSet hw34
      _ = 34 * r * μ.real U := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  -- `X ≤ 2 τ ∫|w| + 2 ∫ G² + 2 δ`
  have hXb : X ≤ 2 * (τ * (34 * r * μ.real U)) + 2 * ∫ y in U, G y ^ 2 ∂μ + 2 * δ := by
    have hτW := mul_le_mul_of_nonneg_left hW hτ
    rw [abs_le] at hstar hsub
    norm_num at hstar hsub
    nlinarith [hstar.1, hstar.2, hsub.1, hsub.2]
  -- `∫_U ‖∇u - ∇b‖² ≤ 2 X + 2 δ`
  have hfin : ∫ y in U, ‖rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) b y‖ ^ 2 ∂μ ≤
      2 * X + 2 * δ := by
    have hd := integrableOn_norm_rgrad_sub_sq (μ := μ) hβ2 hb2
    calc ∫ y in U, ‖rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) b y‖ ^ 2 ∂μ
        ≤ ∫ y in U, (2 * ‖rgrad (E := 𝔼 n) w y‖ ^ 2 +
            2 * ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y‖ ^ 2) ∂μ := by
          refine setIntegral_mono_on (integrableOn_norm_rgrad_sub_sq hu2 hb2)
            ((hw2.const_mul 2).add (hd.const_mul 2)) hUo.measurableSet fun y hy ↦ ?_
          have e : rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) b y = rgrad (E := 𝔼 n) w y +
              (rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y) := by rw [hgw y hy]; abel
          rw [e]
          have := norm_add_le (rgrad (E := 𝔼 n) w y)
            (rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y)
          nlinarith [norm_nonneg (rgrad (E := 𝔼 n) w y +
            (rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y)), sq_nonneg (‖rgrad (E := 𝔼 n) w y‖ -
              ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y‖)]
      _ = 2 * X + 2 * ∫ y in U, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) b y‖ ^ 2 ∂μ := by
          rw [integral_add (hw2.const_mul 2) (hd.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * X + 2 * δ := by linarith
  rw [measureReal_def] at hXb
  nlinarith [hXb, hfin]

/-- **Harmonic replacement of the half difference** for far points (the data of
`exists_split_points` / `IsSplitFrame` for one pair): `d(x, q_i) ≥ L r / 2`, `L ≥ 128`,
`e ≤ Ψ r` on `B̄_{40r}(x)`, `Ric ≥ -ε / r²`, `0 < δ ≤ r`. -/
theorem exists_harmonic_replacement (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {ε r L Ψ δ : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hL : 128 ≤ L) (hΨ : 0 ≤ Ψ) (hδ : 0 < δ)
    (hδr : δ ≤ r) (hRic : RicciGE n M (-(ε / r ^ 2))) {x q₁ q₂ : M}
    (hq₁ : L * r / 2 ≤ distFn x q₁) (hq₂ : L * r / 2 ≤ distFn x q₂)
    (he : ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)), excessFn q₁ q₂ y ≤ Ψ * r) :
    ∃ β u : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ β ∧ HasCompactSupport β ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β y - halfDiffFn q₁ q₂ x y| ≤ δ) ∧
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball x (ENNReal.ofReal (16 * r))) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), rlap (𝔼 n) u y = 0) ∧
      PDE.IsH10Limit (n := n) μ (eball x (ENNReal.ofReal (16 * r))) (u - β) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), |u y| ≤ 17 * r) ∧
      ∫ y in eball x (ENNReal.ofReal (16 * r)),
          ‖rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y‖ ^ 2 ∂μ ≤
        136 * splitTau n ε L * (μ (eball x (ENNReal.ofReal (16 * r)))).toReal +
          Ψ * (2 * splitTau n ε L + 1) * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal +
            6 * δ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  have hUf : μ U < ⊤ := ((isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
    (r := ENNReal.ofReal (16 * r)) ENNReal.ofReal_ne_top).measure_lt_top).trans_le'
      (measure_mono eball_subset_closedEBall)
  have hτ : 0 ≤ splitTau n ε L / r := div_nonneg (splitTau_nonneg hn ε (by linarith)) hr.le
  have hd₁ := isDistSubsolOn_neg_distFn_of_far (μ := μ) hn hμ hε hr hL hRic hq₁
  have hd₂ := isDistSubsolOn_neg_distFn_of_far (μ := μ) hn hμ hε hr hL hRic hq₂
  obtain ⟨Kb, hKb⟩ := lipschitzWith_halfDiffFn q₁ q₂ x
  set G : M → ℝ := fun y ↦ ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ / 2 with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ by positivity
  have hGm : AEStronglyMeasurable G μ := (continuous_id.div_const (2 : ℝ)).comp_aestronglyMeasurable
    (aestronglyMeasurable_norm_rgrad (n := n) (ν := μ) (excessFn q₁ q₂))
  have hG2 : IntegrableOn (fun y ↦ G y ^ 2) U μ :=
    Measure.integrableOn_of_bounded (M := 1) hUf.ne
      (show AEStronglyMeasurable (fun y ↦ G y ^ 2) μ from hGm.pow 2)
      (Eventually.of_forall fun y ↦ by
        have h2 : ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ≤ 2 := by
          have := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) (lipschitzWith_excessFn q₁ q₂) y
          simpa using this
        have h0 := norm_nonneg (rgrad (E := 𝔼 n) (excessFn q₁ q₂) y)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp only [hG]
        nlinarith)
  have hz : 16 * r < distFn x q₁ := by nlinarith
  have hbB : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |halfDiffFn q₁ q₂ x y| ≤ 16 * r :=
    fun y hy ↦ (abs_halfDiffFn_le q₁ q₂ x y).trans
      (distFn_le_of_mem_closedEBall (by positivity) hy)
  have htest : ∀ ψ : M → ℝ, PDE.IsTestFnOn (𝔼 n) U ψ →
      |∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ| ≤
        splitTau n ε L / r * ∫ y, |ψ y| ∂μ + ∫ y, G y * ‖rgrad (E := 𝔼 n) ψ y‖ ∂μ :=
    fun ψ hψ ↦ by
      obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contMDiff hψ.1 hψ.2.1
      exact abs_integral_inner_rgrad_halfDiffFn_le hμ hd₁ hd₂ hK hψ.2.1
        (hψ.2.2.trans (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))))
  obtain ⟨β, u, h1, h1', h2, h3, h4, h5, h6, h7⟩ :=
    exists_harmonic_replacement_of_almostHarmonic hμ hr hδ hδr hτ hz hKb hbB hG0 hG2 htest
  refine ⟨β, u, h1, h1', h2, h3, h4, h5, h6, h7.trans ?_⟩
  have hE := setIntegral_norm_rgrad_excessFn_le_of_far (μ := μ) hn hμ hε hr hL hΨ hRic hq₁ hq₂ he
  have hG4 : 4 * ∫ y in U, G y ^ 2 ∂μ =
      ∫ y in U, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [hG]; ring)
  have hτr : 136 * (splitTau n ε L / r) * r * (μ U).toReal =
      136 * splitTau n ε L * (μ U).toReal := by field_simp
  rw [hG4, hτr]
  linarith

end IntermediateCurvature
