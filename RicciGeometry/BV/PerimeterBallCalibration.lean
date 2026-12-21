module

public import RicciGeometry.BV.PerimeterBallCalibrationStep
public import RicciGeometry.BV.JoiningCutoff

/-!
# The calibration lower bound for Theorem 8.5

Lecture notes, Theorem 8.5 (pp. 45--49).  For `M` modelled on `𝔼 (m + 1)` (`m ≥ 0`), complete and
connected, `Ric ≥ m κ`, `μ` the Riemannian volume, `p ∈ M` with an orthonormal coordinate `L`, and
`0 < r < t` with `κ ≤ 0 ∨ t < π / √κ`:
`P_pol(t) / S(t) ≤ P(B_r(p)) / S(r)`  (`polarPerimeter_div_le_perimeter_div`),
where `S = modelArea (m + 1) κ`, `P_pol = polarPerimeter p L` is the polar perimeter and
`P(B_r(p)) = perimeter (m + 1) μ (eball p (ofReal r))` (Definition 6.9, possibly `⊤`).

Proof: `calibration_step` for the clamped approximants `ramp 1 0 ∘ u_j` of `χ_{B_r}` with energies
converging to `P(B_r)` (`calibration_limit`), the pushforward of `μ` by the distance
(`lintegral_comp_dist_eq_lintegral_polarPerimeter`) and the monotonicity of `P_pol / S`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

theorem mem_closedEBall_of_distFn_le {p x : M} {R : ℝ} (h : distFn p x ≤ R) :
    x ∈ closedEBall p (ENNReal.ofReal R) := by
  rw [mem_closedEBall, edist_comm]
  have hne := edist_ne_top_of_connectedSpace p x
  calc edist p x = ENNReal.ofReal (distFn p x) := (ENNReal.ofReal_toReal hne).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal h

theorem ofReal_mul_enorm {C : ℝ} (hC : 0 ≤ C) (t : ℝ) :
    ENNReal.ofReal (C * |t|) = ENNReal.ofReal C * ‖t‖ₑ := by
  rw [ENNReal.ofReal_mul hC, Real.enorm_eq_ofReal_abs]

/-- **The limit of the calibration inequality** (`j → ∞` in `calibration_step`): if `P(B_r) < ⊤`,
`∫ fall(ρ) / S(ρ) ≤ P(B_r) / c` where `c ≤ S` on the window. -/
theorem calibration_limit {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r η c : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hη2 : 2 * η < r) (hsn : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < sn κ τ) (hc : 0 < c)
    (hS : ∀ τ ∈ Icc (r - 2 * η) (r + η), c ≤ modelArea (m + 1) κ τ)
    (hP : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) < ⊤) :
    ∫⁻ x, ENNReal.ofReal (calibFall r η (distFn p x) *
        calibW m κ (r - 2 * η) (r + η) (distFn p x)) ∂μ ≤
      perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) * ENNReal.ofReal c⁻¹ := by
  classical
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hSpos : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < modelArea (m + 1) κ τ :=
    fun τ hτ ↦ hc.trans_le (hS τ hτ)
  have hab : r - 2 * η ≤ r + η := by linarith
  set χ : M → ℝ := (eball p (ENNReal.ofReal r)).indicator (1 : M → ℝ) with hχ
  set ρ : M → ℝ := distFn p with hρ
  set W : ℝ → ℝ := calibW m κ (r - 2 * η) (r + η) with hW
  set P := perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) with hPdef
  set C : ℝ := η⁻¹ * c⁻¹ with hCdef
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨u, hu, hutend⟩ := exists_isLipApprox_tendsto (n := m + 1) (μ := μ) (f := χ) (A := univ)
    isOpen_univ (by exact hP)
  set K : Set M := closedEBall p (ENNReal.ofReal (r + η)) with hK
  have hKc : IsCompact K :=
    isCompact_closedEBall_of_complete (m + 1) p ENNReal.ofReal_ne_top
  have hKm : MeasurableSet K := isClosed_closedEBall.measurableSet
  have hδ : Tendsto (fun j ↦ ∫⁻ x in K, ‖u j x - χ x‖ₑ ∂μ) atTop (𝓝 0) :=
    hu.2 K (subset_univ _) hKc
  have hE : Tendsto (fun j ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (u j) x‖ ∂μ) atTop
      (𝓝 P) := by
    have h := hutend
    simp only [Measure.restrict_univ] at h
    exact h
  have hχm : Measurable χ := measurable_one.indicator Metric.isOpen_eball.measurableSet
  have hχ01 : ∀ x, χ x = 0 ∨ χ x = 1 := fun x ↦ by
    by_cases h : x ∈ eball p (ENNReal.ofReal r) <;> simp [hχ, h]
  have hχ1 : ∀ x, ρ x < r → χ x = 1 := fun x hx ↦ by
    have : x ∈ eball p (ENNReal.ofReal r) := (distFn_lt_iff hr).1 hx
    simp [hχ, this]
  have hχ0 : ∀ x, r ≤ ρ x → χ x = 0 := fun x hx ↦ by
    have : x ∉ eball p (ENNReal.ofReal r) := fun h ↦ not_lt.2 hx ((distFn_lt_iff hr).2 h)
    simp [hχ, this]
  have hum : ∀ j, Measurable (u j) := fun j ↦ (continuousOn_univ.1 (hu.1 j).continuousOn).measurable
  have hρm : Measurable ρ := (continuous_distFn p).measurable
  obtain ⟨KW, hKW⟩ := lipschitzWith_calibW (m := m) (κ := κ) hab hSpos
  have hWm : Measurable W := hKW.continuous.measurable
  have hW0 : ∀ τ, 0 < W τ := calibW_pos hab hSpos
  have hWb : ∀ τ, W τ ≤ c⁻¹ := calibW_le hab hc hS
  have key : ∀ j, ∫⁻ x, ENNReal.ofReal (calibFall r η (ρ x) * W (ρ x)) ∂μ ≤
      2 * ENNReal.ofReal C * ∫⁻ x in K, ‖u j x - χ x‖ₑ ∂μ +
        ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (u j) x‖ ∂μ := by
    intro j
    set v : M → ℝ := fun x ↦ ramp 1 0 (u j x) with hv
    have hvl : LocallyLipschitzOn univ v := locallyLipschitzOn_ramp_comp one_pos 0 (hu.1 j)
    have hv0 : ∀ x, 0 ≤ v x := fun x ↦ ramp_nonneg _ _ _
    have hv1 : ∀ x, v x ≤ 1 := fun x ↦ ramp_le_one _ _ _
    have hvm : Measurable v := (continuousOn_univ.1 hvl.continuousOn).measurable
    have hvχ : ∀ x, |v x - χ x| ≤ |u j x - χ x| := fun x ↦ by
      have hχr : ramp 1 0 (χ x) = χ x := by
        rcases hχ01 x with h | h <;> rw [h]
        · exact ramp_eq_zero le_rfl one_pos
        · exact ramp_eq_one (by linarith) one_pos
      have := (lipschitzWith_ramp (ε := 1) one_pos 0).dist_le_mul (u j x) (χ x)
      rw [hχr, Real.dist_eq, Real.dist_eq] at this
      simpa using this
    have hstep := calibration_step hRic hμ p hη hη2 hsn hc hS hvl hv0 hv1
    -- the three pointwise estimates
    have hbd : ∀ b : ℝ → ℝ, (∀ τ, 0 ≤ b τ) → (∀ τ, b τ ≤ η⁻¹) → ∀ x,
        0 ≤ b (ρ x) * W (ρ x) ∧ b (ρ x) * W (ρ x) ≤ C := fun b hb0 hb1 x ↦
      ⟨mul_nonneg (hb0 _) (hW0 _).le,
        mul_le_mul (hb1 _) (hWb _) (hW0 _).le (inv_pos.2 hη).le⟩
    have hFW : ∀ x, ENNReal.ofReal (calibFall r η (ρ x) * W (ρ x)) ≤
        ENNReal.ofReal ((1 - v x) * (calibFall r η (ρ x) * W (ρ x))) +
          ENNReal.ofReal C * K.indicator (fun x ↦ ‖v x - χ x‖ₑ) x := by
      intro x
      by_cases hf : calibFall r η (ρ x) = 0
      · rw [hf]; simp
      have hmem : ρ x ∈ Ioo r (r + η) := by
        by_contra h; exact hf (Set.indicator_of_notMem h _)
      have hxK : x ∈ K := mem_closedEBall_of_distFn_le hmem.2.le
      have hχx := hχ0 x hmem.1.le
      rw [Set.indicator_of_mem hxK, ← ofReal_mul_enorm hC0]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      obtain ⟨-, hle⟩ := hbd (calibFall r η) (calibFall_nonneg hη) (calibFall_le hη) x
      rw [hχx, sub_zero, abs_of_nonneg (hv0 x)]
      nlinarith [mul_nonneg (hv0 x) (sub_nonneg.2 hle)]
    have hRW : ∀ x, ENNReal.ofReal ((1 - v x) * (calibRise r η (ρ x) * W (ρ x))) ≤
        ENNReal.ofReal C * K.indicator (fun x ↦ ‖v x - χ x‖ₑ) x := by
      intro x
      by_cases hf : calibRise r η (ρ x) = 0
      · rw [hf]; simp
      have hmem : ρ x ∈ Ioo (r - 2 * η) (r - η) := by
        by_contra h; exact hf (Set.indicator_of_notMem h _)
      have hxK : x ∈ K := mem_closedEBall_of_distFn_le (by linarith [hmem.2])
      have hχx := hχ1 x (by linarith [hmem.2])
      rw [Set.indicator_of_mem hxK, ← ofReal_mul_enorm hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨-, hle⟩ := hbd (calibRise r η) (calibRise_nonneg hη) (calibRise_le hη) x
      rw [hχx, abs_of_nonpos (by linarith [hv1 x])]
      nlinarith [mul_nonneg (sub_nonneg.2 (hv1 x)) (sub_nonneg.2 hle)]
    have hfm : Measurable fun x ↦ ENNReal.ofReal ((1 - v x) * (calibFall r η (ρ x) * W (ρ x))) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub hvm).mul
        (((measurable_calibFall r η).comp hρm).mul (hWm.comp hρm)))
    have hQ : ∫⁻ x, ENNReal.ofReal (calibFall r η (ρ x) * W (ρ x)) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal ((1 - v x) * (calibFall r η (ρ x) * W (ρ x))) ∂μ +
          ENNReal.ofReal C * ∫⁻ x in K, ‖v x - χ x‖ₑ ∂μ := by
      refine (lintegral_mono hFW).trans ?_
      rw [lintegral_add_left hfm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator hKm]
    have hR : ∫⁻ x, ENNReal.ofReal ((1 - v x) * (calibRise r η (ρ x) * W (ρ x))) ∂μ ≤
        ENNReal.ofReal C * ∫⁻ x in K, ‖v x - χ x‖ₑ ∂μ := by
      refine (lintegral_mono hRW).trans (le_of_eq ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hKm]
    have hGr : ∫⁻ x, ENNReal.ofReal (calibH m κ r η (ρ x) *
        ‖rgrad (E := 𝔼 (m + 1)) v x‖) ∂μ ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (u j) x‖ ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hud : ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (u j) x := by
        simpa [Measure.restrict_univ] using
          ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ (hu.1 j)
      refine lintegral_mono_ae (hud.mono fun x hd ↦ ?_)
      have hfc : ContinuousAt (u j) x := (hu.1 j).continuousOn.continuousAt Filter.univ_mem
      have hg := norm_rgrad_ramp_le (n := m + 1) (ε := 1) one_pos 0 hfc hd
      have hg' : ‖rgrad (E := 𝔼 (m + 1)) v x‖ ≤ ‖rgrad (E := 𝔼 (m + 1)) (u j) x‖ := by
        refine hg.trans ?_
        split_ifs
        · simp
        · exact norm_nonneg _
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (calibH_le hη hc hS _) hg' (norm_nonneg _)
        (inv_nonneg.2 hc.le))
    have hδle : ∫⁻ x in K, ‖v x - χ x‖ₑ ∂μ ≤ ∫⁻ x in K, ‖u j x - χ x‖ₑ ∂μ := by
      refine setLIntegral_mono' hKm fun x _ ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hvχ x)
    set δv := ∫⁻ x in K, ‖v x - χ x‖ₑ ∂μ
    set δu := ∫⁻ x in K, ‖u j x - χ x‖ₑ ∂μ
    set E := ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (u j) x‖ ∂μ
    have hmono : ENNReal.ofReal C * δv ≤ ENNReal.ofReal C * δu := mul_le_mul' le_rfl hδle
    calc _ ≤ (ENNReal.ofReal C * δv + ENNReal.ofReal c⁻¹ * E) + ENNReal.ofReal C * δv :=
          hQ.trans (add_le_add (hstep.trans (add_le_add hR hGr)) le_rfl)
      _ ≤ (ENNReal.ofReal C * δu + ENNReal.ofReal c⁻¹ * E) + ENNReal.ofReal C * δu :=
          add_le_add (add_le_add hmono le_rfl) hmono
      _ = 2 * ENNReal.ofReal C * δu + ENNReal.ofReal c⁻¹ * E := by ring
  have hlim : Tendsto (fun j ↦ 2 * ENNReal.ofReal C * ∫⁻ x in K, ‖u j x - χ x‖ₑ ∂μ +
      ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (u j) x‖ ∂μ) atTop
      (𝓝 (2 * ENNReal.ofReal C * 0 + ENNReal.ofReal c⁻¹ * P)) :=
    (ENNReal.Tendsto.const_mul hδ (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      ENNReal.ofReal_ne_top))).add
      (ENNReal.Tendsto.const_mul hE (Or.inr ENNReal.ofReal_ne_top))
  have := ge_of_tendsto' hlim key
  simpa [mul_comm] using this

variable {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- **The polar side**: `P_pol(t) / S(t) ≤ ∫ fall(ρ) / S(ρ) dμ` for `r + η ≤ t` (pushforward of `μ` by
the distance and monotonicity of `P_pol / S`). -/
theorem polar_le_lintegral_fall {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {r η t : ℝ} (hr : 0 < r)
    (hη : 0 < η) (hη2 : 2 * η < r) (hrt : r + η ≤ t) (hκ : κ ≤ 0 ∨ t < π / √κ)
    (hsn : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < sn κ τ) :
    polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) ≤
      ∫⁻ x, ENNReal.ofReal (calibFall r η (distFn p x) *
        calibW m κ (r - 2 * η) (r + η) (distFn p x)) ∂μ := by
  have hSpos : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < modelArea (m + 1) κ τ :=
    fun τ hτ ↦ modelArea_pos_of_sn_pos (hsn τ hτ)
  have hab : r - 2 * η ≤ r + η := by linarith
  obtain ⟨KW, hKW⟩ := lipschitzWith_calibW (m := m) (κ := κ) hab hSpos
  have hmeas : Measurable fun τ ↦ ENNReal.ofReal (calibFall r η τ *
      calibW m κ (r - 2 * η) (r + η) τ) :=
    ENNReal.measurable_ofReal.comp ((measurable_calibFall r η).mul hKW.continuous.measurable)
  have hpush := lintegral_comp_dist_eq_lintegral_polarPerimeter hμ hL hmeas
  have hdist : ∀ x : M, (edist x p).toReal = distFn p x := fun x ↦ by rw [edist_comm]; rfl
  simp only [hdist] at hpush
  rw [hpush]
  set R := polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) with hR
  have hηinv : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
  calc R = ENNReal.ofReal η⁻¹ * R * ENNReal.ofReal (r + η - r) := by
        rw [show r + η - r = η by ring, mul_assoc, mul_comm R, ← mul_assoc, hηinv, one_mul]
    _ = ∫⁻ τ in Ioo r (r + η), ENNReal.ofReal η⁻¹ * R := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ τ in Ioo r (r + η), ENNReal.ofReal (calibFall r η τ *
          calibW m κ (r - 2 * η) (r + η) τ) * polarPerimeter p L τ := by
        refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
        have hτI : τ ∈ Icc (r - 2 * η) (r + η) := ⟨by linarith [hτ.1], hτ.2.le⟩
        have hfall : calibFall r η τ = η⁻¹ := Set.indicator_of_mem hτ _
        have hWτ := calibW_eq_of_mem (m := m) (κ := κ) hτI
        have hSτ := hSpos τ hτI
        have hwin : κ ≤ 0 ∨ τ < π / √κ := hκ.imp_right fun h ↦ (hτ.2.trans_le hrt).trans h
        have hanti := antitoneOn_polarPerimeter_div_modelArea (p := p) hRic hL
          (show τ ∈ {t | 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ)} from ⟨by linarith [hτ.1], hwin⟩)
          (show t ∈ {t | 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ)} from ⟨by linarith, hκ⟩)
          (by linarith [hτ.2])
        simp only at hanti
        rw [hfall, hWτ, ENNReal.ofReal_mul (inv_nonneg.2 hη.le),
          ENNReal.ofReal_inv_of_pos hSτ, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rw [mul_comm, ← div_eq_mul_inv]
        exact hanti
    _ ≤ ∫⁻ τ in Ioi 0, ENNReal.ofReal (calibFall r η τ *
          calibW m κ (r - 2 * η) (r + η) τ) * polarPerimeter p L τ :=
        lintegral_mono_set fun τ hτ ↦ by
          have : 0 < r := hr
          exact (show (0 : ℝ) < τ by linarith [hτ.1])

/-- **Calibration lower bound for Theorem 8.5** (lecture notes, Theorem 8.5 (i), (iv), (v)): for
`n = m + 1 ≥ 1`, complete connected `M` with `Ric ≥ m κ`, Riemannian volume `μ`, an orthonormal
coordinate `L` at `p`, and `0 < r < t` with `κ ≤ 0 ∨ t < π / √κ`,
`P_pol(t) / S(t) ≤ P(B_r(p)) / S(r)` (in `ℝ≥0∞`; trivial when the perimeter is infinite). -/
theorem polarPerimeter_div_le_perimeter_div {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (hκ : κ ≤ 0 ∨ t < π / √κ) :
    polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) ≤
      perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea (m + 1) κ r) := by
  have hSr : 0 < modelArea (m + 1) κ r :=
    modelArea_pos_anyK (Nat.add_one_pos m) hr (hκ.imp_right fun h ↦ hrt.trans h)
  have hSr0 : ENNReal.ofReal (modelArea (m + 1) κ r) ≠ 0 := (ENNReal.ofReal_pos.2 hSr).ne'
  set R := polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) with hR
  set P := perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) with hPdef
  by_cases hPtop : P = ⊤
  · rw [hPtop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  have hRle : R ≤ 1 := polarPerimeter_div_modelArea_le_one hRic hL t
  have hRtop : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hRle
  have hδ : ∀ δ ∈ Ioo 0 (modelArea (m + 1) κ r),
      R * ENNReal.ofReal (modelArea (m + 1) κ r - δ) ≤ P := by
    intro δ hδ
    have hcr : ContinuousAt (modelArea (m + 1) κ) r := (continuous_modelArea (m + 1) κ).continuousAt
    obtain ⟨ε, hε, hεS0⟩ := Metric.continuousAt_iff.1 hcr δ hδ.1
    have hεS : ∀ τ : ℝ, dist τ r < ε →
        dist (modelArea (m + 1) κ τ) (modelArea (m + 1) κ r) < δ := fun τ h ↦ hεS0 h
    set η : ℝ := min (ε / 4) (min (r / 4) ((t - r) / 2)) with hη
    have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have hη1 : η ≤ ε / 4 := min_le_left _ _
    have hη2 : η ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ (t - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hc : 0 < modelArea (m + 1) κ r - δ := sub_pos.2 hδ.2
    have hS : ∀ τ ∈ Icc (r - 2 * η) (r + η), modelArea (m + 1) κ r - δ ≤ modelArea (m + 1) κ τ :=
      fun τ hτ ↦ by
        have := hεS τ (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.1, this.2]
    have hsn : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < sn κ τ := fun τ hτ ↦
      sn_pos_of_lt_modelRadius (by linarith [hτ.1])
        (hκ.imp_right fun h ↦ (show τ < t by linarith [hτ.2]).trans h)
    have h1 := polar_le_lintegral_fall hRic hμ hL hr hη0 (by linarith) (by linarith) hκ hsn
    have h2 := calibration_limit hRic hμ p hr hη0 (by linarith) hsn hc hS (lt_top_iff_ne_top.2 hPtop)
    have h3 : R ≤ P * ENNReal.ofReal (modelArea (m + 1) κ r - δ)⁻¹ := h1.trans h2
    calc R * ENNReal.ofReal (modelArea (m + 1) κ r - δ)
        ≤ P * ENNReal.ofReal (modelArea (m + 1) κ r - δ)⁻¹ *
          ENNReal.ofReal (modelArea (m + 1) κ r - δ) := mul_le_mul' h3 le_rfl
      _ = P := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, mul_one]
  have hlim : Tendsto (fun δ : ℝ ↦ R * ENNReal.ofReal (modelArea (m + 1) κ r - δ)) (𝓝[>] 0)
      (𝓝 (R * ENNReal.ofReal (modelArea (m + 1) κ r))) := by
    have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (modelArea (m + 1) κ r - δ)) (𝓝 0)
        (𝓝 (ENNReal.ofReal (modelArea (m + 1) κ r))) := by
      have h1 : Tendsto (fun δ : ℝ ↦ modelArea (m + 1) κ r - δ) (𝓝 0)
          (𝓝 (modelArea (m + 1) κ r - 0)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at h1
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact ENNReal.Tendsto.const_mul (h0.mono_left nhdsWithin_le_nhds) (Or.inr hRtop)
  have hle : R * ENNReal.ofReal (modelArea (m + 1) κ r) ≤ P :=
    le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hSr) fun δ hδ' ↦ hδ δ hδ')
  exact (ENNReal.le_div_iff_mul_le (Or.inl hSr0) (Or.inl ENNReal.ofReal_ne_top)).2 hle

end RicciGeometry
