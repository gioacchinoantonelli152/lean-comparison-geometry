module

public import RicciGeometry.Analysis.Poincare
public import RicciGeometry.Analysis.SegmentSq

/-!
# The local `L²` Poincaré inequality on balls, zero-mean form (proof of Theorem 5.16)

Setting as in `Analysis/Poincare.lean`, with `M` complete and connected, modelled on `𝔼 n`, `n ≥ 1`,
`μ` the Riemannian volume, `Ric ≥ (n − 1)k`, `k ≤ 0`.

* `lintegral_lintegral_sq_sub_eq_of_integral_eq_zero`: for a function of zero mean on `B`,
  `∫_B ∫_B (u x − u y)² = 2 |B| ∫_B u²`;
* `lintegral_sq_le_of_integral_eq_zero`: if `u` is smooth with `∫_{B_R(p)} u dμ = 0` then
  `∫_{B_R(p)} u² ≤ 2 · segConst (n − 1) (k R²) · R² · ∫_{B_{2R}(p)} |∇u|²`.

The proof applies the segment inequality to `f = |∇u|²`, combined with the squared fundamental
theorem of calculus `ofReal_sq_abs_sub_le_edist_mul_segmentIntegral`, and the identity above.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Double

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {B : Set M} {u : M → ℝ}

/-- The double-integral identity for a function of zero mean on a measurable set `B` of finite
measure: `∫_B ∫_B (u x − u y)² = 2 |B| ∫_B u²` (as `lintegral`s of `ofReal`). -/
theorem lintegral_lintegral_sq_sub_eq_of_integral_eq_zero (hB : MeasurableSet B)
    (hBfin : μ B ≠ ⊤) (hint : IntegrableOn (fun x ↦ u x ^ 2) B μ)
    (hu1 : IntegrableOn u B μ) (hzero : ∫ x in B, u x ∂μ = 0) :
    ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((u x - u y) ^ 2) ∂μ ∂μ =
      ENNReal.ofReal (2 * μ.real B * ∫ x in B, u x ^ 2 ∂μ) := by
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa [Measure.restrict_apply_univ] using
    hBfin.lt_top⟩
  set a := μ.real B with ha
  set I2 := ∫ x in B, u x ^ 2 ∂μ with hI2
  have hI2' : 0 ≤ I2 := setIntegral_nonneg hB fun _ _ ↦ sq_nonneg _
  have hinner : ∀ x : M, ∫ y in B, (u x - u y) ^ 2 ∂μ = a * u x ^ 2 + I2 := by
    intro x
    have e : (fun y ↦ (u x - u y) ^ 2) = fun y ↦ (u x ^ 2 - 2 * u x * u y) + u y ^ 2 := by
      funext y; ring
    have h1 : IntegrableOn (fun y ↦ u x ^ 2 - 2 * u x * u y) B μ :=
      (integrableOn_const hBfin).sub (hu1.const_mul _)
    rw [e, integral_add h1 hint, integral_sub (integrableOn_const hBfin) (hu1.const_mul _),
      integral_const_mul, hzero, setIntegral_const, smul_eq_mul]
    ring
  have hinnerL : ∀ x : M, ∫⁻ y in B, ENNReal.ofReal ((u x - u y) ^ 2) ∂μ =
      ENNReal.ofReal (a * u x ^ 2 + I2) := by
    intro x
    rw [← hinner x]
    have e : (fun y ↦ (u x - u y) ^ 2) = fun y ↦ (u x ^ 2 - 2 * u x * u y) + u y ^ 2 := by
      funext y; ring
    have h1 : IntegrableOn (fun y ↦ u x ^ 2 - 2 * u x * u y) B μ :=
      (integrableOn_const hBfin).sub (hu1.const_mul _)
    have h2 : IntegrableOn (fun y ↦ (u x - u y) ^ 2) B μ := by
      rw [e]; exact h1.add hint
    exact (ofReal_integral_eq_lintegral_ofReal h2
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hinnerL]
  have h3 : IntegrableOn (fun x ↦ a * u x ^ 2 + I2) B μ :=
    (hint.const_mul a).add (integrableOn_const hBfin)
  rw [← ofReal_integral_eq_lintegral_ofReal h3
    (Filter.Eventually.of_forall fun x ↦ by positivity)]
  congr 1
  rw [integral_add (hint.const_mul a) (integrableOn_const hBfin), integral_const_mul,
    setIntegral_const, smul_eq_mul]
  ring

end Double

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Local `L²` Poincaré inequality, zero-mean form** (proof of Theorem 5.16, lecture notes
pp. 29–30; Section 14). Let `(Mⁿ, g)`, `n ≥ 1`, be complete and connected with `Ric ≥ (n − 1)k`,
`k ≤ 0`, `μ` its Riemannian volume, `u` smooth with `∫_{B_R(p)} u = 0`. Then
`∫_{B_R(p)} u² ≤ 2 · segConst (n − 1) (k R²) · R² · ∫_{B_{2R}(p)} |∇u|²`. -/
theorem lintegral_sq_le_of_integral_eq_zero [CompleteSpace M] [ConnectedSpace M] (hn : 1 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R)
    (hzero : ∫ x in eball p (ENNReal.ofReal R), u x ∂μ = 0) :
    ∫⁻ x in eball p (ENNReal.ofReal R), ENNReal.ofReal (u x ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * segConst (n - 1) (k * R ^ 2) * R ^ 2) *
        ∫⁻ x in eball p (ENNReal.ofReal (2 * R)),
          ENNReal.ofReal (‖rgrad (E := 𝔼 n) u x‖ ^ 2) ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hRic' : RicciGE (m + 1) M (m * k) := by
    have e : (((m + 1 : ℕ) : ℝ) - 1) * k = m * k := by push_cast; ring
    rwa [e] at hRic
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  simp only [Nat.add_sub_cancel]
  set B := eball p (ENNReal.ofReal R) with hB
  set S := segConst m (k * R ^ 2) with hS
  have hS0 : 0 < S := segConst_pos _ _
  have hcpt : IsCompact (closedEBall p (ENNReal.ofReal R)) :=
    isCompact_closedEBall_of_complete (m + 1) p ENNReal.ofReal_ne_top
  have hBfin : μ B < ⊤ := (measure_mono eball_subset_closedEBall).trans_lt hcpt.measure_lt_top
  have hBpos : 0 < μ B := measure_eball_pos hμ p hR
  have huc : Continuous u := hu.continuous
  have hintu : IntegrableOn u B μ :=
    (huc.continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall
  have hintu2 : IntegrableOn (fun x ↦ u x ^ 2) B μ :=
    ((huc.pow 2).continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall
  set a := μ.real B with ha
  have hμB : μ B = ENNReal.ofReal a := by
    rw [ha, measureReal_def, ENNReal.ofReal_toReal hBfin.ne]
  have ha0 : 0 < a := by
    rw [ha, measureReal_def]; exact ENNReal.toReal_pos hBpos.ne' hBfin.ne
  set I2 := ∫ x in B, u x ^ 2 ∂μ with hI2
  have hI20 : 0 ≤ I2 := setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ sq_nonneg _
  have hLeft : ∫⁻ x in B, ENNReal.ofReal (u x ^ 2) ∂μ = ENNReal.ofReal I2 :=
    (ofReal_integral_eq_lintegral_ofReal hintu2 (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _)).symm
  have hdouble := lintegral_lintegral_sq_sub_eq_of_integral_eq_zero (μ := μ)
    isOpen_eball.measurableSet hBfin.ne hintu2 hintu hzero
  -- the segment inequality for `f = |∇u|²`
  set J := ∫⁻ y in eball p (ENNReal.ofReal (2 * R)), ENNReal.ofReal (‖rgrad (E := 𝔼 (m + 1)) u y‖ ^ 2) ∂μ
    with hJ
  have hseg := segment_inequality_of_continuous_all hμ hk hRic'
    ((continuous_norm_rgrad hu).pow 2) p hR isOpen_eball.measurableSet
    isOpen_eball.measurableSet (subset_refl B) (subset_refl B)
  have hmeas : Measurable fun z : M × M ↦ ENNReal.ofReal ((u z.1 - u z.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((hu.continuous.measurable.comp measurable_fst).sub
        (hu.continuous.measurable.comp measurable_snd)).pow_const 2)
  have hupper : ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((u x - u y) ^ 2) ∂μ ∂μ ≤
      ENNReal.ofReal (2 * R) * (ENNReal.ofReal (S * R) * (μ B + μ B) * J) := by
    have hprod : ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((u x - u y) ^ 2) ∂μ ∂μ =
        ∫⁻ z in B ×ˢ B, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) ∂(μ.prod μ) := by
      rw [← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
    rw [hprod]
    have hpt : ∫⁻ z in B ×ˢ B, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) ∂(μ.prod μ) ≤
        ∫⁻ z in B ×ˢ B, ENNReal.ofReal (2 * R) * segmentIntegral
          (fun y ↦ ENNReal.ofReal (‖rgrad (E := 𝔼 (m + 1)) u y‖ ^ 2)) z.1 z.2 ∂(μ.prod μ) := by
      refine setLIntegral_mono' (isOpen_eball.measurableSet.prod isOpen_eball.measurableSet) ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only at hx hy ⊢
      have hxy : edist x y ≤ ENNReal.ofReal (2 * R) := by
        calc edist x y ≤ edist x p + edist p y := edist_triangle _ _ _
          _ ≤ ENNReal.ofReal R + ENNReal.ofReal R :=
            add_le_add (mem_eball.1 hx).le (by rw [edist_comm]; exact (mem_eball.1 hy).le)
          _ = ENNReal.ofReal (2 * R) := by
            rw [← ENNReal.ofReal_add hR.le hR.le]; congr 1; ring
      have h := ofReal_sq_abs_sub_le_edist_mul_segmentIntegral (E := 𝔼 (m + 1))
        (hu.of_le (by simp)) x y
      rw [sq_abs] at h
      exact h.trans (by gcongr)
    refine hpt.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hseg
  rw [hdouble, hμB] at hupper
  -- cancel `2a`
  have e1 : ENNReal.ofReal (2 * R) * (ENNReal.ofReal (S * R) * (ENNReal.ofReal a +
      ENNReal.ofReal a) * J) = ENNReal.ofReal (2 * a) *
        (ENNReal.ofReal (2 * S * R ^ 2) * J) := by
    rw [← ENNReal.ofReal_add ha0.le ha0.le, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← mul_assoc (ENNReal.ofReal (2 * R)), ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc (ENNReal.ofReal (2 * a)), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  rw [e1, ENNReal.ofReal_mul (by positivity)] at hupper
  rw [hLeft]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 hupper

end Main

end RicciGeometry
