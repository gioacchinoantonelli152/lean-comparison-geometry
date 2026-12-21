module

public import RicciGeometry.Analysis.Segment

/-!
# The squared fundamental theorem of calculus along minimizing segments

Cauchy–Schwarz version of `RicciGeometry.ofReal_abs_sub_le_segmentIntegral` (lecture notes,
proof of Theorem 5.16, via the segment inequality of Section 14):
`|u(x) − u(y)|² ≤ d(x, y) · F_{|∇u|²}(x, y)`, where `F_f(x, y)` is the infimum over unit-speed
minimizing segments of `∫_0^{d(x,y)} f(γ t) dt`.

* `ofReal_sq_abs_sub_le_edist_mul_segmentIntegral`: the statement for a `C¹` function `u` on a
  complete Riemannian manifold.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

namespace RicciGeometry

open IntermediateCurvature

section Aux

/-- Cauchy–Schwarz on an interval for a measurable function in `ℝ≥0∞`:
`(∫_0^D h)² ≤ D ∫_0^D h²`. -/
theorem lintegral_Ioo_sq_le {h : ℝ → ℝ≥0∞} (hh : Measurable h) (D : ℝ) :
    (∫⁻ t in Ioo 0 D, h t) ^ 2 ≤ ENNReal.ofReal D * ∫⁻ t in Ioo 0 D, h t ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) D)) hpq
    (f := fun _ ↦ (1 : ℝ≥0∞)) (g := h) aemeasurable_const hh.aemeasurable
  simp only [Pi.mul_apply, one_mul, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero, ENNReal.rpow_ofNat] at H
  have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have H2 := pow_le_pow_left' H 2
  rwa [mul_pow, e2, e2, one_pow, one_mul] at H2

end Aux

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

/-- The squared fundamental theorem of calculus along one unit-speed minimizing segment. -/
theorem ofReal_sq_abs_sub_le_edist_mul_lintegral_of_isUnitSegment {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 u) {x y : M} {γ : ℝ → M} (hγ : IsUnitSegment x y γ) :
    ENNReal.ofReal (|u x - u y| ^ 2) ≤ edist x y *
      ∫⁻ t in Ioo 0 (edist x y).toReal, ENNReal.ofReal (‖rgrad (E := E) u (γ t)‖ ^ 2) := by
  rcases (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (edist x y).toReal).eq_or_lt with hD | hD
  · have hxy : x = y := by
      obtain ⟨h0, h1, -⟩ := hγ
      rw [← hD] at h1
      rw [← h0, ← h1]
    simp [hxy]
  have hne : edist x y ≠ ⊤ := fun h ↦ by simp [h] at hD
  set D := (edist x y).toReal with hDdef
  obtain ⟨θ, hθ, -, hγe⟩ := hγ.exists_eq_expMap (E := E) hD
  set g : ℝ → ℝ := fun s ↦ u (expMap (E := E) x (s • θ : E)) with hg
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ ↦ expMap (E := E) x (s • θ : E)) := by
    have h := contMDiffOn_expMap_smul_curve (E := E) x θ
    rw [geodesicDomain_eq_univ] at h
    exact contMDiffOn_univ.mp h
  have hgC : ContDiff ℝ 1 g := contMDiff_iff_contDiff.mp (hu.comp (hcurve.of_le (by simp)))
  have hg0 : g 0 = u x := by
    simp only [hg]
    rw [← hγe 0 ⟨le_rfl, hD.le⟩, hγ.1]
  have hgD : g D = u y := by
    simp only [hg]
    rw [← hγe D ⟨hD.le, le_rfl⟩, hγ.2.1]
  have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hgC.contDiffOn hD.le
  rw [hg0, hgD, Real.enorm_eq_ofReal_abs, abs_sub_comm, ← restrict_Ioo_eq_restrict_Icc] at h
  have hmeas : Measurable fun t : ℝ ↦ ‖deriv g t‖ₑ :=
    (hgC.continuous_deriv le_rfl).measurable.enorm
  have hcs := lintegral_Ioo_sq_le hmeas D
  have hsq : ENNReal.ofReal (|u x - u y| ^ 2) ≤ (∫⁻ t in Ioo 0 D, ‖deriv g t‖ₑ) ^ 2 := by
    rw [ENNReal.ofReal_pow (abs_nonneg _)]
    exact pow_le_pow_left' h 2
  have hpt : ∀ t ∈ Ioo 0 D, ‖deriv g t‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖rgrad (E := E) u (γ t)‖ ^ 2) := by
    intro t ht
    have hd : HasDerivAt g
        (mvfderiv 𝓘(ℝ, E) u (expMap (E := E) x (t • θ : E)) (dExp x (t • θ) θ)) t :=
      hasDerivAt_comp_expMap_smul ((hu _).mdifferentiableAt one_ne_zero)
    rw [hd.deriv, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      hγe t (Ioo_subset_Icc_self ht)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_mvfderiv_le_norm_rgrad u _ _).trans (le_of_eq ?_)) 2)
    rw [norm_dExp_smul_self (mem_geodesicDomain_of_complete x θ t), hθ, mul_one]
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioo hpt
  rw [← ENNReal.ofReal_toReal hne]
  exact hsq.trans (hcs.trans (mul_le_mul' le_rfl hint))

/-- **Squared FTC along minimizing segments** (Cauchy–Schwarz form of
`ofReal_abs_sub_le_segmentIntegral`): for a `C¹` function `u` on a complete Riemannian manifold,
`|u(x) − u(y)|² ≤ d(x, y) · F_{|∇u|²}(x, y)`, where `F_f(x, y)` is the infimum over unit-speed
minimizing segments `γ` from `x` to `y` of `∫_0^{d(x,y)} f(γ t) dt`. -/
theorem ofReal_sq_abs_sub_le_edist_mul_segmentIntegral {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 u) (x y : M) :
    ENNReal.ofReal (|u x - u y| ^ 2) ≤
      edist x y * segmentIntegral (fun z ↦ ENNReal.ofReal (‖rgrad (E := E) u z‖ ^ 2)) x y := by
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hne : edist x y = ⊤
  · have : segmentIntegral (fun z ↦ ENNReal.ofReal (‖rgrad (E := E) u z‖ ^ 2)) x y = ⊤ := by
      refine iInf_eq_top.2 fun γ ↦ iInf_eq_top.2 fun hγ ↦ ?_
      obtain ⟨h0, h1, -⟩ := hγ
      rw [hne] at h1
      simp only [ENNReal.toReal_top] at h1
      exact absurd (h0.symm.trans h1) hxy
    rw [this, hne, ENNReal.top_mul_top]
    exact le_top (a := ENNReal.ofReal (|u x - u y| ^ 2))
  · have h0 : edist x y ≠ 0 := by simpa using hxy
    unfold segmentIntegral
    rw [ENNReal.mul_iInf_of_ne h0 hne]
    refine le_iInf fun γ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne h0 hne]
    exact le_iInf fun hγ ↦ ofReal_sq_abs_sub_le_edist_mul_lintegral_of_isUnitSegment hu hγ

end Main

end RicciGeometry
