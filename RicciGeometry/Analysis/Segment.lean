module

public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Analysis.Cutoff

/-!
# The fundamental theorem of calculus along minimizing segments

Lecture notes, proof of Corollary 14.3 (p. 83–84), first step:
`|u(x) − u(y)| ≤ ∫_0^1 d(x, y) |∇u|(c_{x,y}(t)) dt` for a smooth `u` and a minimizing segment
`c_{x,y}` from `x` to `y`. Here it is stated in the arclength parametrization of the source project
(`IntermediateCurvature.segmentIntegral`, the infimum over unit-speed minimizing segments `γ` from
`x` to `y` of `∫_0^{d(x,y)} f(γ t) dt`), which is the form consumed by
`IntermediateCurvature.segment_inequality_of_continuous`:
`d(x,y) ∫_0^1 f(c(t)) dt = ∫_0^{d(x,y)} f(γ(s)) ds` for `c(t) = γ(t d(x, y))`.

* `ofReal_abs_sub_le_segmentIntegral`: for `u` of class `C¹` on a complete Riemannian manifold,
  `|u(x) − u(y)| ≤ F_{|∇u|}(x, y)` (trivially true, `F = ∞`, when there is no segment).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

/-- **FTC along minimizing segments** (lecture notes, proof of Corollary 14.3, p. 84). For a `C¹`
function `u` on a complete Riemannian manifold and any `x, y`,
`|u(x) − u(y)| ≤ F_{|∇u|}(x, y)`, where `F_f(x, y)` is the infimum over unit-speed minimizing
segments `γ` from `x` to `y` of `∫_0^{d(x,y)} f(γ t) dt`. -/
theorem ofReal_abs_sub_le_segmentIntegral {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 u)
    (x y : M) :
    ENNReal.ofReal |u x - u y| ≤
      segmentIntegral (fun z ↦ ENNReal.ofReal ‖rgrad (E := E) u z‖) x y := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  rcases (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (edist x y).toReal).eq_or_lt with hD | hD
  · have hxy : x = y := by
      obtain ⟨h0, h1, -⟩ := hγ
      rw [← hD] at h1
      rw [← h0, ← h1]
    simp [hxy]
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
  refine h.trans (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
  have hd : HasDerivAt g
      (mvfderiv 𝓘(ℝ, E) u (expMap (E := E) x (t • θ : E)) (dExp x (t • θ) θ)) t :=
    hasDerivAt_comp_expMap_smul ((hu _).mdifferentiableAt one_ne_zero)
  rw [hd.deriv, Real.enorm_eq_ofReal_abs, hγe t (Ioo_subset_Icc_self ht)]
  refine ENNReal.ofReal_le_ofReal ((abs_mvfderiv_le_norm_rgrad u _ _).trans (le_of_eq ?_))
  rw [norm_dExp_smul_self (mem_geodesicDomain_of_complete x θ t), hθ, mul_one]

end RicciGeometry
