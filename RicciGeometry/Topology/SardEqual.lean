module

public import RicciGeometry.Topology.SardLinear
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sard's theorem in equal dimensions

* `addHaar_image_eq_zero_of_not_surjective` — for `f : E → F` between finite-dimensional real
  spaces of the same dimension, with a derivative within `s` at every point of `s` which is not
  surjective, `f '' s` is null for every additive Haar measure on `F` (no measurability
  assumption on `s`);
* **`volume_image_critical_eq_zero`** — Sard in equal dimension: for `S ⊆ ℝⁿ` open and `f`
  `C¹` on `S`, the image of the critical set `{x ∈ S | Df(x) not surjective}` is Lebesgue-null.

Derived from Mathlib's `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`.
-/

@[expose] public section

namespace RicciGeometry

open Set MeasureTheory Module

/-- Equal-dimensional Sard lemma between two (possibly different) finite-dimensional spaces of
the same dimension, for an arbitrary set of points with non-surjective derivative. -/
theorem addHaar_image_eq_zero_of_not_surjective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ E = finrank ℝ F) {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E}
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hs : ∀ x ∈ s, ¬ Function.Surjective (f' x)) :
    μ (f '' s) = 0 := by
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hdim.symm
  have h : (Measure.addHaar : Measure E) ((e ∘ f) '' s) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun x => (e : F →L[ℝ] E).comp (f' x))
    · intro x hx
      exact (e : F →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt x (hf' x hx)
    · intro x hx
      by_contra hdet
      apply hs x hx
      have hdet' : LinearMap.det (((e : F →L[ℝ] E).comp (f' x) : E →L[ℝ] E) : E →ₗ[ℝ] E)
          ≠ 0 := hdet
      have hinj : Function.Injective
          (((e : F →L[ℝ] E).comp (f' x) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hk
        exact hdet' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)
      have hsurj := LinearMap.injective_iff_surjective.1 hinj
      intro y
      obtain ⟨z, hz⟩ := hsurj (e y)
      exact ⟨z, e.injective (by simpa using hz)⟩
  have := measure_preimage_eq_zero_of_equiv μ Measure.addHaar e h
  rwa [image_comp, Set.preimage_image_eq _ e.injective] at this

/-- **Sard's theorem in equal dimension.** For `S ⊆ ℝⁿ` open and `f : ℝⁿ → ℝⁿ` of class `C¹` on
`S`, the image of the critical set `{x ∈ S | Df(x) is not surjective}` has Lebesgue measure
zero. -/
theorem volume_image_critical_eq_zero {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 1 f S) :
    volume (f '' {x ∈ S | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  refine addHaar_image_eq_zero_of_not_surjective volume rfl (f' := fderiv ℝ f) ?_
    (fun x hx => hx.2)
  intro x hx
  exact ((hf.differentiableOn one_ne_zero x hx.1).differentiableAt
    (hS.mem_nhds hx.1)).hasFDerivAt.hasFDerivWithinAt

end RicciGeometry
