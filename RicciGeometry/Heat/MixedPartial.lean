module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Euclidean mixed partials in space-time

Let `E` be a real Hilbert space, `Ω ⊆ ℝ × E` open and `U : ℝ × E → ℝ` of class `C^∞` on `Ω`.
Write `∂ₜU (t, z) = fderiv ℝ U (t, z) (1, 0)`.  For `(t, y) ∈ Ω`:

* `hasDerivAt_fderiv_slice`: for any `C^∞` `Φ : ℝ × E → X`,
  `d/ds (fderiv (Φ (s, ·)) y) = fderiv (∂ₜΦ (t, ·)) y` (exchange of `∂ₜ` and the spatial derivative,
  by symmetry of the second derivative);
* `hasDerivAt_gradient_slice`: `d/ds ∇(U (s, ·)) (y) = ∇ (∂ₜU (t, ·)) (y)`;
* `hasDerivAt_fderiv_gradient_slice`: `d/ds D(∇(U (s, ·))) (y) = D (∇ (∂ₜU (t, ·))) (y)`;
* `continuousOn_gradient_slice`, `continuousOn_fderiv_gradient_slice`: joint continuity on `Ω` of
  `(t, y) ↦ ∇(U (t, ·)) (y)` and `(t, y) ↦ D(∇(U (t, ·))) (y)`.

This is the Euclidean (chart) layer for the space-time calculus of Li-Yau.
-/

@[expose] public section

noncomputable section

open Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace RicciGeometry

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The spatial derivative of a slice is the spatial part of the full derivative. -/
theorem fderiv_slice_eq {Φ : ℝ × E → X} {s : ℝ} {z : E} (h : DifferentiableAt ℝ Φ (s, z)) :
    fderiv ℝ (fun z' ↦ Φ (s, z')) z = (fderiv ℝ Φ (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (h.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv

/-- Exchange of the time derivative with the spatial derivative (for `C^∞` maps on an open set). -/
theorem hasDerivAt_fderiv_slice {Φ : ℝ × E → X} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) {t : ℝ} {y : E} (h : (t, y) ∈ Ω) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun z ↦ Φ (s, z)) y)
      (fderiv ℝ (fun z ↦ fderiv ℝ Φ (t, z) (1, 0)) y) t := by
  have hΦ' : ∀ q ∈ Ω, ContDiffAt ℝ ∞ Φ q := fun q hq ↦ hΦ.contDiffAt (hΩ.mem_nhds hq)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Φ) Ω := hΦ.fderiv_of_isOpen hΩ (by simp)
  have hDq : DifferentiableAt ℝ (fderiv ℝ Φ) (t, y) :=
    (hD.contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)
  have hsymm := (hΦ' (t, y) h).isSymmSndFDerivAt (by simp)
  set W := fderiv ℝ (fderiv ℝ Φ) (t, y) with hW
  let Λ : ((ℝ × E) →L[ℝ] X) →L[ℝ] (E →L[ℝ] X) := ContinuousLinearMap.precomp X
    (ContinuousLinearMap.inr ℝ ℝ E)
  have h1 : HasDerivAt (fun s ↦ (fderiv ℝ Φ (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((W (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s, y) : ℝ × E)) ((1, 0) : ℝ × E) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have h3 := (Λ.hasFDerivAt.comp (t, y) hDq.hasFDerivAt).comp_hasDerivAt t h2
    exact h3
  have hev : (fun s ↦ fderiv ℝ (fun z ↦ Φ (s, z)) y) =ᶠ[𝓝 t]
      fun s ↦ (fderiv ℝ Φ (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ω :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hΩ.mem_nhds h)
    filter_upwards [this] with s hs
    exact fderiv_slice_eq ((hΦ' _ hs).differentiableAt (by simp))
  have hT : HasFDerivAt (fun z ↦ fderiv ℝ Φ (t, z) (1, 0))
      ((ContinuousLinearMap.apply ℝ X ((1, 0) : ℝ × E)).comp (W.comp (ContinuousLinearMap.inr ℝ ℝ E)))
      y := by
    have h4 : HasFDerivAt (fun z : E ↦ fderiv ℝ Φ (t, z)) (W.comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      hDq.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
    exact (ContinuousLinearMap.apply ℝ X ((1, 0) : ℝ × E)).hasFDerivAt.comp y h4
  have heq : (W (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      (ContinuousLinearMap.apply ℝ X ((1, 0) : ℝ × E)).comp (W.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.apply_apply]
    exact hsymm (1, 0) (0, w)
  rw [hT.fderiv, ← heq]
  exact h1.congr_of_eventuallyEq hev

end Generic

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : ℝ × E → ℝ} {Ω : Set (ℝ × E)}

omit [CompleteSpace E] in
/-- The spatial-slice derivative map `q ↦ D_y U (q)` of a `C^∞` function is `C^∞` on `Ω`. -/
theorem contDiffOn_slicePartial (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ ∞ U Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ (fderiv ℝ U q).comp (ContinuousLinearMap.inr ℝ ℝ E)) Ω :=
  (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn
    (hU.fderiv_of_isOpen hΩ (by simp))

/-- Exchange of `∂ₜ` and the spatial gradient: `d/ds ∇(U (s, ·)) y = ∇(∂ₜU (t, ·)) y`. -/
theorem hasDerivAt_gradient_slice (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ ∞ U Ω) {t : ℝ} {y : E}
    (h : (t, y) ∈ Ω) :
    HasDerivAt (fun s ↦ gradient (fun z ↦ U (s, z)) y)
      (gradient (fun z ↦ fderiv ℝ U (t, z) (1, 0)) y) t :=
  ((toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_fderiv_slice hΩ hU h)

/-- Exchange of `∂ₜ` and the spatial Hessian (derivative of the gradient):
`d/ds D(∇(U (s, ·))) y = D(∇(∂ₜU (t, ·))) y`. -/
theorem hasDerivAt_fderiv_gradient_slice (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ ∞ U Ω) {t : ℝ} {y : E}
    (h : (t, y) ∈ Ω) :
    HasDerivAt (fun s ↦ fderiv ℝ (gradient (fun z ↦ U (s, z))) y)
      (fderiv ℝ (gradient (fun z ↦ fderiv ℝ U (t, z) (1, 0))) y) t := by
  set Φ : ℝ × E → StrongDual ℝ E := fun q ↦ (fderiv ℝ U q).comp (ContinuousLinearMap.inr ℝ ℝ E)
    with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ Ω := contDiffOn_slicePartial hΩ hU
  have hUd : ∀ q ∈ Ω, DifferentiableAt ℝ U q := fun q hq ↦
    (hU.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  set L : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv with hL
  have hLpost : (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E (L : StrongDual ℝ E →L[ℝ] E)) =
      ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E (L : StrongDual ℝ E →L[ℝ] E) := rfl
  have h1 := hasDerivAt_fderiv_slice hΩ hΦ h
  have h2 := ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E
    (L : StrongDual ℝ E →L[ℝ] E)).hasFDerivAt).comp_hasDerivAt t h1
  -- identify the time derivative of the slice of `Φ`
  have hgrad : ∀ s : ℝ, (s, y) ∈ Ω → fderiv ℝ (gradient (fun z ↦ U (s, z))) y =
      (L : StrongDual ℝ E →L[ℝ] E).comp (fderiv ℝ (fun z ↦ Φ (s, z)) y) := by
    intro s hs
    have e1 : gradient (fun z ↦ U (s, z)) = fun z ↦ L (fderiv ℝ (fun z' ↦ U (s, z')) z) := rfl
    have hev : (fun z ↦ fderiv ℝ (fun z' ↦ U (s, z')) z) =ᶠ[𝓝 y] fun z ↦ Φ (s, z) := by
      have : ∀ᶠ z in 𝓝 y, (s, z) ∈ Ω :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hΩ.mem_nhds hs)
      filter_upwards [this] with z hz
      exact fderiv_slice_eq (hUd _ hz)
    rw [e1]
    refine (ContinuousLinearEquiv.comp_fderiv (iso := L)
      (f := fun z ↦ fderiv ℝ (fun z' ↦ U (s, z')) z)).trans ?_
    rw [hev.fderiv_eq]
  have hev2 : (fun s ↦ fderiv ℝ (gradient (fun z ↦ U (s, z))) y) =ᶠ[𝓝 t]
      fun s ↦ (L : StrongDual ℝ E →L[ℝ] E).comp (fderiv ℝ (fun z ↦ Φ (s, z)) y) := by
    have : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ω :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hΩ.mem_nhds h)
    filter_upwards [this] with s hs using hgrad s hs
  -- the time derivative of `Φ (·, z)` is the spatial derivative of `∂ₜU`
  have hΦt : ∀ z, (t, z) ∈ Ω → fderiv ℝ Φ (t, z) (1, 0) = fderiv ℝ (fun z' ↦ fderiv ℝ U (t, z') (1, 0)) z := by
    intro z hz
    have hd : DifferentiableAt ℝ Φ (t, z) := (hΦ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have h2' : HasDerivAt (fun s : ℝ ↦ ((s, z) : ℝ × E)) ((1, 0) : ℝ × E) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have h3 : HasDerivAt (fun s ↦ Φ (s, z)) (fderiv ℝ Φ (t, z) (1, 0)) t := by
      have h3' := hd.hasFDerivAt.comp_hasDerivAt t h2'
      exact h3'
    have h4 := hasDerivAt_fderiv_slice hΩ hU hz
    have hev : (fun s ↦ fderiv ℝ (fun z' ↦ U (s, z')) z) =ᶠ[𝓝 t] fun s ↦ Φ (s, z) := by
      have : ∀ᶠ s in 𝓝 t, (s, z) ∈ Ω :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hΩ.mem_nhds hz)
      filter_upwards [this] with s hs
      exact fderiv_slice_eq (hUd _ hs)
    exact h3.unique (h4.congr_of_eventuallyEq hev.symm)
  have hz : (fun z ↦ fderiv ℝ Φ (t, z) (1, 0)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ (fun z' ↦ fderiv ℝ U (t, z') (1, 0)) z := by
    have : ∀ᶠ z in 𝓝 y, (t, z) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hΩ.mem_nhds h)
    filter_upwards [this] with z hz using hΦt z hz
  have e2 : fderiv ℝ (gradient (fun z ↦ fderiv ℝ U (t, z) (1, 0))) y =
      (L : StrongDual ℝ E →L[ℝ] E).comp (fderiv ℝ (fun z ↦ fderiv ℝ Φ (t, z) (1, 0)) y) := by
    have e1 : gradient (fun z ↦ fderiv ℝ U (t, z) (1, 0)) =
        fun z ↦ L (fderiv ℝ (fun z' ↦ fderiv ℝ U (t, z') (1, 0)) z) := rfl
    rw [e1]
    refine (ContinuousLinearEquiv.comp_fderiv (iso := L)
      (f := fun z ↦ fderiv ℝ (fun z' ↦ fderiv ℝ U (t, z') (1, 0)) z)).trans ?_
    rw [hz.fderiv_eq]
  rw [e2]
  exact h2.congr_of_eventuallyEq hev2

/-- Joint continuity of the spatial gradient of the slices. -/
theorem continuousOn_gradient_slice (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ ∞ U Ω) :
    ContinuousOn (fun q : ℝ × E ↦ gradient (fun z ↦ U (q.1, z)) q.2) Ω := by
  have hΦ := (contDiffOn_slicePartial hΩ hU).continuousOn
  have : ContinuousOn (fun q : ℝ × E ↦ (toDual ℝ E).symm
      ((fderiv ℝ U q).comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω :=
    (toDual ℝ E).symm.continuous.comp_continuousOn hΦ
  refine this.congr fun q hq ↦ ?_
  show (toDual ℝ E).symm (fderiv ℝ (fun z ↦ U (q.1, z)) q.2) = _
  rw [fderiv_slice_eq ((hU.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))]

/-- Joint continuity of the spatial derivative of the gradient of the slices. -/
theorem continuousOn_fderiv_gradient_slice (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ ∞ U Ω) :
    ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (gradient (fun z ↦ U (q.1, z))) q.2) Ω := by
  set Φ : ℝ × E → StrongDual ℝ E := fun q ↦ (fderiv ℝ U q).comp (ContinuousLinearMap.inr ℝ ℝ E)
    with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ Ω := contDiffOn_slicePartial hΩ hU
  have hD : ContinuousOn (fderiv ℝ Φ) Ω := (hΦ.fderiv_of_isOpen (m := ∞) hΩ (by simp)).continuousOn
  set L : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv with hL
  have : ContinuousOn (fun q : ℝ × E ↦ (L : StrongDual ℝ E →L[ℝ] E).comp
      ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω :=
    ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E (L : StrongDual ℝ E →L[ℝ] E)).continuous.comp_continuousOn
      ((ContinuousLinearMap.precomp (StrongDual ℝ E) (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn hD))
  refine this.congr fun q hq ↦ ?_
  have hUd : ∀ q ∈ Ω, DifferentiableAt ℝ U q := fun q hq ↦
    (hU.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have e1 : gradient (fun z ↦ U (q.1, z)) = fun z ↦ L (fderiv ℝ (fun z' ↦ U (q.1, z')) z) := rfl
  have hev : (fun z ↦ fderiv ℝ (fun z' ↦ U (q.1, z')) z) =ᶠ[𝓝 q.2] fun z ↦ Φ (q.1, z) := by
    have : ∀ᶠ z in 𝓝 q.2, (q.1, z) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hΩ.mem_nhds hq)
    filter_upwards [this] with z hz
    exact fderiv_slice_eq (hUd _ hz)
  have hdΦ : DifferentiableAt ℝ Φ q := (hΦ.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  show fderiv ℝ (gradient (fun z ↦ U (q.1, z))) q.2 = _
  rw [e1]
  refine (ContinuousLinearEquiv.comp_fderiv (iso := L)
    (f := fun z ↦ fderiv ℝ (fun z' ↦ U (q.1, z')) z)).trans ?_
  rw [hev.fderiv_eq, fderiv_slice_eq (s := q.1) (z := q.2) hdΦ]

end Gradient

end RicciGeometry
