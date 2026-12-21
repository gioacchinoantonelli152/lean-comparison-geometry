module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import IntermediateCurvature.Analysis.Jacobi

/-!
# Liouville's theorem in a vector space

Part of the proof of Lemma 17.4: the Euclidean core of
Liouville's theorem. Let `f(p, h)` be a `C²` family of solutions of `ḟ = F(f)` on `U × (a, b)` and
let `ρ` be a density with `div(ρ F) = Dρ(F) + ρ tr DF = 0` along the trajectories. Then
`ρ(f(p, h)) · det D_p f(p, h)` does not depend on `h` (`euclidean_liouville`).

* `hasDerivAt_fderiv_flow` (variational equation): `∂_h D_p f = DF(f) ∘ D_p f`, from the symmetry
  of second derivatives;
* `hasDerivAt_det_flow` (Jacobi): `∂_h det D_p f = tr DF(f) · det D_p f`, from the source's
  entrywise Jacobi formula `IntermediateCurvature.hasFDerivAt_det_of_entries`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set V} {a b : ℝ} {f : V → ℝ → V} {F : V → V} {DF : V → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- **Variational equation**: `∂_h D_p f(p, h) = DF(f(p, h)) ∘ D_p f(p, h)`. -/
theorem hasDerivAt_fderiv_flow (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 (fun q : V × ℝ ↦ f q.1 q.2) (U ×ˢ Ioo a b))
    (hode : ∀ p ∈ U, ∀ h ∈ Ioo a b, HasDerivAt (f p) (F (f p h)) h)
    (hF : ∀ p ∈ U, ∀ h ∈ Ioo a b, HasFDerivAt F (DF (f p h)) (f p h))
    {p : V} (hp : p ∈ U) {h : ℝ} (hh : h ∈ Ioo a b) :
    HasDerivAt (fun h' ↦ fderiv ℝ (fun p' ↦ f p' h') p)
      ((DF (f p h)).comp (fderiv ℝ (fun p' ↦ f p' h) p)) h := by
  set g : V × ℝ → V := fun q ↦ f q.1 q.2 with hg
  have hopen : IsOpen (U ×ˢ Ioo a b) := hU.prod isOpen_Ioo
  have hg2 : ∀ q ∈ U ×ˢ Ioo a b, ContDiffAt ℝ 2 g q := fun q hq ↦
    hf.contDiffAt (hopen.mem_nhds hq)
  have hg1 : ∀ q ∈ U ×ˢ Ioo a b, HasFDerivAt g (fderiv ℝ g q) q := fun q hq ↦
    ((hg2 q hq).differentiableAt (by norm_num)).hasFDerivAt
  -- `D_p f(·, h') = Dg(p, h') ∘ inl`
  have hA : ∀ h' ∈ Ioo a b, ∀ p' ∈ U, fderiv ℝ (fun p'' ↦ f p'' h') p' =
      (fderiv ℝ g (p', h')).comp (ContinuousLinearMap.inl ℝ V ℝ) := by
    intro h' hh' p' hp'
    have := (hg1 (p', h') ⟨hp', hh'⟩).comp p' (hasFDerivAt_prodMk_left (𝕜 := ℝ) p' h')
    exact this.fderiv
  -- second derivative
  set D2 := fderiv ℝ (fderiv ℝ g) (p, h) with hD2
  have hD2d : HasFDerivAt (fderiv ℝ g) D2 (p, h) :=
    (((hg2 (p, h) ⟨hp, hh⟩).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ g (p, h) :=
    (hg2 (p, h) ⟨hp, hh⟩).isSymmSndFDerivAt (by simp)
  have hcurve : HasDerivAt (fun h' : ℝ ↦ ((p, h') : V × ℝ)) (0, 1) h :=
    (hasDerivAt_const h p).prodMk (hasDerivAt_id h)
  have h1 : HasDerivAt (fun h' ↦ (fderiv ℝ g (p, h')).comp (ContinuousLinearMap.inl ℝ V ℝ))
      ((D2 (0, 1)).comp (ContinuousLinearMap.inl ℝ V ℝ)) h := by
    have := (hD2d.comp_hasDerivAt h hcurve).clm_comp
      (hasDerivAt_const h (ContinuousLinearMap.inl ℝ V ℝ))
    simpa using this
  have hev : (fun h' ↦ fderiv ℝ (fun p' ↦ f p' h') p) =ᶠ[𝓝 h]
      fun h' ↦ (fderiv ℝ g (p, h')).comp (ContinuousLinearMap.inl ℝ V ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with h' hh'
    exact hA h' hh' p hp
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  -- identify the derivative through the symmetry of `D²g`
  rw [hA h hh p hp]
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [← hsymm]
  -- `p' ↦ Dg(p', h)(0, 1) = F(f(p', h))` near `p`
  set φ : V → V := fun p' ↦ fderiv ℝ g (p', h) (0, 1) with hφ
  have hφ1 : HasFDerivAt φ ((ContinuousLinearMap.apply ℝ V ((0, 1) : V × ℝ)).comp
      (D2.comp (ContinuousLinearMap.inl ℝ V ℝ))) p :=
    (ContinuousLinearMap.apply ℝ V ((0, 1) : V × ℝ)).hasFDerivAt.comp p
      (hD2d.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p h))
  have hφeq : φ =ᶠ[𝓝 p] fun p' ↦ F (f p' h) := by
    filter_upwards [hU.mem_nhds hp] with p' hp'
    have h2 : HasDerivAt (fun h' ↦ g (p', h')) (fderiv ℝ g (p', h) (0, 1)) h :=
      (hg1 (p', h) ⟨hp', hh⟩).comp_hasDerivAt h ((hasDerivAt_const h p').prodMk (hasDerivAt_id h))
    exact h2.unique (hode p' hp' h hh)
  have hφ2 : HasFDerivAt φ ((DF (f p h)).comp ((fderiv ℝ g (p, h)).comp
      (ContinuousLinearMap.inl ℝ V ℝ))) p := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hφeq
    refine (hF p hp h hh).comp p ?_
    have := (hg1 (p, h) ⟨hp, hh⟩).comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p h)
    exact this
  have := congrArg (fun L : V →L[ℝ] V ↦ L u) (hφ1.unique hφ2)
  simpa using this

/-- **Jacobi's formula along a linear ODE**: if `A' = B ∘ A`, then
`(det A)' = tr B · det A`. -/
theorem hasDerivAt_det_of_hasDerivAt_comp {A : ℝ → V →L[ℝ] V} {B : V →L[ℝ] V} {h : ℝ}
    (hA : HasDerivAt A (B.comp (A h)) h) :
    HasDerivAt (fun h' ↦ LinearMap.det (A h' : V →ₗ[ℝ] V))
      (LinearMap.trace ℝ V (B : V →ₗ[ℝ] V) * LinearMap.det (A h : V →ₗ[ℝ] V)) h := by
  classical
  set b := Module.finBasis ℝ V with hb
  set G : ℝ → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    fun h' ↦ LinearMap.toMatrix b b (A h' : V →ₗ[ℝ] V) with hG
  have hcoord : ∀ i, HasFDerivAt (fun v : V ↦ b.repr v i)
      (LinearMap.toContinuousLinearMap (b.coord i)) (0 : V) := fun i ↦
    (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt
  have hentry : ∀ i j, HasDerivAt (fun h' ↦ G h' i j)
      (b.repr ((B.comp (A h)) (b j)) i) h := by
    intro i j
    have h1 : HasDerivAt (fun h' ↦ A h' (b j)) ((B.comp (A h)) (b j)) h :=
      hA.clm_apply (hasDerivAt_const h (b j)) |>.congr_deriv (by simp)
    have h2 := (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp_hasDerivAt h h1
    simp only [hG, LinearMap.toMatrix_apply]
    exact h2
  obtain ⟨L, hL, hLu⟩ := IntermediateCurvature.hasFDerivAt_det_of_entries (G := G)
    (y := h) fun i j ↦ (hentry i j).hasFDerivAt
  have hdet : (fun h' ↦ LinearMap.det (A h' : V →ₗ[ℝ] V)) = fun h' ↦ (G h').det := by
    funext h'; rw [hG, LinearMap.det_toMatrix]
  rw [hdet]
  refine hL.hasDerivAt.congr_deriv ?_
  rw [hLu 1]
  have hM : (Matrix.of fun i j ↦ (ContinuousLinearMap.toSpanSingleton ℝ
      (b.repr ((B.comp (A h)) (b j)) i)) 1) =
      LinearMap.toMatrix b b (B : V →ₗ[ℝ] V) * G h := by
    rw [hG, ← LinearMap.toMatrix_comp]
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [hM, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, ← LinearMap.trace_eq_matrix_trace,
    hG, LinearMap.det_toMatrix, mul_comm]

/-- **Liouville's theorem in a vector space**: if `div(ρ F) = 0` along the trajectories of a `C²`
family of solutions `f(p, ·)` of `ḟ = F(f)`, then `ρ(f(p, h)) det D_p f(p, h)` is constant in
`h ∈ (a, b)`. -/
theorem euclidean_liouville (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 (fun q : V × ℝ ↦ f q.1 q.2) (U ×ˢ Ioo a b))
    (hode : ∀ p ∈ U, ∀ h ∈ Ioo a b, HasDerivAt (f p) (F (f p h)) h)
    (hF : ∀ p ∈ U, ∀ h ∈ Ioo a b, HasFDerivAt F (DF (f p h)) (f p h))
    {ρ : V → ℝ} {Dρ : V → V →L[ℝ] ℝ}
    (hρ : ∀ p ∈ U, ∀ h ∈ Ioo a b, HasFDerivAt ρ (Dρ (f p h)) (f p h))
    (hdiv : ∀ p ∈ U, ∀ h ∈ Ioo a b,
      Dρ (f p h) (F (f p h)) + ρ (f p h) * LinearMap.trace ℝ V (DF (f p h) : V →ₗ[ℝ] V) = 0)
    {p : V} (hp : p ∈ U) {h₁ h₂ : ℝ} (h₁m : h₁ ∈ Ioo a b) (h₂m : h₂ ∈ Ioo a b) :
    ρ (f p h₁) * LinearMap.det (fderiv ℝ (fun p' ↦ f p' h₁) p : V →ₗ[ℝ] V) =
      ρ (f p h₂) * LinearMap.det (fderiv ℝ (fun p' ↦ f p' h₂) p : V →ₗ[ℝ] V) := by
  have hJ : ∀ h ∈ Ioo a b, HasDerivAt (fun h' ↦ ρ (f p h') *
      LinearMap.det (fderiv ℝ (fun p' ↦ f p' h') p : V →ₗ[ℝ] V)) 0 h := by
    intro h hh
    have h1 := (hρ p hp h hh).comp_hasDerivAt h (hode p hp h hh)
    have h2 := hasDerivAt_det_of_hasDerivAt_comp
      (hasDerivAt_fderiv_flow hU hf hode hF hp hh)
    refine (h1.mul h2).congr_deriv ?_
    have := hdiv p hp h hh
    simp only [Function.comp_def] at *
    linear_combination (LinearMap.det (fderiv ℝ (fun p' ↦ f p' h) p : V →ₗ[ℝ] V)) * this
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun h hh ↦ (hJ h hh).differentiableAt.differentiableWithinAt)
    (fun h hh ↦ (hJ h hh).deriv) h₁m h₂m

end RicciGeometry
