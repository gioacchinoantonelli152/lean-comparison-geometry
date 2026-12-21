module

public import RicciGeometry.Comparison.RadialBarrierCurve
public import IntermediateCurvature.Analysis.LipCalculus

/-!
# Obata rigidity, Step 2a: the geodesic ODE `y'' = -k y` (lecture notes, Theorem 5.6, p. 25)

This step is independent of the curvature hypothesis and of Step 1.

* `comp_expMap_eq_cos_of_rhess`: on a complete manifold, a smooth function `f` with
  `Hess f = -k f · id` (`k > 0`) satisfies, for a unit vector `θ ∈ T_pM` and all `t ∈ ℝ`,
  `f(exp_p(tθ)) = f(p) cos(√k t) + ⟨∇f(p), θ⟩ sin(√k t)/√k`.

Proof: `y(t) = f(exp_p(tθ))` has `y' = df(γ')` and `y'' = ⟨Hess f γ', γ'⟩ = -k y` since
`‖γ'‖ = 1`; the difference `h` with the explicit solution has `h(0) = h'(0) = 0` and the
energy `(h')² + k h²` is constant.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- Transport of the differential along an equality of base points (vector in the model space). -/
lemma mvfderiv_eq_of_eq_point {f : M → ℝ} {y x : M} (h : y = x) (v : E) :
    mvfderiv 𝓘(ℝ, E) f y v = mvfderiv 𝓘(ℝ, E) f x v := by
  subst h; rfl

/-- **Obata's geodesic ODE, generic form.** -/
theorem comp_expMap_eq_cos_of_rhess_generic {k : ℝ} (hk : 0 < k) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hH : ∀ x, rhess E f x =
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (p : M) {θ : E} (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) (t : ℝ) :
    f (expMap (E := E) p (t • θ : E)) = f p * Real.cos (√k * t) +
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (rgrad (E := E) f p) θ *
        (Real.sin (√k * t) / √k) := by
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsq : √k * √k = k := Real.mul_self_sqrt hk.le
  set a := @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (rgrad (E := E) f p) θ with ha
  set y : ℝ → ℝ := fun s ↦ f (expMap (E := E) p (s • θ : E)) with hy
  set d : ℝ → ℝ := fun s ↦ mvfderiv 𝓘(ℝ, E) f (expMap (E := E) p (s • θ : E))
    (dExp p (s • θ) θ) with hd
  have hmd : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f z := fun z ↦ (hf z).mdifferentiableAt (by simp)
  have hy1 : ∀ s, HasDerivAt y (d s) s := fun s ↦ hasDerivAt_comp_expMap_smul (hmd _)
  have hy2 : ∀ s, HasDerivAt d (-k * y s) s := by
    intro s
    have h := hasDerivAt_mvfderiv_expMap_smul_of_two (p := p) (θ := θ) (t := s)
      ((hf _).of_le (by simp))
    refine h.congr_deriv ?_
    rw [hH]
    have hn : @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (s • θ : E))) _ (dExp p (s • θ) θ) =
        1 := by
      rw [norm_dExp_smul_self (mem_geodesicDomain_of_complete p θ s)]; exact hθ
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      real_inner_self_eq_norm_sq, hn]
    simp [hy]
  -- the explicit solution and its derivative
  set s0 : ℝ → ℝ := fun s ↦ f p * Real.cos (√k * s) + a * (Real.sin (√k * s) / √k) with hs0
  set s1 : ℝ → ℝ := fun s ↦ -(f p * √k * Real.sin (√k * s)) + a * Real.cos (√k * s) with hs1
  have hs01 : ∀ s, HasDerivAt s0 (s1 s) s := by
    intro s
    have hc := ((hasDerivAt_id s).const_mul √k).cos
    have hsn := ((hasDerivAt_id s).const_mul √k).sin
    have h := (hc.const_mul (f p)).add ((hsn.div_const √k).const_mul a)
    refine h.congr_deriv ?_
    simp only [hs1, id]
    field_simp
  have hs11 : ∀ s, HasDerivAt s1 (-k * s0 s) s := by
    intro s
    have hc := ((hasDerivAt_id s).const_mul √k).cos
    have hsn := ((hasDerivAt_id s).const_mul √k).sin
    have h := (hsn.const_mul (f p * √k)).neg.add (hc.const_mul a)
    refine h.congr_deriv ?_
    simp only [hs0, id]
    field_simp
    have hsq' : √k ^ 2 = k := Real.sq_sqrt hk.le
    linear_combination (-(f p * √k * Real.cos (√k * s) + a * Real.sin (√k * s))) * hsq'
  -- energy
  set h0 : ℝ → ℝ := fun s ↦ y s - s0 s with hh0
  set h1 : ℝ → ℝ := fun s ↦ d s - s1 s with hh1
  have hh01 : ∀ s, HasDerivAt h0 (h1 s) s := fun s ↦ (hy1 s).sub (hs01 s)
  have hh11 : ∀ s, HasDerivAt h1 (-k * h0 s) s := by
    intro s
    refine ((hy2 s).sub (hs11 s)).congr_deriv ?_
    simp only [hh0]; ring
  set En : ℝ → ℝ := fun s ↦ h1 s ^ 2 + k * h0 s ^ 2 with hEn
  have hEd : ∀ s, HasDerivAt En 0 s := by
    intro s
    have h := ((hh11 s).pow 2).add (((hh01 s).pow 2).const_mul k)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hEc : ∀ s, En s = En 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hEd r).differentiableAt) (fun r ↦ (hEd r).deriv) s 0
  -- initial values
  have hγ0 : expMap (E := E) p ((0 : ℝ) • θ : E) = p := by
    rw [zero_smul]; exact expMap_zero p
  have hdE : (dExp p ((0 : ℝ) • θ) θ : E) = θ := by
    rw [zero_smul, dExp, mfderiv_expMap_zero]; rfl
  have hy0 : y 0 = f p := by simp only [hy]; rw [hγ0]
  have hd0 : d 0 = a := by
    have e : d 0 = mvfderiv 𝓘(ℝ, E) f p θ := by
      show mvfderiv 𝓘(ℝ, E) f (expMap (E := E) p ((0 : ℝ) • θ : E))
        (dExp p ((0 : ℝ) • θ) θ) = _
      refine (mvfderiv_eq_of_eq_point (E := E) hγ0 _).trans ?_
      exact congrArg (mvfderiv 𝓘(ℝ, E) f p) hdE
    rw [e, ha]; exact (inner_rgrad f p θ).symm
  have hs00 : s0 0 = f p := by simp [hs0]
  have hs10 : s1 0 = a := by simp [hs1]
  have hE0 : En 0 = 0 := by
    simp only [hEn, hh0, hh1, hy0, hd0, hs00, hs10]; ring
  have hEt := hEc t
  rw [hE0] at hEt
  have hh : h0 t = 0 := by
    simp only [hEn] at hEt
    have h2 : h0 t ^ 2 = 0 := le_antisymm
      (by by_contra hc; push Not at hc; nlinarith [mul_pos hk hc, sq_nonneg (h1 t)])
      (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have : y t = s0 t := by
    have := hh; simp only [hh0] at this; linarith
  exact this

end Generic

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Obata, Step 2a** (Theorem 5.6, equality case, p. 25): along `γ(t) = exp_p(tθ)`, `θ` a unit
vector, a smooth `f` with `Hess f = -k f g` satisfies
`f(γ t) = f(p) cos(√k t) + ⟨∇f(p), θ⟩ sin(√k t)/√k`. No curvature hypothesis, no minimality. -/
theorem comp_expMap_eq_cos_of_rhess {k : ℝ} (hk : 0 < k) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hH : ∀ x, rhess (𝔼 n) f x =
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (p : M) {θ : 𝔼 n} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1) (t : ℝ) :
    f (expMap (E := 𝔼 n) p (t • θ : 𝔼 n)) = f p * Real.cos (√k * t) +
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (rgrad (E := 𝔼 n) f p) θ *
        (Real.sin (√k * t) / √k) :=
  comp_expMap_eq_cos_of_rhess_generic hk hf hH p hθ t

end Main

end RicciGeometry
