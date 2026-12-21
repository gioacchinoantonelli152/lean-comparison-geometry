module

public import IntermediateCurvature.Splitting.Hessian
public import IntermediateCurvature.Geometry.GeodesicReverse
public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Analysis.Prop31Fields
public import IntermediateCurvature.Analysis.ChengYauEstimate
public import RicciGeometry.Curvature

/-!
# Lemma 5.2 (Cheeger-Gromoll): the Hessian and the gradient flow

Lecture notes, Lemma 5.2 (pp. 23-24).  Let `u : M -> R` be smooth with `Delta u = 0` and `|grad u|^2 = 1` on a Riemannian
manifold with `Ric >= 0`.

* `cgHsNormSq_rhess_eq_zero`, `cgRhess_eq_zero`: `|Hess u| = 0` (Bochner with `kappa = 0`; neither
  completeness nor connectedness is used);
* `cgFlow n u t x := geodesic x (grad u x) t`, the flow of `grad u` on a complete `M`:
  `cgFlow_isMIntegralCurve` (A), `u_cgFlow` (B), `cgFlow_zero`, `cgFlow_add` (flow law),
  `contMDiff_cgFlow` (smoothness), `cgFlow_bijective` and `cgFlow_neg_mem`, `cgFlow_cgFlow_neg` (C).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Hessian

/-- **Lemma 5.2, first claim**: `|Hess u|^2 = 0` for harmonic `u` with `|grad u|^2 = 1`, `Ric >= 0`. -/
theorem cgHsNormSq_rhess_eq_zero (hRic : RicciGE n M 0) {u : M → ℝ} (hu : CMDiff ∞ u)
    (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) (x : M) :
    hsNormSq (rhess (𝔼 n) u x) = 0 := by
  have h := two_hsNormSq_le_rlap (κ := 0) (by simpa using hRic) hu (y := x)
    (Filter.Eventually.of_forall hΔ)
  have hc : (fun z ↦ ⟪rgrad (E := 𝔼 n) u z, rgrad (E := 𝔼 n) u z⟫) = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ by rw [real_inner_self_eq_norm_sq, hg z]
  rw [hc, rlap_const] at h
  have := hsNormSq_nonneg (rhess (𝔼 n) u x)
  linarith

/-- **Lemma 5.2, first claim, operator form**: `Hess u = 0`, i.e. `grad u` is parallel. -/
theorem cgRhess_eq_zero (hRic : RicciGE n M 0) {u : M → ℝ} (hu : CMDiff ∞ u)
    (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) (x : M) :
    rhess (𝔼 n) u x = 0 := by
  have h0 := cgHsNormSq_rhess_eq_zero hRic hu hΔ hg x
  set b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)
  rw [hsNormSq_eq_sum _ b] at h0
  have hz : ∀ i, rhess (𝔼 n) u x (b i) = 0 := fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖rhess (𝔼 n) u x (b i)‖)).1
      h0 i (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_)
  simpa using hz i

end Hessian

section Flow

variable (n) in
/-- The flow `Phi_t x = exp_x(t grad u(x))` of `grad u` (the geodesic through `x` with initial
velocity `grad u(x)`). -/
def cgFlow (u : M → ℝ) (t : ℝ) (x : M) : M :=
  geodesic (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x) t

variable (n) in
@[simp] theorem cgFlow_zero (u : M → ℝ) (x : M) : cgFlow n u 0 x = x :=
  geodesic_zero (E := 𝔼 n) x _

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
  {u : M → ℝ} (hRic : RicciGE n M 0) (hu : CMDiff ∞ u)
  (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1)

include hRic hu hΔ hg in
/-- Velocity and value along the geodesic: `gamma' = grad u (gamma)` and `u (gamma t) = u x + t`. -/
theorem cgFlow_aux (x : M) (t : ℝ) :
    curveVel (𝔼 n) (geodesic (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x)) t =
      rgrad (E := 𝔼 n) u (cgFlow n u t x) ∧ u (cgFlow n u t x) = u x + t := by
  have hmd : ∀ y, MDiffAt u y := fun y ↦ (hu y).mdifferentiableAt (by simp)
  have hn1 : ‖rgrad (E := 𝔼 n) u x‖ = 1 := by
    have := hg x
    nlinarith [norm_nonneg (rgrad (E := 𝔼 n) u x)]
  have hG : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦
      mvfderiv 𝓘(ℝ, 𝔼 n) u (expMap (E := 𝔼 n) x (s • rgrad (E := 𝔼 n) u x : 𝔼 n))
        (dExp (E := 𝔼 n) x (s • rgrad (E := 𝔼 n) u x) (rgrad (E := 𝔼 n) u x))) 0 s := fun s ↦ by
    have h := hasDerivAt_mvfderiv_expMap_smul (E := 𝔼 n) (w := u) (U := univ) isOpen_univ
      hu.contMDiffOn (p := x) (θ := rgrad (E := 𝔼 n) u x) (t := s) (mem_univ _)
    rwa [cgRhess_eq_zero hRic hu hΔ hg, zero_apply, inner_zero_left] at h
  have hG0 : mvfderiv 𝓘(ℝ, 𝔼 n) u
      (expMap (E := 𝔼 n) x ((0 : ℝ) • rgrad (E := 𝔼 n) u x : 𝔼 n))
      (dExp (E := 𝔼 n) x ((0 : ℝ) • rgrad (E := 𝔼 n) u x) (rgrad (E := 𝔼 n) u x)) = 1 := by
    have key : ∀ (y : M) (hy : y = x) (w : TangentSpace 𝓘(ℝ, 𝔼 n) y)
        (hw : w = rgrad (E := 𝔼 n) u x), mvfderiv 𝓘(ℝ, 𝔼 n) u y w = 1 := by
      rintro y rfl w rfl
      rw [← inner_rgrad, real_inner_self_eq_norm_sq, hg]
    refine key _ (expMap_zero_smul x _) _ ?_
    rw [zero_smul]
    exact congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L (rgrad (E := 𝔼 n) u x))
      (mfderiv_expMap_zero (E := 𝔼 n) x)
  have hG1 : ∀ s : ℝ, mvfderiv 𝓘(ℝ, 𝔼 n) u
      (expMap (E := 𝔼 n) x (s • rgrad (E := 𝔼 n) u x : 𝔼 n))
      (dExp (E := 𝔼 n) x (s • rgrad (E := 𝔼 n) u x) (rgrad (E := 𝔼 n) u x)) = 1 := fun s ↦
    (is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt) (fun s ↦ (hG s).deriv) s 0).trans
      hG0
  have hvel : ∀ (y : M) (hy : y = expMap (E := 𝔼 n) x (t • rgrad (E := 𝔼 n) u x : 𝔼 n))
      (w : TangentSpace 𝓘(ℝ, 𝔼 n) y)
      (hw : w = dExp (E := 𝔼 n) x (t • rgrad (E := 𝔼 n) u x) (rgrad (E := 𝔼 n) u x)),
      w = rgrad (E := 𝔼 n) u y := by
    rintro y rfl w hw
    have h1 : ⟪rgrad (E := 𝔼 n) u _, w⟫ = 1 := by
      rw [inner_rgrad, hw]; exact hG1 t
    have h2 : ‖w‖ = 1 := by
      rw [hw]
      exact (norm_dExp_smul_self (mem_geodesicDomain_univ (E := 𝔼 n) x _ t)).trans hn1
    have h3 := norm_sub_sq_real w (rgrad (E := 𝔼 n) u (expMap (E := 𝔼 n) x
      (t • rgrad (E := 𝔼 n) u x : 𝔼 n)))
    rw [real_inner_comm] at h3
    rw [h1, h2] at h3
    have h4 := hg (expMap (E := 𝔼 n) x (t • rgrad (E := 𝔼 n) u x : 𝔼 n))
    have h5 : ‖w - rgrad (E := 𝔼 n) u (expMap (E := 𝔼 n) x (t • rgrad (E := 𝔼 n) u x : 𝔼 n))‖
        = 0 := by nlinarith [norm_nonneg (w - rgrad (E := 𝔼 n) u (expMap (E := 𝔼 n) x
          (t • rgrad (E := 𝔼 n) u x : 𝔼 n)))]
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  refine ⟨?_, ?_⟩
  · have := hvel (geodesic (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x) t)
      (expMap_smul (mem_geodesicDomain_univ (E := 𝔼 n) x _ t)).symm
      (curveVel (𝔼 n) (geodesic (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x)) t)
      (curveVel_geodesic_eq_dExp (E := 𝔼 n) x _ t)
    exact this
  · have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦
        u (expMap (E := 𝔼 n) x (s • rgrad (E := 𝔼 n) u x : 𝔼 n)) - s) 0 s := fun s ↦ by
      have h := (hasDerivAt_comp_expMap_smul (E := 𝔼 n) (p := x) (v := rgrad (E := 𝔼 n) u x) (t := s)
        (hmd _)).sub (hasDerivAt_id s)
      exact h.congr_deriv ((congrArg (· - 1) (hG1 s)).trans (sub_self 1))
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    have e0 : expMap (E := 𝔼 n) x ((0 : ℝ) • rgrad (E := 𝔼 n) u x : 𝔼 n) = x :=
      expMap_zero_smul x _
    simp only [e0, sub_zero] at hc
    unfold cgFlow
    rw [← expMap_smul (v := rgrad (E := 𝔼 n) u x) (mem_geodesicDomain_univ (E := 𝔼 n) x _ t)]
    linarith

include hRic hu hΔ hg in
/-- **Lemma 5.2 (A)**: the flow lines of `Phi` are integral curves of `grad u`. -/
theorem cgFlow_isMIntegralCurve (x : M) :
    IsMIntegralCurve (fun t ↦ cgFlow n u t x) (rgrad (E := 𝔼 n) u) := fun t ↦ by
  have h := (isGeodesicOn_geodesic (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x)).hasMFDerivAt
    (mem_geodesicDomain_univ (E := 𝔼 n) x _ t)
  rw [(cgFlow_aux hRic hu hΔ hg x t).1] at h
  exact h

include hRic hu hΔ hg in
/-- **Lemma 5.2 (B)**: `u (Phi_t x) = u x + t`. -/
theorem u_cgFlow (t : ℝ) (x : M) : u (cgFlow n u t x) = u x + t :=
  (cgFlow_aux hRic hu hΔ hg x t).2

include hRic hu hΔ hg in
/-- The flow law `Phi_{s+t} = Phi_s ∘ Phi_t`. -/
theorem cgFlow_add (s t : ℝ) (x : M) :
    cgFlow n u (s + t) x = cgFlow n u s (cgFlow n u t x) := by
  set q : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨x, rgrad (E := 𝔼 n) u x⟩ with hq
  have hq' : geodesicFlow q t = ⟨cgFlow n u t x, rgrad (E := 𝔼 n) u (cgFlow n u t x)⟩ :=
    tangentBundle_mk_congr rfl (cgFlow_aux hRic hu hΔ hg x t).1
  have h := geodesic_geodesicFlow (q := q) (s := t) (τ := s)
    (mem_geodesicDomain_univ (E := 𝔼 n) x _ t) (mem_geodesicDomain_univ (E := 𝔼 n) x _ _)
  rw [hq'] at h
  rw [add_comm]
  exact h.symm

include hu in
/-- **Lemma 5.2, smoothness**: each `Phi_t` is `C^∞` (the geodesic flow at time `t` composed with
the smooth section `x ↦ (x, grad u x)`). -/
theorem contMDiff_cgFlow (t : ℝ) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (cgFlow n u t) := by
  have hs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x : M ↦ (⟨x, rgrad (E := 𝔼 n) u x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
    contMDiff_infty.2 fun k ↦ contMDiff_rgrad_nat hu k
  have hF : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ geodesicFlow q t) := by
    rw [← contMDiffOn_univ]
    have h := contMDiffOn_geodesicFlow (E := 𝔼 n) (M := M) t
    have hu' : {q : TangentBundle 𝓘(ℝ, 𝔼 n) M | t ∈ geodesicDomain q.1 q.2} = univ :=
      eq_univ_of_forall fun q ↦ mem_geodesicDomain_univ (E := 𝔼 n) q.1 q.2 t
    rwa [hu'] at h
  have hp : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n) ∞
      (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ q.1) :=
    contMDiff_proj (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _)
  exact hp.comp (hF.comp hs)

include hRic hu hΔ hg in
/-- **Lemma 5.2 (C), inverse**: `Phi_{-u p} p` lies in `N = u⁻¹(0)`. -/
theorem cgFlow_neg_mem (p : M) : cgFlow n u (-u p) p ∈ u ⁻¹' {0} := by
  show u (cgFlow n u (-u p) p) = 0
  rw [u_cgFlow hRic hu hΔ hg]; ring

include hRic hu hΔ hg in
/-- **Lemma 5.2 (C), inverse**: `Phi_{u p} (Phi_{-u p} p) = p`. -/
theorem cgFlow_cgFlow_neg (p : M) : cgFlow n u (u p) (cgFlow n u (-u p) p) = p := by
  rw [← cgFlow_add hRic hu hΔ hg, add_neg_cancel, cgFlow_zero]

include hRic hu hΔ hg in
/-- **Lemma 5.2 (C)**: `(t, x) ↦ Phi_t x` is a bijection `R × u⁻¹(0) → M`. -/
theorem cgFlow_bijective :
    Function.Bijective (fun p : ℝ × (u ⁻¹' {0}) ↦ cgFlow n u p.1 p.2.1) := by
  constructor
  · rintro ⟨t, x, hx⟩ ⟨s, y, hy⟩ h
    have hx' : u x = 0 := hx
    have hy' : u y = 0 := hy
    have h' : cgFlow n u t x = cgFlow n u s y := h
    have hts : t = s := by
      have := congrArg u h'
      rw [u_cgFlow hRic hu hΔ hg, u_cgFlow hRic hu hΔ hg, hx', hy'] at this
      linarith
    subst hts
    have hxy : x = y := by
      have h2 := congrArg (cgFlow n u (-t)) h'
      rwa [← cgFlow_add hRic hu hΔ hg, ← cgFlow_add hRic hu hΔ hg, neg_add_cancel,
        cgFlow_zero, cgFlow_zero] at h2
    subst hxy
    rfl
  · intro p
    exact ⟨⟨u p, cgFlow n u (-u p) p, cgFlow_neg_mem hRic hu hΔ hg p⟩,
      cgFlow_cgFlow_neg hRic hu hΔ hg p⟩

end Flow

end RicciGeometry
