module

public import RicciGeometry.Forms.Weitzenbock
public import RicciGeometry.Forms.CovariantHess
public import RicciGeometry.Forms.AdjointSmooth

/-!
# Hodge Laplacian on `0`-forms: auxiliary lemmas

For a smooth function `f`, the `0`-form `x ↦ constOfIsEmpty (f x)` is a smooth form,
`d f = ⟨∇f, ·⟩`, `∇(df)(v, w) = Hess f (v, w)`, hence
`δ d f = -Σ_i Hess f (e_i, e_i) = -Δ f`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- The `0`-form built from a smooth function is a smooth form. -/
theorem isSmoothForm_zero_of_fun {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {om : Form E M 0}
    (hom : ∀ z, om z = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z)
      (Fin 0) (f z)) : IsSmoothForm om := fun x ↦ by
  have hfT : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x).target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have h : chartRep om x = fun y ↦ (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0))
      ((f ∘ (extChartAt 𝓘(ℝ, E) x).symm) y) := by
    funext y
    ext m
    simp [chartRep, hom]
    rfl
  rw [h]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff.comp_contDiffOn hfT

/-- `∇(f)(v) = df(v) = ⟨∇f, v⟩` for the `0`-form of `f` (S2 with no field arguments). -/
theorem formCov_zero_apply {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {om : Form E M 0}
    (hom : ∀ z, om z = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z)
      (Fin 0) (f z)) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (formCov om x v : FormAt E 0 x) Fin.elim0 = ⟪rgrad (E := E) f x, v⟫ := by
  have hs := isSmoothForm_zero_of_fun hf hom
  have h := formCov_apply_fields hs x v (fun _ ↦ extend E (0 : TangentSpace 𝓘(ℝ, E) x))
    (fun _ ↦ mdifferentiableAt_extend_tangent x 0)
  have e1 : (fun z ↦ om z (fun _ : Fin 0 ↦ extend E (0 : TangentSpace 𝓘(ℝ, E) x) z)) = f :=
    funext fun z ↦ by rw [hom z]; simp
  have e2 : (fun _ : Fin 0 ↦ extend E (0 : TangentSpace 𝓘(ℝ, E) x) x) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  rw [e1, e2] at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
  rw [h, inner_rgrad]
  exact sub_zero (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x v)

/-- `df(u) = ⟨∇f, u⟩`: the exterior derivative of the `0`-form of `f` (S3 and S2). -/
theorem formD_zero_apply {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {om : Form E M 0}
    (hom : ∀ z, om z = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z)
      (Fin 0) (f z)) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    (formD om x : FormAt E 1 x) (fun _ ↦ u) = ⟪rgrad (E := E) f x, u⟫ := by
  have hw : ∀ j, (wedge1 (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ (onb x j))
      (formCov om x (onb x j)) : FormAt E 1 x) (fun _ ↦ u) =
      ⟪onb x j, u⟫ * ⟪rgrad (E := E) f x, onb x j⟫ := fun j ↦ by
    rw [wedge1_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp only [Fin.val_zero, pow_zero, one_smul, smul_eq_mul, innerSL_apply_apply]
    have e : (Fin.removeNth 0 fun _ : Fin (0 + 1) ↦ u) = Fin.elim0 := Subsingleton.elim _ _
    rw [e, formCov_zero_apply hf hom x (onb x j)]
  have h1 := formD_eq_sum_wedge_formCov_any om x (onb x)
  have h2 : (formD om x : FormAt E 1 x) (fun _ ↦ u) = ∑ j, ⟪onb x j, u⟫ * ⟪rgrad (E := E) f x, onb x j⟫ := by
    rw [h1]
    simp only [ContinuousAlternatingMap.sum_apply, hw]
  rw [h2]
  have h3 := (onb x).sum_inner_mul_inner (rgrad (E := E) f x) u
  rw [← h3]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `∇(df)(u, u) = Hess f (u, u)`. -/
theorem formCov_formD_zero_apply {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {om : Form E M 0}
    (hom : ∀ z, om z = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z)
      (Fin 0) (f z)) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    (formCov (formD om) x u : FormAt E 1 x) (fun _ ↦ u) = ⟪rhess E f x u, u⟫ := by
  have hη := isSmoothForm_formD (isSmoothForm_zero_of_fun hf hom)
  have hf2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have hW : MDiffAt (T% (extend E u)) x := mdifferentiableAt_extend_tangent x u
  have hG : MDiffAt (T% (rgrad (E := E) f)) x :=
    (contMDiff_rgrad hf2 x).mdifferentiableAt one_ne_zero
  have h := formCov_apply_fields hη x u (fun _ ↦ extend E u) (fun _ ↦ hW)
  have e1 : (fun z ↦ (formD om z : FormAt E 1 z) (fun _ : Fin 1 ↦ extend E u z)) =
      fun z ↦ ⟪rgrad (E := E) f z, extend E u z⟫ :=
    funext fun z ↦ formD_zero_apply hf hom z _
  have h1 := mvfderiv_inner_eq_cov (extend E u) hG hW
  simp only [extend_apply_self] at h h1
  rw [e1] at h
  have e2 : ∀ c : TangentSpace 𝓘(ℝ, E) x,
      Function.update (fun _ : Fin 1 ↦ u) 0 c = fun _ ↦ c := fun c ↦ by
    funext j
    fin_cases j
    simp
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, e2,
    formD_zero_apply hf hom] at h
  rw [h]
  have e3 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ ⟪rgrad (E := E) f z, extend E u z⟫) x u) =
      ⟪cov (rgrad (E := E) f) x u, u⟫ + ⟪rgrad (E := E) f x, cov (extend E u) x u⟫ := h1
  rw [rhess_apply]
  refine (congrArg (fun t : ℝ ↦ t - ⟪rgrad (E := E) f x, cov (extend E u) x u⟫) e3).trans ?_
  ring

/-- `δ d f = -Σ_i Hess f (e_i, e_i) = -Δ f` (`rlap = div ∘ grad`). -/
theorem codiff_formD_zero_apply {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {om : Form E M 0}
    (hom : ∀ z, om z = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z)
      (Fin 0) (f z)) (x : M) :
    (codiff (formD om) x : FormAt E 0 x) Fin.elim0 = -rlap E f x := by
  have hi : ∀ u : TangentSpace 𝓘(ℝ, E) x,
      (interior u (formCov (formD om) x u) : FormAt E 0 x) Fin.elim0 = ⟪rhess E f x u, u⟫ :=
    fun u ↦ by
      rw [← formCov_formD_zero_apply hf hom x u]
      show (formCov (formD om) x u : FormAt E 1 x) (Fin.cons u Fin.elim0) = _
      exact congrArg _ (funext fun j ↦ by fin_cases j; rfl)
  show (-∑ i, interior (onb x i) (formCov (formD om) x (onb x i)) : FormAt E 0 x) Fin.elim0 = _
  rw [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply]
  simp only [hi]
  rw [rlap_eq, rdiv_eq_sum_inner _ x (onb x)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; rfl

end RicciGeometry
