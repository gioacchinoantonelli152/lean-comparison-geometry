module

public import RicciGeometry.Forms.AdjointLeibniz
public import IntermediateCurvature.Analysis.DivergenceTheorem

/-!
# The vector field of the adjointness proof

For forms `ω` (degree `p+1`) and `η` (degree `p`), `adjField ω η` is the vector field `V` with
`⟨V_z, v⟩ = ⟨η_z, ι_v ω_z⟩` (Riesz vector of `v ↦ ⟨η, ι_v ω⟩`).  We prove that `V` is `C¹` for smooth
forms and that
`div V = ⟨dη, ω⟩ - ⟨η, δω⟩` (`rdiv_adjField`), pointwise on every manifold: the Leibniz rule
`mfderiv_formInner_interior`, metric compatibility of `∇` on vector fields, and the frame formulas for `d` and `δ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

open IntermediateCurvature (frameF dualFrame frameTriv rdiv)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

/-- The linear functional `v ↦ ⟨η_z, ι_v ω_z⟩` on `T_zM`. -/
def adjFun {p : ℕ} (om : Form E M (p + 1)) (eta : Form E M p) (z : M) :
    TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] ℝ where
  toFun v := formInner (eta z) (interior v (om z))
  map_add' v v' := by rw [interior_add_left, formInner_add_right]
  map_smul' c v := by
    rw [interior_smul_left, formInner_smul_right]
    rfl

/-- The vector field `V` with `⟨V_z, v⟩ = ⟨η_z, ι_v ω_z⟩`. -/
def adjField {p : ℕ} (om : Form E M (p + 1)) (eta : Form E M p) (z : M) :
    TangentSpace 𝓘(ℝ, E) z :=
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) z)).symm
    (LinearMap.toContinuousLinearMap (adjFun om eta z))

theorem inner_adjField {p : ℕ} (om : Form E M (p + 1)) (eta : Form E M p) (z : M)
    (v : TangentSpace 𝓘(ℝ, E) z) :
    ⟪adjField om eta z, v⟫ = formInner (eta z) (interior v (om z)) :=
  InnerProductSpace.toDual_symm_apply

theorem adjField_eq_zero {p : ℕ} (om : Form E M (p + 1)) (eta : Form E M p) {z : M}
    (h : eta z = 0) : adjField om eta z = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_adjField, h, inner_zero_left]
  show ⟪formToVec (0 : FormAt E p z), _⟫ = 0
  rw [formToVec_zero, inner_zero_left]

/-! ### Smoothness of `V` -/

theorem contMDiffAt_adjField {p : ℕ} {om : Form E M (p + 1)} {eta : Form E M p}
    (h : IsSmoothForm om) (h' : IsSmoothForm eta) (x : M) :
    CMDiffAt 1 (T% (adjField om eta)) x := by
  classical
  refine IntermediateCurvature.contMDiffAt_section_of_inner_localFrame (I := 𝓘(ℝ, E))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Module.finBasis ℝ E) (k := 1) fun l ↦ ?_
  have hev : (fun y ↦ ⟪adjField om eta y, (trivializationAt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) x).localFrame
      (Module.finBasis ℝ E) l y⟫) =ᶠ[𝓝 x]
      fun y ↦ ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
        eta y (fun i ↦ dualFrame E x (emb s i) y) *
          om y (Matrix.vecCons (frameF E x l y) (fun i ↦ frameF E x (emb s i) y)) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with y hy
    show ⟪adjField om eta y, frameF E x l y⟫ = _
    rw [inner_adjField]
    exact formInner_eq_sum_frame x hy (eta y) (interior (frameF E x l y) (om y))
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine contMDiffAt_finsetSum fun s _ ↦ ?_
  have h1 := contMDiffAt_apply_fields h' (fun i ↦ dualFrame E x (emb s i)) fun i ↦
    IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _
  have h2 := contMDiffAt_apply_fields h
    (Fin.cons (α := fun _ : Fin (p + 1) ↦ Π z : M, TangentSpace 𝓘(ℝ, E) z) (frameF E x l)
      (fun i ↦ frameF E x (emb s i))) fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact IntermediateCurvature.contMDiffAt_frameF (k := 1) x _
    · exact IntermediateCurvature.contMDiffAt_frameF (k := 1) x _
  refine h1.mul (ContMDiffAt.congr_of_eventuallyEq h2 (Eventually.of_forall fun y ↦ ?_))
  show om y (Matrix.vecCons (frameF E x l y) (fun i ↦ frameF E x (emb s i) y)) =
    om y (fun i ↦ (Fin.cons (α := fun _ : Fin (p + 1) ↦ Π z : M, TangentSpace 𝓘(ℝ, E) z)
      (frameF E x l) (fun i ↦ frameF E x (emb s i)) i) y)
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-! ### The divergence of `V` -/

/-- `mvfderiv` of a real function is its `mfderiv` (stated for an abstract `g`, so that the kernel never
unfolds a concrete `g x` when checking the definitional unfolding of `NormedSpace.fromTangentSpace`). -/
theorem mvfderiv_apply_eq_mfderiv_real (g : M → ℝ) (x : M) (b : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) g x b = (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g x b) :=
  rfl

/-- `mvfderiv` of a real function in the direction of the extension of `b`, for an abstract `g`. -/
theorem mvfderiv_extend_eq_mfderiv_real (g : M → ℝ) (x : M) (b : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) g x (extend E b x) = (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g x b) := by
  rw [FiberBundle.extend_apply_self E b]; exact mvfderiv_apply_eq_mfderiv_real g x b

theorem adjField_metric_raw {p : ℕ} {om : Form E M (p + 1)} {eta : Form E M p}
    (h : IsSmoothForm om) (h' : IsSmoothForm eta) (x : M) (b : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun z ↦ formInner (eta z) (interior (extend E b z) (om z))) x
        (extend E b x) =
      ⟪cov (adjField om eta) x (extend E b x), extend E b x⟫ +
        ⟪adjField om eta x, cov (extend E b) x (extend E b x)⟫ := by
  have hV : MDiffAt (T% (adjField om eta)) x :=
    (contMDiffAt_adjField h h' x).mdifferentiableAt one_ne_zero
  have hWd : MDiffAt (T% (extend E b)) x := mdifferentiableAt_extend_tangent x b
  have hmc := IntermediateCurvature.mvfderiv_inner_eq_cov (extend E b) (A := adjField om eta)
    (B := extend E b) hV hWd
  have hg : (fun z ↦ ⟪adjField om eta z, extend E b z⟫) =
      fun z ↦ formInner (eta z) (interior (extend E b z) (om z)) :=
    funext fun z ↦ inner_adjField om eta z (extend E b z)
  rw [hg] at hmc
  exact hmc

theorem adjField_mvfderiv_eq {p : ℕ} (om : Form E M (p + 1)) (eta : Form E M p)
    (x : M) (b : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun z ↦ formInner (eta z) (interior (extend E b z) (om z))) x
      (extend E b x) =
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
        (fun z ↦ formInner (eta z) (interior (extend E b z) (om z))) x b) :=
  mvfderiv_extend_eq_mfderiv_real
    (fun z ↦ formInner (eta z) (interior (extend E b z) (om z))) x b

/-- Metric compatibility for `⟨V, W⟩`, `W` the extension of `b`, with the Leibniz rule substituted. -/
theorem adjField_metric_aux {p : ℕ} {om : Form E M (p + 1)} {eta : Form E M p}
    (h : IsSmoothForm om) (h' : IsSmoothForm eta) (x : M) (b : TangentSpace 𝓘(ℝ, E) x) :
    formInner (formCov eta x b) (interior b (om x)) +
        formInner (eta x) (interior (cov (extend E b) x b) (om x)) +
          formInner (eta x) (interior b (formCov om x b)) =
      ⟪cov (adjField om eta) x b, b⟫ +
        formInner (eta x) (interior (cov (extend E b) x b) (om x)) := by
  have hWd : MDiffAt (T% (extend E b)) x := mdifferentiableAt_extend_tangent x b
  have hmc := adjField_metric_raw h h' x b
  have hWx : extend E b x = b := FiberBundle.extend_apply_self E b
  have hL := mfderiv_formInner_interior h h' x b (extend E b) hWd
  rw [adjField_mvfderiv_eq, hL, hWx] at hmc
  have hVW : ⟪adjField om eta x, cov (extend E b) x b⟫ =
      formInner (eta x) (interior (cov (extend E b) x b) (om x)) :=
    inner_adjField om eta x _
  rw [hVW] at hmc
  exact hmc

/-- One term of the divergence of `V`: `⟨e, ∇_e V⟩ = ⟨∇_e η, ι_e ω⟩ + ⟨η, ι_e ∇_e ω⟩`. -/
theorem inner_cov_adjField {p : ℕ} {om : Form E M (p + 1)} {eta : Form E M p}
    (h : IsSmoothForm om) (h' : IsSmoothForm eta) (x : M) (b : TangentSpace 𝓘(ℝ, E) x) :
    ⟪b, cov (adjField om eta) x b⟫ =
      formInner (formCov eta x b) (interior b (om x)) +
        formInner (eta x) (interior b (formCov om x b)) := by
  have H := adjField_metric_aux h h' x b
  rw [real_inner_comm]
  linarith

theorem sum_formInner_formCov_interior {p : ℕ} {eta : Form E M p} (h' : IsSmoothForm eta)
    (om : Form E M (p + 1)) (x : M) :
    ∑ k, formInner (formCov eta x (onb x k)) (interior (onb x k) (om x)) =
      formInner (formD eta x) (om x) := by
  rw [formD_eq_sum_wedge_formCov h' x (onb x), formInner_sum_left]
  exact Finset.sum_congr rfl fun k _ ↦ (formInner_wedge1_innerSL (onb x k) _ _).symm

theorem sum_formInner_interior_formCov {p : ℕ} (om : Form E M (p + 1)) (eta : Form E M p)
    (x : M) :
    ∑ k, formInner (eta x) (interior (onb x k) (formCov om x (onb x k))) =
      -formInner (eta x) (codiff om x) := by
  rw [codiff_eq_sum om x (onb x), formInner_neg_right, neg_neg, formInner_sum_right]

/-- **`div V = ⟨dη, ω⟩ - ⟨η, δω⟩`** (pointwise, every manifold). -/
theorem rdiv_adjField {p : ℕ} {om : Form E M (p + 1)} {eta : Form E M p}
    (h : IsSmoothForm om) (h' : IsSmoothForm eta) (x : M) :
    rdiv (adjField om eta) x =
      formInner (formD eta x) (om x) - formInner (eta x) (codiff om x) := by
  rw [IntermediateCurvature.rdiv_eq_sum_inner (adjField om eta) x (onb x),
    Finset.sum_congr rfl fun k _ ↦ inner_cov_adjField h h' x (onb x k), Finset.sum_add_distrib,
    sum_formInner_formCov_interior h' om x, sum_formInner_interior_formCov om eta x]
  ring

end RicciGeometry
