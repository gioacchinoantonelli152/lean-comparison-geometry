module

public import RicciGeometry.Forms.Lemma44Aux
public import IntermediateCurvature.Analysis.DivergenceTheorem

/-!
# Lemma 4.4: `∇*` is the formal adjoint of `∇`

Let `M` be modelled on `𝔼 n`, `σ`-compact, with Riemannian volume `μ`.  For a smooth `p`-form `ω`
and a smooth section `T` of `T*M ⊗ Λ^p T*M`, the vector field `V` with `⟨V, v⟩ = ⟨ω, T(v)⟩` has
`div V = ⟨∇ω, T⟩ - ⟨ω, ∇*T⟩` (`rdiv_tenField`), so the divergence theorem gives
`integral_covPair`: `∫ ⟨∇ω, T⟩ dμ = ∫ ⟨ω, ∇*T⟩ dμ` for `ω` compactly supported.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume rdiv)

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

open IntermediateCurvature (frameF dualFrame frameTriv)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

theorem formInner_zero_left'' {p : ℕ} {x : M} (β : FormAt E p x) :
    formInner (0 : FormAt E p x) β = 0 := by
  show ⟪formToVec (0 : FormAt E p x), formToVec β⟫ = 0
  rw [formToVec_zero, inner_zero_left]

/-- The linear functional `v ↦ ⟨ω_z, T_z v⟩` on `T_zM`. -/
def tenFun {p : ℕ} (om : Form E M p) (T : TensorField (M := M) (E := E) p) (z : M) :
    TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] ℝ where
  toFun v := formInner (om z) (T z v)
  map_add' v v' := by rw [map_add, formInner_add_right]
  map_smul' c v := by
    rw [map_smul, formInner_smul_right]
    rfl

/-- The vector field `V` with `⟨V_z, v⟩ = ⟨ω_z, T_z v⟩`. -/
def tenField {p : ℕ} (om : Form E M p) (T : TensorField (M := M) (E := E) p) (z : M) :
    TangentSpace 𝓘(ℝ, E) z :=
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) z)).symm
    (LinearMap.toContinuousLinearMap (tenFun om T z))

theorem inner_tenField {p : ℕ} (om : Form E M p) (T : TensorField (M := M) (E := E) p) (z : M)
    (v : TangentSpace 𝓘(ℝ, E) z) : ⟪tenField om T z, v⟫ = formInner (om z) (T z v) :=
  InnerProductSpace.toDual_symm_apply

theorem tenField_eq_zero {p : ℕ} (om : Form E M p) (T : TensorField (M := M) (E := E) p) {z : M}
    (h : om z = 0) : tenField om T z = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_tenField, h, inner_zero_left]
  exact formInner_zero_left'' _

theorem contMDiffAt_tenField {p : ℕ} {om : Form E M p} {T : TensorField (M := M) (E := E) p}
    (h : IsSmoothForm om) (hT : IsSmoothTensor T) (x : M) :
    CMDiffAt 1 (T% (tenField om T)) x := by
  classical
  refine IntermediateCurvature.contMDiffAt_section_of_inner_localFrame (I := 𝓘(ℝ, E))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Module.finBasis ℝ E) (k := 1) fun l ↦ ?_
  have hev : (fun y ↦ ⟪tenField om T y,
      (trivializationAt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) x).localFrame
        (Module.finBasis ℝ E) l y⟫) =ᶠ[𝓝 x]
      fun y ↦ ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
        om y (fun i ↦ dualFrame E x (emb s i) y) *
          T y (frameF E x l y) (fun i ↦ frameF E x (emb s i) y) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with y hy
    show ⟪tenField om T y, frameF E x l y⟫ = _
    rw [inner_tenField]
    exact formInner_eq_sum_frame x hy (om y) (T y (frameF E x l y))
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine contMDiffAt_finsetSum fun s _ ↦ ?_
  have h1 := contMDiffAt_apply_fields h (fun i ↦ dualFrame E x (emb s i)) fun i ↦
    IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _
  have h2 := contMDiffAt_tensor_apply_fields hT (frameF E x l) (fun i ↦ frameF E x (emb s i))
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x _) fun i ↦
    IntermediateCurvature.contMDiffAt_frameF (k := 1) x _
  exact h1.mul h2

/-- **`div V = ⟨∇ω, T⟩ - ⟨ω, ∇*T⟩`** (pointwise, every manifold). -/
theorem rdiv_tenField {p : ℕ} {om : Form E M p} {T : TensorField (M := M) (E := E) p}
    (h : IsSmoothForm om) (hT : IsSmoothTensor T) (x : M) :
    rdiv (tenField om T) x = covPair om T x - formInner (om x) (nablaStar T x) := by
  classical
  have hV : MDiffAt (T% (tenField om T)) x :=
    (contMDiffAt_tenField h hT x).mdifferentiableAt one_ne_zero
  rw [IntermediateCurvature.rdiv_eq_sum_inner (tenField om T) x (onb x)]
  have hterm : ∀ k, ⟪onb x k, cov (tenField om T) x (onb x k)⟫ =
      formInner (formCov om x (onb x k)) (T x (onb x k)) +
        formInner (om x) (tensorCov T x (onb x k) (onb x k)) := fun k ↦ by
    set b := onb x k with hb
    set W : Π z : M, TangentSpace 𝓘(ℝ, E) z := extend E b with hWdef
    have hWx : W x = b := FiberBundle.extend_apply_self E b
    have hWd : MDiffAt (T% W) x := mdifferentiableAt_extend_tangent x b
    have hmc := IntermediateCurvature.mvfderiv_inner_eq_cov W (A := tenField om T) (B := W)
      hV hWd
    have hg : (fun z ↦ ⟪tenField om T z, W z⟫) =
        fun z ↦ formInner (om z) (T z (W z)) :=
      funext fun z ↦ inner_tenField om T z (W z)
    rw [hg] at hmc
    have hL := mfderiv_formInner_loc (om := om) (eta := fun z ↦ (T z (W z) : FormAt E p z)) x
      (((h x).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x))).differentiableAt
        (by simp))
      (differentiableAt_chartRep_tensor_apply hT W x hWd) b
    have e : mvfderiv 𝓘(ℝ, E) (fun z ↦ formInner (om z) (T z (W z))) x (W x) =
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
          (fun z ↦ formInner (om z) (T z (W z))) x b) := by
      rw [hWx]; rfl
    rw [e, hL, hWx] at hmc
    have hVW : ⟪tenField om T x, cov W x b⟫ = formInner (om x) (T x (cov W x b)) :=
      inner_tenField om T x _
    rw [hVW] at hmc
    have hF : formCov (fun z ↦ (T z (W z) : FormAt E p z)) x b =
        tensorCov T x b b + T x (cov W x b) := (sub_add_cancel _ _).symm
    rw [hF, formInner_add_right] at hmc
    rw [real_inner_comm]
    linarith
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib]
  unfold covPair nablaStar
  rw [formInner_neg_right, formInner_sum_right]
  ring

end Generic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}

/-- **S6. Lemma 4.4** (p. 19): `∇*` is the formal adjoint of `∇`,
`∫ ⟨∇ω, T⟩ dμ = ∫ ⟨ω, ∇*T⟩ dμ` for a smooth `ω` with compact support and a smooth section `T`
of `T*M ⊗ Λ^p T*M`. -/
theorem integral_covPair (hμ : IsRiemannianVolume n M μ) {p : ℕ} (om : Form (𝔼 n) M p)
    (T : TensorField (E := 𝔼 n) (M := M) p) (hom : IsSmoothForm om) (hT : IsSmoothTensor T)
    (hc : HasCompactSupportForm om) :
    ∫ x, covPair om T x ∂μ = ∫ x, formInner (om x) (nablaStar T x) ∂μ := by
  obtain ⟨K, hKc, hK0⟩ := hc
  have hKcl : IsClosed K := hKc.isClosed
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hVc : CMDiff 1 (T% (tenField om T)) := fun z ↦ contMDiffAt_tenField hom hT z
  have hVK : ∀ z ∉ K, tenField om T z = 0 := fun z hz ↦ tenField_eq_zero om T (hK0 z hz)
  have hdiv := IntermediateCurvature.integral_rdiv_eq_zero hμ hVc hKc hVK
  have hr : Integrable (rdiv (tenField om T)) μ :=
    (IntermediateCurvature.continuous_rdiv hVc).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun z hz ↦
        IntermediateCurvature.rdiv_eq_zero_of_notMem hVc hKcl hVK hz)
  have hA : Integrable (fun x ↦ covPair om T x) μ :=
    (continuous_tensorPair (isSmoothTensor_covTensor hom) hT).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun z hz ↦ by
        show ∑ i, formInner (formCov om z (onb z i)) (T z (onb z i)) = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [formCov_eq_zero_of_notMem hKcl hK0 hz]
        exact formInner_zero_left'' _)
  have hBeq : (fun x ↦ formInner (om x) (nablaStar T x)) =
      fun x ↦ covPair om T x - rdiv (tenField om T) x :=
    funext fun x ↦ by rw [rdiv_tenField hom hT x]; ring
  rw [hBeq, integral_sub hA hr, hdiv, sub_zero]

end RicciGeometry
