module

public import RicciGeometry.HeatConstruct.L2Basic
public import IntermediateCurvature.PDE.Dirichlet2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The energy space `H¹₀(U)` and the Dirichlet resolvent

For an open `U ⊆ M` (no precompactness), with the Riemannian volume `μ`:

* `HmTest hμ U`: the test functions on `U` (a type synonym of `mTestSubmodule (𝔼 n) U`) with its own
  inner product `⟪φ,ψ⟫ = ∫⟨∇φ,∇ψ⟩ dμ + ∫ φψ dμ`;
* `HmH10 hμ U`: its Hilbert completion, `HmL2 μ U = L²(μ|U)`;
* `hmIota : HmH10 →L[ℝ] HmL2` extends `φ ↦ [φ]` (norm at most one);
* `hmRes = ι ∘ ι†`: symmetric, `⟪G f, f⟫ = ‖ι† f‖²`, norm at most one.

Note: the type `HmTest` takes the proof `hμ : IsRiemannianVolume n M μ`
as an argument (the inner product is only bilinear when the integrals converge, which is
where `hμ` enters); `n` and `μ` are implicit.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The test functions on `U`, as a type synonym of `mTestSubmodule (𝔼 n) U` which does not
inherit its (function space) topology. -/
def HmTest (_hμ : IsRiemannianVolume n M μ) (U : Set M) : Type u :=
  mTestSubmodule (𝔼 n) U

variable {hμ : IsRiemannianVolume n M μ} {U : Set M}

instance : AddCommGroup (HmTest hμ U) :=
  inferInstanceAs (AddCommGroup (mTestSubmodule (𝔼 n) U))

instance : Module ℝ (HmTest hμ U) :=
  inferInstanceAs (Module ℝ (mTestSubmodule (𝔼 n) U))

/-- The underlying function of a test function. -/
def hmFn (φ : HmTest hμ U) : M → ℝ :=
  (φ : mTestSubmodule (𝔼 n) U).1

instance : CoeFun (HmTest hμ U) (fun _ ↦ M → ℝ) := ⟨hmFn⟩

theorem hmFn_isTest (φ : HmTest hμ U) : IsTestFnOn (𝔼 n) U (φ : M → ℝ) :=
  (φ : mTestSubmodule (𝔼 n) U).2

theorem hmFn_contMDiff (φ : HmTest hμ U) : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ : M → ℝ) :=
  (hmFn_isTest φ).1

theorem hmFn_continuous (φ : HmTest hμ U) : Continuous (φ : M → ℝ) :=
  (hmFn_contMDiff φ).continuous

theorem hmFn_hasCompactSupport (φ : HmTest hμ U) : HasCompactSupport (φ : M → ℝ) :=
  (hmFn_isTest φ).2.1

theorem hmFn_eq_zero_of_notMem (φ : HmTest hμ U) {x : M} (hx : x ∉ U) : (φ : M → ℝ) x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hmFn_isTest φ).2.2 h)

theorem hmFn_ext {φ ψ : HmTest hμ U} (h : (φ : M → ℝ) = ψ) : φ = ψ :=
  Subtype.ext h

@[simp] theorem hmFn_add (φ ψ : HmTest hμ U) : ((φ + ψ : HmTest hμ U) : M → ℝ) = φ + ψ := rfl

@[simp] theorem hmFn_smul (c : ℝ) (φ : HmTest hμ U) :
    ((c • φ : HmTest hμ U) : M → ℝ) = c • (φ : M → ℝ) := rfl

@[simp] theorem hmFn_zero : ((0 : HmTest hμ U) : M → ℝ) = 0 := rfl

theorem hmFn_neg (φ : HmTest hμ U) : ((-φ : HmTest hμ U) : M → ℝ) = -(φ : M → ℝ) := rfl

theorem hmFn_sub (φ ψ : HmTest hμ U) : ((φ - ψ : HmTest hμ U) : M → ℝ) = φ - ψ := rfl

theorem integrable_hmFn_mul (φ ψ : HmTest hμ U) :
    Integrable (fun x ↦ (φ : M → ℝ) x * ψ x) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact ((hmFn_continuous φ).mul (hmFn_continuous ψ)).integrable_of_hasCompactSupport
    ((hmFn_hasCompactSupport ψ).mul_left)

/-- The `H¹` pairing on test functions. -/
def hmInnerFn (φ ψ : HmTest hμ U) : ℝ :=
  dirE (n := n) μ φ ψ + ∫ x, (φ : M → ℝ) x * ψ x ∂μ

theorem hmInnerFn_add_left (φ ψ χ : HmTest hμ U) :
    hmInnerFn (φ + ψ) χ = hmInnerFn φ χ + hmInnerFn ψ χ := by
  unfold hmInnerFn
  rw [hmFn_add, dirE_add_left hμ (hmFn_contMDiff φ) (hmFn_contMDiff ψ) (hmFn_isTest χ)]
  have h1 := integrable_hmFn_mul φ χ
  have h2 := integrable_hmFn_mul ψ χ
  have : (∫ x, ((φ : M → ℝ) + ψ) x * χ x ∂μ)
      = (∫ x, (φ : M → ℝ) x * χ x ∂μ) + ∫ x, (ψ : M → ℝ) x * χ x ∂μ := by
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [add_mul])
  rw [this]; ring

theorem hmInnerFn_smul_left (c : ℝ) (φ ψ : HmTest hμ U) :
    hmInnerFn (c • φ) ψ = c * hmInnerFn φ ψ := by
  unfold hmInnerFn
  rw [hmFn_smul, dirE_smul_left (hmFn_contMDiff φ) c]
  have : (∫ x, (c • (φ : M → ℝ)) x * ψ x ∂μ) = c * ∫ x, (φ : M → ℝ) x * ψ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_assoc])
  rw [this]; ring

theorem hmInnerFn_comm (φ ψ : HmTest hμ U) : hmInnerFn φ ψ = hmInnerFn ψ φ := by
  unfold hmInnerFn
  rw [dirE_comm]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

theorem dirE_self_nonneg (φ : HmTest hμ U) : 0 ≤ dirE (n := n) μ φ φ := by
  unfold dirE
  refine integral_nonneg fun x ↦ ?_
  simp only
  rw [real_inner_self_eq_norm_sq]; positivity

theorem integral_hmFn_sq_nonneg (φ : HmTest hμ U) : 0 ≤ ∫ x, (φ : M → ℝ) x * φ x ∂μ :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

theorem hmInnerFn_self_nonneg (φ : HmTest hμ U) : 0 ≤ hmInnerFn φ φ :=
  add_nonneg (dirE_self_nonneg φ) (integral_hmFn_sq_nonneg φ)

theorem hmInnerFn_definite (φ : HmTest hμ U) (h : hmInnerFn φ φ = 0) : φ = 0 := by
  have h2 : ∫ x, (φ : M → ℝ) x * φ x ∂μ = 0 := by
    have := dirE_self_nonneg φ
    have := integral_hmFn_sq_nonneg φ
    unfold hmInnerFn at h
    linarith
  have := PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg ((φ : M → ℝ) x))
    (integrable_hmFn_mul φ φ)).1 h2
  have h4 : (fun x ↦ (φ : M → ℝ) x * φ x) = fun _ ↦ 0 :=
    ((hmFn_continuous φ).mul (hmFn_continuous φ)).ae_eq_iff_eq μ continuous_const |>.1 h3
  refine hmFn_ext (funext fun x ↦ ?_)
  have := congrFun h4 x
  simpa using this

/-- The `H¹` inner product core on test functions. -/
@[instance_reducible]
def hmCore (hμ : IsRiemannianVolume n M μ) (U : Set M) : InnerProductSpace.Core ℝ (HmTest hμ U) where
  inner := hmInnerFn
  conj_inner_symm φ ψ := by simpa using hmInnerFn_comm ψ φ
  re_inner_nonneg φ := hmInnerFn_self_nonneg φ
  add_left := hmInnerFn_add_left
  smul_left φ ψ c := by simpa using hmInnerFn_smul_left c φ ψ
  definite φ h := hmInnerFn_definite φ h

instance : NormedAddCommGroup (HmTest hμ U) := (hmCore hμ U).toNormedAddCommGroup

instance : InnerProductSpace ℝ (HmTest hμ U) :=
  InnerProductSpace.ofCore (hmCore hμ U).toCore

theorem hmTest_inner_def (φ ψ : HmTest hμ U) :
    ⟪φ, ψ⟫ = ∫ x, ⟪rgrad (E := 𝔼 n) (φ : M → ℝ) x, rgrad (E := 𝔼 n) (ψ : M → ℝ) x⟫ ∂μ
      + ∫ x, (φ : M → ℝ) x * ψ x ∂μ := rfl

theorem hmTest_norm_sq (φ : HmTest hμ U) :
    ‖φ‖ ^ 2 = dirE (n := n) μ φ φ + ∫ x, (φ : M → ℝ) x * φ x ∂μ := by
  rw [← real_inner_self_eq_norm_sq]; rfl

theorem integral_hmFn_sq_le (φ : HmTest hμ U) :
    ∫ x, (φ : M → ℝ) x * φ x ∂μ ≤ ‖φ‖ ^ 2 := by
  rw [hmTest_norm_sq]; linarith [dirE_self_nonneg φ]

/-! ### The energy completion, the inclusion `ι` and the resolvent -/

/-- `H¹₀(U)`: the Hilbert completion of the test functions on `U` in the `H¹` norm. -/
abbrev HmH10 (hμ : IsRiemannianVolume n M μ) (U : Set M) : Type u :=
  UniformSpace.Completion (HmTest hμ U)

/-- `L²(U) = L²(μ|U)`. -/
abbrev HmL2 (μ : Measure M) (U : Set M) : Type u := Lp ℝ 2 (μ.restrict U)

theorem hmFn_memLp (φ : HmTest hμ U) : MemLp (φ : M → ℝ) 2 (μ.restrict U) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact ((hmFn_continuous φ).memLp_of_hasCompactSupport (hmFn_hasCompactSupport φ)).restrict U

/-- A test function as an element of `L²(U)` (linear). -/
def hmToL2 (hμ : IsRiemannianVolume n M μ) (U : Set M) : HmTest hμ U →ₗ[ℝ] HmL2 μ U where
  toFun φ := (hmFn_memLp φ).toLp _
  map_add' φ ψ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (hmFn_memLp (φ + ψ)), MemLp.coeFn_toLp (hmFn_memLp φ),
      MemLp.coeFn_toLp (hmFn_memLp ψ),
      Lp.coeFn_add ((hmFn_memLp φ).toLp _) ((hmFn_memLp ψ).toLp _)] with x h1 h2 h3 h4
    rw [h4, Pi.add_apply, h1, h2, h3]; rfl
  map_smul' c φ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (hmFn_memLp (c • φ)), MemLp.coeFn_toLp (hmFn_memLp φ),
      Lp.coeFn_smul c ((hmFn_memLp φ).toLp _)] with x h1 h2 h4
    rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2]; rfl

theorem hmToL2_ae (φ : HmTest hμ U) :
    (hmToL2 hμ U φ : M → ℝ) =ᵐ[μ.restrict U] (φ : M → ℝ) :=
  MemLp.coeFn_toLp (hmFn_memLp φ)

theorem hmToL2_norm_sq (φ : HmTest hμ U) :
    ‖hmToL2 hμ U φ‖ ^ 2 = ∫ x, (φ : M → ℝ) x * φ x ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : (∫ x, ⟪(hmToL2 hμ U φ : M → ℝ) x, (hmToL2 hμ U φ : M → ℝ) x⟫ ∂μ.restrict U)
      = ∫ x in U, (φ : M → ℝ) x * φ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hmToL2_ae φ] with x hx
    rw [hx]; simp [sq]
  rw [h1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hmFn_eq_zero_of_notMem φ hx, zero_mul]

theorem hmToL2_norm_le (φ : HmTest hμ U) : ‖hmToL2 hμ U φ‖ ≤ 1 * ‖φ‖ := by
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hmToL2_norm_sq]; exact integral_hmFn_sq_le φ

/-- The bounded inclusion of test functions into `L²(U)`. -/
def hmToL2Clm (hμ : IsRiemannianVolume n M μ) (U : Set M) : HmTest hμ U →L[ℝ] HmL2 μ U :=
  LinearMap.mkContinuous (hmToL2 hμ U) 1 hmToL2_norm_le

theorem hmToL2Clm_apply (φ : HmTest hμ U) : hmToL2Clm hμ U φ = hmToL2 hμ U φ := rfl

/-- The extension `ι : H¹₀(U) → L²(U)` of `φ ↦ [φ]`. -/
def hmIota (hμ : IsRiemannianVolume n M μ) (_hU : IsOpen U) : HmH10 hμ U →L[ℝ] HmL2 μ U :=
  (hmToL2Clm hμ U).fromCompletion

theorem hmIota_apply_coe (hU : IsOpen U) (φ : HmTest hμ U) :
    hmIota hμ hU (φ : HmH10 hμ U) = hmToL2 hμ U φ := by
  unfold hmIota
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

theorem hmIota_coe (hU : IsOpen U) (φ : HmTest hμ U) :
    (hmIota hμ hU (φ : HmH10 hμ U) : M → ℝ) =ᵐ[μ.restrict U] (φ : M → ℝ) := by
  rw [hmIota_apply_coe]; exact hmToL2_ae φ

theorem hmIota_norm_le (hU : IsOpen U) (x : HmH10 hμ U) : ‖hmIota hμ hU x‖ ≤ ‖x‖ := by
  refine UniformSpace.Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  rw [hmIota_apply_coe, UniformSpace.Completion.norm_coe]
  simpa using hmToL2_norm_le φ

theorem hmIota_opNorm_le_one (hU : IsOpen U) : ‖hmIota hμ hU‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using hmIota_norm_le hU x

/-- The Dirichlet resolvent `G_U = (1 - Δ_U)^{-1} = ι ∘ ι†`. -/
def hmRes (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) : HmL2 μ U →L[ℝ] HmL2 μ U :=
  (hmIota hμ hU).comp (hmIota hμ hU).adjoint

theorem hmRes_isSymmetric (hU : IsOpen U) :
    (hmRes hμ hU : HmL2 μ U →ₗ[ℝ] HmL2 μ U).IsSymmetric := fun f g ↦ by
  show ⟪(hmIota hμ hU) ((hmIota hμ hU).adjoint f), g⟫ = ⟪f, (hmIota hμ hU) ((hmIota hμ hU).adjoint g)⟫
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem hmRes_isSelfAdjoint (hU : IsOpen U) : IsSelfAdjoint (hmRes hμ hU) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (hmRes_isSymmetric hU)

theorem hmRes_inner_self (hU : IsOpen U) (f : HmL2 μ U) :
    ⟪hmRes hμ hU f, f⟫ = ‖(hmIota hμ hU).adjoint f‖ ^ 2 := by
  show ⟪(hmIota hμ hU) ((hmIota hμ hU).adjoint f), f⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem hmRes_norm_le_one (hU : IsOpen U) : ‖hmRes hμ hU‖ ≤ 1 := by
  have h1 : ‖(hmIota hμ hU).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hmIota_opNorm_le_one hU
  calc ‖hmRes hμ hU‖ ≤ ‖hmIota hμ hU‖ * ‖(hmIota hμ hU).adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (hmIota_opNorm_le_one hU) h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem hmIota_adjoint_inner_test (hU : IsOpen U) (f : HmL2 μ U) (φ : HmTest hμ U) :
    ⟪(hmIota hμ hU).adjoint f, (φ : HmH10 hμ U)⟫ = ∫ x in U, (f : M → ℝ) x * φ x ∂μ := by
  rw [ContinuousLinearMap.adjoint_inner_left, hmIota_apply_coe, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hmToL2_ae φ] with x hx
  rw [hx]; simp [mul_comm]

end RicciGeometry
