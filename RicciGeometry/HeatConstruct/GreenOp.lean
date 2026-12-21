module

public import RicciGeometry.HeatConstruct.GreenEnergy
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Green operator on `L²₀(M)` (heat-kernel construction)

The map `f ↦ Gf` on smooth mean-zero functions is `L²`-bounded (`heatGreen_zbound`), and smooth
mean-zero functions are dense in `L²₀ = heatL2Zero hμ`, so it extends to a continuous linear map
`heatGreenOp hn hμ : L²₀ →L[ℝ] L²₀`. We prove:

* `heatGreenOp_embed`: it agrees with `G` on smooth mean-zero functions;
* `heatGreenOp_symm`, `heatGreenOp_isSymmetric`: it is symmetric (self-adjoint);
* `heatGreenOp_nonneg`: `⟪G x, x⟫ ≥ 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- The smooth continuous functions of mean zero, a submodule of `C(M, ℝ)`. -/
def heatGreenSub (hμ : IsRiemannianVolume n M μ) : Submodule ℝ C(M, ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (f : M → ℝ) ∧ ∫ x, f x ∂μ = 0}
  add_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    refine ⟨hf.add hg, ?_⟩
    show ∫ x, (f x + g x) ∂μ = 0
    rw [integral_add (heatGreen_integrable hμ f.continuous) (heatGreen_integrable hμ g.continuous),
      hf0, hg0, add_zero]
  zero_mem' := by
    refine ⟨contMDiff_const, ?_⟩
    show ∫ _x, (0 : ℝ) ∂μ = 0
    simp
  smul_mem' := by
    rintro c f ⟨hf, hf0⟩
    refine ⟨(contMDiff_const.mul hf :
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ c * f x)), ?_⟩
    show ∫ x, c * f x ∂μ = 0
    rw [integral_const_mul, hf0, mul_zero]

theorem heatGreenSub_smooth (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ((f : C(M, ℝ)) : M → ℝ) := f.2.1

theorem heatGreenSub_mean (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ) :
    ∫ x, (f : C(M, ℝ)) x ∂μ = 0 := f.2.2

/-- `G` as a linear map from smooth mean-zero functions to continuous functions. -/
def heatGreenCM (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    heatGreenSub hμ →ₗ[ℝ] C(M, ℝ) where
  toFun f := ⟨heatGreenFn hn hμ ((f : C(M, ℝ)) : M → ℝ),
    (heatGreenFn_spec hn hμ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)).1.continuous⟩
  map_add' f g := by
    ext x
    exact congrFun (heatGreenFn_add hn hμ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)
      (heatGreenSub_smooth hμ g) (heatGreenSub_mean hμ g)) x
  map_smul' c f := by
    ext x
    exact congrFun (heatGreenFn_smul hn hμ c (heatGreenSub_smooth hμ f)
      (heatGreenSub_mean hμ f)) x

/-- The class in `L²₀` of a continuous function of mean zero. -/
def heatGreenMem (hμ : IsRiemannianVolume n M μ) {g : C(M, ℝ)} (hg : ∫ x, g x ∂μ = 0) :
    heatL2Zero hμ :=
  ⟨heatL2ToL2 hμ g, (mem_heatL2Zero hμ).2 (by
    rw [← hg]; exact integral_congr_ae (heatL2ToL2_ae hμ g))⟩

/-- Smooth mean-zero functions as elements of `L²₀`. -/
def heatGreenEmb (hμ : IsRiemannianVolume n M μ) : heatGreenSub hμ →ₗ[ℝ] heatL2Zero hμ :=
  LinearMap.codRestrict (heatL2Zero hμ)
    ((heatL2ToL2 hμ : C(M, ℝ) →L[ℝ] Lp ℝ 2 μ).toLinearMap ∘ₗ (heatGreenSub hμ).subtype)
    fun f ↦ (heatGreenMem hμ (heatGreenSub_mean hμ f)).2

theorem heatGreenEmb_coe (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ) :
    ((heatGreenEmb hμ f : heatL2Zero hμ) : Lp ℝ 2 μ) = heatL2ToL2 hμ (f : C(M, ℝ)) := rfl

/-- `G` as a linear map from smooth mean-zero functions to `L²₀`. -/
def heatGreenZ (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    heatGreenSub hμ →ₗ[ℝ] heatL2Zero hμ :=
  LinearMap.codRestrict (heatL2Zero hμ)
    ((heatL2ToL2 hμ : C(M, ℝ) →L[ℝ] Lp ℝ 2 μ).toLinearMap ∘ₗ heatGreenCM hn hμ)
    fun f ↦ (heatGreenMem hμ (g := heatGreenCM hn hμ f)
      (heatGreenFn_spec hn hμ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)).2.2).2

theorem heatGreenZ_coe (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ) :
    ((heatGreenZ hn hμ f : heatL2Zero hμ) : Lp ℝ 2 μ) =
      heatL2ToL2 hμ (heatGreenCM hn hμ f) := rfl

theorem heatGreenCM_apply (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ)
    (x : M) : heatGreenCM hn hμ f x = heatGreenFn hn hμ ((f : C(M, ℝ)) : M → ℝ) x := rfl

/-- `L²₀` is complete. -/
theorem heatGreen_completeZero (hμ : IsRiemannianVolume n M μ) :
    CompleteSpace (heatL2Zero hμ) :=
  (heatL2Zero_isClosed hμ).completeSpace_coe

/-- **`L²` bound for `G`** on smooth mean-zero functions. -/
theorem heatGreen_zbound (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : heatGreenSub hμ,
      ‖heatGreenZ hn hμ f‖ ≤ C * ‖heatGreenEmb hμ f‖ := by
  obtain ⟨C, hC, hb⟩ := heatGreen_bound hn hμ
  refine ⟨C, hC, fun f ↦ ?_⟩
  have h := (hb _ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)).1
  have h1 : ‖heatGreenZ hn hμ f‖ ^ 2 = ∫ x, heatGreenFn hn hμ ((f : C(M, ℝ)) : M → ℝ) x ^ 2 ∂μ :=
    heatGreen_norm_sq hμ (heatGreenCM hn hμ f)
  have h2 : ‖heatGreenEmb hμ f‖ ^ 2 = ∫ x, (f : C(M, ℝ)) x ^ 2 ∂μ :=
    heatGreen_norm_sq hμ (f : C(M, ℝ))
  by_contra hlt
  push_neg at hlt
  nlinarith [mul_nonneg hC (norm_nonneg (heatGreenEmb hμ f)), norm_nonneg (heatGreenZ hn hμ f)]

/-- Smooth mean-zero functions are dense in `L²₀`. -/
theorem heatGreenEmb_denseRange (hμ : IsRiemannianVolume n M μ) :
    DenseRange (heatGreenEmb hμ) := by
  rw [Metric.denseRange_iff]
  intro g r hr
  obtain ⟨f, hf, hf0, hd⟩ := heatL2Zero_approx hμ g.2 hr
  refine ⟨⟨f, hf, hf0⟩, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  exact hd

/-- **The Green operator on `L²₀`**: the continuous extension of `G`. -/
def heatGreenOp (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    heatL2Zero hμ →L[ℝ] heatL2Zero hμ :=
  haveI := heatGreen_completeZero hμ
  (heatGreenZ hn hμ).extendOfNorm (heatGreenEmb hμ)

/-- The extension agrees with `G` on smooth mean-zero functions. -/
theorem heatGreenOp_embed (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ) :
    heatGreenOp hn hμ (heatGreenEmb hμ f) = heatGreenZ hn hμ f := by
  haveI := heatGreen_completeZero hμ
  obtain ⟨C, -, hC⟩ := heatGreen_zbound hn hμ
  exact LinearMap.extendOfNorm_eq (heatGreenEmb_denseRange hμ) ⟨C, hC⟩ f

/-- The extension in `L²(μ)`-terms: on a smooth mean-zero `f`, `heatGreenOp` sends the class of
`f` to the class of `Gf`. -/
theorem heatGreenOp_toL2 (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (f : heatGreenSub hμ) :
    ((heatGreenOp hn hμ (heatGreenEmb hμ f) : heatL2Zero hμ) : Lp ℝ 2 μ) =
      heatL2ToL2 hμ ⟨heatGreenFn hn hμ ((f : C(M, ℝ)) : M → ℝ),
        (heatGreenFn_spec hn hμ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)).1.continuous⟩ := by
  rw [heatGreenOp_embed]; rfl

/-- **Norm bound** for the extension. -/
theorem heatGreenOp_norm_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : heatL2Zero hμ, ‖heatGreenOp hn hμ x‖ ≤ C * ‖x‖ := by
  haveI := heatGreen_completeZero hμ
  obtain ⟨C, hC0, hC⟩ := heatGreen_zbound hn hμ
  exact ⟨C, hC0, LinearMap.norm_extendOfNorm_apply_le (heatGreenEmb_denseRange hμ) C hC⟩

/-- **Symmetry of the Green operator on `L²₀`.** -/
theorem heatGreenOp_symm (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x y : heatL2Zero hμ) :
    ⟪heatGreenOp hn hμ x, y⟫ = ⟪x, heatGreenOp hn hμ y⟫ := by
  refine DenseRange.induction_on₂
    (p := fun x y : heatL2Zero hμ ↦ ⟪heatGreenOp hn hμ x, y⟫ = ⟪x, heatGreenOp hn hμ y⟫)
    (heatGreenEmb_denseRange hμ) ?_ ?_ x y
  · exact isClosed_eq
      (((heatGreenOp hn hμ).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((heatGreenOp hn hμ).continuous.comp continuous_snd))
  · intro f g
    rw [heatGreenOp_embed, heatGreenOp_embed, Submodule.coe_inner, Submodule.coe_inner,
      heatGreenZ_coe, heatGreenEmb_coe, heatGreenEmb_coe, heatGreenZ_coe,
      heatL2_inner_toL2, heatL2_inner_toL2]
    have := heatGreen_symm hn hμ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)
      (heatGreenSub_smooth hμ g) (heatGreenSub_mean hμ g)
    exact this

/-- The Green operator on `L²₀` is symmetric (self-adjoint, in the `IsSymmetric` form). -/
theorem heatGreenOp_isSymmetric (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    (heatGreenOp hn hμ : heatL2Zero hμ →ₗ[ℝ] heatL2Zero hμ).IsSymmetric :=
  fun x y ↦ heatGreenOp_symm hn hμ x y

/-- **Positivity**: `⟪Gx, x⟫ ≥ 0` on `L²₀`. -/
theorem heatGreenOp_nonneg (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x : heatL2Zero hμ) :
    0 ≤ ⟪heatGreenOp hn hμ x, x⟫ := by
  refine DenseRange.induction_on (p := fun x : heatL2Zero hμ ↦ 0 ≤ ⟪heatGreenOp hn hμ x, x⟫)
    (heatGreenEmb_denseRange hμ) x ?_ ?_
  · exact isClosed_le continuous_const
      (((heatGreenOp hn hμ).continuous).inner continuous_id)
  · intro f
    rw [heatGreenOp_embed, Submodule.coe_inner, heatGreenZ_coe, heatGreenEmb_coe,
      heatL2_inner_toL2]
    have hE := heatGreen_energy hn hμ (heatGreenSub_smooth hμ f) (heatGreenSub_mean hμ f)
    have h0 : 0 ≤ ∫ z, ‖rgrad (E := 𝔼 n) (heatGreenFn hn hμ ((f : C(M, ℝ)) : M → ℝ)) z‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hE] at h0
    exact h0

end RicciGeometry
