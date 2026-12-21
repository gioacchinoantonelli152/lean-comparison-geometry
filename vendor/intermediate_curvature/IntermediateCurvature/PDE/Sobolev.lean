module

public import IntermediateCurvature.Analysis.ChartIntegral
public import IntermediateCurvature.Analysis.Green
public import IntermediateCurvature.Analysis.CurvatureIdentity
public import IntermediateCurvature.Analysis.Prop31Fields

/-!
# Test functions, Dirichlet energy and `H¹₀` on a Riemannian manifold

* `IsTestFnOn E U φ`: `φ : M → ℝ` is smooth, compactly supported, with `tsupport φ ⊆ U`;
  `mTestSubmodule E U` is the corresponding submodule of `M → ℝ`.
* Linearity of the Riemannian gradient (`rgrad_add`, `rgrad_sub`, `rgrad_const_smul`).
* `dirE μ f g = ∫ ⟪∇f, ∇g⟫ dμ` and its integrability/bilinearity on test functions.
* `DirichletPoincare μ U C`: `∫ φ² ≤ C ∫ ‖∇φ‖²` for test functions `φ` on `U`.
* `IsH10Limit μ U v`: `v` is a limit of test functions on `U` in the `H¹(U)` norm (the concrete
  meaning of `v ∈ H¹₀(U)`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- `φ` is a test function on `U`: smooth, compactly supported, with support in `U`. -/
def IsTestFnOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] (U : Set M) (φ : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- The test functions on `U` as a submodule of `M → ℝ`. -/
def mTestSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] (U : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {φ | IsTestFnOn E U φ}
  add_mem' {φ ψ} hφ hψ :=
    ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
      (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' c {φ} hφ :=
    ⟨(contMDiff_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (c := c) (n := ∞)).smul hφ.1, hφ.2.1.smul_left,
      fun x hx ↦ hφ.2.2 ((tsupport_smul_subset_right (fun _ : M ↦ c) φ) hx)⟩

theorem mem_mTestSubmodule {U : Set M} {φ : M → ℝ} :
    φ ∈ mTestSubmodule E U ↔ IsTestFnOn E U φ := Iff.rfl

theorem IsTestFnOn.add {U : Set M} {φ ψ : M → ℝ} (hφ : IsTestFnOn E U φ)
    (hψ : IsTestFnOn E U ψ) : IsTestFnOn E U (φ + ψ) :=
  (mTestSubmodule E U).add_mem hφ hψ

theorem IsTestFnOn.sub {U : Set M} {φ ψ : M → ℝ} (hφ : IsTestFnOn E U φ)
    (hψ : IsTestFnOn E U ψ) : IsTestFnOn E U (φ - ψ) :=
  (mTestSubmodule E U).sub_mem hφ hψ

theorem IsTestFnOn.const_smul {U : Set M} {φ : M → ℝ} (hφ : IsTestFnOn E U φ) (c : ℝ) :
    IsTestFnOn E U (c • φ) :=
  (mTestSubmodule E U).smul_mem c hφ

theorem IsTestFnOn.mdifferentiableAt {U : Set M} {φ : M → ℝ} (hφ : IsTestFnOn E U φ) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ x :=
  (hφ.1 x).mdifferentiableAt (by simp)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-! ### Linearity of the gradient -/

theorem rgrad_add {f g : M → ℝ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x) :
    rgrad (E := E) (f + g) x = rgrad (E := E) f x + rgrad (E := E) g x := by
  symm
  refine eq_rgrad_iff.mpr fun v ↦ ?_
  rw [inner_add_left, inner_rgrad, inner_rgrad, mvfderiv_add hf hg]
  rfl

theorem rgrad_sub {f g : M → ℝ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x) :
    rgrad (E := E) (f - g) x = rgrad (E := E) f x - rgrad (E := E) g x := by
  symm
  refine eq_rgrad_iff.mpr fun v ↦ ?_
  rw [inner_sub_left, inner_rgrad, inner_rgrad, mvfderiv_sub hf hg]
  rfl

theorem rgrad_const_smul {f : M → ℝ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x)
    (c : ℝ) : rgrad (E := E) (c • f) x = c • rgrad (E := E) f x := by
  symm
  refine eq_rgrad_iff.mpr fun v ↦ ?_
  have h := mvfderiv_smul (I := 𝓘(ℝ, E)) (x := x) (a := fun _ ↦ c) mdifferentiableAt_const hf
  rw [real_inner_smul_left, inner_rgrad]
  have h2 : (c • f : M → ℝ) = (fun _ : M ↦ c) • f := rfl
  rw [h2, h]
  simp [mvfderiv, mfderiv_const]

theorem rgrad_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    rgrad (E := E) f x = 0 := by
  refine (eq_rgrad_iff.mpr fun v ↦ ?_).symm
  rw [inner_zero_left, mvfderiv_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx) v]
  simp

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- `x ↦ ⟪∇f, ∇g⟫` is continuous for smooth `f, g`. -/
theorem continuous_inner_rgrad {f g : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g) :
    Continuous (fun x ↦ ⟪rgrad (E := E) f x, rgrad (E := E) g x⟫) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have h := contMDiffAt_inner_two (k := 1) (contMDiff_rgrad_nat hf 1 x)
    (contMDiff_rgrad_nat hg 1 x)
  exact h.continuousAt

end General

/-! ### Dirichlet energy on a Riemannian manifold with its volume -/

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The Dirichlet pairing `∫ ⟪∇f, ∇g⟫ dμ`. -/
def dirE (μ : Measure M) (f g : M → ℝ) : ℝ :=
  ∫ x, ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) g x⟫ ∂μ

/-- **Poincaré inequality** with constant `C` for test functions on `U`. -/
def DirichletPoincare (μ : Measure M) (U : Set M) (C : ℝ) : Prop :=
  ∀ φ : M → ℝ, IsTestFnOn (𝔼 n) U φ →
    ∫ x, φ x ^ 2 ∂μ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ∂μ

/-- **`v ∈ H¹₀(U)`** (concrete form): `v` is the limit, in the `H¹(U)` norm, of test functions
on `U`. Here `∇v = rgrad v` is the Riemannian gradient of `v` (used for `v` smooth on `U`). -/
def IsH10Limit (μ : Measure M) (U : Set M) (v : M → ℝ) : Prop :=
  ∃ φ : ℕ → M → ℝ, (∀ k, IsTestFnOn (𝔼 n) U (φ k)) ∧
    (∀ k, IntegrableOn (fun x ↦ (φ k x - v x) ^ 2) U μ) ∧
    (∀ k, IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ ^ 2) U μ) ∧
    Tendsto (fun k ↦ ∫ x in U, (φ k x - v x) ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ x in U, ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ ^ 2 ∂μ)
      atTop (𝓝 0)

omit [MeasurableSpace M] [BorelSpace M] in
/-- `⟪∇f, ∇φ⟫` has compact support when `φ` does. -/
theorem hasCompactSupport_inner_rgrad {f φ : M → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) φ x⟫) :=
  HasCompactSupport.intro hφ fun x hx ↦ by
    rw [rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) hx, inner_zero_right]

theorem integrable_inner_rgrad (hμ : IsRiemannianVolume n M μ) {f φ : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hφ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) φ x⟫) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact (continuous_inner_rgrad hf hφ).integrable_of_hasCompactSupport
    (hasCompactSupport_inner_rgrad hφc)

theorem integrable_inner_rgrad' (hμ : IsRiemannianVolume n M μ) {f φ : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hφ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ ⟪rgrad (E := 𝔼 n) φ x, rgrad (E := 𝔼 n) f x⟫) μ := by
  exact (integrable_inner_rgrad hμ hf hφ hφc).congr
    (Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-! ### Bilinearity of the Dirichlet pairing on test functions -/

section Bilinear

variable {U : Set M}

theorem dirE_add_left (hμ : IsRiemannianVolume n M μ) {f g φ : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g)
    (hφ : IsTestFnOn (𝔼 n) U φ) : dirE (n := n) μ (f + g) φ = dirE (n := n) μ f φ + dirE (n := n) μ g φ := by
  unfold dirE
  rw [← integral_add (integrable_inner_rgrad hμ hf hφ.1 hφ.2.1)
    (integrable_inner_rgrad hμ hg hφ.1 hφ.2.1)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [rgrad_add ((hf x).mdifferentiableAt (by simp)) ((hg x).mdifferentiableAt (by simp)),
    inner_add_left]

theorem dirE_smul_left {f φ : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (c : ℝ) :
    dirE (n := n) μ (c • f) φ = c * dirE (n := n) μ f φ := by
  unfold dirE
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [rgrad_const_smul ((hf x).mdifferentiableAt (by simp)), real_inner_smul_left]

theorem dirE_comm (f g : M → ℝ) : dirE (n := n) μ f g = dirE (n := n) μ g f := by
  unfold dirE
  simp_rw [real_inner_comm (rgrad (E := 𝔼 n) f _)]

theorem dirE_add_right (hμ : IsRiemannianVolume n M μ) {f a b : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (ha : IsTestFnOn (𝔼 n) U a)
    (hb : IsTestFnOn (𝔼 n) U b) : dirE (n := n) μ f (a + b) = dirE (n := n) μ f a + dirE (n := n) μ f b := by
  unfold dirE
  rw [← integral_add (integrable_inner_rgrad hμ hf ha.1 ha.2.1)
    (integrable_inner_rgrad hμ hf hb.1 hb.2.1)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [rgrad_add (ha.mdifferentiableAt x) (hb.mdifferentiableAt x), inner_add_right]

theorem dirE_smul_right {f a : M → ℝ} (ha : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ a) (c : ℝ) :
    dirE (n := n) μ f (c • a) = c * dirE (n := n) μ f a := by
  rw [dirE_comm, dirE_smul_left ha, dirE_comm]

theorem dirE_self_nonneg (f : M → ℝ) : 0 ≤ dirE (n := n) μ f f :=
  integral_nonneg fun x ↦ real_inner_self_nonneg

theorem dirE_self_eq (f : M → ℝ) :
    dirE (n := n) μ f f = ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ^ 2 ∂μ := by
  unfold dirE
  simp_rw [real_inner_self_eq_norm_sq]

end Bilinear

end IntermediateCurvature.PDE
