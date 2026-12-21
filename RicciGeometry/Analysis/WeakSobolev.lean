module

public import RicciGeometry.Analysis.MoserThetaGlobal
public import IntermediateCurvature.Analysis.Green
public import IntermediateCurvature.Analysis.Prop31Fields
public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.Analysis.ChengYauEstimate

/-!
# `W^{1,2}` on an open subset of a Riemannian manifold (definitions)

Definitions for the printed form of Theorem 15.14 (lecture notes, p. 88 and p. 91):

* `IsTestFieldOn Ω X`: `X` is a smooth vector field with compact support in `Ω` (`C_c^∞(TΩ)`).
* `HasWeakGradOn μ Ω u V`: `∫ u div X = -∫ ⟪V, X⟫` for every test field `X` (p. 88); the section
  `V` is encoded through the real functions `⟪V, X⟫`.
* `MemW12On μ Ω u`: `u ∈ W^{1,2}(Ω)`.
* `IsWeakSubsolution μ Ω u lam`: `Δu ≥ -λu` in the distributional sense on `Ω`.
* `IsH12LocLimit μ Ω u V`: `u ∈ H^{1,2}_loc(Ω)` with gradient `V` (strong class).

This file also proves the elementary calculus of test fields and the integration by parts
`∫ f div X = -∫ ⟪∇f, X⟫` for a smooth function `f` and a `C¹` field `X` with compact support.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Smooth vector fields with compact support in `Ω` (the fields `C_c^∞(TΩ)` of p. 88). -/
def IsTestFieldOn (Ω : Set M) (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) : Prop :=
  CMDiff ∞ (T% X) ∧ ∃ K : Set M, IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, X x = 0

/-- `V` is a weak gradient of `u` on `Ω` (p. 88): `∫ u div X = -∫ ⟪V, X⟫` for all test fields. -/
def HasWeakGradOn (μ : Measure M) (Ω : Set M) (u : M → ℝ)
    (V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) : Prop :=
  ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
    Integrable (fun x ↦ ⟪V x, X x⟫) μ ∧
      ∫ x, u x * rdiv X x ∂μ = -∫ x, ⟪V x, X x⟫ ∂μ

/-- `u ∈ W^{1,2}(Ω)` (p. 88 with `p = 2`, on the open set `Ω`). -/
def MemW12On (μ : Measure M) (Ω : Set M) (u : M → ℝ) : Prop :=
  MemLp u 2 (μ.restrict Ω) ∧ ∃ V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x,
    HasWeakGradOn μ Ω u V ∧ Integrable (fun x ↦ ‖V x‖ ^ 2) (μ.restrict Ω)

/-- `Δu ≥ -λu` in the distributional sense on `Ω`: tested against smooth nonnegative functions with
compact support in `Ω`. -/
def IsWeakSubsolution (μ : Measure M) (Ω : Set M) (u : M → ℝ) (lam : ℝ) : Prop :=
  ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
    -(lam * ∫ x, u x * φ x ∂μ) ≤ ∫ x, u x * rlap (𝔼 n) φ x ∂μ

/-- `u ∈ H^{1,2}_loc(Ω)` with gradient `V`: limit of smooth functions in `L²(K)` with gradients
converging to `V` in `L²(K)`, for every compact `K ⊆ Ω`. -/
def IsH12LocLimit (μ : Measure M) (Ω : Set M) (u : M → ℝ)
    (V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) : Prop :=
  ∃ w : ℕ → M → ℝ, (∀ k, CMDiff ∞ (w k)) ∧ ∀ K : Set M, IsCompact K → K ⊆ Ω →
    Tendsto (fun k ↦ ∫⁻ x in K, ‖w k x - u x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The gradient of a smooth function is a smooth section. -/
theorem cmdiff_infty_rgrad {f : M → ℝ} (hf : CMDiff ∞ f) :
    CMDiff ∞ (T% (rgrad (E := 𝔼 n) f)) :=
  contMDiff_infty.2 fun k ↦ contMDiff_rgrad_nat hf k

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The pairing of two `C¹` sections is continuous. -/
theorem continuous_inner_sections {A B : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hA : CMDiff 1 (T% A)) (hB : CMDiff 1 (T% B)) : Continuous fun x ↦ ⟪A x, B x⟫ :=
  (ContMDiff.inner_bundle (h := IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)) hA hB).continuous

namespace IsTestFieldOn

variable {Ω Ω' : Set M} {X Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
theorem mono (h : Ω ⊆ Ω') (hX : IsTestFieldOn Ω X) : IsTestFieldOn Ω' X :=
  ⟨hX.1, let ⟨K, hK, hKΩ, hXK⟩ := hX.2; ⟨K, hK, hKΩ.trans h, hXK⟩⟩

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
theorem zero (Ω : Set M) : IsTestFieldOn (n := n) Ω (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  ⟨contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _), ∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
theorem add (hX : IsTestFieldOn Ω X) (hY : IsTestFieldOn Ω Y) : IsTestFieldOn Ω (X + Y) := by
  obtain ⟨hX1, K, hK, hKΩ, hXK⟩ := hX
  obtain ⟨hY1, L, hL, hLΩ, hYL⟩ := hY
  refine ⟨fun z ↦ (hX1 z).add_section (hY1 z), K ∪ L, hK.union hL, union_subset hKΩ hLΩ,
    fun x hx ↦ ?_⟩
  simp [hXK x fun h ↦ hx (Or.inl h), hYL x fun h ↦ hx (Or.inr h)]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- A test field times a smooth function is a test field. -/
theorem smul {ψ : M → ℝ} (hψ : CMDiff ∞ ψ) (hX : IsTestFieldOn Ω X) :
    IsTestFieldOn Ω (ψ • X) := by
  obtain ⟨hX1, K, hK, hKΩ, hXK⟩ := hX
  exact ⟨fun z ↦ (hψ z).smul_section (hX1 z), K, hK, hKΩ, fun x hx ↦ by simp [hXK x hx]⟩

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
theorem const_smul (c : ℝ) (hX : IsTestFieldOn Ω X) : IsTestFieldOn Ω (c • X) := by
  have := hX.smul (ψ := fun _ ↦ c) contMDiff_const
  exact this

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The divergence of a test field is continuous. -/
theorem continuous_rdiv (hX : IsTestFieldOn Ω X) : Continuous (rdiv X) :=
  IntermediateCurvature.continuous_rdiv (hX.1.of_le (by simp))

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The divergence of a test field vanishes outside the compact set carrying the field. -/
theorem rdiv_eq_zero (hX : IsTestFieldOn Ω X) : ∃ K : Set M, IsCompact K ∧ K ⊆ Ω ∧
    (∀ x ∉ K, X x = 0) ∧ ∀ x ∉ K, rdiv X x = 0 := by
  obtain ⟨hX1, K, hK, hKΩ, hXK⟩ := hX
  exact ⟨K, hK, hKΩ, hXK, fun x hx ↦
    rdiv_eq_zero_of_notMem (hX1.of_le (by simp)) hK.isClosed hXK hx⟩

end IsTestFieldOn

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The gradient of a smooth compactly supported function is a test field. -/
theorem isTestFieldOn_rgrad {Ω : Set M} {φ : M → ℝ} (hφ : CMDiff ∞ φ) (hc : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ Ω) : IsTestFieldOn Ω (rgrad (E := 𝔼 n) φ) :=
  ⟨cmdiff_infty_rgrad hφ, tsupport φ, hc, hΩ, fun _ hx ↦ rgrad_eq_zero_of_notMem_tsupport hx⟩

/-- **Integration by parts.** For `f` smooth and `X` a `C¹` field vanishing outside a compact set,
`∫ f div X = -∫ ⟪∇f, X⟫`. -/
theorem integral_mul_rdiv [SigmaCompactSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {f : M → ℝ} (hf : CMDiff ∞ f) {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : CMDiff 1 (T% X)) {K : Set M} (hK : IsCompact K) (hXK : ∀ z ∉ K, X z = 0) :
    ∫ z, f z * rdiv X z ∂μ = -∫ z, ⟪rgrad (E := 𝔼 n) f z, X z⟫ ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hf1 : CMDiff 1 f := hf.of_le (by simp)
  set Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := f • X with hY
  have hYC : CMDiff 1 (T% Y) := fun z ↦ (hf1 z).smul_section (hX z)
  have hYK : ∀ z ∉ K, Y z = 0 := fun z hz ↦ by simp [hY, hXK z hz]
  have hdivY : ∫ z, rdiv Y z ∂μ = 0 := integral_rdiv_eq_zero hμ hYC hK hYK
  have hA : Integrable (fun z ↦ f z * rdiv X z) μ :=
    (hf1.continuous.mul (IntermediateCurvature.continuous_rdiv hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by
        simp [rdiv_eq_zero_of_notMem hX hK.isClosed hXK hz])
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) f)) := (cmdiff_infty_rgrad hf).of_le (by simp)
  have hB : Integrable (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, X z⟫) μ :=
    (continuous_inner_sections hgr hX).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by simp [hXK z hz])
  have hpt : ∀ z, rdiv Y z = f z * rdiv X z + ⟪rgrad (E := 𝔼 n) f z, X z⟫ := fun z ↦
    rdiv_smul' ((hX z).mdifferentiableAt one_ne_zero) ((hf1 z).mdifferentiableAt one_ne_zero)
  have := integral_add hA hB
  simp only [← hpt] at this
  linarith

end RicciGeometry
