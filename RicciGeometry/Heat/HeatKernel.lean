module

public import RicciGeometry.Heat.SpaceTime
public import RicciGeometry.Volume
public import RicciGeometry.Curvature
public import RicciGeometry.Analysis.ChengYauLocalCore
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The heat-kernel predicate and the heat-kernel input

For a Riemannian volume
`μ` and `H : M → M → ℝ → ℝ` (`H x y t`):

* `IsFundamentalSolution n μ H`: `H` is a positive fundamental solution of the heat equation
  (joint `C^∞` on `M × M × (0, ∞)`, positive, heat equation in the first variable, initial condition);
* `IsHeatKernel n μ H`: the properties of the minimal heat kernel listed on pp. 61-62 of the lecture
  notes (smooth, positive, symmetric, heat equation, semigroup, integrable, mass `≤ 1`, initial
  condition);
* `HeatKernelInput`: the statement that the minimal heat kernel exists on every connected Riemannian
  manifold (Grigor'yan) and, on complete manifolds with Ricci curvature bounded below, is stochastically
  complete.  It is a `Prop`-valued definition; it is **proved** as
  `RicciGeometry.heatKernelInput_holds` (`HeatMinimal/Assembly.lean`; stochastic
  completeness by Yau's barrier argument).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Defs

variable {M : Type u} [EMetricSpace M]

/-- A positive fundamental solution of the heat equation (used for the minimality of the heat kernel):
`H` is jointly `C^∞` on `M × M × (0, ∞)`, positive, solves `∂ₜ H(·, y, t) = Δ H(·, y, t)` and has initial
value `δ_y`.  These are the fields `smooth`, `pos`, `heat`, `initial` of `IsHeatKernel`. -/
structure IsFundamentalSolution (n : ℕ) [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] (μ : Measure M) (H : M → M → ℝ → ℝ) : Prop where
  smooth : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
    (fun q : (M × M) × ℝ ↦ H q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0)
  pos : ∀ x y t, 0 < t → 0 < H x y t
  heat : ∀ x y t, 0 < t →
    HasDerivAt (fun s ↦ H x y s) (rlap (𝔼 n) (fun z ↦ H z y t) x) t
  initial : ∀ y (φ : M → ℝ), ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    Tendsto (fun t ↦ ∫ x, H x y t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y))

/-- The properties of the minimal heat kernel listed on pp. 61-62:
joint smoothness on `M × M × (0, ∞)` (`smooth`), positivity, symmetry, the heat equation in the first
variable, the semigroup property, integrability, total mass `≤ 1`, and the initial condition
`∫ H(x, y, t) φ(x) dμ(x) → φ(y)` as `t → 0⁺` for smooth compactly supported `φ`. -/
structure IsHeatKernel (n : ℕ) [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] (μ : Measure M) (H : M → M → ℝ → ℝ) : Prop where
  smooth : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
    (fun q : (M × M) × ℝ ↦ H q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0)
  pos : ∀ x y t, 0 < t → 0 < H x y t
  symm : ∀ x y t, 0 < t → H x y t = H y x t
  heat : ∀ x y t, 0 < t →
    HasDerivAt (fun s ↦ H x y s) (rlap (𝔼 n) (fun z ↦ H z y t) x) t
  semigroup : ∀ x y t s, 0 < t → 0 < s → H x y (t + s) = ∫ z, H x z t * H z y s ∂μ
  integrable : ∀ y t, 0 < t → Integrable (fun x ↦ H x y t) μ
  mass_le : ∀ y t, 0 < t → ∫ x, H x y t ∂μ ≤ 1
  initial : ∀ y (φ : M → ℝ), ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    Tendsto (fun t ↦ ∫ x, H x y t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y))

end Defs

/-- **The minimal heat kernel exists** (statement).  On every connected Riemannian manifold without
boundary the minimal heat kernel exists (Grigor'yan): there is `H` with `IsHeatKernel`, minimal among the
positive fundamental solutions; on complete manifolds with Ricci curvature bounded below it is
stochastically complete (`∫ H(x, y, t) dμ(x) = 1`; the notes cite Li-Yau).  Proved as
`RicciGeometry.heatKernelInput_holds` (`HeatMinimal/Assembly.lean`). -/
def HeatKernelInput : Prop :=
  ∀ (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M), IsRiemannianVolume n M μ →
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧
      (∀ H' : M → M → ℝ → ℝ, IsFundamentalSolution n μ H' → ∀ x y t, 0 < t → H x y t ≤ H' x y t) ∧
      (CompleteSpace M → (∃ κ : ℝ, RicciGE n M κ) → ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1)

end RicciGeometry
