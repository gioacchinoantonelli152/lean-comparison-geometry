module

public import IntermediateCurvature.Analysis.Gradient
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Functions of bounded variation and sets of finite perimeter (Definitions 6.8, 6.9)

Lecture notes, Definition 6.8 (p. 32): for a Riemannian manifold `(M, g)`, `f ∈ L¹_loc(M)` and `A ⊂ M`
open,
`|Df|(A) := inf { liminf_k ∫_A |∇f_k| dm : f_k ∈ Lip_loc(A), f_k → f in L¹_loc(A) }`;
`f ∈ BV_loc(M)` iff `|Df|(A) < +∞` for every relatively compact open `A ⋐ M`; `f ∈ BV(M)` iff
`f ∈ L¹(M)` and `|Df|(M) < +∞` (p. 33). Definition 6.9 (p. 33): `E ⊂ M` measurable has locally finite
perimeter iff `χ_E ∈ BV_loc(M)`, `P(E, A) := |Dχ_E|(A)`; finite perimeter iff `χ_E ∈ BV(M)`,
`P(E) := |Dχ_E|(M)`.

Readings:
* `Lip_loc(A)` is `LocallyLipschitzOn A` for the distance of `M`; the approximants are functions
  `M → ℝ` and only their restriction to `A` matters (the integrand and the convergence live on `A`).
* `|∇f_k|` is `ENNReal.ofReal ‖rgrad f_k‖`; `rgrad` is the Riemannian gradient with the value `0` where `f_k` is not
  differentiable (a null set on `A` by Rademacher's theorem, so the integral is the printed one).
* `f_k → f in L¹_loc(A)` means `∫_K |f_k - f| dm → 0` for every compact `K ⊆ A`.
* `|Df|(A)` and `P(E, A)` are the `[0, ∞]`-valued infima for every `f`, `E`, `A`; on the
  printed domains they coincide with the printed values. The measure `μ` is an arbitrary measure here;
  it is the Riemannian volume in all uses.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {M : Type u} [EMetricSpace M] [MeasurableSpace M]

/-- The sequence `u` is an admissible approximation of `f` on `A` in Definition 6.8:
`u k ∈ Lip_loc(A)` for all `k` and `u k → f` in `L¹_loc(A)` (`∫_K |u k - f| dm → 0` for every
compact `K ⊆ A`). -/
def IsLipApprox (μ : Measure M) (f : M → ℝ) (A : Set M) (u : ℕ → M → ℝ) : Prop :=
  (∀ k, LocallyLipschitzOn A (u k)) ∧
    ∀ K ⊆ A, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K, ‖u k x - f x‖ₑ ∂μ) atTop (𝓝 0)

variable (n : ℕ) [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Definition 6.8** (p. 32): the total variation `|Df|(A)` of `f` on `A`, as the relaxation
`inf { liminf_k ∫_A |∇f_k| dm : f_k ∈ Lip_loc(A), f_k → f in L¹_loc(A) }` with values in `[0, ∞]`. -/
def tvOpen (μ : Measure M) (f : M → ℝ) (A : Set M) : ℝ≥0∞ :=
  ⨅ (u : ℕ → M → ℝ) (_ : IsLipApprox μ f A u),
    liminf (fun k ↦ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop

/-- **Definition 6.8** (p. 32): `f ∈ BV_loc(M)` iff `f ∈ L¹_loc(M)` and `|Df|(A) < +∞` for every
relatively compact open set `A ⋐ M`. -/
def BVLoc (μ : Measure M) (f : M → ℝ) : Prop :=
  LocallyIntegrable f μ ∧ ∀ A : Set M, IsOpen A → IsCompact (closure A) → tvOpen n μ f A < ⊤

/-- **Definition 6.8** (p. 33): `f ∈ BV(M)` iff `f ∈ L¹(M)` and `|Df|(M) < +∞`. -/
def BV (μ : Measure M) (f : M → ℝ) : Prop :=
  Integrable f μ ∧ tvOpen n μ f univ < ⊤

/-- **Definition 6.9** (p. 33): the perimeter `P(E, A) := |Dχ_E|(A)`, in `[0, ∞]` for every set. -/
def perimeterIn (μ : Measure M) (E A : Set M) : ℝ≥0∞ :=
  tvOpen n μ (E.indicator (1 : M → ℝ)) A

/-- **Definition 6.9** (p. 33): the perimeter `P(E) := |Dχ_E|(M)`, in `[0, ∞]` for every set. -/
def perimeter (μ : Measure M) (E : Set M) : ℝ≥0∞ :=
  perimeterIn n μ E univ

/-- **Definition 6.9** (p. 33): a measurable set `E` has locally finite perimeter iff
`χ_E ∈ BV_loc(M)`. -/
def HasLocFinitePerimeter (μ : Measure M) (E : Set M) : Prop :=
  MeasurableSet E ∧ BVLoc n μ (E.indicator (1 : M → ℝ))

/-- **Definition 6.9** (p. 33): a measurable set `E` has finite perimeter iff `χ_E ∈ BV(M)`. -/
def HasFinitePerimeter (μ : Measure M) (E : Set M) : Prop :=
  MeasurableSet E ∧ BV n μ (E.indicator (1 : M → ℝ))

variable {n} in
theorem hasFinitePerimeter_iff {μ : Measure M} {E : Set M} :
    HasFinitePerimeter n μ E ↔ MeasurableSet E ∧ μ E < ⊤ ∧ perimeter n μ E < ⊤ := by
  unfold HasFinitePerimeter BV perimeter perimeterIn
  refine and_congr_right fun hE ↦ ?_
  have h : IntegrableOn (1 : M → ℝ) E μ ↔ μ E < ⊤ := by
    rw [show (1 : M → ℝ) = fun _ ↦ (1 : ℝ) from rfl, integrableOn_const_iff]
    simp [lt_top_iff_ne_top]
  rw [integrable_indicator_iff hE, h]

end RicciGeometry
