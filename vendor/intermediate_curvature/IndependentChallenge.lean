import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Independent (blind) reconstruction of Theorem 1.2

G. Antonelli, "Universal Volume Growth Bounds from Positive Intermediate Curvature",
arXiv 2608.14507v2 (local PDF, SHA-256 f2b6753e…909f), Theorem 1.2 (p. 1), Definition 1.1 (p. 1),
curvature convention §2.1 (p. 5).

Written from the PDF and the author's rulings only.

Encoding of "a smooth Riemannian `n`-manifold `(M, g)` with its Riemannian distance":
* model space `E n := EuclideanSpace ℝ (Fin n)`, model with corners `𝓘(ℝ, E n)` (no boundary);
* `[MetricSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]` (smooth manifold, the
  topology is the one of the metric);
* `[RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x)]` (the metric `g` as data) and
  `[IsContMDiffRiemannianBundle 𝓘(ℝ, E n) ∞ (E n) (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x)]`
  (`g` is `C^∞`);
* `[IsRiemannianManifold 𝓘(ℝ, E n) M]`: the distance of `M` *is* the Riemannian distance
  (`edist x y = riemannianEDist`, the infimum of `g`-lengths of `C¹` paths);
* `[CompleteSpace M] [ConnectedSpace M]`.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal Topology

set_option autoImplicit false

namespace IndependentSpec

/-- The model space `ℝⁿ` (Euclidean inner product, Lebesgue measure as `volume`). -/
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

section Geometry

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The genuine Levi-Civita connection of `(M, g)` (Mathlib's
`CovariantDerivative.leviCivitaConnection`, metric-compatible and torsion-free).
Convention: `nabla Y x v = ∇_v Y` at `x`. -/
abbrev nabla : CovariantDerivative 𝓘(ℝ, 𝔼 n) (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _) :=
  -- `C^∞` metric ⇒ `C¹` metric (instance search times out on this step, so we supply it).
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ((⊤ : ℕ∞) : ℕ∞ω)) (ENat.LEInfty.out (m := 1))
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

/-- The Riemann curvature tensor at `x`, in the paper's convention (§2.1, p. 5):
`R(X,Y)Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_{[X,Y]} Z`,
evaluated on tangent vectors `u v w ∈ T_xM` by extending them to vector fields
`X = extend u`, `Y = extend v`, `Z = extend w` (Mathlib's `FiberBundle.extend`, which is
smooth on a neighbourhood of `x`, constant in the trivialisation at `x`, and equals the given
vector at `x`).  By tensoriality the value does not depend on the extension. -/
def riemann (x : M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) : TangentSpace 𝓘(ℝ, 𝔼 n) x :=
  let X : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y := FiberBundle.extend (𝔼 n) u
  let Y : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y := FiberBundle.extend (𝔼 n) v
  let Z : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y := FiberBundle.extend (𝔼 n) w
  -- `∇_X (∇_Y Z)`
  nabla (fun y : M ↦ nabla Z y (Y y)) x (X x)
  -- `− ∇_Y (∇_X Z)`
  - nabla (fun y : M ↦ nabla Z y (X y)) x (Y x)
  -- `− ∇_{[X,Y]} Z`
  - nabla Z x (VectorField.mlieBracket 𝓘(ℝ, 𝔼 n) X Y x)

/-- Sectional-curvature expression `Sect(u ∧ v) = ⟨R(u,v)v, u⟩` (§2.1, p. 5), meant for
orthonormal `u, v` (it is the sectional curvature of `span{u,v}` in that case). -/
def sect (x : M) (u v : TangentSpace 𝓘(ℝ, 𝔼 n) x) : ℝ :=
  inner ℝ (riemann x u v v) u

/-- Ricci curvature `Ric(v,w) = tr(u ↦ R(u,v)w) = Σᵢ ⟨R(eᵢ,v)w, eᵢ⟩`, computed in Mathlib's
standard orthonormal basis of `T_xM` (the trace does not depend on the orthonormal basis). -/
def ricci (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) : ℝ :=
  ∑ i, inner ℝ (riemann x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) i) v w)
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) i)

variable (M) in
/-- `Ric ≥ k` (as quadratic forms): `Ric(v,v) ≥ k |v|²` for every `x` and `v ∈ T_xM`. -/
def RicciLowerBound (k : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), k * ‖v‖ ^ 2 ≤ ricci x v v

/-- Brendle–Hirsch–Johne `r`-intermediate curvature (Definition 1.1, eq. (1), p. 1) computed in an
orthonormal basis `e` of `T_xM` whose first `r` vectors span the `r`-plane `W`:
`C_r = Σ_{a=1}^{r} Σ_{b=a+1}^{n} Sect(e_a ∧ e_b)`.  Indices are 0-based here:
`a ∈ {0,…,r-1}`, `b ∈ {a+1,…,n-1}`. -/
def intermediateCurvature (r : ℕ) (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < r),
    ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b), sect x (e a) (e b)

variable (M) in
/-- `C_r ≥ k` (Definition 1.1, p. 1), in the orthonormal-basis formulation:
for every `x ∈ M` and every orthonormal basis `e` of `T_xM`, `C_r(span{e₁,…,e_r}) ≥ k`.
Every `r`-plane `W` arises as `span{e₁,…,e_r}` of some orthonormal basis, and every
orthonormal basis adapted to `W` is allowed, as in Definition 1.1. -/
def IntermediateCurvatureLowerBound (r : ℕ) (k : ℝ) : Prop :=
  ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)),
    k ≤ intermediateCurvature r x e

/-- Riemannian volume density in the chart at `x`: `√det(g_ij(z))`, where
`g_ij(z) = g(∂ᵢ, ∂ⱼ)` and `∂ᵢ = D(φ⁻¹)(z) eᵢ` is the `i`-th coordinate vector field of the chart
`φ = extChartAt x`, at the point `φ⁻¹ z`. -/
def chartVolumeDensity (x : M) (z : 𝔼 n) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin n ↦
    inner ℝ
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm z
        (EuclideanSpace.single i (1 : ℝ)))
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm z
        (EuclideanSpace.single j (1 : ℝ)))))

/-- `μ` is the Riemannian volume measure of `(M, g)`: in every chart `φ = extChartAt x`, for every
Borel set `s` contained in the chart's target, `μ(φ⁻¹(s)) = ∫_s √det(g_ij) dLebesgue`.
(`volume` on `EuclideanSpace ℝ (Fin n)` is the Lebesgue measure, unit cube ↦ 1.)
This characterizes the Borel measure uniquely; the Riemannian volume satisfies it. -/
def IsRiemannianVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ (x : M) (s : Set (𝔼 n)), MeasurableSet s → s ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target →
    μ ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm '' s) =
      ∫⁻ z in s, ENNReal.ofReal (chartVolumeDensity x z)

end Geometry

universe u v

/-- The conclusion of Theorem 1.2 for given constants `ν, C` and manifolds in universe `u`,
with the paper's (open) balls `B_R(p) = {q | d(p,q) < R}`. -/
def VolumeGrowthBound (n m : ℕ) (ν C : ℝ) : Prop :=
  ∀ (M : Type u) [MetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M), IsRiemannianVolume (n := n) μ →
  ∀ (δ σ : ℝ), 0 ≤ δ → 0 < σ →
    RicciLowerBound (n := n) M (-δ ^ 2) →
    IntermediateCurvatureLowerBound (n := n) M (m + 1) (σ ^ 2) →
  ∀ (p : M) (R : ℝ), 0 < R → δ * R ≤ ν →
    μ (Metric.ball p R) ≤ ENNReal.ofReal (C * σ ^ (-((n : ℤ) - (m : ℤ))) * R ^ m)

/-- Same as `VolumeGrowthBound` with closed balls `{q | d(p,q) ≤ R}`. -/
def VolumeGrowthBoundClosed (n m : ℕ) (ν C : ℝ) : Prop :=
  ∀ (M : Type u) [MetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M), IsRiemannianVolume (n := n) μ →
  ∀ (δ σ : ℝ), 0 ≤ δ → 0 < σ →
    RicciLowerBound (n := n) M (-δ ^ 2) →
    IntermediateCurvatureLowerBound (n := n) M (m + 1) (σ ^ 2) →
  ∀ (p : M) (R : ℝ), 0 < R → δ * R ≤ ν →
    μ (Metric.closedBall p R) ≤ ENNReal.ofReal (C * σ ^ (-((n : ℤ) - (m : ℤ))) * R ^ m)

/-- **Theorem 1.2** (open balls, as in the paper). -/
theorem theorem_1_2 (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ VolumeGrowthBound.{u} n m ν C := by
  sorry

/-- **Theorem 1.2**, closed-ball version. -/
theorem theorem_1_2_closedBall (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ VolumeGrowthBoundClosed.{u} n m ν C := by
  sorry

/-- **Theorem 1.2**, universe-uniform: one pair `(ν, C)`, chosen from `n, m` only,
valid simultaneously for manifolds in two arbitrary universes `u` and `v`. -/
theorem theorem_1_2_uniform (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧
      VolumeGrowthBound.{u} n m ν C ∧ VolumeGrowthBound.{v} n m ν C := by
  sorry

end IndependentSpec
