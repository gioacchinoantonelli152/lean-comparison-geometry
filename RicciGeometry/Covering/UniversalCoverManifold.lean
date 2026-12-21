module

public import RicciGeometry.Covering.UniversalCoverManifoldAux
public import RicciGeometry.Covering.UniversalCoverSimplyConnected
public import Mathlib.Topology.Covering.Basic

/-!
# Universal cover: the smooth structure of the universal cover

Let `M` be a connected manifold modelled on `𝔼 n` (so path connected and locally path connected) and
`x₀ : M`.  `UCover n M x₀` is the total space of `chartCoverCore (𝔼 n) M x₀`, with projection
`UCover.pr`.  The projection is a covering map, hence a local homeomorphism, and we give `UCover` the
charted-space structure pulled back along `pr` (`IsLocalHomeomorph.pullChartedSpace`): the chart at `z`
is `p ↦ chartAt (pr z) (pr p)` on the sheet through `z`.  We prove

* `IsManifold 𝓘(ℝ, 𝔼 n) k (UCover n M x₀)` whenever `M` is a `C^k` manifold (transition maps are those
  of `M`);
* `IsLocalDiffeomorph 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ pr`;
* `mfderiv pr z = id` in these charts (`mfderiv_pr`), so `mfderiv pr z` is invertible.

Also recorded: `UCover` is Hausdorff, simply connected, nonempty, and `pr` is a covering map.
**Instances.**  `UCover` is a *def* (not an `abbrev`); its `TopologicalSpace`, `ChartedSpace` and
`IsManifold` structures are global instances, so downstream code can use `UCover n M x₀`
as an ordinary manifold.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle Manifold
open scoped ContDiff

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Def

variable (n : ℕ) (M : Type u) [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (𝔼 n) M]
  (x₀ : M)

/-- The fibre bundle core of the universal cover of a connected `𝔼 n`-manifold (fibre `π₁(M, x₀)`). -/
def ucCore : FiberBundleCore M M (UCFibre M x₀) :=
  haveI := locallyPathConnectedSpace_of_euclidean (n := n) M
  haveI := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  chartCoverCore (𝔼 n) M x₀

/-- The universal cover of a connected manifold modelled on `𝔼 n`: the total space of `ucCore`. -/
def UCover : Type u := (ucCore n M x₀).TotalSpace

namespace UCover

instance : TopologicalSpace (UCover n M x₀) :=
  inferInstanceAs (TopologicalSpace (ucCore n M x₀).TotalSpace)

/-- The covering projection `UCover n M x₀ → M`. -/
def pr : UCover n M x₀ → M := (ucCore n M x₀).proj

/-- `pr` is a covering map. -/
theorem isCoveringMap_pr : IsCoveringMap (pr n M x₀) :=
  chartCoverCore_isCoveringMap (n := n) M x₀

theorem isLocalHomeomorph_pr : IsLocalHomeomorph (pr n M x₀) :=
  (isCoveringMap_pr n M x₀).isLocalHomeomorph

theorem continuous_pr : Continuous (pr n M x₀) := (isLocalHomeomorph_pr n M x₀).continuous

/-- The universal cover is simply connected. -/
instance simplyConnectedSpace : SimplyConnectedSpace (UCover n M x₀) :=
  chartCoverCore_simplyConnectedSpace (n := n) M x₀

instance nonempty : Nonempty (UCover n M x₀) :=
  ⟨(⟨x₀, (1 : UCFibre M x₀)⟩ : (ucCore n M x₀).TotalSpace)⟩

/-- The universal cover is Hausdorff when `M` is. -/
instance t2Space [T2Space M] : T2Space (UCover n M x₀) :=
  (chartCoverCore_t2_nonempty (n := n) M x₀).1

/-- The charted-space structure of the universal cover, pulled back along `pr`. -/
instance chartedSpace : ChartedSpace (𝔼 n) (UCover n M x₀) :=
  (isLocalHomeomorph_pr n M x₀).pullChartedSpace

/-- The chart of the universal cover at `z`, evaluated at `p`: `chartAt (pr z) (pr p)`. -/
theorem chartAt_apply (z p : UCover n M x₀) :
    chartAt (𝔼 n) z p = chartAt (𝔼 n) (pr n M x₀ z) (pr n M x₀ p) :=
  (isLocalHomeomorph_pr n M x₀).pullChart_apply z p

/-- The sheet of the chart at `z` is mapped by `pr` into the chart domain of `M` at `pr z`. -/
theorem pr_mem_chart_source {z p : UCover n M x₀} (hp : p ∈ (chartAt (𝔼 n) z).source) :
    pr n M x₀ p ∈ (chartAt (𝔼 n) (pr n M x₀ z)).source :=
  ((isLocalHomeomorph_pr n M x₀).mem_pullChart_source.1 hp).2

/-- The universal cover of a `C^k` manifold is a `C^k` manifold (transition maps are those of `M`). -/
instance isManifold {k : ℕ∞ω} [IsManifold 𝓘(ℝ, 𝔼 n) k M] :
    IsManifold 𝓘(ℝ, 𝔼 n) k (UCover n M x₀) :=
  (isLocalHomeomorph_pr n M x₀).pull_isManifold (I := 𝓘(ℝ, 𝔼 n)) (n := k)

/-- In the charts of `UCover` and `M`, the derivative of `pr` at `z` is the identity (under the
definitional identification `TangentSpace 𝓘(ℝ, 𝔼 n) z = 𝔼 n = TangentSpace 𝓘(ℝ, 𝔼 n) (pr z)`). -/
theorem hasMFDerivAt_pr (z : UCover n M x₀) :
    HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr n M x₀) z (ContinuousLinearMap.id ℝ (𝔼 n)) :=
  (isLocalHomeomorph_pr n M x₀).pull_hasMFDerivAt (I := 𝓘(ℝ, 𝔼 n)) z

theorem mfderiv_pr (z : UCover n M x₀) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr n M x₀) z = ContinuousLinearMap.id ℝ (𝔼 n) :=
  (hasMFDerivAt_pr n M x₀ z).mfderiv

@[simp]
theorem mfderiv_pr_apply (z : UCover n M x₀) (v : TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr n M x₀) z v = v := by
  rw [mfderiv_pr]; rfl

theorem isInvertible_mfderiv_pr (z : UCover n M x₀) :
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr n M x₀) z).IsInvertible := by
  rw [mfderiv_pr]
  exact ⟨ContinuousLinearEquiv.refl ℝ (𝔼 n), rfl⟩


/-- `pr` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_pr [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] :
    IsLocalDiffeomorph 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (pr n M x₀) :=
  (isLocalHomeomorph_pr n M x₀).pull_isLocalDiffeomorph (I := 𝓘(ℝ, 𝔼 n)) (n := ∞)

end UCover

end Def

end RicciGeometry
