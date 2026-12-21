module

public import RicciGeometry.Topology.CoveringInput
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Reading a map `M → ℝⁿ` in charts

For `u : M → ℝⁿ`, `C^∞` on an open set `U`, and the extended chart `φ` at a point `x₀`:

* `inChart u x₀ = u ∘ φ⁻¹` is `C^∞` on the open set `φ.target ∩ φ⁻¹ ⁻¹' U`;
* `exists_mfderiv_apply_eq` — at `x ∈ φ.source ∩ U`, `mfderiv u x = fderiv (inChart u x₀) (φ x) ∘ A`
  for a linear isomorphism `A`; hence surjectivity of the two derivatives is equivalent.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- The map `u` read in the extended chart at `x₀`. -/
def inChart (u : M → 𝔼 n) (x₀ : M) : (𝔼 n) → 𝔼 n :=
  u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm

/-- The chart domain of `U` at `x₀` (the dimension `n` is explicit). -/
def chartDomain (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M] (U : Set M)
    (x₀ : M) : Set (𝔼 n) :=
  (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ⁻¹' U

theorem isOpen_chartDomain {U : Set M} (hU : IsOpen U) (x₀ : M) :
    IsOpen (chartDomain n U x₀) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU

theorem mem_chartDomain {U : Set M} {x₀ x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source)
    (hxU : x ∈ U) : extChartAt 𝓘(ℝ, 𝔼 n) x₀ x ∈ chartDomain n U x₀ :=
  ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hx, by
    rw [mem_preimage, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hx]; exact hxU⟩

/-- `mfderiv u x`, viewed as a continuous linear map `ℝⁿ →L ℝⁿ`. -/
def mderivE (u : M → 𝔼 n) (x : M) : (𝔼 n) →L[ℝ] 𝔼 n := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x

theorem inChart_apply {u : M → 𝔼 n} {x₀ x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    inChart u x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) = u x := by
  change u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)) = u x
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hx]

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem contDiffOn_inChart {u : M → 𝔼 n} {U : Set M}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) (x₀ : M) :
    ContDiffOn ℝ ∞ (inChart u x₀) (chartDomain n U x₀) := by
  have h := (contMDiffOn_iff.1 hu).2 x₀ (u x₀)
  rw [extChartAt_model_space_eq_id] at h
  simpa [inChart, chartDomain] using h

theorem exists_mfderiv_apply_eq {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {x₀ x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) (hxU : x ∈ U) :
    ∃ A : (𝔼 n) ≃L[ℝ] 𝔼 n, ∀ ξ : 𝔼 n, mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x ξ =
      fderiv ℝ (inChart u x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) (A ξ) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀
  have hdiff : DifferentiableAt ℝ (inChart u x₀) (φ x) :=
    ((contDiffOn_inChart hu x₀).contDiffAt ((isOpen_chartDomain hU x₀).mem_nhds
      (mem_chartDomain hx hxU))).differentiableAt (by simp)
  have hev : u =ᶠ[𝓝 x] inChart u x₀ ∘ φ := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact (inChart_apply hy).symm
  have hφd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ x :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, 𝔼 n)])
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, 𝔼 n)) hx
  refine ⟨e, fun ξ => ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.2 hdiff) hφd,
    mfderiv_eq_fderiv]
  have hξ : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ x ξ = e ξ := by rw [← he]; rfl
  change fderiv ℝ (inChart u x₀) (φ x) (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ x ξ) = _
  rw [hξ]
  rfl

theorem surjective_mfderiv_iff {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {x₀ x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) (hxU : x ∈ U) :
    Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x) ↔
      Surjective (fderiv ℝ (inChart u x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)) := by
  obtain ⟨A, hA⟩ := exists_mfderiv_apply_eq hU hu hx hxU
  constructor
  · intro h y
    obtain ⟨ξ, hξ⟩ := h y
    exact ⟨A ξ, (hA ξ).symm.trans hξ⟩
  · intro h y
    obtain ⟨om, hom⟩ := h y
    refine ⟨A.symm om, (hA _).trans ?_⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hom

/-- The same equivalence for the derivative of `(t, x) ↦ u x - t • v`. -/
theorem surjective_mfderiv_sub_iff {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {x₀ x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) (hxU : x ∈ U) (v : 𝔼 n) :
    Surjective (fun p : ℝ × 𝔼 n => mderivE u x p.2 - p.1 • v) ↔
      Surjective (fun p : ℝ × 𝔼 n =>
        fderiv ℝ (inChart u x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) p.2 - p.1 • v) := by
  obtain ⟨A, hA⟩ := exists_mfderiv_apply_eq hU hu hx hxU
  constructor
  · intro h y
    obtain ⟨⟨τ, ξ⟩, hξ⟩ := h y
    refine ⟨(τ, A ξ), ?_⟩
    change fderiv ℝ (inChart u x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) (A ξ) - τ • v = y
    rw [← hA]
    exact hξ
  · intro h y
    obtain ⟨⟨τ, om⟩, hom⟩ := h y
    refine ⟨(τ, A.symm om), ?_⟩
    change mderivE u x (A.symm om) - τ • v = y
    rw [show mderivE u x (A.symm om) = _ from hA _, ContinuousLinearEquiv.apply_symm_apply]
    exact hom

end RicciGeometry
