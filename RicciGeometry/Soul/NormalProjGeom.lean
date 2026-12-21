module

public import RicciGeometry.Soul.NormalProj

/-!
# The normal bundle in coordinates

* `mfderiv_eq_chartFrame_comp_coordJac` -- `Dφ(w) = chartFrame x₀ (φ w) ∘ J(w)`;
* `mem_normalBundleSet_iff_normalProj_eq` -- `νS` in coordinates: for a local parametrization `φ`
  of `S` at `w`, the vector `chartFrame x₀ (φ w) ξ` based at `φ w` lies in `νS` iff
  `P⊥(w) ξ = ξ`;
* `exists_submodule_normalFibre` -- the fibre of `νS` over `x ∈ S` is a linear subspace of
  `T_xM` of dimension `n - k` (stated as `dim + k = n`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable {k : ℕ} {x₀ : M} {φ : (𝔼 k) → M} {w : 𝔼 k}

/-- The chart metric at `ψ w` is the Riemannian inner product at `φ w` of the coordinate frames. -/
theorem chartMetric_coordParam (hx : φ w ∈ (chartAt (𝔼 n) x₀).source) (u v : 𝔼 n) :
    chartMetric (E := 𝔼 n) x₀ (coordParam (n := n) x₀ φ w) u v =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (φ w)) _
        (chartFrame (E := 𝔼 n) x₀ (φ w) u) (chartFrame (E := 𝔼 n) x₀ (φ w) v) := by
  have h : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (coordParam (n := n) x₀ φ w) = φ w :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv (by rwa [extChartAt_source])
  rw [chartMetric_apply, h]

/-- The differential of `φ` in the chart of its base point is the coordinate frame composed with
the Jacobian in the chart at `x₀`. -/
theorem mfderiv_eq_chartFrame_comp_coordJac
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source) :
    (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 k) →L[ℝ] (𝔼 n)) =
      (chartFrame (E := 𝔼 n) x₀ (φ w)).comp (coordJac (n := n) x₀ φ w) := by
  have hψ := contDiffAt_coordParam hφ hx
  have hy := coordParam_mem_target (n := n) hx
  have hg : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm
      (coordParam (n := n) x₀ φ w) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) (coordParam (n := n) x₀ φ) w :=
    (hψ.differentiableAt (by simp)).mdifferentiableAt
  have hψd : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) (coordParam (n := n) x₀ φ) w
      (coordJac (n := n) x₀ φ w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hψ.differentiableAt (by simp)).hasFDerivAt)
  have hc := hg.hasMFDerivAt.comp w hψd
  have hev : φ =ᶠ[𝓝 w] (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ∘ coordParam (n := n) x₀ φ := by
    have hmem : ∀ᶠ y in 𝓝 w, φ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source :=
      hφ.continuousAt.eventually_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds
        (by rwa [extChartAt_source]))
    filter_upwards [hmem] with y hy
    exact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hy).symm
  have hc' := hc.congr_of_eventuallyEq hev
  have hleft : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (coordParam (n := n) x₀ φ w) = φ w :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv (by rwa [extChartAt_source])
  have h1 := mfderiv_extChartAt_symm_eq_chartFrame' (E := 𝔼 n) hy
  rw [hleft] at h1
  exact hc'.mfderiv.trans (by rw [h1]; ext v; rfl)

/-- **`νS` in coordinates.** If `φ` is a local parametrization of `S` and `φ w` lies in the chart
domain at `x₀`, the vector `chartFrame x₀ (φ w) ξ` based at `φ w` lies in `νS` iff
`P⊥(w) ξ = ξ`. -/
theorem mem_normalBundleSet_iff_normalProj_eq {S : Set M} {U : Set M} {W : Set (𝔼 k)}
    (hl : IsLocalParam (n := n) k S U W φ) (hw : w ∈ W)
    (hx : φ w ∈ (chartAt (𝔼 n) x₀).source) (ξ : 𝔼 n) :
    (⟨φ w, (chartFrame (E := 𝔼 n) x₀ (φ w) ξ : TangentSpace 𝓘(ℝ, 𝔼 n) (φ w))⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S ↔
      normalProj (n := n) x₀ φ w ξ = ξ := by
  obtain ⟨hU, hW, hφm, hinjm, himg, -⟩ := id hl
  have hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w := hφm.contMDiffAt (hW.mem_nhds hw)
  have hmf := mfderiv_eq_chartFrame_comp_coordJac (n := n) hφ hx
  have hinjJ : Injective (coordJac (n := n) x₀ φ w) := by
    intro a b hab
    have h0 : Injective (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 k) →L[ℝ] (𝔼 n)) := hinjm w hw
    rw [hmf] at h0
    exact Function.Injective.of_comp (f := chartFrame (E := 𝔼 n) x₀ (φ w)) h0 hab
  have hS : φ w ∈ S := (himg ▸ Set.mem_image_of_mem φ hw : φ w ∈ S ∩ U).1
  rw [normalProj_eq_self_iff hx hinjJ]
  have hrange := submanifoldTangent_eq_range hl hw
  constructor
  · rintro ⟨-, h⟩
    refine ContinuousLinearMap.ext fun η ↦ ?_
    have h1 := h (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w η) (by rw [hrange]; exact ⟨η, rfl⟩)
    have h2 : (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w η : 𝔼 n) =
        chartFrame (E := 𝔼 n) x₀ (φ w) (coordJac (n := n) x₀ φ w η) := by
      rw [hmf]; rfl
    have h3 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (φ w)) _
        (chartFrame (E := 𝔼 n) x₀ (φ w) (coordJac (n := n) x₀ φ w η))
        (chartFrame (E := 𝔼 n) x₀ (φ w) ξ) = 0 := by
      rw [← h2]; exact h1
    rw [← chartMetric_coordParam hx, chartMetric_symm] at h3
    exact h3
  · intro h
    refine ⟨hS, fun v' hv' ↦ ?_⟩
    rw [hrange] at hv'
    obtain ⟨η, rfl⟩ := hv'
    have h2 : (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w η : 𝔼 n) =
        chartFrame (E := 𝔼 n) x₀ (φ w) (coordJac (n := n) x₀ φ w η) := by
      rw [hmf]; rfl
    have h3 : coordMetricJ (n := n) x₀ φ w ξ (η : 𝔼 k) = 0 := by rw [h]; rfl
    have h4 : chartMetric (E := 𝔼 n) x₀ (coordParam (n := n) x₀ φ w) ξ
        (coordJac (n := n) x₀ φ w η) = 0 := h3
    rw [chartMetric_symm, chartMetric_coordParam hx] at h4
    exact (congrArg (fun a : 𝔼 n ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (φ w)) _ a
      (chartFrame (E := 𝔼 n) x₀ (φ w) ξ)) h2).trans h4

/-- **`finrank ν = n - k`** (geometric form). The fibre of `νS` over `p ∈ S` is a linear subspace
`L` of `T_pM` (the `g_p`-orthogonal complement of `T_pS`), and `dim L + k = n`. -/
theorem exists_submodule_normalFibre {S : Set M} (hS : IsEmbeddedSubmanifold (n := n) k S) {p : M}
    (hp : p ∈ S) :
    ∃ L : Submodule ℝ (𝔼 n),
      (L : Set (𝔼 n)) = {v | (⟨p, (v : TangentSpace 𝓘(ℝ, 𝔼 n) p)⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S} ∧
      Module.finrank ℝ L + k = n := by
  obtain ⟨E, hE, hfin⟩ := exists_submodule_submanifoldTangent hS hp
  let E' : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) := E
  let Lt : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) :=
    @Submodule.orthogonal ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ _ E'
  refine ⟨Lt, ?_, ?_⟩
  · ext v
    constructor
    · intro h
      refine ⟨hp, fun u hu ↦ ?_⟩
      exact (@Submodule.mem_orthogonal ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ _ E' v).1 h u (by rw [← hE] at hu; exact hu)
    · rintro ⟨-, h⟩
      exact (@Submodule.mem_orthogonal ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ _ E' v).2 fun u hu ↦ h u (by rw [← hE]; exact hu)
  · have := Submodule.finrank_add_finrank_orthogonal E'
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) = n := by
      change Module.finrank ℝ (𝔼 n) = n
      simp
    rw [h2] at this
    have h3 : Module.finrank ℝ E' = k := hfin
    have h5 : Module.finrank ℝ E'ᗮ + k = n := by omega
    exact h5

end RicciGeometry
