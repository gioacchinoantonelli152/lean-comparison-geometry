module

public import RicciGeometry.Soul.NormalBundle
public import RicciGeometry.Soul.SubmanifoldTangent
public import IntermediateCurvature.Geometry.ChartMetric

/-!
# The normal projection in coordinates

Fix `x₀ : M` and a map `φ : 𝔼 k → M` (a local parametrization of `S`). In the chart at `x₀`:
* `ψ = coordParam (n := n) x₀ φ = extChartAt x₀ ∘ φ`, `J w = coordJac (n := n) x₀ φ w = D ψ(w)`,
  `G(w) = chartMetric (E := 𝔼 n) x₀ (ψ w)`;
* `coordMetricJ` is `ξ ↦ (η ↦ G(ξ, Jη))`, `coordGram` is `ξ ↦ (η ↦ G(Jξ, Jη))`;
* `normalProj (n := n) x₀ φ w = 1 - J (Gram)⁻¹ (coordMetricJ)` is the `G`-orthogonal projection onto the
  `G`-orthogonal complement of `range J(w)`.

Results: `contDiffAt_normalProj` (smoothness in `w`), the projection identities,
`mem_normalBundleSet_iff_normalProj_eq` (`νS` in coordinates: the vector `chartFrame ξ` based at
`φ w` is in `νS` iff `P⊥ ξ = ξ`), and `finrank = n - k` for the normal fibre.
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

section Defs

variable {k : ℕ}

/-- The parametrization `φ` read in the chart at `x₀`. -/
def coordParam (x₀ : M) (φ : (𝔼 k) → M) : (𝔼 k) → (𝔼 n) :=
  fun w ↦ extChartAt 𝓘(ℝ, 𝔼 n) x₀ (φ w)

/-- The Jacobian of the coordinate parametrization. -/
def coordJac (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) : (𝔼 k) →L[ℝ] (𝔼 n) :=
  fderiv ℝ (coordParam (n := n) x₀ φ) w

/-- `ξ ↦ (η ↦ G(ξ, Jη))`, with `G` the chart metric at `ψ w`. -/
def coordMetricJ (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) : (𝔼 n) →L[ℝ] (𝔼 k) →L[ℝ] ℝ :=
  ((chartMetric (E := 𝔼 n) x₀ (coordParam (n := n) x₀ φ w)).flip.comp (coordJac (n := n) x₀ φ w)).flip

/-- The Gram operator `ξ ↦ (η ↦ G(Jξ, Jη))`. -/
def coordGram (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) : (𝔼 k) →L[ℝ] (𝔼 k) →L[ℝ] ℝ :=
  (coordMetricJ (n := n) x₀ φ w).comp (coordJac (n := n) x₀ φ w)

/-- The `G`-orthogonal projection onto the `G`-orthogonal complement of `range J(w)`, in the
coordinates of the chart at `x₀`. -/
def normalProj (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) : (𝔼 n) →L[ℝ] (𝔼 n) :=
  1 - (coordJac (n := n) x₀ φ w).comp (((coordGram (n := n) x₀ φ w).inverse).comp (coordMetricJ (n := n) x₀ φ w))

variable {x₀ : M} {φ : (𝔼 k) → M} {w : 𝔼 k}

theorem coordMetricJ_apply (ξ : 𝔼 n) (η : 𝔼 k) :
    coordMetricJ (n := n) x₀ φ w ξ η = chartMetric (E := 𝔼 n) x₀ (coordParam (n := n) x₀ φ w) ξ (coordJac (n := n) x₀ φ w η) := rfl

theorem coordGram_apply (ξ η : 𝔼 k) :
    coordGram (n := n) x₀ φ w ξ η =
      chartMetric (E := 𝔼 n) x₀ (coordParam (n := n) x₀ φ w) (coordJac (n := n) x₀ φ w ξ) (coordJac (n := n) x₀ φ w η) := rfl

/-- Smoothness of the coordinate parametrization. -/
theorem contDiffAt_coordParam (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) : ContDiffAt ℝ ∞ (coordParam (n := n) x₀ φ) w :=
  ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) hw).comp w hφ).contDiffAt

theorem coordParam_mem_target (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) :
    coordParam (n := n) x₀ φ w ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (by rwa [extChartAt_source])

theorem contDiffAt_coordJac (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) : ContDiffAt ℝ ∞ (coordJac (n := n) x₀ φ) w :=
  (contDiffAt_coordParam hφ hw).fderiv_right (m := ∞) (by simp)

theorem contDiffAt_metric_coord (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) :
    ContDiffAt ℝ ∞ (fun w' ↦ chartMetric (E := 𝔼 n) x₀ (coordParam (n := n) x₀ φ w')) w :=
  (contDiffAt_chartMetric (E := 𝔼 n) (coordParam_mem_target hw)).comp w (contDiffAt_coordParam hφ hw)

theorem contDiffAt_coordMetricJ (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) : ContDiffAt ℝ ∞ (coordMetricJ (n := n) x₀ φ) w := by
  have hG := contDiffAt_metric_coord hφ hw
  have hJ := contDiffAt_coordJac hφ hw
  refine contDiffWithinAt_univ.1 (contDiffWithinAt_clm_apply.2 fun ξ ↦
    contDiffWithinAt_univ.2 (contDiffWithinAt_clm_apply.2 fun η ↦ contDiffWithinAt_univ.2 ?_))
  simp only [coordMetricJ_apply]
  exact ((hG.clm_apply contDiffAt_const).clm_apply (hJ.clm_apply contDiffAt_const))

theorem contDiffAt_coordGram (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) : ContDiffAt ℝ ∞ (coordGram (n := n) x₀ φ) w :=
  (contDiffAt_coordMetricJ hφ hw).clm_comp (contDiffAt_coordJac hφ hw)

/-- The Gram operator of an injective Jacobian is invertible (positive definiteness of the chart
metric and a dimension count). -/
theorem isInvertible_coordGram (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) : (coordGram (n := n) x₀ φ w).IsInvertible := by
  have hpos := fun {u : 𝔼 n} (hu : u ≠ 0) ↦ chartMetric_self_pos (E := 𝔼 n) (coordParam_mem_target hw) hu
  have hinjA : Injective (coordGram (n := n) x₀ φ w : (𝔼 k) →ₗ[ℝ] ((𝔼 k) →L[ℝ] ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    by_contra hne
    have h1 := hpos (u := coordJac (n := n) x₀ φ w ξ) (fun h ↦ hne (hinj (h.trans (map_zero _).symm)))
    have h2 : coordGram (n := n) x₀ φ w ξ ξ = 0 := by
      have : coordGram (n := n) x₀ φ w ξ = 0 := hξ
      rw [this]; rfl
    rw [coordGram_apply] at h2
    linarith
  have hrank : Module.finrank ℝ (𝔼 k) = Module.finrank ℝ ((𝔼 k) →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap :
      ((𝔼 k) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((𝔼 k) →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinjA
  let L : (𝔼 k) ≃ₗ[ℝ] ((𝔼 k) →L[ℝ] ℝ) :=
    LinearEquiv.ofBijective (coordGram (n := n) x₀ φ w : (𝔼 k) →ₗ[ℝ] ((𝔼 k) →L[ℝ] ℝ)) ⟨hinjA, hsurj⟩
  exact ⟨L.toContinuousLinearEquiv, by ext u v; rfl⟩

/-- **Smoothness of the normal projection** in the parameter `w`. -/
theorem contDiffAt_normalProj (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hw : φ w ∈ (chartAt (𝔼 n) x₀).source) (hinj : Injective (coordJac (n := n) x₀ φ w)) :
    ContDiffAt ℝ ∞ (normalProj (n := n) x₀ φ) w := by
  obtain ⟨e, he⟩ := isInvertible_coordGram hw hinj
  have hinv : ContDiffAt ℝ ∞ (fun w' ↦ (coordGram (n := n) x₀ φ w').inverse) w := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (coordGram (n := n) x₀ φ w) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact h1.comp w (contDiffAt_coordGram hφ hw)
  have hJ := contDiffAt_coordJac hφ hw
  have hL := contDiffAt_coordMetricJ hφ hw
  exact contDiffAt_const.sub (hJ.clm_comp (hinv.clm_comp hL))

/-- `Gram⁻¹ ∘ Gram = 1` and `Gram ∘ Gram⁻¹ = 1` for an injective Jacobian. -/
theorem coordGram_inverse (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) :
    (∀ η : 𝔼 k, (coordGram (n := n) x₀ φ w).inverse (coordGram (n := n) x₀ φ w η) = η) ∧
      ∀ f : (𝔼 k) →L[ℝ] ℝ,
        coordGram (n := n) x₀ φ w ((coordGram (n := n) x₀ φ w).inverse f) = f := by
  obtain ⟨e, he⟩ := isInvertible_coordGram hw hinj
  have hinv : (coordGram (n := n) x₀ φ w).inverse = (e.symm : _ →L[ℝ] _) := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  have hc : ∀ x, coordGram (n := n) x₀ φ w x = e x := fun x ↦
    (congrArg (fun L : (𝔼 k) →L[ℝ] ((𝔼 k) →L[ℝ] ℝ) ↦ L x) he).symm
  rw [hinv]
  refine ⟨fun η ↦ ?_, fun f ↦ ?_⟩
  · rw [hc]; exact e.symm_apply_apply η
  · rw [ContinuousLinearEquiv.coe_coe, hc]; exact e.apply_symm_apply f

/-- The projection kills `range J`. -/
theorem normalProj_coordJac (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) (η : 𝔼 k) :
    normalProj (n := n) x₀ φ w (coordJac (n := n) x₀ φ w η) = 0 := by
  have h1 : coordMetricJ (n := n) x₀ φ w (coordJac (n := n) x₀ φ w η) =
      coordGram (n := n) x₀ φ w η := rfl
  simp [normalProj, h1, (coordGram_inverse hw hinj).1 η]

/-- `ξ - P ξ ∈ range J`. -/
theorem sub_normalProj_mem_range (ξ : 𝔼 n) :
    ξ - normalProj (n := n) x₀ φ w ξ ∈ Set.range (coordJac (n := n) x₀ φ w) :=
  ⟨(coordGram (n := n) x₀ φ w).inverse (coordMetricJ (n := n) x₀ φ w ξ), by
    simp [normalProj]⟩

/-- `G(P ξ, Jη) = 0`: the image of `P` is `G`-orthogonal to `range J`. -/
theorem coordMetricJ_normalProj (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) (ξ : 𝔼 n) :
    coordMetricJ (n := n) x₀ φ w (normalProj (n := n) x₀ φ w ξ) = 0 := by
  have h2 := (coordGram_inverse hw hinj).2 (coordMetricJ (n := n) x₀ φ w ξ)
  have h3 : coordGram (n := n) x₀ φ w
      ((coordGram (n := n) x₀ φ w).inverse (coordMetricJ (n := n) x₀ φ w ξ)) =
      coordMetricJ (n := n) x₀ φ w
        (coordJac (n := n) x₀ φ w ((coordGram (n := n) x₀ φ w).inverse
          (coordMetricJ (n := n) x₀ φ w ξ))) := rfl
  rw [h2] at h3
  simp [normalProj, ← h3]

/-- The fixed points of the projection are the `G`-orthogonal complement of `range J`. -/
theorem normalProj_eq_self_iff (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) (ξ : 𝔼 n) :
    normalProj (n := n) x₀ φ w ξ = ξ ↔ coordMetricJ (n := n) x₀ φ w ξ = 0 := by
  constructor
  · intro h
    have h0 : coordJac (n := n) x₀ φ w ((coordGram (n := n) x₀ φ w).inverse
        (coordMetricJ (n := n) x₀ φ w ξ)) = 0 := by
      have : normalProj (n := n) x₀ φ w ξ = ξ - coordJac (n := n) x₀ φ w
          ((coordGram (n := n) x₀ φ w).inverse (coordMetricJ (n := n) x₀ φ w ξ)) := by
        simp [normalProj]
      rw [this] at h
      exact (sub_eq_self.1 h)
    have h1 := hinj (h0.trans (map_zero _).symm)
    have h2 := (coordGram_inverse hw hinj).2 (coordMetricJ (n := n) x₀ φ w ξ)
    rw [h1, map_zero] at h2
    exact h2.symm
  · intro h
    simp [normalProj, h]

/-- The `G`-orthogonal complement of `range J(w)` in coordinates, as a submodule. -/
def normalSpaceCoord (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) : Submodule ℝ (𝔼 n) :=
  LinearMap.ker ((1 - normalProj (n := n) x₀ φ w : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n))

theorem mem_normalSpaceCoord_iff (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) (ξ : 𝔼 n) :
    ξ ∈ normalSpaceCoord (n := n) x₀ φ w ↔ coordMetricJ (n := n) x₀ φ w ξ = 0 := by
  rw [← normalProj_eq_self_iff hw hinj, normalSpaceCoord, LinearMap.mem_ker]
  simp only [ContinuousLinearMap.coe_coe]
  simp
  exact ⟨fun h ↦ (sub_eq_zero.1 h).symm, fun h ↦ sub_eq_zero.2 h.symm⟩

/-- **`finrank ν = n - k`**, in coordinates: `dim (range J)^⊥_G + k = n`. -/
theorem finrank_normalSpaceCoord (hw : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) :
    Module.finrank ℝ (normalSpaceCoord (n := n) x₀ φ w) + k = n := by
  set Q : (𝔼 n) →ₗ[ℝ] (𝔼 n) :=
    ((1 - normalProj (n := n) x₀ φ w : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) with hQ
  have hrange : LinearMap.range Q = LinearMap.range (coordJac (n := n) x₀ φ w : (𝔼 k) →ₗ[ℝ] (𝔼 n)) := by
    ext ξ
    constructor
    · rintro ⟨x, rfl⟩
      exact sub_normalProj_mem_range x
    · rintro ⟨η, rfl⟩
      refine ⟨coordJac (n := n) x₀ φ w η, ?_⟩
      have := normalProj_coordJac hw hinj η
      simp [hQ, this]
  have h1 := LinearMap.finrank_range_add_finrank_ker Q
  rw [hrange, LinearMap.finrank_range_of_inj hinj] at h1
  have h2 : Module.finrank ℝ (𝔼 n) = n := by simp
  have h3 : Module.finrank ℝ (𝔼 k) = k := by simp
  rw [h3, h2] at h1
  exact (add_comm _ _).trans h1

end Defs

end RicciGeometry
