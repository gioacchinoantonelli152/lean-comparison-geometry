module

public import RicciGeometry.Splitting.CGLevelChart

/-!
# The level set of a splitting family is a smooth manifold (CM-5'a)

The transition maps of the charts of `cgLevelChartedSpace` are `Φ_z ∘ P_z ∘ (e_z⁻¹ ∘ e_y) ∘ ι_y`, where
`e_y`, `e_z` are normal balls (smooth, with smooth inverse), `Φ_z`, `P_z`, `ι_y` linear.  Hence
`cgLevelChartedSpace` makes `CGLevel u` a smooth `(n - d)`-manifold.  The charted space is a `def`, never an
instance; the statement is therefore written with `letI`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

section Smooth

variable {d : ℕ} {u : Fin d → M → ℝ}

theorem cgLevelIsoProj_contDiff (hu : IsSplittingFamily (n := n) u) (y : M) :
    ContDiff ℝ ∞ (fun v : 𝔼 n ↦ cgLevelIso hu y (cgLevelProj (n := n) u y v)) := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  let Pl : (𝔼 n) →ₗ[ℝ] cgLevelTan (n := n) u y :=
    (Submodule.orthogonalProjectionOnto (cgLevelTan (n := n) u y)).toLinearMap
  let L : (𝔼 n) →ₗ[ℝ] 𝔼 (n - d) := (cgLevelIso hu y).toLinearEquiv.toLinearMap.comp Pl
  exact (LinearMap.toContinuousLinearMap L).contDiff

theorem cgLevelIota_contDiff (hu : IsSplittingFamily (n := n) u) (y : M) :
    ContDiff ℝ ∞ (cgLevelIota hu y) := by
  let L : (𝔼 (n - d)) →ₗ[ℝ] (𝔼 n) :=
    (cgLevelTan (n := n) u y).subtype.comp (cgLevelIso hu y).symm.toLinearEquiv.toLinearMap
  exact (LinearMap.toContinuousLinearMap L).contDiff

/-- On the target of the chart, the inverse is `e ∘ ι`. -/
theorem cgLevelChart_symm_val (hRic : RicciGE n M 0) (hu : IsSplittingFamily (n := n) u) {y : M}
    (hy : ∀ i, u i y = 0) {r : ℝ} {e : OpenPartialHomeomorph (𝔼 n) M}
    (he : IsNormalBall (𝔼 n) y r e) (w : 𝔼 (n - d)) (hw : cgLevelIota hu y w ∈ e.source) :
    (((cgLevelChart hRic hu hy he).symm w : CGLevel u) : M) = e (cgLevelIota hu y w) := by
  have hI := cgLevel_inter_target hu.1 (hu.rhess_eq_zero hRic) hy he
  have hB : e (cgLevelIota hu y w) ∈ {x : M | ∀ i, u i x = 0} := by
    have : e (cgLevelIota hu y w) ∈ e '' ({v : 𝔼 n |
        (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y} ∩ e.source) :=
      ⟨_, ⟨cgLevelIota_mem hu y w, hw⟩, rfl⟩
    rw [← hI] at this
    exact this.1
  show ((dite _ _ _ : CGLevel u) : M) = _
  rw [dif_pos hB]

/-- The transition map between two charts of the level set is smooth. -/
theorem cgLevelChart_transition_contDiffOn (hRic : RicciGE n M 0) (hu : IsSplittingFamily (n := n) u)
    {y z : M} (hy : ∀ i, u i y = 0) (hz : ∀ i, u i z = 0) {r s : ℝ}
    {e : OpenPartialHomeomorph (𝔼 n) M} {e' : OpenPartialHomeomorph (𝔼 n) M}
    (he : IsNormalBall (𝔼 n) y r e) (he' : IsNormalBall (𝔼 n) z s e') :
    ContDiffOn ℝ ∞ ((cgLevelChart hRic hu hz he') ∘ (cgLevelChart hRic hu hy he).symm)
      ((cgLevelChart hRic hu hy he).symm ≫ₕ (cgLevelChart hRic hu hz he')).source := by
  set V : Set (𝔼 n) := e.source ∩ e ⁻¹' e'.target with hV
  have hT : ContDiffOn ℝ ∞ (e'.symm ∘ e) V := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact he'.contMDiffOn_symm.comp (he.contMDiffOn.mono inter_subset_left) (fun v hv ↦ hv.2)
  have hF : ContDiffOn ℝ ∞ (fun w : 𝔼 (n - d) ↦
      cgLevelIso hu z (cgLevelProj (n := n) u z ((e'.symm ∘ e) (cgLevelIota hu y w))))
      (cgLevelIota hu y ⁻¹' V) :=
    (cgLevelIsoProj_contDiff hu z).comp_contDiffOn
      (hT.comp (cgLevelIota_contDiff hu y).contDiffOn (fun w hw ↦ hw))
  refine (hF.mono ?_).congr ?_
  · intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    have hw1' : cgLevelIota hu y w ∈ e.source := hw1
    refine ⟨hw1', ?_⟩
    have hw2' : (((cgLevelChart hRic hu hy he).symm w : CGLevel u) : M) ∈ e'.target := hw2
    rwa [cgLevelChart_symm_val hRic hu hy he w hw1'] at hw2'
  · intro w hw
    have hw1' : cgLevelIota hu y w ∈ e.source := hw.1
    show cgLevelIso hu z (cgLevelProj (n := n) u z (e'.symm
      (((cgLevelChart hRic hu hy he).symm w : CGLevel u) : M))) = _
    rw [cgLevelChart_symm_val hRic hu hy he w hw1']
    rfl

/-- **The level set `N = {u_i = 0 ∀ i}` is a smooth `(n - d)`-manifold** for the charted space
structure `cgLevelChartedSpace` (never a global instance). -/
theorem cgLevel_isManifold (hRic : RicciGE n M 0) (hu : IsSplittingFamily (n := n) u) :
    letI := cgLevelChartedSpace hRic hu
    IsManifold 𝓘(ℝ, 𝔼 (n - d)) ∞ (CGLevel u) := by
  letI := cgLevelChartedSpace hRic hu
  refine isManifold_of_contDiffOn 𝓘(ℝ, 𝔼 (n - d)) ∞ (CGLevel u) ?_
  intro c c' hc hc'
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨x', rfl⟩ := hc'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, preimage_id_eq,
    id_eq, range_id, inter_univ]
  exact cgLevelChart_transition_contDiffOn hRic hu x.2 x'.2 _ _

end Smooth

end RicciGeometry
