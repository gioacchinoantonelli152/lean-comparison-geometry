module

public import RicciGeometry.Splitting.CGLevelChartAux
public import RicciGeometry.Splitting.CGLemma52

/-!
# Charts on the level set of a splitting family

For a splitting family `u` on a complete connected manifold
with `Ric ≥ 0`, the level set `N = {u_i = 0 ∀ i}` (subspace topology) carries a topological
`ChartedSpace (𝔼 (n - d))` structure (`cgLevelChartedSpace`): the chart at `y ∈ N` is
`x ↦ Φ_y (proj_{S_y} (e_y⁻¹ x))` for a normal ball `e_y`, with `Φ_y : S_y ≃L 𝔼 (n - d)`.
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

/-- Hessians of the members of a splitting family vanish (`lemma_5_2`). -/
theorem IsSplittingFamily.rhess_eq_zero (hRic : RicciGE n M 0) {d : ℕ} {u : Fin d → M → ℝ}
    (hu : IsSplittingFamily (n := n) u) (i : Fin d) (x : M) : rhess (𝔼 n) (u i) x = 0 := by
  refine (lemma_5_2 hRic (hu.1 i) (hu.2.1 i) (fun x ↦ ?_)).2.1 x
  have h := hu.2.2 i i x
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  exact h

section Chart

variable {d : ℕ} {u : Fin d → M → ℝ}

/-- The level set `N = {u_i = 0 ∀ i}` of a family of functions, with the subspace topology. -/
abbrev CGLevel (u : Fin d → M → ℝ) : Type u := {x : M // ∀ i, u i x = 0}

/-- A continuous linear identification `S_y ≃L 𝔼 (n - d)` (any one: `finrank S_y = n - d`). -/
def cgLevelIso (hu : IsSplittingFamily (n := n) u) (y : M) :
    cgLevelTan (n := n) u y ≃L[ℝ] 𝔼 (n - d) :=
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  (LinearEquiv.ofFinrankEq _ _ (by
    rw [cgLevelTan_finrank hu y, finrank_euclideanSpace_fin])).toContinuousLinearEquiv

/-- Orthogonal projection of `𝔼 n ≅ T_y M` onto `S_y` (for the Riemannian inner product). -/
def cgLevelProj (u : Fin d → M → ℝ) (y : M) : (𝔼 n) → cgLevelTan (n := n) u y :=
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  fun v ↦ Submodule.orthogonalProjectionOnto (cgLevelTan (n := n) u y)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) y)

/-- The inclusion `S_y ⊆ 𝔼 n ≅ T_y M`, precomposed with `Φ⁻¹`. -/
def cgLevelIota (hu : IsSplittingFamily (n := n) u) (y : M) : (𝔼 (n - d)) → (𝔼 n) :=
  fun w ↦ ((cgLevelIso hu y).symm w : TangentSpace 𝓘(ℝ, 𝔼 n) y)

theorem cgLevelProj_continuous (u : Fin d → M → ℝ) (y : M) : Continuous (cgLevelProj (n := n) u y) :=
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  (Submodule.orthogonalProjectionOnto (cgLevelTan (n := n) u y)).continuous

theorem cgLevelProj_of_mem (u : Fin d → M → ℝ) (y : M) (v : 𝔼 n)
    (hv : (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y) :
    cgLevelProj u y v = ⟨v, hv⟩ :=
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := cgLevelTan (n := n) u y) ⟨v, hv⟩

theorem cgLevelIota_continuous (hu : IsSplittingFamily (n := n) u) (y : M) :
    Continuous (cgLevelIota hu y) :=
  (Submodule.subtypeL (cgLevelTan (n := n) u y)).continuous.comp (cgLevelIso hu y).symm.continuous

theorem cgLevelIota_mem (hu : IsSplittingFamily (n := n) u) (y : M) (w : 𝔼 (n - d)) :
    (cgLevelIota hu y w : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y :=
  ((cgLevelIso hu y).symm w).2

/-- `Φ (proj v) = w` when `v = ι w`. -/
theorem cgLevelIso_proj_iota (hu : IsSplittingFamily (n := n) u) (y : M) (w : 𝔼 (n - d)) :
    cgLevelIso hu y (cgLevelProj u y (cgLevelIota hu y w)) = w := by
  rw [cgLevelProj_of_mem u y _ (cgLevelIota_mem hu y w)]
  exact (cgLevelIso hu y).apply_symm_apply w

theorem cgLevelIota_iso_proj (hu : IsSplittingFamily (n := n) u) (y : M) (v : 𝔼 n)
    (hv : (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y) :
    cgLevelIota hu y (cgLevelIso hu y (cgLevelProj u y v)) = v := by
  rw [cgLevelProj_of_mem u y v hv]
  exact congrArg (fun z : cgLevelTan (n := n) u y ↦ (z : TangentSpace 𝓘(ℝ, 𝔼 n) y))
    ((cgLevelIso hu y).symm_apply_apply ⟨v, hv⟩)

/-- The chart of `N` at `y ∈ N` attached to a normal ball `e` at `y`. -/
def cgLevelChart (hRic : RicciGE n M 0) (hu : IsSplittingFamily (n := n) u) {y : M}
    (hy : ∀ i, u i y = 0) {r : ℝ} {e : OpenPartialHomeomorph (𝔼 n) M}
    (he : IsNormalBall (𝔼 n) y r e) : OpenPartialHomeomorph (CGLevel u) (𝔼 (n - d)) :=
  let Φ := cgLevelIso hu y
  let P := cgLevelProj (n := n) u y
  let ι := cgLevelIota hu y
  have hH := hu.rhess_eq_zero hRic
  have hI := cgLevel_inter_target hu.1 hH hy he
  have hmem : ∀ x : CGLevel u, (x : M) ∈ e.target →
      (e.symm x : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y := fun x hx ↦ by
    have : (x : M) ∈ {x : M | ∀ i, u i x = 0} ∩ e.target := ⟨x.2, hx⟩
    rw [hI] at this
    obtain ⟨v, ⟨hv, hv'⟩, hvx⟩ := this
    rw [← hvx, e.left_inv hv']; exact hv
  have hB : ∀ w : 𝔼 (n - d), ι w ∈ e.source →
      e (ι w) ∈ {x : M | ∀ i, u i x = 0} := fun w hw ↦ by
    have : e (ι w) ∈ e '' ({v : 𝔼 n | (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y} ∩
        e.source) := ⟨_, ⟨cgLevelIota_mem hu y w, hw⟩, rfl⟩
    rw [← hI] at this
    exact this.1
  have h1 : ∀ x : CGLevel u, (x : M) ∈ e.target → ι (Φ (P (e.symm x))) = e.symm x :=
    fun x hx ↦ cgLevelIota_iso_proj hu y _ (hmem x hx)
  { toFun := fun x ↦ Φ (P (e.symm x))
    invFun := fun w ↦ if h : e (ι w) ∈ {x : M | ∀ i, u i x = 0} then ⟨_, h⟩ else ⟨y, hy⟩
    source := {x | (x : M) ∈ e.target}
    target := {w | ι w ∈ e.source}
    map_source' := fun x hx ↦ by
      show ι (Φ (P (e.symm x))) ∈ e.source
      rw [h1 x hx]
      exact e.map_target hx
    map_target' := fun w hw ↦ by
      show ((dite _ _ _ : CGLevel u) : M) ∈ e.target
      rw [dif_pos (hB w hw)]
      exact e.map_source hw
    left_inv' := fun x hx ↦ by
      have h2 : e (ι (Φ (P (e.symm x)))) = x := by
        rw [h1 x hx]; exact e.right_inv hx
      have h3 : e (ι (Φ (P (e.symm x)))) ∈ {x : M | ∀ i, u i x = 0} := by
        rw [h2]; exact x.2
      show dite _ _ _ = x
      rw [dif_pos h3]
      exact Subtype.ext h2
    right_inv' := fun w hw ↦ by
      have hw' : ι w ∈ e.source := hw
      have h3 := hB w hw'
      show Φ (P (e.symm (dite _ _ _ : CGLevel u))) = w
      rw [dif_pos h3]
      show Φ (P (e.symm (e (ι w)))) = w
      rw [e.left_inv hw']
      exact cgLevelIso_proj_iota hu y w
    open_source := e.open_target.preimage continuous_subtype_val
    open_target := e.open_source.preimage (cgLevelIota_continuous hu y)
    continuousOn_toFun := by
      refine Φ.continuous.comp_continuousOn ((cgLevelProj_continuous (n := n) u y).comp_continuousOn ?_)
      exact e.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun x hx ↦ hx)
    continuousOn_invFun := by
      refine (Topology.IsInducing.subtypeVal (t := {x : M | ∀ i, u i x = 0})).continuousOn_iff.2 ?_
      refine (e.continuousOn.comp (cgLevelIota_continuous hu y).continuousOn (fun w hw ↦ hw)).congr (fun w hw ↦ ?_)
      show (dite _ _ _ : CGLevel u).1 = _
      rw [dif_pos (hB w hw)]
      rfl }

/-- **Charted space structure on the level set** `N = {u_i = 0 ∀ i}` of a splitting family, with
`k = n - d`: topological charts `N ∩ e_y.target → 𝔼 (n - d)` from normal balls `e_y`. -/
def cgLevelChartedSpace (hRic : RicciGE n M 0) (hu : IsSplittingFamily (n := n) u) :
    ChartedSpace (𝔼 (n - d)) (CGLevel u) :=
  let r : ∀ x : CGLevel u, ℝ := fun x ↦ Classical.choose (exists_isNormalBall (E := 𝔼 n) x.1)
  let e : ∀ x : CGLevel u, OpenPartialHomeomorph (𝔼 n) M := fun x ↦
    Classical.choose (Classical.choose_spec (exists_isNormalBall (E := 𝔼 n) x.1)).2
  have he : ∀ x : CGLevel u, IsNormalBall (𝔼 n) x.1 (r x) (e x) := fun x ↦
    Classical.choose_spec (Classical.choose_spec (exists_isNormalBall (E := 𝔼 n) x.1)).2
  { atlas := range fun x : CGLevel u ↦ cgLevelChart hRic hu x.2 (he x)
    chartAt := fun x ↦ cgLevelChart hRic hu x.2 (he x)
    mem_chart_source := fun x ↦ (he x).mem_target
    chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }

end Chart

end RicciGeometry
