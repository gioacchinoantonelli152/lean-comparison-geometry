module

public import RicciGeometry.Covering.UniversalCoverCore
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Universal cover: separation, local sections and lifts inside a ball

For `D : UCData M` (with `M` path connected, locally path connected) let `Z = D.core x₀` be the bundle
core with fibre `π₁(M, x₀)`.  We prove:

* `UCData.core_t2Space`: the total space is Hausdorff if `M` is; it is nonempty.
* `UCData.ucLift c g y`: the point of the fibre over `y` with coordinate `g` in the trivialization
  `localTriv c` (the "constant" local section over `B c`); it is continuous on `B c`, projects to `y`,
  and in another trivialization `c'` at `y ∈ B c ∩ B c'` has coordinate `cocycle c c' y * g`.
* monodromy of a path inside `B c` sends `ucLift c g y` to `ucLift c g z`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle
open scoped unitInterval

namespace RicciGeometry

universe u

namespace UCData

section

variable {M : Type u} [TopologicalSpace M] (D : UCData M) [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (x₀ : M)

/-- The total space of the universal cover bundle of `D` is Hausdorff if `M` is. -/
theorem core_t2Space [T2Space M] : T2Space (D.core x₀).TotalSpace := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hp : x.proj = y.proj
  · let e := (D.core x₀).localTriv (D.core x₀ |>.indexAt x.proj)
    have hx : x ∈ e.source := by
      rw [FiberBundleCore.mem_localTriv_source]; exact (D.core x₀).mem_baseSet_at _
    have hy : y ∈ e.source := by
      rw [FiberBundleCore.mem_localTriv_source, ← hp]
      exact (D.core x₀).mem_baseSet_at _
    have hne : e x ≠ e y := fun h => hxy (e.toPartialEquiv.injOn hx hy h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
      e.continuousOn.isOpen_inter_preimage e.open_source hU,
      e.continuousOn.isOpen_inter_preimage e.open_source hV, ⟨hx, hxU⟩, ⟨hy, hyV⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨-, hz⟩ ⟨-, hz'⟩
    exact Set.disjoint_left.1 hUV hz hz'
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hp
    refine ⟨(D.core x₀).proj ⁻¹' U, (D.core x₀).proj ⁻¹' V, hU.preimage (D.core x₀).continuous_proj,
      hV.preimage (D.core x₀).continuous_proj, hxU, hyV, ?_⟩
    exact hUV.preimage _

/-- The total space of the universal cover bundle is nonempty. -/
theorem core_nonempty : Nonempty (D.core x₀).TotalSpace :=
  ⟨⟨x₀, (1 : UCFibre M x₀)⟩⟩

/-- The point over `y` with coordinate `g` in the trivialization `localTriv c`. -/
def ucLift (c : M) (g : UCFibre M x₀) (y : M) : (D.core x₀).TotalSpace :=
  (D.core x₀).localTriv c |>.toOpenPartialHomeomorph.symm (y, g)

theorem proj_ucLift (c : M) (g : UCFibre M x₀) (y : M) : ((D.ucLift x₀ c g y).proj) = y := rfl

theorem localTriv_ucLift {c : M} (g : UCFibre M x₀) {y : M} (hy : y ∈ D.B c) :
    (D.core x₀).localTriv c (D.ucLift x₀ c g y) = (y, g) := by
  have : (y, g) ∈ ((D.core x₀).localTriv c).target := by
    rw [FiberBundleCore.mem_localTriv_target, ← FiberBundleCore.baseSet_at]; exact hy
  exact ((D.core x₀).localTriv c).toOpenPartialHomeomorph.right_inv this

/-- The constant section `y ↦ ucLift c g y` is continuous on `B c`. -/
theorem continuousOn_ucLift (c : M) (g : UCFibre M x₀) :
    ContinuousOn (D.ucLift x₀ c g) (D.B c) := by
  have h := ((D.core x₀).localTriv c).toOpenPartialHomeomorph.continuousOn_symm
  refine (h.comp (continuousOn_id.prodMk continuousOn_const) ?_)
  intro y hy
  show (y, g) ∈ ((D.core x₀).localTriv c).target
  rw [FiberBundleCore.mem_localTriv_target, ← FiberBundleCore.baseSet_at]; exact hy

/-- Change of trivialization: in `localTriv c'` the point `ucLift c g y` has coordinate
`cocycle c c' y * g`. -/
theorem localTriv_ucLift_of_mem {c c' : M} (g : UCFibre M x₀) {y : M} (hy : y ∈ D.B c)
    (hy' : y ∈ D.B c') :
    (D.core x₀).localTriv c' (D.ucLift x₀ c g y) = (y, D.cocycle x₀ c c' y * g) := by
  rw [FiberBundleCore.localTriv_apply]
  show (⟨y, (D.core x₀).coordChange y c' y ((D.core x₀).coordChange c y y g)⟩ :
    M × UCFibre M x₀) = _
  rw [(D.core x₀).coordChange_comp c y c' y ⟨⟨hy, D.mem y⟩, hy'⟩]
  rfl

/-- Lift of a path inside `B c` with constant coordinate `g` in `localTriv c`. -/
theorem continuous_ucLift_comp {c : M} (g : UCFibre M x₀) {a b : M} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ D.B c) : Continuous fun t => D.ucLift x₀ c g (γ t) :=
  (D.continuousOn_ucLift x₀ c g).comp_continuous γ.continuous hγ

/-- Monodromy of a path inside `B c` (for the covering `core.proj`): it carries `ucLift c g a` to
`ucLift c g b`. -/
theorem monodromy_ucLift {c : M} (g : UCFibre M x₀) {a b : M} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ D.B c) :
    (D.core_isCoveringMap x₀).monodromy (Path.Homotopic.Quotient.mk γ) ⟨D.ucLift x₀ c g a, rfl⟩ =
      ⟨D.ucLift x₀ c g b, rfl⟩ := by
  refine Subtype.ext (((D.core_isCoveringMap x₀).monodromy_eq_apply_one
    (e := ⟨D.ucLift x₀ c g a, rfl⟩)
    (Γ := ⟨fun t => D.ucLift x₀ c g (γ t), D.continuous_ucLift_comp x₀ g γ hγ⟩) ?_
    (by show D.ucLift x₀ c g (γ 0) = _; rw [γ.source])).trans ?_)
  · funext t; exact (D.proj_ucLift x₀ c g (γ t))
  · show D.ucLift x₀ c g (γ 1) = _
    rw [γ.target]

end

end UCData

end RicciGeometry
