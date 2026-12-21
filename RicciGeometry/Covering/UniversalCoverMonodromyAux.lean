module

public import RicciGeometry.Covering.UniversalCoverLift
public import Mathlib.Topology.Subpath

/-!
# Universal cover: algebra of the monodromy coordinate

For a class `q` of paths `a ⇝ b` with `a ∈ B c`, `b ∈ B c'` we put
`phi c c' q = [p_c · δ_{c,a} · q · δ_{c',b}⁻¹ · p_{c'}⁻¹] ∈ π₁(M, x₀)`; it is the coordinate change
accumulated by transporting a path class from the chart `c` to the chart `c'`.  We prove the three
algebraic identities used to telescope along a subdivision, and the change of centre for `ucLift`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle
open scoped unitInterval

namespace RicciGeometry

universe u

namespace UCData

variable {M : Type u} [TopologicalSpace M] (D : UCData M) [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (x₀ : M)

/-- The element `[p_c · δ_{c,a} · q · δ_{c',b}⁻¹ · p_{c'}⁻¹]` of `π₁(M, x₀)` attached to a class
`q : a ⇝ b` of paths. -/
def phi (c c' : M) {a b : M} (q : Path.Homotopic.Quotient a b) (ha : a ∈ D.B c)
    (hb : b ∈ D.B c') : UCFibre M x₀ :=
  FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (basePath x₀ c)).trans
    ((Path.Homotopic.Quotient.mk (D.seg c a ha)).trans
      (q.trans ((Path.Homotopic.Quotient.mk (D.seg c' b hb)).symm.trans
        (Path.Homotopic.Quotient.mk (basePath x₀ c')).symm))))

/-- Moving the target chart: `φ_{c₁ c₂}(y) · phi c c₁ q = phi c c₂ q`. -/
theorem cocycle_mul_phi {c c₁ c₂ a y : M} (q : Path.Homotopic.Quotient a y) (ha : a ∈ D.B c)
    (h1 : y ∈ D.B c₁) (h2 : y ∈ D.B c₂) :
    D.cocycle x₀ c₁ c₂ y * D.phi x₀ c c₁ q ha h1 = D.phi x₀ c c₂ q ha h2 := by
  rw [D.cocycle_of_mem x₀ ⟨h1, h2⟩]
  unfold phi loopClass
  refine (fundamentalGroup_fromPath_mul _ _).trans (congrArg FundamentalGroup.fromPath ?_)
  simp only [Path.Homotopic.Quotient.trans_assoc, pathQuotient_symm_trans_cancel]

/-- A path inside `B c` between two points of `B c` has the class `δ_{c,b}⁻¹ · δ_{c,y}`. -/
theorem mk_eq_symm_seg_trans (c : M) {b y : M} (hb : b ∈ D.B c) (hy : y ∈ D.B c) (r : Path b y)
    (hr : ∀ t, r t ∈ D.B c) :
    Path.Homotopic.Quotient.mk r = (Path.Homotopic.Quotient.mk (D.seg c b hb)).symm.trans
      (Path.Homotopic.Quotient.mk (D.seg c y hy)) := by
  have h : (Path.Homotopic.Quotient.mk (D.seg c b hb)).trans (Path.Homotopic.Quotient.mk r) =
      Path.Homotopic.Quotient.mk (D.seg c y hy) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact (D.mk_eq_seg c _ (trans_mem (D.seg_mem c b hb) hr)).trans (by congr)
  rw [← h, pathQuotient_symm_trans_cancel]

/-- Extending a class by a path inside the target chart does not change `phi`. -/
theorem phi_trans_mk {c c₁ a b y : M} (q : Path.Homotopic.Quotient a b) (ha : a ∈ D.B c)
    (hb : b ∈ D.B c₁) (hy : y ∈ D.B c₁) (r : Path b y) (hr : ∀ t, r t ∈ D.B c₁) :
    D.phi x₀ c c₁ (q.trans (Path.Homotopic.Quotient.mk r)) ha hy = D.phi x₀ c c₁ q ha hb := by
  unfold phi
  rw [D.mk_eq_symm_seg_trans c₁ hb hy r hr]
  simp only [Path.Homotopic.Quotient.trans_assoc, pathQuotient_trans_symm_cancel]
  rfl

/-- The point with coordinate `g` in `localTriv c` is the point with coordinate `φ_{c c'}(y) g`
in `localTriv c'`. -/
theorem ucLift_eq_of_mem {c c' y : M} (g : UCFibre M x₀) (hy : y ∈ D.B c) (hy' : y ∈ D.B c') :
    D.ucLift x₀ c g y = D.ucLift x₀ c' (D.cocycle x₀ c c' y * g) y := by
  have hs : ∀ z : (D.core x₀).TotalSpace, z.proj = y →
      z ∈ ((D.core x₀).localTriv c').source := fun z hz => by
    rw [FiberBundleCore.mem_localTriv_source, hz]; exact hy'
  refine ((D.core x₀).localTriv c').toPartialEquiv.injOn (hs _ rfl) (hs _ rfl) ?_
  show ((D.core x₀).localTriv c') _ = ((D.core x₀).localTriv c') _
  rw [D.localTriv_ucLift_of_mem x₀ g hy hy', D.localTriv_ucLift x₀ _ hy']

end UCData

end RicciGeometry
