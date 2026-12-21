module

public import RicciGeometry.Covering.UniversalCoverCoreAux
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Basic

/-!
# Universal cover: the fibre bundle core with fibre `π₁`

Let `M` be path connected and locally path connected, `x₀ : M`.  Given a family
of open sets `B c ∋ c` (`UCData`) in which paths with equal endpoints are homotopic and which are
path connected to their centre (for a manifold: `ucBall`, the chart balls), the class of the loop
`p_c · δ_{c,y} · δ_{c',y}⁻¹ · p_{c'}⁻¹` (`p_c` a fixed base path `x₀ ⇝ c`, `δ_{c,y}` a path
`c ⇝ y` inside `B c`) is locally constant in `y`, satisfies the cocycle identity, and defines a
`FiberBundleCore` over `M` with discrete fibre `UCFibre M x₀ = π₁(M, x₀)` and index set `M`.

**Convention.**  Mathlib multiplies `π₁` so that the right factor is traversed first, hence the
coordinate change is *left* multiplication `v ↦ cocycle c c' y * v` (this is the "right multiplication
by the class of the loop" for the usual convention).
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle
open scoped unitInterval

namespace RicciGeometry

universe u

/-- The fibre of the universal-cover bundle: the fundamental group `π₁(M, x₀)` with the discrete
topology. -/
def UCFibre (M : Type u) [TopologicalSpace M] (x₀ : M) : Type u := FundamentalGroup M x₀

section Fibre
variable (M : Type u) [TopologicalSpace M] (x₀ : M)

instance : Group (UCFibre M x₀) := inferInstanceAs (Group (FundamentalGroup M x₀))
instance : TopologicalSpace (UCFibre M x₀) := ⊥
instance : DiscreteTopology (UCFibre M x₀) := ⟨rfl⟩

end Fibre

/-- Data for the cover construction: open sets `B c ∋ c`, path connected to their centre, in which any
two paths with the same endpoints are homotopic in `M`. -/
structure UCData (M : Type u) [TopologicalSpace M] where
  /-- The base set around `c`. -/
  B : M → Set M
  isOpen : ∀ c, IsOpen (B c)
  mem : ∀ c, c ∈ B c
  joined : ∀ c y, y ∈ B c → JoinedIn (B c) c y
  homotopic : ∀ c {a b : M} (γ γ' : Path a b), (∀ t, γ t ∈ B c) → (∀ t, γ' t ∈ B c) →
    γ.Homotopic γ'

namespace UCData

variable {M : Type u} [TopologicalSpace M] (D : UCData M)

theorem trans_mem {S : Set M} {a b c : M} {γ : Path a b} {η : Path b c} (hγ : ∀ t, γ t ∈ S)
    (hη : ∀ t, η t ∈ S) : ∀ t, (γ.trans η) t ∈ S := by
  intro t
  have h : (γ.trans η) t ∈ range (γ.trans η) := ⟨t, rfl⟩
  rw [Path.trans_range] at h
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hγ s
  · exact hs ▸ hη s

section Loops

variable [PathConnectedSpace M] (x₀ : M)

/-- The chosen base path `x₀ ⇝ c`. -/
def basePath (c : M) : Path x₀ c := PathConnectedSpace.somePath x₀ c

/-- The chosen path `c ⇝ y` inside `B c`. -/
def seg (c y : M) (h : y ∈ D.B c) : Path c y := (D.joined c y h).somePath

omit [PathConnectedSpace M] in
theorem seg_mem (c y : M) (h : y ∈ D.B c) (t : I) : D.seg c y h t ∈ D.B c :=
  (D.joined c y h).somePath_mem t

omit [PathConnectedSpace M] in
/-- Any path inside `B c` has the same class as the chosen one. -/
theorem mk_eq_seg (c : M) {y : M} (γ : Path c y) (hγ : ∀ t, γ t ∈ D.B c) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (D.seg c y (by simpa using hγ 1)) :=
  Path.Homotopic.Quotient.eq.2 (D.homotopic c γ _ hγ (D.seg_mem c y _))

/-- The class of the loop `p_c · δ_{c,y} · δ_{c',y}⁻¹ · p_{c'}⁻¹` at `x₀`. -/
def loopClass (c c' y : M) (h : y ∈ D.B c ∧ y ∈ D.B c') : Path.Homotopic.Quotient x₀ x₀ :=
  (Path.Homotopic.Quotient.mk (basePath x₀ c)).trans
    ((Path.Homotopic.Quotient.mk (D.seg c y h.1)).trans
      ((Path.Homotopic.Quotient.mk (D.seg c' y h.2)).symm.trans
        (Path.Homotopic.Quotient.mk (basePath x₀ c')).symm))

open Classical in
/-- The coordinate change element `φ_{c c'}(y) ∈ π₁(M, x₀)` (trivial off `B c ∩ B c'`). -/
def cocycle (c c' y : M) : UCFibre M x₀ :=
  if h : y ∈ D.B c ∧ y ∈ D.B c' then
    (FundamentalGroup.fromPath (D.loopClass x₀ c c' y h) : FundamentalGroup M x₀) else 1

theorem cocycle_of_mem {c c' y : M} (h : y ∈ D.B c ∧ y ∈ D.B c') :
    D.cocycle x₀ c c' y = FundamentalGroup.fromPath (D.loopClass x₀ c c' y h) :=
  by
    classical
    unfold cocycle
    exact dite_eq_iff'.2 ⟨fun _ => rfl, fun h' => absurd h h'⟩

/-- The cocycle is trivial on the diagonal. -/
theorem cocycle_self {c y : M} (h : y ∈ D.B c) : D.cocycle x₀ c c y = 1 := by
  rw [D.cocycle_of_mem x₀ ⟨h, h⟩]
  have : D.loopClass x₀ c c y ⟨h, h⟩ = Path.Homotopic.Quotient.refl x₀ := by
    unfold loopClass
    rw [pathQuotient_trans_symm_cancel, Path.Homotopic.Quotient.trans_symm]
  rw [this]; exact fundamentalGroup_fromPath_refl

/-- The cocycle identity `φ_{c' c''} · φ_{c c'} = φ_{c c''}` on `B c ∩ B c' ∩ B c''`. -/
theorem cocycle_mul_cocycle {c c' c'' y : M} (h : y ∈ D.B c ∩ D.B c' ∩ D.B c'') :
    D.cocycle x₀ c' c'' y * D.cocycle x₀ c c' y = D.cocycle x₀ c c'' y := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [D.cocycle_of_mem x₀ ⟨h2, h3⟩, D.cocycle_of_mem x₀ ⟨h1, h2⟩,
    D.cocycle_of_mem x₀ ⟨h1, h3⟩]
  refine (fundamentalGroup_fromPath_mul _ _).trans (congrArg FundamentalGroup.fromPath ?_)
  unfold loopClass
  simp only [Path.Homotopic.Quotient.trans_assoc, pathQuotient_symm_trans_cancel]

/-- Local constancy: if `y'` is joined to `y` inside `B c ∩ B c'` then the cocycle agrees. -/
theorem cocycle_eq_of_joinedIn {c c' y y' : M} (hy : y ∈ D.B c ∩ D.B c')
    (hj : JoinedIn (D.B c ∩ D.B c') y y') : D.cocycle x₀ c c' y' = D.cocycle x₀ c c' y := by
  have hy' : y' ∈ D.B c ∩ D.B c' := hj.target_mem
  obtain ⟨η, hη⟩ := hj
  rw [D.cocycle_of_mem x₀ hy', D.cocycle_of_mem x₀ hy]
  congr 1
  have hi : Path.Homotopic.Quotient.mk (D.seg c y' hy'.1) =
      (Path.Homotopic.Quotient.mk (D.seg c y hy.1)).trans (Path.Homotopic.Quotient.mk η) := by
    rw [← D.mk_eq_seg c ((D.seg c y hy.1).trans η)
      (trans_mem (D.seg_mem c y _) fun t => (hη t).1), Path.Homotopic.Quotient.mk_trans]
  have hj' : Path.Homotopic.Quotient.mk (D.seg c' y' hy'.2) =
      (Path.Homotopic.Quotient.mk (D.seg c' y hy.2)).trans (Path.Homotopic.Quotient.mk η) := by
    rw [← D.mk_eq_seg c' ((D.seg c' y hy.2).trans η)
      (trans_mem (D.seg_mem c' y _) fun t => (hη t).2), Path.Homotopic.Quotient.mk_trans]
  unfold loopClass
  rw [hi, hj']
  simp only [pathQuotient_symm_trans, Path.Homotopic.Quotient.trans_assoc,
    pathQuotient_trans_symm_cancel]

/-- The cocycle is locally constant on `B c ∩ B c'`. -/
theorem eventually_cocycle_eq [LocallyPathConnectedSpace M] {c c' y : M}
    (hy : y ∈ D.B c ∩ D.B c') :
    ∀ᶠ y' in 𝓝 y, D.cocycle x₀ c c' y' = D.cocycle x₀ c c' y := by
  have hU : IsOpen (D.B c ∩ D.B c') := (D.isOpen c).inter (D.isOpen c')
  filter_upwards [pathComponentIn_mem_nhds (hU.mem_nhds hy)] with y' hy'
  exact D.cocycle_eq_of_joinedIn x₀ hy hy'

/-- The `FiberBundleCore` over `M` with discrete fibre `π₁(M, x₀)` and index set `M`: the base set of
`c` is `B c`, and the coordinate change from `c` to `c'` at `y` is `v ↦ cocycle c c' y * v`. -/
def core [LocallyPathConnectedSpace M] : FiberBundleCore M M (UCFibre M x₀) where
  baseSet := D.B
  isOpen_baseSet := D.isOpen
  indexAt := id
  mem_baseSet_at := D.mem
  coordChange c c' y v := D.cocycle x₀ c c' y * v
  coordChange_self c y hy v := by rw [D.cocycle_self x₀ hy, one_mul]
  continuousOn_coordChange c c' := by
    intro ⟨y, v⟩ hp
    have hyU : y ∈ D.B c ∩ D.B c' := hp.1
    have hconst : Continuous fun p : M × UCFibre M x₀ => D.cocycle x₀ c c' y * p.2 :=
      (continuous_of_discreteTopology (f := fun g : UCFibre M x₀ => D.cocycle x₀ c c' y * g)).comp
        continuous_snd
    refine hconst.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    have hev := D.eventually_cocycle_eq x₀ hyU
    have : ∀ᶠ p in 𝓝 (y, v), D.cocycle x₀ c c' p.1 = D.cocycle x₀ c c' y :=
      (continuous_fst.tendsto (y, v)).eventually hev
    filter_upwards [nhdsWithin_le_nhds this] with p hp using by simp only [hp]
  coordChange_comp c c' c'' y hy v := by
    show D.cocycle x₀ c' c'' y * (D.cocycle x₀ c c' y * v) = D.cocycle x₀ c c'' y * v
    rw [← mul_assoc, D.cocycle_mul_cocycle x₀ hy]

@[simp] theorem core_baseSet [LocallyPathConnectedSpace M] (c : M) : (D.core x₀).baseSet c = D.B c :=
  rfl

@[simp] theorem core_coordChange [LocallyPathConnectedSpace M] (c c' y : M) (v : UCFibre M x₀) :
    (D.core x₀).coordChange c c' y v = D.cocycle x₀ c c' y * v := rfl

/-- The projection of the bundle core is a covering map (fibre discrete). -/
theorem core_isCoveringMap [LocallyPathConnectedSpace M] :
    IsCoveringMap (D.core x₀).proj :=
  FiberBundle.isCoveringMap (F := UCFibre M x₀) (E := (D.core x₀).Fiber)

end Loops

end UCData

section Chart

/-- The `UCData` of a charted space: the balls `ucBall E c`. -/
def UCData.ofChartedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type u)
    [TopologicalSpace M] [ChartedSpace E M] : UCData M where
  B := ucBall E
  isOpen := isOpen_ucBall
  mem := mem_ucBall_self
  joined := ucBall_joinedIn
  homotopic := fun c _ _ γ γ' h h' => ucBall_homotopic c γ γ' h h'

/-- The fibre bundle core with fibre `π₁(M, x₀)` of a (path connected, locally path connected)
charted space, built from the chart balls. -/
def chartCoverCore (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type u)
    [TopologicalSpace M] [ChartedSpace E M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (x₀ : M) : FiberBundleCore M M (UCFibre M x₀) :=
  (UCData.ofChartedSpace E M).core x₀

end Chart

end RicciGeometry
