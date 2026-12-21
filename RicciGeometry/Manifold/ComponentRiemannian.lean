module

public import RicciGeometry.Manifold.OpenRiemannian
public import RicciGeometry.GromovHausdorff.Pointed
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Connected components of Riemannian manifolds are Riemannian manifolds

Let `M` be a manifold with a Riemannian metric on its tangent bundle and an extended distance
satisfying `IsRiemannianManifold I M` (the distance is the infimum of lengths of `C¹` paths). Let
`U : Opens M` be open and closed (e.g. the connected component `componentOpens H x` of a point).
With the subtype extended distance and the restricted metric of
`RicciGeometry.Manifold.OpenRiemannian`:

* `OpenSubset.enorm_eq`: the extended norm on `T_x U` is the one on `T_{x.1} M`;
* `OpenSubset.riemannianEDist_eq_of_isClosed`: the Riemannian distance of `U` between two of its
  points is the Riemannian distance of `M` (a `C¹` path in `M` starting in the clopen set `U` stays
  in `U`, and lifts to a `C¹` path in `U` with the same length; conversely a `C¹` path in `U`
  composed with the inclusion is a `C¹` path in `M` with the same length);
* `OpenSubset.isRiemannianManifold_of_isClosed`, and the instance
  `IsRiemannianManifold I (componentOpens H x)`;
* `OpenSubset.edist_componentOpens`: distances in the component are distances in `M` (`rfl`);
* `OpenSubset.mem_connectedComponent_of_edist_ne_top`: points at finite distance lie in the same
  connected component;
* `OpenSubset.componentEBallIsometry`: the open ball `B_r(p)` of the component of `p` is isometric
  to the open ball `B_r(p)` of `M` (by the identity on points).
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace Manifold
open scoped Manifold Topology ContDiff ENNReal

namespace RicciGeometry

namespace OpenSubset

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hM : RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The extended norm on `T_x U` is the extended norm on `T_{x.1} M`. -/
theorem enorm_eq {U : Opens M} (x : U) (v : TangentSpace I x) :
    ‖v‖ₑ = ‖(v : TangentSpace I (x : M))‖ₑ :=
  rfl

omit hM in
/-- A map into an open subset is `C^n` iff its composition with the inclusion is. -/
theorem contMDiff_subtypeVal_comp_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} (U : Opens M) (f : N → U) :
    ContMDiff J I n (Subtype.val ∘ f) ↔ ContMDiff J I n f :=
  forall_congr' fun t ↦
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (P := ContDiffWithinAtProp J I n) f univ t

/-- **Riemannian distance of a clopen subset.** If `U` is open and closed, the Riemannian
distance of `U` (with the restricted metric) between two of its points is the Riemannian distance
of `M`. -/
theorem riemannianEDist_eq_of_isClosed (U : Opens M) (hU : IsClosed (U : Set M)) (x y : U) :
    riemannianEDist I x y = riemannianEDist I (x : M) (y : M) := by
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  rw [riemannianEDist_def, riemannianEDist_def]
  apply le_antisymm
  · -- a path in `M` lifts to `U`
    refine le_iInf₂ fun γ hγ ↦ ?_
    have hmem : ∀ t, γ t ∈ (U : Set M) := by
      have hsub : range γ ⊆ (U : Set M) :=
        (isConnected_range γ.continuous).isPreconnected.subset_isClopen ⟨hU, U.isOpen⟩
          ⟨x, ⟨0, γ.source⟩, x.2⟩
      exact fun t ↦ hsub (mem_range_self t)
    let γ' : Path x y :=
      { toFun := fun t ↦ ⟨γ t, hmem t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have hval : (Subtype.val ∘ γ' : unitInterval → M) = γ := rfl
    have hγ' : ContMDiff (𝓡∂ 1) I 1 γ' := by
      rw [← contMDiff_subtypeVal_comp_iff, hval]
      exact hγ
    refine (iInf₂_le γ' hγ').trans_eq (MeasureTheory.lintegral_congr fun t ↦ ?_)
    have hd : mfderiv (𝓡∂ 1) I γ t = mfderiv (𝓡∂ 1) I γ' t := by
      rw [← hval, mfderiv_comp t (mdifferentiable_subtypeVal (γ' t))
        (hγ'.mdifferentiableAt hn), mfderiv_subtypeVal]
      rfl
    rw [hd]
    exact (enorm_eq _ _).symm
  · -- a path in `U` maps to `M`
    refine le_iInf₂ fun γ hγ ↦ ?_
    let γ' : Path (x : M) (y : M) := γ.map continuous_subtype_val
    have hval : (γ' : unitInterval → M) = Subtype.val ∘ γ := rfl
    have hγ' : ContMDiff (𝓡∂ 1) I 1 γ' := by
      rw [hval, contMDiff_subtypeVal_comp_iff]
      exact hγ
    refine (iInf₂_le γ' hγ').trans_eq (MeasureTheory.lintegral_congr fun t ↦ ?_)
    have hd : mfderiv (𝓡∂ 1) I γ' t = mfderiv (𝓡∂ 1) I γ t := by
      rw [hval, mfderiv_comp t (mdifferentiable_subtypeVal (γ t))
        (hγ.mdifferentiableAt hn), mfderiv_subtypeVal]
      rfl
    rw [hd]
    exact (enorm_eq _ _).symm

/-- **A clopen subset of a Riemannian manifold is a Riemannian manifold**, with the subtype
extended distance and the restricted metric. -/
theorem isRiemannianManifold_of_isClosed {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    (U : Opens M) (hU : IsClosed (U : Set M)) : IsRiemannianManifold I U where
  out x y := by
    rw [riemannianEDist_eq_of_isClosed U hU, ← IsRiemannianManifold.out]
    rfl

omit hM in
/-- In a Riemannian manifold, two points at finite distance lie in the same connected component
(a path of finite length joins them). -/
theorem mem_connectedComponent_of_edist_ne_top {M : Type*} [PseudoEMetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {p q : M} (h : edist p q ≠ ⊤) : q ∈ connectedComponent p := by
  rw [IsRiemannianManifold.out (I := I)] at h
  obtain ⟨γ, h0, h1, hγ, -⟩ := exists_lt_of_riemannianEDist_lt (I := I) (lt_top_iff_ne_top.2 h)
  have hconn : IsPreconnected (γ '' Icc 0 1) :=
    isPreconnected_Icc.image γ (hγ.continuousOn)
  have hp : p ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hq : q ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  exact hconn.subset_connectedComponent hp hq

end General

section Component

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [LocallyConnectedSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The connected component of a point of a Riemannian manifold is a Riemannian manifold**
(subtype extended distance, restricted metric). -/
instance instIsRiemannianManifoldComponent [IsRiemannianManifold I M] (x : M) :
    IsRiemannianManifold I (componentOpens H x) :=
  isRiemannianManifold_of_isClosed _ (isClosed_componentOpens H x)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Distances in the component are distances in `M`. -/
theorem edist_componentOpens (x : M) (y z : componentOpens H x) :
    edist y z = edist (y : M) (z : M) := rfl

variable (H I) in
/-- **Balls of the component.** The open ball `B_r(p)` of the connected component of `p` is
isometric, by the identity on points, to the open ball `B_r(p)` of `M`: every point of `B_r(p)`
is at finite distance from `p`, hence in the component of `p`. -/
noncomputable def componentEBallIsometry [IsRiemannianManifold I M] (p : M) (r : ℝ) :
    EBall (⟨p, mem_componentOpens H p⟩ : componentOpens H p) r ≃ᵢ EBall p r where
  toFun z := ⟨(z.1 : M), z.2⟩
  invFun w := ⟨⟨w.1, mem_connectedComponent_of_edist_ne_top (I := I)
    (ne_top_of_lt (Metric.mem_eball'.1 w.2))⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

theorem componentEBallIsometry_apply [IsRiemannianManifold I M] (p : M) (r : ℝ)
    (z : EBall (⟨p, mem_componentOpens H p⟩ : componentOpens H p) r) :
    (componentEBallIsometry H I p r z).1 = (z.1 : componentOpens H p).1 :=
  rfl

end Component

end OpenSubset

end RicciGeometry
