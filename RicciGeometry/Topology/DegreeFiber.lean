module

public import RicciGeometry.Topology.DegreeChart
public import RicciGeometry.Topology.SardCodimOne

/-!
# Regular fibres: finiteness and local constancy of the count

* `exists_injOn_nhds_of_surjective_mfderiv` — near a point where `mfderiv u` is onto, `u` is
  injective, open, and has onto derivative (inverse function theorem in a chart);
* `finite_fiber_and_eventually_ncard_eq` — if `y ∉ u(frontier U)` is a regular value, the fibre
  `{x ∈ U | u x = y}` is finite, and every `y'` close to `y` is a regular value with the same
  number of preimages.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem exists_injOn_nhds_of_surjective_mfderiv {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {x : M} (hxU : x ∈ U)
    (hx : Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x)) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ InjOn u O ∧
      (∀ x' ∈ O, Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x')) ∧
      ∀ O' ⊆ O, IsOpen O' → IsOpen (u '' O') := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  set g := inChart u x
  set D := chartDomain n U x
  have hDo : IsOpen D := isOpen_chartDomain hU x
  have hg : ContDiffOn ℝ ∞ g D := contDiffOn_inChart hu x
  have hφx : φ x ∈ D := mem_chartDomain hxs hxU
  have hsurj : Surjective (fderiv ℝ g (φ x)) := (surjective_mfderiv_iff hU hu hxs hxU).1 hx
  have hbij : Bijective (fderiv ℝ g (φ x)) :=
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let L : (𝔼 n) ≃L[ℝ] 𝔼 n :=
    (LinearEquiv.ofBijective (fderiv ℝ g (φ x) : (𝔼 n) →ₗ[ℝ] 𝔼 n) hbij).toContinuousLinearEquiv
  have hcd : ContDiffAt ℝ ∞ g (φ x) := hg.contDiffAt (hDo.mem_nhds hφx)
  have hL : HasFDerivAt g (L : (𝔼 n) →L[ℝ] 𝔼 n) (φ x) := by
    have := (hcd.differentiableAt (by simp)).hasFDerivAt
    convert this using 1
    ext v
    rfl
  let P := hcd.toOpenPartialHomeomorph g hL (by simp)
  set Ω := P.source ∩ {w ∈ D | Surjective (fderiv ℝ g w)}
  have hΩo : IsOpen Ω :=
    P.open_source.inter (isOpen_setOf_surjective_fderiv hDo (hg.of_le (by exact_mod_cast le_top)))
  set O := φ.source ∩ φ ⁻¹' Ω
  have hOo : IsOpen O :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hΩo
  have hOU : O ⊆ U := by
    intro x' hx'
    have h := hx'.2.2.1.2
    rwa [mem_preimage, φ.left_inv hx'.1] at h
  have hgu : ∀ x' ∈ φ.source, g (φ x') = u x' := fun x' hx' => inChart_apply hx'
  refine ⟨O, hOo, ⟨hxs, hcd.mem_toOpenPartialHomeomorph_source hL _, hφx, hsurj⟩, hOU, ?_, ?_, ?_⟩
  · intro x₁ h₁ x₂ h₂ he
    have h : P (φ x₁) = P (φ x₂) := by
      change g (φ x₁) = g (φ x₂)
      rw [hgu x₁ h₁.1, hgu x₂ h₂.1, he]
    exact φ.injOn h₁.1 h₂.1 (P.injOn h₁.2.1 h₂.2.1 h)
  · intro x' hx'
    exact (surjective_mfderiv_iff hU hu hx'.1 (hOU hx')).2 hx'.2.2.2
  · intro O' hO' hO'o
    have hsub : O' ⊆ φ.source := fun z hz => (hO' hz).1
    have himg : φ '' O' = φ.target ∩ φ.symm ⁻¹' O' := φ.image_eq_target_inter_inv_preimage hsub
    have himgo : IsOpen (φ '' O') := by
      rw [himg]
      exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage
        (isOpen_extChartAt_target x) hO'o
    have hPsub : φ '' O' ⊆ P.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hO' hz).2.1
    have := P.isOpen_image_of_subset_source himgo hPsub
    convert this using 1
    rw [image_image]
    refine image_congr fun z hz => ?_
    exact (hgu z (hsub hz)).symm

omit [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
theorem fiber_eq_closure {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U) {y : 𝔼 n}
    (hy : y ∉ u '' frontier U) :
    {x | x ∈ U ∧ u x = y} = closure U ∩ u ⁻¹' {y} := by
  ext x
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨subset_closure hx, rfl⟩
  · rintro ⟨hx, hxy⟩
    refine ⟨?_, hxy⟩
    by_contra hxU
    exact hy ⟨x, by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩, hxy⟩

theorem finite_fiber_and_eventually_ncard_eq [T2Space M] {u : M → 𝔼 n} {U : Set M}
    (hU : IsOpen U) (hc : IsCompact (closure U)) (hcont : ContinuousOn u (closure U))
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {y : 𝔼 n} (hy : y ∉ u '' frontier U)
    (hr : IsRegularValueOn U u y) :
    {x | x ∈ U ∧ u x = y}.Finite ∧ ∃ ε > 0, ∀ y', dist y' y < ε →
      IsRegularValueOn U u y' ∧ {x | x ∈ U ∧ u x = y'}.ncard = {x | x ∈ U ∧ u x = y}.ncard := by
  classical
  set F := {x | x ∈ U ∧ u x = y}
  have hFeq : F = closure U ∩ u ⁻¹' {y} := fiber_eq_closure hU hy
  have hFc : IsCompact F := by
    rw [hFeq]
    exact hc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  have hloc : ∀ x ∈ F, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ InjOn u O ∧
      (∀ x' ∈ O, Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x')) ∧
      ∀ O' ⊆ O, IsOpen O' → IsOpen (u '' O') := fun x hx =>
    exists_injOn_nhds_of_surjective_mfderiv hU hu hx.1 (hr x hx.1 hx.2)
  choose! O hOo hxO hOU hOinj hOreg hOopen using hloc
  -- finiteness
  have hFfin : F.Finite := by
    obtain ⟨b, hbF, hbfin, hcov⟩ := hFc.elim_finite_subcover_image (b := F) (c := O)
      (fun x hx => hOo x hx) (fun x hx => mem_iUnion₂.2 ⟨x, hx, hxO x hx⟩)
    refine hbfin.subset fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    have := hOinj i (hbF hi) hxi (hxO i (hbF hi)) (hx.2.trans (hbF hi).2.symm)
    rwa [this]
  refine ⟨hFfin, ?_⟩
  obtain ⟨V, hV, hVdisj⟩ := hFfin.t2_separation
  set O' : M → Set M := fun x => O x ∩ V x
  have hO'o : ∀ x ∈ F, IsOpen (O' x) := fun x hx => (hOo x hx).inter (hV x).2
  have hxO' : ∀ x ∈ F, x ∈ O' x := fun x hx => ⟨hxO x hx, (hV x).1⟩
  set K := closure U \ ⋃ x ∈ F, O' x
  have hKc : IsCompact K := hc.diff (isOpen_biUnion hO'o)
  have hKimg : IsCompact (u '' K) := hKc.image_of_continuousOn (hcont.mono sdiff_subset)
  have hyK : y ∉ u '' K := by
    rintro ⟨x, hxK, hxy⟩
    have hxF : x ∈ F := by rw [hFeq]; exact ⟨hxK.1, hxy⟩
    exact hxK.2 (mem_iUnion₂.2 ⟨x, hxF, hxO' x hxF⟩)
  have hN : (u '' K)ᶜ ∩ ⋂ x ∈ F, u '' O' x ∈ 𝓝 y := by
    refine inter_mem (hKimg.isClosed.isOpen_compl.mem_nhds hyK) ?_
    exact (biInter_mem hFfin).2 fun x hx =>
      (hOopen x hx (O' x) inter_subset_left (hO'o x hx)).mem_nhds ⟨x, hxO' x hx, hx.2⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε, hε, fun y' hy' => ?_⟩
  have hy'N := hεN (Metric.mem_ball.2 hy')
  have hloc' : ∀ x' ∈ U, u x' = y' → ∃ x ∈ F, x' ∈ O' x := by
    intro x' hx'U hx'
    by_contra hno
    push Not at hno
    refine hy'N.1 ⟨x', ⟨subset_closure hx'U, fun h => ?_⟩, hx'⟩
    obtain ⟨x, hx, hx'x⟩ := mem_iUnion₂.1 h
    exact hno x hx hx'x
  refine ⟨fun x' hx'U hx' => ?_, ?_⟩
  · obtain ⟨x, hx, hx'x⟩ := hloc' x' hx'U hx'
    exact hOreg x hx x' hx'x.1
  · have hpick : ∀ x ∈ F, ∃ x', x' ∈ O' x ∧ u x' = y' := fun x hx => by
      obtain ⟨x', hx', he⟩ := (mem_iInter₂.1 hy'N.2) x hx
      exact ⟨x', hx', he⟩
    choose! π hπO hπu using hpick
    have himg : {x | x ∈ U ∧ u x = y'} = π '' F := by
      ext x'
      constructor
      · rintro ⟨hx'U, hx'⟩
        obtain ⟨x, hx, hx'x⟩ := hloc' x' hx'U hx'
        exact ⟨x, hx, hOinj x hx (hπO x hx).1 hx'x.1 ((hπu x hx).trans hx'.symm)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hOU x hx (hπO x hx).1, hπu x hx⟩
    rw [himg]
    refine InjOn.ncard_image fun x₁ h₁ x₂ h₂ he => ?_
    by_contra hne
    exact Set.disjoint_left.1 (hVdisj h₁ h₂ hne) (hπO x₁ h₁).2 (he ▸ (hπO x₂ h₂).2)

end RicciGeometry
