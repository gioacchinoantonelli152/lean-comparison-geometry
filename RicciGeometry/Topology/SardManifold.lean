module

public import RicciGeometry.Topology.DegreeChart
public import RicciGeometry.Topology.SardSucc

/-!
# Sard for `(t, x) ↦ u x - (a + t • v)` on `ℝ × M`

`volume_image_critical_sub_eq_zero`: for `u : M → ℝⁿ` smooth on an open `U` with compact closure,
the image of the critical set of `F(t, x) = u x - (a + t • v)` (points of `ℝ × U` where
`(τ, ξ) ↦ Du(x) ξ - τ v` is not surjective) is Lebesgue-null. Proof: finitely many charts cover
`closure U`; in each chart this is codimension-one Sard (`volume_image_critical_eq_zero_succ`)
transported along a linear isomorphism `ℝ × ℝⁿ ≃ ℝⁿ⁺¹`.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean step: for `g` smooth on an open `W ⊆ ℝⁿ`, the critical values of
`(t, w) ↦ g w - (a + t • v)` on `ℝ × W` form a null set. -/
theorem volume_image_critical_sub_euclid {n : ℕ} {g : (𝔼 n) → 𝔼 n} {W : Set (𝔼 n)}
    (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (a v : 𝔼 n) :
    volume ((fun q : ℝ × 𝔼 n => g q.2 - (a + q.1 • v)) ''
      {q | q.2 ∈ W ∧ ¬ Surjective (fun p : ℝ × 𝔼 n => fderiv ℝ g q.2 p.2 - p.1 • v)}) = 0 := by
  set G : ℝ × (𝔼 n) → 𝔼 n := fun q => g q.2 - (a + q.1 • v)
  have hfin : finrank ℝ (ℝ × 𝔼 n) = finrank ℝ (𝔼 (n + 1)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    ring
  let e : (ℝ × 𝔼 n) ≃L[ℝ] 𝔼 (n + 1) := ContinuousLinearEquiv.ofFinrankEq hfin
  set S : Set (ℝ × 𝔼 n) := univ ×ˢ W
  have hSo : IsOpen S := isOpen_univ.prod hW
  have hGS : ContDiffOn ℝ ∞ G S := by
    refine (hg.comp contDiff_snd.contDiffOn fun q (hq : q ∈ S) => hq.2).sub ?_
    exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).contDiffOn
  have hGd : ∀ q ∈ S, HasFDerivAt G ((fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))
      - (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v) q := by
    intro q hq
    have h1 : HasFDerivAt g (fderiv ℝ g q.2) q.2 :=
      ((hg.contDiffAt (hW.mem_nhds hq.2)).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp q hasFDerivAt_snd
    have h3 : HasFDerivAt (fun q : ℝ × 𝔼 n => a + q.1 • v)
        ((ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v) q :=
      ((ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v).hasFDerivAt.const_add a
    exact h2.sub h3
  set G' : (𝔼 (n + 1)) → 𝔼 n := G ∘ e.symm
  set S' : Set (𝔼 (n + 1)) := e.symm ⁻¹' S
  have hS'o : IsOpen S' := hSo.preimage e.symm.continuous
  have hG' : ContDiffOn ℝ ∞ G' S' := hGS.comp e.symm.contDiff.contDiffOn fun _ h => h
  have hnull := volume_image_critical_eq_zero_succ hS'o hG'
  refine measure_mono_null ?_ hnull
  rintro _ ⟨q, ⟨hqW, hq⟩, rfl⟩
  refine ⟨e q, ⟨by simp [S', S, hqW], ?_⟩, by simp [G', G]⟩
  intro hsurj
  apply hq
  have hqS : q ∈ S := ⟨mem_univ _, hqW⟩
  have hd : HasFDerivAt G' (((fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))
      - (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v).comp
        (e.symm : (𝔼 (n + 1)) →L[ℝ] ℝ × 𝔼 n)) (e q) := by
    have h1 : HasFDerivAt G ((fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))
        - (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v) (e.symm (e q)) := by
      rw [e.symm_apply_apply]
      exact hGd q hqS
    exact h1.comp (e q) e.symm.hasFDerivAt
  rw [hd.fderiv] at hsurj
  intro y
  obtain ⟨w, hw⟩ := hsurj y
  refine ⟨e.symm w, ?_⟩
  simpa using hw

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- **Sard on `ℝ × M`** for `F(t, x) = u x - (a + t • v)`. -/
theorem volume_image_critical_sub_eq_zero {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hc : IsCompact (closure U)) (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) (a v : 𝔼 n) :
    volume ((fun p : ℝ × M => u p.2 - (a + p.1 • v)) ''
      {p | p.2 ∈ U ∧ ¬ Surjective (fun q : ℝ × 𝔼 n =>
        mderivE u p.2 q.2 - q.1 • v)}) = 0 := by
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun x => (extChartAt 𝓘(ℝ, 𝔼 n) x).source)
    (fun x => isOpen_extChartAt_source x)
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  refine measure_mono_null (t := ⋃ x₀ ∈ s,
    (fun q : ℝ × 𝔼 n => inChart u x₀ q.2 - (a + q.1 • v)) ''
      {q | q.2 ∈ chartDomain n U x₀ ∧ ¬ Surjective (fun p : ℝ × 𝔼 n =>
        fderiv ℝ (inChart u x₀) q.2 p.2 - p.1 • v)}) ?_ ?_
  · rintro _ ⟨⟨t, x⟩, ⟨hxU, hcrit⟩, rfl⟩
    obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (hs (subset_closure hxU))
    refine mem_iUnion₂.2 ⟨x₀, hx₀, (t, extChartAt 𝓘(ℝ, 𝔼 n) x₀ x),
      ⟨mem_chartDomain hx hxU, fun h => hcrit ((surjective_mfderiv_sub_iff hU hu hx hxU v).2 h)⟩,
      ?_⟩
    show inChart u x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) - (a + t • v) = u x - (a + t • v)
    rw [inChart_apply hx]
  · exact (measure_biUnion_null_iff s.countable_toSet).2 fun x₀ _ =>
      volume_image_critical_sub_euclid (isOpen_chartDomain hU x₀) (contDiffOn_inChart hu x₀) a v

end RicciGeometry
