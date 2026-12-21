module

public import RicciGeometry.BV.Lsc
public import IntermediateCurvature.PDE.H10Calculus

/-!
# Bounded overlap for the perimeter measure

Used in the proof of Theorem 15.12 (p. 90) of the lecture notes: if a countable family of open sets
`A_i` covers each point at most `N` times, then `∑_i P(E; A_i) ≤ N · P(E)`.

Proof: for `t > P(E)` take the admissible approximation `u_k` of `χ_E` on `M` with energies `< t`
(`exists_isLipApprox_lt`); its restriction to `A_i` is admissible there, so `P(E; A_i)` is at most the
`liminf` of `∫_{A_i} |∇u_k|`; Fatou's lemma for the counting measure and the pointwise overlap bound
give `∑_i P(E; A_i) ≤ N t`; let `t ↓ P(E)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Lintegral

variable {M : Type u} [MeasurableSpace M] {μ : Measure M} {ι : Type*} [Countable ι]

/-- Bounded overlap for lower integrals: `∑_i ∫⁻_{A_i} h ≤ N ∫⁻ h`. -/
theorem tsum_lintegral_le_of_overlap {A : ι → Set M} (hA : ∀ i, MeasurableSet (A i)) {N : ℝ≥0∞}
    (hN : ∀ x : M, ∑' i, (A i).indicator (1 : M → ℝ≥0∞) x ≤ N) {h : M → ℝ≥0∞}
    (hh : AEMeasurable h μ) :
    ∑' i, ∫⁻ x in A i, h x ∂μ ≤ N * ∫⁻ x, h x ∂μ := by
  have e : ∀ i, ∫⁻ x in A i, h x ∂μ = ∫⁻ x, (A i).indicator h x ∂μ := fun i ↦
    (lintegral_indicator (hA i) _).symm
  simp_rw [e]
  rw [← lintegral_tsum fun i ↦ hh.indicator (hA i), ← lintegral_const_mul'' _ hh]
  refine lintegral_mono fun x ↦ ?_
  have hpt : ∀ i, (A i).indicator h x = h x * (A i).indicator (1 : M → ℝ≥0∞) x := fun i ↦ by
    by_cases hx : x ∈ A i <;> simp [hx]
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_left, mul_comm]
  exact mul_le_mul_left (hN x) _

end Lintegral

section Perimeter

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ι : Type*} [Countable ι]

/-- **O1.** If the open sets `A_i` cover every point at most `N` times (`∑_i χ_{A_i} ≤ N`
pointwise), `N < ∞`, and `E` has finite perimeter, then `∑_i P(E; A_i) ≤ N · P(E)`. -/
theorem tsum_perimeterIn_le {A : ι → Set M} (hA : ∀ i, MeasurableSet (A i)) {N : ℝ≥0∞}
    (hNt : N ≠ ⊤) (hN : ∀ x : M, ∑' i, (A i).indicator (1 : M → ℝ≥0∞) x ≤ N) {E : Set M}
    (hE : perimeter n μ E < ⊤) :
    ∑' i, perimeterIn n μ E (A i) ≤ N * perimeter n μ E := by
  have key : ∀ t, perimeter n μ E < t → ∑' i, perimeterIn n μ E (A i) ≤ N * t := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt (n := n) (f := E.indicator (1 : M → ℝ))
      (A := univ) ht
    set g : ℕ → M → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ with hg
    have hgm : ∀ k, AEMeasurable (g k) μ := fun k ↦
      (aestronglyMeasurable_norm_rgrad (n := n) (u k)).aemeasurable.ennreal_ofReal
    have hres : ∀ i, IsLipApprox μ (E.indicator (1 : M → ℝ)) (A i) u := fun i ↦
      ⟨fun k ↦ (hu.1 k).mono (subset_univ _), fun K hK hKc ↦ hu.2 K (subset_univ _) hKc⟩
    have h1 : ∀ i, perimeterIn n μ E (A i) ≤ liminf (fun k ↦ ∫⁻ x in A i, g k x ∂μ) atTop :=
      fun i ↦ tvOpen_le_of_isLipApprox (hres i)
    let _ : MeasurableSpace ι := ⊤
    have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
    calc ∑' i, perimeterIn n μ E (A i)
        ≤ ∑' i, liminf (fun k ↦ ∫⁻ x in A i, g k x ∂μ) atTop := tsum_le_tsum h1
      _ = ∫⁻ i, liminf (fun k ↦ ∫⁻ x in A i, g k x ∂μ) atTop ∂Measure.count :=
          (lintegral_count' (measurable_from_top)).symm
      _ ≤ liminf (fun k ↦ ∫⁻ i, ∫⁻ x in A i, g k x ∂μ ∂Measure.count) atTop :=
          lintegral_liminf_le (fun k ↦ measurable_from_top)
      _ = liminf (fun k ↦ ∑' i, ∫⁻ x in A i, g k x ∂μ) atTop := by
          congr 1; ext k; exact lintegral_count' (measurable_from_top)
      _ ≤ liminf (fun _ ↦ N * t) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
          refine (tsum_lintegral_le_of_overlap hA hN (hgm k)).trans ?_
          gcongr
          rw [Measure.restrict_univ] at hut
          exact (hut k).le
      _ = N * t := liminf_const _
  have hbot : (𝓝[>] (perimeter n μ E)).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hE⟩
  have ht : Tendsto (fun t : ℝ≥0∞ ↦ N * t) (𝓝[>] (perimeter n μ E))
      (𝓝 (N * perimeter n μ E)) :=
    (ENNReal.Tendsto.const_mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Or.inr hNt))
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht ↦ key t ht)

end Perimeter

end RicciGeometry
