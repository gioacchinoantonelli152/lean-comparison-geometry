module

public import RicciGeometry.Analysis.AreaFormulaLinear
public import IntermediateCurvature.Foundations.RiemannianVolume
public import IntermediateCurvature.Analysis.Gradient
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Area inequality on Riemannian manifolds

For a map `u : M → ℝⁿ` on a Riemannian `n`-manifold, differentiable on a measurable set
`A`, with `|∇u_i| ≤ L` on `A` for every component,

  `Lⁿ(u(A)) ≤ Lⁿ · Vol(A)`

(the Jacobian `J_u = √det(⟨∇u_i, ∇u_j⟩)` is at most `Lⁿ`, weak Hadamard inequality).

* `abs_det_fderiv_comp_extChartAt_symm_le` — in a preferred chart `φ`,
  `|det D(u ∘ φ⁻¹)(z)| ≤ Lⁿ √det g_ij(z)`;
* `volume_image_le_of_subset_chart` — the area inequality on a chart domain (Mathlib's
  `addHaar_image_le_lintegral_abs_det_fderiv` and the chart characterization of the Riemannian
  volume `IsRiemannianVolume`);
* **`volume_image_le_of_isCompact`** — the area inequality on any measurable `A` contained in a
  compact set (finitely many charts).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The derivative of a component `u_i` is the `i`-th coordinate of the derivative of `u`. -/
theorem mfderiv_component_apply {u : M → 𝔼 n} {q : M}
    (hu : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u q) (i : Fin n) (w : TangentSpace 𝓘(ℝ, 𝔼 n) q) :
    mvfderiv 𝓘(ℝ, 𝔼 n) (fun y ↦ u y i) q w =
      (show 𝔼 n from mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u q w) i := by
  have hπ : (fun y ↦ u y i) = (EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ) ∘ u := rfl
  have h := mfderiv_comp_apply (I' := 𝓘(ℝ, 𝔼 n)) (I'' := 𝓘(ℝ)) q
    (EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ).mdifferentiableAt hu w
  rw [ContinuousLinearMap.mfderiv_eq] at h
  change (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (fun y ↦ u y i) q w : ℝ) = _
  rw [hπ]
  exact h

/-- **Pointwise Jacobian bound in a chart.** If `u` is differentiable at `q = φ⁻¹(z)` and
`|∇u_i(q)| ≤ L` for every `i`, then `|det D(u ∘ φ⁻¹)(z)| ≤ Lⁿ √det g_ij(z)`. -/
theorem abs_det_fderiv_comp_extChartAt_symm_le {x : M} {z : 𝔼 n}
    (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) {u : M → 𝔼 n}
    (hu : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm z))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i, ‖rgrad (E := 𝔼 n) (fun y ↦ u y i) ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm z)‖ ≤ L) :
    |(fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm) z).det| ≤
      L ^ n * √(chartGram x z).det := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x with hφ
  set q := φ.symm z with hq
  have hP : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm z :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt (by simp)
  have happ : ∀ e : 𝔼 n, fderiv ℝ (u ∘ φ.symm) z e =
      (show 𝔼 n from mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u q
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm z e)) := by
    intro e
    have h := mfderiv_comp_apply z hu hP e
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hmat : stdMatrix (fderiv ℝ (u ∘ φ.symm) z) = Matrix.of fun i j ↦
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (rgrad (E := 𝔼 n) (fun y ↦ u y i) q)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm z (EuclideanSpace.single j 1)) := by
    ext i j
    rw [Matrix.of_apply, inner_rgrad, mfderiv_component_apply hu, ← happ]
    simp [stdMatrix, LinearMap.toMatrix_apply]
  have hgram : chartGram x z = Matrix.gram ℝ (fun j ↦ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm z
      (EuclideanSpace.single j 1) : TangentSpace 𝓘(ℝ, 𝔼 n) q)) := rfl
  rw [← det_stdMatrix, hmat, hgram]
  exact abs_det_inner_le (E := TangentSpace 𝓘(ℝ, 𝔼 n) q) finrank_euclideanSpace_fin
    (fun i ↦ rgrad (E := 𝔼 n) (fun y ↦ u y i) q) _ hL0 hL

variable [MeasurableSpace M] [BorelSpace M]

/-- **Area inequality on a chart domain.** If `A` is a measurable subset of the domain of the
preferred chart at `x`, `u` is differentiable at every point of `A` and `|∇u_i| ≤ L` on `A`,
then `Lⁿ(u(A)) ≤ Lⁿ · μ(A)` for the Riemannian volume `μ`. -/
theorem volume_image_le_of_subset_chart {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (x : M)
    {u : M → 𝔼 n} {A : Set M} (hA : MeasurableSet A)
    (hAs : A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source)
    (hu : ∀ q ∈ A, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u q) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ q ∈ A, ∀ i, ‖rgrad (E := 𝔼 n) (fun y ↦ u y i) q‖ ≤ L) :
    volume (u '' A) ≤ ENNReal.ofReal (L ^ n) * μ A := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x with hφ
  set s := φ '' A with hs
  have hsm : MeasurableSet s := measurableSet_extChartAt_image x hA hAs
  have himg : u '' A = (u ∘ φ.symm) '' s := by
    rw [image_comp, hs, φ.symm_image_image_of_subset_source hAs]
  have hmem : ∀ z ∈ s, z ∈ φ.target ∧ φ.symm z ∈ A := by
    rintro z ⟨q, hq, rfl⟩
    exact ⟨φ.map_source (hAs hq), by rw [φ.left_inv (hAs hq)]; exact hq⟩
  have hdiff : ∀ z ∈ s, DifferentiableAt ℝ (u ∘ φ.symm) z := by
    intro z hz
    obtain ⟨hzt, hzA⟩ := hmem z hz
    have hP : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm z :=
      (mdifferentiableWithinAt_extChartAt_symm hzt).mdifferentiableAt (by simp)
    exact mdifferentiableAt_iff_differentiableAt.1 ((hu _ hzA).comp z hP)
  have h1 := addHaar_image_le_lintegral_abs_det_fderiv (μ := (volume : Measure (𝔼 n))) hsm
    (f := u ∘ φ.symm) (f' := fun z ↦ fderiv ℝ (u ∘ φ.symm) z)
    (fun z hz ↦ (hdiff z hz).hasFDerivAt.hasFDerivWithinAt)
  rw [himg]
  refine h1.trans ?_
  calc ∫⁻ z in s, ENNReal.ofReal |(fderiv ℝ (u ∘ φ.symm) z).det|
      ≤ ∫⁻ z in s, ENNReal.ofReal (L ^ n) * ENNReal.ofReal √(chartGram x z).det := by
        refine setLIntegral_mono' hsm fun z hz ↦ ?_
        obtain ⟨hzt, hzA⟩ := hmem z hz
        rw [← ENNReal.ofReal_mul (pow_nonneg hL0 n)]
        exact ENNReal.ofReal_le_ofReal
          (abs_det_fderiv_comp_extChartAt_symm_le hzt (hu _ hzA) hL0 (hL _ hzA))
    _ = ENNReal.ofReal (L ^ n) * ∫⁻ z in s, ENNReal.ofReal √(chartGram x z).det :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (L ^ n) * μ A := by rw [hμ x A hA hAs]

/-- **Area inequality** `Lⁿ(u(A)) ≤ Lⁿ · Vol(A)` for a measurable `A` contained in a compact set,
`u` differentiable on `A` with `|∇u_i| ≤ L` on `A` (finitely many preferred charts). -/
theorem volume_image_le_of_isCompact {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {u : M → 𝔼 n} {A K : Set M} (hA : MeasurableSet A) (hK : IsCompact K) (hAK : A ⊆ K)
    (hu : ∀ q ∈ A, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u q) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ q ∈ A, ∀ i, ‖rgrad (E := 𝔼 n) (fun y ↦ u y i) q‖ ≤ L) :
    volume (u '' A) ≤ ENNReal.ofReal (L ^ n) * μ A := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : M ↦ (extChartAt 𝓘(ℝ, 𝔼 n) x).source)
    (fun x ↦ isOpen_extChartAt_source x)
    (fun q _ ↦ mem_iUnion.2 ⟨q, mem_extChartAt_source q⟩)
  -- enumerate the finitely many chart domains
  set e := t.equivFin with he
  set V : ℕ → Set M := fun k ↦
    if hk : k < t.card then (extChartAt 𝓘(ℝ, 𝔼 n) (e.symm ⟨k, hk⟩ : M)).source else ∅ with hV
  have hVm : ∀ k, MeasurableSet (V k) := by
    intro k
    simp only [hV]
    split_ifs
    · exact (isOpen_extChartAt_source _).measurableSet
    · exact MeasurableSet.empty
  have hcover : A ⊆ ⋃ k, V k := by
    intro q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (ht (hAK hq))
    refine mem_iUnion.2 ⟨e ⟨x, hx⟩, ?_⟩
    simp only [hV, (e ⟨x, hx⟩).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    exact hqx
  have hVsub : ∀ k, A ∩ disjointed V k = ∅ ∨
      ∃ x : M, A ∩ disjointed V k ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source := by
    intro k
    by_cases hk : k < t.card
    · refine Or.inr ⟨(e.symm ⟨k, hk⟩ : M), fun q hq ↦ ?_⟩
      have := disjointed_subset V k hq.2
      simpa [hV, hk] using this
    · refine Or.inl (eq_empty_iff_forall_notMem.2 fun q hq ↦ ?_)
      have := disjointed_subset V k hq.2
      simp [hV, hk] at this
  have hA' : A = ⋃ k, A ∩ disjointed V k := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hcover]
  have hm : ∀ k, MeasurableSet (A ∩ disjointed V k) := fun k ↦
    hA.inter (MeasurableSet.disjointed hVm k)
  have hd : Pairwise (Disjoint on fun k ↦ A ∩ disjointed V k) := fun i j hij ↦
    ((disjoint_disjointed V) hij).mono inter_subset_right inter_subset_right
  calc volume (u '' A) = volume (⋃ k, u '' (A ∩ disjointed V k)) := by
        rw [← image_iUnion, ← hA']
    _ ≤ ∑' k, volume (u '' (A ∩ disjointed V k)) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (L ^ n) * μ (A ∩ disjointed V k) := by
        refine tsum_le_tsum fun k ↦ ?_
        rcases hVsub k with h0 | ⟨x, hx⟩
        · rw [h0, image_empty, measure_empty]
          exact bot_le
        exact volume_image_le_of_subset_chart hμ x (hm k) hx
          (fun q hq ↦ hu q hq.1) hL0 (fun q hq ↦ hL q hq.1)
    _ = ENNReal.ofReal (L ^ n) * μ A := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hd hm, ← hA']

end RicciGeometry
