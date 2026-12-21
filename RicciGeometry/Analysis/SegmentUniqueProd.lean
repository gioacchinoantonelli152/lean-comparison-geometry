module

public import RicciGeometry.Analysis.SegmentUniqueProdBasic

/-!
# Theorem 14.2 (1) in product form, and (7) with the segment `c_{x,y}` of the notes

Lecture notes, Theorem 14.2 (pp. 82–83), for complete connected `M^{m+1}` (`M`
connected, stated explicitly), `μ` the Riemannian volume.

* **`ae_prod_existsUnique_unitSegment`**, Theorem 14.2 (1): for `(μ ⊗ μ)`-almost every `(x, y)` there
  is a unique minimizing segment from `x` to `y` (unit-speed, unique on `[0, d(x, y)]`), so that the
  constant-speed segment `c_{x,y}` of the notes is almost everywhere well defined;
* **`segment_inequality_printed_unique`**, Theorem 14.2 (7) as printed: the hypothesis "`c_{x,y}(t) ∈ W`
  for a.e. `(x, y) ∈ A × B`" refers to the a.e. unique segment. Together with (1) this is the printed
  theorem; it follows from `segment_inequality_printed` (whose hypothesis ranges over all segments).

Method for (1): the set `Q` of pairs `(x, y)` with `y` an interior point of a minimizing segment from
`x` (to a point `z`, `d(y, z) > 0`) is a countable union of compact images (hence measurable); the
segment `x → y` is unique for `(x, y) ∈ Q` (rigidity of shortest paths), and the complement of
`Q ∪ diagonal` has null `x`-slices by `measure_compl_expMap_segInt`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]

variable (M) in
/-- The pairs `(x, y)` such that `y` is an interior point of a minimizing segment from `x`:
`d(x, z) = d(x, y) + d(y, z)` with `d(y, z) > 0` for some `z`. -/
def interiorPairs : Set (M × M) :=
  {w | ∃ z : M, edist w.1 z = edist w.1 w.2 + edist w.2 z ∧ 0 < edist w.2 z}

include m in
/-- `interiorPairs M` is measurable (a countable union of compact sets). -/
theorem measurableSet_interiorPairs [CompleteSpace M] [ConnectedSpace M] :
    MeasurableSet (interiorPairs M) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  have hK : ∀ n : ℕ, IsCompact (closedEBall p (n : ℝ≥0∞)) := fun n ↦
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p (ENNReal.natCast_ne_top n)
  let C : ℕ → ℕ → ℕ → Set (M × M × M) := fun j k R ↦
    {u | u.1 ∈ closedEBall p (j : ℝ≥0∞) ∧ u.2.1 ∈ closedEBall p (j : ℝ≥0∞) ∧
      u.2.2 ∈ closedEBall p (R : ℝ≥0∞) ∧ edist u.1 u.2.2 = edist u.1 u.2.1 + edist u.2.1 u.2.2 ∧
      ((k : ℝ≥0∞))⁻¹ ≤ edist u.2.1 u.2.2}
  have hC : ∀ j k R, IsCompact (C j k R) := fun j k R ↦ by
    refine ((hK j).prod ((hK j).prod (hK R))).of_isClosed_subset ?_
      (fun u hu ↦ ⟨hu.1, hu.2.1, hu.2.2.1⟩)
    have c1 : Continuous fun u : M × M × M ↦ edist u.1 u.2.2 := by fun_prop
    have c2 : Continuous fun u : M × M × M ↦ edist u.1 u.2.1 + edist u.2.1 u.2.2 := by fun_prop
    have c3 : Continuous fun u : M × M × M ↦ edist u.2.1 u.2.2 := by fun_prop
    exact ((isClosed_closedEBall.preimage continuous_fst).inter
      ((isClosed_closedEBall.preimage (continuous_fst.comp continuous_snd)).inter
      ((isClosed_closedEBall.preimage (continuous_snd.comp continuous_snd)).inter
      ((isClosed_eq c1 c2).inter (isClosed_le continuous_const c3)))))
  have hQ : interiorPairs M = ⋃ j : ℕ, ⋃ k : ℕ, ⋃ R : ℕ,
      (fun u : M × M × M ↦ (u.1, u.2.1)) '' C j k R := by
    ext w
    simp only [interiorPairs, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨z, hz, hpos⟩
      obtain ⟨j₁, hj₁⟩ := ENNReal.exists_nat_gt (edist_ne_top_of_connectedSpace p w.1)
      obtain ⟨j₂, hj₂⟩ := ENNReal.exists_nat_gt (edist_ne_top_of_connectedSpace p w.2)
      obtain ⟨R, hR⟩ := ENNReal.exists_nat_gt (edist_ne_top_of_connectedSpace p z)
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      have hmem : ∀ (a : M) (n : ℕ), edist p a ≤ n → a ∈ closedEBall p (n : ℝ≥0∞) :=
        fun a n h ↦ by rw [mem_closedEBall, edist_comm]; exact h
      refine ⟨j₁ + j₂, k, R, (w.1, w.2, z), ⟨?_, ?_, hmem z R hR.le, hz, hk.le⟩, rfl⟩
      · exact hmem _ _ (hj₁.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
      · exact hmem _ _ (hj₂.le.trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))
    · rintro ⟨j, k, R, u, hu, rfl⟩
      refine ⟨u.2.2, hu.2.2.2.1, lt_of_lt_of_le ?_ hu.2.2.2.2⟩
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k)
  rw [hQ]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun R ↦
    ((hC j k R).image (by fun_prop)).isClosed.measurableSet

include m in
/-- **Theorem 14.2 (1)** (lecture notes p. 82), product form (`M` connected): for
`(μ ⊗ μ)`-almost every `(x, y) ∈ M × M` there is a unique minimizing geodesic segment from `x` to
`y` (unit speed; unique on `[0, d(x, y)]`). -/
theorem ae_prod_existsUnique_unitSegment [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) :
    ∀ᵐ z ∂(μ.prod μ), ∃ γ : ℝ → M, IsUnitSegment z.1 z.2 γ ∧
      ∀ γ' : ℝ → M, IsUnitSegment z.1 z.2 γ' → EqOn γ' γ (Icc 0 (edist z.1 z.2).toReal) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hQm := measurableSet_interiorPairs (m := m) (M := M)
  have hTm : MeasurableSet (interiorPairs M ∪ diagonal M) := hQm.union measurableSet_diagonal
  have hnull : (μ.prod μ) (interiorPairs M ∪ diagonal M)ᶜ = 0 := by
    rw [Measure.prod_apply hTm.compl]
    have hz : ∀ x : M, μ (Prod.mk x ⁻¹' (interiorPairs M ∪ diagonal M)ᶜ) = 0 := by
      intro x
      refine measure_mono_null (fun y hy ↦ ?_) (measure_compl_expMap_segInt hμ x)
      rintro ⟨v, hv, rfl⟩
      apply hy
      by_cases hv0 : v = 0
      · subst hv0
        exact Or.inr (expMap_zero (E := 𝔼 (m + 1)) x).symm
      · exact Or.inl (exists_interior_of_mem_segInt (m := m) hv hv0)
    simp only [hz, lintegral_zero]
  have hae : ∀ᵐ z ∂(μ.prod μ), z ∈ interiorPairs M ∪ diagonal M := by
    rw [ae_iff]; exact hnull
  filter_upwards [hae] with z hz
  obtain ⟨γ, hγ⟩ := exists_isUnitSegment (m := m) z.1 z.2
  refine ⟨γ, hγ, fun γ' hγ' ↦ ?_⟩
  rcases hz with ⟨w, hw, hpos⟩ | hd
  · exact unitSegment_unique_of_interior (m := m) hw hpos hγ' hγ
  · have h0 : z.1 = z.2 := hd
    have : (edist z.1 z.2).toReal = 0 := by rw [h0, edist_self]; rfl
    rw [this]
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hγ'.1, hγ.1]

include m in
/-- **Theorem 14.2 (7) as printed** (lecture notes pp. 82–83; `M` connected). As
`segment_inequality_printed`, but the hypothesis "`c_{x,y}(t) ∈ W` for a.e. `(x, y) ∈ A × B`" is
stated for the (a.e. unique, by `ae_prod_existsUnique_unitSegment`) segment `c_{x,y}`: only unit
segments that are unique on `[0, d(x, y)]` are required to stay in `W`. -/
theorem segment_inequality_printed_unique [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE (m + 1) M (m * k)) {f : M → ℝ≥0∞} (hf : Measurable f)
    {A B W : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hAW : A ⊆ W) (hBW : B ⊆ W) {D : ℝ} (hdiam : ediam W ≤ ENNReal.ofReal D)
    (hseg : ∀ᵐ z ∂(μ.prod μ), z ∈ A ×ˢ B → ∀ γ, IsUnitSegment z.1 z.2 γ →
      (∀ γ', IsUnitSegment z.1 z.2 γ' → EqOn γ' γ (Icc 0 (edist z.1 z.2).toReal)) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ (t * (edist z.1 z.2).toReal) ∈ W) :
    ∫⁻ z in A ×ˢ B, segUnitIntegral f z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (segPrintedConst m (k * D ^ 2)) * (μ A + μ B) * ∫⁻ y in W, f y ∂μ := by
  refine segment_inequality_printed hμ hk hRic hf hA hB hW hAW hBW hdiam ?_
  filter_upwards [hseg, ae_prod_existsUnique_unitSegment (m := m) hμ] with z h1 h2 hz γ hγ t ht
  obtain ⟨γ₀, h0, huniq⟩ := h2
  have hmem : t * (edist z.1 z.2).toReal ∈ Icc 0 (edist z.1 z.2).toReal :=
    ⟨mul_nonneg ht.1 ENNReal.toReal_nonneg, mul_le_of_le_one_left ENNReal.toReal_nonneg ht.2⟩
  rw [huniq γ hγ hmem]
  exact h1 hz γ₀ h0 huniq t ht

end RicciGeometry
