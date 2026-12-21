module

public import RicciGeometry.BV.Invariance
public import RicciGeometry.BV.Subadditive

/-!
# Measurability of `t ↦ P({f > t}, A)`

For `A` open, `f ∈ L¹_loc` on a connected manifold with Riemannian volume `μ`, the function
`t ↦ P({f > t}, A) = |Dχ_{f>t}|(A)` is Borel measurable (`measurable_perimeterIn_levelSets`).

Proof: for a measurable `f` the set of atoms
`{t | 0 < μ(A ∩ {f = t})}` is countable; off it `χ_{f>t_j} → χ_{f>t}` in `L¹_loc(A)` whenever `t_j → t`, so
property (2) (`tvOpen_le_liminf`) makes `t ↦ P({f > t}, A)` lower semicontinuous at every non-atom, and a
`[0, ∞]`-valued function lower semicontinuous off a countable set is Borel. A general `f ∈ L¹_loc` is replaced by
a measurable representative (`perimeterIn_congr_ae`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A : Set M}

omit [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- The norm of the difference of two indicators `χ_E - χ_F` is at most `1`. -/
theorem enorm_indicator_sub_indicator_le (E F : Set M) (x : M) :
    ‖E.indicator (1 : M → ℝ) x - F.indicator (1 : M → ℝ) x‖ₑ ≤ 1 := by
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;> simp [hE, hF]

omit [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Away from the level set `{f = t}`, `χ_{f > s_j} → χ_{f > t}` as `s_j → t`, in the sense that the
difference of the indicators is eventually zero. -/
theorem eventually_indicator_levelSet_eq {f : M → ℝ} {t : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    {x : M} (hx : f x ≠ t) :
    ∀ᶠ j in atTop, {y | s j < f y}.indicator (1 : M → ℝ) x = {y | t < f y}.indicator (1 : M → ℝ) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hs.eventually (lt_mem_nhds h)] with j hj
    have h1 : x ∉ {y | s j < f y} := fun hh ↦ absurd (lt_trans hj hh) (lt_irrefl _)
    have h2 : x ∉ {y | t < f y} := fun hh ↦ absurd (lt_trans h hh) (lt_irrefl _)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · filter_upwards [hs.eventually (gt_mem_nhds h)] with j hj
    rw [Set.indicator_of_mem (show x ∈ {y | s j < f y} from hj),
      Set.indicator_of_mem (show x ∈ {y | t < f y} from h)]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Lower semicontinuity of the perimeter of level sets at non-atoms.** For a measurable `f`, `t` with
`μ(A ∩ {f = t}) = 0` and `s_j → t`, `P({f > t}, A) ≤ liminf_j P({f > s_j}, A)`. -/
theorem perimeterIn_levelSet_le_liminf (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {f : M → ℝ}
    (hf : Measurable f) {t : ℝ} (ht : (μ.restrict A) {x | f x = t} = 0) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 t)) :
    perimeterIn n μ {x | t < f x} A ≤ liminf (fun j ↦ perimeterIn n μ {x | s j < f x} A) atTop := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hm : ∀ r : ℝ, MeasurableSet {x | r < f x} := fun r ↦ measurableSet_lt measurable_const hf
  have hli : ∀ r : ℝ, LocallyIntegrable ({x | r < f x}.indicator (1 : M → ℝ)) μ := fun r ↦
    (locallyIntegrable_const (1 : ℝ)).indicator (hm r)
  refine tvOpen_le_liminf hA (fun j ↦ hli (s j)) fun K hKA hK ↦ ?_
  have hKm : MeasurableSet K := hK.measurableSet
  have hK0 : (μ.restrict K) {x | f x = t} = 0 :=
    le_antisymm (((Measure.restrict_mono hKA le_rfl : μ.restrict K ≤ μ.restrict A) _).trans ht.le) bot_le
  have hae : ∀ᵐ x ∂μ.restrict K, f x ≠ t := by
    have := (measure_eq_zero_iff_ae_notMem.1 hK0)
    filter_upwards [this] with x hx using hx
  suffices key : Tendsto (fun j ↦ ∫⁻ x in K, ‖{x | s j < f x}.indicator (1 : M → ℝ) x -
      {x | t < f x}.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x in K, (0 : ℝ≥0∞) ∂μ)) by
    simpa using key
  refine tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict K) (bound := fun _ ↦ 1)
    (f := fun _ ↦ 0) (fun j ↦ ?_) (fun j ↦ ?_)
    (by simpa [lintegral_const, Measure.restrict_apply_univ] using hK.measure_lt_top.ne) ?_
  · exact (((measurable_one.indicator (hm (s j))).sub (measurable_one.indicator (hm t))).enorm).aemeasurable
  · exact Eventually.of_forall fun x ↦ enorm_indicator_sub_indicator_le _ _ x
  · filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_indicator_levelSet_eq hs hx] with j hj
    simp [hj]

/-- **Measurability of `t ↦ P({f > t}, A)`, measurable `f`.** -/
theorem measurable_perimeterIn_levelSets_of_measurable (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : Measurable f) :
    Measurable (fun t : ℝ ↦ perimeterIn n μ {x | t < f x} A) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  set P : ℝ → ℝ≥0∞ := fun t ↦ perimeterIn n μ {x | t < f x} A with hP
  set N : Set ℝ := {t | 0 < (μ.restrict A) {x | f x = t}} with hN
  have hNc : N.Countable := Measure.countable_meas_level_set_pos hf
  have hlsc : ∀ t ∉ N, ∀ c : ℝ≥0∞, c < P t → ∀ᶠ s in 𝓝 t, c < P s := by
    intro t htN c hc
    by_contra hev
    have hfreq : ∃ᶠ s in 𝓝 t, s ∈ {s : ℝ | P s ≤ c} :=
      (Filter.not_eventually.1 hev).mono fun s hs ↦ not_lt.1 hs
    obtain ⟨x, hxs, hx⟩ := mem_closure_iff_seq_limit.1 (mem_closure_iff_frequently.2 hfreq)
    have h0 : (μ.restrict A) {x | f x = t} = 0 := by
      simpa [hN] using htN
    have h1 := perimeterIn_levelSet_le_liminf hμ hA hf h0 hx
    have h2 : liminf (fun j ↦ P (x j)) atTop ≤ c :=
      (liminf_le_liminf (Eventually.of_forall hxs)).trans (le_of_eq (liminf_const c))
    exact absurd (hc.trans_le (h1.trans h2)) (lt_irrefl _)
  refine measurable_of_Ioi fun c ↦ ?_
  have hsub : P ⁻¹' Ioi c = interior (P ⁻¹' Ioi c) ∪ (P ⁻¹' Ioi c ∩ N) := by
    refine Subset.antisymm (fun t ht ↦ ?_) (union_subset interior_subset inter_subset_left)
    by_cases htN : t ∈ N
    · exact Or.inr ⟨ht, htN⟩
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hlsc t htN c ht))
  rw [hsub]
  exact isOpen_interior.measurableSet.union (hNc.mono inter_subset_right).measurableSet

/-- **Measurability of the perimeter of the level sets.** For `A` open and `f ∈ L¹_loc`,
`t ↦ P({f > t}, A)` is Borel measurable (supporting for the coarea formula, Theorem 6.10). -/
theorem measurable_perimeterIn_levelSets (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    Measurable (fun t : ℝ ↦ perimeterIn n μ {x | t < f x} A) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  have h1 : ∀ t : ℝ, perimeterIn n μ {x | t < f x} A =
      perimeterIn n μ {x | t < hfm.mk f x} A := fun t ↦ by
    refine perimeterIn_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hfm.ae_eq_mk] with x hx
    simp [hx]
  simp_rw [h1]
  exact measurable_perimeterIn_levelSets_of_measurable hμ hA hfm.measurable_mk

end RicciGeometry
