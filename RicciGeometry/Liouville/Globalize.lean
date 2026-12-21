module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# From local to global invariance of a measure under a flow

Part of the proof of Lemma 17.4. An abstract lemma: let
`Φ : ℝ → X → X` be a flow (`Φ 0 = id`, `Φ h ∘ Φ s = Φ (s + h)`) on a second countable space, the
identity off an open invariant set `O`, continuous on `O` in space and in time. If every point of
`O` has a neighbourhood `W` and an `ε > 0` such that `ν(Φ_h(A)) = ν(A)` for measurable `A ⊆ W` and
`|h| < ε`, then `Φ_t` preserves `ν` for every `t` (`map_eq_of_local_invariance`). The proof shows
that, for each point, the set of good times is clopen in `ℝ`, and then glues along a countable
cover (`Measure.ext_of_iUnion_eq_univ`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Measure
open scoped Topology

namespace RicciGeometry

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {Φ : ℝ → X → X} {O : Set X} {ν : Measure X}

/-- The hypotheses on the flow. -/
structure IsLocalFlowOn (Φ : ℝ → X → X) (O : Set X) : Prop where
  isOpen : IsOpen O
  zero : ∀ z, Φ 0 z = z
  add : ∀ s h z, Φ h (Φ s z) = Φ (s + h) z
  measurable : ∀ s, Measurable (Φ s)
  mapsTo : ∀ s, MapsTo (Φ s) O O
  eq_self : ∀ s, ∀ z ∉ O, Φ s z = z
  continuousOn : ∀ s, ContinuousOn (Φ s) O
  continuous_time : ∀ z ∈ O, Continuous fun s ↦ Φ s z

namespace IsLocalFlowOn

omit [OpensMeasurableSpace X] in
theorem image_eq_preimage (hΦ : IsLocalFlowOn Φ O) (t : ℝ) (A : Set X) :
    Φ t '' A = Φ (-t) ⁻¹' A := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_preimage, hΦ.add, add_neg_cancel, hΦ.zero]; exact hy
  · intro hz
    refine ⟨Φ (-t) z, hz, ?_⟩
    rw [hΦ.add, neg_add_cancel, hΦ.zero]

omit [OpensMeasurableSpace X] in
theorem measurableSet_image (hΦ : IsLocalFlowOn Φ O) (t : ℝ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (Φ t '' A) := by
  rw [hΦ.image_eq_preimage]; exact hΦ.measurable _ hA

/-- Local invariance at a point. -/
def LocInv (ν : Measure X) (Φ : ℝ → X → X) (O : Set X) (t : ℝ) (z₀ : X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ O ∧
    ∀ A ⊆ W, MeasurableSet A → ν (Φ t '' A) = ν A

omit [OpensMeasurableSpace X] in
/-- The step: from good time `s` and a small-time invariance neighbourhood of `Φ_s z₀`. -/
theorem locInv_step (hΦ : IsLocalFlowOn Φ O) {z₀ : X} {s t ε : ℝ} {W₁ : Set X}
    (hs : LocInv ν Φ O s z₀) (hW₁ : IsOpen W₁) (hz₁ : Φ s z₀ ∈ W₁)
    (hinv : ∀ h, |h| < ε → ∀ A ⊆ W₁, MeasurableSet A → ν (Φ h '' A) = ν A)
    (hts : |t - s| < ε) : LocInv ν Φ O t z₀ := by
  obtain ⟨W₀, hW₀, hz₀, hW₀O, hW₀inv⟩ := hs
  refine ⟨W₀ ∩ (O ∩ Φ s ⁻¹' W₁),
    hW₀.inter ((hΦ.continuousOn s).isOpen_inter_preimage hΦ.isOpen hW₁),
    ⟨hz₀, hW₀O hz₀, hz₁⟩, fun z hz ↦ hW₀O hz.1, fun A hA hAm ↦ ?_⟩
  have himg : Φ t '' A = Φ (t - s) '' (Φ s '' A) := by
    rw [image_image]
    refine image_congr fun z _ ↦ ?_
    rw [hΦ.add]; congr 1; ring
  have hsub : Φ s '' A ⊆ W₁ := by
    rintro _ ⟨z, hz, rfl⟩; exact (hA hz).2.2
  rw [himg, hinv _ hts _ hsub (hΦ.measurableSet_image s hAm),
    hW₀inv A (fun z hz ↦ (hA hz).1) hAm]

/-- The local hypothesis. -/
def SmallTimeInv (ν : Measure X) (Φ : ℝ → X → X) (O : Set X) : Prop :=
  ∀ z₀ ∈ O, ∃ W : Set X, IsOpen W ∧ z₀ ∈ W ∧ ∃ ε > (0 : ℝ),
    ∀ h, |h| < ε → ∀ A ⊆ W, MeasurableSet A → ν (Φ h '' A) = ν A

omit [OpensMeasurableSpace X] in
/-- **Every time is good at every point of `O`.** -/
theorem locInv_of_smallTimeInv (hΦ : IsLocalFlowOn Φ O) (hloc : SmallTimeInv ν Φ O) {z₀ : X}
    (hz₀ : z₀ ∈ O) (t : ℝ) : LocInv ν Φ O t z₀ := by
  set G : Set ℝ := {t | LocInv ν Φ O t z₀} with hG
  have h0 : (0 : ℝ) ∈ G := ⟨O, hΦ.isOpen, hz₀, subset_rfl, fun A _ _ ↦ by
    rw [show Φ 0 '' A = A from by simp [hΦ.zero]]⟩
  have hopen : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
    obtain ⟨W₁, hW₁, hz₁, ε, hε, hinv⟩ := hloc _ (hΦ.mapsTo s hz₀)
    filter_upwards [Metric.ball_mem_nhds s hε] with t ht
    exact locInv_step hΦ hs hW₁ hz₁ hinv (by rwa [← Real.dist_eq])
  have hclosed : IsClosed G := by
    refine isClosed_iff_frequently.2 fun t ht ↦ ?_
    obtain ⟨W₁, hW₁, hz₁, ε, hε, hinv⟩ := hloc _ (hΦ.mapsTo t hz₀)
    have hev : ∀ᶠ s in 𝓝 t, Φ s z₀ ∈ W₁ ∧ |t - s| < ε := by
      have h1 : ∀ᶠ s in 𝓝 t, Φ s z₀ ∈ W₁ :=
        (hΦ.continuous_time z₀ hz₀).continuousAt.preimage_mem_nhds (hW₁.mem_nhds hz₁)
      refine h1.and ?_
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      rwa [abs_sub_comm, ← Real.dist_eq]
    obtain ⟨s, ⟨hsW, hst⟩, hsG⟩ := (hev.and_frequently ht).exists
    exact locInv_step hΦ hsG hW₁ hsW hinv hst
  have := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left (Set.nonempty_of_mem h0).ne_empty
  rw [hG] at this
  exact (Set.eq_univ_iff_forall.1 this t)

end IsLocalFlowOn

/-- **Local-to-global invariance**: under the hypotheses above, `Φ_t` preserves `ν`. -/
theorem map_eq_of_local_invariance [SecondCountableTopology X] (hΦ : IsLocalFlowOn Φ O)
    (hloc : IsLocalFlowOn.SmallTimeInv ν Φ O) (t : ℝ) : ν.map (Φ t) = ν := by
  -- `ν (Φ s '' A) = ν A` on a countable open cover of `O`, and trivially off `O`
  have hW : ∀ z : O, ∃ W : Set X, IsOpen W ∧ (z : X) ∈ W ∧ W ⊆ O ∧
      ∀ A ⊆ W, MeasurableSet A → ν (Φ (-t) '' A) = ν A := fun z ↦
    hΦ.locInv_of_smallTimeInv hloc z.2 (-t)
  choose W hWo hzW _ hWinv using hW
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have : Countable T := hTc.to_subtype
  have hcov : (⋃ i : Option T, i.elim Oᶜ fun z ↦ W z) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z ∈ O
    · have : z ∈ ⋃ i ∈ T, W i := by rw [hT]; exact mem_iUnion.2 ⟨⟨z, hz⟩, hzW _⟩
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 this
      exact mem_iUnion.2 ⟨some ⟨i, hi⟩, hzi⟩
    · exact mem_iUnion.2 ⟨none, hz⟩
  refine Measure.ext_of_iUnion_eq_univ hcov fun i ↦ Measure.ext fun B hB ↦ ?_
  rw [restrict_apply hB, restrict_apply hB, map_apply (hΦ.measurable t) (hB.inter ?_)]
  · rw [show Φ t ⁻¹' _ = Φ (-t) '' _ from by rw [hΦ.image_eq_preimage, neg_neg]]
    cases i with
    | none =>
      show ν (Φ (-t) '' (B ∩ Oᶜ)) = ν (B ∩ Oᶜ)
      have : Φ (-t) '' (B ∩ Oᶜ) = B ∩ Oᶜ := by
        refine (image_congr fun z (hz : z ∈ B ∩ Oᶜ) ↦ hΦ.eq_self _ z hz.2).trans (image_id _)
      rw [this]
    | some z => exact hWinv z _ inter_subset_right (hB.inter (hWo z).measurableSet)
  · cases i with
    | none => exact hΦ.isOpen.measurableSet.compl
    | some z => exact (hWo z).measurableSet

end RicciGeometry
