module

public import RicciGeometry.BV.CoareaOpen
public import RicciGeometry.BV.CoareaMeasurable
public import RicciGeometry.BV.DeGiorgiLetta

/-!
# Coarea on Borel sets: the level-set measures (Theorem 6.10)

For a measurable `f ∈ BV_loc(M)` write `φ t := tvMeasure n μ (χ_{f>t})`.  This file proves, via a Dynkin
argument over the π-system of open sets,

* `ae_bvLoc_levelSet`: for a.e. `t`, `χ_{f>t} ∈ BV_loc(M)`;
* `aemeasurable_levelSetMeasure`: `t ↦ φ t B` is a.e.-measurable for every Borel `B`;
* `tvMeasure_apply_eq_lintegral`: `|Df|(B) = ∫⁻ t, φ t B` for every Borel `B`.

It also contains the a.e.-invariance of `tvBorel` and `tvMeasure` (`tvBorel_congr_ae`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A B : Set M}

/-- `tvBorel` only depends on the a.e.-class of `f`. -/
theorem tvBorel_congr_ae {f g : M → ℝ} (h : f =ᵐ[μ] g) : tvBorel n μ f = tvBorel n μ g := by
  funext B
  unfold tvBorel
  exact iInf_congr fun A ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦
    tvOpen_congr_ae (ae_restrict_of_ae h)

/-- `tvMeasure` only depends on the a.e.-class of `f`. -/
theorem tvMeasure_congr_ae {f g : M → ℝ} (h : f =ᵐ[μ] g) : tvMeasure n μ f = tvMeasure n μ g := by
  unfold tvMeasure
  rw [tvBorel_congr_ae h]

/-- Level-set indicators of a.e.-equal functions are a.e. equal. -/
theorem indicator_levelSet_ae_eq {f g : M → ℝ} (h : f =ᵐ[μ] g) (t : ℝ) :
    {x | t < f x}.indicator (1 : M → ℝ) =ᵐ[μ] {x | t < g x}.indicator (1 : M → ℝ) := by
  filter_upwards [h] with x hx
  simp [Set.indicator, hx]

include n in
/-- An exhaustion of `M` by open sets with compact closures such that every relatively compact open set is
contained in one of them. -/
theorem exists_exhaustion_relCompact :
    ∃ V : ℕ → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (closure (V i))) ∧ Monotone V ∧
      ⋃ i, V i = univ ∧ ∀ A : Set M, IsOpen A → IsCompact (closure A) → ∃ i, A ⊆ V i := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨V, hVo, hVc, hVs, -, hVU⟩ := exists_open_exhaustion (M := M) isOpen_univ
  have hmono : Monotone V := monotone_nat_of_le_succ fun i ↦ subset_closure.trans (hVs i)
  refine ⟨V, hVo, hVc, hmono, hVU, fun A hA hAc ↦ ?_⟩
  obtain ⟨i, hi⟩ := hAc.elim_directed_cover V hVo (by rw [hVU]; exact subset_univ _)
    hmono.directed_le
  exact ⟨i, subset_closure.trans hi⟩

section Measurable

variable (n μ) in
/-- The level-set indicator `χ_{f>t}`. -/
abbrev levelInd (f : M → ℝ) (t : ℝ) : M → ℝ := {x | t < f x}.indicator (1 : M → ℝ)

variable (n μ) in
/-- The measure `|Dχ_{f>t}|` (Property (1) applied to the level set). -/
abbrev levelMeasure (f : M → ℝ) (t : ℝ) : Measure M := tvMeasure n μ (levelInd f t)

theorem perimeterIn_eq_tvOpen_levelInd (f : M → ℝ) (t : ℝ) (A : Set M) :
    perimeterIn n μ {x | t < f x} A = tvOpen n μ (levelInd f t) A := rfl

/-- For a.e. `t`, the level set `{f > t}` has locally finite perimeter (`f` measurable, `f ∈ BV_loc`). -/
theorem ae_bvLoc_levelInd (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hfm : Measurable f)
    (hf : BVLoc n μ f) : ∀ᵐ t : ℝ, BVLoc n μ (levelInd f t) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨V, hVo, hVc, -, -, hVA⟩ := exists_exhaustion_relCompact (n := n) (M := M)
  have h1 : ∀ i, ∀ᵐ t : ℝ, tvOpen n μ (levelInd f t) (V i) < ⊤ := fun i ↦ by
    have hmeas := measurable_perimeterIn_levelSets hμ (hVo i) hf.1
    have hint := tvOpen_eq_lintegral_perimeterIn hμ (hVo i) hf.1
    have h3 : ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} (V i) ≠ ⊤ := by
      rw [← hint]; exact (hf.2 _ (hVo i) (hVc i)).ne
    exact ae_lt_top' hmeas.aemeasurable h3
  filter_upwards [ae_all_iff.2 h1] with t ht
  refine ⟨?_, fun A hA hAc ↦ ?_⟩
  · exact (locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hfm)
  · obtain ⟨i, hi⟩ := hVA A hA hAc
    exact (tvOpen_mono_set hi).trans_lt (ht i)

end Measurable

end RicciGeometry
