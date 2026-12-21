module

public import RicciGeometry.BV.Defs
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# Lower semicontinuity of `|Df|(A)` (Properties of Definition 6.8, item (2), p. 33)

* `tvOpen_le_of_isLipApprox`, `exists_isLipApprox_lt`, `tvOpen_mono_set`,
  `tvOpen_le_of_locallyLipschitzOn`: elementary consequences of the definition;
* `tvOpen_le_liminf`: if `f_k, f ∈ L¹_loc` and `f_k → f` in `L¹_loc` (on the compact subsets of the
  open set `A`), then `|Df|(A) ≤ liminf_k |Df_k|(A)`. Diagonal argument over a compact exhaustion of `A`.

Reading: `M` is connected (stated explicitly) so that `A` is `σ`-compact;
the printed hypothesis "`f_k → f` in `L¹_loc(M)`" is weakened to convergence on the compact subsets of `A`,
which is implied by it.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Elementary

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] {μ : Measure M} {f : M → ℝ} {A B : Set M}

theorem tvOpen_le_of_isLipApprox {u : ℕ → M → ℝ} (h : IsLipApprox μ f A u) :
    tvOpen n μ f A ≤ liminf (fun k ↦ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop :=
  iInf₂_le u h

/-- If `|Df|(A) < t` there is an admissible approximation all of whose terms have energy `< t`. -/
theorem exists_isLipApprox_lt {t : ℝ≥0∞} (h : tvOpen n μ f A < t) :
    ∃ u : ℕ → M → ℝ, IsLipApprox μ f A u ∧
      ∀ k, ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ < t := by
  simp only [tvOpen, iInf_lt_iff] at h
  obtain ⟨u, hu, hlt⟩ := h
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt)
  refine ⟨fun k ↦ u (φ k), ⟨fun k ↦ hu.1 _, fun K hK hKc ↦ ?_⟩, hφt⟩
  exact (hu.2 K hK hKc).comp hφ.tendsto_atTop

theorem tvOpen_mono_set (hAB : A ⊆ B) : tvOpen n μ f A ≤ tvOpen n μ f B := by
  refine le_iInf₂ fun u hu ↦ ?_
  have hA : IsLipApprox μ f A u :=
    ⟨fun k ↦ (hu.1 k).mono hAB, fun K hK hKc ↦ hu.2 K (hK.trans hAB) hKc⟩
  refine (tvOpen_le_of_isLipApprox hA).trans (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_))
  exact lintegral_mono_set hAB

/-- For `f` locally Lipschitz on `A`, `|Df|(A) ≤ ∫_A |∇f| dm` (constant approximating sequence). -/
theorem tvOpen_le_of_locallyLipschitzOn (hf : LocallyLipschitzOn A f) :
    tvOpen n μ f A ≤ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
  refine (tvOpen_le_of_isLipApprox (u := fun _ ↦ f) ⟨fun _ ↦ hf, fun K _ _ ↦ ?_⟩).trans_eq ?_
  · simp
  · exact liminf_const _

end Elementary

section Exhaustion

variable {M : Type u} [TopologicalSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]

/-- An open set of a locally compact second countable space has an increasing exhaustion by compact
sets which eventually contains every compact subset. -/
theorem exists_compact_exhaustion {A : Set M} (hA : IsOpen A) :
    ∃ K : ℕ → Set M, (∀ j, IsCompact (K j) ∧ K j ⊆ A) ∧ Monotone K ∧
      ∀ C ⊆ A, IsCompact C → ∃ j, C ⊆ K j := by
  have : LocallyCompactSpace A := hA.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let E : CompactExhaustion A := CompactExhaustion.choice A
  refine ⟨fun j ↦ Subtype.val '' E j, fun j ↦ ⟨(E.isCompact j).image continuous_subtype_val, ?_⟩,
    fun i j hij ↦ Set.image_mono (E.subset hij), fun C hCA hC ↦ ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · have hs : IsCompact (Subtype.val ⁻¹' C : Set A) :=
      (Topology.IsEmbedding.subtypeVal.isCompact_iff).2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCA])
    obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hs
    refine ⟨j, fun x hx ↦ ⟨⟨x, hCA hx⟩, hj hx, rfl⟩⟩

end Exhaustion

section Lsc

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M} {A : Set M}

omit [EMetricSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Triangle inequality for `L¹` distances on a measurable set, for a.e.-measurable `g`, `h`. -/
theorem lintegral_enorm_sub_le_add {C : Set M} {g h f : M → ℝ}
    (hg : AEMeasurable g (μ.restrict C)) (hh : AEMeasurable h (μ.restrict C)) :
    ∫⁻ x in C, ‖g x - f x‖ₑ ∂μ ≤ ∫⁻ x in C, ‖g x - h x‖ₑ ∂μ + ∫⁻ x in C, ‖h x - f x‖ₑ ∂μ := by
  rw [← lintegral_add_left' (f := fun x ↦ ‖g x - h x‖ₑ) (hg.sub hh).enorm]
  refine lintegral_mono fun x ↦ ?_
  simpa using enorm_add_le (g x - h x) (h x - f x)

/-- **Definition 6.8, property (2)** (p. 33): lower semicontinuity of `|Df|(A)` under `L¹_loc`
convergence, for every open `A`. (`f_k, f ∈ L¹_loc(M)`; convergence is only needed on the compact
subsets of `A`.) -/
theorem tvOpen_le_liminf (hA : IsOpen A) {F : ℕ → M → ℝ} {f : M → ℝ}
    (hF : ∀ k, LocallyIntegrable (F k) μ)
    (hconv : ∀ K ⊆ A, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - f x‖ₑ ∂μ) atTop (𝓝 0)) :
    tvOpen n μ f A ≤ liminf (fun k ↦ tvOpen n μ (F k) A) atTop := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨K, hK, hKmono, hKex⟩ := exists_compact_exhaustion hA
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) ht)
  -- for each `j`, an approximant of `F (φ j)` of energy `< t` and `L¹(K j)`-error `< 1/j`
  have key : ∀ j, ∃ g : M → ℝ, LocallyLipschitzOn A g ∧
      ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g x‖ ∂μ < t ∧
      ∫⁻ x in K j, ‖g x - F (φ j) x‖ₑ ∂μ < (j : ℝ≥0∞)⁻¹ := by
    intro j
    obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt (hφt j)
    have hpos : (0 : ℝ≥0∞) < (j : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j)
    obtain ⟨m, hm⟩ := ((hu.2 (K j) (hK j).2 (hK j).1).eventually (gt_mem_nhds hpos)).exists
    exact ⟨u m, hu.1 m, hut m, hm⟩
  choose g hgL hgt hgK using key
  have happrox : IsLipApprox μ f A g := by
    refine ⟨hgL, fun C hCA hC ↦ ?_⟩
    obtain ⟨j0, hj0⟩ := hKex C hCA hC
    have hCm : MeasurableSet C := hC.measurableSet
    have hlim : Tendsto (fun j : ℕ ↦ ∫⁻ x in C, ‖F (φ j) x - f x‖ₑ ∂μ) atTop (𝓝 0) :=
      (hconv C hCA hC).comp hφ.tendsto_atTop
    have hup : Tendsto (fun j : ℕ ↦ (j : ℝ≥0∞)⁻¹ + ∫⁻ x in C, ‖F (φ j) x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_inv_nat_nhds_zero.add hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop j0] with j hj
    have hgm : AEMeasurable (g j) (μ.restrict C) :=
      ((hgL j).continuousOn.mono hCA).aemeasurable hCm
    have hFm : AEMeasurable (F (φ j)) (μ.restrict C) :=
      (((hF (φ j)).integrableOn_isCompact hC).aestronglyMeasurable).aemeasurable
    refine (lintegral_enorm_sub_le_add hgm hFm).trans (add_le_add ?_ le_rfl)
    exact (lintegral_mono_set (hj0.trans (hKmono hj))).trans (hgK j).le
  refine (tvOpen_le_of_isLipApprox happrox).trans (liminf_le_of_frequently_le' ?_)
  exact Frequently.of_forall fun j ↦ (hgt j).le

end Lsc

end RicciGeometry
