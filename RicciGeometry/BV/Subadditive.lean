module

public import RicciGeometry.BV.Lsc
public import IntermediateCurvature.PDE.H10Calculus
public import IntermediateCurvature.PDE.Sobolev
public import IntermediateCurvature.Analysis.LipCalculus

/-!
# Subadditivity of `|Df|(A)` (Properties of Definition 6.8, item (3), p. 33)

* `ae_mdifferentiableAt_of_locallyLipschitzOn`: Rademacher's theorem for a function that is locally
  Lipschitz on an open set `A` (a.e. on `A`), from the global version
  `IntermediateCurvature.ae_mdifferentiableAt_of_lipschitzWith` by McShane extension;
* `tvOpen_add_le`: `|D(f + g)|(A) ≤ |Df|(A) + |Dg|(A)` for every open `A` and `f, g ∈ L¹_loc`.

Readings: `M` connected, `μ` a Riemannian volume. The printed (3) is the
inequality of measures for `f, g ∈ BV_loc`; this is the inequality on open sets (the content of (3):
the Borel version follows from monotonicity in the open set by taking infima over open supersets;
property (1) is needed only to know that the Borel extension is a measure).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Extension

variable {α : Type*} [EMetricSpace α]

/-- On a connected extended metric space all distances are finite. -/
theorem edist_ne_top_of_connected [ConnectedSpace α] (x y : α) : edist x y ≠ ⊤ := by
  have hS : IsClopen {y : α | edist y x ≠ ⊤} := by
    refine ⟨?_, ?_⟩
    · refine isClosed_of_closure_subset fun y hy ↦ ?_
      obtain ⟨z, hz, hzy⟩ := EMetric.mem_closure_iff.1 hy ⊤ (by simp)
      intro h
      exact ne_of_lt (lt_of_le_of_lt (edist_triangle y z x) (ENNReal.add_lt_top.2 ⟨hzy, lt_top_iff_ne_top.2 hz⟩)) h
    · refine EMetric.isOpen_iff.2 fun y hy ↦ ⟨⊤, by simp, fun z hz ↦ ?_⟩
      have hz' : edist z y < ⊤ := hz
      intro h
      exact ne_of_lt (lt_of_le_of_lt (edist_triangle z y x) (ENNReal.add_lt_top.2 ⟨hz', lt_top_iff_ne_top.2 hy⟩)) h
  rcases isClopen_iff.1 hS with h | h
  · have : x ∈ ({y : α | edist y x ≠ ⊤} : Set α) := by simp
    simp [h] at this
  · have : y ∈ ({y : α | edist y x ≠ ⊤} : Set α) := h ▸ mem_univ y
    simpa [edist_comm] using this

/-- McShane extension on an extended metric space with finite distances. -/
theorem exists_lipschitzWith_extension (hfin : ∀ x y : α, edist x y ≠ ⊤) {f : α → ℝ} {s : Set α}
    {K : ℝ≥0} (hf : LipschitzOnWith K f s) : ∃ g : α → ℝ, LipschitzWith K g ∧ EqOn f g s := by
  let _ : MetricSpace α := EMetricSpace.toMetricSpace hfin
  obtain ⟨g, hg, hfg⟩ := (show LipschitzOnWith K f s from hf).extend_real
  exact ⟨g, hg, hfg⟩

end Extension

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A : Set M}

/-- **Rademacher's theorem on an open set**: a function locally Lipschitz on an open set `A` is
differentiable at almost every point of `A` (for the Riemannian volume). -/
theorem ae_mdifferentiableAt_of_locallyLipschitzOn (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {u : M → ℝ} (hu : LocallyLipschitzOn A u) :
    ∀ᵐ x ∂μ.restrict A, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) u x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hu' : ∀ x, x ∈ A → ∃ K t, t ∈ 𝓝[A] x ∧ LipschitzOnWith K u t := fun x hx ↦ by
    obtain ⟨K, t, h1, h2⟩ := hu hx
    exact ⟨K, t, h1, h2⟩
  choose! K t ht hlip using hu'
  have hV : ∀ x ∈ A, interior (t x) ∈ 𝓝[A] x := fun x hx ↦
    mem_nhdsWithin_of_mem_nhds (by
      have := ht x hx
      rw [hA.nhdsWithin_eq hx] at this
      exact interior_mem_nhds.2 this)
  obtain ⟨T, hTA, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hV
  refine ae_restrict_of_ae_restrict_of_subset hcov ?_
  refine (ae_restrict_biUnion_iff _ hTc _).2 fun x hx ↦ ?_
  obtain ⟨g, hg, hug⟩ := exists_lipschitzWith_extension (fun a b ↦ edist_ne_top_of_connected a b) (hlip x (hTA hx))
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (ae_mdifferentiableAt_of_lipschitzWith hμ hg)] with y hy hgy
  have heq : u =ᶠ[𝓝 y] g :=
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hy) fun z hz ↦ hug (interior_subset hz)
  exact hgy.congr_of_eventuallyEq heq

/-- The energy of a sum is at most the sum of the energies, for approximants locally Lipschitz on
the open set `A`. -/
theorem lintegral_rgrad_add_le (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {u v : M → ℝ}
    (hu : LocallyLipschitzOn A u) (hv : LocallyLipschitzOn A v) :
    ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u + v) x‖ ∂μ ≤
      ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ +
        ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) v x‖ ∂μ := by
  rw [← lintegral_add_left' (f := fun x ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖)
    (aestronglyMeasurable_norm_rgrad (n := n) u).aemeasurable.ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mdifferentiableAt_of_locallyLipschitzOn hμ hA hu,
    ae_mdifferentiableAt_of_locallyLipschitzOn hμ hA hv] with x hxu hxv
  rw [PDE.rgrad_add hxu hxv, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

/-- **Definition 6.8, property (3)** (p. 33): `|D(f + g)|(A) ≤ |Df|(A) + |Dg|(A)` for every open
`A` and `f, g ∈ L¹_loc`. -/
theorem tvOpen_add_le (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {f g : M → ℝ}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) :
    tvOpen n μ (f + g) A ≤ tvOpen n μ f A + tvOpen n μ g A := by
  by_cases hfin : tvOpen n μ f A = ⊤ ∨ tvOpen n μ g A = ⊤
  · rcases hfin with h | h <;> simp [h]
  rw [not_or] at hfin
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hη : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by simpa using hε.ne')
  obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt (ENNReal.lt_add_right hfin.1 hη.ne')
  obtain ⟨v, hv, hvt⟩ := exists_isLipApprox_lt (ENNReal.lt_add_right hfin.2 hη.ne')
  have happrox : IsLipApprox μ (f + g) A (fun k ↦ u k + v k) := by
    refine ⟨fun k ↦ (hu.1 k).add (hv.1 k), fun C hCA hC ↦ ?_⟩
    have hCm : MeasurableSet C := hC.measurableSet
    have hup := (hu.2 C hCA hC).add (hv.2 C hCA hC)
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ bot_le) fun k ↦ ?_
    have h1 : AEMeasurable (fun x ↦ u k x - f x) (μ.restrict C) :=
      (((hu.1 k).continuousOn.mono hCA).aemeasurable hCm).sub
        (hf.integrableOn_isCompact hC).aestronglyMeasurable.aemeasurable
    have h2 : AEMeasurable (fun x ↦ v k x - g x) (μ.restrict C) :=
      (((hv.1 k).continuousOn.mono hCA).aemeasurable hCm).sub
        (hg.integrableOn_isCompact hC).aestronglyMeasurable.aemeasurable
    rw [← lintegral_add_left' h1.enorm]
    refine lintegral_mono fun x ↦ ?_
    simpa [add_sub_add_comm] using enorm_add_le (u k x - f x) (v k x - g x)
  refine (tvOpen_le_of_isLipApprox happrox).trans (liminf_le_of_frequently_le' ?_)
  refine Frequently.of_forall fun k ↦ ?_
  refine (lintegral_rgrad_add_le hμ hA (hu.1 k) (hv.1 k)).trans ?_
  calc _ ≤ (tvOpen n μ f A + (ε : ℝ≥0∞) / 2) + (tvOpen n μ g A + (ε : ℝ≥0∞) / 2) :=
        add_le_add (hut k).le (hvt k).le
    _ = tvOpen n μ f A + tvOpen n μ g A + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

end RicciGeometry
