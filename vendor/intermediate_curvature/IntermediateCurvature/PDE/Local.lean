module

public import IntermediateCurvature.PDE.WeakDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Localisation tools for weak derivatives (P3, R5/R6 support)

* `exists_cutoff`: for a compact `K` inside an open `Ω`, a smooth cut-off `0 ≤ η ≤ 1`, `η = 1` on
  `K`, `tsupport η ⊆ cthickening δ K`, with `cthickening (4 δ) K ⊆ Ω`.
* `HasWeakLineDerivOn.congr_ae`: weak derivatives only depend on the a.e. class on the open set.
* `exists_hasWeakLineDerivOn_of_forall_isCompact`: **gluing**. If around every compact subset of
  `Ω` the function `u` has an `L²` weak derivative, then it has one on `Ω`, in `L²_loc(Ω)`.
  (No partition of unity: every test function is supported in one member of a fixed countable
  family of open sets, and the local derivatives agree a.e. on overlaps.)
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [InnerProductSpace ℝ V] in
theorem exists_pos_cthickening_subset {Ω K : Set V} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ δ > 0, cthickening (4 * δ) K ⊆ Ω := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  exact ⟨δ / 4, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]⟩

/-- Smooth cut-off: `0 ≤ η ≤ 1`, `η = 1` on `K`, support in the `δ`-neighbourhood. -/
theorem exists_cutoff {K : Set V} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : V → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ cthickening δ K ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ ∀ x ∈ K, η x = 1 := by
  obtain ⟨η, hη, hrange, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening hK.isClosed (self_subset_thickening hδ K)
  have hts : tsupport η ⊆ cthickening δ K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening δ K
  exact ⟨η, hη, hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hts, hts,
    fun x ↦ hrange ⟨x, rfl⟩, fun x hx ↦ (h1 x).1 hx⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- Weak derivatives only depend on the a.e. classes on the open set. -/
theorem HasWeakLineDerivOn.congr_ae {U : Set V} (hU : IsOpen U) {u u' g g' : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn U u v g) (hu : ∀ᵐ x, x ∈ U → u' x = u x)
    (hg : ∀ᵐ x, x ∈ U → g' x = g x) : HasWeakLineDerivOn U u' v g' := by
  have hu' : u' =ᵐ[volume.restrict U] u := (ae_restrict_iff' hU.measurableSet).2 hu
  have hg' : g' =ᵐ[volume.restrict U] g := (ae_restrict_iff' hU.measurableSet).2 hg
  refine ⟨h.1.congr hu'.symm, h.2.1.congr hg'.symm, fun φ hφ ↦ ?_⟩
  have e1 : ∫ x, u' x * fderiv ℝ φ x v = ∫ x, u x * fderiv ℝ φ x v := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    by_cases hxU : x ∈ U
    · rw [hx hxU]
    · have : x ∉ tsupport (fun y ↦ fderiv ℝ φ y v) :=
        fun h' ↦ hxU (hφ.2.2 ((tsupport_fderiv_apply_subset ℝ v) h'))
      simp [image_eq_zero_of_notMem_tsupport this]
  have e2 : ∫ x, g' x * φ x = ∫ x, g x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    by_cases hxU : x ∈ U
    · rw [hx hxU]
    · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hxU (hφ.2.2 h')]
  rw [e1, e2]
  exact h.2.2 φ hφ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- A countable family of compact subsets of `Ω` such that every compact subset of `Ω` lies in one
of them. -/
theorem exists_compact_family {Ω : Set V} (hΩ : IsOpen Ω) [ProperSpace V] :
    ∃ K : ℕ → Set V, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ Ω) ∧
      ∀ L ⊆ Ω, IsCompact L → ∃ n, L ⊆ K n := by
  refine ⟨fun n ↦ closedBall 0 n \ thickening (1 / ((n : ℝ) + 1)) Ωᶜ, fun n ↦ ?_, fun n ↦ ?_,
    fun L hLΩ hL ↦ ?_⟩
  · exact (isCompact_closedBall 0 _).diff isOpen_thickening
  · intro x hx
    by_contra hxΩ
    exact hx.2 (self_subset_thickening (by positivity) _ hxΩ)
  · obtain ⟨δ, hδ, hδΩ⟩ := hL.exists_thickening_subset_open hΩ hLΩ
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_gt (max R (1 / δ))
    refine ⟨n, fun x hx ↦ ⟨closedBall_subset_closedBall
      ((le_max_left _ _).trans hn.le) (hR hx), fun hxt ↦ ?_⟩⟩
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxt
    have hlt : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (le_max_right R (1 / δ)).trans_lt hn
      rw [div_lt_iff₀ hδ] at this
      nlinarith
    exact hz (hδΩ (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact hxz.trans hlt⟩))

/-- **Gluing** of local `L²` weak derivatives. -/
theorem exists_hasWeakLineDerivOn_of_forall_isCompact {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ}
    {v : V} (h : ∀ K ⊆ Ω, IsCompact K → ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧
      ∃ g, HasWeakLineDerivOn U u v g ∧ MemLp g 2 (volume.restrict U))
    (hu : LocallyIntegrableOn u Ω) :
    ∃ g, HasWeakLineDerivOn Ω u v g ∧ MemLpLoc Ω 2 g := by
  obtain ⟨K, hKc, hKΩ, hKcov⟩ := exists_compact_family (V := V) hΩ
  choose U hU hKU hUΩ g hg hg2 using fun n ↦ h (K n) (hKΩ n) (hKc n)
  have hcov : ∀ L ⊆ Ω, IsCompact L → ∃ n, L ⊆ U n := fun L hLΩ hL ↦ by
    obtain ⟨n, hn⟩ := hKcov L hLΩ hL
    exact ⟨n, hn.trans (hKU n)⟩
  have hN : ∀ x ∈ Ω, ∃ n, x ∈ U n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := hcov {x} (by simpa using hx) isCompact_singleton
    exact ⟨n, hn rfl⟩
  classical
  set G : V → ℝ := fun x ↦ if hx : x ∈ Ω then g (Nat.find (hN x hx)) x else 0 with hGdef
  have hpair : ∀ j m, ∀ᵐ x, x ∈ U j ∩ U m → g j x = g m x := fun j m ↦
    ((hg j).mono inter_subset_left).ae_eq ((hU j).inter (hU m)) ((hg m).mono inter_subset_right)
  have hae : ∀ m, ∀ᵐ x, x ∈ U m → G x = g m x := by
    intro m
    filter_upwards [ae_all_iff.2 fun j ↦ hpair j m] with x hx hxm
    have hxΩ := hUΩ m hxm
    simp only [hGdef, hxΩ, ↓reduceDIte]
    exact hx _ ⟨Nat.find_spec (hN x hxΩ), hxm⟩
  have hmemL : ∀ L ⊆ Ω, IsCompact L → MemLp G 2 (volume.restrict L) := fun L hLΩ hL ↦ by
    obtain ⟨m, hm⟩ := hcov L hLΩ hL
    have h1 : MemLp (g m) 2 (volume.restrict L) := (hg2 m).mono_measure (Measure.restrict_mono hm le_rfl)
    refine h1.ae_eq ?_
    rw [EventuallyEq, ae_restrict_iff' hL.measurableSet]
    filter_upwards [hae m] with x hx hxL
    exact (hx (hm hxL)).symm
  refine ⟨G, ⟨hu, ?_, fun φ hφ ↦ ?_⟩, hmemL⟩
  · refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun L hLΩ hL ↦ ?_
    have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.2 hL.measure_lt_top.ne
    exact (hmemL L hLΩ hL).integrable one_le_two
  · obtain ⟨m, hm⟩ := hcov _ hφ.2.2 hφ.2.1
    rw [(hg m).2.2 φ ⟨hφ.1, hφ.2.1, hm⟩]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae m] with x hx
    by_cases hxm : x ∈ U m
    · rw [hx hxm]
    · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hxm (hm h')]

end IntermediateCurvature.PDE
