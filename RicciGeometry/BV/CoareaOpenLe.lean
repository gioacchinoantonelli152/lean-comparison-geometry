module

public import RicciGeometry.BV.CoareaLevelSums
public import RicciGeometry.BV.Invariance
public import RicciGeometry.BV.Subadditive

/-!
# Coarea formula on open sets, "≤" half

`tvOpen_le_lintegral_perimeterIn`: `|Df|(A) ≤ ∫⁻ t, P({f > t}, A)` for `A` open and every `f ∈ L¹_loc`
(connected `M`, Riemannian volume; no completeness, no finiteness, no measurability of the integrand).

Proof (printed route made general): for `κ = m + 1` pick, in each of the `N = 2 κ²` intervals
`(-κ + j/κ, -κ + (j+1)/κ]`, a level `t_j` with `P(t_j)/κ ≤ ∫_{I_j} P + ρ` (`exists_levels_sum_le`: lower
integrals only). Then `g_m := -κ + κ⁻¹ Σ_j χ_{f > t_j}` satisfies `|g_m - f| ≤ 1/κ` where `|f| ≤ κ` and
`|g_m - f| ≤ 1/κ + |f|` everywhere (`abs_levelSum_sub_le`), so `g_m → f` in `L¹_loc`; by subadditivity and
scaling `|Dg_m|(A) ≤ κ⁻¹ Σ_j P(t_j) ≤ ∫ P + 1/κ`; property (2) gives the claim.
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

omit [BorelSpace M] [ConnectedSpace M] in
/-- A finite sum of locally integrable functions is locally integrable. -/
theorem locallyIntegrable_finset_sum' [IsLocallyFiniteMeasure μ] {ι : Type*} (s : Finset ι)
    {g : ι → M → ℝ} (hg : ∀ i ∈ s, LocallyIntegrable (g i) μ) :
    LocallyIntegrable (∑ i ∈ s, g i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact locallyIntegrable_const (0 : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Finite subadditivity of `|D·|(A)` for locally integrable functions. -/
theorem tvOpen_finset_sum_le (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {ι : Type*}
    (s : Finset ι) (g : ι → M → ℝ) (hg : ∀ i, LocallyIntegrable (g i) μ) :
    tvOpen n μ (∑ i ∈ s, g i) A ≤ ∑ i ∈ s, tvOpen n μ (g i) A := by
  classical
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  induction s using Finset.induction_on with
  | empty =>
    have h := tvOpen_const_smul (n := n) (μ := μ) (A := A) 0 (0 : M → ℝ)
    simpa using h.le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (tvOpen_add_le hμ hA (hg i) (locallyIntegrable_finset_sum' _ fun j _ ↦ hg j)).trans ?_
    gcongr

/-- The level-sum approximant of step `m`: pointwise bounds, local integrability, and the energy bound. -/
theorem exists_levelSum_approx (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {f : M → ℝ}
    (hfm : Measurable f) (m : ℕ) :
    ∃ g : M → ℝ, Measurable g ∧ LocallyIntegrable g μ ∧
      (∀ x, |g x - f x| ≤ 1 / ((m : ℝ) + 1) + |f x|) ∧
      (∀ x, |f x| ≤ (m : ℝ) + 1 → |g x - f x| ≤ 1 / ((m : ℝ) + 1)) ∧
      tvOpen n μ g A ≤ (∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A) +
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set κ : ℝ := (m : ℝ) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hw : 0 < 1 / κ := by positivity
  set N : ℕ := 2 * (m + 1) ^ 2 with hNdef
  have hN0 : (0 : ℝ) < N := by positivity
  have hρ : 0 < 1 / (κ * N) := by positivity
  obtain ⟨t, ht, hsum⟩ := exists_levels_sum_le (fun s : ℝ ↦ perimeterIn n μ {x | s < f x} A)
    (a := -κ) hw hρ N
  have hm : ∀ r : ℝ, MeasurableSet {x | r < f x} := fun r ↦ measurableSet_lt measurable_const hfm
  set χ : ℕ → M → ℝ := fun j ↦ {x | t j < f x}.indicator (1 : M → ℝ) with hχ
  have hχli : ∀ j, LocallyIntegrable (χ j) μ := fun j ↦
    (locallyIntegrable_const (1 : ℝ)).indicator (hm (t j))
  have hχm : ∀ j, Measurable (χ j) := fun j ↦ measurable_one.indicator (hm (t j))
  set h : M → ℝ := ∑ j ∈ Finset.range N, (1 / κ) • χ j with hh
  have hhli : LocallyIntegrable h μ :=
    locallyIntegrable_finset_sum' _ fun j _ ↦ (hχli j).smul (1 / κ)
  have hhm : Measurable h := by
    have e : h = fun x ↦ ∑ j ∈ Finset.range N, (1 / κ) • χ j x := funext fun x ↦ by
      simp [hh, Finset.sum_apply]
    rw [e]
    exact Finset.measurable_sum _ fun j _ ↦
      (Measurable.const_smul (hχm j) (1 / κ) : Measurable fun x ↦ (1 / κ) • χ j x)
  have hhx : ∀ x, h x = ∑ j ∈ Finset.range N, 1 / κ * (if t j < f x then 1 else 0) := fun x ↦ by
    simp [hh, hχ, Set.indicator_apply, Finset.sum_apply]
  refine ⟨fun x ↦ -κ + h x, measurable_const.add hhm, (locallyIntegrable_const _).add hhli, ?_, ?_, ?_⟩
  · intro x
    have := (abs_levelSum_sub_le m t ht (f x)).1
    beta_reduce
    rw [hhx]
    exact this
  · intro x hx
    have := (abs_levelSum_sub_le m t ht (f x)).2 hx
    beta_reduce
    rw [hhx]
    exact this
  · rw [tvOpen_const_add]
    refine (tvOpen_finset_sum_le hμ hA _ _ fun j ↦ (hχli j).smul (1 / κ)).trans ?_
    have e : ∀ j, tvOpen n μ ((1 / κ) • χ j) A =
        ENNReal.ofReal (1 / κ) * perimeterIn n μ {x | t j < f x} A := fun j ↦ by
      rw [tvOpen_const_smul, abs_of_pos hw]; rfl
    simp_rw [e]
    refine hsum.trans ?_
    gcongr
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
    refine le_of_eq (congrArg _ ?_)
    field_simp

/-- **Coarea formula on open sets, "≤" half**, for measurable locally integrable `f`. -/
theorem tvOpen_le_lintegral_perimeterIn_of_measurable (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hfm : Measurable f) (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A ≤ ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  choose g hgm hgli hg1 hg2 hg3 using exists_levelSum_approx hμ hA hfm
  set I := ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A with hI
  have hε : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv : ∀ K ⊆ A, IsCompact K →
      Tendsto (fun m ↦ ∫⁻ x in K, ‖g m x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
    intro K hKA hK
    have hKf : IntegrableOn f K μ := hf.integrableOn_isCompact hK
    suffices key : Tendsto (fun m ↦ ∫⁻ x in K, ‖g m x - f x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x in K, (0 : ℝ≥0∞) ∂μ)) by
      simpa using key
    refine tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict K)
      (bound := fun x ↦ 1 + ‖f x‖ₑ) (f := fun _ ↦ 0) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ?_
    · exact ((hgm m).sub hfm).enorm.aemeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      show ‖g m x - f x‖ₑ ≤ 1 + ‖f x‖ₑ
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs (f x)]
      calc ENNReal.ofReal |g m x - f x| ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1) + |f x|) :=
            ENNReal.ofReal_le_ofReal (hg1 m x)
        _ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) + ENNReal.ofReal |f x| :=
            ENNReal.ofReal_add (by positivity) (abs_nonneg _)
        _ ≤ 1 + ENNReal.ofReal |f x| := by
            gcongr
            exact ENNReal.ofReal_le_one.2 (by
              rw [div_le_one (by positivity)]
              linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    · rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top hK.measure_lt_top.ne,
        hKf.2.ne⟩
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨m0, hm0⟩ := exists_nat_ge |f x|
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [eventually_ge_atTop m0] with m hm
      have h1 : |f x| ≤ (m : ℝ) + 1 := by
        have : (m0 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hg2 m x h1)
  refine (tvOpen_le_liminf hA hgli hconv).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall hg3)).trans (le_of_eq ?_)
  simpa using ((tendsto_const_nhds (x := I)).add hε).liminf_eq

end RicciGeometry
