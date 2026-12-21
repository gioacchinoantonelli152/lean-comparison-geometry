module

public import RicciGeometry.HeatMinimal.Energy
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Density of test functions in `L²(U)`; injectivity of the Dirichlet resolvent

For an open `U ⊆ M` and `M` σ-compact (the smooth cut-off of `IntermediateCurvature.PDE` already
needs it; it holds for connected `M`):

* `hmToL2_denseRange`: the test functions on `U` are dense in `L²(μ|U)`
  (indicators of finite-measure sets are approximated by compact subsets, open neighbourhoods
  and smooth cut-offs, then `Lp.induction`);
* `hmIota_denseRange`, `hmRes_injective`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

set_option linter.unusedSectionVars false

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- Pointwise bound used in the approximation of an indicator by a cut-off. -/
theorem hm_indicator_sub_sq_le {s K V : Set M} {θ : M → ℝ} (hKs : K ⊆ s)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hθK : ∀ x ∈ K, θ x = 1)
    (hθV : ∀ x, x ∉ V → θ x = 0) (x : M) :
    (s.indicator (fun _ ↦ (1 : ℝ)) x - θ x) * (s.indicator (fun _ ↦ (1 : ℝ)) x - θ x)
      ≤ ((s \ K) ∪ (V \ K)).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hxK : x ∈ K
  · have hxs : x ∈ s := hKs hxK
    rw [Set.indicator_of_mem hxs, hθK x hxK, sub_self, mul_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · by_cases hE : x ∈ (s \ K) ∪ (V \ K)
    · rw [Set.indicator_of_mem hE]
      obtain ⟨h0, h1⟩ := hθ x
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem hxs]; nlinarith
      · rw [Set.indicator_of_notMem hxs]; nlinarith
    · have hxs : x ∉ s := fun h ↦ hE (Or.inl ⟨h, hxK⟩)
      have hxV : x ∉ V := fun h ↦ hE (Or.inr ⟨h, hxK⟩)
      rw [Set.indicator_of_notMem hxs, hθV x hxV, Set.indicator_of_notMem hE]
      simp

/-- The indicator of a finite-measure set lies in the closure of the test functions. -/
theorem hm_indicatorConstLp_one_mem_closure [SigmaCompactSpace M] (hU : IsOpen U)
    {s : Set M} (hs : MeasurableSet s) (hfin : (μ.restrict U) s ≠ ⊤) :
    indicatorConstLp 2 hs hfin (1 : ℝ) ∈ closure (Set.range (hmToL2 hμ U)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hB : MeasurableSet (s ∩ U) := hs.inter hU.measurableSet
  have hBfin : μ (s ∩ U) ≠ ⊤ := by rwa [Measure.restrict_apply hs] at hfin
  set δ : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2 / 4) with hδdef
  have hδ : δ ≠ 0 := by
    rw [hδdef, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨K, hKB, hKc, hK⟩ := hB.exists_isCompact_lt_add hBfin hδ
  have hKfin : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  obtain ⟨V', hKV', hV'o, hV'⟩ := Set.exists_isOpen_lt_add K hKfin hδ
  have hKU : K ⊆ U := hKB.trans inter_subset_right
  have hKV : K ⊆ V' ∩ U := subset_inter hKV' hKU
  obtain ⟨θ, hθs, hθc, hθsub, hθr, W, hWo, hKW, hW1⟩ :=
    PDE.exists_cutoff_manifold (E := 𝔼 n) hKc (hV'o.inter hU) hKV
  let φ : HmTest hμ U :=
    (⟨θ, hθs, hθc, hθsub.trans inter_subset_right⟩ : mTestSubmodule (𝔼 n) U)
  have hφ : (φ : M → ℝ) = θ := rfl
  refine ⟨hmToL2 hμ U φ, ⟨φ, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  set h : HmL2 μ U := indicatorConstLp 2 hs hfin (1 : ℝ) - hmToL2 hμ U φ with hh
  set E : Set M := (s \ K) ∪ ((V' ∩ U) \ K) with hE
  have hEm : MeasurableSet E :=
    (hs.diff hKc.isClosed.measurableSet).union
      ((hV'o.inter hU).measurableSet.diff hKc.isClosed.measurableSet)
  have hae : (h : M → ℝ) =ᵐ[μ.restrict U]
      fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - θ x := by
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hs hfin (1 : ℝ)) (hmToL2 hμ U φ),
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin) (c := (1 : ℝ)),
      hmToL2_ae φ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, hφ]
  have hKs : K ⊆ s := hKB.trans inter_subset_left
  have hνE : (μ.restrict U) E < δ + δ := by
    have h1 : (μ.restrict U) (s \ K) < δ := by
      rw [Measure.restrict_apply (hs.diff hKc.isClosed.measurableSet)]
      have : (s \ K) ∩ U = (s ∩ U) \ K := by ext x; simp; tauto
      rw [this, measure_sdiff hKB hKc.nullMeasurableSet hKfin]
      exact ENNReal.sub_lt_of_lt_add (measure_mono hKB) (by rw [add_comm]; exact hK)
    have h2 : (μ.restrict U) ((V' ∩ U) \ K) < δ := by
      refine lt_of_le_of_lt ((Measure.le_iff'.1 Measure.restrict_le_self _).trans
        (measure_mono (sdiff_subset_sdiff_left inter_subset_left))) ?_
      rw [measure_sdiff hKV' hKc.nullMeasurableSet hKfin]
      exact ENNReal.sub_lt_of_lt_add (measure_mono hKV') (by rw [add_comm]; exact hV')
    exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_add h1 h2)
  have hνEne : (μ.restrict U) E ≠ ⊤ :=
    (hνE.trans (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hsq : ‖h‖ ^ 2 ≤ (μ.restrict U).real E := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator_one hEm]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact Eventually.of_forall fun x ↦ by
        simp only [Pi.zero_apply]
        rw [real_inner_self_eq_norm_sq]; positivity
    · exact (integrable_indicator_iff hEm).2 (integrableOn_const hνEne)
    · filter_upwards [hae] with x hx
      have : ⟪(h : M → ℝ) x, (h : M → ℝ) x⟫ = (h : M → ℝ) x * (h : M → ℝ) x := by
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
      rw [this, hx]
      exact hm_indicator_sub_sq_le hKs hθr (fun x hx ↦ hW1 x (hKW hx))
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hθsub h')) x
  have hlt : (μ.restrict U).real E < ε ^ 2 := by
    rw [measureReal_def]
    have h3 := (ENNReal.toReal_lt_toReal hνEne (ENNReal.add_lt_top.2
      ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩).ne).2 hνE
    have h4 : (δ + δ).toReal = ε ^ 2 / 2 := by
      have hp : (0 : ℝ) ≤ ε ^ 2 / 4 := by positivity
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp]
      ring
    have : 0 < ε ^ 2 := by positivity
    linarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 (hsq.trans_lt hlt)

theorem indicatorConstLp_two_eq_smul {s : Set M} (hs : MeasurableSet s)
    (hfin : (μ.restrict U) s ≠ ⊤) (c : ℝ) :
    indicatorConstLp 2 hs hfin c = c • indicatorConstLp 2 hs hfin (1 : ℝ) := by
  refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin) (c := c),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin) (c := (1 : ℝ)),
    Lp.coeFn_smul c (indicatorConstLp 2 hs hfin (1 : ℝ))] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Test functions are dense in `L²(U)`.** -/
theorem hmToL2_denseRange [SigmaCompactSpace M] (hU : IsOpen U) :
    DenseRange (hmToL2 hμ U) := by
  set T : Submodule ℝ (HmL2 μ U) := (LinearMap.range (hmToL2 hμ U)).topologicalClosure with hT
  have hTcoe : (T : Set (HmL2 μ U)) = closure (Set.range (hmToL2 hμ U)) := by
    rw [hT, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  have hTc : IsClosed (T : Set (HmL2 μ U)) := Submodule.isClosed_topologicalClosure _
  have hall : ∀ f : HmL2 μ U, f ∈ T := by
    intro f
    refine Lp.induction (p := (2 : ℝ≥0∞)) (by norm_num) (fun f : HmL2 μ U ↦ f ∈ T) ?_ ?_ ?_ f
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst, indicatorConstLp_two_eq_smul]
      refine T.smul_mem c ?_
      have h1 := hm_indicatorConstLp_one_mem_closure (hμ := hμ) hU hs hμs.ne
      rw [← hTcoe] at h1
      exact h1
    · intro f g hf hg _ h1 h2
      exact T.add_mem h1 h2
    · exact hTc
  rw [DenseRange, dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun f ↦ ?_
  have h5 : f ∈ (T : Set (HmL2 μ U)) := hall f
  rwa [hTcoe] at h5

/-- **`ι` has dense range**: the test functions on `U` are dense in `L²(U)`. -/
theorem hmIota_denseRange [SigmaCompactSpace M] (hU : IsOpen U) :
    DenseRange (hmIota hμ hU) := by
  refine (hmToL2_denseRange (hμ := hμ) hU).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨(φ : HmH10 hμ U), hmIota_apply_coe hU φ⟩

/-- The Dirichlet resolvent is injective. -/
theorem hmRes_injective [SigmaCompactSpace M] (hU : IsOpen U) :
    Function.Injective (hmRes hμ hU) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h0 : ‖(hmIota hμ hU).adjoint f‖ ^ 2 = 0 := by
    rw [← hmRes_inner_self hU f, hf, inner_zero_left]
  have h1 : (hmIota hμ hU).adjoint f = 0 := by
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h0
    exact norm_eq_zero.1 this
  have h2 : ∀ y, ⟪f, hmIota hμ hU y⟫ = 0 := fun y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
  have hcl : IsClosed {y : HmL2 μ U | ⟪f, y⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : ∀ y : HmL2 μ U, ⟪f, y⟫ = 0 := fun y ↦ by
    have hmem : y ∈ closure (Set.range (hmIota hμ hU)) := by
      rw [(hmIota_denseRange (hμ := hμ) hU).closure_eq]; trivial
    exact closure_minimal (by rintro _ ⟨x, rfl⟩; exact h2 x) hcl hmem
  exact inner_self_eq_zero.1 (h3 f)

end RicciGeometry
