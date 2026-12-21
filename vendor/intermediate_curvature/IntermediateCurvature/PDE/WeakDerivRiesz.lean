module

public import IntermediateCurvature.PDE.WeakDeriv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weak derivatives from `L²`-bounded functionals

`exists_hasWeakLineDerivOn_of_abs_integral_le`: if `f` is locally integrable on an open set `U` and
`|∫ f · ∂_v φ| ≤ C ‖φ‖_{L²(U)}` for every test function `φ` on `U`, then `f` has a weak derivative
`g ∈ L²(U)` in direction `v`, with `‖g‖_{L²(U)} ≤ C` whenever `0 ≤ C`.

This is the functional-analytic half of the difference-quotient characterisation of `H¹`: the
functional `φ ↦ ∫ f ∂_v φ` is defined on the image of the test functions in `L²(U)` (it factors
through that image because it is bounded), extended by Hahn–Banach (`exists_extension_norm_eq`)
and represented by Riesz (`InnerProductSpace.toDual`). No weak compactness and no density of test
functions are needed.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The test functions on `U`, as a submodule of `V → ℝ`. -/
def testSubmodule (U : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {φ | IsTestFunctionOn U φ}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    ((closure_mono (support_add a b)).trans closure_union.subset).trans
      (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' c φ hφ := ⟨hφ.1.const_smul c, hφ.2.1.mono (support_const_smul_subset c φ),
    (closure_mono (support_const_smul_subset c φ)).trans hφ.2.2⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mem_testSubmodule {U : Set V} {φ : V → ℝ} : φ ∈ testSubmodule U ↔ IsTestFunctionOn U φ :=
  Iff.rfl

theorem IsTestFunctionOn.memLp_two {U : Set V} {φ : V → ℝ} (hφ : IsTestFunctionOn U φ) :
    MemLp φ 2 (volume.restrict U) :=
  (hφ.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict U

/-- **Weak derivative from an `L²` bound** (Hahn–Banach + Riesz). -/
theorem exists_hasWeakLineDerivOn_of_abs_integral_le {U : Set V} (hU : IsOpen U) {f : V → ℝ}
    (hf : LocallyIntegrableOn f U) (v : V) (C : ℝ)
    (hC : ∀ φ, IsTestFunctionOn U φ →
      |∫ x, f x * fderiv ℝ φ x v| ≤ C * (eLpNorm φ 2 (volume.restrict U)).toReal) :
    ∃ g : V → ℝ, HasWeakLineDerivOn U f v g ∧ MemLp g 2 (volume.restrict U) ∧
      (0 ≤ C → (eLpNorm g 2 (volume.restrict U)).toReal ≤ C) := by
  set μ := volume.restrict U with hμ
  let ι : testSubmodule U →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun φ ↦ (IsTestFunctionOn.memLp_two φ.2).toLp φ
      map_add' := fun φ ψ ↦ MemLp.toLp_add (IsTestFunctionOn.memLp_two φ.2)
        (IsTestFunctionOn.memLp_two ψ.2)
      map_smul' := fun c φ ↦ MemLp.toLp_const_smul c (IsTestFunctionOn.memLp_two φ.2) }
  have hι : ∀ φ : testSubmodule U, ‖ι φ‖ = (eLpNorm (φ : V → ℝ) 2 μ).toReal := fun φ ↦
    Lp.norm_toLp _ (IsTestFunctionOn.memLp_two φ.2)
  let T : testSubmodule U →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ x, f x * fderiv ℝ (φ : V → ℝ) x v
      map_add' := fun φ ψ ↦ by
        have hφ : IsTestFunctionOn U (φ : V → ℝ) := φ.2
        have hψ : IsTestFunctionOn U (ψ : V → ℝ) := ψ.2
        have : (fun x ↦ f x * fderiv ℝ ((φ + ψ : testSubmodule U) : V → ℝ) x v) =
            fun x ↦ f x * fderiv ℝ (φ : V → ℝ) x v + f x * fderiv ℝ (ψ : V → ℝ) x v := by
          funext x
          rw [Submodule.coe_add, fderiv_add (hφ.differentiable x) (hψ.differentiable x)]
          simp only [FunLike.coe_add, Pi.add_apply]
          ring
        rw [this, integral_add ((hφ.fderiv_apply v).integrable_mul hf)
          ((hψ.fderiv_apply v).integrable_mul hf)]
      map_smul' := fun c φ ↦ by
        have hφ : IsTestFunctionOn U (φ : V → ℝ) := φ.2
        have : (fun x ↦ f x * fderiv ℝ ((c • φ : testSubmodule U) : V → ℝ) x v) =
            fun x ↦ c * (f x * fderiv ℝ (φ : V → ℝ) x v) := by
          funext x
          rw [Submodule.coe_smul, fderiv_const_smul (hφ.differentiable x)]
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [this, integral_const_mul] }
  have hT : ∀ φ : testSubmodule U, |T φ| ≤ C * ‖ι φ‖ := fun φ ↦ by
    rw [hι]; exact hC φ φ.2
  have hker : LinearMap.ker ι ≤ LinearMap.ker T := fun φ hφ ↦ by
    rw [LinearMap.mem_ker] at hφ ⊢
    have := hT φ
    rw [hφ, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let f₀ : LinearMap.range ι →ₗ[ℝ] ℝ :=
    ((LinearMap.ker ι).liftQ T hker).comp ι.quotKerEquivRange.symm.toLinearMap
  have hf₀ : ∀ φ : testSubmodule U, f₀ ⟨ι φ, LinearMap.mem_range_self ι φ⟩ = T φ := fun φ ↦ by
    simp [f₀, LinearMap.quotKerEquivRange_symm_apply_image]
  have hbound : ∀ y : LinearMap.range ι, ‖f₀ y‖ ≤ C * ‖y‖ := by
    rintro ⟨y, hy⟩
    obtain ⟨φ, rfl⟩ := LinearMap.mem_range.1 hy
    rw [hf₀, Real.norm_eq_abs]
    exact hT φ
  let f₁ : StrongDual ℝ (LinearMap.range ι) := f₀.mkContinuous C hbound
  obtain ⟨g', hg', hg'n⟩ := exists_extension_norm_eq (LinearMap.range ι) f₁
  set G : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm g' with hG
  have hGrep : ∀ φ : testSubmodule U, T φ = ∫ x, G x * (φ : V → ℝ) x := fun φ ↦ by
    have hφ : IsTestFunctionOn U (φ : V → ℝ) := φ.2
    have e1 : T φ = g' (ι φ) := by
      rw [hg' ⟨ι φ, LinearMap.mem_range_self ι φ⟩, LinearMap.mkContinuous_apply, hf₀]
    have e2 : g' (ι φ) = ∫ x, G x * (φ : V → ℝ) x ∂μ := by
      rw [← InnerProductSpace.toDual_symm_apply, ← hG, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (IsTestFunctionOn.memLp_two φ.2)] with x hx
      change ⟪G x, ((IsTestFunctionOn.memLp_two φ.2).toLp (φ : V → ℝ) : V → ℝ) x⟫ = _
      rw [hx, real_inner_eq_re_inner]
      simp [mul_comm]
    rw [e1, e2]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have : x ∉ tsupport (φ : V → ℝ) := fun h ↦ hx (hφ.2.2 h)
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  have hGmem : MemLp (G : V → ℝ) 2 μ := Lp.memLp G
  refine ⟨fun x ↦ -G x, ⟨hf, ?_, fun φ hφ ↦ ?_⟩, hGmem.neg, fun hC0 ↦ ?_⟩
  · refine ((locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK ↦ ?_).neg
    have hK' : MemLp (G : V → ℝ) 2 (volume.restrict K) :=
      hGmem.mono_measure (Measure.restrict_mono hKU le_rfl)
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact memLp_one_iff_integrable.1 (hK'.mono_exponent one_le_two)
  · have := hGrep ⟨φ, hφ⟩
    change ∫ x, f x * fderiv ℝ φ x v = _ at this
    rw [this]
    simp [neg_mul, integral_neg]
  · have hnorm : ‖G‖ ≤ C := by
      rw [hG, LinearIsometryEquiv.norm_map, hg'n]
      exact LinearMap.mkContinuous_norm_le _ hC0 _
    have : eLpNorm (fun x ↦ -G x) 2 μ = eLpNorm (G : V → ℝ) 2 μ := eLpNorm_neg _ _ _
    rw [this, ← Lp.norm_def]
    exact hnorm

/-- Difference quotients of a test function converge in the weak sense:
`∫ f(x) (φ(x + h v) - φ(x)) / h dx → ∫ f ∂_v φ` as `h → 0`. -/
theorem tendsto_integral_mul_slope {U : Set V} (hU : IsOpen U) {f : V → ℝ}
    (hf : LocallyIntegrableOn f U) {φ : V → ℝ} (hφ : IsTestFunctionOn U φ) (v : V) :
    Tendsto (fun h : ℝ ↦ ∫ x, f x * ((φ (x + h • v) - φ x) / h)) (𝓝[≠] 0)
      (𝓝 (∫ x, f x * fderiv ℝ φ x v)) := by
  have hφK : IsCompact (tsupport φ) := hφ.2.1
  obtain ⟨δ, hδ, hδU⟩ := hφK.exists_cthickening_subset_open hU hφ.2.2
  set K := cthickening δ (tsupport φ) with hK_def
  have hK : IsCompact K := hφK.cthickening
  have hfK : IntegrableOn f K := hf.integrableOn_compact_subset hδU hK
  set f' := K.indicator f with hf'_def
  have hf' : Integrable f' := (integrable_indicator_iff hK.measurableSet).2 hfK
  obtain ⟨M, hM⟩ := (hφ.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφ.2.1.fderiv (𝕜 := ℝ))
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| * ‖v‖ < δ := by
    have : Tendsto (fun h : ℝ ↦ |h| * ‖v‖) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun h : ℝ ↦ |h| * ‖v‖).tendsto' 0 0 (by simp)
    exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds hδ))
  have hslope0 : ∀ h : ℝ, |h| * ‖v‖ < δ → ∀ x ∉ K, (φ (x + h • v) - φ x) / h = 0 := by
    intro h hh x hx
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (self_subset_cthickening _ hx')
    have h2 : φ (x + h • v) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hx' ↦ hx ?_
      refine mem_cthickening_of_dist_le x _ δ _ hx' ?_
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      exact hh.le
    rw [h1, h2, sub_zero, zero_div]
  have hlimit : ∫ x, f x * fderiv ℝ φ x v = ∫ x, f' x * fderiv ℝ φ x v := by
    congr 1; funext x
    by_cases hx : x ∈ K
    · simp [f', hx]
    · have : x ∉ tsupport (fun y ↦ fderiv ℝ φ y v) :=
        fun h' ↦ hx (self_subset_cthickening _ ((tsupport_fderiv_apply_subset ℝ v) h'))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero]
  rw [hlimit]
  have hcongr : (fun h : ℝ ↦ ∫ x, f' x * ((φ (x + h • v) - φ x) / h)) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ ∫ x, f x * ((φ (x + h • v) - φ x) / h)) := by
    filter_upwards [hev] with h hh
    congr 1; funext x
    by_cases hx : x ∈ K
    · simp [f', hx]
    · rw [hslope0 h hh x hx, mul_zero, mul_zero]
  refine Tendsto.congr' hcongr ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f' x‖ * (M * ‖v‖)) ?_ ?_
    (hf'.norm.mul_const _) ?_
  · refine Eventually.of_forall fun h ↦ hf'.aestronglyMeasurable.mul ?_
    exact ((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous).div_const
      _ |>.aestronglyMeasurable
  · refine Eventually.of_forall fun h ↦ Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    gcongr
    rcases eq_or_ne h 0 with rfl | hh
    · rw [div_zero, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hM x)) (norm_nonneg _)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (f := φ) (C := M)
      (fun y _ ↦ hφ.differentiable y) (fun y _ ↦ hM y) convex_univ (mem_univ x)
      (mem_univ (x + h • v))
    rw [add_sub_cancel_left, norm_smul] at hmv
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hh)]
    calc ‖φ (x + h • v) - φ x‖ ≤ M * (‖h‖ * ‖v‖) := hmv
      _ = M * ‖v‖ * ‖h‖ := by ring
  · refine Eventually.of_forall fun x ↦ (Tendsto.const_mul _ ?_)
    have hd := ((hφ.differentiable x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    refine hd.congr fun h ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul]

/-- **Converse difference-quotient lemma**: if the difference-quotient pairings of `f` with test
functions are bounded by `C ‖φ‖_{L²(U)}`, then `f` has a weak derivative in `L²(U)` of norm at most
`C`. -/
theorem exists_hasWeakLineDerivOn_of_slope_bound {U : Set V} (hU : IsOpen U) {f : V → ℝ}
    (hf : LocallyIntegrableOn f U) (v : V) (C : ℝ)
    (hC : ∀ φ, IsTestFunctionOn U φ → ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      |∫ x, f x * ((φ (x + h • v) - φ x) / h)| ≤ C * (eLpNorm φ 2 (volume.restrict U)).toReal) :
    ∃ g : V → ℝ, HasWeakLineDerivOn U f v g ∧ MemLp g 2 (volume.restrict U) ∧
      (0 ≤ C → (eLpNorm g 2 (volume.restrict U)).toReal ≤ C) :=
  exists_hasWeakLineDerivOn_of_abs_integral_le hU hf v C fun φ hφ ↦
    le_of_tendsto (tendsto_integral_mul_slope hU hf hφ v).abs (hC φ hφ)

end IntermediateCurvature.PDE
