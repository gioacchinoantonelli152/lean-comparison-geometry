module

public import RicciGeometry.Analysis.EuclidH1ChainAux

/-!
# Euclidean `H¹` test-function calculus

* `integral_inner_nonneg_of_hasWeakGradOn`: nonnegative test extension. If `H ∈ L²_loc(U)` and
  `∫ ⟪H, ∇ϑ⟫ ≥ 0` for all nonnegative tests `ϑ` on `U`, then `∫ ⟪H, Ψ⟫ ≥ 0` for every
  nonnegative `ψ ∈ H¹(𝔼 n)` with weak gradient `Ψ`, both vanishing off a compact `K ⊆ U`.
* `ae_eq_zero_of_hasWeakGradOn_zero`: a compactly supported `L²` function with zero weak
  gradient on `𝔼 n` (`1 ≤ n`) vanishes a.e.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section EuclidTest

variable {n : ℕ}

/-- **Nonnegative test extension.** -/
theorem integral_inner_nonneg_of_hasWeakGradOn {U : Set (𝔼 n)} (hU : IsOpen U) {H : (𝔼 n) → 𝔼 n}
    (hH : MemLpLoc U 2 H)
    (hpos : ∀ φ, IsTestFunctionOn U φ → (∀ y, 0 ≤ φ y) → 0 ≤ ∫ y, ⟪H y, gradient φ y⟫)
    {ψ : (𝔼 n) → ℝ} {Ψ : (𝔼 n) → 𝔼 n} (hψ : PDE.HasWeakGradOn univ ψ Ψ) (hψ2 : MemLp ψ 2)
    (hΨ2 : MemLp Ψ 2) (hψ0 : ∀ y, 0 ≤ ψ y) {K : Set (𝔼 n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hψK : ∀ y ∉ K, ψ y = 0) (hΨK : ∀ y ∉ K, Ψ y = 0) : 0 ≤ ∫ y, ⟪H y, Ψ y⟫ := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set T := cthickening δ K with hTdef
  have hT : IsCompact T := hK.cthickening
  set H' : (𝔼 n) → 𝔼 n := T.indicator H with hH'def
  have hH'2 : MemLp H' 2 := by
    have := hH T hδU hT
    rwa [← memLp_indicator_iff_restrict hT.measurableSet.nullMeasurableSet] at this
  have hKT : K ⊆ T := self_subset_cthickening K
  set b := stdOrthonormalBasis ℝ (𝔼 n)
  set Hi : _ → (𝔼 n) → ℝ := fun i x ↦ ⟪H' x, b i⟫ with hHidef
  set Ψi : _ → (𝔼 n) → ℝ := fun i x ↦ ⟪Ψ x, b i⟫ with hΨidef
  have hHi : ∀ i, MemLp (Hi i) 2 := fun i ↦ hH'2.inner_const (b i)
  have hΨi : ∀ i, MemLp (Ψi i) 2 := fun i ↦ hΨ2.inner_const (b i)
  have hΨiK : ∀ i, ∀ x ∉ K, Ψi i x = 0 := fun i x hx ↦ by simp [hΨidef, hΨK x hx]
  have hψloc : LocallyIntegrable ψ := locallyIntegrableOn_univ.1 (hψ 0).1
  have hm : ∀ i n, MemLp (mollify n (Ψi i)) 2 := fun i n ↦
    (eLpNorm_mollify_le_toReal hK (hΨi i) (hΨiK i) n).1
  have hlim : ∀ i, Tendsto (fun n ↦ ∫ x, Hi i x * mollify n (Ψi i) x) atTop
      (𝓝 (∫ x, Hi i x * Ψi i x)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hT := (tendsto_eLpNorm_mollify_sub hK (hΨi i) (hΨiK i)).const_mul
      (eLpNorm (Hi i) 2).toReal
    rw [mul_zero] at hT
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hT
    have I1 : Integrable (fun x ↦ Hi i x * mollify n (Ψi i) x) := (hHi i).integrable_mul (hm i n)
    have I2 : Integrable (fun x ↦ Hi i x * Ψi i x) := (hHi i).integrable_mul (hΨi i)
    have e : (∫ x, Hi i x * mollify n (Ψi i) x) - ∫ x, Hi i x * Ψi i x =
        ∫ x, Hi i x * (mollify n (Ψi i) - Ψi i) x := by
      rw [← integral_sub I1 I2]; congr 1; funext x; simp [mul_sub]
    rw [e, Real.norm_eq_abs]
    exact abs_integral_mul_le (hHi i) ((hm i n).sub (hΨi i))
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ ∑ i, ∫ x, Hi i x * mollify n (Ψi i) x := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hδ)]
      with n hn
    have hsupp : Function.support (mollify n ψ) ⊆ T :=
      (support_mollify_subset hψK n).trans (cthickening_mono hn.le K)
    have hφ : IsTestFunctionOn U (mollify n ψ) :=
      ⟨contDiff_mollify hψloc n, hasCompactSupport_mollify hK hψK n,
        (closure_minimal hsupp isClosed_cthickening).trans hδU⟩
    have hφ0 : ∀ y, 0 ≤ mollify n ψ y := fun y ↦ by
      rw [mollify_apply]
      exact integral_nonneg fun t ↦ mul_nonneg (mollifier_nonneg n _) (hψ0 t)
    have e := hpos _ hφ hφ0
    have e2 : ∫ x, ⟪H x, gradient (mollify n ψ) x⟫ =
        ∫ x, ⟪H' x, gradient (mollify n ψ) x⟫ := by
      congr 1; funext x
      by_cases hx : x ∈ T
      · simp [hH'def, hx]
      · have : x ∉ tsupport (mollify n ψ) := fun h ↦ hx (closure_minimal hsupp
          isClosed_cthickening h)
        simp [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
    rw [e2] at e
    refine le_of_le_of_eq e ?_
    rw [← integral_finsetSum _ (f := fun i x ↦ Hi i x * mollify n (Ψi i) x)
      fun i _ ↦ (hHi i).integrable_mul (hm i n)]
    congr 1; funext x
    rw [← b.sum_inner_mul_inner (H' x) (gradient (mollify n ψ) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gradient]
    rw [real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply,
      fderiv_mollify_apply (hψ (b i))]
  have hsum : ∫ x, ⟪H x, Ψ x⟫ = ∑ i, ∫ x, Hi i x * Ψi i x := by
    have e3 : ∫ x, ⟪H x, Ψ x⟫ = ∫ x, ⟪H' x, Ψ x⟫ := by
      congr 1; funext x
      by_cases hx : x ∈ K
      · simp [hH'def, hKT hx]
      · simp [hΨK x hx]
    rw [e3, ← integral_finsetSum _ (f := fun i x ↦ Hi i x * Ψi i x)
      fun i _ ↦ (hHi i).integrable_mul (hΨi i)]
    congr 1; funext x
    rw [← b.sum_inner_mul_inner (H' x) (Ψ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (Ψ x) (b i)]
  rw [hsum]
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hlim i) hnonneg

/-- **Zero weak gradient.** -/
theorem ae_eq_zero_of_hasWeakGradOn_zero (hn : 1 ≤ n) {ψ : (𝔼 n) → ℝ}
    (hψ : PDE.HasWeakGradOn univ ψ (fun _ ↦ (0 : 𝔼 n))) (hψ2 : MemLp ψ 2) {K : Set (𝔼 n)}
    (hK : IsCompact K) (hψK : ∀ y ∉ K, ψ y = 0) : ψ =ᵐ[volume] 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (𝔼 n) := inferInstance
  have hzero : ∀ j, mollify j ψ = 0 := by
    intro j
    have hdiff : ContDiff ℝ ∞ (mollify j ψ) :=
      contDiff_mollify (locallyIntegrableOn_univ.1 (hψ 0).1) j
    have hf : ∀ x, fderiv ℝ (mollify j ψ) x = 0 := by
      intro x
      ext v
      have := fderiv_mollify_apply (hψ v) j x
      simpa [mollify_apply] using this
    have hc' := is_const_of_fderiv_eq_zero (hdiff.differentiable (by simp)) hf
    set c := mollify j ψ 0
    have hc : ∀ x, mollify j ψ x = c := fun x ↦ hc' x 0
    have hcs := hasCompactSupport_mollify hK hψK j
    by_cases hc0 : c = 0
    · funext x; simp [hc x, hc0]
    · exfalso
      have hsup : tsupport (mollify j ψ) = univ := by
        have : Function.support (mollify j ψ) = univ := by
          ext x; simp [hc x, hc0]
        simp [tsupport, this]
      have := hcs.isCompact
      rw [hsup] at this
      exact not_compactSpace_iff.2 inferInstance ⟨this⟩
  have hT := tendsto_eLpNorm_mollify_sub hK hψ2 hψK
  have h0 : ∀ j, (eLpNorm (mollify j ψ - ψ) 2).toReal = (eLpNorm ψ 2).toReal := by
    intro j
    rw [hzero j, zero_sub, eLpNorm_neg]
  simp only [h0] at hT
  have hT0 : (eLpNorm ψ 2).toReal = 0 := tendsto_nhds_unique tendsto_const_nhds hT
  have : eLpNorm ψ 2 = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hT0 with h | h
    · exact h
    · exact absurd h hψ2.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff (by norm_num)).1 this

end EuclidTest

end RicciGeometry
