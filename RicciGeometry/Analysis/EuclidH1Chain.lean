module

public import RicciGeometry.Analysis.EuclidH1ChainAux
public import RicciGeometry.Analysis.WeakSobolevChart5

/-!
# Euclidean `H¹` chain rule

* `hasWeakGradOn_comp_smooth_of_compact`: for `w, G_w ∈ L²(𝔼 n)` vanishing off a compact set with
  `G_w` the weak gradient of `w` on `univ`, and `Φ` smooth with `|Φ'| ≤ L`, `Φ'(w) G_w` is the
  weak gradient of `Φ ∘ w` on `univ` (mollification, `euclid_comp_tendsto`).
* `hasWeakGradOn_comp_smooth`: local form on an open set `U` (cutoff and the global form).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section EuclidChainMain

variable {n : ℕ}

theorem lipschitz_of_deriv_le_aux {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {L : ℝ≥0}
    (hL : ∀ t, ‖deriv Φ t‖ ≤ L) : LipschitzWith L Φ :=
  lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp))
    fun x ↦ by simpa [← NNReal.coe_le_coe] using hL x

theorem memLp_comp_sub_const {μ : Measure (𝔼 n)} {f : (𝔼 n) → ℝ} (hf : MemLp f 2 μ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {L : ℝ≥0} (hL : ∀ t, ‖deriv Φ t‖ ≤ L) :
    MemLp (fun y ↦ Φ (f y) - Φ 0) 2 μ := by
  have hLip := lipschitz_of_deriv_le_aux hΦ hL
  have hg : LipschitzWith L (fun t ↦ Φ t - Φ 0) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simpa [Real.dist_eq] using hLip.dist_le_mul a b
  exact hg.comp_memLp (by simp) hf

theorem memLp_deriv_smul_aux {μ : Measure (𝔼 n)} {f : (𝔼 n) → ℝ} {G : (𝔼 n) → 𝔼 n}
    (hf : AEStronglyMeasurable f μ) (hG : MemLp G 2 μ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {L : ℝ≥0} (hL : ∀ t, ‖deriv Φ t‖ ≤ L) : MemLp (fun y ↦ deriv Φ (f y) • G y) 2 μ := by
  have hd : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
  refine hG.of_le_mul (c := L) ((hd.comp_aestronglyMeasurable hf).smul hG.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)

theorem memLp_smul_bdd_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (𝔼 n)} {f : (𝔼 n) → F} (hf : MemLp f 2 μ)
    {a : (𝔼 n) → ℝ} (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x ↦ a x • f x) 2 μ := by
  refine hf.of_le_mul (c := C) (ha.smul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem memLp_smul_bdd_right {μ : Measure (𝔼 n)} {f : (𝔼 n) → ℝ} (hf : MemLp f 2 μ)
    {a : (𝔼 n) → 𝔼 n} (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x ↦ f x • a x) 2 μ := by
  refine hf.of_le_mul (c := C) (hf.aestronglyMeasurable.smul ha) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem memLp_of_vanishing_aux {F : Type*} [NormedAddCommGroup F] {f : (𝔼 n) → F} {K : Set (𝔼 n)}
    (hK : IsCompact K) (hf : MemLp f 2 (volume.restrict K)) (h0 : ∀ y ∉ K, f y = 0) :
    MemLp f 2 volume := by
  have := (memLp_indicator_iff_restrict (p := 2) hK.measurableSet.nullMeasurableSet).2 hf
  rwa [indicator_eq_self.2 (Function.support_subset_iff'.2 h0)] at this

/-- **Chain rule in `H¹(𝔼 n)` (global form).** -/
theorem hasWeakGradOn_comp_smooth_of_compact {w : (𝔼 n) → ℝ} {Gw : (𝔼 n) → 𝔼 n}
    {K : Set (𝔼 n)} (hK : IsCompact K) (hw : MemLp w 2) (hGw : MemLp Gw 2)
    (hwK : ∀ y ∉ K, w y = 0) (hGK : ∀ y ∉ K, Gw y = 0)
    (hgrad : PDE.HasWeakGradOn univ w Gw) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {L : ℝ≥0}
    (hL : ∀ t, ‖deriv Φ t‖ ≤ L) :
    PDE.HasWeakGradOn univ (fun y ↦ Φ (w y)) (fun y ↦ deriv Φ (w y) • Gw y) := by
  have hwi : LocallyIntegrable w := hw.locallyIntegrable (by norm_num)
  have hwjd : ∀ j, ContDiff ℝ ∞ (mollify j w) := fun j ↦ contDiff_mollify hwi j
  obtain ⟨c1, c2⟩ := euclid_mollify_tendsto hK hw hGw hwK hGK hgrad
  have hV2 : ∫⁻ x, ‖Gw x‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_enorm_sq_eq hGw.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hGw.eLpNorm_lt_top
  obtain ⟨d1, d2⟩ := euclid_comp_tendsto (w := fun j ↦ mollify j w) hwjd c1 c2
    hw.aestronglyMeasurable.aemeasurable hGw.aestronglyMeasurable.enorm hV2 hΦ hL
  have hΦc : Continuous Φ := hΦ.continuous
  have hΦw : LocallyIntegrable (fun y ↦ Φ (w y)) := by
    have e : (fun y ↦ Φ (w y)) = fun y ↦ Φ 0 + (Φ (w y) - Φ 0) := by funext y; ring
    rw [e]
    exact (locallyIntegrable_const (Φ 0)).add
      ((memLp_comp_sub_const hw hΦ hL).locallyIntegrable (by norm_num))
  have hg2 : MemLp (fun y ↦ deriv Φ (w y) • Gw y) 2 :=
    memLp_deriv_smul_aux hw.aestronglyMeasurable hGw hΦ hL
  intro v
  have hgv : LocallyIntegrable (fun x ↦ ⟪deriv Φ (w x) • Gw x, v⟫) :=
    (hg2.inner_const v).locallyIntegrable (by norm_num)
  refine ⟨(locallyIntegrableOn_univ).2 hΦw, (locallyIntegrableOn_univ).2 hgv, fun ϑ hϑ ↦ ?_⟩
  have hD := hϑ.fderiv_apply v
  have hA : Tendsto (fun j ↦ ∫ x, Φ (mollify j w x) * fderiv ℝ ϑ x v) atTop
      (𝓝 (∫ x, Φ (w x) * fderiv ℝ ϑ x v)) := by
    refine tendsto_integral_mul_of_sq (F := fun j x ↦ Φ (mollify j w x)) (F0 := fun x ↦ Φ (w x))
      (ψ := fun x ↦ fderiv ℝ ϑ x v) (fun j ↦ ?_) (hD.integrable_mul ((locallyIntegrableOn_univ).2 hΦw))
      (fun j ↦ ?_) hD.continuous hD.2.1 d1
    · exact (hΦc.comp (hwjd j).continuous |>.mul hD.continuous).integrable_of_hasCompactSupport
        hD.2.1.mul_left
    · exact (hΦc.comp (hwjd j).continuous).measurable.aemeasurable.sub
        (hΦc.comp_aestronglyMeasurable hw.aestronglyMeasurable).aemeasurable
  have hgd : ∀ j, ContDiff ℝ ∞ (fun y ↦ Φ (mollify j w y)) := fun j ↦ hΦ.comp (hwjd j)
  have hfd : ∀ j, Continuous fun x ↦ fderiv ℝ (fun y ↦ Φ (mollify j w y)) x v := fun j ↦
    ((hgd j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hB : Tendsto (fun j ↦ ∫ x, fderiv ℝ (fun y ↦ Φ (mollify j w y)) x v * ϑ x) atTop
      (𝓝 (∫ x, ⟪deriv Φ (w x) • Gw x, v⟫ * ϑ x)) := by
    have h0 := tendsto_lintegral_sq_inner v d2
    refine tendsto_integral_mul_of_sq
      (F := fun j x ↦ fderiv ℝ (fun y ↦ Φ (mollify j w y)) x v)
      (F0 := fun x ↦ ⟪deriv Φ (w x) • Gw x, v⟫) (ψ := ϑ) (fun j ↦ ?_)
      (hϑ.integrable_mul ((locallyIntegrableOn_univ).2 hgv)) (fun j ↦ ?_) hϑ.continuous hϑ.2.1
      (h0.congr fun j ↦ ?_)
    · exact ((hfd j).mul hϑ.continuous).integrable_of_hasCompactSupport hϑ.2.1.mul_left
    · exact (hfd j).measurable.aemeasurable.sub (hg2.inner_const v).aestronglyMeasurable.aemeasurable
    · simp only [inner_gradient_apply']
  have heq : ∀ j, ∫ x, Φ (mollify j w x) * fderiv ℝ ϑ x v =
      -∫ x, fderiv ℝ (fun y ↦ Φ (mollify j w y)) x v * ϑ x := fun j ↦
    (hasWeakLineDerivOn_of_contDiff ((hgd j).of_le (by simp)) univ v).2.2 ϑ hϑ
  exact tendsto_nhds_unique hA (hB.neg.congr fun j ↦ (heq j).symm)

/-- **Chain rule in `H¹_loc(U)` (local form).** -/
theorem hasWeakGradOn_comp_smooth {U : Set (𝔼 n)} (hU : IsOpen U) {v : (𝔼 n) → ℝ}
    {G : (𝔼 n) → 𝔼 n} (hG : PDE.HasWeakGradOn U v G) (hv : MemLpLoc U 2 v)
    (hG2 : MemLpLoc U 2 G) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {L : ℝ≥0}
    (hL : ∀ t, ‖deriv Φ t‖ ≤ L) :
    PDE.HasWeakGradOn U (fun y ↦ Φ (v y)) (fun y ↦ deriv Φ (v y) • G y) ∧
      MemLpLoc U 2 (fun y ↦ Φ (v y)) ∧ MemLpLoc U 2 (fun y ↦ deriv Φ (v y) • G y) := by
  have m1 : MemLpLoc U 2 (fun y ↦ Φ (v y)) := fun K hKU hK ↦ by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have h1 := memLp_comp_sub_const (hv K hKU hK) hΦ hL
    have hc : MemLp (fun _ : 𝔼 n ↦ Φ 0) 2 (volume.restrict K) := memLp_const _
    have e : (fun y ↦ Φ (v y)) = fun y ↦ (Φ (v y) - Φ 0) + Φ 0 := by funext y; ring
    rw [e]
    exact h1.add hc
  have m2 : MemLpLoc U 2 (fun y ↦ deriv Φ (v y) • G y) := fun K hKU hK ↦
    memLp_deriv_smul_aux (hv K hKU hK).aestronglyMeasurable (hG2 K hKU hK) hΦ hL
  refine ⟨?_, m1, m2⟩
  intro e
  have l1 : LocallyIntegrableOn (fun y ↦ Φ (v y)) U :=
    MemLpLoc.locallyIntegrableOn hU (m1.mono_exponent (by norm_num))
  have l2 : LocallyIntegrableOn (fun x ↦ ⟪deriv Φ (v x) • G x, e⟫) U :=
    MemLpLoc.locallyIntegrableOn hU
      (MemLpLoc.mono_exponent (p := 2) (fun K hKU hK ↦ (m2 K hKU hK).inner_const e)
        (by norm_num))
  refine ⟨l1, l2, fun ϑ hϑ ↦ ?_⟩
  obtain ⟨χ, hχ, O, hO, hKO, hχ1⟩ := exists_cutoff_near hU hϑ.2.1 hϑ.2.2
  have hK' : IsCompact (tsupport χ) := hχ.2.1
  have hKU' : tsupport χ ⊆ U := hχ.2.2
  obtain ⟨C1, hC1⟩ := hχ.continuous.bounded_above_of_compact_support hχ.2.1
  have hgχ0 : ∀ y ∉ tsupport χ, gradient χ y = 0 := fun y hy ↦ by
    simp [gradient, fderiv_of_notMem_tsupport ℝ hy]
  have hgχc : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp
      ((hχ.1.continuous_fderiv (by simp)))
  obtain ⟨C2, hC2⟩ := hgχc.bounded_above_of_compact_support (HasCompactSupport.intro hK' hgχ0)
  have hvK := hv _ hKU' hK'
  have hGK2 := hG2 _ hKU' hK'
  set w : (𝔼 n) → ℝ := fun x ↦ χ x * v x with hwdef
  set Gw : (𝔼 n) → 𝔼 n := fun x ↦ χ x • G x + v x • gradient χ x with hGwdef
  have hwK : ∀ y ∉ tsupport χ, w y = 0 := fun y hy ↦ by
    simp [hwdef, image_eq_zero_of_notMem_tsupport hy]
  have hGK : ∀ y ∉ tsupport χ, Gw y = 0 := fun y hy ↦ by
    simp [hGwdef, image_eq_zero_of_notMem_tsupport hy, hgχ0 y hy]
  have hw2 : MemLp w 2 volume :=
    memLp_of_vanishing_aux hK' (memLp_smul_bdd_left hvK hχ.continuous.aestronglyMeasurable hC1)
      hwK
  have hGw2 : MemLp Gw 2 volume :=
    memLp_of_vanishing_aux hK'
      ((memLp_smul_bdd_left hGK2 hχ.continuous.aestronglyMeasurable hC1).add
        (memLp_smul_bdd_right hvK hgχc.aestronglyMeasurable hC2)) hGK
  have hgrad : PDE.HasWeakGradOn univ w Gw := fun e' ↦ by
    have h := (hG e').mul_testFunction hχ
    have eq : (fun x ↦ ⟪Gw x, e'⟫) =
        fun x ↦ fderiv ℝ χ x e' * v x + χ x * ⟪G x, e'⟫ := by
      funext x
      simp only [hGwdef, inner_add_left, real_inner_smul_left, inner_gradient_apply']
      ring
    rw [eq]
    exact h
  have key := (hasWeakGradOn_comp_smooth_of_compact hK' hw2 hGw2 hwK hGK hgrad hΦ hL e).2.2 ϑ
    (hϑ.mono (subset_univ _))
  have e1 : ∫ x, Φ (v x) * fderiv ℝ ϑ x e = ∫ x, Φ (w x) * fderiv ℝ ϑ x e := by
    congr 1; funext x
    by_cases hx : x ∈ tsupport ϑ
    · simp [hwdef, hχ1 x (hKO hx)]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have e2 : ∫ x, ⟪deriv Φ (v x) • G x, e⟫ * ϑ x =
      ∫ x, ⟪deriv Φ (w x) • Gw x, e⟫ * ϑ x := by
    congr 1; funext x
    by_cases hx : x ∈ tsupport ϑ
    · have h1 := hχ1 x (hKO hx)
      have h2 : fderiv ℝ χ x = 0 := by
        have hev : χ =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
          Filter.eventuallyEq_of_mem (hO.mem_nhds (hKO hx)) hχ1
        simpa using hev.fderiv_eq (𝕜 := ℝ)
      have h3 : gradient χ x = 0 := by simp [gradient, h2]
      simp [hwdef, hGwdef, h1, h3]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e1, e2]
  exact key

end EuclidChainMain

end RicciGeometry
