module

public import RicciGeometry.BV.InnerRegularGlue

/-!
# Analysis of the countable gluing (supporting for inner regularity)

For a `GlueData V ψ L` and functions `u i` locally Lipschitz on `exhaustAnnulus V i`, the limit gluing
`W := glueLim V ψ u` satisfies:

* `locallyLipschitzOn_glueLim`: `W` is locally Lipschitz on `⋃ V i`;
* `lintegral_glueLim_le`: `∫_A |∇W| ≤ Σ_i ∫_{exhaustAnnulus i} |∇ u i| + Σ_i L i ∫_{cutS i} |u i - u (i+1)|`;
* `enorm_glueLim_sub_le`: `|W - f| ≤ Σ_{i ≤ J+1} 1_{cutZ i} |u i - f|` on `V J`.

Reading: `M` connected (the author's convention), `μ` a Riemannian volume (Rademacher).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Pair

variable {M : Type u} [EMetricSpace M] {A B : Set M} {φ u v : M → ℝ} {K : ℝ≥0}

/-- A Lipschitz cutoff glue of two locally Lipschitz functions is locally Lipschitz on `A ∩ B`. -/
theorem locallyLipschitzOn_glue (hA : IsOpen A) (hB : IsOpen B) (hφ : LipschitzWith K φ)
    (hφb : ∀ y, |φ y| ≤ 1) (hu : LocallyLipschitzOn A u) (hv : LocallyLipschitzOn B v) :
    LocallyLipschitzOn (A ∩ B) (fun y ↦ φ y * u y + (1 - φ y) * v y) := by
  intro x hx
  obtain ⟨Ku, tu, htu, hlu⟩ := hu hx.1
  obtain ⟨Kv, tv, htv, hlv⟩ := hv hx.2
  rw [hA.nhdsWithin_eq hx.1] at htu
  rw [hB.nhdsWithin_eq hx.2] at htv
  have hxt : x ∈ tu ∩ tv := ⟨mem_of_mem_nhds htu, mem_of_mem_nhds htv⟩
  have hg : LipschitzOnWith (Ku + Kv) (fun y ↦ u y - v y) (tu ∩ tv) :=
    (hlu.mono inter_subset_left).sub (hlv.mono inter_subset_right)
  obtain ⟨K', hK⟩ := exists_lipschitzOnWith_mul_ball hφ hφb hg hxt
  refine ⟨K' + Kv, tu ∩ tv ∩ Metric.eball x 1, mem_nhdsWithin_of_mem_nhds
    (inter_mem (inter_mem htu htv) (Metric.eball_mem_nhds x one_pos)), ?_⟩
  have : (fun y ↦ φ y * u y + (1 - φ y) * v y) = (fun y ↦ φ y * (u y - v y)) + v := by
    funext y; simp only [Pi.add_apply]; ring
  rw [this]
  exact hK.add (hlv.mono (inter_subset_left.trans inter_subset_right))

end Pair

section Glue

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {V : ℕ → Set M} {ψ : ℕ → M → ℝ} {L : ℕ → ℝ≥0} {u : ℕ → M → ℝ}

namespace GlueData

variable (hG : GlueData V ψ L)
include hG

theorem isOpen_annulus (i : ℕ) : IsOpen (exhaustAnnulus V i) := by
  cases i with
  | zero => exact hG.isOpen 1
  | succ k => exact (hG.isOpen _).sdiff isClosed_closure

theorem reg_mem_annulus {j : ℕ} {x : M} (hx : x ∈ V (j + 1)) (hj : j = 0 ∨ x ∉ V j) :
    x ∈ exhaustAnnulus V j := by
  rcases j with _ | k
  · exact hx
  · refine ⟨hx, fun h ↦ ?_⟩
    rcases hj with hj | hj
    · exact absurd hj (by omega)
    · exact hj (hG.closure_subset k h)

theorem reg_mem_annulus_succ {j : ℕ} {x : M} (hx : x ∈ V (j + 1))
    (h1 : ¬ ∀ᶠ y in 𝓝 x, ψ j y = 1) : x ∈ exhaustAnnulus V (j + 1) :=
  ⟨hG.V_subset_succ _ hx, fun h ↦ h1 (hG.eventually_one_of_mem_closure h)⟩

theorem locallyLipschitzOn_glueLim (hu : ∀ i, LocallyLipschitzOn (exhaustAnnulus V i) (u i)) :
    LocallyLipschitzOn (⋃ i, V i) (glueLim V ψ u) := by
  intro x hx
  obtain ⟨j, hxj, hj⟩ := hG.exists_reg (mem_iUnion.1 hx)
  have hLF := hG.glueLim_eventuallyEq (u := u) hxj hj
  have hxA := hG.reg_mem_annulus hxj hj
  by_cases h1 : ∀ᶠ y in 𝓝 x, ψ j y = 1
  · refine exists_lipschitzOnWith_of_eventuallyEq (hG.isOpen_annulus j) (hu j) hxA ?_
    filter_upwards [hLF, h1] with y hy hy1
    rw [hy, hy1]; simp
  · have hxB := hG.reg_mem_annulus_succ hxj h1
    have hl := locallyLipschitzOn_glue (hG.isOpen_annulus j) (hG.isOpen_annulus (j + 1))
      (hG.lip j) (fun y ↦ abs_le.2 ⟨by linarith [(hG.mem j y).1], (hG.mem j y).2⟩) (hu j) (hu (j + 1))
    exact exists_lipschitzOnWith_of_eventuallyEq
      ((hG.isOpen_annulus j).inter (hG.isOpen_annulus (j + 1))) hl ⟨hxA, hxB⟩ hLF

theorem ae_ofReal_norm_rgrad_glueLim_le (hμ : IsRiemannianVolume n M μ)
    (hu : ∀ i, LocallyLipschitzOn (exhaustAnnulus V i) (u i)) :
    ∀ᵐ x ∂μ.restrict (⋃ i, V i), ENNReal.ofReal ‖rgrad (E := 𝔼 n) (glueLim V ψ u) x‖ ≤
      ∑' i, (exhaustAnnulus V i).indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) y‖) x +
        ∑' i, (cutS ψ i).indicator (fun y ↦ (L i : ℝ≥0∞) * ‖u i y - u (i + 1) y‖ₑ) x := by
  have hdu : ∀ᵐ x ∂μ, ∀ i, x ∈ exhaustAnnulus V i → MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (u i) x :=
    ae_all_iff.2 fun i ↦ (ae_restrict_iff' (isOpen_annulus hG i).measurableSet).1
      (ae_mdifferentiableAt_of_locallyLipschitzOn hμ (isOpen_annulus hG i) (hu i))
  have hdφ : ∀ᵐ x ∂μ, ∀ i, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (ψ i) x :=
    ae_all_iff.2 fun i ↦ by
      have := ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ
        ((hG.lip i).locallyLipschitz.locallyLipschitzOn (s := univ))
      rwa [Measure.restrict_univ] at this
  have hVo : MeasurableSet (⋃ i, V i) := (isOpen_iUnion hG.isOpen).measurableSet
  filter_upwards [ae_restrict_of_ae (hdu.and hdφ), ae_restrict_mem hVo] with x hx hxV
  obtain ⟨hxu, hxφ⟩ := hx
  obtain ⟨j, hxj, hj⟩ := hG.exists_reg (mem_iUnion.1 hxV)
  have hLF := hG.glueLim_eventuallyEq (u := u) hxj hj
  have hxA := hG.reg_mem_annulus hxj hj
  have hT1 : ∀ i, x ∈ exhaustAnnulus V i → ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) x‖ ≤
      ∑' i, (exhaustAnnulus V i).indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) y‖) x := by
    intro i hi
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
    rw [indicator_of_mem hi]
  by_cases h1 : ∀ᶠ y in 𝓝 x, ψ j y = 1
  · have hg : rgrad (E := 𝔼 n) (glueLim V ψ u) x = rgrad (E := 𝔼 n) (u j) x :=
      rgrad_congr (by filter_upwards [hLF, h1] with y hy hy1; rw [hy, hy1]; simp)
    rw [hg]
    exact le_add_right (hT1 j hxA)
  have hxB := hG.reg_mem_annulus_succ hxj h1
  by_cases h2 : x ∈ tsupport (ψ j)
  · -- genuine mixing
    have hxS : x ∈ cutS ψ j := ⟨h2, fun h ↦ h1 (mem_interior_iff_mem_nhds.1 h)⟩
    have hg : rgrad (E := 𝔼 n) (glueLim V ψ u) x =
        rgrad (E := 𝔼 n) (fun y ↦ ψ j y * u j y + (1 - ψ j y) * u (j + 1) y) x := rgrad_congr hLF
    have key := norm_rgrad_glue_le (L := (L j : ℝ)) (hxφ j) (hxu j hxA) (hxu (j + 1) hxB)
      (hG.mem j x) (norm_rgrad_le_of_lipschitzWith' (n := n) (hG.lip j) x)
    rw [hg]
    have ha : 0 ≤ ψ j x * ‖rgrad (E := 𝔼 n) (u j) x‖ := mul_nonneg (hG.mem j x).1 (norm_nonneg _)
    have hb : 0 ≤ (1 - ψ j x) * ‖rgrad (E := 𝔼 n) (u (j + 1)) x‖ :=
      mul_nonneg (sub_nonneg.2 (hG.mem j x).2) (norm_nonneg _)
    have hc : 0 ≤ |u j x - u (j + 1) x| * (L j : ℝ) := mul_nonneg (abs_nonneg _) (L j).coe_nonneg
    refine (ENNReal.ofReal_le_ofReal key).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
    have e1 : ENNReal.ofReal (ψ j x * ‖rgrad (E := 𝔼 n) (u j) x‖) ≤
        ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u j) x‖ :=
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (hG.mem j x).2)
    have e2 : ENNReal.ofReal ((1 - ψ j x) * ‖rgrad (E := 𝔼 n) (u (j + 1)) x‖) ≤
        ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u (j + 1)) x‖ :=
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hG.mem j x).1]))
    have e3 : ENNReal.ofReal (|u j x - u (j + 1) x| * (L j : ℝ)) ≤
        ∑' i, (cutS ψ i).indicator (fun y ↦ (L i : ℝ≥0∞) * ‖u i y - u (i + 1) y‖ₑ) x := by
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum j)
      rw [indicator_of_mem hxS, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_coe_nnreal,
        Real.enorm_eq_ofReal_abs, mul_comm]
    have e12 : ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u j) x‖ +
        ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u (j + 1)) x‖ ≤
        ∑' i, (exhaustAnnulus V i).indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) y‖) x := by
      have := ENNReal.sum_le_tsum (s := ({j, j + 1} : Finset ℕ))
        (f := fun i ↦ (exhaustAnnulus V i).indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) y‖) x)
      rw [Finset.sum_pair (by omega)] at this
      rw [indicator_of_mem hxA, indicator_of_mem hxB] at this
      exact this
    calc _ ≤ (ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u j) x‖ +
          ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u (j + 1)) x‖) +
          ∑' i, (cutS ψ i).indicator (fun y ↦ (L i : ℝ≥0∞) * ‖u i y - u (i + 1) y‖ₑ) x :=
          add_le_add (add_le_add e1 e2) e3
      _ ≤ _ := add_le_add_left e12 _
  · have h0 : ψ j =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 h2
    have hg : rgrad (E := 𝔼 n) (glueLim V ψ u) x = rgrad (E := 𝔼 n) (u (j + 1)) x :=
      rgrad_congr (by filter_upwards [hLF, h0] with y hy hy0; rw [hy, hy0]; simp)
    rw [hg]
    exact le_add_right (hT1 (j + 1) hxB)

theorem lintegral_glueLim_le (hμ : IsRiemannianVolume n M μ)
    (hu : ∀ i, LocallyLipschitzOn (exhaustAnnulus V i) (u i)) :
    ∫⁻ x in ⋃ i, V i, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (glueLim V ψ u) x‖ ∂μ ≤
      ∑' i, ∫⁻ x in exhaustAnnulus V i, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) x‖ ∂μ +
        ∑' i, (L i : ℝ≥0∞) * ∫⁻ x in cutS ψ i, ‖u i x - u (i + 1) x‖ₑ ∂μ := by
  have hm1 : ∀ i, AEMeasurable ((exhaustAnnulus V i).indicator
      (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u i) y‖)) μ := fun i ↦
    (aestronglyMeasurable_norm_rgrad (n := n) (u i)).aemeasurable.ennreal_ofReal.indicator
      (isOpen_annulus hG i).measurableSet
  have hm2 : ∀ i, AEMeasurable ((cutS ψ i).indicator
      (fun y ↦ (L i : ℝ≥0∞) * ‖u i y - u (i + 1) y‖ₑ)) μ := fun i ↦ by
    refine (aemeasurable_indicator_iff (hG.isCompact_cutS i).measurableSet).2 ?_
    have hSi : cutS ψ i ⊆ exhaustAnnulus V i := (hG.cutS_subset_cutZ i).trans (hG.cutZ_subset_annulus i)
    have hSj : cutS ψ i ⊆ exhaustAnnulus V (i + 1) :=
      (hG.cutS_subset_cutZ_succ i).trans (hG.cutZ_subset_annulus (i + 1))
    have hui : AEMeasurable (u i) (μ.restrict (cutS ψ i)) :=
      ((hu i).continuousOn.mono hSi).aemeasurable (hG.isCompact_cutS i).measurableSet
    have huj : AEMeasurable (u (i + 1)) (μ.restrict (cutS ψ i)) :=
      ((hu (i + 1)).continuousOn.mono hSj).aemeasurable (hG.isCompact_cutS i).measurableSet
    exact (hui.sub huj).enorm.const_mul _
  refine (lintegral_mono_ae (ae_ofReal_norm_rgrad_glueLim_le hG hμ hu)).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_add_left' (AEMeasurable.ennreal_tsum hm1), lintegral_tsum hm1, lintegral_tsum hm2]
  refine add_le_add (le_of_eq (tsum_congr fun i ↦ ?_)) (le_of_eq (tsum_congr fun i ↦ ?_))
  · exact lintegral_indicator (isOpen_annulus hG i).measurableSet _
  · rw [lintegral_indicator (hG.isCompact_cutS i).measurableSet,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top]

theorem enorm_glueLim_sub_le {f : M → ℝ} {J : ℕ} {x : M} (hx : x ∈ V J) :
    ‖glueLim V ψ u x - f x‖ₑ ≤
      ∑ i ∈ Finset.range (J + 2), (cutZ ψ i).indicator (fun y ↦ ‖u i y - f y‖ₑ) x := by
  have hxU : ∃ i, x ∈ V i := ⟨J, hx⟩
  obtain ⟨j, hjJ, hxj, hj⟩ : ∃ j ≤ J, x ∈ V (j + 1) ∧ (j = 0 ∨ x ∉ V j) := by
    classical
    have h2 : x ∈ V (Nat.find hxU) := Nat.find_spec hxU
    have h3 : Nat.find hxU ≤ J := Nat.find_min' hxU hx
    rcases hi : Nat.find hxU with _ | j
    · exact ⟨0, Nat.zero_le _, hG.V_subset_succ 0 (hi ▸ h2), Or.inl rfl⟩
    · refine ⟨j, by omega, hi ▸ h2, Or.inr fun h ↦ ?_⟩
      have := Nat.find_min' hxU h
      omega
  have hLF := (hG.glueLim_eventuallyEq (u := u) hxj hj).self_of_nhds
  rw [hLF]
  have hid : ψ j x * u j x + (1 - ψ j x) * u (j + 1) x - f x =
      ψ j x * (u j x - f x) + (1 - ψ j x) * (u (j + 1) x - f x) := by ring
  rw [hid]
  have hone : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → ‖a‖ₑ ≤ 1 := fun a ha ↦ by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.2 (abs_le.2 ⟨by linarith [ha.1], ha.2⟩)
  have h1' : (1 - ψ j x) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (hG.mem j x).2, by linarith [(hG.mem j x).1]⟩
  have t1 : ‖ψ j x * (u j x - f x)‖ₑ ≤
      (cutZ ψ j).indicator (fun y ↦ ‖u j y - f y‖ₑ) x := by
    by_cases h0 : ψ j x = 0
    · rw [h0]; simp
    · have hxZ : x ∈ cutZ ψ j := ⟨subset_tsupport _ h0, fun h ↦ by
        rcases hj with rfl | hj
        · exact h
        · exact hj (hG.cutG_subset _ h)⟩
      rw [indicator_of_mem hxZ, enorm_mul]
      calc ‖ψ j x‖ₑ * ‖u j x - f x‖ₑ ≤ 1 * ‖u j x - f x‖ₑ := mul_le_mul' (hone _ (hG.mem j x)) le_rfl
        _ = _ := one_mul _
  have t2 : ‖(1 - ψ j x) * (u (j + 1) x - f x)‖ₑ ≤
      (cutZ ψ (j + 1)).indicator (fun y ↦ ‖u (j + 1) y - f y‖ₑ) x := by
    by_cases h0 : ψ j x = 1
    · rw [h0]; simp
    · have hxZ : x ∈ cutZ ψ (j + 1) := ⟨hG.closure_subset_tsupport (j + 1) (subset_closure hxj),
        fun h ↦ h0 (interior_subset h)⟩
      rw [indicator_of_mem hxZ, enorm_mul]
      calc ‖1 - ψ j x‖ₑ * ‖u (j + 1) x - f x‖ₑ ≤ 1 * ‖u (j + 1) x - f x‖ₑ :=
            mul_le_mul' (hone _ h1') le_rfl
        _ = _ := one_mul _
  refine (enorm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := ({j, j + 1} : Finset ℕ))
    (t := Finset.range (J + 2)) (f := fun i ↦ (cutZ ψ i).indicator (fun y ↦ ‖u i y - f y‖ₑ) x)
    (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; simp; omega)
    (fun _ _ _ ↦ bot_le)
  rwa [Finset.sum_pair (by omega)] at this

end GlueData

end Glue

end RicciGeometry
