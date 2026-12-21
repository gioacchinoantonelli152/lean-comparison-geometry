module

public import RicciGeometry.Analysis.EuclidH1Chain
public import RicciGeometry.Analysis.EuclidH1Test
public import RicciGeometry.Analysis.StrongMaxEuclidBarrier

/-!
# Sobolev comparison principle in Euclidean space

`euclid_weak_comparison`: if `f ∈ H¹_loc(U) ∩ C⁰(U)` is a weak subsolution of `div (A ∇ ·) = 0`
on the open `B` (`closure B ⊆ U` compact) and `f ≤ 0` on `frontier B`, then `f ≤ 0` on `B`.
The proof tests with `χ · Φ(f)` where `Φ` is a smooth nondecreasing step vanishing below
`f(y₀) / 2` (chain rule `hasWeakGradOn_comp_smooth`, nonnegative test extension, zero gradient).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section EuclidComparison

variable {n : ℕ}

/-- A smooth nondecreasing step: zero up to `m / 2`, equal to `1` at `m`, with bounded derivative. -/
theorem exists_smooth_step_cmp {m : ℝ} (hm : 0 < m) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t, t ≤ m / 2 → Φ t = 0) ∧ Φ m = 1 ∧ (∀ t, 0 ≤ Φ t) ∧
      (∀ t, 0 ≤ deriv Φ t) ∧ ∃ L : ℝ≥0, ∀ t, ‖deriv Φ t‖ ≤ L := by
  set Φ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - m / 2) / (m / 2)) with hΦdef
  have hm2 : 0 < m / 2 := by positivity
  have hcd : ContDiff ℝ ∞ Φ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const _))
  have hmono : Monotone Φ := fun a b hab ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hm2.le)
  have hlow : ∀ t, t ≤ m / 2 → Φ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hm2.le)
  have hhigh : ∀ t, m ≤ t → Φ t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ hm2]; linarith)
  have hd : Continuous (deriv Φ) := hcd.continuous_deriv (by simp)
  have hder0 : ∀ t, t ∉ Icc (m / 2) m → deriv Φ t = 0 := by
    intro t ht
    by_cases h1 : t < m / 2
    · have : Φ =ᶠ[𝓝 t] fun _ ↦ 0 :=
        (eventually_lt_nhds h1).mono fun s hs ↦ hlow s (le_of_lt hs)
      rw [this.deriv_eq]; simp
    · have h2 : m < t := by
        by_contra h2
        exact ht ⟨not_lt.1 h1, not_lt.1 h2⟩
      have : Φ =ᶠ[𝓝 t] fun _ ↦ 1 :=
        (eventually_gt_nhds h2).mono fun s hs ↦ hhigh s (le_of_lt hs)
      rw [this.deriv_eq]; simp
  have hcs : HasCompactSupport (deriv Φ) :=
    HasCompactSupport.intro (isCompact_Icc (a := m / 2) (b := m)) hder0
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support hcs
  refine ⟨Φ, hcd, hlow, ?_, fun t ↦ Real.smoothTransition.nonneg _, fun t ↦ ?_,
    ⟨C.toNNReal, fun t ↦ ?_⟩⟩
  · exact hhigh m le_rfl
  · have hd := ((hcd.differentiable (by simp)) t).hasDerivAt
    exact ge_of_tendsto hd.tendsto_slope_zero_right (eventually_nhdsWithin_of_forall fun s hs ↦ by
      simp only [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (le_of_lt (mem_Ioi.1 hs)))
        (sub_nonneg.2 (hmono (by linarith [mem_Ioi.1 hs]))))
  · exact (hC t).trans (Real.le_coe_toNNReal C)

/-- A weak gradient may be changed on a null set. -/
theorem hasWeakGradOn_congr_ae_zero {ψ : (𝔼 n) → ℝ} {Ψ : (𝔼 n) → 𝔼 n}
    (h : PDE.HasWeakGradOn univ ψ Ψ) (hz : Ψ =ᵐ[volume] 0) :
    PDE.HasWeakGradOn univ ψ (fun _ ↦ (0 : 𝔼 n)) := by
  intro v
  obtain ⟨h1, -, h3⟩ := h v
  refine ⟨h1, ?_, fun φ hφ ↦ ?_⟩
  · simp only [inner_zero_left]
    exact continuous_const.locallyIntegrable.locallyIntegrableOn _
  rw [h3 φ hφ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hz] with y hy
  simp [hy]

/-- `L²_loc` is stable under applying a continuous field of linear maps. -/
theorem memLpLoc_clm_apply {U : Set (𝔼 n)} {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)}
    (hA : ContinuousOn A U) {F : (𝔼 n) → 𝔼 n} (hF : MemLpLoc U 2 F) :
    MemLpLoc U 2 (fun y ↦ A y (F y)) := by
  intro K hKU hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hA.mono hKU)
  have hAm : AEStronglyMeasurable A (volume.restrict K) :=
    (hA.mono hKU).aestronglyMeasurable hK.measurableSet
  have hm : AEStronglyMeasurable (fun y ↦ A y (F y)) (volume.restrict K) :=
    ((ContinuousLinearMap.apply ℝ (𝔼 n)).flip.aestronglyMeasurable_comp₂ hAm
      (hF K hKU hK).aestronglyMeasurable)
  refine (hF K hKU hK).of_le_mul (c := C) hm ?_
  rw [ae_restrict_iff' hK.measurableSet]
  refine Eventually.of_forall fun y hy ↦ ?_
  exact ((A y).le_opNorm (F y)).trans (mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))

/-- Integrability of `⟪H, Ψ⟫` for `H ∈ L²(K)` and `Ψ ∈ L²` vanishing off the compact `K`. -/
theorem integrable_inner_of_vanishing {H Ψ : (𝔼 n) → 𝔼 n} {K : Set (𝔼 n)}
    (hH : MemLp H 2 (volume.restrict K)) (hΨ : MemLp Ψ 2) (hΨK : ∀ y ∉ K, Ψ y = 0) :
    Integrable (fun y ↦ ⟪H y, Ψ y⟫) := by
  have hΨ' : MemLp Ψ 2 (volume.restrict K) := hΨ.restrict K
  have h1 : Integrable (fun y ↦ ‖H y‖ * ‖Ψ y‖) (volume.restrict K) :=
    MemLp.integrable_mul (p := 2) (q := 2) hH.norm hΨ'.norm
  have h2 : Integrable (fun y ↦ ⟪H y, Ψ y⟫) (volume.restrict K) :=
    h1.mono' (hH.aestronglyMeasurable.inner hΨ'.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        simpa using norm_inner_le_norm (𝕜 := ℝ) (H y) (Ψ y))
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro y hy
  by_contra hyK
  exact hy (by simp [hΨK y hyK])

/-- **Sobolev comparison principle (Euclidean).** A continuous `H¹_loc` weak subsolution of
`div (A ∇ ·) = 0` on `B` (`closure B ⊆ U` compact) which is `≤ 0` on `frontier B` is `≤ 0`
on `B`. -/
theorem euclid_weak_comparison (hn : 1 ≤ n) {U : Set (𝔼 n)} (hU : IsOpen U)
    {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} (hA : ContinuousOn A U)
    (hApos : ∀ y ∈ U, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪A y ξ, ξ⟫)
    {f : (𝔼 n) → ℝ} {F : (𝔼 n) → 𝔼 n} (hF : PDE.HasWeakGradOn U f F) (hf2 : MemLpLoc U 2 f)
    (hF2 : MemLpLoc U 2 F) (hfc : ContinuousOn f U) {B : Set (𝔼 n)} (hB : IsOpen B)
    (hBc : IsCompact (closure B)) (hBU : closure B ⊆ U)
    (hsuper : ∀ ϑ, IsTestFunctionOn B ϑ → (∀ y, 0 ≤ ϑ y) → ∫ y, ⟪A y (F y), gradient ϑ y⟫ ≤ 0)
    (hfr : ∀ y ∈ frontier B, f y ≤ 0) : ∀ y ∈ B, f y ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y₀, hy₀B, hy₀⟩ := hcon
  have hBU' : B ⊆ U := subset_closure.trans hBU
  set m := f y₀ with hm
  obtain ⟨Φ, hΦ, hΦ0, hΦm, hΦnn, hΦ'nn, L, hL⟩ := exists_smooth_step_cmp hy₀
  -- the compact set `S = closure B ∩ {m/2 ≤ f}` inside `B`
  set S : Set (𝔼 n) := closure B ∩ f ⁻¹' Ici (m / 2) with hS
  have hSc : IsCompact S := hBc.of_isClosed_subset
    ((hfc.mono hBU).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
  have hSB : S ⊆ B := by
    rintro y ⟨hyc, hy⟩
    by_contra hyB
    have : y ∈ frontier B := ⟨hyc, by rwa [hB.interior_eq]⟩
    have := hfr y this
    have hy : m / 2 ≤ f y := hy
    linarith
  have hy₀S : y₀ ∈ S := ⟨subset_closure hy₀B, show m / 2 ≤ f y₀ by linarith⟩
  obtain ⟨χ0, hχ0, O, hO, hSO, hχ0O⟩ := exists_cutoff_near hB hSc hSB
  set χ : (𝔼 n) → ℝ := fun y ↦ χ0 y * χ0 y with hχdef
  have hχ : IsTestFunctionOn B χ := hχ0.mul_right hχ0.contDiff
  have hχnn : ∀ y, 0 ≤ χ y := fun y ↦ mul_self_nonneg _
  have hχO : ∀ y ∈ O, χ y = 1 := fun y hy ↦ by simp [hχdef, hχ0O y hy]
  have hKc : IsCompact (tsupport χ) := hχ.hasCompactSupport
  have hKB : tsupport χ ⊆ B := hχ.tsupport_subset
  have hχ0' : ∀ y, y ∉ tsupport χ → χ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  -- chain rule
  obtain ⟨hΦw, hΦ2, hΦF2⟩ := hasWeakGradOn_comp_smooth hU hF hf2 hF2 hΦ hL
  have hΦwB : ∀ v, HasWeakLineDerivOn B (fun y ↦ Φ (f y)) v
      (fun y ↦ ⟪deriv Φ (f y) • F y, v⟫) := fun v ↦ (hΦw v).mono hBU'
  set ψ : (𝔼 n) → ℝ := fun y ↦ χ y * Φ (f y) with hψdef
  set Ψ : (𝔼 n) → 𝔼 n := fun y ↦ χ y • (deriv Φ (f y) • F y) with hΨdef
  -- `Φ(f) ∇χ = 0`
  have hkey : ∀ y, Φ (f y) • gradient χ y = 0 := by
    intro y
    by_cases hyK : y ∈ tsupport χ
    · by_cases hfy : m / 2 ≤ f y
      · have hyS : y ∈ S := ⟨hKB.trans subset_closure hyK, hfy⟩
        have hnear : χ =ᶠ[𝓝 y] fun _ ↦ 1 :=
          Filter.mem_of_superset (hO.mem_nhds (hSO hyS)) fun z hz ↦ hχO z hz
        have : fderiv ℝ χ y = 0 := by rw [hnear.fderiv_eq]; simp
        simp [gradient, this]
      · rw [hΦ0 _ (not_le.1 hfy).le, zero_smul]
    · have : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ hyK
      simp [gradient, this]
  have hψ : PDE.HasWeakGradOn univ ψ Ψ := by
    intro v
    have h1 := (hΦwB v).mul_testFunction hχ
    have e : (fun y ↦ fderiv ℝ χ y v * Φ (f y) + χ y * ⟪deriv Φ (f y) • F y, v⟫) =
        fun y ↦ ⟪Ψ y, v⟫ := by
      funext y
      have h2 := congrArg (fun w ↦ ⟪w, v⟫) (hkey y)
      simp only [inner_smul_left, inner_zero_left, gradient, InnerProductSpace.toDual_symm_apply,
        conj_trivial] at h2
      simp only [hΨdef, inner_smul_left, conj_trivial]
      rw [mul_comm (fderiv ℝ χ y v), h2, zero_add]
    rw [e] at h1
    exact h1
  -- integrability / membership
  obtain ⟨C1, hC1⟩ := hχ.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  have hKU : tsupport χ ⊆ U := hKB.trans hBU'
  have hψK : ∀ y ∉ tsupport χ, ψ y = 0 := fun y hy ↦ by simp [hψdef, hχ0' y hy]
  have hΨK : ∀ y ∉ tsupport χ, Ψ y = 0 := fun y hy ↦ by simp [hΨdef, hχ0' y hy]
  have hψ2 : MemLp ψ 2 :=
    memLp_of_vanishing_aux hKc
      (memLp_smul_bdd_left (hΦ2 _ hKU hKc) hχ.continuous.aestronglyMeasurable hC1) hψK
  have hΨ2 : MemLp Ψ 2 :=
    memLp_of_vanishing_aux hKc
      (memLp_smul_bdd_left (hΦF2 _ hKU hKc) hχ.continuous.aestronglyMeasurable hC1) hΨK
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ mul_nonneg (hχnn y) (hΦnn _)
  have hH : MemLpLoc B 2 (fun y ↦ -(A y (F y))) := fun K hKB' hK ↦
    (memLpLoc_clm_apply hA hF2 K (hKB'.trans hBU') hK).neg
  have hpos : ∀ φ, IsTestFunctionOn B φ → (∀ y, 0 ≤ φ y) →
      0 ≤ ∫ y, ⟪-(A y (F y)), gradient φ y⟫ := fun φ hφ hφ0 ↦ by
    simp only [inner_neg_left, integral_neg]
    linarith [hsuper φ hφ hφ0]
  have hmain := integral_inner_nonneg_of_hasWeakGradOn hB hH hpos hψ hψ2 hΨ2 hψ0 hKc hKB hψK hΨK
  set I : (𝔼 n) → ℝ := fun y ↦ χ y * (deriv Φ (f y) * ⟪A y (F y), F y⟫) with hIdef
  have hIeq : ∀ y, ⟪-(A y (F y)), Ψ y⟫ = -I y := fun y ↦ by
    simp [hΨdef, hIdef, inner_neg_left, inner_smul_right]
  have hint : Integrable (fun y ↦ ⟪-(A y (F y)), Ψ y⟫) :=
    integrable_inner_of_vanishing (hH _ hKB hKc) hΨ2 hΨK
  have hIint : Integrable I := by
    have := hint.neg
    simpa [hIeq] using this
  have hI0 : ∀ y, 0 ≤ I y := fun y ↦ by
    by_cases hχy : χ y = 0
    · simp [hIdef, hχy]
    · have hyU : y ∈ U := hKU (subset_tsupport _ hχy)
      have hq : 0 ≤ ⟪A y (F y), F y⟫ := by
        by_cases hFy : F y = 0
        · simp [hFy]
        · exact (hApos y hyU _ hFy).le
      exact mul_nonneg (hχnn y) (mul_nonneg (hΦ'nn _) hq)
  have hIle : ∫ y, I y ≤ 0 := by
    have e : ∫ y, ⟪-(A y (F y)), Ψ y⟫ = -∫ y, I y := by
      simp_rw [hIeq]; exact integral_neg _
    linarith
  have hIz : ∫ y, I y = 0 := le_antisymm hIle (integral_nonneg hI0)
  have hae : I =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hI0 hIint).1 hIz
  have hΨae : Ψ =ᵐ[volume] 0 := by
    filter_upwards [hae] with y hy
    by_cases hχy : χ y = 0
    · simp [hΨdef, hχy]
    · have hyU : y ∈ U := hKU (subset_tsupport _ hχy)
      have hy' : deriv Φ (f y) * ⟪A y (F y), F y⟫ = 0 := by
        have : χ y * (deriv Φ (f y) * ⟪A y (F y), F y⟫) = 0 := hy
        exact (mul_eq_zero.1 this).resolve_left hχy
      rcases mul_eq_zero.1 hy' with h0 | h0
      · simp [hΨdef, h0]
      · have hFy : F y = 0 := by
          by_contra hFy
          exact (hApos y hyU _ hFy).ne' h0
        simp [hΨdef, hFy]
  have hψae : ψ =ᵐ[volume] 0 :=
    ae_eq_zero_of_hasWeakGradOn_zero hn (hasWeakGradOn_congr_ae_zero hψ hΨae) hψ2 hKc hψK
  have hψc : ContinuousOn ψ B :=
    hχ.continuous.continuousOn.mul (hΦ.continuous.comp_continuousOn (hfc.mono hBU'))
  have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hψae) hB hψc continuousOn_const
  have h1 := heq hy₀B
  have hχy₀ : χ y₀ = 1 := hχO y₀ (hSO hy₀S)
  simp only [hψdef, hχy₀, one_mul, Pi.zero_apply] at h1
  rw [← hm, hΦm] at h1
  exact one_ne_zero h1

end EuclidComparison

end RicciGeometry
