module

public import IntermediateCurvature.PDE.H2Aux

/-!
# Uniform bounds for difference quotients of weak solutions

Abstract (set-level) pieces of the `H²` step, stated for global `L²` localisations `ut, Gt, Ft` of
`u, ∇u, F` (the geometry is handled in `PDE/H2.lean`):

* `caccioppoli_slope`: the difference quotient `D_s ut` solves a translated equation on `O3` and
  satisfies the Caccioppoli bound.
* `integral_sq_indicator_slope_le`: `∫_{K3} (D_s ut)² ≤ ‖∂_v (χ u)‖₂²` (forward difference-quotient
  bound for `χ u`).
* `integral_norm_sq_Fd_le`: the right-hand side `F_s = D_s F - (D_s A) G` is bounded in `L²(K3)`.
* `slope_bound_of_uniform`: a uniform bound on `∫ η² ‖D_s Gt‖²` gives the hypothesis of the
  converse difference-quotient lemma (via the translation identity).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gradient_eq_zero_of_notMem_tsupport [CompleteSpace V] {φ : V → ℝ} {x : V}
    (hx : x ∉ tsupport φ) : gradient φ x = 0 := by
  simp [gradient, fderiv_of_notMem_tsupport ℝ hx]

theorem memLp_restrict_clm_apply {S : Set V} (hS : IsCompact S) {B : V → V →L[ℝ] V}
    (hBc : ContinuousOn B S) {Λ : ℝ} (hB : ∀ x ∈ S, ‖B x‖ ≤ Λ) {X : V → V} (hX : MemLp X 2) :
    MemLp (fun x ↦ B x (X x)) 2 (volume.restrict S) := by
  refine ((hX.restrict S).norm.const_mul Λ).of_le ?_ ?_
  · exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.comp_aestronglyMeasurable
      ((hBc.aestronglyMeasurable hS.measurableSet).prodMk hX.aestronglyMeasurable.restrict)
  · refine (ae_restrict_iff' hS.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    calc ‖B x (X x)‖ ≤ ‖B x‖ * ‖X x‖ := (B x).le_opNorm _
      _ ≤ |Λ| * ‖X x‖ := mul_le_mul_of_nonneg_right ((hB x hx).trans (le_abs_self Λ))
          (norm_nonneg _)
      _ = |Λ * ‖X x‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg (X x))]

theorem memLp_indicator_of_restrict {F : Type*} [NormedAddCommGroup F] {S : Set V}
    (hS : IsCompact S) {f : V → F} (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (S.indicator f) 2 :=
  (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 hf

/-- Caccioppoli bound for the difference quotient of a weak solution. -/
theorem caccioppoli_slope {K3 S O3 O4 : Set V} (hK3 : IsCompact K3) (hO3 : IsOpen O3)
    (hO3K3 : O3 ⊆ K3) (hO3O4 : O3 ⊆ O4) (hK3S : K3 ⊆ S)
    {A : V → V →L[ℝ] V} {Λ lam M : ℝ} (hlam : 0 < lam) (hAc : ContinuousOn A S)
    (hΛ : ∀ x ∈ S, ‖A x‖ ≤ Λ) (hlamK : ∀ x ∈ S, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {ut : V → ℝ} {Gt Ft : V → V} (hut : MemLp ut 2) (hGt : MemLp Gt 2) (hFt : MemLp Ft 2)
    (hGtgrad : HasWeakGradOn O4 ut Gt)
    (hE0 : ∀ ψ, IsTestFunctionOn O4 ψ →
      ∫ x, ⟪S.indicator (fun y ↦ A y (Gt y)) x - Ft x, gradient ψ x⟫ = 0)
    {η : V → ℝ} (hη : IsTestFunctionOn O3 η) (hηabs : ∀ x, |η x| ≤ 1)
    (hM : ∀ x, ‖fderiv ℝ η x‖ ≤ M) {v : V} {s : ℝ}
    (hsh3 : ∀ x ∈ K3, x + s • v ∈ S) (hsho : ∀ x ∈ O3, x + s • v ∈ O4) (hSc : IsCompact S) :
    ∫ x, η x ^ 2 * ‖K3.indicator (fun x ↦ s⁻¹ • (Gt (x + s • v) - Gt x)) x‖ ^ 2 ≤
      2 * (M + 1 / lam + 4 * Λ ^ 2 * M ^ 2 / lam) / lam *
        ∫ x, ((K3.indicator (fun x ↦ (ut (x + s • v) - ut x) / s) x) ^ 2 +
          ‖K3.indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
            (s⁻¹ • (A (x + s • v) - A x)) (Gt x)) x‖ ^ 2) := by
  set a := s • v with ha_def
  have hcontA : ContinuousOn (fun x ↦ A (x + a)) K3 :=
    hAc.comp (continuousOn_id.add continuousOn_const) fun x hx ↦ hsh3 x hx
  have hms : NullMeasurableSet K3 volume := hK3.measurableSet.nullMeasurableSet
  have hw : HasWeakGradOn O3 (K3.indicator (fun x ↦ (ut (x + a) - ut x) / s))
      (K3.indicator (fun x ↦ s⁻¹ • (Gt (x + a) - Gt x))) := by
    intro e
    have h1 := (hGtgrad e).slope hut (hGt.inner_const e) hO3O4 hsho s
    refine h1.congr_ae hO3 (Eventually.of_forall fun x hx ↦ ?_)
      (Eventually.of_forall fun x hx ↦ ?_)
    · simp [indicator_of_mem (hO3K3 hx)]
    · simp only [indicator_of_mem (hO3K3 hx), real_inner_smul_left, inner_sub_left]
      rw [div_eq_inv_mul]
  have hslopeG : MemLp (fun x ↦ s⁻¹ • (Gt (x + a) - Gt x)) 2 :=
    ((memLp_comp_add hGt a).sub hGt).const_smul s⁻¹
  have hw2 := (memLp_slope hut a s).indicator hms
  have hW2 := hslopeG.indicator hms
  have hF2 : MemLp (K3.indicator (fun x ↦ s⁻¹ • (Ft (x + a) - Ft x) -
      (s⁻¹ • (A (x + a) - A x)) (Gt x))) 2 := by
    refine memLp_indicator_of_restrict hK3 (MemLp.sub ?_ ?_)
    · exact (((memLp_comp_add hFt a).sub hFt).const_smul s⁻¹).restrict _
    · refine memLp_restrict_clm_apply hK3 (B := fun x ↦ s⁻¹ • (A (x + a) - A x))
        (Λ := |s⁻¹| * (Λ + Λ)) ?_ (fun x hx ↦ ?_) hGt
      · exact (hcontA.sub (hAc.mono hK3S)).const_smul s⁻¹
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hΛ _ (hsh3 x hx)) (hΛ x (hK3S hx)))) (abs_nonneg _)
  have hBW : MemLp (fun x ↦ A (x + a) (K3.indicator (fun x ↦ s⁻¹ • (Gt (x + a) - Gt x)) x)) 2 := by
    have e : (fun x ↦ A (x + a) (K3.indicator (fun x ↦ s⁻¹ • (Gt (x + a) - Gt x)) x)) =
        K3.indicator (fun x ↦ A (x + a) (s⁻¹ • (Gt (x + a) - Gt x))) := by
      funext x
      by_cases hx : x ∈ K3
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    rw [e]
    exact memLp_indicator_of_restrict hK3
      (memLp_restrict_clm_apply hK3 hcontA (fun x hx ↦ hΛ _ (hsh3 x hx)) hslopeG)
  set Ht : V → V := fun x ↦ S.indicator (fun y ↦ A y (Gt y)) x - Ft x with hHt_def
  have hHt : MemLp Ht 2 :=
    (memLp_indicator_of_restrict hSc (memLp_restrict_clm_apply hSc hAc hΛ hGt)).sub hFt
  have heq' : ∀ φ, IsTestFunctionOn O3 φ →
      ∫ x, ⟪A (x + a) (K3.indicator (fun x ↦ s⁻¹ • (Gt (x + a) - Gt x)) x) -
        K3.indicator (fun x ↦ s⁻¹ • (Ft (x + a) - Ft x) -
          (s⁻¹ • (A (x + a) - A x)) (Gt x)) x, gradient φ x⟫ = 0 := by
    intro φ hφ
    have hB := integral_inner_sub_comp_add_eq_zero hHt hE0 hO3O4 hsho hφ
    have e : ∀ x, ⟪A (x + a) (K3.indicator (fun x ↦ s⁻¹ • (Gt (x + a) - Gt x)) x) -
        K3.indicator (fun x ↦ s⁻¹ • (Ft (x + a) - Ft x) -
          (s⁻¹ • (A (x + a) - A x)) (Gt x)) x, gradient φ x⟫ =
        s⁻¹ * ⟪Ht (x + a) - Ht x, gradient φ x⟫ := by
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hx3 : x ∈ K3 := hO3K3 (hφ.2.2 hx)
        have hxa : x + s • v ∈ S := hsh3 x hx3
        have hxS : x ∈ S := hK3S hx3
        rw [← real_inner_smul_left]
        congr 1
        simp only [hHt_def, indicator_of_mem hx3, indicator_of_mem hxa, indicator_of_mem hxS,
          ha_def, map_smul, map_sub, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, smul_sub]
        abel
      · simp [gradient_eq_zero_of_notMem_tsupport hx]
    simp_rw [e]
    rw [integral_const_mul, hB, mul_zero]
  exact caccioppoli hO3 hη hηabs hM hlam (B := fun x ↦ A (x + a)) (Λ := Λ)
    (fun x hx ξ ↦ hlamK _ (hsh3 x (hO3K3 (hη.2.2 hx))) ξ)
    (fun x hx ↦ hΛ _ (hsh3 x (hO3K3 (hη.2.2 hx)))) hw hw2 hW2 hF2 hBW heq'

/-- `∫_{K3} (D_s ut)² ≤ ‖∂_v (χ u)‖₂²` (R4a for `χ u`, `χ = 1` and `ut = u` near `K3`). -/
theorem integral_sq_indicator_slope_le {K3 S : Set V} {ut u χ g : V → ℝ} {v : V} {s : ℝ}
    (hs : s ≠ 0) (hK3S : K3 ⊆ S) (hsh3 : ∀ x ∈ K3, x + s • v ∈ S)
    (hutS : ∀ x ∈ S, ut x = u x) (hχ1 : ∀ x ∈ S, χ x = 1) (hK3 : MeasurableSet K3)
    (hut : MemLp ut 2) (hχu : HasWeakLineDerivOn univ (fun x ↦ χ x * u x) v g)
    (hχu2 : MemLp (fun x ↦ χ x * u x) 2) (hg2 : MemLp g 2) :
    ∫ x, (K3.indicator (fun x ↦ (ut (x + s • v) - ut x) / s) x) ^ 2 ≤
      (eLpNorm g 2).toReal ^ 2 := by
  have hsl : MemLp (fun x ↦ (χ (x + s • v) * u (x + s • v) - χ x * u x) / s) 2 :=
    memLp_slope hχu2 (s • v) s
  have hw2 : MemLp (K3.indicator (fun x ↦ (ut (x + s • v) - ut x) / s)) 2 :=
    (memLp_slope hut (s • v) s).indicator hK3.nullMeasurableSet
  have hcu : (eLpNorm (fun x ↦ (χ (x + s • v) * u (x + s • v) - χ x * u x) / s) 2).toReal ≤
      (eLpNorm g 2).toReal := eLpNorm_slope_le hχu hχu2 hg2 hs
  have h2 : ∫ x, ((χ (x + s • v) * u (x + s • v) - χ x * u x) / s) ^ 2 =
      (eLpNorm (fun x ↦ (χ (x + s • v) * u (x + s • v) - χ x * u x) / s) 2).toReal ^ 2 :=
    integral_sq_eq_eLpNorm_sq hsl
  have h3 : (eLpNorm (fun x ↦ (χ (x + s • v) * u (x + s • v) - χ x * u x) / s) 2).toReal ^ 2 ≤
      (eLpNorm g 2).toReal ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hcu 2
  have h1 : ∫ x, (K3.indicator (fun x ↦ (ut (x + s • v) - ut x) / s) x) ^ 2 ≤
      ∫ x, ((χ (x + s • v) * u (x + s • v) - χ x * u x) / s) ^ 2 := by
    refine integral_mono hw2.integrable_sq hsl.integrable_sq fun x ↦ ?_
    by_cases hx : x ∈ K3
    · have hxS := hK3S hx
      have hxa := hsh3 x hx
      simp only [indicator_of_mem hx, hutS _ hxS, hutS _ hxa, hχ1 _ hxS, hχ1 _ hxa, one_mul,
        le_refl]
    · rw [indicator_of_notMem hx, zero_pow two_ne_zero]
      positivity
  linarith

/-- `L²(K3)` bound for `F_s = D_s F - (D_s A) G`. -/
theorem integral_norm_sq_Fd_le {K3 : Set V} (hK3 : MeasurableSet K3) {A : V → V →L[ℝ] V}
    {L : ℝ} {Ft Gt : V → V} (hFt : MemLp Ft 2) (hGt : MemLp Gt 2) {v : V} {s : ℝ}
    (hLip : ∀ x ∈ K3, ‖A (x + s • v) - A x‖ ≤ L * ‖s • v‖) (hs : s ≠ 0)
    (hF2 : MemLp (K3.indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
      (s⁻¹ • (A (x + s • v) - A x)) (Gt x))) 2)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {c : ι → ℝ}
    (hc : ∀ i, ∫ x, (K3.indicator (fun x ↦ (⟪Ft (x + s • v), b i⟫ - ⟪Ft x, b i⟫) / s) x) ^ 2
      ≤ c i ^ 2) :
    ∫ x, ‖K3.indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
      (s⁻¹ • (A (x + s • v) - A x)) (Gt x)) x‖ ^ 2 ≤
      2 * (∑ i, c i ^ 2) + 2 * (L * ‖v‖) ^ 2 * ∫ x, ‖Gt x‖ ^ 2 := by
  set DF : ι → V → ℝ := fun i ↦ K3.indicator (fun x ↦ (⟪Ft (x + s • v), b i⟫ - ⟪Ft x, b i⟫) / s)
    with hDF_def
  have hDF : ∀ i, MemLp (DF i) 2 := fun i ↦
    (memLp_slope (hFt.inner_const (b i)) (s • v) s).indicator (μ := volume)
      hK3.nullMeasurableSet
  have hpt : ∀ x, ‖K3.indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
      (s⁻¹ • (A (x + s • v) - A x)) (Gt x)) x‖ ^ 2 ≤
        2 * (∑ i, DF i x ^ 2) + 2 * ((L * ‖v‖) ^ 2 * ‖Gt x‖ ^ 2) := by
    intro x
    by_cases hx : x ∈ K3
    · set P1 := s⁻¹ • (Ft (x + s • v) - Ft x) with hP1
      set P2 := (s⁻¹ • (A (x + s • v) - A x)) (Gt x) with hP2
      rw [indicator_of_mem hx]
      have h1 : ‖P1‖ ^ 2 = ∑ i, DF i x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner P1 P1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm P1 (b i), ← sq]
        congr 1
        simp only [hP1, hDF_def, indicator_of_mem hx, real_inner_smul_left, inner_sub_left]
        rw [div_eq_inv_mul]
      have h2 : ‖P2‖ ≤ L * ‖v‖ * ‖Gt x‖ := by
        calc ‖P2‖ ≤ ‖s⁻¹ • (A (x + s • v) - A x)‖ * ‖Gt x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ |s|⁻¹ * (L * (|s| * ‖v‖)) * ‖Gt x‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv]
              gcongr
              have := hLip x hx
              rwa [norm_smul, Real.norm_eq_abs] at this
          _ = L * ‖v‖ * ‖Gt x‖ := by
              field_simp [abs_ne_zero.2 hs]
      have h2' : ‖P2‖ ^ 2 ≤ (L * ‖v‖) ^ 2 * ‖Gt x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h3 : ‖P1 - P2‖ ^ 2 ≤ 2 * ‖P1‖ ^ 2 + 2 * ‖P2‖ ^ 2 := by
        nlinarith [norm_sub_le P1 P2, norm_nonneg P1, norm_nonneg P2,
          norm_nonneg (P1 - P2), sq_nonneg (‖P1‖ - ‖P2‖)]
      linarith
    · rw [indicator_of_notMem hx, norm_zero]
      have : 0 ≤ ∑ i, DF i x ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have : 0 ≤ (L * ‖v‖) ^ 2 * ‖Gt x‖ ^ 2 := by positivity
      nlinarith
  have iS : Integrable (fun x ↦ ∑ i, DF i x ^ 2) :=
    integrable_finsetSum _ fun i _ ↦ (hDF i).integrable_sq
  have k1 : ∫ x, ‖K3.indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
      (s⁻¹ • (A (x + s • v) - A x)) (Gt x)) x‖ ^ 2 ≤
      ∫ x, (2 * (∑ i, DF i x ^ 2) + 2 * ((L * ‖v‖) ^ 2 * ‖Gt x‖ ^ 2)) :=
    integral_mono hF2.norm.integrable_sq
      ((iS.const_mul 2).add ((hGt.norm.integrable_sq.const_mul ((L * ‖v‖) ^ 2)).const_mul 2)) hpt
  have k2a : ∫ x, ∑ i, DF i x ^ 2 = ∑ i, ∫ x, DF i x ^ 2 :=
    integral_finsetSum _ fun i _ ↦ (hDF i).integrable_sq
  have k2 : ∫ x, (2 * (∑ i, DF i x ^ 2) + 2 * ((L * ‖v‖) ^ 2 * ‖Gt x‖ ^ 2)) =
      2 * (∫ x, ∑ i, DF i x ^ 2) + 2 * ((L * ‖v‖) ^ 2 * ∫ x, ‖Gt x‖ ^ 2) := by
    rw [integral_add (iS.const_mul 2)
      ((hGt.norm.integrable_sq.const_mul ((L * ‖v‖) ^ 2)).const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have k3 : ∑ i, ∫ x, DF i x ^ 2 ≤ ∑ i, c i ^ 2 := Finset.sum_le_sum fun i _ ↦ hc i
  have k4 : (2 : ℝ) * ((L * ‖v‖) ^ 2 * ∫ x, ‖Gt x‖ ^ 2) =
      2 * (L * ‖v‖) ^ 2 * ∫ x, ‖Gt x‖ ^ 2 := by ring
  linarith

/-- A uniform bound on `∫ η² ‖D_s Gt‖²` yields the slope bound needed by
`exists_hasWeakLineDerivOn_of_slope_bound`. -/
theorem slope_bound_of_uniform {U K3 S : Set V} {d B : ℝ} (hd0 : 0 < d) (hUK3 : U ⊆ K3)
    (hUS : U ⊆ S) (hsh : ∀ y ∈ U, ∀ a : V, ‖a‖ < d → y + a ∈ S)
    {G Gt : V → V} (hGt : MemLp Gt 2) (hGtS : ∀ x ∈ S, Gt x = G x)
    {η : V → ℝ} (hηc : Continuous η) (hηabs : ∀ x, |η x| ≤ 1) (hη1 : ∀ x ∈ U, η x = 1)
    {v : V} (hK3 : MeasurableSet K3)
    (key : ∀ s : ℝ, s ≠ 0 → |s| * ‖v‖ < d →
      ∫ x, η x ^ 2 * ‖K3.indicator (fun x ↦ s⁻¹ • (Gt (x + s • v) - Gt x)) x‖ ^ 2 ≤ B)
    (e : V) {φ : V → ℝ} (hφ : IsTestFunctionOn U φ) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), |∫ x, ⟪G x, e⟫ * ((φ (x + h • v) - φ x) / h)| ≤
        ‖e‖ * Real.sqrt B * (eLpNorm φ 2 (volume.restrict U)).toReal := by
  have hφm : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| * ‖v‖ < d := by
    have t : Tendsto (fun h : ℝ ↦ |h| * ‖v‖) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun h : ℝ ↦ |h| * ‖v‖).tendsto' 0 0 (by simp)
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (t.eventually (gt_mem_nhds hd0))] with h h1 h2 using ⟨h1, h2⟩
  filter_upwards [hev] with h ⟨hh, hhv⟩
  set s := -h with hs_def
  have hs : s ≠ 0 := neg_ne_zero.2 hh
  have hsv : |s| * ‖v‖ < d := by rwa [hs_def, abs_neg]
  have hφU : ∀ x, φ x ≠ 0 → x ∈ U := fun x hx ↦ hφ.2.2 (subset_tsupport φ hx)
  have st1 : ∫ x, ⟪G x, e⟫ * ((φ (x + h • v) - φ x) / h) =
      ∫ x, ⟪Gt x, e⟫ * ((φ (x + h • v) - φ x) / h) := by
    congr 1; funext x
    by_cases hx : x ∈ S
    · rw [hGtS x hx]
    · have h1 : φ x = 0 := by
        by_contra h'; exact hx (hUS (hφU x h'))
      have h2 : φ (x + h • v) = 0 := by
        by_contra h'
        have := hsh _ (hφU _ h') (-(h • v))
          (by rw [norm_neg, norm_smul, Real.norm_eq_abs]; exact hhv)
        rw [add_neg_cancel_right] at this
        exact hx this
      simp [h1, h2]
  rw [st1, integral_mul_slope_eq_neg (hGt.inner_const e) hφ.1 hφ.2.1 v h, abs_neg]
  set W := K3.indicator (fun x ↦ s⁻¹ • (Gt (x + s • v) - Gt x)) with hW_def
  have st3 : ∫ x, (⟪Gt (x + (-h) • v), e⟫ - ⟪Gt x, e⟫) / (-h) * φ x =
      ∫ x, (η x * ⟪W x, e⟫) * φ x := by
    congr 1; funext x
    by_cases hx : φ x = 0
    · simp [hx]
    · have hx1 := hφU x hx
      rw [hη1 x hx1, one_mul]
      simp only [hW_def, indicator_of_mem (hUK3 hx1), real_inner_smul_left, inner_sub_left,
        hs_def]
      rw [div_eq_inv_mul]
  rw [st3]
  have hWe : MemLp W 2 :=
    (((memLp_comp_add hGt (s • v)).sub hGt).const_smul s⁻¹).indicator (μ := volume)
      hK3.nullMeasurableSet
  have hWi : MemLp (fun x ↦ ⟪W x, e⟫) 2 := hWe.inner_const e
  have hm : MemLp (fun x ↦ η x * ⟪W x, e⟫) 2 := by
    refine hWi.of_le (hηc.aestronglyMeasurable.mul hWi.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hηabs x)
  have hsq : ∫ x, (η x * ⟪W x, e⟫) ^ 2 ≤ ‖e‖ ^ 2 * B := by
    have iE : Integrable (fun x ↦ η x ^ 2 * ‖W x‖ ^ 2) := by
      refine (hWe.norm.integrable_sq).bdd_mul (c := 1)
        ((hηc.pow 2).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hηabs x)
    have j1 : ∫ x, (η x * ⟪W x, e⟫) ^ 2 ≤ ∫ x, ‖e‖ ^ 2 * (η x ^ 2 * ‖W x‖ ^ 2) := by
      refine integral_mono hm.integrable_sq (iE.const_mul _) fun x ↦ ?_
      have hi : ⟪W x, e⟫ ^ 2 ≤ (‖W x‖ * ‖e‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have hη2 : 0 ≤ η x ^ 2 := sq_nonneg _
      show (η x * ⟪W x, e⟫) ^ 2 ≤ ‖e‖ ^ 2 * (η x ^ 2 * ‖W x‖ ^ 2)
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hi hη2]
    have j2 : ∫ x, ‖e‖ ^ 2 * (η x ^ 2 * ‖W x‖ ^ 2) = ‖e‖ ^ 2 * ∫ x, η x ^ 2 * ‖W x‖ ^ 2 :=
      integral_const_mul _ _
    have j3 : ‖e‖ ^ 2 * ∫ x, η x ^ 2 * ‖W x‖ ^ 2 ≤ ‖e‖ ^ 2 * B :=
      mul_le_mul_of_nonneg_left (key s hs hsv) (sq_nonneg _)
    linarith
  have hnorm : (eLpNorm φ 2 (volume.restrict U)).toReal = (eLpNorm φ 2).toReal := by
    rw [eLpNorm_restrict_eq_of_support_subset hφ.continuous.aestronglyMeasurable
      ((subset_tsupport φ).trans hφ.2.2)]
  rw [hnorm]
  have l1 : |∫ x, η x * ⟪W x, e⟫ * φ x| ≤
      Real.sqrt (∫ x, (η x * ⟪W x, e⟫) ^ 2) * (eLpNorm φ 2).toReal :=
    abs_integral_mul_le_sqrt hm hφm
  have l2 : Real.sqrt (∫ x, (η x * ⟪W x, e⟫) ^ 2) ≤ ‖e‖ * Real.sqrt B := by
    rw [← Real.sqrt_sq (norm_nonneg e), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  exact l1.trans (mul_le_mul_of_nonneg_right l2 ENNReal.toReal_nonneg)

/-- `F_s = D_s F - (D_s A) G`, localised to `K3`, is in `L²`. -/
theorem memLp_indicator_Fd {K3 S : Set V} (hK3 : IsCompact K3) (hK3S : K3 ⊆ S)
    {A : V → V →L[ℝ] V} {Λ : ℝ} (hAc : ContinuousOn A S) (hΛ : ∀ x ∈ S, ‖A x‖ ≤ Λ)
    {Ft Gt : V → V} (hFt : MemLp Ft 2) (hGt : MemLp Gt 2) {v : V} {s : ℝ}
    (hsh3 : ∀ x ∈ K3, x + s • v ∈ S) :
    MemLp (K3.indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
      (s⁻¹ • (A (x + s • v) - A x)) (Gt x))) 2 := by
  have hcontA : ContinuousOn (fun x ↦ A (x + s • v)) K3 :=
    hAc.comp (continuousOn_id.add continuousOn_const) fun x hx ↦ hsh3 x hx
  refine memLp_indicator_of_restrict hK3 (MemLp.sub ?_ ?_)
  · exact (((memLp_comp_add hFt (s • v)).sub hFt).const_smul s⁻¹).restrict _
  · refine memLp_restrict_clm_apply hK3 (B := fun x ↦ s⁻¹ • (A (x + s • v) - A x))
      (Λ := |s⁻¹| * (Λ + Λ)) ?_ (fun x hx ↦ ?_) hGt
    · exact (hcontA.sub (hAc.mono hK3S)).const_smul s⁻¹
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hΛ _ (hsh3 x hx)) (hΛ x (hK3S hx)))) (abs_nonneg _)

end IntermediateCurvature.PDE
