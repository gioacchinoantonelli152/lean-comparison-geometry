module

public import IntermediateCurvature.PDE.H2Slope

/-!
# Interior `H²` regularity for `div (A ∇u) = div F`

`IsWeakSolutionDivOn Ω A F u G`: `u ∈ H¹_loc(Ω)` with weak gradient `G`, `F ∈ L²_loc(Ω)`, and
`∫ ⟪A G - F, ∇φ⟫ = 0` for all test functions `φ` on `Ω`.

`IsWeakSolutionDivOn.exists_hasWeakLineDerivOn_grad`: if `A` is `C¹` on `Ω` and elliptic on compact
subsets, and the components of `F` have `L²_loc` weak derivatives in direction `v`, then every
component `⟪G, e⟫` of the gradient has an `L²_loc` weak derivative in direction `v`.

Proof (Nirenberg). Fix a compact `K ⊆ Ω`. For small `s ≠ 0`, the difference quotient
`w = D_s u` (direction `v`) solves `div (A(· + s v) ∇w) = div F_s` with
`F_s = D_s F - (D_s A) G` on a neighbourhood of `K` (translate the equation), so the Caccioppoli
inequality bounds `∫ η² ‖D_s G‖²` by `∫ w² + ‖F_s‖²`, which is bounded uniformly in `s` by the
forward difference-quotient bound (applied to `χ u`, `χ F`) and the Lipschitz bound of `A`.
The translation identity then gives the hypothesis of the converse difference-quotient lemma,
and the local derivatives are glued (`exists_hasWeakLineDerivOn_of_forall_isCompact`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `u ∈ H¹_loc(Ω)` with weak gradient `G` is a weak solution of `div (A ∇u) = div F` on `Ω`. -/
def IsWeakSolutionDivOn (Ω : Set V) (A : V → V →L[ℝ] V) (F : V → V) (u : V → ℝ) (G : V → V) :
    Prop :=
  HasWeakGradOn Ω u G ∧ MemLpLoc Ω 2 u ∧ MemLpLoc Ω 2 G ∧ MemLpLoc Ω 2 F ∧
    ∀ φ : V → ℝ, IsTestFunctionOn Ω φ → ∫ x, ⟪A x (G x) - F x, gradient φ x⟫ = 0

/-- **Uniform difference-quotient bound** near a compact set (the core of the `H²` step). -/
theorem IsWeakSolutionDivOn.slope_bound {Ω : Set V} (hΩ : IsOpen Ω) {A : V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ 1 A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {F : V → V} {u : V → ℝ} {G : V → V} (hu : IsWeakSolutionDivOn Ω A F u G) (v : V)
    (hF : ∀ e, ∃ g, HasWeakLineDerivOn Ω (fun x ↦ ⟪F x, e⟫) v g ∧ MemLpLoc Ω 2 g)
    {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ ∀ e : V, ∃ C, ∀ φ, IsTestFunctionOn U φ →
      ∀ᶠ h in 𝓝[≠] (0 : ℝ), |∫ x, ⟪G x, e⟫ * ((φ (x + h • v) - φ x) / h)| ≤
        C * (eLpNorm φ 2 (volume.restrict U)).toReal := by
  obtain ⟨hG, huL, hGL, hFL, heq⟩ := hu
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set d := δ / 6 with hd
  have hd0 : 0 < d := by positivity
  -- the nested neighbourhoods
  set Kc : ℝ → Set V := fun j ↦ cthickening (j * d) K with hKc
  set Ko : ℝ → Set V := fun j ↦ thickening (j * d) K with hKo
  have Kc_cpt : ∀ j, IsCompact (Kc j) := fun j ↦ hK.cthickening
  have Ko_open : ∀ j, IsOpen (Ko j) := fun j ↦ isOpen_thickening
  have Kc_mono : ∀ i j : ℝ, i ≤ j → Kc i ⊆ Kc j := fun i j hij ↦
    cthickening_mono (mul_le_mul_of_nonneg_right hij hd0.le) K
  have Kc6 : Kc 6 ⊆ Ω := by
    have : (6 : ℝ) * d = δ := by rw [hd]; ring
    simpa only [hKc, this] using hδΩ
  have Ko_sub : ∀ j, Ko j ⊆ Kc j := fun j ↦ thickening_subset_cthickening _ _
  have Kc_sub_Ko : ∀ i j : ℝ, 0 ≤ i → i < j → Kc i ⊆ Ko j := fun i j hi hij ↦
    cthickening_subset_thickening' (mul_pos (lt_of_le_of_lt hi hij) hd0) (by nlinarith) K
  have hcc : ∀ i j : ℝ, 0 ≤ i → i + 1 ≤ j → cthickening d (Kc i) ⊆ Kc j := fun i j hi hij ↦ by
    refine (cthickening_cthickening_subset hd0.le (mul_nonneg hi hd0.le) K).trans
      (cthickening_mono ?_ K)
    nlinarith
  have shiftc : ∀ i j : ℝ, 0 ≤ i → i + 1 ≤ j → ∀ x ∈ Kc i, ∀ a : V, ‖a‖ ≤ d → x + a ∈ Kc j :=
    fun i j hi hij x hx a ha ↦ hcc i j hi hij
      (mem_cthickening_of_dist_le (x + a) x d _ hx (by simpa [dist_eq_norm] using ha))
  have shifto : ∀ i j : ℝ, i + 1 ≤ j → ∀ x ∈ Ko i, ∀ a : V, ‖a‖ < d → x + a ∈ Ko j := by
    intro i j hij x hx a ha
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
    calc dist (x + a) z ≤ dist (x + a) x + dist x z := dist_triangle _ _ _
      _ < d + i * d := by
          rw [dist_eq_norm, add_sub_cancel_left]; exact add_lt_add ha hxz
      _ ≤ j * d := by nlinarith
  set S := Kc 4 with hS
  have hSΩ : S ⊆ Ω := (Kc_mono 4 6 (by norm_num)).trans Kc6
  have hSc : IsCompact S := Kc_cpt 4
  -- localised data
  set ut := S.indicator u with hut_def
  set Gt := S.indicator G with hGt_def
  set Ft := S.indicator F with hFt_def
  have hut : MemLp ut 2 := memLp_indicator_of_restrict hSc (huL _ hSΩ hSc)
  have hGt : MemLp Gt 2 := memLp_indicator_of_restrict hSc (hGL _ hSΩ hSc)
  have hFt : MemLp Ft 2 := memLp_indicator_of_restrict hSc (hFL _ hSΩ hSc)
  have hKo4S : Ko 4 ⊆ S := Ko_sub 4
  have hGtgrad : HasWeakGradOn (Ko 4) ut Gt := fun e ↦
    ((hG e).mono (hKo4S.trans hSΩ)).congr_ae (Ko_open 4)
      (Eventually.of_forall fun x hx ↦ by simp [hut_def, indicator_of_mem (hKo4S hx)])
      (Eventually.of_forall fun x hx ↦ by simp [hGt_def, indicator_of_mem (hKo4S hx)])
  -- bounds on the coefficients
  obtain ⟨Λ, hΛ⟩ := hSc.exists_bound_of_continuousOn (hA.continuousOn.mono hSΩ)
  obtain ⟨L, hL⟩ := hSc.exists_bound_of_continuousOn
    ((hA.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hSΩ)
  obtain ⟨lam, hlam, hlamK⟩ := hell S hSΩ hSc
  have hLip : ∀ x ∈ Kc 3, ∀ a : V, ‖a‖ ≤ d → ‖A (x + a) - A x‖ ≤ L * ‖a‖ := by
    intro x hx a ha
    have hball : closedBall x d ⊆ S := fun y hy ↦ by
      have := shiftc 3 4 (by norm_num) (by norm_num) x hx (y - x)
        (by rw [← dist_eq_norm]; exact hy)
      simpa using this
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := A)
      (fun y hy ↦ ((hA.contDiffAt (hΩ.mem_nhds (hSΩ (hball hy)))).differentiableAt one_ne_zero))
      (fun y hy ↦ hL y (hball hy)) (convex_closedBall x d) (mem_closedBall_self hd0.le)
      (show x + a ∈ closedBall x d by simpa [dist_eq_norm] using ha)
    simpa using this
  -- cut-offs
  obtain ⟨η, hηs, hηc, hηsupp, hη01, hη1⟩ := exists_cutoff (Kc_cpt 1) hd0
  have hηK2 : tsupport η ⊆ Kc 2 := hηsupp.trans (hcc 1 2 (by norm_num) (by norm_num))
  have hη : IsTestFunctionOn (Ko 3) η :=
    ⟨hηs, hηc, hηK2.trans (Kc_sub_Ko 2 3 (by norm_num) (by norm_num))⟩
  have hηabs : ∀ x, |η x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
  obtain ⟨M, hM⟩ := (hηs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hηc.fderiv (𝕜 := ℝ))
  obtain ⟨χ, hχs, hχc, hχsupp, -, hχ1⟩ := exists_cutoff hSc hd0
  have hχ : IsTestFunctionOn Ω χ :=
    ⟨hχs, hχc, hχsupp.trans ((hcc 4 5 (by norm_num) (by norm_num)).trans
      ((Kc_mono 5 6 (by norm_num)).trans Kc6))⟩
  -- forward difference-quotient constants (R4a)
  have hGvL : MemLpLoc Ω 2 (fun x ↦ ⟪G x, v⟫) := fun K' hK' hK'c ↦ (hGL K' hK' hK'c).inner_const v
  have hχu := (hG v).mul_testFunction hχ
  have hχu2 : MemLp (fun x ↦ χ x * u x) 2 := huL.memLp_mul hχ
  have hχu'2 : MemLp (fun x ↦ fderiv ℝ χ x v * u x + χ x * ⟪G x, v⟫) 2 :=
    (huL.memLp_mul (hχ.fderiv_apply v)).add (hGvL.memLp_mul hχ)
  set cu := (eLpNorm (fun x ↦ fderiv ℝ χ x v * u x + χ x * ⟪G x, v⟫) 2).toReal
  choose gF hgF hgF2 using hF
  set b := stdOrthonormalBasis ℝ V
  have hFiL : ∀ i, MemLpLoc Ω 2 (fun x ↦ ⟪F x, b i⟫) := fun i K' hK' hK'c ↦
    (hFL K' hK' hK'c).inner_const (b i)
  have hχF := fun i ↦ (hgF (b i)).mul_testFunction hχ
  have hχF2 : ∀ i, MemLp (fun x ↦ χ x * ⟪F x, b i⟫) 2 := fun i ↦ (hFiL i).memLp_mul hχ
  have hχF'2 : ∀ i, MemLp (fun x ↦ fderiv ℝ χ x v * ⟪F x, b i⟫ + χ x * gF (b i) x) 2 :=
    fun i ↦ ((hFiL i).memLp_mul (hχ.fderiv_apply v)).add ((hgF2 (b i)).memLp_mul hχ)
  set cF : _ → ℝ := fun i ↦
    (eLpNorm (fun x ↦ fderiv ℝ χ x v * ⟪F x, b i⟫ + χ x * gF (b i) x) 2).toReal
  -- the localised flux `H = A G - F` and its equation
  have hE0 : ∀ ψ, IsTestFunctionOn (Ko 4) ψ →
      ∫ x, ⟪S.indicator (fun y ↦ A y (Gt y)) x - Ft x, gradient ψ x⟫ = 0 := by
    intro ψ hψ
    rw [← heq ψ (hψ.mono (hKo4S.trans hSΩ))]
    congr 1; funext x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := hKo4S (hψ.2.2 hx)
      simp [hGt_def, hFt_def, indicator_of_mem hxS]
    · simp [gradient_eq_zero_of_notMem_tsupport hx]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set Cc := 2 * (M + 1 / lam + 4 * Λ ^ 2 * M ^ 2 / lam) / lam with hCc
  have hCc0 : 0 ≤ Cc := div_nonneg (mul_nonneg zero_le_two
    (add_nonneg (add_nonneg hM0 (by positivity)) (by positivity))) hlam.le
  set Q := cu ^ 2 + (2 * (∑ i, cF i ^ 2) + 2 * (L * ‖v‖) ^ 2 * ∫ x, ‖Gt x‖ ^ 2) with hQ
  have hK3S : Kc 3 ⊆ S := Kc_mono 3 4 (by norm_num)
  have hKo34 : Ko 3 ⊆ Ko 4 := (Ko_sub 3).trans (Kc_sub_Ko 3 4 (by norm_num) (by norm_num))
  have key : ∀ s : ℝ, s ≠ 0 → |s| * ‖v‖ < d →
      ∫ x, η x ^ 2 * ‖(Kc 3).indicator (fun x ↦ s⁻¹ • (Gt (x + s • v) - Gt x)) x‖ ^ 2 ≤
        Cc * Q := by
    intro s hs hsv
    have ha : ‖s • v‖ < d := by rwa [norm_smul, Real.norm_eq_abs]
    have hsh3 : ∀ x ∈ Kc 3, x + s • v ∈ S := fun x hx ↦
      shiftc 3 4 (by norm_num) (by norm_num) x hx _ ha.le
    have hsho : ∀ x ∈ Ko 3, x + s • v ∈ Ko 4 := fun x hx ↦ shifto 3 4 (by norm_num) x hx _ ha
    have hc := caccioppoli_slope (Kc_cpt 3) (Ko_open 3) (Ko_sub 3) hKo34 hK3S hlam
      (hA.continuousOn.mono hSΩ) hΛ hlamK hut hGt hFt hGtgrad hE0 hη hηabs hM hsh3 hsho hSc
    have h1 := integral_sq_indicator_slope_le hs hK3S hsh3
      (fun x hx ↦ by simp [hut_def, indicator_of_mem hx]) (fun x hx ↦ hχ1 x hx)
      (Kc_cpt 3).measurableSet hut hχu hχu2 hχu'2
    have hcF : ∀ i, ∫ x, ((Kc 3).indicator
        (fun x ↦ (⟪Ft (x + s • v), b i⟫ - ⟪Ft x, b i⟫) / s) x) ^ 2 ≤ cF i ^ 2 := fun i ↦
      integral_sq_indicator_slope_le (ut := fun x ↦ ⟪Ft x, b i⟫) (u := fun x ↦ ⟪F x, b i⟫)
        hs hK3S hsh3 (fun x hx ↦ by simp [hFt_def, indicator_of_mem hx]) (fun x hx ↦ hχ1 x hx)
        (Kc_cpt 3).measurableSet (hFt.inner_const (b i)) (hχF i) (hχF2 i) (hχF'2 i)
    have hF2 := memLp_indicator_Fd (Kc_cpt 3) hK3S (hA.continuousOn.mono hSΩ) hΛ hFt hGt hsh3
    have h2 := integral_norm_sq_Fd_le (Kc_cpt 3).measurableSet hFt hGt
      (fun x hx ↦ hLip x hx _ ha.le) hs hF2 b hcF
    have hw2 : MemLp ((Kc 3).indicator (fun x ↦ (ut (x + s • v) - ut x) / s)) 2 :=
      (memLp_slope hut (s • v) s).indicator (Kc_cpt 3).measurableSet.nullMeasurableSet
    have hQb : ∫ x, (((Kc 3).indicator (fun x ↦ (ut (x + s • v) - ut x) / s) x) ^ 2 +
        ‖(Kc 3).indicator (fun x ↦ s⁻¹ • (Ft (x + s • v) - Ft x) -
          (s⁻¹ • (A (x + s • v) - A x)) (Gt x)) x‖ ^ 2) ≤ Q := by
      rw [integral_add hw2.integrable_sq hF2.norm.integrable_sq, hQ]
      linarith
    exact hc.trans (mul_le_mul_of_nonneg_left hQb hCc0)
  refine ⟨Ko 1, Ko_open 1, self_subset_thickening (by positivity) K,
    (Ko_sub 1).trans ((Kc_mono 1 6 (by norm_num)).trans Kc6),
    fun e ↦ ⟨‖e‖ * Real.sqrt (Cc * Q), fun φ hφ ↦ ?_⟩⟩
  exact slope_bound_of_uniform hd0 ((Ko_sub 1).trans (Kc_mono 1 3 (by norm_num)))
    ((Ko_sub 1).trans (Kc_mono 1 4 (by norm_num)))
    (fun y hy a ha ↦ shiftc 1 4 (by norm_num) (by norm_num) y (Ko_sub 1 hy) a ha.le) hGt
    (fun x hx ↦ indicator_of_mem (s := S) hx G) hηs.continuous hηabs
    (fun x hx ↦ hη1 x (Ko_sub 1 hx)) (Kc_cpt 3).measurableSet key e hφ

/-- **`H²_loc` step**: the components of the weak gradient have `L²_loc` weak derivatives. -/
theorem IsWeakSolutionDivOn.exists_hasWeakLineDerivOn_grad {Ω : Set V} (hΩ : IsOpen Ω)
    {A : V → V →L[ℝ] V} (hA : ContDiffOn ℝ 1 A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {F : V → V} {u : V → ℝ} {G : V → V} (hu : IsWeakSolutionDivOn Ω A F u G) (v : V)
    (hF : ∀ e, ∃ g, HasWeakLineDerivOn Ω (fun x ↦ ⟪F x, e⟫) v g ∧ MemLpLoc Ω 2 g) (e : V) :
    ∃ g, HasWeakLineDerivOn Ω (fun x ↦ ⟪G x, e⟫) v g ∧ MemLpLoc Ω 2 g := by
  have hloc : LocallyIntegrableOn (fun x ↦ ⟪G x, e⟫) Ω :=
    MemLpLoc.locallyIntegrableOn hΩ (MemLpLoc.mono_exponent
      (fun K hK hc ↦ (hu.2.2.1 K hK hc).inner_const e) one_le_two)
  refine exists_hasWeakLineDerivOn_of_forall_isCompact hΩ (fun K hKΩ hK ↦ ?_) hloc
  obtain ⟨U, hU, hKU, hUΩ, hC⟩ := hu.slope_bound hΩ hA hell v hF hK hKΩ
  obtain ⟨C, hC⟩ := hC e
  obtain ⟨g, hg, hg2, -⟩ :=
    exists_hasWeakLineDerivOn_of_slope_bound hU (hloc.mono_set hUΩ) v C hC
  exact ⟨U, hU, hKU, hUΩ, g, hg, hg2⟩

end IntermediateCurvature.PDE
