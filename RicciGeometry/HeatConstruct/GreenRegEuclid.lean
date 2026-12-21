module

public import IntermediateCurvature.PDE.Poisson
public import IntermediateCurvature.PDE.Regularity
public import RicciGeometry.HodgeAnalysis.LocalRegSys

/-!
# Two-derivative gain for the scalar equation `div (A ∇u) = -h` in a ball

Euclidean part.  If `u ∈ H¹_loc(B(y₀, ε))` with weak gradient `G` solves
`∫ ⟨A G, ∇ψ⟩ = -∫ h ψ` for all test functions `ψ`, with `A` smooth elliptic and
`h ∈ H^k_loc(B(y₀, ε))`, then the gradient components `⟨G, e'⟩` are in `H^{k+1}` on every smaller
concentric ball, i.e. `u ∈ H^{k+2}` there.

Proof: for every unit vector `e` the field `F_e = primLine e (χ h) • e` has `div F_e = h` near the
smaller ball, `F_e ∈ H^k`, and `∂_e F_e = χ h`; hence IC's `IsWeakSolutionDivOn.deriv` (direction
`e`) differentiates the equation, and `memWLoc_inner` puts `∂_e ∇u` in `H^k`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scaling the direction of a weak derivative. -/
theorem heatGRegHasWeakLineDerivOn_smul_dir {Ω : Set V} (hΩ : IsOpen Ω) {u g : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn Ω u v g) (c : ℝ) :
    HasWeakLineDerivOn Ω u (c • v) (fun x ↦ c * g x) := by
  refine ⟨h.1, h.2.1.continuousOn_mul continuousOn_const hΩ.isLocallyClosed, fun φ hφ ↦ ?_⟩
  have e1 : ∀ x, u x * fderiv ℝ φ x (c • v) = c * (u x * fderiv ℝ φ x v) := fun x ↦ by
    rw [map_smul, smul_eq_mul]; ring
  have e2 : ∀ x, c * g x * φ x = c * (g x * φ x) := fun x ↦ by ring
  simp_rw [e1, e2, integral_const_mul, h.2.2 φ hφ]
  ring

/-- The weak derivative in the direction `0` vanishes. -/
theorem heatGRegHasWeakLineDerivOn_zero_dir {Ω : Set V} {u : V → ℝ}
    (hu : LocallyIntegrableOn u Ω) : HasWeakLineDerivOn Ω u 0 (fun _ ↦ 0) := by
  refine ⟨hu, (integrable_zero V ℝ volume).locallyIntegrable.locallyIntegrableOn _, fun φ _ ↦ ?_⟩
  simp

/-- **Two-derivative gain in a ball.** -/
theorem heatGReg_euclid_gain {A : V → V →L[ℝ] V} {u : V → ℝ} {G : V → V} {h : V → ℝ} {k : ℕ}
    {y₀ : V} {ε : ℝ} (hA : ContDiffOn ℝ ∞ A (ball y₀ ε))
    (hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (hG : HasWeakGradOn (ball y₀ ε) u G) (hu : MemLpLoc (ball y₀ ε) 2 u)
    (hG2 : MemLpLoc (ball y₀ ε) 2 G) (hh : MemWLoc (ball y₀ ε) 2 k h)
    (heq : ∀ ψ, IsTestFunctionOn (ball y₀ ε) ψ →
      ∫ x, ⟪A x (G x), gradient ψ x⟫ = -∫ x, h x * ψ x)
    {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < ε) (e' : V) :
    MemWLoc (ball y₀ ρ) 2 (k + 1) (fun x ↦ ⟪G x, e'⟫) := by
  set Ω := ball y₀ ε with hΩdef
  have hΩo : IsOpen Ω := isOpen_ball
  set δ := (ε - ρ) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set χ : ContDiffBump y₀ := ⟨ρ + δ, ρ + 2 * δ, by linarith, by linarith⟩ with hχ
  have hχΩ : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by simp [hχ]; linarith)
  have hχt : IsTestFunctionOn Ω χ := ⟨χ.contDiff, χ.hasCompactSupport, hχΩ⟩
  set W := ball y₀ (ρ + δ) with hW
  have hWo : IsOpen W := isOpen_ball
  have hWΩ : W ⊆ Ω := ball_subset_ball (by linarith)
  have hχW : ∀ x ∈ W, χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hell' : ∀ K ⊆ W, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫ :=
    fun K hK hc ↦ hell K (hK.trans hWΩ) hc
  have hAW : ContDiffOn ℝ ∞ A W := hA.mono hWΩ
  have hk : MemWLoc univ 2 k (fun y ↦ χ y * h y) := memWLoc_mul_testFunction_two hh hχt
  obtain ⟨R1, -, hR1⟩ := exists_radius_tsupport hχt.hasCompactSupport
  have hR : ∀ x, R1 < ‖x‖ → χ x * h x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (hR1 x hx), zero_mul]
  have hhL : MemLp (fun y ↦ χ y * h y) 2 volume := memLp_of_memLpLoc_support hk.memLpLoc hR
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :=
    ⟨stdOrthonormalBasis ℝ V⟩
  -- the derivative in each unit direction
  have hunit : ∀ e : V, ‖e‖ = 1 → ∀ e'' : V, ∃ g, HasWeakLineDerivOn W (fun x ↦ ⟪G x, e''⟫) e g ∧
      MemWLoc W 2 k g := by
    intro e he e''
    have hdiv := exists_div_field_of_cutoff (e := e) he hh hχt
    set F : V → V := fun x ↦ primLine e (fun y ↦ χ y * h y) x • e with hFdef
    have hsol : IsWeakSolutionDivOn W A F u G := by
      refine ⟨fun v ↦ (hG v).mono hWΩ, fun L hL hc ↦ hu L (hL.trans hWΩ) hc,
        fun L hL hc ↦ hG2 L (hL.trans hWΩ) hc, fun L hL hc ↦ hdiv.1 L (hL.trans hWΩ) hc,
        fun φ hφ ↦ ?_⟩
      have hφΩ : IsTestFunctionOn Ω φ := hφ.mono hWΩ
      have hAG : MemLpLoc Ω 2 (fun x ↦ A x (G x)) := MemLpLoc.clm_apply hA.continuousOn hG2
      have hi1 := lreg_integrable_inner_gradient hAG hφΩ
      have hi2 := lreg_integrable_inner_gradient hdiv.1 hφΩ
      have hP := hdiv.2.1 φ hφΩ
      have e1 : ∫ x, χ x * h x * φ x = ∫ x, h x * φ x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ tsupport φ
        · simp [hχW x (hφ.2.2 hx)]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have e2 : ∀ x, ⟪A x (G x) - F x, gradient φ x⟫ =
          ⟪A x (G x), gradient φ x⟫ - ⟪F x, gradient φ x⟫ := fun x ↦ inner_sub_left _ _ _
      simp_rw [e2]
      rw [integral_sub hi1 hi2, heq φ hφΩ, hP, e1]
      ring
    have hFk : ∀ e'', MemWLoc W 2 k (fun x ↦ ⟪F x, e''⟫) := fun e'' ↦
      memWLoc_mono_set hWΩ (hdiv.2.2 e'')
    have hGk : ∀ m, MemWLoc W 2 k (fun x ↦ ⟪G x, b m⟫) := fun m ↦
      hsol.memWLoc_inner hWo hAW hell' k hFk (b m)
    have hgF : ∀ e'', HasWeakLineDerivOn W (fun x ↦ ⟪F x, e''⟫) e
        (fun x ↦ ⟪(χ x * h x) • e, e''⟫) := by
      intro e''
      have h0 := (hasWeakLineDerivOn_primLine he hhL hR W).const_mul hWo ⟪e, e''⟫
      have e3 : (fun x ↦ ⟪F x, e''⟫) = fun x ↦ ⟪e, e''⟫ * primLine e (fun y ↦ χ y * h y) x :=
        funext fun x ↦ by simp only [hFdef]; rw [real_inner_smul_left, mul_comm]
      have e4 : (fun x ↦ ⟪(χ x * h x) • e, e''⟫) = fun x ↦ ⟪e, e''⟫ * (χ x * h x) :=
        funext fun x ↦ by rw [real_inner_smul_left, mul_comm]
      rw [e3, e4]
      exact h0
    have hgF2 : MemLpLoc W 2 (fun x ↦ (χ x * h x) • e) := fun L hL hc ↦ by
      have h1 : MemLp (fun y ↦ χ y * h y) 2 (volume.restrict L) :=
        hk.memLpLoc L (subset_univ _) hc
      refine h1.of_le_mul (c := ‖e‖) (h1.aestronglyMeasurable.smul_const e)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, mul_comm]
    obtain ⟨Wf, hWd, hWsol⟩ := hsol.deriv hWo hAW hell' e hgF hgF2
    refine ⟨fun x ↦ ⟪Wf x, e''⟫, hWd e'', ?_⟩
    refine hWsol.memWLoc_inner hWo hAW hell' k (fun e3 ↦ ?_) e''
    have hcoef : ∀ m, ContDiffOn ℝ ∞ (fun x ↦ -⟪fderiv ℝ A x e (b m), e3⟫) W := fun m ↦
      ((((hAW.fderiv_of_isOpen hWo (by exact_mod_cast le_top)).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const).inner ℝ contDiffOn_const).neg
    have h1 : MemWLoc W 2 k (fun x ↦ ⟪e, e3⟫ * (χ x * h x)) :=
      (memWLoc_mono_set (subset_univ W) hk).const_mul hWo _
    have h2 : MemWLoc W 2 k (fun x ↦ ∑ m, -⟪fderiv ℝ A x e (b m), e3⟫ * ⟪G x, b m⟫) :=
      MemWLoc.finsetSum _ fun m _ ↦ (hGk m).mul_contDiffOn hWo (hcoef m)
    have heq2 : (fun x ↦ ⟪(χ x * h x) • e - fderiv ℝ A x e (G x), e3⟫) = fun x ↦
        ⟪e, e3⟫ * (χ x * h x) + ∑ m, -⟪fderiv ℝ A x e (b m), e3⟫ * ⟪G x, b m⟫ := by
      funext x
      rw [inner_sub_left, real_inner_smul_left, inner_clm_apply_eq_sum_basis b (fderiv ℝ A x e) (G x)]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    show MemWLoc W 2 k (fun x ↦ ⟪(χ x * h x) • e - fderiv ℝ A x e (G x), e3⟫)
    rw [heq2]
    exact h1.add h2
  -- assemble `H^{k+1}` on the smaller ball
  have hρW : ball y₀ ρ ⊆ W := ball_subset_ball (by linarith)
  have hρΩ : ball y₀ ρ ⊆ Ω := hρW.trans hWΩ
  refine ⟨fun K hK hc ↦ (hG2.inner_const e') K (hK.trans hρΩ) hc, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    refine ⟨fun _ ↦ 0, heatGRegHasWeakLineDerivOn_zero_dir ?_, memWLoc_zero k⟩
    exact ((hG2.inner_const e').mono_exponent one_le_two).locallyIntegrableOn isOpen_ball
      |>.mono_set hρΩ
  · set e : V := (‖v‖⁻¹ : ℝ) • v with hedef
    have he : ‖e‖ = 1 := norm_smul_inv_norm hv
    obtain ⟨g, hg, hgk⟩ := hunit e he e'
    have hve : v = ‖v‖ • e := by
      rw [hedef, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    refine ⟨fun x ↦ ‖v‖ * g x, ?_, ?_⟩
    · have := heatGRegHasWeakLineDerivOn_smul_dir hWo hg ‖v‖
      rw [← hve] at this
      exact this.mono hρW
    · exact memWLoc_mono_set hρW (hgk.const_mul hWo _)

end RicciGeometry
