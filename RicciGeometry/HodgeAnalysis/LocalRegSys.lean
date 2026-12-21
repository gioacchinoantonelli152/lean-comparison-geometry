module

public import IntermediateCurvature.PDE.Poisson
public import IntermediateCurvature.PDE.Regularity
public import RicciGeometry.HodgeAnalysis.PrimitiveSobolev

/-!
# Local regularity of a coupled elliptic system

`lreg_exists_smooth_of_system`: a family `u_j ∈ H¹_loc(Ω)` (weak gradients `G_j`) with
`∫ ⟨A G_j − ∑_K u_K b_{jK}, ∇ψ⟩ = −∫ (∑_K d_{jK} u_K + z_j) ψ` for all test functions `ψ` on `Ω`,
with smooth coefficients, has smooth representatives.  The proof is the bootstrap on shrinking balls:
if the `G_j` are in `H^k` on a ball, then `u_K ∈ H^{k+1}` there, the scalar right-hand side
`f_j = ∑ d u + z` is in `H^{k+1}`, the primitive field `primLine e (χ f_j) • e` has components in
`H^{k+1}`, and IC's scalar theorem `IsWeakSolutionDivOn.memWLoc_inner` gives `G_j ∈ H^{k+1}` on a
smaller ball.  (The radii shrink at each step, so the system is not run through `coupled_memWLoc`:
the cutoff `χ` needed for the primitive depends on the already regular components.)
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

theorem lreg_memLpLoc_smul {Ω : Set V} {u : V → ℝ} {c : V → V} (hu : MemLpLoc Ω 2 u)
    (hc : ContinuousOn c Ω) : MemLpLoc Ω 2 (fun x ↦ u x • c x) := by
  intro K hKΩ hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKΩ)
  refine (hu K hKΩ hK).of_le_mul ?_ ((ae_restrict_iff' hK.measurableSet).2
    (Eventually.of_forall fun x hx ↦ ?_)) (c := C)
  · exact (hu K hKΩ hK).aestronglyMeasurable.smul
      ((hc.mono hKΩ).aestronglyMeasurable hK.measurableSet)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem lreg_memLpLoc_sum_smul {ι : Type*} [Fintype ι] {Ω : Set V} {u : ι → V → ℝ}
    {c : ι → V → V} (hu : ∀ K, MemLpLoc Ω 2 (u K)) (hc : ∀ K, ContinuousOn (c K) Ω) :
    MemLpLoc Ω 2 (fun x ↦ ∑ K, u K x • c K x) := by
  intro K hKΩ hK
  have h := memLp_finsetSum' (Finset.univ : Finset ι) (p := 2) (μ := volume.restrict K)
    (f := fun i x ↦ u i x • c i x) fun i _ ↦ lreg_memLpLoc_smul (hu i) (hc i) K hKΩ hK
  simpa [Finset.sum_fn] using h

theorem lreg_integrable_inner_gradient {Ω : Set V} {X : V → V} (hX : MemLpLoc Ω 2 X)
    {φ : V → ℝ} (hφ : IsTestFunctionOn Ω φ) : Integrable fun x ↦ ⟪X x, gradient φ x⟫ := by
  have hgr : Continuous (gradient φ) :=
    continuousOn_univ.1 (continuousOn_gradient isOpen_univ (hφ.1.contDiffOn.of_le (by simp)))
  have hgrK : tsupport (gradient φ) ⊆ tsupport φ :=
    tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
  exact integrable_inner_of_tsupport hφ.2.1 (hX _ hφ.2.2 hφ.2.1) hgr hgrK

section Boot

variable {ι : Type*} [Fintype ι] {Ω : Set V} {A : V → V →L[ℝ] V}
  {u : ι → V → ℝ} {G : ι → V → V} {b : ι → ι → V → V} {d : ι → ι → V → ℝ} {z : ι → V → ℝ}

/-- **The bootstrap on shrinking balls.** -/
theorem lreg_gradient_memWLoc (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (hG : ∀ j, HasWeakGradOn Ω (u j) (G j)) (hu : ∀ j, MemLpLoc Ω 2 (u j))
    (hG2 : ∀ j, MemLpLoc Ω 2 (G j)) (hb : ∀ j K, ContDiffOn ℝ ∞ (b j K) Ω)
    (hd : ∀ j K, ContDiffOn ℝ ∞ (d j K) Ω) (hz : ∀ j, ContDiffOn ℝ ∞ (z j) Ω)
    (heq : ∀ j ψ, IsTestFunctionOn Ω ψ →
      ∫ x, ⟪A x (G j x) - ∑ K, u K x • b j K x, gradient ψ x⟫ =
        -∫ x, (∑ K, d j K x * u K x + z j x) * ψ x)
    {e : V} (he : ‖e‖ = 1) {y₀ : V} {ε : ℝ} (hε : 0 < ε) (hball : ball y₀ ε ⊆ Ω) :
    ∀ k : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < ε → ∀ j e', MemWLoc (ball y₀ ρ) 2 k (fun x ↦ ⟪G j x, e'⟫) := by
  intro k
  induction k with
  | zero =>
    intro ρ hρ hρε j e'
    exact fun K hK hc ↦ ((hG2 j).inner_const e') K
      (hK.trans ((ball_subset_ball hρε.le).trans hball)) hc
  | succ k ih =>
    intro ρ hρ hρε j e'
    set δ := (ε - ρ) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hk3 := ih (ρ + 3 * δ) (by linarith) (by linarith)
    set Ω₃ := ball y₀ (ρ + 3 * δ) with hΩ₃
    have hΩ₃Ω : Ω₃ ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
    have hΩ₃o : IsOpen Ω₃ := isOpen_ball
    have hu1 : ∀ K, MemWLoc Ω₃ 2 (k + 1) (u K) := fun K ↦
      ⟨fun L hL hc ↦ hu K L (hL.trans hΩ₃Ω) hc, fun v ↦
        ⟨fun x ↦ ⟪G K x, v⟫, (hG K v).mono hΩ₃Ω, hk3 K v⟩⟩
    set f : ι → V → ℝ := fun j x ↦ ∑ K, d j K x * u K x + z j x with hf
    have hfk : ∀ j, MemWLoc Ω₃ 2 (k + 1) (f j) := fun j ↦
      (MemWLoc.finsetSum (Finset.univ : Finset ι) fun K _ ↦
        (hu1 K).mul_contDiffOn hΩ₃o ((hd j K).mono hΩ₃Ω)).add
        (memWLoc_of_contDiffOn hΩ₃o (k + 1) ((hz j).mono hΩ₃Ω))
    set χ : ContDiffBump y₀ := ⟨ρ + δ, ρ + 2 * δ, by linarith, by linarith⟩ with hχ
    have hχΩ : tsupport χ ⊆ Ω₃ := by
      rw [χ.tsupport_eq]
      exact closedBall_subset_ball (by simp [hχ]; linarith)
    have hχt : IsTestFunctionOn Ω₃ χ := ⟨χ.contDiff, χ.hasCompactSupport, hχΩ⟩
    have hdiv := fun j ↦ exists_div_field_of_cutoff (e := e) he (hfk j) hχt
    set W := ball y₀ (ρ + δ) with hW
    have hWo : IsOpen W := isOpen_ball
    have hWΩ₃ : W ⊆ Ω₃ := ball_subset_ball (by linarith)
    have hWΩ : W ⊆ Ω := hWΩ₃.trans hΩ₃Ω
    have hχW : ∀ x ∈ W, χ x = 1 := fun x hx ↦
      χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    set F : V → V := fun x ↦ ∑ K, u K x • b j K x +
      primLine e (fun y ↦ χ y * f j y) x • e with hFdef
    have hSL : MemLpLoc Ω 2 (fun x ↦ ∑ K, u K x • b j K x) :=
      lreg_memLpLoc_sum_smul hu fun K ↦ (hb j K).continuousOn
    have hsol : IsWeakSolutionDivOn W A F (u j) (G j) := by
      refine ⟨fun v ↦ (hG j v).mono hWΩ, fun L hL hc ↦ hu j L (hL.trans hWΩ) hc,
        fun L hL hc ↦ hG2 j L (hL.trans hWΩ) hc, fun L hL hc ↦ ?_, fun φ hφ ↦ ?_⟩
      · have h1 := hSL L (hL.trans hWΩ) hc
        have h2 := (hdiv j).1 L (hL.trans hWΩ₃) hc
        exact h1.add h2
      · have hφΩ : IsTestFunctionOn Ω φ := hφ.mono hWΩ
        have hφΩ₃ : IsTestFunctionOn Ω₃ φ := hφ.mono hWΩ₃
        have hAG : MemLpLoc Ω 2 (fun x ↦ A x (G j x) - ∑ K, u K x • b j K x) :=
          (MemLpLoc.clm_apply hA.continuousOn (hG2 j)).sub' hSL
        have hi1 := lreg_integrable_inner_gradient hAG hφΩ
        have hi2 := lreg_integrable_inner_gradient ((hdiv j).1) hφΩ₃
        have hP := (hdiv j).2.1 φ hφΩ₃
        have e1 : ∫ x, χ x * f j x * φ x = ∫ x, f j x * φ x := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ tsupport φ
          · simp [hχW x (hφ.2.2 hx)]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        have e2 : ∀ x, ⟪A x (G j x) - F x, gradient φ x⟫ =
            ⟪A x (G j x) - ∑ K, u K x • b j K x, gradient φ x⟫ -
              ⟪primLine e (fun y ↦ χ y * f j y) x • e, gradient φ x⟫ := fun x ↦ by
          rw [← inner_sub_left]
          congr 1
          simp only [hFdef]
          abel
        simp_rw [e2]
        rw [integral_sub hi1 hi2, heq j φ hφΩ, hP, e1]
        simp [hf]
    have hell' : ∀ K ⊆ W, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫ :=
      fun K hK hc ↦ hell K (hK.trans hWΩ) hc
    have hFk : ∀ e'', MemWLoc W 2 (k + 1) (fun x ↦ ⟪F x, e''⟫) := by
      intro e''
      have h : (fun x ↦ ⟪F x, e''⟫) = fun x ↦ ∑ K, ⟪b j K x, e''⟫ * u K x +
          ⟪primLine e (fun y ↦ χ y * f j y) x • e, e''⟫ := by
        funext x
        simp only [hFdef]
        rw [inner_add_left, sum_inner]
        congr 1
        exact Finset.sum_congr rfl fun K _ ↦ by rw [real_inner_smul_left]; ring
      rw [h]
      exact (MemWLoc.finsetSum (Finset.univ : Finset ι) fun K _ ↦
        (memWLoc_mono_set hWΩ₃ (hu1 K)).mul_contDiffOn hWo
          ((((hb j K).mono hWΩ).inner ℝ contDiffOn_const))).add
        (memWLoc_mono_set hWΩ₃ ((hdiv j).2.2 e''))
    have hGk := hsol.memWLoc_inner hWo (hA.mono hWΩ) hell' (k + 1) hFk e'
    exact memWLoc_mono_set (ball_subset_ball (by linarith)) hGk

/-- **Smooth representatives for the coupled system.** -/
theorem lreg_exists_smooth_of_system (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (hG : ∀ j, HasWeakGradOn Ω (u j) (G j)) (hu : ∀ j, MemLpLoc Ω 2 (u j))
    (hG2 : ∀ j, MemLpLoc Ω 2 (G j)) (hb : ∀ j K, ContDiffOn ℝ ∞ (b j K) Ω)
    (hd : ∀ j K, ContDiffOn ℝ ∞ (d j K) Ω) (hz : ∀ j, ContDiffOn ℝ ∞ (z j) Ω)
    (heq : ∀ j ψ, IsTestFunctionOn Ω ψ →
      ∫ x, ⟪A x (G j x) - ∑ K, u K x • b j K x, gradient ψ x⟫ =
        -∫ x, (∑ K, d j K x * u K x + z j x) * ψ x) (j : ι) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u j x := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨fun _ ↦ u j 0, contDiffOn_const, Eventually.of_forall fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have he : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
    refine exists_contDiffOn_ae_eq_of_local fun y hy ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ y hy
    have hclaim := lreg_gradient_memWLoc hΩ hA hell hG hu hG2 hb hd hz heq he hε hball
    have hmem : ∀ k, MemWLoc (ball y (ε / 2)) 2 k (u j) := by
      intro k
      cases k with
      | zero => exact fun K hK hc ↦ hu j K (hK.trans ((ball_subset_ball (by linarith)).trans hball)) hc
      | succ k =>
        refine ⟨fun K hK hc ↦ hu j K (hK.trans ((ball_subset_ball (by linarith)).trans hball)) hc,
          fun w ↦ ⟨fun x ↦ ⟪G j x, w⟫, (hG j w).mono ((ball_subset_ball (by linarith)).trans hball),
            hclaim k (ε / 2) (by linarith) (by linarith) j w⟩⟩
    obtain ⟨ũ, hũ, hae⟩ := exists_contDiffOn_ae_eq_of_memWLoc_two (isOpen_ball (x := y) (ε := ε / 2)) hmem
    exact ⟨ball y (ε / 2), isOpen_ball, mem_ball_self (by linarith),
      (ball_subset_ball (by linarith)).trans hball, ũ, hũ, hae⟩

end Boot

end RicciGeometry
