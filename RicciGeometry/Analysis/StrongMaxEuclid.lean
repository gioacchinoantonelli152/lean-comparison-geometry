module

public import RicciGeometry.Analysis.StrongMaxEuclidVisc
public import RicciGeometry.Analysis.StrongMaxPrincipleAux

/-!
# Local strong maximum principle in Euclidean space

`euclid_smp_local`: a nonnegative continuous
weak supersolution `v ∈ H¹_loc(U)` of `div (A ∇·) ≤ 0` (`A` smooth, positive definite) that vanishes
at `ζ ∈ U` vanishes in a neighbourhood of `ζ`.  Transcription of `smp_local_open` without charts:
interior ball, Gaussian barrier, comparison `euclid_comparison_smooth`, viscosity contradiction
`euclid_viscosity`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- **Euclidean strong maximum principle (local form)** for `div (A ∇·)`, `A` smooth and positive
definite. -/
theorem euclid_smp_local {U : Set (𝔼 n)} (hU : IsOpen U) {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)}
    (hA : ContDiffOn ℝ ∞ A U) (hApos : ∀ y ∈ U, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪A y ξ, ξ⟫)
    {v : (𝔼 n) → ℝ} {G : (𝔼 n) → 𝔼 n} (hG : PDE.HasWeakGradOn U v G) (hv2 : MemLpLoc U 2 v)
    (hG2 : MemLpLoc U 2 G) (hvc : ContinuousOn v U)
    (hsuper : ∀ ϑ, IsTestFunctionOn U ϑ → (∀ y, 0 ≤ ϑ y) → 0 ≤ ∫ y, ⟪A y (G y), gradient ϑ y⟫)
    (hv0 : ∀ y ∈ U, 0 ≤ v y) {ζ : 𝔼 n} (hζ : ζ ∈ U) (hvζ : v ζ = 0) : ∀ᶠ y in 𝓝 ζ, v y = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Filter.Eventually.of_forall fun y ↦ by rw [Subsingleton.elim y ζ]; exact hvζ
  by_contra hnev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hζ)
  set ρ := ε / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hKU : closedBall ζ (3 * ρ) ⊆ U := fun ξ hξ ↦
    hball (closedBall_subset_ball (by rw [hρ]; linarith) hξ)
  have hFc : ContinuousOn v (closedBall ζ (3 * ρ)) := hvc.mono hKU
  set Z' : Set (𝔼 n) := closedBall ζ (3 * ρ) ∩ v ⁻¹' {0} with hZ'
  have hZ'c : IsCompact Z' :=
    (isCompact_closedBall ζ (3 * ρ)).of_isClosed_subset
      (hFc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  have hζZ : ζ ∈ Z' := ⟨mem_closedBall_self (by linarith), hvζ⟩
  obtain ⟨y₁, hy₁b, hy₁u⟩ : ∃ y₁ ∈ ball ζ ρ, v y₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hnev (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hρ0)) hcon)
  have hy₁b' : ‖ζ - y₁‖ < ρ := by
    have := mem_ball_iff_norm.mp hy₁b
    rwa [norm_sub_rev] at this
  have hy₁Z : y₁ ∉ Z' := fun h ↦ hy₁u h.2
  obtain ⟨y, R, z', hR, hz'Z, hzy, huniq, hsub⟩ := exists_interior_ball hZ'c ⟨ζ, hζZ⟩ hy₁Z
  set r₀ := ‖ζ - y₁‖ with hr₀
  have hbig := hsub ζ hζZ
  have hz'b : ‖z' - y₁‖ ≤ r₀ := by
    have := hbig (mem_closedBall_iff_norm.mpr (by rw [hzy]))
    rwa [mem_closedBall_iff_norm] at this
  have hyb : ‖y - y₁‖ ≤ r₀ := by
    have := hbig (mem_closedBall_self hR.le)
    rwa [mem_closedBall_iff_norm] at this
  have hRle : R ≤ 2 * r₀ := by
    have : ‖z' - y‖ ≤ ‖z' - y₁‖ + ‖y₁ - y‖ := by
      calc ‖z' - y‖ = ‖(z' - y₁) + (y₁ - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev y₁ y] at this
    linarith
  have hz'ζ : ‖z' - ζ‖ ≤ 2 * r₀ := by
    have : ‖z' - ζ‖ ≤ ‖z' - y₁‖ + ‖y₁ - ζ‖ := by
      calc ‖z' - ζ‖ = ‖(z' - y₁) + (y₁ - ζ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev y₁ ζ] at this
    linarith
  have hBK : closedBall z' (R / 2) ⊆ closedBall ζ (3 * ρ) := fun ξ hξ ↦ by
    rw [mem_closedBall_iff_norm] at hξ ⊢
    have : ‖ξ - ζ‖ ≤ ‖ξ - z'‖ + ‖z' - ζ‖ := by
      calc ‖ξ - ζ‖ = ‖(ξ - z') + (z' - ζ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hz'K : z' ∈ closedBall ζ (3 * ρ) := hBK (mem_closedBall_self (by linarith))
  -- the barrier
  obtain ⟨α, hα, hwΔ⟩ := exists_euclidBarrier hU hA hApos (isCompact_closedBall ζ (3 * ρ)) hKU y hR
  set w := smpBarrier α R y with hw
  have hw1 : ∀ ξ, w ξ < 1 := fun ξ ↦ by
    rw [hw, smpBarrier]
    have h1 : Real.exp (-α * ‖ξ - y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ - y‖])
    linarith [Real.exp_pos (-α * R ^ 2)]
  -- a positive lower bound of `v` on the part of the sphere inside `closedBall y R`
  set T : Set (𝔼 n) := closedBall y R ∩ sphere z' (R / 2) with hT'
  have hTsub : T ⊆ closedBall ζ (3 * ρ) := fun ξ hξ ↦ hBK (sphere_subset_closedBall hξ.2)
  have hTc : IsCompact T := (isCompact_closedBall y R).inter_right isClosed_sphere
  have hTpos : ∀ ξ ∈ T, 0 < v ξ := fun ξ hξ ↦ by
    refine lt_of_le_of_ne (hv0 ξ (hKU (hTsub hξ))) fun h0 ↦ ?_
    have := huniq ξ hξ.1 ⟨hTsub hξ, h0.symm⟩
    have h2 := mem_sphere_iff_norm.mp hξ.2
    rw [this, sub_self, norm_zero] at h2
    linarith
  obtain ⟨c, hc0, hcT⟩ := hTc.exists_forall_le' (hFc.mono hTsub) hTpos
  have hclB : closure (ball z' (R / 2)) ⊆ closedBall z' (R / 2) := closure_ball_subset_closedBall
  have hBU : closure (ball z' (R / 2)) ⊆ U := hclB.trans (hBK.trans hKU)
  have hBc : IsCompact (closure (ball z' (R / 2))) :=
    (isCompact_closedBall z' (R / 2)).of_isClosed_subset isClosed_closure hclB
  have hAd : ∀ ξ ∈ U, DifferentiableAt ℝ A ξ := fun ξ hξ ↦
    (hA.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hξ)
  have hdivh : ∀ ξ ∈ U, euclidDivA A (fun x ↦ c * w x) ξ = c * euclidDivA A w ξ := fun ξ hξ ↦
    euclidDivA_const_mul (hAd ξ hξ) c ((contDiff_smpBarrier α R y).of_le (by simp))
  have hcomp := euclid_comparison_smooth hn hU hA hApos hG hv2 hG2 hvc hsuper isOpen_ball hBc hBU
    (h := fun x ↦ c * w x) (contDiff_const.mul (contDiff_smpBarrier α R y))
    (fun ξ hξ ↦ by
      have hξ1 := mem_ball_iff_norm.mp hξ
      rw [hdivh ξ (hBU (subset_closure hξ))]
      refine mul_nonneg hc0.le (hwΔ ξ (hBK (ball_subset_closedBall hξ)) ?_ ?_).le
      · have : ‖z' - y‖ ≤ ‖z' - ξ‖ + ‖ξ - y‖ := by
          calc ‖z' - y‖ = ‖(z' - ξ) + (ξ - y)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev z' ξ] at this
        linarith
      · have : ‖ξ - y‖ ≤ ‖ξ - z'‖ + ‖z' - y‖ := by
          calc ‖ξ - y‖ = ‖(ξ - z') + (z' - y)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        linarith)
    (fun ξ hξ ↦ by
      have hfr : ξ ∈ sphere z' (R / 2) := by
        rw [frontier_ball z' (by positivity)] at hξ; exact hξ
      have hnorm := mem_sphere_iff_norm.mp hfr
      have hξK : ξ ∈ closedBall ζ (3 * ρ) := hBK (sphere_subset_closedBall hfr)
      have hvx : 0 ≤ v ξ := hv0 ξ (hKU hξK)
      by_cases hin : ‖ξ - y‖ ≤ R
      · have hxT : ξ ∈ T := ⟨mem_closedBall_iff_norm.mpr hin, hfr⟩
        have h1 := hcT _ hxT
        have h2 := hw1 ξ
        show c * w ξ ≤ v ξ
        nlinarith
      · push Not at hin
        have : w ξ < 0 := by
          rw [hw, smpBarrier, sub_neg]
          exact Real.exp_lt_exp.mpr (by nlinarith [sq_nonneg R, mul_self_lt_mul_self hR.le hin])
        show c * w ξ ≤ v ξ
        nlinarith)
  -- viscosity contradiction at `z'`
  have hz'U : z' ∈ U := hKU hz'K
  have hwq : w z' = 0 := by
    rw [hw, smpBarrier, hzy]; simp
  have hvis := euclid_viscosity hn hU hA hApos hG hv2 hG2 hvc hsuper
    (h := fun x ↦ c * w x) (contDiff_const.mul (contDiff_smpBarrier α R y))
    hz'U (by rw [hwq, mul_zero]; exact hz'Z.2.symm)
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by linarith))) hcomp)
  rw [hdivh z' hz'U] at hvis
  have hpos : 0 < euclidDivA A w z' :=
    hwΔ z' hz'K (by rw [hzy]; linarith) (by rw [hzy]; linarith)
  nlinarith

end RicciGeometry
