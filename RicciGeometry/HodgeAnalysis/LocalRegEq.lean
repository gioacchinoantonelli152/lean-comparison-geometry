module

public import RicciGeometry.HodgeAnalysis.LocalRegBoot
public import RicciGeometry.HodgeAnalysis.LocalRegSys
public import RicciGeometry.HodgeAnalysis.LocalRegLimit

/-!
# The limit equation of the chart system

`lreg_limit_equation`: the weak identity
`∫ [⟨A ∇b_{kj}, ∇ψ⟩ + ∑_K ⟨B_{jK}, ∇ψ⟩ b_{kK} + ∑_K (⟨C_{jK}, ∇b_{kK}⟩ + c_{jK} b_{kK}) ψ] − ∫ z_j ψ → 0`
passes to the `L²` limit `u` (weak gradient `G`), and after the integration by parts
`∫ ⟨G_K, C_{jK}⟩ ψ = −∫ u_K (⟨C_{jK}, ∇ψ⟩ + div C_{jK} ψ)` it becomes the hypothesis of
`lreg_exists_smooth_of_system` with `b_{jK} = C_{jK} − B_{jK}`, `d_{jK} = c_{jK} − div C_{jK}`,
`z_j ↦ −z_j`.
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

theorem lreg_continuous_of_zero_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {T S : Set V} (hT : IsOpen T) (hS : IsClosed S) (hST : S ⊆ T)
    (hf : ContinuousOn f T) (h0 : ∀ y ∉ S, f y = 0) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  by_cases hy : y ∈ S
  · exact hf.continuousAt (hT.mem_nhds (hST hy))
  · have hev : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds hy] with y' hy'
      exact h0 y' hy'
    exact continuousAt_const.congr hev.symm

theorem lreg_integrable_mul {B : Set V} (hB : IsCompact B) {X θ : V → ℝ}
    (hX : MemLp X 2 (volume.restrict B)) (hθ : Continuous θ) (hθK : tsupport θ ⊆ B) :
    Integrable (fun y ↦ X y * θ y) := by
  exact (integrable_inner_of_tsupport hB hX hθ hθK).congr
    (Eventually.of_forall fun y ↦ real_inner_eq_mul _ _)

/-- The integrand of the chart weak system. -/
def lregInt {ι : Type*} [Fintype ι] (A : V → V →L[ℝ] V) (Bc Cc : ι → ι → V → V)
    (cc : ι → ι → V → ℝ) (b : ι → V → ℝ) (j : ι) (ψ : V → ℝ) (y : V) : ℝ :=
  ⟪A y (gradient (b j) y), gradient ψ y⟫ + ∑ K, ⟪Bc j K y, gradient ψ y⟫ * b K y +
    ∑ K, (⟪Cc j K y, gradient (b K) y⟫ + cc j K y * b K y) * ψ y

section Eq

variable {ι : Type*} [Fintype ι] {T : Set V} {c : V} {r : ℝ} {A : V → V →L[ℝ] V}
  {Bc Cc : ι → ι → V → V} {cc : ι → ι → V → ℝ} {zz : ι → V → ℝ}

/-- **The limit equation.** -/
theorem lreg_limit_equation {ι' : Type*} [Fintype ι'] (e : OrthonormalBasis ι' ℝ V)
    (hT : IsOpen T) (hBT : closedBall c r ⊆ T)
    (hA : ContDiffOn ℝ ∞ A T) (hAsymm : ∀ y ∈ T, ∀ a a' : V, ⟪A y a, a'⟫ = ⟪a, A y a'⟫)
    (hB : ∀ j K, ContDiffOn ℝ ∞ (Bc j K) T) (hC : ∀ j K, ContDiffOn ℝ ∞ (Cc j K) T)
    (hcc : ∀ j K, ContDiffOn ℝ ∞ (cc j K) T) (hzz : ∀ j, ContDiffOn ℝ ∞ (zz j) T)
    {b : ℕ → ι → V → ℝ} (hb : ∀ k j, ContDiffOn ℝ ∞ (b k j) T)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → V → ℝ} {G : ι → V → V}
    (hweak : ∀ j, HasWeakGradOn (ball c r) (u j) (G j))
    (hmu : ∀ j, MemLp (u j) 2 (volume.restrict (closedBall c r)))
    (hmG : ∀ j, MemLp (G j) 2 (volume.restrict (closedBall c r)))
    (hconvu : ∀ j, Tendsto (fun k ↦ eLpNorm (b (φ k) j - u j) 2
      (volume.restrict (closedBall c r))) atTop (𝓝 0))
    (hconvG : ∀ j, Tendsto (fun k ↦ eLpNorm (gradient (b (φ k) j) - G j) 2
      (volume.restrict (closedBall c r))) atTop (𝓝 0))
    (hlim : ∀ j ψ, IsTestFunctionOn (ball c r) ψ →
      Tendsto (fun k ↦ (∫ y, lregInt A Bc Cc cc (b k) j ψ y) - ∫ y, zz j y * ψ y) atTop (𝓝 0))
    (j : ι) {ψ : V → ℝ} (hψ : IsTestFunctionOn (ball c r) ψ) :
    ∫ x, ⟪A x (G j x) - ∑ K, u K x • (Cc j K x - Bc j K x), gradient ψ x⟫ =
      -∫ x, (∑ K, (cc j K x - lregDiv e (Cc j K) x) * u K x + -zz j x) * ψ x := by
  classical
  set B := closedBall c r with hBdef
  have hBc : IsCompact B := isCompact_closedBall c r
  have hΩT : ball c r ⊆ T := ball_subset_closedBall.trans hBT
  set K₀ := tsupport ψ with hK₀def
  have hK₀ : IsCompact K₀ := hψ.2.1
  have hK₀B : K₀ ⊆ B := hψ.2.2.trans ball_subset_closedBall
  have hK₀T : K₀ ⊆ T := hK₀B.trans hBT
  have hcl : IsClosed K₀ := isClosed_tsupport ψ
  have hψc : Continuous ψ := hψ.1.continuous
  have hgψ : Continuous (gradient ψ) :=
    continuousOn_univ.1 (continuousOn_gradient isOpen_univ (hψ.1.contDiffOn.of_le (by simp)))
  have hgψ0 : ∀ y ∉ K₀, gradient ψ y = 0 := fun y hy ↦ by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
  have hψ0 : ∀ y ∉ K₀, ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have key : ∀ f : V → ℝ, ContinuousOn f T → (∀ y ∉ K₀, f y = 0) →
      Continuous f ∧ tsupport f ⊆ K₀ := fun f hf h0 ↦
    ⟨lreg_continuous_of_zero_off hT hcl hK₀T hf h0, tsupport_subset_of_eq_zero hcl h0⟩
  have keyV : ∀ f : V → V, ContinuousOn f T → (∀ y ∉ K₀, f y = 0) →
      Continuous f ∧ tsupport f ⊆ K₀ := fun f hf h0 ↦
    ⟨lreg_continuous_of_zero_off hT hcl hK₀T hf h0, tsupport_subset_of_eq_zero hcl h0⟩
  -- the test fields
  set θ₁ : V → V := fun y ↦ A y (gradient ψ y) with hθ₁
  obtain ⟨hθ₁c, hθ₁K⟩ := keyV θ₁ (hA.continuousOn.clm_apply hgψ.continuousOn)
    (fun y hy ↦ by simp [hθ₁, hgψ0 y hy])
  set θ₂ : ι → V → ℝ := fun K y ↦ ⟪Bc j K y, gradient ψ y⟫ + cc j K y * ψ y with hθ₂
  have h2 : ∀ K, Continuous (θ₂ K) ∧ tsupport (θ₂ K) ⊆ K₀ := fun K ↦
    key _ (((hB j K).continuousOn.inner hgψ.continuousOn).add
      ((hcc j K).continuousOn.mul hψc.continuousOn))
      (fun y hy ↦ by
        simp only [hθ₂, hgψ0 y hy, hψ0 y hy, inner_zero_right, mul_zero, add_zero])
  set θ₃ : ι → V → V := fun K y ↦ ψ y • Cc j K y with hθ₃
  have h3 : ∀ K, Continuous (θ₃ K) ∧ tsupport (θ₃ K) ⊆ K₀ := fun K ↦
    keyV _ (hψc.continuousOn.smul (hC j K).continuousOn) (fun y hy ↦ by simp [hθ₃, hψ0 y hy])
  set θ₄ : ι → V → ℝ := fun K y ↦ ⟪Cc j K y, gradient ψ y⟫ + lregDiv e (Cc j K) y * ψ y with hθ₄
  have h4 : ∀ K, Continuous (θ₄ K) ∧ tsupport (θ₄ K) ⊆ K₀ := fun K ↦
    key _ (((hC j K).continuousOn.inner hgψ.continuousOn).add
      ((contDiffOn_lregDiv e hT (hC j K)).continuousOn.mul hψc.continuousOn))
      (fun y hy ↦ by
        simp only [hθ₄, hgψ0 y hy, hψ0 y hy, inner_zero_right, mul_zero, add_zero])
  set w : ι → V → ℝ := fun K y ↦ ⟪Cc j K y - Bc j K y, gradient ψ y⟫ with hw
  have h5 : ∀ K, Continuous (w K) ∧ tsupport (w K) ⊆ K₀ := fun K ↦
    key _ ((((hC j K).sub (hB j K)).continuousOn).inner hgψ.continuousOn)
      (fun y hy ↦ by simp only [hw, hgψ0 y hy, inner_zero_right])
  set dψ : ι → V → ℝ := fun K y ↦ (cc j K y - lregDiv e (Cc j K) y) * ψ y with hdψ
  have h6 : ∀ K, Continuous (dψ K) ∧ tsupport (dψ K) ⊆ K₀ := fun K ↦
    key _ (((hcc j K).continuousOn.sub (contDiffOn_lregDiv e hT (hC j K)).continuousOn).mul
      hψc.continuousOn) (fun y hy ↦ by simp [hdψ, hψ0 y hy])
  have h7 : Continuous (fun y ↦ zz j y * ψ y) ∧ tsupport (fun y ↦ zz j y * ψ y) ⊆ K₀ :=
    key _ ((hzz j).continuousOn.mul hψc.continuousOn) (fun y hy ↦ by simp [hψ0 y hy])
  -- memberships
  have hgradT : ∀ k i, ContinuousOn (gradient (b k i)) T := fun k i ↦
    continuousOn_gradient hT ((hb k i).of_le (by simp))
  have hmemv : ∀ k i, MemLp (b (φ k) i) 2 (volume.restrict K₀) := fun k i ↦
    lreg_memLp_mono hK₀B (memLp_two_of_continuousOn hBc ((hb _ i).continuousOn.mono hBT))
  have hmemg : ∀ k i, MemLp (gradient (b (φ k) i)) 2 (volume.restrict K₀) := fun k i ↦
    lreg_memLp_mono hK₀B (memLp_two_of_continuousOn hBc ((hgradT _ i).mono hBT))
  have hmu' : ∀ i, MemLp (u i) 2 (volume.restrict K₀) := fun i ↦ lreg_memLp_mono hK₀B (hmu i)
  have hmG' : ∀ i, MemLp (G i) 2 (volume.restrict K₀) := fun i ↦ lreg_memLp_mono hK₀B (hmG i)
  -- the pointwise identity
  have hpt : ∀ (b' : ι → V → ℝ) y, lregInt A Bc Cc cc b' j ψ y =
      ⟪gradient (b' j) y, θ₁ y⟫ + ∑ K, ⟪b' K y, θ₂ K y⟫ + ∑ K, ⟪gradient (b' K) y, θ₃ K y⟫ := by
    intro b' y
    unfold lregInt
    by_cases hy : y ∈ T
    · have h1 : ⟪A y (gradient (b' j) y), gradient ψ y⟫ = ⟪gradient (b' j) y, θ₁ y⟫ :=
        hAsymm y hy _ _
      have h4 : ∑ K, ⟪Bc j K y, gradient ψ y⟫ * b' K y +
          ∑ K, (⟪Cc j K y, gradient (b' K) y⟫ + cc j K y * b' K y) * ψ y =
          ∑ K, ⟪b' K y, θ₂ K y⟫ + ∑ K, ⟪gradient (b' K) y, θ₃ K y⟫ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        simp only [hθ₂, hθ₃, real_inner_eq_mul, inner_smul_right]
        rw [real_inner_comm (gradient (b' K) y)]
        ring
      linarith [h1, h4]
    · have hy' : y ∉ K₀ := fun h ↦ hy (hK₀T h)
      simp only [hθ₁, hθ₂, hθ₃, hgψ0 y hy', hψ0 y hy', map_zero, inner_zero_right,
        zero_smul, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  -- integrability
  have i1 : ∀ k, Integrable (fun y ↦ ⟪gradient (b (φ k) j) y, θ₁ y⟫) := fun k ↦
    integrable_inner_of_tsupport hK₀ (hmemg k j) hθ₁c hθ₁K
  have i2 : ∀ k K, Integrable (fun y ↦ ⟪b (φ k) K y, θ₂ K y⟫) := fun k K ↦
    integrable_inner_of_tsupport hK₀ (hmemv k K) (h2 K).1 (h2 K).2
  have i3 : ∀ k K, Integrable (fun y ↦ ⟪gradient (b (φ k) K) y, θ₃ K y⟫) := fun k K ↦
    integrable_inner_of_tsupport hK₀ (hmemg k K) (h3 K).1 (h3 K).2
  have hsplit : ∀ k, ∫ y, lregInt A Bc Cc cc (b (φ k)) j ψ y =
      (∫ y, ⟪gradient (b (φ k) j) y, θ₁ y⟫) + ∑ K, (∫ y, ⟪b (φ k) K y, θ₂ K y⟫) +
        ∑ K, (∫ y, ⟪gradient (b (φ k) K) y, θ₃ K y⟫) := by
    intro k
    have hf : (fun y ↦ lregInt A Bc Cc cc (b (φ k)) j ψ y) = fun y ↦
        ⟪gradient (b (φ k) j) y, θ₁ y⟫ + ∑ K, ⟪b (φ k) K y, θ₂ K y⟫ +
          ∑ K, ⟪gradient (b (φ k) K) y, θ₃ K y⟫ := funext fun y ↦ hpt _ y
    have hS2 := integrable_finsetSum (Finset.univ : Finset ι) fun K _ ↦ i2 k K
    have hS3 := integrable_finsetSum (Finset.univ : Finset ι) fun K _ ↦ i3 k K
    have hS12 : Integrable (fun y ↦ ⟪gradient (b (φ k) j) y, θ₁ y⟫ +
        ∑ K, ⟪b (φ k) K y, θ₂ K y⟫) := (i1 k).add hS2
    rw [hf, integral_add hS12 hS3, integral_add (i1 k) hS2,
      integral_finsetSum _ fun K _ ↦ i2 k K, integral_finsetSum _ fun K _ ↦ i3 k K]
  have t1 : Tendsto (fun k ↦ ∫ y, ⟪gradient (b (φ k) j) y, θ₁ y⟫) atTop
      (𝓝 (∫ y, ⟪G j y, θ₁ y⟫)) :=
    tendsto_integral_inner_of_tsupport hK₀ (fun k ↦ hmemg k j) (hmG' j) hθ₁c hθ₁K
      (lreg_tendsto_mono hK₀B (hconvG j))
  have t2 : ∀ K, Tendsto (fun k ↦ ∫ y, ⟪b (φ k) K y, θ₂ K y⟫) atTop
      (𝓝 (∫ y, ⟪u K y, θ₂ K y⟫)) := fun K ↦
    tendsto_integral_inner_of_tsupport hK₀ (fun k ↦ hmemv k K) (hmu' K) (h2 K).1 (h2 K).2
      (lreg_tendsto_mono hK₀B (hconvu K))
  have t3 : ∀ K, Tendsto (fun k ↦ ∫ y, ⟪gradient (b (φ k) K) y, θ₃ K y⟫) atTop
      (𝓝 (∫ y, ⟪G K y, θ₃ K y⟫)) := fun K ↦
    tendsto_integral_inner_of_tsupport hK₀ (fun k ↦ hmemg k K) (hmG' K) (h3 K).1 (h3 K).2
      (lreg_tendsto_mono hK₀B (hconvG K))
  have hL := (t1.add (tendsto_finsetSum (Finset.univ : Finset ι) fun K _ ↦ t2 K)).add
    (tendsto_finsetSum (Finset.univ : Finset ι) fun K _ ↦ t3 K)
  have hZ : Tendsto (fun k ↦ ∫ y, lregInt A Bc Cc cc (b (φ k)) j ψ y) atTop
      (𝓝 (∫ y, zz j y * ψ y)) :=
    tendsto_sub_nhds_zero_iff.1
      (show Tendsto (fun k ↦ (∫ y, lregInt A Bc Cc cc (b (φ k)) j ψ y) -
        ∫ y, zz j y * ψ y) atTop (𝓝 0) from (hlim j ψ hψ).comp hφ.tendsto_atTop)
  simp_rw [← hsplit] at hL
  have hLZ := tendsto_nhds_unique hL hZ
  -- the integration by parts
  have iu : ∀ K (f : V → ℝ), Continuous f → tsupport f ⊆ K₀ → Integrable (fun y ↦ u K y * f y) :=
    fun K f hf hfK ↦ lreg_integrable_mul hK₀ (hmu' K) hf hfK
  have e3 : ∀ K, ∫ y, ⟪G K y, θ₃ K y⟫ = -∫ y, u K y * θ₄ K y := by
    intro K
    have hibp := lreg_integral_inner_mul e (isOpen_ball (x := c) (ε := r)) (hweak K)
      ((hC j K).mono hΩT) hψ
    have hl : ∫ y, ⟪G K y, θ₃ K y⟫ = ∫ y, ⟪G K y, Cc j K y⟫ * ψ y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [hθ₃, inner_smul_right]; ring)
    rw [hl, hibp]
  have e2 : ∀ K, ∫ y, ⟪u K y, θ₂ K y⟫ = ∫ y, u K y * θ₂ K y := fun K ↦
    integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_eq_mul _ _)
  have eK : ∀ K, (∫ y, ⟪u K y, θ₂ K y⟫) + ∫ y, ⟪G K y, θ₃ K y⟫ =
      -(∫ y, u K y * w K y) + ∫ y, u K y * dψ K y := by
    intro K
    have hneg : Integrable (fun y ↦ -(u K y * w K y)) :=
      (iu K _ (h5 K).1 (h5 K).2).neg
    rw [e2, e3, ← sub_eq_add_neg, ← integral_sub (iu K _ (h2 K).1 (h2 K).2)
      (iu K _ (h4 K).1 (h4 K).2), ← integral_neg, ← integral_add hneg
      (iu K _ (h6 K).1 (h6 K).2)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hθ₂, hθ₄, hw, hdψ, inner_sub_left]
    ring
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) fun K _ ↦ eK K
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  -- the two sides of the goal
  have hL1 : ∫ x, ⟪A x (G j x) - ∑ K, u K x • (Cc j K x - Bc j K x), gradient ψ x⟫ =
      (∫ y, ⟪G j y, θ₁ y⟫) - ∑ K, (∫ y, u K y * w K y) := by
    have hpt1 : ∀ x, ⟪A x (G j x) - ∑ K, u K x • (Cc j K x - Bc j K x), gradient ψ x⟫ =
        ⟪G j x, θ₁ x⟫ - ∑ K, u K x * w K x := by
      intro x
      rw [inner_sub_left, sum_inner]
      congr 1
      · by_cases hx : x ∈ T
        · exact hAsymm x hx _ _
        · have hx' : x ∉ K₀ := fun h ↦ hx (hK₀T h)
          simp only [hθ₁, hgψ0 x hx', map_zero, inner_zero_right]
      · exact Finset.sum_congr rfl fun K _ ↦ by simp only [hw, real_inner_smul_left]
    have hiG : Integrable (fun y ↦ ⟪G j y, θ₁ y⟫) :=
      integrable_inner_of_tsupport hK₀ (hmG' j) hθ₁c hθ₁K
    have hiS := integrable_finsetSum (Finset.univ : Finset ι) fun K _ ↦
      iu K _ (h5 K).1 (h5 K).2
    rw [integral_congr_ae (Eventually.of_forall hpt1), integral_sub hiG hiS,
      integral_finsetSum _ fun K _ ↦ iu K _ (h5 K).1 (h5 K).2]
  have hR1 : ∫ x, (∑ K, (cc j K x - lregDiv e (Cc j K) x) * u K x + -zz j x) * ψ x =
      (∑ K, ∫ y, u K y * dψ K y) - ∫ y, zz j y * ψ y := by
    have hpt2 : ∀ x, (∑ K, (cc j K x - lregDiv e (Cc j K) x) * u K x + -zz j x) * ψ x =
        ∑ K, u K x * dψ K x - zz j x * ψ x := by
      intro x
      rw [add_mul, Finset.sum_mul, neg_mul, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun K _ ↦ by simp only [hdψ]; ring
    have hiS := integrable_finsetSum (Finset.univ : Finset ι) fun K _ ↦
      iu K _ (h6 K).1 (h6 K).2
    have hiz : Integrable (fun y ↦ zz j y * ψ y) :=
      h7.1.integrable_of_hasCompactSupport (hK₀.of_isClosed_subset (isClosed_tsupport _) h7.2)
    rw [integral_congr_ae (Eventually.of_forall hpt2), integral_sub hiS hiz,
      integral_finsetSum _ fun K _ ↦ iu K _ (h6 K).1 (h6 K).2]
  rw [hL1, hR1]
  linarith [hLZ, hsum]


end Eq

end RicciGeometry
