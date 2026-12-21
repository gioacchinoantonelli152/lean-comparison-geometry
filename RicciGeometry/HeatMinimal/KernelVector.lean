module

public import RicciGeometry.HeatMinimal.KernelVectorRep
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Kernel vectors

For `U` open with eigendata `E : HmEig hμ hU` and `s > 0`:

* `hmKer E s x ∈ L²(U)`: the Riesz vector of `g ↦ (P_s g)~(x)` (for `x ∈ U`; `0` otherwise),
  `hmKer_inner : ⟪hmKer E s x, g⟫ = hmSGRep E s g x`;
* `hmKer_contMDiffOn`: `x ↦ hmKer E s x` is `C^∞` from `U` into `L²(U)`;
* `hmKer_chart_bound`: its derivatives in a chart are bounded on `closedBall y₀ ρ` by a constant
  independent of `U` and of the eigendata, whenever `closedBall y₀ ε ⊆ chartΩ x₀ U`, `ρ < ε`.

Proof of smoothness: the finite partial sums `k^S_x = Σ_{i ∈ S} (P_s b_i)~(x) b_i` are smooth with
`⟪a, k^S_x⟫ = (P_s Π_S a)~(x)`, so the dual-norm formula `hmNorm_multilinear_eq_sup` and
`hmSGRep_localBound` bound all derivatives of `k^S` uniformly in `S`; `k^S → k` pointwise (Bessel),
and `contDiffOn_of_tendsto_of_bounded` gives the limit.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

variable {hU : IsOpen U} [SigmaCompactSpace M]

/-- The evaluation functional `g ↦ (P_s g)~(x)` is bounded (`x ∈ U`). -/
theorem hmEval_clm (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) {x : M} (hx : x ∈ U) :
    ∃ L : HmL2 μ U →L[ℝ] ℝ, ∀ g, L g = hmSGRep E s g x := by
  obtain ⟨r, hr, hrΩ⟩ := hm_exists_ball (n := n) hU hx
  have hKT : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    hrΩ.trans inter_subset_left
  obtain ⟨C, hC0, hC⟩ := hmSGRep_localBound hμ x (half_pos hr) (half_lt_self hr) hKT hs 0
  refine ⟨(hmEvalLin E hs hx).mkContinuous C fun g ↦ ?_, fun g ↦ rfl⟩
  obtain ⟨f, hf, hfeq, hb⟩ := hC U hU E hrΩ g
  have hy₀ : extChartAt 𝓘(ℝ, 𝔼 n) x x ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r / 2) :=
    mem_ball_self (half_pos hr)
  have h1 := hb 0 le_rfl _ (ball_subset_closedBall hy₀)
  rw [norm_iteratedFDeriv_zero] at h1
  have e : hmEvalLin E hs hx g = f (extChartAt 𝓘(ℝ, 𝔼 n) x x) := by
    rw [hfeq _ hy₀, extChartAt_to_inv]; rfl
  rw [e]
  exact h1

open scoped Classical in
/-- **The kernel vector** `k^s_x ∈ L²(U)`: the Riesz representative of `g ↦ (P_s g)~(x)` for
`x ∈ U`, `s > 0`; zero otherwise. -/
def hmKer (E : HmEig hμ hU) (s : ℝ) (x : M) : HmL2 μ U :=
  if h : 0 < s ∧ x ∈ U then
    (InnerProductSpace.toDual ℝ (HmL2 μ U)).symm (Classical.choose (hmEval_clm E h.1 h.2))
  else 0

theorem hmKer_inner (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) {x : M} (hx : x ∈ U) (g : HmL2 μ U) :
    ⟪hmKer E s x, g⟫ = hmSGRep E s g x := by
  have h : 0 < s ∧ x ∈ U := ⟨hs, hx⟩
  simp only [hmKer, hs, hx, and_self, ↓reduceDIte]
  rw [InnerProductSpace.toDual_symm_apply]
  exact Classical.choose_spec (hmEval_clm E h.1 h.2) g

theorem hmKer_of_notMem (E : HmEig hμ hU) (s : ℝ) {x : M} (hx : x ∉ U) : hmKer E s x = 0 := by
  simp only [hmKer, hx, and_false, ↓reduceDIte]

/-! ### Partial sums -/

/-- The finite partial sum `Σ_{i ∈ S} (P_s b_i)~(x) b_i` of the kernel vector. -/
def hmKS (E : HmEig hμ hU) (s : ℝ) (S : Finset E.ι) (x : M) : HmL2 μ U :=
  ∑ i ∈ S, hmSGRep E s (E.b i) x • (E.b i : HmL2 μ U)

/-- The finite-rank projection `Π_S a = Σ_{i ∈ S} ⟪b_i, a⟫ b_i`. -/
def hmPi (E : HmEig hμ hU) (S : Finset E.ι) (a : HmL2 μ U) : HmL2 μ U :=
  ∑ i ∈ S, ⟪(E.b i : HmL2 μ U), a⟫ • (E.b i : HmL2 μ U)

theorem hmKS_inner (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) {x : M} (hx : x ∈ U) (S : Finset E.ι)
    (a : HmL2 μ U) : ⟪a, hmKS E s S x⟫ = hmSGRep E s (hmPi E S a) x := by
  have e : hmSGRep E s (hmPi E S a) x = hmEvalLin E hs hx (hmPi E S a) := rfl
  rw [e, hmPi, map_sum, hmKS, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_smul_right, hmEvalLin_apply, smul_eq_mul, real_inner_comm]
  ring

theorem hmPi_norm_le (E : HmEig hμ hU) (S : Finset E.ι) (a : HmL2 μ U) :
    ‖hmPi E S a‖ ≤ ‖a‖ := by
  have hon := E.b.orthonormal
  have h1 : ‖hmPi E S a‖ ^ 2 = ∑ i ∈ S, ⟪(E.b i : HmL2 μ U), a⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪hmPi E S a, hmPi E S a⟫ =
        ∑ i ∈ S, ⟪(E.b i : HmL2 μ U), a⟫ * ⟪(E.b i : HmL2 μ U), hmPi E S a⟫ := by
      nth_rw 1 [hmPi]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [this]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hmPi, hon.inner_right_sum (fun i ↦ ⟪(E.b i : HmL2 μ U), a⟫) hi]
    ring
  have h2 := hon.sum_inner_products_le a (s := S)
  simp only [Real.norm_eq_abs, sq_abs] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1 ▸ h2)

theorem hm_rep_contDiffOn (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y ↦ hmSGRep E s g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (chartΩ (n := n) x₀ U) := by
  have h1 := (hmSGRep_spec E hs g).1
  have h3 := h1.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left)
    (fun y hy ↦ hy.2)
  exact contMDiffOn_iff_contDiffOn.1 h3

theorem hmKS_contDiffOn (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (S : Finset E.ι) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y ↦ hmKS E s S ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (chartΩ (n := n) x₀ U) := by
  unfold hmKS
  exact ContDiffOn.sum fun i _ ↦ (hm_rep_contDiffOn E hs _ x₀).smul contDiffOn_const

/-- **Uniform derivative bounds for the partial sums.** -/
theorem hm_kS_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ S : Finset E.ι, ∀ y ∈ ball y₀ ρ,
      ‖iteratedFDeriv ℝ m (fun y ↦ hmKS E s S ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) y‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hmSGRep_localBound hμ x₀ hρ hρε hKT hs m
  refine ⟨C, hC0, fun U hU E hKΩ S y hy ↦ ?_⟩
  have hBΩ : ball y₀ ρ ⊆ chartΩ (n := n) x₀ U :=
    (ball_subset_ball hρε.le).trans (ball_subset_closedBall.trans hKΩ)
  have hsm : ContDiffOn ℝ ∞ (fun y ↦ hmKS E s S ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (ball y₀ ρ) := (hmKS_contDiffOn E hs S x₀).mono hBΩ
  refine (hmNorm_multilinear_eq_sup (ι := Fin m) (E := fun _ ↦ 𝔼 n) (H := HmL2 μ U) _).2
    fun a ha ↦ ?_
  have hm' : ((m : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have s1 : iteratedFDeriv ℝ m (fun y ↦ hmKS E s S ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) y =
      iteratedFDerivWithin ℝ m (fun y ↦ hmKS E s S ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (ball y₀ ρ) y := (iteratedFDerivWithin_of_isOpen m isOpen_ball hy).symm
  have s2 := ContinuousLinearMap.iteratedFDerivWithin_comp_left (innerSL ℝ a)
    (hsm.contDiffWithinAt hy) isOpen_ball.uniqueDiffOn hy hm'
  obtain ⟨f, hf, hfeq, hb⟩ := hC U hU E hKΩ (hmPi E S a)
  have s3 : EqOn (innerSL ℝ a ∘ fun y ↦ hmKS E s S ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) f
      (ball y₀ ρ) := fun y' hy' ↦ by
    simp only [Function.comp, innerSL_apply_apply]
    rw [hmKS_inner E hs (hBΩ hy').2, hfeq y' hy']
  have s4 := iteratedFDerivWithin_congr (𝕜 := ℝ) s3 hy m
  rw [s1, ← s2, s4, iteratedFDerivWithin_of_isOpen m isOpen_ball hy]
  refine (hb m le_rfl y (ball_subset_closedBall hy)).trans ?_
  calc C * ‖hmPi E S a‖ ≤ C * 1 := by
        gcongr
        exact (hmPi_norm_le E S a).trans ha
    _ = C := mul_one C

/-- Smoothness and uniform bounds of the kernel vector in a chart ball. -/
theorem hmKer_chart_aux (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U →
      ContDiffOn ℝ ∞ (fun y ↦ hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (ball y₀ ρ) ∧
      ∀ y ∈ ball y₀ ρ,
        ‖iteratedFDeriv ℝ m (fun y ↦ hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) y‖ ≤ C := by
  choose C hC0 hC using fun m' ↦ hm_kS_bound hμ x₀ hρ hρε hKT hs m'
  refine ⟨C m, hC0 m, fun U hU E hKΩ ↦ ?_⟩
  have hBΩ : ball y₀ ρ ⊆ chartΩ (n := n) x₀ U :=
    (ball_subset_ball hρε.le).trans (ball_subset_closedBall.trans hKΩ)
  have := E.countable
  obtain ⟨S, hS⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset E.ι))
  have hlim : ∀ y ∈ ball y₀ ρ, Tendsto
      (fun j ↦ hmKS E s (S j) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) atTop
      (𝓝 (hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) := by
    intro y hy
    have hx : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ U := (hBΩ hy).2
    set k := hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) with hk
    have hrepr : ∀ i, hmSGRep E s (E.b i) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
        E.b.repr k i := fun i ↦ by
      rw [HilbertBasis.repr_apply_apply, real_inner_comm, hk, hmKer_inner E hs hx]
    have h2 : Tendsto (fun T : Finset E.ι ↦ ∑ i ∈ T, E.b.repr k i • (E.b i : HmL2 μ U)) atTop
        (𝓝 k) := E.b.hasSum_repr k
    refine (h2.comp hS).congr fun j ↦ ?_
    simp only [Function.comp, hmKS, hrepr]
  obtain ⟨h1, -, h3⟩ := contDiffOn_of_tendsto_of_bounded
    (f := fun j y ↦ hmKS E s (S j) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (g := fun y ↦ hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (y₀ := y₀) (ε := ρ)
    (fun j ↦ (hmKS_contDiffOn E hs (S j) x₀).mono hBΩ)
    (fun m' ↦ ⟨C m', fun j y hy ↦ hC m' U hU E hKΩ (S j) y hy⟩) hlim
  exact ⟨h1, h3 m (C m) fun j y hy ↦ hC m U hU E hKΩ (S j) y hy⟩

/-- **`x ↦ hmKer E s x` is `C^∞` from `U` into `L²(U)`.** -/
theorem hmKer_contMDiffOn (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, HmL2 μ U) ∞ (hmKer E s) U := by
  intro z hz
  obtain ⟨r, hr, hrΩ⟩ := hm_exists_ball (n := n) hU hz
  have hKT : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) z z) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) z).target :=
    hrΩ.trans inter_subset_left
  obtain ⟨C, -, hC⟩ := hmKer_chart_aux hμ z (half_pos hr) (half_lt_self hr) hKT hs 0
  obtain ⟨hsm, -⟩ := hC U hU E hrΩ
  have hzs : z ∈ (chartAt (𝔼 n) z).source := mem_chart_source (𝔼 n) z
  have h1 := (hsm.contDiffAt (ball_mem_nhds _ (half_pos hr))).comp_contMDiffAt
    (contMDiffAt_extChartAt' hzs)
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) z).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) z)] with w hw
  simp only [Function.comp, (extChartAt 𝓘(ℝ, 𝔼 n) z).left_inv hw]

/-- **Domain-uniform chart bound for the kernel vector.** -/
theorem hmKer_chart_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ C : ℝ, ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ y ∈ closedBall y₀ ρ,
      ‖iteratedFDeriv ℝ m (fun y ↦ hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) y‖ ≤ C := by
  have hρ' : 0 < (ρ + ε) / 2 := by linarith
  have hρ'ε : (ρ + ε) / 2 < ε := by linarith
  obtain ⟨C, -, hC⟩ := hmKer_chart_aux hμ x₀ hρ' hρ'ε hKT hs m
  exact ⟨C, fun U hU E hKΩ y hy ↦
    (hC U hU E hKΩ).2 y (closedBall_subset_ball (by linarith) hy)⟩

end RicciGeometry
