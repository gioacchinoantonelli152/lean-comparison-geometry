module

public import RicciGeometry.HeatMinimal.DirichletKernelSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The Dirichlet heat kernel: domain-uniform bounds; the kernel of `U`

* `hm_triple_iteratedFDeriv_bound`: derivative bounds for `q ↦ ⟪f q.1.1, P q.2 (g q.1.2)⟫` from
  bounds on `f`, `g`, `P` (Leibniz for bounded bilinear maps, twice);
* `hmHeatKerE_chart_triple_bound`: in two chart balls `closedBall yᵢ εᵢ` inside the chart domains of
  `U` and for times `t ≥ a > 0`, the derivatives of `p_U` on `closedBall yᵢ ρᵢ` (`ρᵢ < εᵢ`) are
  bounded uniformly in `U` and in the eigendata (room inside the domain is needed);
* the main statements for `hmHeatKer hμ U` (precompact open `U`): `hmHeatKer_symm`,
  `hmHeatKer_smooth`, `hmHeatKer_semigroup`, `hmHeatKer_heat`, `hmHeatKer_initial`,
  `hmHeatKer_chart_triple_bound`.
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

/-! ### Abstract derivative bounds -/

/-- Derivatives of `f ∘ L` for a continuous linear `L` with `‖L‖ ≤ 1`. -/
theorem hm_iteratedFDeriv_comp_clm_le {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set V} (hO : IsOpen O) {f : V → F} (hf : ContDiffOn ℝ ∞ f O) (L : W →L[ℝ] V)
    (hL : ‖L‖ ≤ 1) (i : ℕ) {A : ℝ} (hA : ∀ y ∈ O, ‖iteratedFDeriv ℝ i f y‖ ≤ A) :
    ∀ w ∈ L ⁻¹' O, ‖iteratedFDeriv ℝ i (f ∘ L) w‖ ≤ A := by
  intro w hw
  have hw' : L w ∈ O := hw
  have hO' : IsOpen (L ⁻¹' O) := hO.preimage L.continuous
  have hi : ((i : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [← iteratedFDerivWithin_of_isOpen i hO' hw,
    L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn hO'.uniqueDiffOn hw' hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDerivWithin_of_isOpen i hO hw']
  have hp : ∏ _j : Fin i, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc ‖iteratedFDeriv ℝ i f (L w)‖ * ∏ _j : Fin i, ‖L‖
      ≤ ‖iteratedFDeriv ℝ i f (L w)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ A := by rw [mul_one]; exact hA _ hw'

/-- **Derivative bounds for `q ↦ ⟪f q.1.1, P q.2 (g q.1.2)⟫`** from bounds on `f`, `g`, `P`. -/
theorem hm_triple_iteratedFDeriv_bound {V₁ V₂ H : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {O₁ : Set V₁} {O₂ : Set V₂} {O₃ : Set ℝ} (ho₁ : IsOpen O₁)
    (ho₂ : IsOpen O₂) (ho₃ : IsOpen O₃) {f : V₁ → H} {g : V₂ → H} {P : ℝ → H →L[ℝ] H}
    (hf : ContDiffOn ℝ ∞ f O₁) (hg : ContDiffOn ℝ ∞ g O₂) (hP : ContDiffOn ℝ ∞ P O₃)
    {A B D : ℕ → ℝ} (hA : ∀ i, ∀ y ∈ O₁, ‖iteratedFDeriv ℝ i f y‖ ≤ A i)
    (hB : ∀ i, ∀ y ∈ O₂, ‖iteratedFDeriv ℝ i g y‖ ≤ B i)
    (hD : ∀ i, ∀ y ∈ O₃, ‖iteratedFDeriv ℝ i P y‖ ≤ D i) (m : ℕ) :
    ∀ q ∈ (O₁ ×ˢ O₂) ×ˢ O₃,
      ‖iteratedFDeriv ℝ m (fun q : (V₁ × V₂) × ℝ ↦ ⟪f q.1.1, P q.2 (g q.1.2)⟫) q‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i *
          ∑ j ∈ Finset.range (m - i + 1), ((m - i).choose j : ℝ) * D j * B (m - i - j) := by
  intro q hq
  have hO : IsOpen ((O₁ ×ˢ O₂) ×ˢ O₃) := (ho₁.prod ho₂).prod ho₃
  have hUD := hO.uniqueDiffOn (𝕜 := ℝ)
  have hA0 : ∀ i, 0 ≤ A i := fun i ↦ (norm_nonneg _).trans (hA i _ hq.1.1)
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ (norm_nonneg _).trans (hB i _ hq.1.2)
  have hD0 : ∀ i, 0 ≤ D i := fun i ↦ (norm_nonneg _).trans (hD i _ hq.2)
  set L₁ : (V₁ × V₂) × ℝ →L[ℝ] V₁ :=
    (ContinuousLinearMap.fst ℝ V₁ V₂).comp (ContinuousLinearMap.fst ℝ (V₁ × V₂) ℝ)
  set L₂ : (V₁ × V₂) × ℝ →L[ℝ] V₂ :=
    (ContinuousLinearMap.snd ℝ V₁ V₂).comp (ContinuousLinearMap.fst ℝ (V₁ × V₂) ℝ)
  set L₃ : (V₁ × V₂) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V₁ × V₂) ℝ
  have hf₀ := ContinuousLinearMap.norm_fst_le ℝ (V₁ × V₂) ℝ
  have hL₁ : ‖L₁‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ V₁ V₂) hf₀ (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul]))
  have hL₂ : ‖L₂‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ V₁ V₂) hf₀ (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul]))
  have hL₃ : ‖L₃‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ (V₁ × V₂) ℝ
  have hF₁ : ContDiffOn ℝ ∞ (f ∘ L₁) ((O₁ ×ˢ O₂) ×ˢ O₃) :=
    hf.comp L₁.contDiff.contDiffOn fun p hp ↦ hp.1.1
  have hF₂ : ContDiffOn ℝ ∞ (g ∘ L₂) ((O₁ ×ˢ O₂) ×ˢ O₃) :=
    hg.comp L₂.contDiff.contDiffOn fun p hp ↦ hp.1.2
  have hF₃ : ContDiffOn ℝ ∞ (P ∘ L₃) ((O₁ ×ˢ O₂) ×ˢ O₃) :=
    hP.comp L₃.contDiff.contDiffOn fun p hp ↦ hp.2
  have hb₁ : ∀ i, ‖iteratedFDerivWithin ℝ i (f ∘ L₁) ((O₁ ×ˢ O₂) ×ˢ O₃) q‖ ≤ A i := fun i ↦ by
    rw [iteratedFDerivWithin_of_isOpen i hO hq]
    exact hm_iteratedFDeriv_comp_clm_le ho₁ hf L₁ hL₁ i (hA i) q hq.1.1
  have hb₂ : ∀ i, ‖iteratedFDerivWithin ℝ i (g ∘ L₂) ((O₁ ×ˢ O₂) ×ˢ O₃) q‖ ≤ B i := fun i ↦ by
    rw [iteratedFDerivWithin_of_isOpen i hO hq]
    exact hm_iteratedFDeriv_comp_clm_le ho₂ hg L₂ hL₂ i (hB i) q hq.1.2
  have hb₃ : ∀ i, ‖iteratedFDerivWithin ℝ i (P ∘ L₃) ((O₁ ×ˢ O₂) ×ˢ O₃) q‖ ≤ D i := fun i ↦ by
    rw [iteratedFDerivWithin_of_isOpen i hO hq]
    exact hm_iteratedFDeriv_comp_clm_le ho₃ hP L₃ hL₃ i (hD i) q hq.2
  set G : (V₁ × V₂) × ℝ → H := fun p ↦ (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) ((P ∘ L₃) p)
    ((g ∘ L₂) p) with hG
  have hGs : ContDiffOn ℝ ∞ G ((O₁ ×ˢ O₂) ×ˢ O₃) := hF₃.clm_apply hF₂
  have hbG : ∀ k, ‖iteratedFDerivWithin ℝ k G ((O₁ ×ˢ O₂) ×ˢ O₃) q‖ ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * D j * B (k - j) := fun k ↦ by
    have hk : ((k : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    refine ((ContinuousLinearMap.id ℝ (H →L[ℝ] H)).norm_iteratedFDerivWithin_le_of_bilinear
      hF₃ hF₂ hUD hq hk).trans ?_
    refine (mul_le_mul ContinuousLinearMap.norm_id_le (Finset.sum_le_sum fun j _ ↦ ?_)
      (Finset.sum_nonneg fun j _ ↦ by positivity) zero_le_one).trans (by rw [one_mul])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb₃ j) (by positivity)) (hb₂ (k - j))
      (norm_nonneg _) (mul_nonneg (by positivity) (hD0 j))
  have e : (fun q : (V₁ × V₂) × ℝ ↦ ⟪f q.1.1, P q.2 (g q.1.2)⟫) =
      fun p ↦ (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) ((f ∘ L₁) p) (G p) := by
    funext p
    simp [hG, L₁, L₂, L₃, innerSL_apply_apply]
  have hm : ((m : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [e, ← iteratedFDerivWithin_of_isOpen m hO hq]
  refine ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).norm_iteratedFDerivWithin_le_of_bilinear
    hF₁ hGs hUD hq hm).trans ?_
  refine (mul_le_mul (norm_innerSL_le ℝ) (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ by positivity) zero_le_one).trans (by rw [one_mul])
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb₁ i) (by positivity)) (hbG (m - i))
    (norm_nonneg _) (mul_nonneg (by positivity) (hA0 i))

/-! ### Derivatives of the semigroup in time -/

/-- `‖∂^j_τ P_{τ-c}‖ = ‖D((-λ)^j e^{-λ(τ-c)})‖ ≤ j! (τ-c)^{-j}` for `τ > c`. -/
theorem hmSG_shift_iteratedFDeriv_le (E : HmEig hμ hU) (c : ℝ) (j : ℕ) {τ : ℝ} (hτ : c < τ) :
    ‖iteratedFDeriv ℝ j (fun τ : ℝ ↦ hmSG E.b E.hl (τ - c)) τ‖ ≤
      j.factorial * ((τ - c)⁻¹) ^ j := by
  have hpos : 0 < τ - c := by linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show iteratedDeriv j (fun τ : ℝ ↦ hmSG E.b E.hl (τ - c)) τ =
      iteratedDeriv j (hmSG E.b E.hl) (τ - c) from congrFun (iteratedDeriv_comp_sub_const j _ c) τ,
    ← iteratedDerivWithin_of_isOpen isOpen_Ioi (show τ - c ∈ Ioi (0 : ℝ) from hpos),
    hmSG_iteratedDeriv E.b E.hl j hpos]
  exact hmDiag_norm_le _ (by positivity) (abs_hmMult_le E.hl j hpos)

/-! ### Domain-uniform chart bounds for the kernel -/

section Bound

variable [SigmaCompactSpace M]

/-- **Domain-uniform chart triple bound.** For two chart balls
`closedBall y₁ ε₁` (chart at `x₁`) and `closedBall y₂ ε₂` (chart at `x₂`), radii `ρᵢ < εᵢ`, a time
`a > 0` and an order `m`, there is `C` such that for **every** open `U` and every eigendata `E`
with both closed balls inside the chart domains of `U`, all derivatives of order `m` of
`(y, y', t) ↦ p_U(Ψ₁ y, Ψ₂ y', t)` are bounded by `C` on
`(closedBall y₁ ρ₁ × closedBall y₂ ρ₂) × [a, ∞)`. -/
theorem hmHeatKerE_chart_triple_bound (hμ : IsRiemannianVolume n M μ) (x₁ x₂ : M)
    {y₁ y₂ : 𝔼 n} {ε₁ ε₂ ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρε₁ : ρ₁ < ε₁) (hρ₂ : 0 < ρ₂)
    (hρε₂ : ρ₂ < ε₂) (hK₁ : closedBall y₁ ε₁ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₁).target)
    (hK₂ : closedBall y₂ ε₂ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₂).target) {a : ℝ} (ha : 0 < a)
    (m : ℕ) :
    ∃ C : ℝ, ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₁ ε₁ ⊆ chartΩ (n := n) x₁ U → closedBall y₂ ε₂ ⊆ chartΩ (n := n) x₂ U →
      ∀ q ∈ (closedBall y₁ ρ₁ ×ˢ closedBall y₂ ρ₂) ×ˢ Ici a,
        ‖iteratedFDeriv ℝ m (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
          hmHeatKerE E ((extChartAt 𝓘(ℝ, 𝔼 n) x₁).symm q.1.1)
            ((extChartAt 𝓘(ℝ, 𝔼 n) x₂).symm q.1.2) q.2) q‖ ≤ C := by
  set s := a / 4 with hs_def
  have hs : 0 < s := by positivity
  have h₁ : 0 < (ρ₁ + ε₁) / 2 := by linarith
  have h₁' : (ρ₁ + ε₁) / 2 < ε₁ := by linarith
  have h₂ : 0 < (ρ₂ + ε₂) / 2 := by linarith
  have h₂' : (ρ₂ + ε₂) / 2 < ε₂ := by linarith
  choose A hA0 hA using fun i ↦ hmKer_chart_aux hμ x₁ h₁ h₁' hK₁ hs i
  choose B hB0 hB using fun i ↦ hmKer_chart_aux hμ x₂ h₂ h₂' hK₂ hs i
  set D : ℕ → ℝ := fun j ↦ j.factorial * (s⁻¹) ^ j
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i *
    ∑ j ∈ Finset.range (m - i + 1), ((m - i).choose j : ℝ) * D j * B (m - i - j),
    fun U hU E hU₁ hU₂ q hq ↦ ?_⟩
  have hO₃ : IsOpen (Ioi (3 * s)) := isOpen_Ioi
  have hP : ContDiffOn ℝ ∞ (fun τ : ℝ ↦ hmSG E.b E.hl (τ - 2 * s)) (Ioi (3 * s)) :=
    (hmSG_shift_contDiffOn E (2 * s)).mono fun τ hτ ↦ by
      simp only [mem_Ioi] at hτ ⊢; linarith
  have hD : ∀ j, ∀ τ ∈ Ioi (3 * s),
      ‖iteratedFDeriv ℝ j (fun τ : ℝ ↦ hmSG E.b E.hl (τ - 2 * s)) τ‖ ≤ D j := by
    intro j τ hτ
    have hτ' : 3 * s < τ := hτ
    refine (hmSG_shift_iteratedFDeriv_le E (2 * s) j (by linarith)).trans ?_
    have hle : (τ - 2 * s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hle j)
      (by positivity)
  have hmem : q ∈ (ball y₁ ((ρ₁ + ε₁) / 2) ×ˢ ball y₂ ((ρ₂ + ε₂) / 2)) ×ˢ Ioi (3 * s) :=
    ⟨⟨closedBall_subset_ball (by linarith) hq.1.1, closedBall_subset_ball (by linarith) hq.1.2⟩,
      by have : a ≤ q.2 := hq.2; show 3 * s < q.2; linarith⟩
  have hbd := hm_triple_iteratedFDeriv_bound isOpen_ball isOpen_ball hO₃
    (hA 0 U hU E hU₁).1 (hB 0 U hU E hU₂).1 hP (fun i ↦ (hA i U hU E hU₁).2)
    (fun i ↦ (hB i U hU E hU₂).2) hD m q hmem
  have hO : IsOpen ((ball y₁ ((ρ₁ + ε₁) / 2) ×ˢ ball y₂ ((ρ₂ + ε₂) / 2)) ×ˢ Ioi (3 * s)) :=
    (isOpen_ball.prod isOpen_ball).prod hO₃
  have hB₁ : ball y₁ ((ρ₁ + ε₁) / 2) ⊆ chartΩ (n := n) x₁ U :=
    (ball_subset_ball h₁'.le).trans (ball_subset_closedBall.trans hU₁)
  have hB₂ : ball y₂ ((ρ₂ + ε₂) / 2) ⊆ chartΩ (n := n) x₂ U :=
    (ball_subset_ball h₂'.le).trans (ball_subset_closedBall.trans hU₂)
  have hloc : (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
      hmHeatKerE E ((extChartAt 𝓘(ℝ, 𝔼 n) x₁).symm q.1.1)
        ((extChartAt 𝓘(ℝ, 𝔼 n) x₂).symm q.1.2) q.2) =ᶠ[𝓝 q]
      fun q ↦ ⟪hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₁).symm q.1.1),
        hmSG E.b E.hl (q.2 - 2 * s) (hmKer E s ((extChartAt 𝓘(ℝ, 𝔼 n) x₂).symm q.1.2))⟫ := by
    filter_upwards [hO.mem_nhds hmem] with p hp
    have hp2 : 3 * s < p.2 := hp.2
    exact hmHeatKerE_eq_inner_sg E hs (by linarith) _ _
  rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hbd

end Bound

/-! ### The kernel `hmHeatKer hμ U` of a precompact open set -/

section Precompact

variable [SigmaCompactSpace M]

/-- **Symmetry** (for every `U`). -/
theorem hmHeatKer_symm (hμ : IsRiemannianVolume n M μ) (U : Set M) (x y : M) (t : ℝ) :
    hmHeatKer hμ U x y t = hmHeatKer hμ U y x t := by
  unfold hmHeatKer
  split_ifs with h
  · exact hmHeatKerE_symm _ x y t
  · rfl

/-- The kernel vanishes unless `x ∈ U`, `y ∈ U` and `t > 0`. -/
theorem hmHeatKer_eq_zero (hμ : IsRiemannianVolume n M μ) {U : Set M} {x y : M} {t : ℝ}
    (h : ¬ (x ∈ U ∧ y ∈ U ∧ 0 < t)) : hmHeatKer hμ U x y t = 0 := by
  unfold hmHeatKer
  split_ifs with hU
  · by_cases hxy : x ∈ U ∧ y ∈ U
    · have ht : t ≤ 0 := by
        by_contra ht
        exact h ⟨hxy.1, hxy.2, lt_of_not_ge ht⟩
      exact hmHeatKerE_of_nonpos _ x y ht
    · rw [hmHeatKerE_eq_ite, ite_eq_right hxy]
  · rfl

/-- **Joint smoothness** on `(U × U) × (0,∞)`. -/
theorem hmHeatKer_smooth (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) :
    ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ hmHeatKer hμ U q.1.1 q.1.2 q.2) ((U ×ˢ U) ×ˢ Ioi 0) := by
  rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc)]
  exact hmHeatKerE_smooth _

/-- **Semigroup property.** -/
theorem hmHeatKer_semigroup (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (x y : M) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    hmHeatKer hμ U x y (t + s) = ∫ z in U, hmHeatKer hμ U x z t * hmHeatKer hμ U z y s ∂μ := by
  rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc)]
  exact hmHeatKerE_semigroup _ ht hs

/-- **Heat equation** in `x ∈ U`. -/
theorem hmHeatKer_heat (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {x : M} (hx : x ∈ U) (y : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ hmHeatKer hμ U x y s) (rlap (𝔼 n) (fun z ↦ hmHeatKer hμ U z y t) x) t := by
  rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc)]
  exact hmHeatKerE_heat _ hx y ht

/-- **Initial condition** against test functions on `U`, at `y ∈ U`. -/
theorem hmHeatKer_initial (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {y : M} (hy : y ∈ U) {φ : M → ℝ}
    (hφ : IsTestFnOn (𝔼 n) U φ) :
    Tendsto (fun t ↦ ∫ x, hmHeatKer hμ U x y t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y)) := by
  rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc)]
  exact hmHeatKerE_initial _ hy hφ

/-- **Domain-uniform chart triple bound** for `hmHeatKer` (corrected form, see
`hmHeatKerE_chart_triple_bound`): uniform over all precompact open `U` containing both closed chart
balls in their chart domains, on `(closedBall y₁ ρ₁ × closedBall y₂ ρ₂) × [a, ∞)` (in particular on
every compact time interval `[a, b]`). -/
theorem hmHeatKer_chart_triple_bound (hμ : IsRiemannianVolume n M μ) (x₁ x₂ : M)
    {y₁ y₂ : 𝔼 n} {ε₁ ε₂ ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρε₁ : ρ₁ < ε₁) (hρ₂ : 0 < ρ₂)
    (hρε₂ : ρ₂ < ε₂) (hK₁ : closedBall y₁ ε₁ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₁).target)
    (hK₂ : closedBall y₂ ε₂ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₂).target) {a : ℝ} (ha : 0 < a)
    (m : ℕ) :
    ∃ C : ℝ, ∀ U : Set M, IsOpen U → IsCompact (closure U) →
      closedBall y₁ ε₁ ⊆ chartΩ (n := n) x₁ U → closedBall y₂ ε₂ ⊆ chartΩ (n := n) x₂ U →
      ∀ q ∈ (closedBall y₁ ρ₁ ×ˢ closedBall y₂ ρ₂) ×ˢ Ici a,
        ‖iteratedFDeriv ℝ m (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
          hmHeatKer hμ U ((extChartAt 𝓘(ℝ, 𝔼 n) x₁).symm q.1.1)
            ((extChartAt 𝓘(ℝ, 𝔼 n) x₂).symm q.1.2) q.2) q‖ ≤ C := by
  obtain ⟨C, hC⟩ := hmHeatKerE_chart_triple_bound hμ x₁ x₂ hρ₁ hρε₁ hρ₂ hρε₂ hK₁ hK₂ ha m
  refine ⟨C, fun U hU hUc h₁ h₂ q hq ↦ ?_⟩
  rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc)]
  exact hC U hU _ h₁ h₂ q hq

end Precompact

end RicciGeometry
