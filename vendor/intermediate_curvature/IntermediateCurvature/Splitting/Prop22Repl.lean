module

public import IntermediateCurvature.Splitting.SupEstimate

/-!
# Prop 2.2, step S6 (part 1): one coordinate of the splitting map

For one far pair `(q₁, q₂)` of a split frame (`d(x, q_i) ≥ L r / 2`, `e ≤ Ψ r` on `B̄_{40r}`) and a
small parameter `0 < λ ≤ 1` with `Ψ ≤ λ²`, `splitTau n ε L ≤ 2λ²`, `4ε ≤ gcKappa n`:
**`exists_good_repl`** produces a harmonic replacement `u` (data `β`, `|β - b| ≤ λ² r`) with
* `‖∇u‖ ≤ CP22 n = cyGradConst n (17/4) + 1` on `B_{8r}` (Cheng–Yau at scale `4r`, `|u| ≤ 17 r`);
* `∫_{B_{8r}} |‖∇u‖² - 1| ≤ 569 λ μ(B_{32r})` (S3 energy + `setIntegral_abs_norm_rgrad_sq_sub_one_le`
  with `θ = λ`, the replacement parameter `δ = λ² min(r, μ(B_{16r}))`);
* `|u - b| ≤ (2 + 2 supQ n) λ² r` on `B_{16r}` (sup estimate P0b).

**`setIntegral_abs_inner_le_of_good`**: the off-diagonal Gram entries of three such replacements
(`b_{ab}` the polarization field) satisfy `∫_{B_{8r}} |⟪∇u_a, ∇u_b⟫| ≤ (1154 + 8 CP22 n) λ μ(B_{32r})`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The gradient constant of Proposition 2.2: `C(n) = cyGradConst n (17/4) + 1`. -/
def CP22 (n : ℕ) : ℝ := cyGradConst n (17 / 4) + 1

lemma one_le_CP22 (n : ℕ) : 1 ≤ CP22 n := by
  have : 0 ≤ cyGradConst n (17 / 4) := by
    unfold cyGradConst; have := cyConst_nonneg n (by norm_num : (0 : ℝ) ≤ 4); positivity
  unfold CP22; linarith

lemma CP22_pos (n : ℕ) : 0 < CP22 n := lt_of_lt_of_le one_pos (one_le_CP22 n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Monotonicity of the (finite) measures of concentric balls, in real form. -/
theorem measure_eball_toReal_mono (hμ : IsRiemannianVolume n M μ) (x : M) {ρ₁ ρ₂ : ℝ}
    (h : ρ₁ ≤ ρ₂) : (μ (eball x (ENNReal.ofReal ρ₁))).toReal ≤ (μ (eball x (ENNReal.ofReal ρ₂))).toReal :=
  ENNReal.toReal_mono (measure_eball_lt_top hμ x ρ₂).ne
    (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal h)))

/-- `4 ε ≤ gcKappa n` gives all the smallness conditions on `ε` used in S6. -/
lemma eps_bounds_of_gcKappa {ε : ℝ} (hε : 0 ≤ ε) (hεκ : 4 * ε ≤ gcKappa n) :
    16 * ε ≤ 1 ∧ 1024 * ε ≤ 1 ∧ 2304 * ((n : ℝ) - 1) * ε ≤ 1 := by
  have h : ε * (4000 * ((n : ℝ) + 1)) ≤ 1 := by
    unfold gcKappa at hεκ
    rw [le_div_iff₀ (by positivity)] at hεκ
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **One coordinate of the splitting map** (see the module docstring). -/
theorem exists_good_repl (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {ε r L Ψ lam : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε) (hεκ : 4 * ε ≤ gcKappa n)
    (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ lam ^ 2) (hL : 128 ≤ L) (hτ : splitTau n ε L ≤ 2 * lam ^ 2)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {x q₁ q₂ : M}
    (hq₁ : L * r / 2 ≤ distFn x q₁) (hq₂ : L * r / 2 ≤ distFn x q₂)
    (he : ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)), excessFn q₁ q₂ y ≤ Ψ * r) :
    ∃ β u : M → ℝ, IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β u ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
        |β y - halfDiffFn q₁ q₂ x y| ≤ lam ^ 2 * r) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (8 * r)), ‖rgrad (E := 𝔼 n) u y‖ ≤ CP22 n) ∧
      ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1| ∂μ ≤
        569 * lam * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal ∧
      ∀ y ∈ eball x (ENNReal.ofReal (16 * r)),
        |u y - halfDiffFn q₁ q₂ x y| ≤ (2 + 2 * supQ n) * lam ^ 2 * r := by
  obtain ⟨hε16, -, hε2304⟩ := eps_bounds_of_gcKappa (n := n) hε hεκ
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set μ8 := (μ (eball x (ENNReal.ofReal (8 * r)))).toReal with hμ8
  set μ16 := (μ U).toReal with hμ16
  set μ32 := (μ (eball x (ENNReal.ofReal (32 * r)))).toReal with hμ32
  have hμ16p : 0 < μ16 := ENNReal.toReal_pos (measure_eball_pos hμ x (by positivity)).ne'
    (measure_eball_lt_top hμ x _).ne
  have h8 : μ8 ≤ μ32 := measure_eball_toReal_mono hμ x (by linarith)
  have h16 : μ16 ≤ μ32 := measure_eball_toReal_mono hμ x (by linarith)
  have hμ8n : 0 ≤ μ8 := ENNReal.toReal_nonneg
  set τ' := splitTau n ε L with hτ'
  have hτ0 : 0 ≤ τ' := splitTau_nonneg hn ε (by linarith)
  have hl2 : lam ^ 2 ≤ lam := by nlinarith
  -- the replacement, with `δ = λ² min(r, μ(B_{16r}))`
  set δ := lam ^ 2 * min r μ16 with hδ
  have hmin0 : 0 < min r μ16 := lt_min hr hμ16p
  have hδ0 : 0 < δ := by positivity
  have hδr : δ ≤ lam ^ 2 * r := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hδμ : δ ≤ lam ^ 2 * μ16 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hδr' : δ ≤ r := hδr.trans (by nlinarith)
  obtain ⟨β, u, hβs, hβc, hβb, hus, harm, huβ, hu17, hE⟩ :=
    exists_harmonic_replacement (μ := μ) hn hμ hε hr hL hΨ0 hδ0 hδr' hRic hq₁ hq₂ he
  have hR : IsHarmonicRepl (n := n) μ U β u := ⟨hβs, hβc, hus, harm, huβ⟩
  refine ⟨β, u, hR, fun y hy ↦ (hβb y hy).trans hδr, ?_, ?_, ?_⟩
  · -- Cheng–Yau at scale `4r`
    have e4 : (4 : ℝ) * (4 * r) = 16 * r := by ring
    have e2 : (2 : ℝ) * (4 * r) = 8 * r := by ring
    have eR : 16 * ε / (4 * r) ^ 2 = ε / r ^ 2 := by field_simp; ring
    have hcy := norm_rgrad_le (x := x) (r := 4 * r) (ε := 16 * ε) (L := 17 / 4) (u := u) hn
      (by positivity) (by positivity) hε16 (by norm_num) (by rw [eR]; exact hRic)
      (by rw [e4]; exact hus) (by rw [e4]; exact harm)
      (by rw [e4]; intro y hy; have := hu17 y hy; linarith)
    rw [e2] at hcy
    intro y hy
    exact (hcy y hy).trans (by unfold CP22; linarith)
  · -- the `L¹` gradient defect
    have hu2 := hR.integrableOn_norm_rgrad_sq hμ isOpen_eball
    have hT := setIntegral_abs_norm_rgrad_sq_sub_one_le (q₁ := q₁) (q₂ := q₂) hn hμ hr hlam hu2
    have hEe := setIntegral_norm_rgrad_excessFn_le_of_far (μ := μ) hn hμ hε hr hL hΨ0 hRic hq₁
      hq₂ he
    set E := ∫ y in U, ‖rgrad (E := 𝔼 n) u y -
      rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y‖ ^ 2 ∂μ with hEdef
    set Ee := ∫ y in U, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2 ∂μ with hEedef
    have hE0 : 0 ≤ E := setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ sq_nonneg _
    have hτ5 : 2 * τ' + 1 ≤ 5 := by nlinarith
    have hE' : E ≤ 283 * lam ^ 2 * μ32 := by
      have a1 : 136 * τ' * μ16 ≤ 136 * (2 * lam ^ 2) * μ32 := by
        have := mul_le_mul hτ h16 hμ16p.le (by positivity)
        nlinarith
      have a2 : Ψ * (2 * τ' + 1) * μ32 ≤ lam ^ 2 * 5 * μ32 := by
        have := mul_le_mul hΨ hτ5 (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right this ENNReal.toReal_nonneg
      have a3 : 6 * δ ≤ 6 * lam ^ 2 * μ32 := by nlinarith
      linarith
    have hEe' : Ee ≤ 5 * lam ^ 2 * μ32 := by
      have := mul_le_mul hΨ hτ5 (by linarith) (by positivity)
      have := mul_le_mul_of_nonneg_right this (ENNReal.toReal_nonneg (a := μ (eball x
        (ENNReal.ofReal (32 * r)))))
      linarith
    have hinv : (1 + 1 / lam) * (283 * lam ^ 2 * μ32) = 283 * (lam ^ 2 + lam) * μ32 := by
      field_simp
    have b1 : (1 + 1 / lam) * E ≤ 283 * (lam ^ 2 + lam) * μ32 := by
      rw [← hinv]; exact mul_le_mul_of_nonneg_left hE' (by positivity)
    have b2 : lam * μ8 ≤ lam * μ32 := mul_le_mul_of_nonneg_left h8 hlam.le
    have hμ32n : 0 ≤ μ32 := ENNReal.toReal_nonneg
    have b3 : lam ^ 2 * μ32 ≤ lam * μ32 := mul_le_mul_of_nonneg_right hl2 hμ32n
    linarith
  · -- the sup estimate
    intro y hy
    have h := abs_sub_halfDiffFn_le_of_repl hn hμ hε hε2304 hr hL hRic hq₁ hq₂ he hR
      (fun y hy ↦ (hβb y hy).trans hδr) y hy
    have hsq := supQ_nonneg n
    have c1 : Ψ * r / 2 ≤ lam ^ 2 * r / 2 := by nlinarith
    have c2 : τ' * supQ n * r ≤ 2 * lam ^ 2 * supQ n * r := by
      have := mul_le_mul_of_nonneg_right hτ hsq
      exact mul_le_mul_of_nonneg_right this hr.le
    have : 0 ≤ lam ^ 2 * r := by positivity
    linarith

/-- **Off-diagonal Gram entries.** For two coordinates `u₁, u₂` and the polarization coordinate
`u₃` (all as in `exists_good_repl`, data `|β_i - b_i| ≤ λ² r`, `|b₃ - (b₁ + b₂)/√2| ≤ Ψ r`,
`Ψ ≤ λ²`): `∫_{B_{8r}} |⟪∇u₁, ∇u₂⟫| ≤ (1154 + 8 CP22 n) λ μ(B_{32r})`. -/
theorem setIntegral_abs_inner_le_of_good (hμ : IsRiemannianVolume n M μ)
    {x z : M} {r Ψ lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hΨ0 : 0 ≤ Ψ)
    (hΨ : Ψ ≤ lam ^ 2) (hz : 16 * r < distFn x z) {β₁ β₂ β₃ u₁ u₂ u₃ b₁ b₂ b₃ : M → ℝ}
    (h₁ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₁ u₁)
    (h₂ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₂ u₂)
    (h₃ : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β₃ u₃)
    (hb₁ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₁ y - b₁ y| ≤ lam ^ 2 * r)
    (hb₂ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₂ y - b₂ y| ≤ lam ^ 2 * r)
    (hb₃ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₃ y - b₃ y| ≤ lam ^ 2 * r)
    (hpol : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |b₃ y - (b₁ y + b₂ y) / √2| ≤ Ψ * r)
    (hgrad : ∀ y ∈ eball x (ENNReal.ofReal (8 * r)), ‖rgrad (E := 𝔼 n) u₃ y‖ ≤ CP22 n)
    (hT₁ : ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u₁ y‖ ^ 2 - 1| ∂μ ≤
      569 * lam * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal)
    (hT₂ : ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u₂ y‖ ^ 2 - 1| ∂μ ≤
      569 * lam * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal)
    (hT₃ : ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u₃ y‖ ^ 2 - 1| ∂μ ≤
      569 * lam * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal) :
    ∫ y in eball x (ENNReal.ofReal (8 * r)),
        |⟪rgrad (E := 𝔼 n) u₁ y, rgrad (E := 𝔼 n) u₂ y⟫| ∂μ ≤
      (1154 + 8 * CP22 n) * lam * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal := by
  set A := Ψ * r + 3 * (lam ^ 2 * r) with hA
  have hA0 : 0 < A := by positivity
  have hβ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₃ y - (β₁ y + β₂ y) / √2| ≤ A :=
    fun y hy ↦ abs_polar_approx_le (hb₁ y hy) (hb₂ y hy) (hb₃ y hy) (hpol y hy)
  have hC := CP22_pos n
  have h := setIntegral_abs_inner_rgrad_le_polar hμ hr hA0 hC.le hz h₁ h₂ h₃ hβ hgrad
  set μ16 := (μ (eball x (ENNReal.ofReal (16 * r)))).toReal with hμ16
  set μ32 := (μ (eball x (ENNReal.ofReal (32 * r)))).toReal with hμ32
  have h16 : μ16 ≤ μ32 := measure_eball_toReal_mono hμ x (by linarith)
  have hμ16n : 0 ≤ μ16 := ENNReal.toReal_nonneg
  have hAr : A / r ≤ 4 * lam ^ 2 := by
    rw [div_le_iff₀ hr, hA]; nlinarith
  have hAr0 : 0 ≤ A / r := by positivity
  have hl2 : lam ^ 2 ≤ lam := by nlinarith
  have hl4 : lam ^ 4 ≤ lam := by nlinarith [pow_le_one₀ hlam.le hlam1 (n := 3)]
  have hK : 2 * CP22 n * (A / r) + (A / r) ^ 2 ≤ (8 * CP22 n + 16) * lam := by
    have k1 : 2 * CP22 n * (A / r) ≤ 2 * CP22 n * (4 * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hAr (by positivity)
    have k2 : (A / r) ^ 2 ≤ (4 * lam ^ 2) ^ 2 := pow_le_pow_left₀ hAr0 hAr 2
    nlinarith
  have hK' : (2 * CP22 n * (A / r) + (A / r) ^ 2) * μ16 ≤ (8 * CP22 n + 16) * lam * μ32 := by
    calc (2 * CP22 n * (A / r) + (A / r) ^ 2) * μ16 ≤ (8 * CP22 n + 16) * lam * μ16 :=
          mul_le_mul_of_nonneg_right hK hμ16n
      _ ≤ (8 * CP22 n + 16) * lam * μ32 := mul_le_mul_of_nonneg_left h16 (by positivity)
  linarith

end IntermediateCurvature
