module

public import RicciGeometry.Splitting.Lemma172Cutoff
public import IntermediateCurvature.Splitting.CosLawAvg
public import IntermediateCurvature.Splitting.GoodSelection
public import Mathlib.Probability.ConditionalProbability

/-!
# Lemma 17.2: the almost Pythagorean theorem along one gradient flow (core)

Lecture notes, Lemma 17.2 (p. 102). The
averaged cosine law of the source (`IntermediateCurvature.lintegral_cosLawErr_le`) applied twice
along the gradient flow `Φ` of one function `f`, at a triple of points selected by averaging.

* `pythagoras_algebra` — the real-number bookkeeping;
* `exists_good_triple_of_lintegral` — selection of `x' ∈ S₁`, `z' ∈ S₂`, `w' ∈ S₃` with two
  product-averaged quantities small (`IntermediateCurvature.exists_good_choice_mixed`);
* **`pythagoras_of_flow`** — on a complete connected manifold of dimension `m + 1 ≥ 2` with
  `Ric ≥ -m`, a smooth compactly supported `f`, harmonic with `|∇f| ≤ L` on `B_{31/2}(p)` and
  `∫_{B_{31/2}(p)} (|∇²f| + ||∇f|² - 1|) ≤ A`; for `x, z, w ∈ B_2(p)` with `f(w) - f(z) = S`,
  `|f(z) - f(x)| ≤ δ`, `|d(z, w) - S| ≤ δ`:
  `|d(x,z)² + d(z,w)² - d(x,w)²| ≤ 200 √(τ + δ + (1 + L) r)`, `τ = 30 C A / V`, whenever the
  balls of radius `r ≤ 1/4` around `x, z, w` have volume `≥ V > 24 A`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `|x² - y²| ≤ |x - y| (x + y)` for `x, y ≥ 0`, with bounds. -/
theorem abs_sq_sub_sq_le_of {x y e B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : |x - y| ≤ e)
    (hB : x + y ≤ B) : |x ^ 2 - y ^ 2| ≤ e * B := by
  have h : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [h, abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul he hB (add_nonneg hx hy) ((abs_nonneg _).trans he)

/-- The end point of the flow line is close to `w'`. -/
theorem pythagoras_algebra_Q {Q Y S τ e Lr : ℝ}
    (h : Q ^ 2 ≤ Y ^ 2 + 2 * S * (2 * Lr - S) + S ^ 2 + τ) (hY0 : 0 ≤ Y) (hYS : Y ≤ S + e)
    (hY9 : Y ≤ 9 / 2) (hS0 : 0 ≤ S) (hS5 : S ≤ 9 / 2) (he : 0 ≤ e) (hLr : 0 ≤ Lr) :
    Q ^ 2 ≤ 9 * e + 18 * Lr + τ := by
  have h1 : Y ^ 2 - S ^ 2 ≤ 9 * e := by
    rcases le_or_gt Y S with hle | hlt
    · have : Y ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hY0 hle 2
      linarith
    · have e1 : Y ^ 2 - S ^ 2 = (Y - S) * (Y + S) := by ring
      rw [e1]
      calc (Y - S) * (Y + S) ≤ e * 9 := mul_le_mul (by linarith) (by linarith) (by linarith) he
        _ = 9 * e := by ring
  have h2 : 2 * S * (2 * Lr) ≤ 18 * Lr := by
    have : 2 * S ≤ 9 := by linarith
    nlinarith
  nlinarith

/-- **The algebra of Lemma 17.2.** `X, Y` are the distances `d(x', z'), d(w', z')`, `P, Q` the
distances `d(x', z̃), d(w', z̃)` from the end point `z̃ = Φ_S z'` of the flow line; `a, b, c, a', b',
c'` are the values of `f` at `x, z, w, x', z', w'`. -/
theorem pythagoras_algebra {dxz dzw dxw X Y P Q S r δ τ L a b c a' b' c' : ℝ}
    (h1 : |P ^ 2 - X ^ 2 - 2 * S * (b' - a') - S ^ 2| ≤ τ)
    (h2 : |Q ^ 2 - Y ^ 2 - 2 * S * (b' - c') - S ^ 2| ≤ τ)
    (ha : |a' - a| ≤ L * r) (hb : |b' - b| ≤ L * r) (hc : |c' - c| ≤ L * r)
    (hcb : c - b = S) (hba : |b - a| ≤ δ) (hS : |dzw - S| ≤ δ)
    (hX : |X - dxz| ≤ 2 * r) (hY : |Y - dzw| ≤ 2 * r) (hP : |P - dxw| ≤ 2 * r + Q)
    (hdxz : 0 ≤ dxz) (hdxz4 : dxz ≤ 4) (hdzw : 0 ≤ dzw) (hdzw4 : dzw ≤ 4) (hdxw : 0 ≤ dxw)
    (hdxw4 : dxw ≤ 4) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hS0 : 0 ≤ S)
    (hS5 : S ≤ 9 / 2) (hr : 0 ≤ r) (hr4 : r ≤ 1 / 4) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hψ : τ + δ + (1 + L) * r ≤ 1) :
    |dxz ^ 2 + dzw ^ 2 - dxw ^ 2| ≤ 200 * √(τ + δ + (1 + L) * r) := by
  set ψ := τ + δ + (1 + L) * r with hψdef
  have hLr0 : 0 ≤ L * r := mul_nonneg hL hr
  have hψe : ψ = τ + δ + r + L * r := by rw [hψdef]; ring
  have hψ0 : 0 ≤ ψ := by rw [hψe]; linarith
  set s := √ψ with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = ψ := Real.mul_self_sqrt hψ0
  have hs1 : s ≤ 1 := by rw [hsdef]; exact Real.sqrt_le_one.2 hψ
  have hψs : ψ ≤ s := by
    have : s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0
    linarith
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨haa, hab⟩ := abs_le.1 ha
  obtain ⟨hba', hbb⟩ := abs_le.1 hb
  obtain ⟨hca, hcb'⟩ := abs_le.1 hc
  obtain ⟨hbaa, hbab⟩ := abs_le.1 hba
  obtain ⟨hSa, hSb⟩ := abs_le.1 hS
  obtain ⟨hYa, hYb⟩ := abs_le.1 hY
  obtain ⟨hPa, hPb⟩ := abs_le.1 hP
  -- the end point of the flow line is close to `w'`
  have hQ2 : Q ^ 2 ≤ 18 * ψ := by
    have hbc : b' - c' ≤ 2 * (L * r) - S := by linarith
    have hm : 2 * S * (b' - c') ≤ 2 * S * (2 * (L * r) - S) :=
      mul_le_mul_of_nonneg_left hbc (by linarith)
    have := pythagoras_algebra_Q (Q := Q) (Y := Y) (S := S) (τ := τ) (e := δ + 2 * r)
      (Lr := L * r) (by linarith) hY0 (by linarith) (by linarith) hS0 hS5 (by linarith) hLr0
    rw [hψe]; linarith
  have hQ : Q ≤ 5 * s := by
    have : Q ^ 2 ≤ (5 * s) ^ 2 := by
      have : (5 * s) ^ 2 = 25 * ψ := by rw [← hss]; ring
      rw [this]; linarith
    exact (pow_le_pow_iff_left₀ hQ0 (by positivity) two_ne_zero).1 this
  -- the first cosine law
  have hP2 : |P ^ 2 - X ^ 2 - S ^ 2| ≤ 18 * ψ := by
    have hba2 : |b' - a'| ≤ δ + 2 * (L * r) := by
      rw [abs_le]; constructor <;> linarith
    have e : |2 * S * (b' - a')| ≤ 9 * (δ + 2 * (L * r)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * S)]
      exact mul_le_mul (by linarith) hba2 (abs_nonneg _) (by norm_num)
    calc |P ^ 2 - X ^ 2 - S ^ 2|
        = |(P ^ 2 - X ^ 2 - 2 * S * (b' - a') - S ^ 2) + 2 * S * (b' - a')| := by ring_nf
      _ ≤ |P ^ 2 - X ^ 2 - 2 * S * (b' - a') - S ^ 2| + |2 * S * (b' - a')| := abs_add_le _ _
      _ ≤ τ + 9 * (δ + 2 * (L * r)) := add_le_add h1 e
      _ ≤ 18 * ψ := by rw [hψe]; linarith
  have hXd : |X ^ 2 - dxz ^ 2| ≤ 17 * ψ := by
    have := abs_sq_sub_sq_le_of hX0 hdxz hX (B := 17 / 2) (by linarith [(abs_le.1 hX).2])
    rw [hψe]; linarith
  have hSd : |dzw ^ 2 - S ^ 2| ≤ 9 * ψ := by
    have := abs_sq_sub_sq_le_of hdzw hS0 hS (B := 9) (by linarith)
    rw [hψe]; linarith
  have hPd : |P ^ 2 - dxw ^ 2| ≤ 95 * s := by
    have h6 : |P - dxw| ≤ 7 * s := by
      have : r ≤ s := by rw [hψe] at hψs; linarith
      linarith
    have := abs_sq_sub_sq_le_of hP0 hdxw h6 (B := 27 / 2) (by linarith)
    linarith
  have hsum : dxz ^ 2 + dzw ^ 2 - dxw ^ 2 =
      -(X ^ 2 - dxz ^ 2) + (dzw ^ 2 - S ^ 2) - (P ^ 2 - X ^ 2 - S ^ 2) + (P ^ 2 - dxw ^ 2) := by
    ring
  rw [hsum]
  have t1 := abs_add_le (-(X ^ 2 - dxz ^ 2) + (dzw ^ 2 - S ^ 2) - (P ^ 2 - X ^ 2 - S ^ 2))
    (P ^ 2 - dxw ^ 2)
  have t2 := abs_sub (-(X ^ 2 - dxz ^ 2) + (dzw ^ 2 - S ^ 2)) (P ^ 2 - X ^ 2 - S ^ 2)
  have t3 := abs_add_le (-(X ^ 2 - dxz ^ 2)) (dzw ^ 2 - S ^ 2)
  rw [abs_neg] at t3
  linarith

/-- **Selection of a good triple.** For measurable `S₁, S₂, S₃` of finite measure at least
`v₁, v₂, v₃ > 0` and measurable `F, G ≥ 0` with `∫_{S₁ × S₂} F ≤ c₁ (μ S₁ + μ S₂)` and
`∫_{S₃ × S₂} G ≤ c₃ (μ S₃ + μ S₂)`, there are `x ∈ S₁`, `z ∈ S₂`, `w ∈ S₃` with
`F x z ≤ 10 c₁ (1/v₁ + 1/v₂)` and `G w z ≤ 10 c₃ (1/v₃ + 1/v₂)`. -/
theorem exists_good_triple_of_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {S₁ S₂ S₃ : Set X} (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂)
    (h₃ : MeasurableSet S₃) {v₁ v₂ v₃ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (hm₁ : ENNReal.ofReal v₁ ≤ μ S₁) (hm₂ : ENNReal.ofReal v₂ ≤ μ S₂)
    (hm₃ : ENNReal.ofReal v₃ ≤ μ S₃) (ht₁ : μ S₁ ≠ ⊤) (ht₂ : μ S₂ ≠ ⊤) (ht₃ : μ S₃ ≠ ⊤)
    {F G : X → X → ℝ≥0∞} (hF : Measurable (uncurry F)) (hG : Measurable (uncurry G))
    {c₁ c₃ : ℝ≥0∞}
    (hF₁ : ∫⁻ q in S₁ ×ˢ S₂, F q.1 q.2 ∂(μ.prod μ) ≤ c₁ * (μ S₁ + μ S₂))
    (hG₃ : ∫⁻ q in S₃ ×ˢ S₂, G q.1 q.2 ∂(μ.prod μ) ≤ c₃ * (μ S₃ + μ S₂)) :
    ∃ x ∈ S₁, ∃ z ∈ S₂, ∃ w ∈ S₃,
      F x z ≤ 10 * c₁ * ENNReal.ofReal (1 / v₁ + 1 / v₂) ∧
      G w z ≤ 10 * c₃ * ENNReal.ofReal (1 / v₃ + 1 / v₂) := by
  have hpos : ∀ {v : ℝ} {S : Set X}, 0 < v → ENNReal.ofReal v ≤ μ S → μ S ≠ 0 :=
    fun hv hm ↦ (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hv) hm).ne'
  have hinv : ∀ {v : ℝ} {S : Set X}, 0 < v → ENNReal.ofReal v ≤ μ S →
      (μ S)⁻¹ ≤ ENNReal.ofReal (1 / v) := fun hv hm ↦ by
    rw [one_div, ENNReal.ofReal_inv_of_pos hv]
    exact ENNReal.inv_le_inv.2 hm
  set S : Fin 3 → Set X := ![S₁, S₂, S₃] with hSdef
  have hS0 : ∀ i, μ (S i) ≠ 0 := by
    intro i; fin_cases i
    · exact hpos hv₁ hm₁
    · exact hpos hv₂ hm₂
    · exact hpos hv₃ hm₃
  have hSt : ∀ i, μ (S i) ≠ ⊤ := by
    intro i; fin_cases i
    · exact ht₁
    · exact ht₂
    · exact ht₃
  have hSm : ∀ i, MeasurableSet (S i) := by
    intro i; fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  set ν : Fin 3 → Measure X := fun i ↦ μ[|S i] with hν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    cond_isProbabilityMeasure_of_finite (hS0 i) (hSt i)
  -- iterated integrals against the normalized measures
  have hiter : ∀ (i j : Fin 3) (H : X → X → ℝ≥0∞), Measurable (uncurry H) →
      ∫⁻ x, ∫⁻ y, H x y ∂ν j ∂ν i =
        (μ (S i))⁻¹ * (μ (S j))⁻¹ * ∫⁻ q in S i ×ˢ S j, H q.1 q.2 ∂(μ.prod μ) := by
    intro i j H hH
    simp only [hν, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [← Measure.prod_restrict, lintegral_prod (fun q : X × X ↦ H q.1 q.2) hH.aemeasurable]
    have hm : Measurable fun x ↦ ∫⁻ y in S j, H x y ∂μ := hH.lintegral_prod_right'
    rw [lintegral_const_mul _ hm, mul_assoc]
  have hbound : ∀ {i j : Fin 3} {v v' : ℝ} (c : ℝ≥0∞) (H : X → X → ℝ≥0∞), 0 < v → 0 < v' →
      ENNReal.ofReal v ≤ μ (S i) → ENNReal.ofReal v' ≤ μ (S j) →
      ∫⁻ q in S i ×ˢ S j, H q.1 q.2 ∂(μ.prod μ) ≤ c * (μ (S i) + μ (S j)) →
      (μ (S i))⁻¹ * (μ (S j))⁻¹ * ∫⁻ q in S i ×ˢ S j, H q.1 q.2 ∂(μ.prod μ) ≤
        c * ENNReal.ofReal (1 / v + 1 / v') := by
    intro i j v v' c H hv hv' hmi hmj hH
    calc (μ (S i))⁻¹ * (μ (S j))⁻¹ * ∫⁻ q in S i ×ˢ S j, H q.1 q.2 ∂(μ.prod μ)
        ≤ (μ (S i))⁻¹ * (μ (S j))⁻¹ * (c * (μ (S i) + μ (S j))) := by gcongr
      _ = c * ((μ (S j))⁻¹ * ((μ (S i))⁻¹ * μ (S i)) +
            (μ (S i))⁻¹ * ((μ (S j))⁻¹ * μ (S j))) := by ring
      _ = c * ((μ (S j))⁻¹ + (μ (S i))⁻¹) := by
          rw [ENNReal.inv_mul_cancel (hS0 i) (hSt i), ENNReal.inv_mul_cancel (hS0 j) (hSt j),
            mul_one, mul_one]
      _ ≤ c * (ENNReal.ofReal (1 / v') + ENNReal.ofReal (1 / v)) := by
          gcongr
          · exact hinv hv' hmj
          · exact hinv hv hmi
      _ = c * ENNReal.ofReal (1 / v + 1 / v') := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  -- the instances
  set pair : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (2, 1)] with hpair
  set Fs : Fin 2 → X → X → ℝ≥0∞ := ![F, G] with hFs
  set bd : Fin 2 → ℝ≥0∞ := ![c₁ * ENNReal.ofReal (1 / v₁ + 1 / v₂),
    c₃ * ENNReal.ofReal (1 / v₃ + 1 / v₂)] with hbd
  set F₁ : Fin 3 → X → ℝ≥0∞ := fun i ↦ (S i)ᶜ.indicator fun _ ↦ ⊤ with hF₁def
  have hFsm : ∀ j, Measurable (uncurry (Fs j)) := by
    intro j; fin_cases j
    · exact hF
    · exact hG
  have hFsint : ∀ j, ∫⁻ x, ∫⁻ y, Fs j x y ∂ν (pair j).2 ∂ν (pair j).1 ≤ bd j := by
    intro j; fin_cases j
    · show ∫⁻ x, ∫⁻ y, F x y ∂ν 1 ∂ν 0 ≤ c₁ * ENNReal.ofReal (1 / v₁ + 1 / v₂)
      rw [hiter 0 1 F hF]
      exact hbound c₁ F hv₁ hv₂ hm₁ hm₂ hF₁
    · show ∫⁻ x, ∫⁻ y, G x y ∂ν 1 ∂ν 2 ≤ c₃ * ENNReal.ofReal (1 / v₃ + 1 / v₂)
      rw [hiter 2 1 G hG]
      exact hbound c₃ G hv₃ hv₂ hm₃ hm₂ hG₃
  have hoff : ∀ j, (pair j).1 ≠ (pair j).2 := by
    intro j; fin_cases j <;> simp [hpair]
  have hF₁m : ∀ i, Measurable (F₁ i) := fun i ↦ measurable_const.indicator (hSm i).compl
  have hF₁int : ∀ i, ∫⁻ x, F₁ i x ∂ν (id i) ≤ 0 := by
    intro i
    simp only [id, hF₁def, hν, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_indicator (hSm i).compl, Measure.restrict_restrict (hSm i).compl]
    simp
  obtain ⟨t, ht, ht₁⟩ := exists_good_choice_mixed ν pair Fs hFsm bd hFsint hoff id F₁ hF₁m
    (fun _ ↦ 0) hF₁int
  have hmem : ∀ i, t i ∈ S i := by
    intro i
    have := ht₁ i
    simp only [id, mul_zero, nonpos_iff_eq_zero, hF₁def] at this
    by_contra hc
    rw [indicator_of_mem (show t i ∈ (S i)ᶜ from hc)] at this
    exact ENNReal.top_ne_zero this
  have e0 : F (t 0) (t 1) ≤ ((Fintype.card (Fin 2) + Fintype.card (Fin 3) : ℕ) : ℝ≥0∞) * 2 *
      (c₁ * ENNReal.ofReal (1 / v₁ + 1 / v₂)) := ht 0
  have e1 : G (t 2) (t 1) ≤ ((Fintype.card (Fin 2) + Fintype.card (Fin 3) : ℕ) : ℝ≥0∞) * 2 *
      (c₃ * ENNReal.ofReal (1 / v₃ + 1 / v₂)) := ht 1
  simp only [Fintype.card_fin] at e0 e1
  refine ⟨t 0, hmem 0, t 1, hmem 1, t 2, hmem 2, e0.trans (le_of_eq ?_), e1.trans (le_of_eq ?_)⟩
  · push_cast; ring
  · push_cast; ring

end RicciGeometry
