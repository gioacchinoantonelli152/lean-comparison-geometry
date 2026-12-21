module

public import IntermediateCurvature.Splitting.QS
public import IntermediateCurvature.Paper.Prop44Harmonic
public import IntermediateCurvature.Paper.Prop44Critical
public import IntermediateCurvature.Conditional.Prop44Rescale

/-!
# Prop 4.4, the residual clause at the critical scale

**`residualAt_of_critical`**: let `b = (b¹,…,bᵏ)` be smooth and
harmonic with `|∇bᵃ| ≤ K` on `B_{Rρ}(q)`, `R = qsRad n k K (A+1) θ`, with averaged defect
`⨍_{B_{Rρ}(q)} (|G - I|² + Σ_a |Hess bᵃ|²) ≤ β`, `(k² + k + 1)² β ≤ α²`, `α = qsAlpha n k K (A+1) θ`,
`Ric ≥ -α/ρ²`, `0 < ρ ≤ 1`, and let the distortion of `b` at `q` be exactly critical,
`D_{q,b}(ρ) = c ρ`. If `16θ ≤ c` and `6θ ≤ η ≤ 1`, then `Conditional.ResidualAt k A η (c/4) M q ρ`:
`B̄_{Aρ}(q)` is `ηρ`-close to a ball of `ℝᵏ × Y` (`Y` proper geodesic) centred at `(0, y)`, and
some `a ∈ Y` has `d(y, a) ≥ cρ/4`.

Proof:
* QS (`exists_product_approx_of_splitting`) at scale `t = ρ`, radius factor `A' = A + 1`
  (the pair below lies in `B̄_ρ(q) ⊆ B̄_{A'ρ}(q)` also for `A < 1`), accuracy `θ`,
  applied to `u = b - b(q)`;
* its `L¹` defect hypothesis from the `L²` one: `splitDefect1 ≤ (k² + k + 1)√h` pointwise
  (`splitDefect1_le`) and AM–GM `√h ≤ h/(2ℓ) + ℓ/2` with `ℓ = α/(k² + k + 1)`
  (`setLIntegral_le_of_le_mul_sqrt`), so no Jensen inequality is needed;
* restriction from radius `(A+1)ρ` to `Aρ` (`GHClose.restrict`, error `6θρ ≤ ηρ`);
* the point `a` (`residual_arith`): a pair `x, x' ∈ B̄_ρ(q)` with
  `|d(x,x') - |b x - b x'|| > (c - θ)ρ` (definition of the supremum); QS excludes
  `|Δb| - d > 3θρ`, hence `d - |Δb| > (c - θ)ρ`, and the `ℓ²` product formula gives
  `d_Y(F x, F x') ≥ 3cρ/4`, so one of the second components is at distance `≥ cρ/4` from `y`.

Here `A' = A + 1`; AM–GM gives the factor `(k² + k + 1)²` in the
admissible `β`; the far point is chosen directly by the triangle inequality in `Y`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The QS level `qsAlpha` is positive. -/
theorem qsAlpha_pos (n k : ℕ) {K A θ : ℝ} (hK : 0 < K) (hA : 0 < A) (hθ : 0 < θ) :
    0 < qsAlpha n k K A θ := by
  have hR : (0 : ℝ) ≤ A + 1 := by linarith
  have hRg := qsRg_nonneg n hA θ
  have hε := qsEps_pos n A hθ
  have hRp := qsRp_pos (k := k) hK.le hR hRg
  have hr := qsCell_pos (k := k) hK.le hR hRg hε
  have hW := one_le_qsW (k := k) hK.le hR hRg
  have hC := qsCBG_pos (k := k) n hK.le hR hRg hε
  have hs := (segConst_pos (n - 1) (-1)).le
  have hW0 : 0 < qsW k K (A + 1) (qsRg n A θ) := by linarith
  unfold qsAlpha qsAlpha5 qsRad5
  exact lt_min (by positivity) (lt_min (div_pos hr (by positivity))
    (div_pos (by positivity) (by positivity)))

/-- `√x ≤ x/(2ℓ) + ℓ/2` (AM–GM). -/
theorem sqrt_le_amgm {x ℓ : ℝ} (hx : 0 ≤ x) (hℓ : 0 < ℓ) : √x ≤ x / (2 * ℓ) + ℓ / 2 := by
  have h1 := Real.sq_sqrt hx
  have h2 := sq_nonneg (√x - ℓ)
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- `L¹` bound of `g ≤ κ √h` from an `L¹` bound of `h` (AM–GM with parameter `ℓ`). -/
theorem setLIntegral_le_of_le_mul_sqrt {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {S : Set X} {g h : X → ℝ} (hh : AEMeasurable h (ν.restrict S)) (hS : MeasurableSet S)
    (h0 : ∀ y ∈ S, 0 ≤ h y) {κ β ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hg : ∀ y ∈ S, g y ≤ κ * √(h y))
    (hint : ∫⁻ y in S, ENNReal.ofReal (h y) ∂ν ≤ ENNReal.ofReal β * ν S) (hβ : 0 ≤ β) :
    ∫⁻ y in S, ENNReal.ofReal (g y) ∂ν ≤ ENNReal.ofReal (κ * (β / (2 * ℓ) + ℓ / 2)) * ν S := by
  set c₁ := κ / (2 * ℓ)
  set c₂ := κ * ℓ / 2
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hpt : ∀ y ∈ S, ENNReal.ofReal (g y) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (h y) + ENNReal.ofReal c₂ := by
    intro y hy
    rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_add (mul_nonneg hc₁ (h0 y hy)) hc₂]
    refine ENNReal.ofReal_le_ofReal ((hg y hy).trans ?_)
    have := sqrt_le_amgm (h0 y hy) hℓ
    calc κ * √(h y) ≤ κ * (h y / (2 * ℓ) + ℓ / 2) := mul_le_mul_of_nonneg_left this hκ
      _ = c₁ * h y + c₂ := by simp only [c₁, c₂]; field_simp
  calc ∫⁻ y in S, ENNReal.ofReal (g y) ∂ν
      ≤ ∫⁻ y in S, (ENNReal.ofReal c₁ * ENNReal.ofReal (h y) + ENNReal.ofReal c₂) ∂ν :=
        setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal c₁ * ∫⁻ y in S, ENNReal.ofReal (h y) ∂ν + ENNReal.ofReal c₂ * ν S := by
        rw [lintegral_add_right' _ aemeasurable_const, lintegral_const_mul'' _
          hh.ennreal_ofReal, setLIntegral_const]
    _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal β * ν S) + ENNReal.ofReal c₂ * ν S := by gcongr
    _ = ENNReal.ofReal (c₁ * β + c₂) * ν S := by
        rw [ENNReal.ofReal_add (mul_nonneg hc₁ hβ) hc₂, ENNReal.ofReal_mul hc₁, add_mul, mul_assoc]
    _ = _ := by
        congr 2
        simp only [c₁, c₂]
        field_simp

/-- The real arithmetic of the point-`a` argument: with `|P - Δ| ≤ 2θρ`,
`|F - d| ≤ θρ`, `0 ≤ P ≤ F`, `F² = P² + Q²` and `|d - Δ| > (c - θ)ρ`, `16 θ ≤ c`, we get
`Q ≥ 3cρ/4`. -/
theorem residual_arith {c θ ρ d Δ P Q F : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hθc : 16 * θ ≤ c)
    (hv : (c - θ) * ρ < |d - Δ|) (hPΔ : |P - Δ| ≤ 2 * (θ * ρ)) (hF : |F - d| ≤ θ * ρ)
    (hPF : P ≤ F) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hsq : F ^ 2 = P ^ 2 + Q ^ 2) :
    3 * (c * ρ) / 4 ≤ Q := by
  have hθρ : 16 * (θ * ρ) ≤ c * ρ := by
    have := mul_le_mul_of_nonneg_right hθc hρ.le; linarith
  have hθρ0 : 0 < θ * ρ := mul_pos hθ hρ
  rw [abs_le] at hPΔ hF
  have hdΔ : (c - θ) * ρ < d - Δ := by
    rcases lt_abs.1 hv with h | h
    · exact h
    · exfalso
      have : (c - θ) * ρ = c * ρ - θ * ρ := by ring
      linarith
  have hm : 3 * (c * ρ) / 4 ≤ F - P := by
    have : (c - θ) * ρ = c * ρ - θ * ρ := by ring
    linarith
  have hm0 : 0 ≤ F - P := by linarith
  have hQ2 : (F - P) ^ 2 ≤ Q ^ 2 := by nlinarith
  have hQm : F - P ≤ Q := by
    by_contra h
    push Not at h
    nlinarith
  linarith

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The pointwise comparison `splitDefect1 ≤ (k² + k + 1) √(|G - I|² + Σ_a |Hess uᵃ|²)` for
`0 ≤ t ≤ 1`. -/
theorem splitDefect1_le {k : ℕ} (u : Fin k → M → ℝ) {t : ℝ} (ht1 : t ≤ 1)
    (y : M) :
    splitDefect1 (n := n) u t y ≤ ((k : ℝ) ^ 2 + k + 1) *
      √(defectSq (gramField (E := 𝔼 n) u y) + ∑ a, hsNormSq (rhess (𝔼 n) (u a) y)) := by
  set G := gramField (E := 𝔼 n) u y
  set S := defectSq G + ∑ a, hsNormSq (rhess (𝔼 n) (u a) y)
  have hD : 0 ≤ defectSq G := defectSq_nonneg G
  have hH : 0 ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
    Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _
  have hS0 : 0 ≤ √S := Real.sqrt_nonneg _
  have h1 : ∀ a b, |G a b - if a = b then 1 else 0| ≤ √S := by
    intro a b
    refine Real.abs_le_sqrt ?_
    have e1 : (G a b - if a = b then 1 else 0) ^ 2 ≤
        ∑ b', (G a b' - if a = b' then 1 else 0) ^ 2 :=
      Finset.single_le_sum (f := fun b' ↦ (G a b' - if a = b' then 1 else 0) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
    have e2 : ∑ b', (G a b' - if a = b' then 1 else 0) ^ 2 ≤ defectSq G :=
      Finset.single_le_sum (f := fun a' ↦ ∑ b', (G a' b' - if a' = b' then 1 else 0) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    linarith
  have h2 : ∀ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) ≤ √S := by
    intro a
    refine Real.sqrt_le_sqrt ?_
    have := Finset.single_le_sum (f := fun a' ↦ hsNormSq (rhess (𝔼 n) (u a') y))
      (fun _ _ ↦ hsNormSq_nonneg _) (Finset.mem_univ a)
    linarith
  have hA : ∑ a, ∑ b, |G a b - if a = b then 1 else 0| ≤ (k : ℝ) ^ 2 * √S := by
    calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, √S :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h1 a b
      _ = _ := by simp; ring
  have hB : ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) ≤ (k : ℝ) * √S := by
    calc _ ≤ ∑ _a : Fin k, √S := Finset.sum_le_sum fun a _ ↦ h2 a
      _ = _ := by simp
  have hB0 : 0 ≤ ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have htB : t * ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) ≤ (k : ℝ) * √S := by
    calc _ ≤ 1 * ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) :=
          mul_le_mul_of_nonneg_right ht1 hB0
      _ ≤ _ := by rw [one_mul]; exact hB
  unfold splitDefect1
  nlinarith

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
/-- `|G - I|² + Σ_a |Hess bᵃ|²` is continuous on an open set where `b` is smooth. -/
theorem continuousOn_splitExcessOne {k : ℕ} {U : Set M} (hU : IsOpen U) {b : Fin k → M → ℝ}
    (hb : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (b a) U) :
    ContinuousOn (fun y ↦ defectSq (gramField (E := 𝔼 n) b y) +
      ∑ a, hsNormSq (rhess (𝔼 n) (b a) y)) U := by
  refine ContinuousOn.add ?_ ?_
  swap
  · exact continuousOn_finsetSum Finset.univ fun a _ ↦ continuousOn_hsNormSq_rhess hU (hb a)
  refine continuous_defectSq.comp_continuousOn ?_
  refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun c ↦ ?_
  exact continuousOn_inner_rgrad hU (hb a) (hb c)

/-- **The residual clause at the critical scale** (Prop 4.4 (iii)). Let `b` be
harmonic with `|∇bᵃ| ≤ K` on `B_{R ρ}(q)`, `R = qsRad n k K (A+1) θ`, with
`⨍_{B_{Rρ}(q)} (|G - I|² + Σ|Hess bᵃ|²) ≤ β` for `(k² + k + 1)² β ≤ qsAlpha²`, `Ric ≥ -qsAlpha/ρ²`,
and let the distortion of `b` at scale `ρ` be exactly `c ρ` (`D(ρ) = c ρ`). If
`16 θ ≤ c`, `6 θ ≤ η ≤ 1`, then `B̄_{Aρ}(q)` is `ηρ`-close to a ball of `ℝᵏ × Y` centred at
`(0, y)`, with a point `a ∈ Y`, `d(y, a) ≥ cρ/4`.

Proof: QS (`exists_product_approx_of_splitting`, radius `(A+1)ρ`, accuracy `θ`) applied to
`b - b(q)`; the defect hypothesis by `splitDefect1_le` and AM–GM; restriction to radius `Aρ`
(`GHClose.restrict`). The point `a`: a pair `x, x' ∈ B̄_ρ(q)` with
`|d - |Δb|| > (c - θ)ρ`; QS excludes `|Δb| - d > 3θρ`, so `d - |Δb| > (c - θ)ρ`, and the
`ℓ²` product formula gives `d_Y(F x, F x') ≥ (c - 4θ)ρ`, hence one of the two second components
is at distance `≥ cρ/4` from `y`. -/
theorem residualAt_of_critical (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ}
    {K A η θ c ρ β : ℝ} (hK : 0 < K) (hA : 0 < A) (hθ : 0 < θ) (hθη : 6 * θ ≤ η)
    (hη1 : η ≤ 1) (hθc : 16 * θ ≤ c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hRic : RicciGE n M (-(qsAlpha n k K (A + 1) θ / ρ ^ 2))) {q : M} {b : Fin k → M → ℝ}
    (hb : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (b a)
      (eball q (ENNReal.ofReal (qsRad n k K (A + 1) θ * ρ))))
    (harm : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal (qsRad n k K (A + 1) θ * ρ)),
      rlap (𝔼 n) (b a) y = 0)
    (hgrad : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal (qsRad n k K (A + 1) θ * ρ)),
      ‖rgrad (E := 𝔼 n) (b a) y‖ ≤ K)
    (hβ : 0 ≤ β) (hβα : ((k : ℝ) ^ 2 + k + 1) ^ 2 * β ≤ qsAlpha n k K (A + 1) θ ^ 2)
    (hdef : ∫⁻ y in eball q (ENNReal.ofReal (qsRad n k K (A + 1) θ * ρ)),
        ENNReal.ofReal (defectSq (gramField (E := 𝔼 n) b y) +
          ∑ a, hsNormSq (rhess (𝔼 n) (b a) y)) ∂μ ≤
      ENNReal.ofReal β * μ (eball q (ENNReal.ofReal (qsRad n k K (A + 1) θ * ρ))))
    (hcrit : distortionFn (fun z : MetricOf M ↦ (WithLp.toLp 2 fun a ↦ b a (ofMetricOf z) : 𝔼 k))
      (toMetricOf q) ρ = c * ρ) :
    Conditional.ResidualAt k A η (c / 4) M q ρ := by
  set R := qsRad n k K (A + 1) θ with hR
  set α := qsAlpha n k K (A + 1) θ with hα
  set U := eball q (ENNReal.ofReal (R * ρ)) with hU
  have hA1 : 0 < A + 1 := by linarith
  have hα0 : 0 < α := qsAlpha_pos n k hK hA1 hθ
  have hc : 0 < c := by linarith
  have hUo : IsOpen U := isOpen_eball
  have hsm : ∀ a, ∀ y ∈ U, CMDiffAt ∞ (b a) y := fun a y hy ↦
    (hb a).contMDiffAt (hUo.mem_nhds hy)
  -- the shifted map `u = b - b(q)`
  set u : Fin k → M → ℝ := fun a y ↦ b a y + -b a q with hu
  have hgr : ∀ a, ∀ y ∈ U, rgrad (E := 𝔼 n) (u a) y = rgrad (E := 𝔼 n) (b a) y :=
    fun a y hy ↦ rgrad_add_const _ ((hsm a y hy).mdifferentiableAt (by simp))
  have hhs : ∀ a, ∀ y ∈ U, rhess (𝔼 n) (u a) y = rhess (𝔼 n) (b a) y := fun a y hy ↦
    rhess_add_const_of_contMDiffAt _ ((hsm a y hy).of_le (by simp))
  have hG : ∀ y ∈ U, gramField (E := 𝔼 n) u y = gramField (E := 𝔼 n) b y := by
    intro y hy; funext a c'
    rw [gramField_apply, gramField_apply, hgr a y hy, hgr c' y hy]
  -- the defect hypothesis of QS
  set κ : ℝ := (k : ℝ) ^ 2 + k + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hdef' : ∫⁻ y in U, ENNReal.ofReal (splitDefect1 (n := n) u ρ y) ∂μ ≤
      ENNReal.ofReal α * μ U := by
    have hcont := continuousOn_splitExcessOne hUo hb
    have h := setLIntegral_le_of_le_mul_sqrt (ν := μ) (S := U)
      (g := fun y ↦ splitDefect1 (n := n) u ρ y)
      (hcont.aemeasurable measurableSet_eball) measurableSet_eball
      (fun y _ ↦ add_nonneg (defectSq_nonneg _)
        (Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _)) hκ0.le (ℓ := α / κ) (by positivity)
      (fun y hy ↦ by
        have := splitDefect1_le (n := n) u hρ1 y
        rw [hG y hy] at this
        simp only [hhs _ y hy] at this
        exact this) hdef hβ
    refine h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    rw [show κ * (β / (2 * (α / κ)) + α / κ / 2) = κ ^ 2 * β / (2 * α) + α / 2 by
      field_simp]
    have : κ ^ 2 * β / (2 * α) ≤ α / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hβα]
    linarith
  -- QS
  obtain ⟨Y, instY, hYp, hYg, y, F, hF, hfst⟩ := exists_product_approx_of_splitting hn hμ
    (k := k) (K := K) (A := A + 1) (θ := θ) (t := ρ) hK hA1 hθ hρ hRic (q := q) (u := u)
    (fun a ↦ (hb a).add contMDiffOn_const)
    (fun a y hy ↦ by
      rw [show u a = fun w ↦ b a w + -b a q from rfl,
        rlap_add_const_of_contMDiffAt _ ((hsm a y hy).of_le (by simp))]
      exact harm a y hy)
    (fun a y hy ↦ by rw [hgr a y hy]; exact hgrad a y hy)
    (fun a ↦ by simp [hu]) hdef'
  -- the near-maximal pair
  set b' : MetricOf M → 𝔼 k := fun z ↦ WithLp.toLp 2 fun a ↦ b a (ofMetricOf z) with hb'
  set w : 𝔼 k := WithLp.toLp 2 fun a ↦ b a q with hw
  have hne : ((fun p : MetricOf M × MetricOf M ↦ |dist p.1 p.2 - dist (b' p.1) (b' p.2)|) ''
      (closedBall (toMetricOf q) ρ ×ˢ closedBall (toMetricOf q) ρ)).Nonempty :=
    ⟨_, ⟨(toMetricOf q, toMetricOf q), ⟨mem_closedBall_self hρ.le,
      mem_closedBall_self hρ.le⟩, rfl⟩⟩
  have hlt : (c - θ) * ρ < distortionFn b' (toMetricOf q) ρ := by
    rw [hcrit]; have := mul_pos hθ hρ; linarith [show (c - θ) * ρ = c * ρ - θ * ρ by ring]
  rw [distortionFn] at hlt
  obtain ⟨v, ⟨⟨x, x'⟩, ⟨hx, hx'⟩, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hlt
  simp only at hx hx' hv
  have hAρ : 0 ≤ (A + 1) * ρ := by positivity
  have hsubA : closedBall (toMetricOf q) ρ ⊆ closedBall (toMetricOf q) ((A + 1) * ρ) :=
    closedBall_subset_closedBall (by linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ A + 1 by linarith) hρ.le])
  have hxA := hsubA hx
  have hx'A := hsubA hx'
  have hzA : ∀ z : MetricOf M, z ∈ closedBall (toMetricOf q) ((A + 1) * ρ) →
      ofMetricOf z ∈ closedEBall q (ENNReal.ofReal ((A + 1) * ρ)) := fun z hz ↦
    (mem_closedEBall_iff_toMetricOf hAρ).2 hz
  have hU' : ∀ z : MetricOf M, (WithLp.toLp 2 fun a ↦ u a (ofMetricOf z) : 𝔼 k) = b' z - w := by
    intro z
    rw [hb', hw, ← WithLp.toLp_sub]
    congr 1
  have h1 := hfst _ (hzA x hxA)
  have h2 := hfst _ (hzA x' hx'A)
  rw [toMetricOf_ofMetricOf, hU', ← dist_eq_norm] at h1 h2
  -- the quantities
  set d := dist x x'
  set Δ := dist (b' x) (b' x')
  set P := dist (F x).fst (F x').fst
  set Q := dist (F x).snd (F x').snd
  set Fd := dist (F x) (F x')
  have hPΔ : |P - Δ| ≤ 2 * (θ * ρ) := by
    have := abs_dist_sub_dist_le_add (F x).fst (F x').fst (b' x - w) (b' x' - w)
    rw [dist_sub_right] at this
    linarith
  have hFd : |Fd - d| ≤ θ * ρ := hF.distortion x hxA x' hx'A
  have hPF : P ≤ Fd := dist_fst_le_withLp_two _ _
  have hP0 : 0 ≤ P := dist_nonneg
  have hQ0 : 0 ≤ Q := dist_nonneg
  have hsq : Fd ^ 2 = P ^ 2 + Q ^ 2 := by
    rw [show Fd = √(P ^ 2 + Q ^ 2) from dist_withLp_two _ _, Real.sq_sqrt (by positivity)]
  have hQ : 3 * (c * ρ) / 4 ≤ Q :=
    residual_arith hθ hρ hθc hv hPΔ hFd hPF hP0 hQ0 hsq
  -- the far point `a`
  have htri := dist_triangle (F x).snd y (F x').snd
  have hpick : ∃ a' : Y, c / 4 * ρ ≤ dist y a' := by
    by_cases h : c / 4 * ρ ≤ dist y (F x).snd
    · exact ⟨_, h⟩
    · refine ⟨(F x').snd, ?_⟩
      rw [dist_comm] at h
      push Not at h
      have := mul_pos hc hρ
      linarith
  obtain ⟨a', ha'⟩ := hpick
  have hseg : HasApproxSegments (WithLp 2 ((𝔼 k) × Y)) :=
    hasApproxSegments_of_normedSpace.withLp hYg.hasApproxSegments
  have h3θ : 3 * θ ≤ 1 := by linarith
  have hres := hF.restrict hseg (S := A * ρ) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right h3θ hρ.le, show (A + 1) * ρ = A * ρ + ρ by ring])
  refine ⟨Y, instY, hYp, hYg, y, a', ha', F, hres.mono ?_⟩
  rw [recenterConst]
  linarith [mul_le_mul_of_nonneg_right hθη hρ.le]

end IntermediateCurvature
