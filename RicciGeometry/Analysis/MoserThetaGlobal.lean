module

public import RicciGeometry.Analysis.MoserThetaLocal
public import RicciGeometry.Comparison.DoublingManifold

/-!
# Theorem 15.14 for every `θ > 0`, general `kR²` and `λR²` (smooth positive functions)

Setting: `M` modelled on `𝔼 n`, `n ≥ 1`, complete and connected, Riemannian volume `μ`,
`Ric ≥ (n − 1)k`, `k ≤ 0`, `B_R(p)` a ball, `F` of class `C²`, `F > 0`, `ΔF ≥ −λF` on `B_R(p)`,
`λ ≥ 0`, with `−A ≤ k R²` and `λ R² ≤ B`.

* `le_moser_theta` (lecture notes, Theorem 15.14, intermediate version): for every `θ > 0` and
  `y ∈ B_{R/2}(p)`,
  `F(y) ≤ moserThetaGlobalConst n θ A B · (|B_R(p)|⁻¹ ∫_{B_R(p)} F^θ)^{1/θ}`.

Reduction to the normalized case: the ball `B_r(y)` with `r = R / 2^N`, `2^N > 1 + A + B`, is
normalized (`k r² ≥ −1`, `λ r² ≤ 1`) and lies in `B_R(p)`; `N + 1` doublings
(`measure_eball_two_mul_le_of_connected`, `doublingConst` bounded through `cosh`) give
`|B_R(p)| ≤ |B_{2R}(y)| ≤ D^{N+1} |B_r(y)|`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The number `N` of halvings: `2^N > A + B + 1`. -/
def moserScaleExp (A B : ℝ) : ℕ := ⌈A + B⌉₊ + 1

/-- The doubling constant bound `2ⁿ cosh(√(4A))ⁿ⁻¹`, valid whenever `−A ≤ k R²`. -/
def moserDoublingBound (n : ℕ) (A : ℝ) : ℝ := 2 ^ n * Real.cosh √(4 * A) ^ (n - 1)

/-- The constant of `le_moser_theta`. -/
def moserThetaGlobalConst (n : ℕ) (θ A B : ℝ) : ℝ :=
  moserThetaConst n θ * ((moserDoublingBound n A) ^ (moserScaleExp A B + 1)) ^ (1 / θ)

theorem doublingConst_le_moserDoublingBound (n : ℕ) {k R A : ℝ} (hA : -A ≤ k * R ^ 2) :
    doublingConst n k R ≤ moserDoublingBound n A := by
  unfold doublingConst moserDoublingBound
  have hsq : √(-k * (2 * R) ^ 2) ≤ √(4 * A) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hc : Real.cosh √(-k * (2 * R) ^ 2) ≤ Real.cosh √(4 * A) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hsq
  gcongr

theorem moserDoublingBound_nonneg (n : ℕ) (A : ℝ) : 0 ≤ moserDoublingBound n A := by
  unfold moserDoublingBound; have := Real.cosh_pos √(4 * A); positivity

section Theta

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 15.14 for every `θ > 0`** (smooth positive version, pointwise on `B_{R/2}(p)`). -/
theorem le_moser_theta (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F) (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB : lam * R ^ 2 ≤ B) {θ : ℝ} (hθ : 0 < θ)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal R), -(lam * F y) ≤ rlap (𝔼 n) F y) {y : M}
    (hy : y ∈ eball p (ENNReal.ofReal (R / 2))) :
    F y ≤ moserThetaGlobalConst n θ A B *
      ((∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ) /
        μ.real (eball p (ENNReal.ofReal R))) ^ (1 / θ) := by
  set N := moserScaleExp A B with hN
  set D := moserDoublingBound n A with hD
  have hD0 : 0 ≤ D := moserDoublingBound_nonneg n A
  have hA0 : 0 ≤ A := by nlinarith [sq_nonneg R]
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  set P : ℝ := 2 ^ N with hP
  have hPN : A + B + 1 < P := by
    have h1 : (N : ℝ) < P := by rw [hP]; exact_mod_cast Nat.lt_two_pow_self
    have h2 : A + B ≤ (⌈A + B⌉₊ : ℝ) := Nat.le_ceil _
    have : (N : ℝ) = ⌈A + B⌉₊ + 1 := by rw [hN, moserScaleExp]; push_cast; ring
    linarith
  have hP1 : 1 < P := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP0 : 0 < P := by linarith
  set r : ℝ := R / P with hr
  have hr0 : 0 < r := div_pos hR hP0
  have hrR : r * P = R := by rw [hr]; field_simp
  have hr2 : r ≤ R / 2 := by
    have hN1 : 1 ≤ N := by simp [hN, moserScaleExp]
    have : (2 : ℝ) ≤ P := by
      rw [hP]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN1
    rw [hr, div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
  have hrP2 : k * r ^ 2 = (k * R ^ 2) / P ^ 2 := by rw [hr]; field_simp
  have hkr : -1 ≤ k * r ^ 2 := by
    rw [hrP2, le_div_iff₀ (by positivity)]; nlinarith
  have hlamr : lam * r ^ 2 ≤ 1 := by
    have : lam * r ^ 2 = (lam * R ^ 2) / P ^ 2 := by rw [hr]; field_simp
    rw [this, div_le_one (by positivity)]; nlinarith
  have hsubset : eball y (ENNReal.ofReal r) ⊆ eball p (ENNReal.ofReal R) :=
    eball_ofReal_subset_of_edist_lt (a := r) (d := R / 2) (b := R) hr0.le (by positivity) (mem_eball.1 hy) (by linarith)
  have hloc := le_moser_theta_local hn hk hRic hμ hr0 hkr hF hFpos hlam hlamr hθ
    (fun z hz ↦ hsub z (hsubset hz))
  have hVy0 : 0 < μ.real (eball y (ENNReal.ofReal r)) :=
    ENNReal.toReal_pos (measure_eball_pos hμ y hr0).ne' (measure_eball_lt_top_of_connected hμ y r)
  have hV0 : 0 < μ.real (eball p (ENNReal.ofReal R)) :=
    ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' (measure_eball_lt_top_of_connected hμ p R)
  have hcont : Continuous fun x ↦ F x ^ θ :=
    hF.continuous.rpow_const (fun x ↦ Or.inl (hFpos x).ne')
  have hiR := integrableOn_eball_of_continuous hμ hcont p R
  have hdbl : ∀ i ≤ N + 1, μ (eball y (ENNReal.ofReal (2 ^ i * r))) ≤
      ENNReal.ofReal D ^ i * μ (eball y (ENNReal.ofReal r)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hiN : i ≤ N := by omega
      have h2i : 2 ^ i * r ≤ R := by
        calc 2 ^ i * r ≤ 2 ^ N * r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hiN) hr0.le
          _ = R := by rw [← hP, mul_comm]; exact hrR
      have hpos : 0 < 2 ^ i * r := by positivity
      have h1 := measure_eball_two_mul_le_of_connected hn hk hRic hμ y hpos h2i
      have hc : ENNReal.ofReal (doublingConst n k R) ≤ ENNReal.ofReal D :=
        ENNReal.ofReal_le_ofReal (doublingConst_le_moserDoublingBound n hA)
      have e : ENNReal.ofReal (2 ^ (i + 1) * r) = ENNReal.ofReal (2 * (2 ^ i * r)) := by
        congr 1; ring
      calc μ (eball y (ENNReal.ofReal (2 ^ (i + 1) * r)))
          = μ (eball y (ENNReal.ofReal (2 * (2 ^ i * r)))) := by rw [e]
        _ ≤ ENNReal.ofReal (doublingConst n k R) * μ (eball y (ENNReal.ofReal (2 ^ i * r))) := h1
        _ ≤ ENNReal.ofReal D * (ENNReal.ofReal D ^ i * μ (eball y (ENNReal.ofReal r))) :=
            mul_le_mul' hc (ih (by omega))
        _ = ENNReal.ofReal D ^ (i + 1) * μ (eball y (ENNReal.ofReal r)) := by
            rw [pow_succ]; ring
  have hbig := hdbl (N + 1) le_rfl
  have e2 : (2 : ℝ) ^ (N + 1) * r = 2 * R := by rw [pow_succ, ← hP, ← hrR]; ring
  rw [e2] at hbig
  have hsub2 : eball p (ENNReal.ofReal R) ⊆ eball y (ENNReal.ofReal (2 * R)) :=
    eball_ofReal_subset_of_edist_lt (a := R) (d := R / 2) (b := 2 * R) hR.le (by positivity) (by rw [edist_comm]; exact mem_eball.1 hy)
      (by linarith)
  have hVle : μ.real (eball p (ENNReal.ofReal R)) ≤
      D ^ (N + 1) * μ.real (eball y (ENNReal.ofReal r)) := by
    have h1 : μ (eball p (ENNReal.ofReal R)) ≤
        ENNReal.ofReal D ^ (N + 1) * μ (eball y (ENNReal.ofReal r)) :=
      (measure_mono hsub2).trans hbig
    have hfin : ENNReal.ofReal D ^ (N + 1) * μ (eball y (ENNReal.ofReal r)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (measure_eball_lt_top_of_connected hμ y r)
    calc μ.real (eball p (ENNReal.ofReal R)) = (μ (eball p (ENNReal.ofReal R))).toReal := rfl
      _ ≤ (ENNReal.ofReal D ^ (N + 1) * μ (eball y (ENNReal.ofReal r))).toReal :=
          ENNReal.toReal_mono hfin h1
      _ = D ^ (N + 1) * μ.real (eball y (ENNReal.ofReal r)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hD0]; rfl
  have hIy : ∫ x in eball y (ENNReal.ofReal r), F x ^ θ ∂μ ≤
      ∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ :=
    setIntegral_mono_set hiR (Filter.Eventually.of_forall fun x ↦
      Real.rpow_nonneg (hFpos x).le _) (Filter.Eventually.of_forall hsubset)
  have hIR0 : 0 ≤ ∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hFpos x).le _
  have hIy0 : 0 ≤ ∫ x in eball y (ENNReal.ofReal r), F x ^ θ ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hFpos x).le _
  have hWy : (∫ x in eball y (ENNReal.ofReal r), F x ^ θ ∂μ) /
        μ.real (eball y (ENNReal.ofReal r)) ≤
      D ^ (N + 1) * ((∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ) /
        μ.real (eball p (ENNReal.ofReal R))) := by
    rw [div_le_iff₀ hVy0]
    calc _ ≤ ∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ := hIy
      _ = (∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ) /
            μ.real (eball p (ENNReal.ofReal R)) * μ.real (eball p (ENNReal.ofReal R)) := by
          field_simp
      _ ≤ (∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ) /
            μ.real (eball p (ENNReal.ofReal R)) *
            (D ^ (N + 1) * μ.real (eball y (ENNReal.ofReal r))) :=
          mul_le_mul_of_nonneg_left hVle (div_nonneg hIR0 hV0.le)
      _ = _ := by ring
  have hWy0 : 0 ≤ (∫ x in eball y (ENNReal.ofReal r), F x ^ θ ∂μ) /
      μ.real (eball y (ENNReal.ofReal r)) := div_nonneg hIy0 hVy0.le
  have hrp := Real.rpow_le_rpow hWy0 hWy (by positivity : (0 : ℝ) ≤ 1 / θ)
  rw [Real.mul_rpow (pow_nonneg hD0 _) (div_nonneg hIR0 hV0.le)] at hrp
  have hC0nn : 0 ≤ moserThetaConst n θ := by
    by_contra h
    have h := lt_of_not_ge h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (Real.rpow_nonneg hWy0 (1 / θ))
    linarith [hFpos y]
  calc F y ≤ _ := hloc
    _ ≤ moserThetaConst n θ * ((D ^ (N + 1)) ^ (1 / θ) *
        ((∫ x in eball p (ENNReal.ofReal R), F x ^ θ ∂μ) /
          μ.real (eball p (ENNReal.ofReal R))) ^ (1 / θ)) :=
        mul_le_mul_of_nonneg_left hrp hC0nn
    _ = _ := by simp only [moserThetaGlobalConst, hD, hN]; ring

end Theta

end RicciGeometry
