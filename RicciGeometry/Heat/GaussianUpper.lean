module

public import RicciGeometry.Heat.GaussianUpperAux

/-!
# Theorem 11.6 (3): the Gaussian upper bound

For `M` complete and connected with `Ric ≥ 0` (`n ≥ 1`), `μ` the Riemannian volume, `H` with `IsHeatKernel n μ H`
(only `mass_le` enters, through the Davies–Gaffney estimate; no minimality and no stochastic completeness)
and `0 < ε < 1`:
`H(x, y, t) ≤ C(n, ε) / √(V_x(√t) V_y(√t)) · exp (-d(x, y)² / ((4 + ε) t))`, with `V_x(r) = ballVolume μ x r`.

Proof: Harnack twice (in `x`, then in `y`) from `t` to `t₂ = (1 + θ)² t` on balls of radius `√(θ t)`, `θ = ε/20`,
averaging over both balls, the Davies–Gaffney estimate with `d(B_x, B_y) ≥ d - 2√(θ t)`, the elementary inequality
`gauss_exponent_alg` for the exponent, and Bishop–Gromov for the volumes.  The constant is `lyGaussUpperConst`
(the lower bound of 11.6 (3) carries its own constant; `lyGaussConst` is their maximum).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section GaussUpper

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

/-- The constant of the Gaussian upper bound: `C(n)² · (20/ε)^{n/2} · e`, with `C(n) = 2^{n/2} e^{1/4}`
(`lyDiagUpperConst`); parameters `θ = ε/20`. -/
def lyGaussUpperConst (n : ℕ) (ε : ℝ) : ℝ :=
  lyDiagUpperConst n ^ 2 * (1 / √(ε / 20)) ^ n * Real.exp 1

theorem lyGaussUpperConst_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < lyGaussUpperConst n ε := by
  have := lyDiagUpperConst_pos n
  have : 0 < √(ε / 20) := Real.sqrt_pos.2 (by positivity)
  unfold lyGaussUpperConst; positivity

theorem one_lt_lyGaussUpperConst (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < lyGaussUpperConst n ε := by
  have hC : 1 ≤ lyDiagUpperConst n := by
    unfold lyDiagUpperConst
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_exp (by norm_num))
  have hs0 : 0 < √(ε / 20) := Real.sqrt_pos.2 (by positivity)
  have hs1 : √(ε / 20) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hq : 1 ≤ (1 / √(ε / 20)) ^ n :=
    one_le_pow₀ ((one_le_div hs0).2 hs1)
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  unfold lyGaussUpperConst
  have h2 : 1 ≤ lyDiagUpperConst n ^ 2 * (1 / √(ε / 20)) ^ n := by
    nlinarith [one_le_pow₀ (n := 2) hC]
  nlinarith

/-- **Theorem 11.6 (3), Gaussian upper bound**: for `M` complete and connected with
`Ric ≥ 0` (`n ≥ 1`), `μ` the Riemannian volume, `H` with `IsHeatKernel n μ H`, and `0 < ε < 1`:
`H(x, y, t) ≤ C(n, ε) / √(V_x(√t) V_y(√t)) · exp (-d(x, y)² / ((4 + ε) t))`. -/
theorem li_yau_gaussian_upper (hn : 1 ≤ n) (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x y : M) {t : ℝ} (ht : 0 < t) :
    H x y t ≤ lyGaussUpperConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
      Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) := by
  set θ : ℝ := ε / 20 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 3 := by rw [hθ]; linarith
  have hθ1' : θ ≤ 1 := by linarith
  set r := √(θ * t) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = θ * t := Real.sq_sqrt (by positivity)
  set d := (edist x y).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  set Bx := eball x (ENNReal.ofReal r) with hBx
  set By := eball y (ENNReal.ofReal r) with hBy
  set t₂ := (1 + θ) * ((1 + θ) * t) with ht₂
  have ht₂0 : 0 < t₂ := by positivity
  set r' := max (d - 2 * r) 0 with hr'
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hpos : ∀ z : M, ∀ ρ : ℝ, 0 < ρ → 0 < ballVolume μ z ρ := fun z ρ hρ ↦
    ENNReal.toReal_pos (measure_eball_pos hμ z hρ).ne' (measure_eball_lt_top_of_connected hμ z ρ)
  have hmx := hpos x r hr0
  have hmy := hpos y r hr0
  have hVx := hpos x (√t) (Real.sqrt_pos.2 ht)
  have hVy := hpos y (√t) (Real.sqrt_pos.2 ht)
  set mx := ballVolume μ x r with hmxd
  set my := ballVolume μ y r with hmyd
  set Vx := ballVolume μ x (√t) with hVxd
  set Vy := ballVolume μ y (√t) with hVyd
  -- averaging
  have h1 := hH.volumes_mul_le_integral hRic hμ hθ0 hθ1' ht x y
  -- Davies-Gaffney between the two balls
  have hAB : ∀ x' ∈ Bx, ∀ a ∈ By, r' ≤ (edist x' a).toReal := by
    intro x' hx' a ha
    refine max_le ?_ ENNReal.toReal_nonneg
    have t1 := heat_toReal_edist_triangle x x' y
    have t2 := heat_toReal_edist_triangle x' a y
    have t3 := toReal_edist_le_of_mem_eball hr0.le hx'
    have t4 := toReal_edist_le_of_mem_eball hr0.le ha
    rw [edist_comm a y] at t2
    rw [edist_comm x' y] at t1
    rw [edist_comm y a] at t4
    have t5 := heat_toReal_edist_triangle x x' y
    have t6 := heat_toReal_edist_triangle x' a y
    simp only [hd]
    have t7 : (edist x' y).toReal ≤ (edist x' a).toReal + (edist a y).toReal :=
      heat_toReal_edist_triangle x' a y
    have t8 : (edist x y).toReal ≤ (edist x x').toReal + (edist x' y).toReal :=
      heat_toReal_edist_triangle x x' y
    have t9 : (edist a y).toReal ≤ r := by
      rw [edist_comm a y]; exact toReal_edist_le_of_mem_eball hr0.le ha
    linarith
  have h2 := davies_gaffney hH hμ (isOpen_eball (x := y) (r := ENNReal.ofReal r))
    (isCompact_closure_eball (n := n) y r)
    ⟨y, mem_eball.2 (by simpa using ENNReal.ofReal_pos.2 hr0)⟩ isOpen_eball.measurableSet
    (measure_eball_lt_top_of_connected hμ x r) hr'0 hAB ht₂0
  have hrealBy : μ.real By = my := rfl
  have hrealBx : μ.real Bx = mx := rfl
  rw [hrealBy, hrealBx] at h2
  set S := √(mx * my) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (mul_pos hmx hmy)
  have hSS : S ^ 2 = mx * my := Real.sq_sqrt (mul_pos hmx hmy).le
  set E := Real.exp (-(r' ^ 2 / (4 * t₂))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hC := lyDiagUpperConst_pos n
  have h3 : S * H x y t ≤ lyDiagUpperConst n ^ 2 * E := by
    have h12 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [mul_comm my mx] at h12
    have : S * (S * H x y t) ≤ S * (lyDiagUpperConst n ^ 2 * E) := by
      calc S * (S * H x y t) = mx * my * H x y t := by rw [← mul_assoc, ← sq, hSS]
        _ ≤ _ := h12
        _ = S * (lyDiagUpperConst n ^ 2 * E) := by rw [← hS]; ring
    exact le_of_mul_le_mul_left this hS0
  -- Bishop-Gromov
  set q : ℝ := (1 / √θ) ^ n with hq
  have hq0 : 0 < q := by
    have : 0 < √θ := Real.sqrt_pos.2 hθ0
    positivity
  have hbx := ballVolume_sqrt_le hn hRic hμ x hθ0 hθ1' ht
  have hby := ballVolume_sqrt_le hn hRic hμ y hθ0 hθ1' ht
  have hS0' : 0 < √(Vx * Vy) := Real.sqrt_pos.2 (mul_pos hVx hVy)
  have hSV : √(Vx * Vy) ≤ q * S := by
    have : Vx * Vy ≤ (q * S) ^ 2 := by
      rw [mul_pow, hSS]
      calc Vx * Vy ≤ (q * mx) * (q * my) := mul_le_mul hbx hby hVy.le (by positivity)
        _ = q ^ 2 * (mx * my) := by ring
    calc √(Vx * Vy) ≤ √((q * S) ^ 2) := Real.sqrt_le_sqrt this
      _ = q * S := Real.sqrt_sq (by positivity)
  -- exponent
  have hexp : E ≤ Real.exp 1 * Real.exp (-d ^ 2 / ((4 + ε) * t)) := by
    have halg := gauss_exponent_alg hθ0 hθ1 ht hd0 (s := r) hr2
    have e1 : 4 + 20 * θ = 4 + ε := by rw [hθ]; ring
    have e2 : 4 * ((1 + θ) ^ 2 * t) = 4 * t₂ := by rw [ht₂]; ring
    rw [e1, e2] at halg
    rw [← Real.exp_add, hE]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  have hqf : lyGaussUpperConst n ε = lyDiagUpperConst n ^ 2 * q * Real.exp 1 := by
    unfold lyGaussUpperConst; rw [hq, hθ]
  rw [hqf]
  set F := Real.exp (-d ^ 2 / ((4 + ε) * t)) with hF
  have hF0 : 0 < F := Real.exp_pos _
  rw [div_mul_eq_mul_div, le_div_iff₀ hS0']
  have hHnn := (hH.pos x y t ht).le
  calc H x y t * √(Vx * Vy) ≤ H x y t * (q * S) := mul_le_mul_of_nonneg_left hSV hHnn
    _ = q * (S * H x y t) := by ring
    _ ≤ q * (lyDiagUpperConst n ^ 2 * E) := mul_le_mul_of_nonneg_left h3 hq0.le
    _ ≤ q * (lyDiagUpperConst n ^ 2 * (Real.exp 1 * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hq0.le
    _ = _ := by ring

end GaussUpper

end RicciGeometry
