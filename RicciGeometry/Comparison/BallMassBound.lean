module

public import RicciGeometry.Comparison.BishopGromovFull

/-!
# Non-concentric Bishop–Gromov and ball mass lower bounds

Setting: `M` complete (not necessarily connected), `Ric ≥ (n − 1)k` with `k ≤ 0`, `n ≥ 1`, `μ` the
Riemannian volume. Consequences of the monotonicity of `r ↦ μ(B_r(y)) / v(n,k,r)`
(`antitoneOn_measure_eball_div_volModel_of_ricciGE`), used in the proof of Theorem 14.5.

* `measure_eball_le_mul_measure_eball_of_edist_le` (A1): for `d(x,y) ≤ d`, `0 ≤ s`, `0 < r ≤ s + d`,
  `μ(B_s(x)) ≤ cosh(√(−k(s+d)²))ⁿ⁻¹ ((s+d)/r)ⁿ μ(B_r(y))`;
* `measure_eball_le_massConst_mul` (A2): `y ∈ B_R(p)`, `0 < r ≤ 2R`:
  `μ(B_R(p)) ≤ massConst n (kR²) (R/r)ⁿ μ(B_r(y))`;
* `measure_eball_two_mul_le_of_edist_le` (A3): `d(x,y) ≤ σ ≤ 2R`, `0 < r ≤ σ`:
  `μ(B_{2σ}(x)) ≤ massConst' n (kR²) (σ/r)ⁿ μ(B_r(y))`.

The constants depend only on `n` and `a = kR²`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Constant of A2: `2ⁿ cosh(√(−4a))ⁿ⁻¹`, `a = kR²`. -/
def massConst (n : ℕ) (a : ℝ) : ℝ := 2 ^ n * Real.cosh √(-4 * a) ^ (n - 1)

/-- Constant of A3: `3ⁿ cosh(√(−36a))ⁿ⁻¹`, `a = kR²`. -/
def massConst' (n : ℕ) (a : ℝ) : ℝ := 3 ^ n * Real.cosh √(-36 * a) ^ (n - 1)

theorem cosh_sqrt_mono {L L' : ℝ} (h : L ≤ L') :
    Real.cosh √L ≤ Real.cosh √L' := by
  rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt h

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **A1, non-concentric Bishop–Gromov.** `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`, `M` complete (not
necessarily connected); `d(x,y) ≤ d`, `0 ≤ s`, `0 < r ≤ s + d`. -/
theorem measure_eball_le_mul_measure_eball_of_edist_le [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {x y : M} {s d r : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hxy : edist x y ≤ ENNReal.ofReal d) (hr : 0 < r) (hrs : r ≤ s + d) :
    μ (eball x (ENNReal.ofReal s)) ≤
      ENNReal.ofReal (Real.cosh √(-k * (s + d) ^ 2) ^ (n - 1) * ((s + d) / r) ^ n) *
        μ (eball y (ENNReal.ofReal r)) := by
  have hsub : eball x (ENNReal.ofReal s) ⊆ eball y (ENNReal.ofReal (s + d)) := by
    intro z hz
    simp only [mem_eball] at hz ⊢
    calc edist z y ≤ edist z x + edist x y := edist_triangle _ _ _
      _ ≤ edist z x + ENNReal.ofReal d := add_le_add_right hxy _
      _ < ENNReal.ofReal s + ENNReal.ofReal d := ENNReal.add_lt_add_right
          ENNReal.ofReal_ne_top hz
      _ = ENNReal.ofReal (s + d) := (ENNReal.ofReal_add hs hd).symm
  refine (measure_mono hsub).trans ?_
  have hR : 0 < s + d := hr.trans_le hrs
  have hV1 := volModel_pos (n := n) hn hk hr
  have hV2 := volModel_pos (n := n) hn hk hR
  have hA := antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic hμ y
    (show r ∈ {r : ℝ | 0 < r ∧ (k ≤ 0 ∨ r < π / √k)} from ⟨hr, Or.inl hk⟩)
    (show s + d ∈ {r : ℝ | 0 < r ∧ (k ≤ 0 ∨ r < π / √k)} from ⟨hR, Or.inl hk⟩) hrs
  simp only at hA
  have ha0 : ENNReal.ofReal (volModel n k (s + d)) ≠ 0 := (ENNReal.ofReal_pos.2 hV2).ne'
  rw [ENNReal.div_le_iff ha0 ENNReal.ofReal_ne_top] at hA
  have hB := volModel_div_le hn hk hr (by linarith : (0 : ℝ) ≤ s + d)
    (le_refl (-k * (s + d) ^ 2))
  refine hA.trans (le_of_eq_of_le ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    hB) _))
  rw [ENNReal.ofReal_div_of_pos hV1, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **A2, mass lower bound with exponent `n`.** `y ∈ B_R(p)`, `0 < r ≤ 2R`:
`μ(B_R(p)) ≤ massConst n (kR²) (R/r)ⁿ μ(B_r(y))`. -/
theorem measure_eball_le_massConst_mul [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p y : M} {R r : ℝ} (hR : 0 < R)
    (hy : y ∈ eball p (ENNReal.ofReal R)) (hr : 0 < r) (hrR : r ≤ 2 * R) :
    μ (eball p (ENNReal.ofReal R)) ≤
      ENNReal.ofReal (massConst n (k * R ^ 2) * (R / r) ^ n) *
        μ (eball y (ENNReal.ofReal r)) := by
  have h := measure_eball_le_mul_measure_eball_of_edist_le hn hk hRic hμ (x := p) (y := y)
    hR.le hR.le (by rw [edist_comm]; exact (mem_eball.1 hy).le) hr (by linarith)
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
  rw [massConst, show -k * (R + R) ^ 2 = -4 * (k * R ^ 2) by ring,
    show (R + R) / r = 2 * (R / r) by ring, mul_pow]
  ring

/-- **A3, non-concentric doubling.** `d(x,y) ≤ σ ≤ 2R`, `0 < r ≤ σ`:
`μ(B_{2σ}(x)) ≤ massConst' n (kR²) (σ/r)ⁿ μ(B_r(y))`. -/
theorem measure_eball_two_mul_le_of_edist_le [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {x y : M} {σ R r : ℝ} (hxy : edist x y ≤ ENNReal.ofReal σ)
    (hσR : σ ≤ 2 * R) (hr : 0 < r) (hrσ : r ≤ σ) :
    μ (eball x (ENNReal.ofReal (2 * σ))) ≤
      ENNReal.ofReal (massConst' n (k * R ^ 2) * (σ / r) ^ n) *
        μ (eball y (ENNReal.ofReal r)) := by
  have hσ : 0 < σ := hr.trans_le hrσ
  have h := measure_eball_le_mul_measure_eball_of_edist_le hn hk hRic hμ (x := x) (y := y)
    (s := 2 * σ) (d := σ) (by linarith) hσ.le hxy hr (by linarith)
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have e : ((3 * σ) / r) ^ n = 3 ^ n * (σ / r) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [massConst', show 2 * σ + σ = 3 * σ by ring, e]
  have hc : Real.cosh √(-k * (3 * σ) ^ 2) ≤ Real.cosh √(-36 * (k * R ^ 2)) := by
    refine cosh_sqrt_mono ?_
    have : σ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hσ.le hσR 2
    nlinarith
  have hp : Real.cosh √(-k * (3 * σ) ^ 2) ^ (n - 1) ≤ Real.cosh √(-36 * (k * R ^ 2)) ^ (n - 1) :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hc _
  have : 0 ≤ (σ / r) ^ n := by positivity
  have h3 : (0 : ℝ) ≤ 3 ^ n := by positivity
  calc Real.cosh √(-k * (3 * σ) ^ 2) ^ (n - 1) * (3 ^ n * (σ / r) ^ n)
      ≤ Real.cosh √(-36 * (k * R ^ 2)) ^ (n - 1) * (3 ^ n * (σ / r) ^ n) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    _ = 3 ^ n * Real.cosh √(-36 * (k * R ^ 2)) ^ (n - 1) * (σ / r) ^ n := by ring

end RicciGeometry
