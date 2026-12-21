module

public import RicciGeometry.Heat.GaussianUpper

/-!
# Theorem 11.6 (3): the dyadic tail estimate

For `M` complete and connected with `Ric ≥ 0` (`n ≥ 1`), `μ` the Riemannian volume and `H` with
`IsHeatKernel n μ H`: there is a radius `R = lyTailRadius n` (depending only on `n`) such that
`∫_{M ∖ B_y(R √s)} H(z, y, s) dμ(z) ≤ 1/2` for every `y` and `s > 0`; hence, when `∫ H(z, y, s) dμ(z) = 1`,
`∫_{B_y(R √s)} H(z, y, s) dμ(z) ≥ 1/2`.

Proof: the Gaussian upper bound with `ε = 1/2`, Bishop–Gromov (to compare `V_z` with `V_y` and to bound the
volume of the dyadic annuli `{2^k R √s ≤ d(z, y) < 2^(k+1) R √s}` by `(2^(k+1) R)^n V_y(√s)`), and a
geometric series: the `k`-th annulus contributes at most `A e^(-R²/9) e^(-k)`, `A = Cu 72^n n!`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Nat

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `4 · C_u · 72ⁿ · n!`, with `C_u = lyGaussUpperConst n (1/2)`: the quantity whose logarithm fixes the tail radius. -/
def lyTailC (n : ℕ) : ℝ := 4 * lyGaussUpperConst n (1 / 2) * 72 ^ n * n !

theorem lyTailC_pos (n : ℕ) : 0 < lyTailC n := by
  have := lyGaussUpperConst_pos n (ε := 1 / 2) (by norm_num)
  unfold lyTailC; positivity

/-- The tail radius `R(n) = 3 + 3 √(log (lyTailC n)) ≥ 3`. -/
def lyTailRadius (n : ℕ) : ℝ := 3 + 3 * √(Real.log (lyTailC n))

theorem three_le_lyTailRadius (n : ℕ) : 3 ≤ lyTailRadius n := by
  unfold lyTailRadius; have := Real.sqrt_nonneg (Real.log (lyTailC n)); linarith

theorem lyTailRadius_sq (n : ℕ) : 9 * Real.log (lyTailC n) ≤ lyTailRadius n ^ 2 := by
  unfold lyTailRadius
  set L := Real.log (lyTailC n)
  have h0 := Real.sqrt_nonneg L
  rcases le_total 0 L with h | h
  · have := Real.sq_sqrt h
    nlinarith
  · nlinarith

/-- One dyadic term, pure real algebra. -/
theorem tail_term_bound (n : ℕ) {C R : ℝ} (hC : 0 < C) (hR : 3 ≤ R) (k : ℕ) :
    C * (1 + R * 2 ^ (k + 1)) ^ n * (R * 2 ^ (k + 1)) ^ n *
        Real.exp (-((R * 2 ^ k) ^ 2 * (2 / 9))) ≤
      C * 72 ^ n * n ! * Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ)) := by
  set x : ℝ := (R * 2 ^ k) ^ 2 with hx
  set r1 : ℝ := R * 2 ^ (k + 1) with hr1
  have hR0 : 0 < R := by linarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hr1ge : 1 ≤ r1 := by
    rw [hr1, pow_succ]; nlinarith
  have hr1sq : r1 ^ 2 = 4 * x := by rw [hr1, hx, pow_succ]; ring
  have hx0 : 0 ≤ x := by positivity
  have hP : (1 + r1) ^ n * r1 ^ n ≤ (8 * x) ^ n := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hfac : x ^ n ≤ 9 ^ n * n ! * Real.exp (x / 9) := by
    have h := Real.pow_div_factorial_le_exp (x / 9) (by positivity) n
    rw [div_pow, div_le_iff₀ (by positivity)] at h
    have : (0 : ℝ) < 9 ^ n := by positivity
    calc x ^ n = (x ^ n / 9 ^ n) * 9 ^ n := by field_simp
      _ ≤ (Real.exp (x / 9) * n !) * 9 ^ n := by gcongr
      _ = _ := by ring
  have hb : (8 * x) ^ n ≤ 72 ^ n * n ! * Real.exp (x / 9) := by
    rw [mul_pow]
    calc 8 ^ n * x ^ n ≤ 8 ^ n * (9 ^ n * n ! * Real.exp (x / 9)) := by gcongr
      _ = (8 * 9) ^ n * n ! * Real.exp (x / 9) := by rw [mul_pow]; ring
      _ = _ := by norm_num
  have hgrow : R ^ 2 / 9 + k ≤ x / 9 := by
    have h4 : (1 : ℝ) + (k : ℝ) * 3 ≤ (1 + 3) ^ k := one_add_mul_le_pow (by norm_num) k
    have hx' : x = R ^ 2 * 4 ^ k := by rw [hx, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have h4' : (1 : ℝ) + (k : ℝ) * 3 ≤ 4 ^ k := by norm_num at h4; exact h4
    have hR2 : 9 ≤ R ^ 2 := by nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hx']
    nlinarith [mul_le_mul_of_nonneg_left h4' (sq_nonneg R), mul_nonneg hk (sub_nonneg.2 hR2)]
  have hexp : Real.exp (-((R * 2 ^ k) ^ 2 * (2 / 9))) = Real.exp (-(2 * x / 9)) := by
    congr 1; rw [← hx]; ring
  rw [hexp]
  have e1 : Real.exp (x / 9) * Real.exp (-(2 * x / 9)) = Real.exp (-(x / 9)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(x / 9)) ≤ Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  calc C * (1 + r1) ^ n * r1 ^ n * Real.exp (-(2 * x / 9))
      = C * ((1 + r1) ^ n * r1 ^ n) * Real.exp (-(2 * x / 9)) := by ring
    _ ≤ C * (72 ^ n * n ! * Real.exp (x / 9)) * Real.exp (-(2 * x / 9)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.trans hb) hC.le)
          (Real.exp_pos _).le
    _ = C * 72 ^ n * n ! * (Real.exp (x / 9) * Real.exp (-(2 * x / 9))) := by ring
    _ = C * 72 ^ n * n ! * Real.exp (-(x / 9)) := by rw [e1]
    _ ≤ C * 72 ^ n * n ! * (Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ))) := by gcongr
    _ = _ := by ring

section Tail

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

/-- Bishop–Gromov (`k = 0`, `n ≥ 1`), non-concentric, for `ballVolume`:
`d(x, y) ≤ d`, `0 ≤ s`, `0 < r ≤ s + d` give `V_x(s) ≤ ((s + d)/r)ⁿ V_y(r)`. -/
theorem ballVolume_le_pow_mul (hn : 1 ≤ n) (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    {x y : M} {s d r : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hxy : edist x y ≤ ENNReal.ofReal d)
    (hr : 0 < r) (hrs : r ≤ s + d) :
    ballVolume μ x s ≤ ((s + d) / r) ^ n * ballVolume μ y r := by
  have hR0 : RicciGE n M (((n : ℝ) - 1) * 0) := by rw [mul_zero]; exact hRic
  have h := measure_eball_le_mul_measure_eball_of_edist_le hn le_rfl hR0 hμ hs hd hxy hr hrs
  have hfin := measure_eball_lt_top_of_connected hμ y r
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  have hsd : 0 ≤ s + d := by linarith
  have hpos : 0 ≤ ((s + d) / r) ^ n := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by simpa using hpos)] at h2
  simpa [ballVolume] using h2

/-- Pointwise decay in the unit-scale volume: `H(z, y, s) V_y(√s) ≤ Cu (1 + d/√s)ⁿ e^(-d²/((9/2) s))`,
`d = d(z, y)`, `Cu = lyGaussUpperConst n (1/2)`. -/
theorem IsHeatKernel.mul_ballVolume_le_decay (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) (hH : IsHeatKernel n μ H) (y z : M) {s : ℝ} (hs : 0 < s) :
    H z y s * ballVolume μ y (√s) ≤
      lyGaussUpperConst n (1 / 2) * (1 + (edist z y).toReal / √s) ^ n *
        Real.exp (-(edist z y).toReal ^ 2 / ((4 + 1 / 2) * s)) := by
  have hup := li_yau_gaussian_upper hn hRic hμ hH (ε := 1 / 2) (by norm_num) (by norm_num) z y hs
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hpos : ∀ w : M, 0 < ballVolume μ w (√s) := fun w ↦
    ENNReal.toReal_pos (measure_eball_pos hμ w hs').ne' (measure_eball_lt_top_of_connected hμ w (√s))
  set d := (edist z y).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hedist : edist y z ≤ ENNReal.ofReal d := by
    rw [edist_comm, hd, ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace z y)]
  have hbg := ballVolume_le_pow_mul hn hRic hμ (x := y) (y := z) (s := √s) (d := d) (r := √s)
    hs'.le hd0 hedist hs' (by linarith)
  have e : (√s + d) / √s = 1 + d / √s := by field_simp
  rw [e] at hbg
  set q : ℝ := (1 + d / √s) ^ n with hq
  have hds : 0 ≤ d / √s := by positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith)
  set Vy := ballVolume μ y (√s) with hVy
  set Vz := ballVolume μ z (√s) with hVz
  have hVy0 := hpos y
  have hVz0 := hpos z
  have hS : Vy / q ≤ √(Vz * Vy) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hbg hVy0.le, mul_pos hVy0 hVz0]
  have hS0 : 0 < Vy / q := by positivity
  have h1 : lyGaussUpperConst n (1 / 2) / √(Vz * Vy) ≤ lyGaussUpperConst n (1 / 2) / (Vy / q) :=
    div_le_div_of_nonneg_left (lyGaussUpperConst_pos n (by norm_num)).le hS0 hS
  have hE0 := Real.exp_pos (-d ^ 2 / ((4 + 1 / 2) * s))
  calc H z y s * Vy ≤ lyGaussUpperConst n (1 / 2) / √(Vz * Vy) *
          Real.exp (-d ^ 2 / ((4 + 1 / 2) * s)) * Vy := by gcongr
    _ ≤ lyGaussUpperConst n (1 / 2) / (Vy / q) * Real.exp (-d ^ 2 / ((4 + 1 / 2) * s)) * Vy := by
        gcongr
    _ = _ := by
        have hVy1 : Vy ≠ 0 := hVy0.ne'
        field_simp

/-- The dyadic annulus `{z | 2^k R √s ≤ d(z, y) < 2^(k+1) R √s}`. -/
def tailAnnulus (y : M) (R s : ℝ) (k : ℕ) : Set M :=
  eball y (ENNReal.ofReal (R * 2 ^ (k + 1) * √s)) \ eball y (ENNReal.ofReal (R * 2 ^ k * √s))

theorem measurableSet_tailAnnulus (y : M) (R s : ℝ) (k : ℕ) :
    MeasurableSet (tailAnnulus y R s k) :=
  isOpen_eball.measurableSet.diff isOpen_eball.measurableSet

theorem pairwise_disjoint_tailAnnulus (y : M) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    Pairwise (Disjoint on tailAnnulus y R s) := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have key : ∀ i j : ℕ, i < j → Disjoint (tailAnnulus y R s i) (tailAnnulus y R s j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj ↦ hzj.2 ?_
    have h2 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
    have h3 : R * 2 ^ (i + 1) * √s ≤ R * 2 ^ j * √s := by gcongr
    exact lt_of_lt_of_le hzi.1 (ENNReal.ofReal_le_ofReal h3)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem compl_eball_subset_iUnion_tailAnnulus (y : M) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    (eball y (ENNReal.ofReal (R * √s)))ᶜ ⊆ ⋃ k, tailAnnulus y R s k := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  intro z hz
  have hz' : ENNReal.ofReal (R * √s) ≤ edist z y := not_lt.1 hz
  have hfin := edist_ne_top_of_connectedSpace z y
  have hge : R * √s ≤ (edist z y).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hz'
  have hRs : 0 < R * √s := by positivity
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := (edist z y).toReal / (R * √s)) (y := (2 : ℝ))
    ((one_le_div hRs).2 hge) (by norm_num)
  rw [le_div_iff₀ hRs] at hk1
  rw [div_lt_iff₀ hRs] at hk2
  refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
  · exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 (by nlinarith)
  · intro hlt
    have := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hlt
    nlinarith

/-- One dyadic annulus contributes at most `Cu 72ⁿ n! e^(-R²/9) e^(-k)`. -/
theorem IsHeatKernel.setIntegral_tailAnnulus_le (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) (hH : IsHeatKernel n μ H) (y : M) {R : ℝ} (hR : 3 ≤ R) {s : ℝ}
    (hs : 0 < s) (k : ℕ) :
    ∫ z in tailAnnulus y R s k, H z y s ∂μ ≤
      lyGaussUpperConst n (1 / 2) * 72 ^ n * n ! * Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hCu := lyGaussUpperConst_pos n (ε := 1 / 2) (by norm_num)
  set Cu := lyGaussUpperConst n (1 / 2) with hCudef
  have hV : 0 < ballVolume μ y (√s) :=
    ENNReal.toReal_pos (measure_eball_pos hμ y hs').ne' (measure_eball_lt_top_of_connected hμ y _)
  set V := ballVolume μ y (√s) with hVdef
  set ρk : ℝ := R * 2 ^ k with hρk
  set ρ1 : ℝ := R * 2 ^ (k + 1) with hρ1
  have hρk0 : 0 < ρk := by positivity
  have hρ1ge : 1 ≤ ρ1 := by
    have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    rw [hρ1]; nlinarith
  set K : ℝ := Cu * (1 + ρ1) ^ n * Real.exp (-(ρk ^ 2 * (2 / 9))) / V with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ z ∈ tailAnnulus y R s k, H z y s ≤ K := by
    intro z hz
    have hz1 : edist z y < ENNReal.ofReal (ρ1 * √s) := hz.1
    have hz2 : ¬ edist z y < ENNReal.ofReal (ρk * √s) := hz.2
    have hfin := edist_ne_top_of_connectedSpace z y
    have hdk : ρk * √s ≤ (edist z y).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1 (not_lt.1 hz2)
    have hdk1 : (edist z y).toReal ≤ ρ1 * √s :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hz1.le
    set d := (edist z y).toReal with hd
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hmain := hH.mul_ballVolume_le_decay hn hRic hμ y z hs
    rw [← hd] at hmain
    have e1 : (1 + d / √s) ^ n ≤ (1 + ρ1) ^ n := by
      have : d / √s ≤ ρ1 := by rw [div_le_iff₀ hs']; exact hdk1
      gcongr
    have e2 : Real.exp (-d ^ 2 / ((4 + 1 / 2) * s)) ≤ Real.exp (-(ρk ^ 2 * (2 / 9))) := by
      apply Real.exp_le_exp.2
      rw [neg_div]; apply neg_le_neg
      rw [le_div_iff₀ (by positivity)]
      have h1 : (ρk * √s) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hdk 2
      have h2 : (ρk * √s) ^ 2 = ρk ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs.le]
      calc ρk ^ 2 * (2 / 9) * ((4 + 1 / 2) * s) = ρk ^ 2 * s := by ring
        _ ≤ d ^ 2 := by linarith
    have h3 : H z y s * V ≤ Cu * (1 + ρ1) ^ n * Real.exp (-(ρk ^ 2 * (2 / 9))) :=
      hmain.trans (by gcongr)
    rw [hK]; exact (le_div_iff₀ hV).2 h3
  have hfinU : μ (tailAnnulus y R s k) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_eball_lt_top_of_connected hμ y (ρ1 * √s))
      (measure_mono Set.sdiff_subset)
  have hint : IntegrableOn (fun z ↦ H z y s) (tailAnnulus y R s k) μ :=
    (hH.integrable y s hs).integrableOn
  have h1 : ∫ z in tailAnnulus y R s k, H z y s ∂μ ≤ ∫ z in tailAnnulus y R s k, K ∂μ :=
    setIntegral_mono_on hint (integrableOn_const hfinU) (measurableSet_tailAnnulus y R s k) hpt
  rw [setIntegral_const, smul_eq_mul] at h1
  have hvol : μ.real (tailAnnulus y R s k) ≤ ρ1 ^ n * V := by
    have hle : μ.real (tailAnnulus y R s k) ≤ ballVolume μ y (ρ1 * √s) :=
      ENNReal.toReal_mono (measure_eball_lt_top_of_connected hμ y _) (measure_mono Set.sdiff_subset)
    refine hle.trans ?_
    have hbg := ballVolume_le_pow_mul hn hRic hμ (x := y) (y := y) (s := ρ1 * √s) (d := 0)
      (r := √s) (by positivity) le_rfl (by simp) hs' (by have := mul_le_mul_of_nonneg_right hρ1ge hs'.le; linarith)
    have e : (ρ1 * √s + 0) / √s = ρ1 := by field_simp; ring
    rw [e] at hbg; exact hbg
  have h2 : ∫ z in tailAnnulus y R s k, H z y s ∂μ ≤ Cu * (1 + ρ1) ^ n * ρ1 ^ n *
      Real.exp (-(ρk ^ 2 * (2 / 9))) := by
    calc _ ≤ μ.real (tailAnnulus y R s k) * K := h1
      _ ≤ ρ1 ^ n * V * K := mul_le_mul_of_nonneg_right hvol hK0
      _ = _ := by rw [hK]; field_simp
  exact h2.trans (tail_term_bound n hCu hR k)

/-- **Dyadic tail estimate**: `∫_{M ∖ B_y(R √s)} H(z, y, s) dμ(z) ≤ 1/2` for `R = lyTailRadius n`. -/
theorem IsHeatKernel.setIntegral_compl_tail_le (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) (hH : IsHeatKernel n μ H) (y : M) {s : ℝ} (hs : 0 < s) :
    ∫ z in (eball y (ENNReal.ofReal (lyTailRadius n * √s)))ᶜ, H z y s ∂μ ≤ 1 / 2 := by
  set R := lyTailRadius n with hRdef
  have hR := three_le_lyTailRadius n
  rw [← hRdef] at hR
  have hR0 : 0 < R := by linarith
  have hCu := lyGaussUpperConst_pos n (ε := 1 / 2) (by norm_num)
  set Cu := lyGaussUpperConst n (1 / 2) with hCudef
  set A : ℝ := Cu * 72 ^ n * n ! with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  have hfi : IntegrableOn (fun z ↦ H z y s) (⋃ k, tailAnnulus y R s k) μ :=
    (hH.integrable y s hs).integrableOn
  have hm := measurableSet_tailAnnulus y R s
  have hd := pairwise_disjoint_tailAnnulus y hR0 hs
  have hcover := compl_eball_subset_iUnion_tailAnnulus y hR0 hs
  have h1 : ∫ z in (eball y (ENNReal.ofReal (R * √s)))ᶜ, H z y s ∂μ ≤
      ∫ z in ⋃ k, tailAnnulus y R s k, H z y s ∂μ :=
    setIntegral_mono_set hfi (Filter.Eventually.of_forall fun z ↦ (hH.pos z y s hs).le)
      hcover.eventuallyLE
  have hsum := hasSum_integral_iUnion hm hd hfi
  have hex : ∀ k : ℕ, Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hgeo : Summable (fun k : ℕ ↦ A * Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ))) := by
    simp_rw [hex]
    exact (summable_geometric_of_lt_one he0.le (by linarith)).mul_left _
  have hgeo_sum : ∑' k : ℕ, A * Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ)) ≤
      A * Real.exp (-(R ^ 2 / 9)) * 2 := by
    simp_rw [hex]
    rw [tsum_mul_left, tsum_geometric_of_lt_one he0.le (by linarith)]
    have hpos : 0 < A * Real.exp (-(R ^ 2 / 9)) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h3 : ∑' k, ∫ z in tailAnnulus y R s k, H z y s ∂μ ≤
      ∑' k : ℕ, A * Real.exp (-(R ^ 2 / 9)) * Real.exp (-(k : ℝ)) :=
    Summable.tsum_le_tsum (fun k ↦ hH.setIntegral_tailAnnulus_le hn hRic hμ y hR hs k)
      hsum.summable hgeo
  have hexpR : Real.exp (-(R ^ 2 / 9)) ≤ (lyTailC n)⁻¹ := by
    have hRsq : 9 * Real.log (lyTailC n) ≤ R ^ 2 := lyTailRadius_sq n
    have : (lyTailC n)⁻¹ = Real.exp (-Real.log (lyTailC n)) := by
      rw [Real.exp_neg, Real.exp_log (lyTailC_pos n)]
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  have hC : lyTailC n = 4 * A := by rw [lyTailC, hA]; ring
  rw [integral_iUnion hm hd hfi] at h1
  calc _ ≤ _ := h1
    _ ≤ _ := h3
    _ ≤ A * Real.exp (-(R ^ 2 / 9)) * 2 := hgeo_sum
    _ ≤ A * (lyTailC n)⁻¹ * 2 := by gcongr
    _ = 1 / 2 := by rw [hC]; field_simp; norm_num

/-- Mass of the ball: if `∫ H(z, y, s) dμ(z) = 1`, then `∫_{B_y(R √s)} H(z, y, s) dμ(z) ≥ 1/2`,
`R = lyTailRadius n`. -/
theorem IsHeatKernel.half_le_setIntegral_ball (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) (hH : IsHeatKernel n μ H)
    (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) (y : M) {s : ℝ} (hs : 0 < s) :
    1 / 2 ≤ ∫ z in eball y (ENNReal.ofReal (lyTailRadius n * √s)), H z y s ∂μ := by
  have h := integral_add_compl (isOpen_eball (x := y)
    (r := ENNReal.ofReal (lyTailRadius n * √s))).measurableSet (hH.integrable y s hs)
  rw [hmass y s hs] at h
  have := hH.setIntegral_compl_tail_le hn hRic hμ y hs
  linarith

end Tail

end RicciGeometry
