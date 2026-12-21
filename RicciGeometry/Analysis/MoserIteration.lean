module

public import RicciGeometry.Analysis.MoserCaccioppoli
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Moser iteration: `L²`–`L^∞` bound for positive subsolutions

Setting: `M` modelled on `𝔼 n`, `n ≥ 1`, complete and connected, Riemannian volume `μ`,
`Ric ≥ (n − 1)k`, `k ≤ 0`, a ball `B = B_r(p)` with `k r² ≥ −1`, and `F : M → ℝ` of class `C²`,
positive, with `ΔF ≥ −λF` on `B_σ(p)` (`λ ≥ 0`, `λ r² ≤ 1`).

* `le_moser_sup` (lecture notes, proof of Theorem 15.14, Step 4, inequality (16), with
  `θ = 2`): for `0 ≤ ρ < σ < r` and `y ∈ B_ρ(p)`,
  `F(y) ≤ moserB n (r/(σ − ρ))^ν (|B|⁻¹ ∫_{B_σ(p)} F²)^{1/2}`, `ν = sobNu n`.

Iteration with exponents `β_j = 2 q^j` (`q = sobExp n`) and radii `ρ_j = ρ + (σ − ρ) 2^{−j}`;
the pointwise bound follows from the uniform bound on `(|B|⁻¹ ∫_{B_{ρ_j}} F^{β_j})^{1/β_j}` and the
continuity of `F` at `y`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `∑ i q^{−i} i`. -/
def moserSum (n : ℕ) : ℝ := ∑' i : ℕ, (i : ℝ) ^ 1 * (sobExp n)⁻¹ ^ i

/-- The constant of the `L²`–`L^∞` bound. -/
def moserB (n : ℕ) : ℝ :=
  (8 * moserA n) ^ (sobNu n / 2) * (4 * sobExp n) ^ (moserSum n / 2)

theorem inv_sobExp_lt_one (n : ℕ) : (sobExp n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_sobExp n)

theorem one_sub_inv_sobExp (n : ℕ) : (1 - (sobExp n)⁻¹)⁻¹ = sobNu n := by
  have h := two_le_sobNu n
  unfold sobExp
  have : sobNu n - 1 ≠ 0 := by linarith
  have : sobNu n ≠ 0 := by linarith
  field_simp
  ring

theorem sum_one_div_le (n : ℕ) (j : ℕ) :
    ∑ i ∈ range j, 1 / (2 * sobExp n ^ i) ≤ sobNu n / 2 := by
  have hq0 : 0 < sobExp n := sobExp_pos n
  have h0 : 0 ≤ (sobExp n)⁻¹ := inv_nonneg.2 hq0.le
  have e : ∀ i, 1 / (2 * sobExp n ^ i) = 1 / 2 * (sobExp n)⁻¹ ^ i := fun i ↦ by
    rw [inv_pow]; field_simp
  rw [sum_congr rfl fun i _ ↦ e i, ← mul_sum]
  have hs := (summable_geometric_of_lt_one h0 (inv_sobExp_lt_one n)).sum_le_tsum (range j)
    (fun i _ ↦ pow_nonneg h0 i)
  rw [tsum_geometric_of_lt_one h0 (inv_sobExp_lt_one n), one_sub_inv_sobExp] at hs
  linarith

theorem sum_nat_div_le (n : ℕ) (j : ℕ) :
    ∑ i ∈ range j, (i : ℝ) / (2 * sobExp n ^ i) ≤ moserSum n / 2 := by
  have hq0 : 0 < sobExp n := sobExp_pos n
  have h0 : 0 ≤ (sobExp n)⁻¹ := inv_nonneg.2 hq0.le
  have e : ∀ i : ℕ, (i : ℝ) / (2 * sobExp n ^ i) = 1 / 2 * ((i : ℝ) ^ 1 * (sobExp n)⁻¹ ^ i) :=
    fun i ↦ by rw [inv_pow, pow_one]; field_simp
  rw [sum_congr rfl fun i _ ↦ e i, ← mul_sum]
  have hsum : Summable fun i : ℕ ↦ (i : ℝ) ^ 1 * (sobExp n)⁻¹ ^ i :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact inv_sobExp_lt_one n)
  have hs := hsum.sum_le_tsum (range j) (fun i _ ↦ by positivity)
  unfold moserSum
  linarith

theorem moserB_nonneg (n : ℕ) : 0 ≤ moserB n := by
  unfold moserB
  have := one_le_moserA n
  have := sobExp_pos n
  positivity

section Iteration

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Moser iteration** (`L²`–`L^∞`): see the module docstring. -/
theorem le_moser_sup (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F) (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamr : lam * r ^ 2 ≤ 1)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσr : σ < r)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal σ), -(lam * F y) ≤ rlap (𝔼 n) F y) {y : M}
    (hy : y ∈ eball p (ENNReal.ofReal ρ)) :
    F y ≤ moserB n * (r / (σ - ρ)) ^ sobNu n *
      ((∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) /
        μ.real (eball p (ENNReal.ofReal r))) ^ (1 / 2 : ℝ) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set q := sobExp n with hq
  set ν := sobNu n with hν
  set A := moserA n with hA
  have hq1 : 1 < q := one_lt_sobExp n
  have hq0 : 0 < q := by linarith
  have hA1 : 1 ≤ A := one_le_moserA n
  set V := μ.real (eball p (ENNReal.ofReal r)) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_eball_pos hμ p hr).ne'
    (measure_eball_lt_top_of_connected hμ p r)
  have hσρ : 0 < σ - ρ := by linarith
  set T := (r / (σ - ρ)) ^ 2 with hT
  have hT1 : 1 ≤ T := by
    rw [hT]; exact one_le_pow₀ ((one_le_div hσρ).2 (by linarith))
  -- exponents and radii
  set β : ℕ → ℝ := fun j ↦ 2 * q ^ j with hβ
  have hβ2 : ∀ j, 2 ≤ β j := fun j ↦ by
    have := one_le_pow₀ (n := j) hq1.le; simp only [hβ]; linarith
  have hβ0 : ∀ j, 0 < β j := fun j ↦ by linarith [hβ2 j]
  set ρs : ℕ → ℝ := fun j ↦ ρ + (σ - ρ) / 2 ^ j with hρs
  have hρs0 : ρs 0 = σ := by simp [hρs]
  have hρsρ : ∀ j, ρ < ρs j := fun j ↦ by
    simp only [hρs]
    have : 0 < (σ - ρ) / 2 ^ j := div_pos hσρ (by positivity)
    linarith
  have hρsσ : ∀ j, ρs j ≤ σ := fun j ↦ by
    simp only [hρs]
    have : (σ - ρ) / 2 ^ j ≤ σ - ρ := div_le_self hσρ.le (one_le_pow₀ (by norm_num))
    linarith
  have hgap : ∀ j, ρs j - ρs (j + 1) = (σ - ρ) / 2 ^ (j + 1) := fun j ↦ by
    simp only [hρs]; rw [pow_succ]; field_simp; ring
  set X : ℕ → ℝ := fun j ↦ (∫ x in eball p (ENNReal.ofReal (ρs j)), F x ^ β j ∂μ) / V with hX
  have hX0 : ∀ j, 0 ≤ X j := fun j ↦ div_nonneg (setIntegral_nonneg measurableSet_eball
    fun x _ ↦ Real.rpow_nonneg (hFpos x).le _) hV0.le
  set Ψ : ℕ → ℝ := fun j ↦ X j ^ (1 / β j) with hΨ
  -- one step
  have hstep : ∀ j, Ψ (j + 1) ≤ (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) * Ψ j := by
    intro j
    have h := moser_step hn hk hRic hμ hr hkr hF hFpos hlam hlamr
      (le_trans hρ (hρsρ (j + 1)).le)
      (by linarith [hgap j, (div_pos hσρ (by positivity) : 0 < (σ - ρ) / 2 ^ (j + 1))])
      (lt_of_le_of_lt (hρsσ j) hσr)
      (fun z hz ↦ hsub z (eball_subset_eball (ENNReal.ofReal_le_ofReal (hρsσ j)) hz)) (hβ2 j)
    have e1 : q * β j = β (j + 1) := by simp only [hβ]; ring
    rw [e1] at h
    have e2 : (r / (ρs j - ρs (j + 1))) ^ 2 = 4 ^ (j + 1) * T := by
      have e4 : (4 : ℝ) ^ (j + 1) = (2 ^ (j + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hgap j, hT, div_div_eq_mul_div, e4, div_pow, div_pow, mul_pow]
      ring
    rw [e2] at h
    -- `h : X (j+1) ^ (1/q) ≤ A β_j 4^{j+1} T X j`
    have hc : A * β j * (4 ^ (j + 1) * T) = 8 * A * T * (4 * q) ^ j := by
      simp only [hβ]; rw [mul_pow, pow_succ]; ring
    rw [hc] at h
    have hc0 : 0 ≤ 8 * A * T := by nlinarith
    have hq4 : 0 ≤ (4 * q) ^ j := pow_nonneg (by linarith) _
    have hβj := hβ0 j
    calc Ψ (j + 1) = (X (j + 1) ^ (1 / q)) ^ (1 / β j) := by
          simp only [hΨ]
          rw [← Real.rpow_mul (hX0 _), ← e1]; congr 1; field_simp
      _ ≤ (8 * A * T * (4 * q) ^ j * X j) ^ (1 / β j) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hX0 _) _) h (one_div_nonneg.2 hβj.le)
      _ = (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) * Ψ j := by
          rw [Real.mul_rpow (mul_nonneg hc0 hq4) (hX0 j), Real.mul_rpow hc0 hq4,
            ← Real.rpow_natCast (4 * q) j, ← Real.rpow_mul (by linarith), mul_one_div]
  -- the uniform bound
  have hbase1 : 1 ≤ 8 * A * T := by nlinarith
  have hbase2 : 1 ≤ 4 * q := by linarith
  have hunif : ∀ j, Ψ j ≤ (8 * A * T) ^ (∑ i ∈ range j, 1 / β i) *
      (4 * q) ^ (∑ i ∈ range j, (i : ℝ) / β i) * Ψ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hΨ0 : 0 ≤ Ψ j := Real.rpow_nonneg (hX0 j) _
      refine (hstep j).trans ?_
      rw [sum_range_succ, sum_range_succ, Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
      have h1 : 0 ≤ (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      calc (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) * Ψ j
          ≤ (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) *
            ((8 * A * T) ^ (∑ i ∈ range j, 1 / β i) *
              (4 * q) ^ (∑ i ∈ range j, (i : ℝ) / β i) * Ψ 0) :=
            mul_le_mul_of_nonneg_left ih h1
        _ = _ := by ring
  set Bd := moserB n * (r / (σ - ρ)) ^ ν * X 0 ^ (1 / 2 : ℝ) with hBd
  have hΨ00 : 0 ≤ Ψ 0 := Real.rpow_nonneg (hX0 0) _
  have hbound : ∀ j, Ψ j ≤ Bd := by
    intro j
    refine (hunif j).trans ?_
    have hs1 : ∑ i ∈ range j, 1 / β i ≤ ν / 2 := sum_one_div_le n j
    have hs2 : ∑ i ∈ range j, (i : ℝ) / β i ≤ moserSum n / 2 := sum_nat_div_le n j
    have h1 := Real.rpow_le_rpow_of_exponent_le hbase1 hs1
    have h2 := Real.rpow_le_rpow_of_exponent_le hbase2 hs2
    have hΨ0e : Ψ 0 = X 0 ^ (1 / 2 : ℝ) := by simp [hΨ, hβ]
    have hTe : (8 * A * T) ^ (ν / 2) = (8 * A) ^ (ν / 2) * (r / (σ - ρ)) ^ ν := by
      rw [Real.mul_rpow (by linarith) (by linarith), hT, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg hr.le hσρ.le),
        show ((2 : ℕ) : ℝ) * (ν / 2) = ν by push_cast; ring]
    calc (8 * A * T) ^ (∑ i ∈ range j, 1 / β i) * (4 * q) ^ (∑ i ∈ range j, (i : ℝ) / β i) *
          Ψ 0 ≤ (8 * A * T) ^ (ν / 2) * (4 * q) ^ (moserSum n / 2) * Ψ 0 := by
          have := mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith) _)
          exact mul_le_mul_of_nonneg_right this hΨ00
      _ = Bd := by rw [hTe, hΨ0e, hBd, moserB]; ring
  have hX0e : X 0 = (∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V := by
    simp only [hX, hρs0, hβ, pow_zero, mul_one]
  -- the pointwise bound at `y`
  by_contra hcon'
  push Not at hcon'
  have hcon : Bd < F y := by rw [hBd, hX0e]; exact hcon'
  have hBd0 : 0 ≤ Bd := le_trans hΨ00 (hbound 0)
  set v := (Bd + F y) / 2 with hv
  have hBv : Bd < v := by rw [hv]; linarith
  have hvF : v < F y := by rw [hv]; linarith
  have hv0 : 0 < v := lt_of_le_of_lt hBd0 hBv
  have hnhds : {z | v < F z} ∩ eball p (ENNReal.ofReal ρ) ∈ 𝓝 y :=
    inter_mem ((isOpen_lt continuous_const hF.continuous).mem_nhds hvF)
      (isOpen_eball.mem_nhds hy)
  obtain ⟨ε, hε, hεsub⟩ := EMetric.mem_nhds_iff.1 hnhds
  obtain ⟨δ, hδ0, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.1 hδpos
  have hsubδ : eball y (ENNReal.ofReal δ) ⊆ {z | v < F z} ∩ eball p (ENNReal.ofReal ρ) :=
    (eball_subset_eball hδε.le).trans hεsub
  set c := μ.real (eball y (ENNReal.ofReal δ)) / V with hc
  have hc0 : 0 < c := div_pos (ENNReal.toReal_pos (measure_eball_pos hμ y hδ).ne'
    (measure_eball_lt_top_of_connected hμ y δ)) hV0
  -- lower bound for every `j`
  have hlow : ∀ j, c ^ (1 / β j) * v ≤ Ψ j := by
    intro j
    have hball : eball y (ENNReal.ofReal δ) ⊆ eball p (ENNReal.ofReal (ρs j)) := fun z hz ↦
      eball_subset_eball (ENNReal.ofReal_le_ofReal (hρsρ j).le) (hsubδ hz).2
    have h1 : c * v ^ β j ≤ X j := by
      rw [hc, hX, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hV0.le
      calc μ.real (eball y (ENNReal.ofReal δ)) * v ^ β j
          = ∫ x in eball y (ENNReal.ofReal δ), v ^ β j ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in eball y (ENNReal.ofReal δ), F x ^ β j ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (measure_eball_lt_top_of_connected
              hμ y δ)) (integrableOn_eball_of_continuous hμ
              ((contMDiff_rpow_of_pos hF hFpos _).continuous) y δ) measurableSet_eball
              fun x hx ↦ Real.rpow_le_rpow hv0.le (hsubδ hx).1.le (hβ0 j).le
        _ ≤ ∫ x in eball p (ENNReal.ofReal (ρs j)), F x ^ β j ∂μ :=
            setIntegral_mono_set (integrableOn_eball_of_continuous hμ
              ((contMDiff_rpow_of_pos hF hFpos _).continuous) p _)
              (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hFpos x).le _)
              (Eventually.of_forall hball)
    have h2 := Real.rpow_le_rpow (mul_nonneg hc0.le (Real.rpow_nonneg hv0.le _)) h1
      (one_div_nonneg.2 (hβ0 j).le)
    rwa [Real.mul_rpow hc0.le (Real.rpow_nonneg hv0.le _), ← Real.rpow_mul hv0.le,
      mul_one_div_cancel (hβ0 j).ne', Real.rpow_one] at h2
  -- `c^{1/β_j} → 1`
  have htend : Tendsto (fun j ↦ c ^ (1 / β j)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j ↦ 1 / β j) atTop (𝓝 0) := by
      have : Tendsto β atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq1).const_mul_atTop (by norm_num)
      have h3 := tendsto_inv_atTop_zero.comp this
      simp only [Function.comp_def] at h3
      simpa only [one_div] using h3
    have h2 := ((Real.continuousAt_const_rpow hc0.ne').tendsto).comp h1
    rwa [Real.rpow_zero] at h2
  have hlt : Bd / v < 1 := (div_lt_one hv0).2 hBv
  obtain ⟨j, hj⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
  have := (hlow j).trans (hbound j)
  have : c ^ (1 / β j) ≤ Bd / v := by rw [le_div_iff₀ hv0]; exact this
  linarith

end Iteration

end RicciGeometry
