module

public import IntermediateCurvature.Conditional.Prop45

/-!
# CONDITIONAL: Theorem 1.2 (closed balls) from the named inputs (paper §5)

**CONDITIONAL**. `theorem_1_2_closedBall_of_inputs` proves the
conclusion `VolumeGrowthBound n m ν C` (closed balls, every universe `u`) for the explicit,
universe-free constants `ν = K.nu n m`, `C = K.bigC n m`, **assuming** the named inputs
`Inputs.{u} K` (`Conditional/Inputs.lean`: Lemma 4.1, Proposition 4.4 (critical package),
Corollary 3.2 (bounded splitting), Bishop–Gromov at comparable radii, absolute Bishop). It is
**not** the completed Theorem 1.2.

Constants (paper §5): `ε_{m+1} = ε_H(n,m)`, `ε_k = δ(n,m,k,ε_{k+1})`, `c_k = c(n,m,k,ε_{k+1})`
(`k = m, …, 0`; Proposition 4.5 constants `delta45`, `c45`),
`ν = min{1, √ε₀, …, √ε_{m+1}}`, `C = (∏_{k ≤ m} c_k)⁻¹ · C_B(n) · C_H(n,m)^{n-m}`.
-/

@[expose] public section

open Set Metric Bundle Manifold MeasureTheory
open scoped ENNReal Manifold ContDiff

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace InputConstants

variable (K : InputConstants)

/-- `epsRev n m j = ε_{m+1-j}`: `ε_{m+1} = ε_H(n,m)`, `ε_k = δ(n,m,k,ε_{k+1})`. -/
def epsRev (n m : ℕ) : ℕ → ℝ
  | 0 => K.εH n m
  | j + 1 => K.delta45 n (m - j) (epsRev n m j)

/-- `ε_k` of §5 (`0 ≤ k ≤ m + 1`). -/
def eps (n m k : ℕ) : ℝ := K.epsRev n m (m + 1 - k)

/-- `c_k = c(n,m,k,ε_{k+1})` of §5. -/
def cK (n m k : ℕ) : ℝ := K.c45 n k (K.eps n m (k + 1))

/-- `ν(n,m) = min{1, √ε₀, …, √ε_{m+1}}`. -/
def nu (n m : ℕ) : ℝ :=
  min 1 ((Finset.range (m + 2)).inf' ⟨0, by simp⟩ fun k => √(K.eps n m k))

/-- `∏_{k=0}^{m} c_k`. -/
def prodC (n m : ℕ) : ℝ := ∏ k ∈ Finset.range (m + 1), K.cK n m k

/-- `C(n,m) = (∏_{k ≤ m} c_k)⁻¹ · C_B(n) · C_H(n,m)^{n-m}`. -/
def bigC (n m : ℕ) : ℝ := (K.prodC n m)⁻¹ * K.CB n * K.CH n m ^ (n - m)

theorem eps_last (n m : ℕ) : K.eps n m (m + 1) = K.εH n m := by
  simp [eps, epsRev]

theorem eps_succ {n m k : ℕ} (hkm : k ≤ m) :
    K.eps n m k = K.delta45 n k (K.eps n m (k + 1)) := by
  unfold eps
  have h1 : m + 1 - k = (m - k) + 1 := by omega
  have h2 : m + 1 - (k + 1) = m - k := by omega
  have h3 : m - (m - k) = k := by omega
  rw [h1, h2, epsRev, h3]

theorem nu_le_one (n m : ℕ) : K.nu n m ≤ 1 := min_le_left _ _

theorem nu_le_sqrt_eps {n m k : ℕ} (hk : k ≤ m + 1) : K.nu n m ≤ √(K.eps n m k) :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))

end InputConstants

variable {K : InputConstants}

/-- The `ε_k` lie in `(0,1)` and the `c_k` are positive. -/
theorem eps_mem_of_inputs (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (h32 : Cor32Input.{u} K.εH K.CH)
    (hBG : BGCompareInput.{u} K.D) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    ∀ j ≤ m + 1, 0 < K.epsRev n m j ∧ K.epsRev n m j < 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨h1, h2, -⟩ := h32 n m hn hm
    exact ⟨h1, h2⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4, -⟩ := prop45_of_inputs.{u} h41 h44 hBG (k := m - j) hn hm (by omega) h1 h2
    rw [InputConstants.epsRev]
    exact ⟨h3, h4⟩

theorem eps_pos_lt_one (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (h32 : Cor32Input.{u} K.εH K.CH)
    (hBG : BGCompareInput.{u} K.D) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) {k : ℕ}
    (hk : k ≤ m + 1) : 0 < K.eps n m k ∧ K.eps n m k < 1 :=
  eps_mem_of_inputs h41 h44 h32 hBG hn hm _ (by omega)

theorem cK_pos (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (h32 : Cor32Input.{u} K.εH K.CH)
    (hBG : BGCompareInput.{u} K.D) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) {k : ℕ}
    (hk : k ≤ m) : 0 < K.cK n m k := by
  obtain ⟨h1, h2⟩ := eps_pos_lt_one h41 h44 h32 hBG hn hm (k := k + 1) (by omega)
  exact (prop45_of_inputs.{u} h41 h44 hBG hn hm hk h1 h2).2.2.1

theorem prodC_pos (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (h32 : Cor32Input.{u} K.εH K.CH)
    (hBG : BGCompareInput.{u} K.D) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) (k : ℕ)
    (hk : k ≤ m + 1) : 0 < ∏ i ∈ Finset.range k, K.cK n m i :=
  Finset.prod_pos fun i hi => cK_pos h41 h44 h32 hBG hn hm (by simp at hi; omega)

theorem nu_pos (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (h32 : Cor32Input.{u} K.εH K.CH)
    (hBG : BGCompareInput.{u} K.D) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < K.nu n m := by
  refine lt_min one_pos ((Finset.lt_inf'_iff _).2 fun k hk => Real.sqrt_pos.2 ?_)
  exact (eps_pos_lt_one h41 h44 h32 hBG hn hm (by simp at hk; omega)).1

/-- `δ s ≤ ν ≤ √ε` gives `Ric ≥ -δ² ≥ -ε s⁻²`. -/
theorem ricci_of_le_nu {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    {δ s ε : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) (hε : 0 ≤ ε)
    (hRic : RicciGE n M (-δ ^ 2)) (h : δ * s ≤ √ε) : RicciGE n M (-(ε / s ^ 2)) := by
  refine ricciGE_mono hRic (neg_le_neg ?_)
  rw [le_div_iff₀ (by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt hε] at h2
  nlinarith

section Induction

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [CompleteSpace M]

/-- CONDITIONAL. **The §5 induction**: for `0 ≤ k ≤ m + 1` there is a `(k, ε_k)`-split ball
`B_{r_k}(p_k)` with `0 < r_k ≤ R` and `Ex_m(p_k, r_k) ≥ (∏_{i<k} c_i) Ex_m(p, R)`. -/
theorem induction_of_inputs (h41 : Lemma41Input.{u} K.L K.δs)
    (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C) (h32 : Cor32Input.{u} K.εH K.CH)
    (hBG : BGCompareInput.{u} K.D) {m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciGE n M (-δ ^ 2)) (μ : Measure M) (hμ : IsRiemannianVolume n M μ) (p : M)
    {R : ℝ} (hR : 0 < R) (hδR : δ * R ≤ K.nu n m) :
    ∀ k ≤ m + 1, ∃ (q : M) (s : ℝ), 0 < s ∧ s ≤ R ∧ IsSplitBall k (K.eps n m k) s q ∧
      ENNReal.ofReal (∏ i ∈ Finset.range k, K.cK n m i) * volRatio μ m p R ≤
        volRatio μ m q s := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := (eps_pos_lt_one h41 h44 h32 hBG hn hm (k := 0) (by omega)).1
    refine ⟨p, R, hR, le_rfl, isSplitBall_zero (I := 𝓘(ℝ, 𝔼 n)) h0 hR p, ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨q, s, hs, hsR, hsplit, hvol⟩ := ih (by omega)
    obtain ⟨hε0, hε1⟩ := eps_pos_lt_one h41 h44 h32 hBG hn hm (k := k + 1) hk
    obtain ⟨-, -, -, h45⟩ := prop45_of_inputs.{u} h41 h44 hBG hn hm (k := k) (by omega) hε0 hε1
    have hes := K.eps_succ (n := n) (m := m) (k := k) (by omega)
    rw [hes] at hsplit
    have hRic' : RicciGE n M (-(K.delta45 n k (K.eps n m (k + 1)) / s ^ 2)) := by
      rw [← hes]
      refine ricci_of_le_nu hδ hs (eps_pos_lt_one h41 h44 h32 hBG hn hm (by omega)).1.le hRic ?_
      calc δ * s ≤ δ * R := mul_le_mul_of_nonneg_left hsR hδ
        _ ≤ K.nu n m := hδR
        _ ≤ √(K.eps n m k) := K.nu_le_sqrt_eps (by omega)
    obtain ⟨q', s', hs', hs's, hsplit', hvol'⟩ := h45 M μ hμ q s hs hRic' hsplit
    refine ⟨q', s', hs', hs's.trans hsR, hsplit', ?_⟩
    have hP := prodC_pos h41 h44 h32 hBG hn hm k (by omega)
    rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range k, K.cK n m i), ENNReal.ofReal_mul
      (cK_pos h41 h44 h32 hBG hn hm (k := k) (by omega)).le, mul_assoc]
    exact (mul_le_mul_right hvol _).trans hvol'

end Induction

/-- CONDITIONAL. **Theorem 1.2 (closed balls) from the named inputs**: for `n ≥ 2`,
`0 ≤ m ≤ n - 2`, the explicit universe-free constants `ν = K.nu n m > 0`, `C = K.bigC n m > 0`
satisfy the conclusion `VolumeGrowthBound n m ν C` in universe `u`, **provided** the named
inputs `Inputs.{u} K` hold. Not the completed theorem. -/
theorem theorem_1_2_closedBall_of_inputs (K : InputConstants) (hK : Inputs.{u} K) {n m : ℕ}
    (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < K.nu n m ∧ 0 < K.bigC n m ∧ VolumeGrowthBound.{u} n m (K.nu n m) (K.bigC n m) := by
  obtain ⟨h41, h44, h32, hBG, hB⟩ := hK
  have hν := nu_pos h41 h44 h32 hBG hn hm
  have hP : 0 < K.prodC n m := prodC_pos h41 h44 h32 hBG hn hm (m + 1) le_rfl
  obtain ⟨hεH, -, hCH, h32M⟩ := h32 n m hn hm
  obtain ⟨hCB, hBM⟩ := hB n hn
  have hC : 0 < K.bigC n m :=
    mul_pos (mul_pos (inv_pos.2 hP) hCB) (pow_pos hCH _)
  refine ⟨hν, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ hconn hcomp δ σ hδ hσ hRic hCm μ hμ p R hR hδR
  obtain ⟨q, s, hs, hsR, hsplit, hvol⟩ :=
    induction_of_inputs h41 h44 h32 hBG hn hm hδ hRic μ hμ p hR hδR (m + 1) le_rfl
  rw [K.eps_last] at hsplit
  have hδs : δ * s ≤ K.nu n m := (mul_le_mul_of_nonneg_left hsR hδ).trans hδR
  -- Corollary 3.2: `s ≤ C_H σ⁻¹`
  have hsσ : s ≤ K.CH n m * σ⁻¹ := by
    refine h32M M q s σ hs hσ (ricci_of_le_nu hδ hs hεH.le hRic ?_) hCm hsplit
    have := K.nu_le_sqrt_eps (n := n) (m := m) (k := m + 1) le_rfl
    rw [K.eps_last] at this
    exact hδs.trans this
  -- Bishop: `Vol B̄_s(q) ≤ C_B sⁿ`
  have hbish := hBM M μ hμ δ hδ hRic q s hs (hδs.trans (K.nu_le_one n m))
  have hmn : m ≤ n := by omega
  have hEx : volRatio μ m q s ≤
      ENNReal.ofReal (K.CB n * K.CH n m ^ (n - m) * σ⁻¹ ^ (n - m)) := by
    unfold volRatio
    calc μ (Metric.closedEBall q (ENNReal.ofReal s)) * ENNReal.ofReal ((s ^ m)⁻¹)
        ≤ ENNReal.ofReal (K.CB n * s ^ n) * ENNReal.ofReal ((s ^ m)⁻¹) := by gcongr
      _ = ENNReal.ofReal (K.CB n * s ^ (n - m)) := by
          rw [← ENNReal.ofReal_mul (mul_pos hCB (pow_pos hs n)).le, mul_assoc,
            ← pow_sub₀ _ hs.ne' hmn]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsσ _) hCB.le
  have h1 : volRatio μ m p R ≤ ENNReal.ofReal ((K.prodC n m)⁻¹ *
      (K.CB n * K.CH n m ^ (n - m) * σ⁻¹ ^ (n - m))) * 1 :=
    le_ofReal_mul_of_ofReal_mul_le hP (by rw [one_mul]; exact hvol.trans hEx)
  have hsplitμ : μ (Metric.closedEBall p (ENNReal.ofReal R)) =
      volRatio μ m p R * ENNReal.ofReal (R ^ m) := by
    unfold volRatio
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one, mul_one]
  rw [mul_one] at h1
  rw [hsplitμ]
  calc volRatio μ m p R * ENNReal.ofReal (R ^ m)
      ≤ ENNReal.ofReal ((K.prodC n m)⁻¹ * (K.CB n * K.CH n m ^ (n - m) * σ⁻¹ ^ (n - m))) *
          ENNReal.ofReal (R ^ m) := by gcongr
    _ = ENNReal.ofReal (K.bigC n m * σ⁻¹ ^ (n - m) * R ^ m) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hP.le) (mul_nonneg
          (mul_nonneg hCB.le (pow_pos hCH _).le) (pow_pos (inv_pos.2 hσ) _).le))]
        unfold InputConstants.bigC
        ring_nf

/-- CONDITIONAL. Existential form (the shape of `theorem_1_2_closedBall`), assuming
the named inputs for some universe-free constants `K`. -/
theorem theorem_1_2_closedBall_exists_of_inputs (K : InputConstants) (hK : Inputs.{u} K) :
    ∀ n m : ℕ, 2 ≤ n → m ≤ n - 2 →
      ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ VolumeGrowthBound.{u} n m ν C := fun _ _ hn hm =>
  let h := theorem_1_2_closedBall_of_inputs K hK hn hm
  ⟨_, _, h.1, h.2.1, h.2.2⟩

end IntermediateCurvature.Conditional
