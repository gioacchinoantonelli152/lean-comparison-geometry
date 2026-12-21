module

public import IntermediateCurvature.Splitting.Prop22Repl
public import IntermediateCurvature.Splitting.Doubling
public import IntermediateCurvature.Analysis.Prop31

/-!
# Prop 2.2, step S6 (part 2): the splitting map of a split frame (split-and-prop44 §4.0, P0a)

**`exists_splitting_map_of_splitFrame`**: from an `IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂` with
`ε, Ψ ≤ coreEps n k η`, `L ≥ coreL n k η` and `Ric ≥ -ε/r²`, the harmonic replacements
`u^a` of the coordinate half differences `b_a = halfDiffFn (q₁ a) (q₂ a) x` are smooth and harmonic on
`B_{4r}(x)`, satisfy `‖∇u^a‖ ≤ CP22 n` on `B_{2r}`, the integral bound (5) `SplittingBound μ u x r η`,
and the sup estimate `|u^a - b_a| ≤ η r` on `B_{2r}`.

Bookkeeping (`λ = coreLam n k η ≤ 1`, `μ_s = μ(B_{sr}(x))`, `C = CP22 n`):
* per coordinate (`exists_good_repl`): `∫_{B_{8r}} |‖∇u^a‖² - 1| ≤ 569 λ μ₃₂`, sup error
  `(2 + 2 supQ n) λ² r`;
* off-diagonal (`setIntegral_abs_inner_le_of_good`): `∫_{B_{8r}} |⟪∇u^a, ∇u^b⟫| ≤ (1154 + 8C) λ μ₃₂`;
* Hessian (S4): `r² ∫_{B_{2r}} |Hess u^a|² ≤ (72 |gcConst n| + C²) λ μ₃₂`;
* `defectSq G ≤ (C² + 1) Σ_{a,b} |G_{ab} - δ_{ab}|` on `B_{8r}`;
* doubling: `μ₃₂ ≤ coreD n · μ₂`, `coreD n = bgDoublingConst n · 16ⁿ`.
Total: `∫_{B_{2r}} splitExcess ≤ coreK n k · coreD n · λ · μ₂ ≤ η μ₂`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Constants (explicit up to the universe-free choice `cyB`; no universe parameter) -/

/-- The volume ratio constant `μ(B_{32r}) ≤ coreD n · μ(B_{2r})`. -/
def coreD (n : ℕ) : ℝ := bgDoublingConst n * 16 ^ n

/-- The constant of the final bound `∫_{B_{2r}} splitExcess ≤ coreK n k · λ · μ(B_{32r})`. -/
def coreK (n k : ℕ) : ℝ :=
  (CP22 n ^ 2 + 1) * ((1723 + 8 * CP22 n) * k ^ 2) + k * (72 * |gcConst n| + CP22 n ^ 2)

/-- The small parameter `λ(n,k,η)`. -/
def coreLam (n k : ℕ) (η : ℝ) : ℝ :=
  min 1 (min (η / ((coreK n k + 1) * coreD n)) (η / (2 + 2 * supQ n)))

/-- The admissible size of `ε` and `Ψ` in `exists_splitting_map_of_splitFrame`. -/
def coreEps (n k : ℕ) (η : ℝ) : ℝ := min (coreLam n k η ^ 4 / (n + 1)) (gcKappa n / 4)

/-- The admissible far-point scale `L` in `exists_splitting_map_of_splitFrame`. -/
def coreL (n k : ℕ) (η : ℝ) : ℝ := 128 + 4 * n / coreLam n k η ^ 2

lemma coreD_pos (n : ℕ) : 0 < coreD n := mul_pos (bgDoublingConst_pos n) (by positivity)

lemma coreK_nonneg (n k : ℕ) : 0 ≤ coreK n k := by
  have := CP22_pos n
  unfold coreK; positivity

lemma coreLam_pos {n k : ℕ} {η : ℝ} (hη : 0 < η) : 0 < coreLam n k η := by
  have := coreD_pos n
  have := coreK_nonneg n k
  have := supQ_nonneg n
  unfold coreLam
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

lemma coreLam_le_one (n k : ℕ) (η : ℝ) : coreLam n k η ≤ 1 := min_le_left _ _

lemma coreEps_pos {n k : ℕ} {η : ℝ} (hη : 0 < η) : 0 < coreEps n k η := by
  have := coreLam_pos (n := n) (k := k) hη
  have := gcKappa_pos n
  unfold coreEps
  exact lt_min (by positivity) (by positivity)

lemma coreEps_le_one (n k : ℕ) (η : ℝ) : coreEps n k η ≤ 1 := by
  have h : gcKappa n / 4 ≤ 1 := by
    unfold gcKappa
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact (min_le_right _ _).trans h

lemma le_coreL (n k : ℕ) (η : ℝ) : 128 ≤ coreL n k η := by
  unfold coreL; have : 0 ≤ 4 * (n : ℝ) / coreLam n k η ^ 2 := by positivity
  linarith

lemma coreL_pos (n k : ℕ) (η : ℝ) : 0 < coreL n k η := by
  have := le_coreL n k η; linarith

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### Helpers -/

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `|Hess u|²` is continuous on an open set where `u` is smooth. -/
theorem continuousOn_hsNormSq_rhess {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U) :
    ContinuousOn (fun y ↦ hsNormSq (rhess (𝔼 n) u y)) U := by
  intro y hy
  obtain ⟨w, hw, -, -, hwe⟩ := exists_global_eq_near (K := {y}) hU isCompact_singleton
    (singleton_subset_iff.2 hy) hu
  have heq : (fun z ↦ hsNormSq (rhess (𝔼 n) w z)) =ᶠ[𝓝 y]
      fun z ↦ hsNormSq (rhess (𝔼 n) u z) := by
    filter_upwards [(hwe y rfl).eventuallyEq_nhds] with z hz
    rw [← rhess_congr (E := 𝔼 n) (hw.contMDiffAt.of_le (by simp)) hz.symm]
  exact ((continuous_hsNormSq_rhess (E := 𝔼 n) (hw.of_le (by simp))).continuousAt.congr
    heq).continuousWithinAt

/-- Integrability on `B_ρ(x)` of a function continuous on `B_{16r}(x)`, `ρ < 16 r`. -/
theorem integrableOn_eball_of_continuousOn (hμ : IsRiemannianVolume n M μ)
    {x : M} {r ρ : ℝ} (hρ : ρ < 16 * r) {f : M → ℝ}
    (hf : ContinuousOn f (eball x (ENNReal.ofReal (16 * r)))) :
    IntegrableOn f (eball x (ENNReal.ofReal ρ)) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hKc : IsCompact (closedEBall x (ENNReal.ofReal ρ)) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x ENNReal.ofReal_ne_top
  rcases le_or_gt ρ 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0, eball_zero]
    exact integrableOn_empty
  have hKU : closedEBall x (ENNReal.ofReal ρ) ⊆ eball x (ENNReal.ofReal (16 * r)) :=
    fun y hy ↦ by
      rw [mem_closedEBall_ofReal_iff h0.le] at hy
      rw [mem_eball_ofReal_iff]; linarith
  exact ((hf.mono hKU).integrableOn_compact hKc).mono_set eball_subset_closedEBall

/-- `t² ≤ K |t|` when `|t| ≤ K`. -/
lemma sq_le_mul_abs {t K : ℝ} (h : |t| ≤ K) : t ^ 2 ≤ K * |t| := by
  nlinarith [abs_nonneg t, sq_abs t]

/-- The sup-estimate bookkeeping: `(2 + 2q) λ² r ≤ η r` when `λ ≤ min 1 (η / (2 + 2q))`. -/
lemma sup_aux {q l η r : ℝ} (hq : 0 ≤ q) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hr : 0 ≤ r)
    (hl : l ≤ η / (2 + 2 * q)) : (2 + 2 * q) * l ^ 2 * r ≤ η * r := by
  have hp : 0 < 2 + 2 * q := by linarith
  rw [le_div_iff₀ hp] at hl
  have h1 : l ^ 2 ≤ l := by nlinarith
  have h2 : (2 + 2 * q) * l ^ 2 ≤ η := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 hr

/-! ### The splitting map of a split frame -/

/-- **Prop 2.2 from a split frame** (P0a): see the module docstring. -/
theorem exists_splitting_map_of_splitFrame (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {k : ℕ} (_hk : 1 ≤ k) (_hkn : k ≤ n) {η : ℝ} (hη : 0 < η) {ε Ψ L r : ℝ} (hr : 0 < r)
    (hε0 : 0 ≤ ε) (hε : ε ≤ coreEps n k η) (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ coreEps n k η)
    (hL : coreL n k η ≤ L) (hRic : RicciGE n M (-(ε / r ^ 2))) {x : M} {q₁ q₂ : Fin k → M}
    {p₁ p₂ : Fin k → Fin k → M} (hF : IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂) :
    ∃ u : Fin k → M → ℝ,
      (∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball x (ENNReal.ofReal (4 * r)))) ∧
      (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) (u a) y = 0) ∧
      (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ CP22 n) ∧
      SplittingBound (n := n) μ u x r η ∧
      ∀ a, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)),
        |u a y - halfDiffFn (q₁ a) (q₂ a) x y| ≤ η * r := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  -- the parameter `λ` and its consequences
  set lam := coreLam n k η with hlam
  have hlam0 : 0 < lam := coreLam_pos hη
  have hlam1 : lam ≤ 1 := coreLam_le_one n k η
  have hlamK : lam ≤ η / ((coreK n k + 1) * coreD n) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlamS : lam ≤ η / (2 + 2 * supQ n) := (min_le_right _ _).trans (min_le_right _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεl : ε ≤ lam ^ 4 / (n + 1) := hε.trans (min_le_left _ _)
  have hεκ : 4 * ε ≤ gcKappa n := by have := hε.trans (min_le_right _ _); linarith
  have hl2 : lam ^ 2 ≤ lam := by nlinarith
  have hl4 : lam ^ 4 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam, pow_le_one₀ hlam0.le hlam1 (n := 2)]
  have hεl4 : ε * ((n : ℝ) + 1) ≤ lam ^ 4 := by rwa [le_div_iff₀ (by positivity)] at hεl
  have hεlam : ε ≤ lam := by nlinarith
  have hΨl : Ψ ≤ lam ^ 2 := by
    have h1 : Ψ * ((n : ℝ) + 1) ≤ lam ^ 4 := by
      rw [← le_div_iff₀ (by positivity)]; exact hΨ.trans (min_le_left _ _)
    nlinarith
  have hL128 : 128 ≤ L := (le_coreL n k η).trans hL
  have hτ : splitTau n ε L ≤ 2 * lam ^ 2 := by
    unfold splitTau
    have t1 : 4 * ((n : ℝ) - 1) / L ≤ lam ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : 4 * (n : ℝ) / lam ^ 2 ≤ L := by
        have := hL; unfold coreL at this; linarith
      have h5 : 4 * (n : ℝ) ≤ lam ^ 2 * L := by
        rw [div_le_iff₀ (by positivity)] at h4; linarith
      linarith
    have t2 : √(((n : ℝ) - 1) * ε) ≤ lam ^ 2 := by
      rw [show lam ^ 2 = √((lam ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  -- the replacements
  have hfar : ∀ a, 16 * r < distFn x (q₁ a) := fun a ↦ by
    have := (hF.far_q a).1
    change L * r / 2 ≤ distFn x (q₁ a) at this
    nlinarith
  choose β u hR hβ hgrad hT hsup using fun a : Fin k ↦
    exists_good_repl (μ := μ) hn hμ hr hlam0 hlam1 hε0 hεκ hΨ0 hΨl hL128 hτ hRic
      (hF.far_q a).1 (hF.far_q a).2 (hF.excess_q a)
  choose β' u' hR' hβ' hgrad' hT' _hs' using fun (a b : Fin k) (hab : a < b) ↦
    exists_good_repl (μ := μ) hn hμ hr hlam0 hlam1 hε0 hεκ hΨ0 hΨl hL128 hτ hRic
      (hF.far_p a b hab).1 (hF.far_p a b hab).2 (hF.excess_p a b hab)
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set B8 := eball x (ENNReal.ofReal (8 * r)) with hB8
  set B2 := eball x (ENNReal.ofReal (2 * r)) with hB2
  set μ32 := (μ (eball x (ENNReal.ofReal (32 * r)))).toReal with hμ32
  set μ2 := (μ B2).toReal with hμ2
  have hμ32n : 0 ≤ μ32 := ENNReal.toReal_nonneg
  have hB2B8 : B2 ⊆ B8 := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hB8U : B8 ⊆ U := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hB4U : eball x (ENNReal.ofReal (4 * r)) ⊆ U :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  set C := CP22 n with hC
  have hC0 : 0 < C := CP22_pos n
  -- the Gram entries
  set G : Fin k → Fin k → M → ℝ := fun a b y ↦
    |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫ - if a = b then 1 else 0| with hG
  have hGc : ∀ a b, ContinuousOn (G a b) U := fun a b ↦
    ((continuousOn_inner_rgrad isOpen_eball (hR a).smooth (hR b).smooth).sub
      continuousOn_const).abs
  have hGi : ∀ a b, IntegrableOn (G a b) B8 μ := fun a b ↦
    integrableOn_eball_of_continuousOn hμ (by linarith) (hGc a b)
  have hGb : ∀ a b, ∫ y in B8, G a b y ∂μ ≤ (1723 + 8 * C) * lam * μ32 := by
    intro a b
    have hpol : ∀ a b (hab : a < b), ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
        |halfDiffFn (p₁ a b) (p₂ a b) x y -
          (halfDiffFn (q₁ a) (q₂ a) x y + halfDiffFn (q₁ b) (q₂ b) x y) / √2| ≤ Ψ * r :=
      fun a b hab y hy ↦ hF.polar a b hab y
        (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)) hy)
    have hoff : ∀ a b (hab : a < b), ∫ y in B8,
        |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫| ∂μ ≤
          (1154 + 8 * C) * lam * μ32 := fun a b hab ↦
      setIntegral_abs_inner_le_of_good hμ hr hlam0 hlam1 hΨ0 hΨl (hfar a) (hR a) (hR b)
        (hR' a b hab) (hβ a) (hβ b) (hβ' a b hab) (hpol a b hab) (hgrad' a b hab) (hT a) (hT b)
        (hT' a b hab)
    have hl : 0 ≤ lam * μ32 := by positivity
    have hl' : 0 ≤ C * lam * μ32 := by positivity
    rcases lt_trichotomy a b with hab | rfl | hab
    · have e : ∀ y, G a b y = |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫| :=
        fun y ↦ by rw [hG]; dsimp only; rw [ite_eq_right hab.ne, sub_zero]
      simp only [e]
      linarith [hoff a b hab]
    · have e : ∀ y, G a a y = |‖rgrad (E := 𝔼 n) (u a) y‖ ^ 2 - 1| :=
        fun y ↦ by rw [hG]; dsimp only; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      simp only [e]
      linarith [hT a]
    · have e : ∀ y, G a b y = |⟪rgrad (E := 𝔼 n) (u b) y, rgrad (E := 𝔼 n) (u a) y⟫| :=
        fun y ↦ by rw [hG]; dsimp only; rw [ite_eq_right hab.ne', sub_zero, real_inner_comm]
      simp only [e]
      linarith [hoff b a hab]
  -- the Hessian terms
  set Hs : Fin k → M → ℝ := fun a y ↦ hsNormSq (rhess (𝔼 n) (u a) y) with hHs
  have hHsi : ∀ a, IntegrableOn (Hs a) B2 μ := fun a ↦
    integrableOn_eball_of_continuousOn hμ (by linarith)
      (continuousOn_hsNormSq_rhess isOpen_eball (hR a).smooth)
  have hHsb : ∀ a, r ^ 2 * ∫ y in B2, Hs a y ∂μ ≤ (72 * |gcConst n| + C ^ 2) * lam * μ32 := by
    intro a
    have h := setIntegral_hsNormSq_rhess_le hn hμ hr hε0 hεκ hRic (hR a).smooth (hR a).harm
      (hgrad a)
    have hT0 : 0 ≤ ∫ y in B8, |‖rgrad (E := 𝔼 n) (u a) y‖ ^ 2 - 1| ∂μ :=
      setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ abs_nonneg _
    have h1 : gcConst n / 8 * ∫ y in B8, |‖rgrad (E := 𝔼 n) (u a) y‖ ^ 2 - 1| ∂μ ≤
        |gcConst n| / 8 * (569 * lam * μ32) :=
      mul_le_mul (by linarith [le_abs_self (gcConst n)]) (hT a) hT0 (by positivity)
    have h8 : (μ B8).toReal ≤ μ32 := measure_eball_toReal_mono hμ x (by linarith)
    have h2 : ε * C ^ 2 * (μ B8).toReal ≤ lam * C ^ 2 * μ32 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hεlam (sq_nonneg C)) h8 ENNReal.toReal_nonneg
        (by positivity)
    have h3 : |gcConst n| / 8 * (569 * lam * μ32) ≤ 72 * |gcConst n| * lam * μ32 := by
      have : 0 ≤ |gcConst n| * lam * μ32 := by positivity
      nlinarith
    linarith
  have hGpt : ∀ a b, ∀ y ∈ B8, |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫ -
      (if a = b then (1 : ℝ) else 0)| ≤ C ^ 2 + 1 := by
    intro a b y hy8
    have hi := abs_real_inner_le_norm (rgrad (E := 𝔼 n) (u a) y) (rgrad (E := 𝔼 n) (u b) y)
    have ha := hgrad a y hy8
    have hb := hgrad b y hy8
    have hab : ‖rgrad (E := 𝔼 n) (u a) y‖ * ‖rgrad (E := 𝔼 n) (u b) y‖ ≤ C ^ 2 := by
      rw [sq]; exact mul_le_mul ha hb (norm_nonneg _) hC0.le
    have hite : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    calc _ ≤ |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫| +
          |(if a = b then (1 : ℝ) else 0)| := abs_sub _ _
      _ ≤ C ^ 2 + 1 := by linarith
  -- pointwise bound of the integrand on `B_{2r}`
  have hpt : ∀ y ∈ B2, splitExcess (n := n) u r y ≤
      (C ^ 2 + 1) * ∑ a, ∑ b, G a b y + r ^ 2 * ∑ a, Hs a y := by
    intro y hy
    have hy8 := hB2B8 hy
    have hdef : defectSq (gramField (E := 𝔼 n) u y) ≤ (C ^ 2 + 1) * ∑ a, ∑ b, G a b y := by
      rw [defectSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [gramField_apply]
      exact sq_le_mul_abs (hGpt a b y hy8)
    show defectSq (gramField (E := 𝔼 n) u y) + r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) ≤ _
    exact add_le_add hdef le_rfl
  -- integrability of the integrand and of the bound
  have hFc : ContinuousOn (splitExcess (n := n) u r) U := by
    have hgram : ContinuousOn (fun y ↦ gramField (E := 𝔼 n) u y) U :=
      continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦
        continuousOn_inner_rgrad isOpen_eball (hR a).smooth (hR b).smooth
    have hd : ContinuousOn (fun y ↦ defectSq (gramField (E := 𝔼 n) u y)) U :=
      contDiff_defectSq.continuous.comp_continuousOn hgram
    have hh : ContinuousOn (fun y ↦ r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) y)) U :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun a _ ↦
        continuousOn_hsNormSq_rhess isOpen_eball (hR a).smooth)
    exact hd.add hh
  have hFi : IntegrableOn (splitExcess (n := n) u r) B2 μ :=
    integrableOn_eball_of_continuousOn hμ (by linarith) hFc
  have hGi2 : ∀ a b, IntegrableOn (G a b) B2 μ := fun a b ↦ (hGi a b).mono_set hB2B8
  have hHi : IntegrableOn (fun y ↦ (C ^ 2 + 1) * ∑ a, ∑ b, G a b y + r ^ 2 * ∑ a, Hs a y) B2 μ :=
    ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hGi2 a b).const_mul _).add
      ((integrable_finsetSum _ fun a _ ↦ hHsi a).const_mul _)
  have hmono := setIntegral_mono_on hFi hHi isOpen_eball.measurableSet hpt
  have eH : ∫ y in B2, ((C ^ 2 + 1) * ∑ a, ∑ b, G a b y + r ^ 2 * ∑ a, Hs a y) ∂μ =
      (C ^ 2 + 1) * ∑ a, ∑ b, ∫ y in B2, G a b y ∂μ + ∑ a, r ^ 2 * ∫ y in B2, Hs a y ∂μ := by
    rw [integral_add ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        hGi2 a b).const_mul _) ((integrable_finsetSum _ fun a _ ↦ hHsi a).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun b _ ↦ hGi2 a b, integral_finsetSum _ fun a _ ↦ hHsi a,
      Finset.mul_sum (s := Finset.univ) (f := fun a ↦ ∫ y in B2, Hs a y ∂μ)]
    congr 2
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hGi2 a b
  have hGb2 : ∀ a b, ∫ y in B2, G a b y ∂μ ≤ (1723 + 8 * C) * lam * μ32 := fun a b ↦
    (setIntegral_mono_set (hGi a b) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hB2B8)).trans (hGb a b)
  have hsum1 : ∑ a, ∑ b, ∫ y in B2, G a b y ∂μ ≤ k ^ 2 * ((1723 + 8 * C) * lam * μ32) := by
    calc ∑ a, ∑ b, ∫ y in B2, G a b y ∂μ ≤ ∑ _a : Fin k, ∑ _b : Fin k,
          (1723 + 8 * C) * lam * μ32 := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum
            fun b _ ↦ hGb2 a b
      _ = k ^ 2 * ((1723 + 8 * C) * lam * μ32) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum2 : ∑ a, r ^ 2 * ∫ y in B2, Hs a y ∂μ ≤
      k * ((72 * |gcConst n| + C ^ 2) * lam * μ32) := by
    calc ∑ a, r ^ 2 * ∫ y in B2, Hs a y ∂μ ≤ ∑ _a : Fin k,
          (72 * |gcConst n| + C ^ 2) * lam * μ32 := Finset.sum_le_sum fun a _ ↦ hHsb a
      _ = k * ((72 * |gcConst n| + C ^ 2) * lam * μ32) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint : ∫ y in B2, splitExcess (n := n) u r y ∂μ ≤ coreK n k * lam * μ32 := by
    rw [eH] at hmono
    have hC1 : 0 ≤ C ^ 2 + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hsum1 hC1
    have e : coreK n k * lam * μ32 = (C ^ 2 + 1) * (k ^ 2 * ((1723 + 8 * C) * lam * μ32)) +
        k * ((72 * |gcConst n| + C ^ 2) * lam * μ32) := by
      simp only [coreK, hC]; ring
    linarith
  -- doubling `μ(B_{32r}) ≤ coreD n · μ(B_{2r})`
  have hdbl : μ32 ≤ coreD n * μ2 := by
    have hκ : 0 ≤ ε / r ^ 2 := by positivity
    have hκρ : ε / r ^ 2 * (32 * r) ^ 2 ≤ 1 := by
      have e : ε / r ^ 2 * (32 * r) ^ 2 = 1024 * ε := by field_simp; ring
      rw [e]; exact (eps_bounds_of_gcKappa (n := n) hε0 hεκ).2.1
    have h := measure_eball_le_mul_pow hn hμ hκ hRic x (ρ₁ := 2 * r) (ρ₂ := 32 * r)
      (by positivity) (by linarith) hκρ
    have e16 : 32 * r / (2 * r) = 16 := by field_simp; norm_num
    rw [e16] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_eball_lt_top hμ x _).ne) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (show (0 : ℝ) ≤ bgDoublingConst n * 16 ^ n from (coreD_pos n).le)] at h'
    exact h'
  have hfinal : ∫ y in B2, splitExcess (n := n) u r y ∂μ ≤ η * μ2 := by
    have hK := coreK_nonneg n k
    have hD := coreD_pos n
    have hμ2n : 0 ≤ μ2 := ENNReal.toReal_nonneg
    have h1 : coreK n k * lam * μ32 ≤ coreK n k * lam * (coreD n * μ2) :=
      mul_le_mul_of_nonneg_left hdbl (by positivity)
    have h2 : (coreK n k + 1) * coreD n * lam ≤ η := by
      rw [le_div_iff₀ (by positivity)] at hlamK; linarith
    have h3 : coreK n k * lam * (coreD n * μ2) ≤ η * μ2 := by
      have hDl : 0 ≤ coreD n * lam := by positivity
      have : coreK n k * lam * coreD n ≤ η := by nlinarith
      calc coreK n k * lam * (coreD n * μ2) = (coreK n k * lam * coreD n) * μ2 := by ring
        _ ≤ η * μ2 := mul_le_mul_of_nonneg_right this hμ2n
    linarith
  -- assembly
  refine ⟨u, fun a ↦ (hR a).smooth.mono hB4U, fun a y hy ↦ (hR a).harm y (hB4U hy),
    fun a y hy ↦ hgrad a y (hB2B8 hy), ?_, fun a y hy ↦ ?_⟩
  · have hFi' : IntegrableOn (splitExcess (n := n) u r) (eball x (ENNReal.ofReal (2 * r))) μ :=
      hFi
    have hfinal' : ∫ y in eball x (ENNReal.ofReal (2 * r)), splitExcess (n := n) u r y ∂μ ≤
        η * (μ (eball x (ENNReal.ofReal (2 * r)))).toReal := hfinal
    unfold SplittingBound
    rw [← ofReal_integral_eq_lintegral_ofReal hFi'
      ((ae_restrict_iff' isOpen_eball.measurableSet).2 (Eventually.of_forall fun y _ ↦ by
        unfold splitExcess
        have := defectSq_nonneg (gramField (E := 𝔼 n) u y)
        have : 0 ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
          Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _
        positivity))]
    calc ENNReal.ofReal (∫ y in eball x (ENNReal.ofReal (2 * r)), splitExcess (n := n) u r y ∂μ)
        ≤ ENNReal.ofReal (η * (μ (eball x (ENNReal.ofReal (2 * r)))).toReal) :=
          ENNReal.ofReal_le_ofReal hfinal'
      _ = ENNReal.ofReal η * μ (eball x (ENNReal.ofReal (2 * r))) := by
          rw [ENNReal.ofReal_mul hη.le, ENNReal.ofReal_toReal (measure_eball_lt_top hμ x _).ne]
  · have h := hsup a y (hB4U (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy))
    exact h.trans (sup_aux (supQ_nonneg n) hlam0.le hlam1 hr.le hlamS)

end IntermediateCurvature
