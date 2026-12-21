module

public import IntermediateCurvature.Analysis.GoodCutoff1
public import IntermediateCurvature.Analysis.ChengYauPoisson

/-!
# Good cutoffs III: the Cheeger–Colding good cutoff

**`exists_good_cutoff`** (Cheeger–Colding 1996, Thm 6.33; Cheeger–Naber (3.4)–(3.5)): under
`Ric ≥ -κ`, `κR² ≤ gcKappa n`, there is a smooth `φ : M → [0,1]`, `φ = 1` on `B̄_R(x)`, with
compact support in `B_{4R}(x)`, `|∇φ| ≤ gcConst n / R` and `|Δφ| ≤ gcConst n / R²`.

Construction: `U` from `exists_annulus_poisson`, the step `gcStep R t = cyProfile (1 - t/R²)`
(`0` for `t ≤ R²/4`, `1` for `t ≥ R²/2`), and
`φ = 1` on `{d_x < R(1 + η/2)}`, `φ = gcStep R ∘ U` on the annulus, `φ = 0` on
`F = {z | ∃ q, d_x q ≥ 4R, d_q z < 3R/2}`; the three open sets cover `M` and the definitions agree
on overlaps by the barrier bounds. On the transition set `{R²/4 ≤ U ≤ R²/2}` the ball
`B_{ηR/2}(y)` lies in the annulus and the Poisson Cheng–Yau estimate bounds `|∇U|`.
No case distinction on the size of `M` is needed (if `M ⊆ B_{4R}(x)`, `F = ∅`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The step profile -/

/-- The step `t ↦ cyProfile (1 - t / R²)`: `0` for `t ≤ R²/4`, `1` for `t ≥ R²/2`. -/
def gcStep (R t : ℝ) : ℝ := cyProfile (1 - t / R ^ 2)

lemma hasDerivAt_comp_affine {P : ℝ → ℝ} (hP : Differentiable ℝ P) (a b t : ℝ) :
    HasDerivAt (fun s ↦ P (a + b * s)) (b * deriv P (a + b * t)) t := by
  have h := (hP (a + b * t)).hasDerivAt.comp t (((hasDerivAt_id t).const_mul b).const_add a)
  exact h.congr_deriv (by ring)

lemma gcStep_eq (R : ℝ) : gcStep R = fun s ↦ cyProfile (1 + (-(1 / R ^ 2)) * s) := by
  funext s; simp only [gcStep]; congr 1; ring

lemma contDiff_gcStep (R : ℝ) : ContDiff ℝ ∞ (gcStep R) :=
  contDiff_cyProfile.comp (contDiff_const.sub (contDiff_id.div_const _))

lemma deriv_gcStep (R t : ℝ) :
    deriv (gcStep R) t = -(1 / R ^ 2) * deriv cyProfile (1 - t / R ^ 2) := by
  rw [gcStep_eq, (hasDerivAt_comp_affine differentiable_cyProfile 1 (-(1 / R ^ 2)) t).deriv,
    show (1 : ℝ) + -(1 / R ^ 2) * t = 1 - t / R ^ 2 by ring]

lemma deriv_deriv_gcStep (R t : ℝ) :
    deriv (deriv (gcStep R)) t = (1 / R ^ 2) ^ 2 * deriv (deriv cyProfile) (1 - t / R ^ 2) := by
  have e : deriv (gcStep R) = fun s ↦ -(1 / R ^ 2) * deriv cyProfile (1 + (-(1 / R ^ 2)) * s) :=
    funext fun s ↦ by rw [deriv_gcStep, show (1 : ℝ) + -(1 / R ^ 2) * s = 1 - s / R ^ 2 by ring]
  rw [e, deriv_const_mul _ (hasDerivAt_comp_affine differentiable_deriv_cyProfile 1
    (-(1 / R ^ 2)) t).differentiableAt,
    (hasDerivAt_comp_affine differentiable_deriv_cyProfile 1 (-(1 / R ^ 2)) t).deriv,
    show (1 : ℝ) + -(1 / R ^ 2) * t = 1 - t / R ^ 2 by ring]
  ring

lemma gcStep_mem (R t : ℝ) : gcStep R t ∈ Icc (0 : ℝ) 1 :=
  ⟨cyProfile_nonneg _, cyProfile_le_one _⟩

lemma gcStep_eq_one {R t : ℝ} (hR : 0 < R) (ht : R ^ 2 / 2 ≤ t) : gcStep R t = 1 := by
  refine cyProfile_eq_one ?_
  have : 1 / 2 ≤ t / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma gcStep_eq_zero {R t : ℝ} (hR : 0 < R) (ht : t ≤ R ^ 2 / 4) : gcStep R t = 0 := by
  refine cyProfile_eq_zero ?_
  have : t / R ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

lemma abs_deriv_gcStep_le {R : ℝ} (hR : 0 < R) (t : ℝ) : |deriv (gcStep R) t| ≤ cyB / R ^ 2 := by
  rw [deriv_gcStep, abs_mul, abs_neg, abs_of_pos (div_pos one_pos (pow_pos hR 2)),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (abs_deriv_cyProfile_le _) (by positivity)

lemma abs_deriv_deriv_gcStep_le {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |deriv (deriv (gcStep R)) t| ≤ cyB / R ^ 4 := by
  rw [deriv_deriv_gcStep, abs_mul, abs_of_nonneg (by positivity)]
  have e : (1 / R ^ 2) ^ 2 = 1 / R ^ 4 := by ring
  rw [e, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (abs_deriv_deriv_cyProfile_le _) (by positivity)

lemma deriv_gcStep_eq_zero {R t : ℝ} (ht : t / R ^ 2 ∉ Icc (1 / 4 : ℝ) (1 / 2)) :
    deriv (gcStep R) t = 0 ∧ deriv (deriv (gcStep R)) t = 0 := by
  have h : 1 - t / R ^ 2 ∉ Icc (1 / 2 : ℝ) (3 / 4) := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [deriv_gcStep, deriv_deriv_gcStep, deriv_cyProfile_eq_zero h,
    deriv_deriv_cyProfile_eq_zero h]
  simp

/-! ### Constants -/

/-- The gradient bound for `U` on the transition set, divided by `R`. -/
def gcG (n : ℕ) : ℝ := 2 * cyPoissonConst n * gcLow n / gcEta n

/-- **The good-cutoff constant** (universe-free, depends on `n` only). -/
def gcConst (n : ℕ) : ℝ := cyB * (1 + gcMu n + gcG n + gcG n ^ 2)

lemma gcG_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ gcG n :=
  div_nonneg (mul_nonneg (mul_nonneg two_pos.le (cyPoissonConst_nonneg n))
    (by linarith [one_le_gcLow n])) (gcEta_pos hn).le

lemma gcConst_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ gcConst n := by
  have := gcG_nonneg hn
  have := gcMu_pos n
  have := sq_nonneg (gcG n)
  exact mul_nonneg cyB_nonneg (by linarith)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M] in
lemma rgrad_rlap_of_eventuallyEq_const {φ : M → ℝ} {y : M} {c : ℝ}
    (h : φ =ᶠ[𝓝 y] fun _ ↦ c) : rgrad (E := 𝔼 n) φ y = 0 ∧ rlap (𝔼 n) φ y = 0 :=
  ⟨(rgrad_congr h).trans (rgrad_const c y),
    (rlap_congr contMDiffAt_const h).trans (rlap_const c y)⟩

/-- **The transition estimate.** At a point `y` of the annulus, `gcStep R ∘ U` has
`|∇| ≤ gcConst n / R` and `|Δ| ≤ gcConst n / R²`. -/
theorem gcStep_bounds (hn : 1 ≤ n) {κ R : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hκR : κ * R ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) {x : M} {U : M → ℝ}
    (hU : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ U (gcAnnulus x R))
    (hUA : ∀ y ∈ gcAnnulus x R, rlap (𝔼 n) U y = gcMu n ∧ |U y| ≤ gcLow n * R ^ 2)
    (hin : ∀ y, R < distFn x y → distFn x y < R * (1 + gcEta n / 2) → R ^ 2 / 2 < U y)
    (hout : ∀ y ∈ gcAnnulus x R, ∀ q, 4 * R ≤ distFn x q → distFn q y ≤ 2 * R →
      U y ≤ distFn q y ^ 2 / 9) {y : M} (hy : y ∈ gcAnnulus x R) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ gcStep R (U z)) y‖ ≤ gcConst n / R ∧
      |rlap (𝔼 n) (fun z ↦ gcStep R (U z)) y| ≤ gcConst n / R ^ 2 := by
  have hA := isOpen_gcAnnulus x R
  have hUy : CMDiffAt ∞ U y := (hU y hy).contMDiffAt (hA.mem_nhds hy)
  have hst : ContDiffAt ℝ 2 (gcStep R) (U y) := (contDiff_gcStep R).contDiffAt.of_le (by simp)
  have hgr : rgrad (E := 𝔼 n) (fun z ↦ gcStep R (U z)) y =
      deriv (gcStep R) (U y) • rgrad (E := 𝔼 n) U y :=
    rgrad_comp (hst.differentiableAt two_ne_zero) (hUy.mdifferentiableAt (by simp))
  have hlp : rlap (𝔼 n) (fun z ↦ gcStep R (U z)) y = deriv (gcStep R) (U y) * gcMu n +
      deriv (deriv (gcStep R)) (U y) * ‖rgrad (E := 𝔼 n) U y‖ ^ 2 := by
    rw [rlap_comp hst (hUy.of_le (by simp)), (hUA y hy).1, real_inner_self_eq_norm_sq]
  have hC := gcConst_nonneg hn
  have hB := cyB_nonneg
  have hG := gcG_nonneg hn
  have hμ0 := gcMu_pos n
  by_cases hT : U y / R ^ 2 ∈ Icc (1 / 4 : ℝ) (1 / 2)
  · -- the transition set: gradient bound for `U` by Cheng–Yau
    have hR2 : 0 < R ^ 2 := pow_pos hR 2
    have hU1 : R ^ 2 / 4 ≤ U y := by have := hT.1; rw [le_div_iff₀ hR2] at this; linarith
    have hU2 : U y ≤ R ^ 2 / 2 := by have := hT.2; rw [div_le_iff₀ hR2] at this; linarith
    have hη := gcEta_pos hn
    have hη4 := gcEta_le hn
    set s := gcEta n * R / 2 with hs
    have hs0 : 0 < s := by positivity
    have hsR : s ≤ R / 8 := by rw [hs]; nlinarith
    have hdy : R * (1 + gcEta n / 2) ≤ distFn x y := by
      by_contra h
      have := hin y hy.1 (not_le.mp h)
      linarith
    have hball : eball y (ENNReal.ofReal s) ⊆ gcAnnulus x R := fun z hz ↦ by
      rw [mem_eball_ofReal_iff] at hz
      have t1 := distFn_triangle x z y
      rw [distFn_symm z y] at t1
      refine ⟨by nlinarith, ?_⟩
      by_contra h
      have h4 := hout y hy z (not_lt.mp h) (by rw [distFn_symm]; linarith)
      have h5 : distFn z y ^ 2 < s ^ 2 := by
        rw [distFn_symm]; exact pow_lt_pow_left₀ hz (distFn_nonneg _ _) two_ne_zero
      have h6 : s ^ 2 ≤ (R / 8) ^ 2 := pow_le_pow_left₀ hs0.le hsR 2
      nlinarith
    have hgradU : ‖rgrad (E := 𝔼 n) U y‖ ≤ gcG n * R := by
      have hκs : κ * s ^ 2 ≤ 1 := by
        have h1 : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs0.le (by linarith) 2
        have h2 : gcKappa n ≤ 1 := by
          unfold gcKappa; rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hκ]
      have hcA : gcMu n * s ^ 2 ≤ gcLow n * R ^ 2 := by
        have h1 : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs0.le (by linarith) 2
        exact mul_le_mul (gcMu_le_gcLow hn) h1 (sq_nonneg _) (by linarith [one_le_gcLow n])
      have key := norm_rgrad_le_of_poisson hn (x := y) hs0 hκ hκs hRic hμ0.le
        (mul_pos (by linarith [one_le_gcLow n]) hR2) hcA (hU.mono hball)
        (fun z hz ↦ (hUA z (hball hz)).1) (fun z hz ↦ (hUA z (hball hz)).2)
      have e : cyPoissonConst n * (gcLow n * R ^ 2) / s = gcG n * R := by
        have hη0 : gcEta n ≠ 0 := hη.ne'
        have hR0 : R ≠ 0 := hR.ne'
        rw [hs]; unfold gcG; field_simp
      rwa [e] at key
    constructor
    · rw [hgr, norm_smul, Real.norm_eq_abs]
      calc |deriv (gcStep R) (U y)| * ‖rgrad (E := 𝔼 n) U y‖ ≤ cyB / R ^ 2 * (gcG n * R) :=
            mul_le_mul (abs_deriv_gcStep_le hR _) hgradU (norm_nonneg _) (by positivity)
        _ = cyB * gcG n / R := by field_simp
        _ ≤ gcConst n / R := by
            refine div_le_div_of_nonneg_right ?_ hR.le
            unfold gcConst
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (gcG n)]) hB
    · rw [hlp]
      have h1 := abs_deriv_gcStep_le hR (U y)
      have h2 := abs_deriv_deriv_gcStep_le hR (U y)
      have h3 : ‖rgrad (E := 𝔼 n) U y‖ ^ 2 ≤ (gcG n * R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgradU 2
      calc |deriv (gcStep R) (U y) * gcMu n +
            deriv (deriv (gcStep R)) (U y) * ‖rgrad (E := 𝔼 n) U y‖ ^ 2|
          ≤ |deriv (gcStep R) (U y)| * gcMu n +
              |deriv (deriv (gcStep R)) (U y)| * ‖rgrad (E := 𝔼 n) U y‖ ^ 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos hμ0, abs_of_nonneg (sq_nonneg ‖rgrad (E := 𝔼 n) U y‖)]
        _ ≤ cyB / R ^ 2 * gcMu n + cyB / R ^ 4 * (gcG n * R) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h1 hμ0.le)
              (mul_le_mul h2 h3 (sq_nonneg _) (div_nonneg hB (by positivity)))
        _ = cyB * (gcMu n + gcG n ^ 2) / R ^ 2 := by field_simp
        _ ≤ gcConst n / R ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            unfold gcConst
            exact mul_le_mul_of_nonneg_left (by linarith) hB
  · obtain ⟨h1, h2⟩ := deriv_gcStep_eq_zero hT
    rw [hgr, hlp, h1, h2]
    simp only [zero_smul, norm_zero, zero_mul, add_zero, abs_zero]
    exact ⟨div_nonneg hC hR.le, div_nonneg hC (sq_nonneg R)⟩

/-- **Cheeger–Colding good cutoff** (CC96 Thm 6.33; CN (3.4)–(3.5)). Under `Ric ≥ -κ`,
`κ R² ≤ gcKappa n`: a smooth `φ : M → [0,1]`, `φ = 1` on `B̄_R(x)`, compactly supported in
`B_{4R}(x)`, with `|∇φ| ≤ gcConst n / R` and `|Δφ| ≤ gcConst n / R²` everywhere. -/
theorem exists_good_cutoff [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hn : 1 ≤ n)
    (hμ : IsRiemannianVolume n M μ) {κ R : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hκR : κ * R ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (x : M) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ ∧ (∀ y, φ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal R), φ y = 1) ∧
      tsupport φ ⊆ eball x (ENNReal.ofReal (4 * R)) ∧ HasCompactSupport φ ∧
      (∀ y, ‖rgrad (E := 𝔼 n) φ y‖ ≤ gcConst n / R) ∧
      (∀ y, |rlap (𝔼 n) φ y| ≤ gcConst n / R ^ 2) := by
  classical
  obtain ⟨U, hU, hUA, hin, hout⟩ := exists_annulus_poisson hn hμ hR hκ hκR hRic x
  have hη := gcEta_pos hn
  have hη4 := gcEta_le hn
  set ρ₁ := R * (1 + gcEta n / 2) with hρ₁
  have hρ₁R : R < ρ₁ := by rw [hρ₁]; nlinarith
  have hρ₁4 : ρ₁ ≤ 9 * R / 8 := by rw [hρ₁]; nlinarith
  set A := gcAnnulus x R with hAdef
  have hAo : IsOpen A := isOpen_gcAnnulus x R
  set φ : M → ℝ := fun y ↦ if distFn x y < ρ₁ then 1 else
    if distFn x y < 4 * R then gcStep R (U y) else 0 with hφ
  set F : Set M := {z | ∃ q, 4 * R ≤ distFn x q ∧ distFn q z < 3 * R / 2} with hF
  have hFo : IsOpen F := by
    have e : F = ⋃ q ∈ {q : M | 4 * R ≤ distFn x q}, {z | distFn q z < 3 * R / 2} := by
      ext z; simp [hF]
    rw [e]
    exact isOpen_biUnion fun q _ ↦ isOpen_lt (continuous_distFn q) continuous_const
  -- the three local descriptions
  have L1 : ∀ y, distFn x y < ρ₁ → φ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := fun y hy ↦ by
    filter_upwards [(isOpen_lt (continuous_distFn x) continuous_const).mem_nhds hy] with z hz
    simp only [hφ, (show distFn x z < ρ₁ from hz), ↓reduceIte]
  have L2 : ∀ y ∈ A, φ =ᶠ[𝓝 y] fun z ↦ gcStep R (U z) := fun y hy ↦ by
    filter_upwards [hAo.mem_nhds hy] with z hz
    by_cases h : distFn x z < ρ₁
    · simp only [hφ, h, ↓reduceIte]
      exact (gcStep_eq_one hR (hin z hz.1 h).le).symm
    · simp only [hφ, h, (show distFn x z < 4 * R from hz.2), ↓reduceIte]
  have hFval : ∀ z ∈ F, φ z = 0 := fun z hz ↦ by
    obtain ⟨q, hq, hqz⟩ := hz
    have t := distFn_triangle x z q
    rw [distFn_symm z q] at t
    have h1 : ¬ distFn x z < ρ₁ := by
      intro h; linarith
    simp only [hφ, h1, ↓reduceIte]
    split_ifs with h2
    · refine gcStep_eq_zero hR ?_
      have h3 := hout z ⟨by linarith, h2⟩ q hq (by linarith)
      have h4 : distFn q z ^ 2 ≤ (3 * R / 2) ^ 2 :=
        pow_le_pow_left₀ (distFn_nonneg _ _) hqz.le 2
      linarith
    · rfl
  have L3 : ∀ y ∈ F, φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := fun y hy ↦ by
    filter_upwards [hFo.mem_nhds hy] with z hz
    exact hFval z hz
  have hcover : ∀ y, distFn x y < ρ₁ ∨ y ∈ A ∨ y ∈ F := fun y ↦ by
    by_cases h1 : distFn x y < ρ₁
    · exact Or.inl h1
    by_cases h2 : distFn x y < 4 * R
    · exact Or.inr (Or.inl ⟨by linarith [not_lt.mp h1], h2⟩)
    · exact Or.inr (Or.inr ⟨y, not_lt.mp h2, by rw [distFn_self]; linarith⟩)
  have hsm : ∀ y ∈ A, CMDiffAt ∞ (fun z ↦ gcStep R (U z)) y := fun y hy ↦
    (contDiff_gcStep R).contDiffAt.comp_contMDiffAt ((hU y hy).contMDiffAt (hAo.mem_nhds hy))
  have hsupp : tsupport φ ⊆ Fᶜ :=
    closure_minimal (fun z hz hzF ↦ hz (hFval z hzF)) hFo.isClosed_compl
  have hFc : Fᶜ ⊆ eball x (ENNReal.ofReal (4 * R)) := fun z hz ↦ by
    rw [mem_eball_ofReal_iff]
    by_contra h
    exact hz ⟨z, not_lt.mp h, by rw [distFn_self]; linarith⟩
  refine ⟨φ, fun y ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_, hsupp.trans hFc, ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rcases hcover y with h | h | h
    · exact contMDiffAt_const.congr_of_eventuallyEq (L1 y h)
    · exact (hsm y h).congr_of_eventuallyEq (L2 y h)
    · exact contMDiffAt_const.congr_of_eventuallyEq (L3 y h)
  · simp only [hφ]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact gcStep_mem R _
    · exact ⟨le_rfl, zero_le_one⟩
  · have : distFn x y < ρ₁ := ((mem_closedEBall_ofReal_iff hR.le).1 hy).trans_lt hρ₁R
    simp only [hφ, this, ↓reduceIte]
  · exact (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
      (r := ENNReal.ofReal (4 * R)) ENNReal.ofReal_ne_top).of_isClosed_subset
      (isClosed_tsupport φ) ((hsupp.trans hFc).trans eball_subset_closedEBall)
  · have hC : 0 ≤ gcConst n / R := div_nonneg (gcConst_nonneg hn) hR.le
    rcases hcover y with h | h | h
    · rw [(rgrad_rlap_of_eventuallyEq_const (L1 y h)).1, norm_zero]; exact hC
    · rw [rgrad_congr (L2 y h)]
      exact (gcStep_bounds hn hR hκ hκR hRic hU hUA hin hout h).1
    · rw [(rgrad_rlap_of_eventuallyEq_const (L3 y h)).1, norm_zero]; exact hC
  · have hC : 0 ≤ gcConst n / R ^ 2 := div_nonneg (gcConst_nonneg hn) (sq_nonneg R)
    rcases hcover y with h | h | h
    · rw [(rgrad_rlap_of_eventuallyEq_const (L1 y h)).2, abs_zero]; exact hC
    · rw [rlap_congr ((hsm y h).of_le (by simp)) (L2 y h)]
      exact (gcStep_bounds hn hR hκ hκR hRic hU hUA hin hout h).2
    · rw [(rgrad_rlap_of_eventuallyEq_const (L3 y h)).2, abs_zero]; exact hC

end IntermediateCurvature
