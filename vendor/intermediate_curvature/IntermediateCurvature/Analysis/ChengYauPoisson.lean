module

public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.PDE.Sobolev

/-!
# The Cheng–Yau estimate for `Δv = c`

For `v ≥ v₀ > 0` smooth on `B_R(p)` with `Δv = c ≥ 0` there, `f = log v`, `Q = |∇f|²`:
`Δf = c e^{-f} - Q`, and Bochner gives
`ΔQ ≥ (2/n)(Q - a)² - 2aQ - 2⟪∇f, ∇Q⟫ - 2λQ` with `a = c / v ≤ c / v₀`. At the maximum point of
the Cheng–Yau test function either `Q < 2c/v₀`, or `(2/n)(Q - a)² ≥ (2/(4n))Q²` and the
harmonic algebra `cy_vector` applies in "dimension" `4n` with `λ` replaced by `λ + c/v₀`.

* `chengYau_poisson`: `|∇v|² ≤ (cyConst (4n) ((λ + c/v₀)R²)/R² + 2c/v₀) v²` on `B_{R/2}(p)`;
* `norm_rgrad_le_of_poisson`: `ΔU = c ≥ 0`, `|U| ≤ A` on `B_s(x)`, `c s² ≤ A`, `Ric ≥ -κ`,
  `κ s² ≤ 1`: `|∇U(x)| ≤ cyPoissonConst n · A / s`.

Both are unconditional (the barrier Laplacian comparison is `laplacianComparisonBarrier`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The constant of `norm_rgrad_le_of_poisson` (universe-free, depends on `n` only). -/
def cyPoissonConst (n : ℕ) : ℝ := 3 * √(cyConst (4 * n) 2 + 2)

lemma cyPoissonConst_nonneg (n : ℕ) : 0 ≤ cyPoissonConst n := by
  unfold cyPoissonConst; positivity

/-- The scalar step: the Poisson Bochner inequality implies the harmonic one in dimension `4n`
with `λ + α₀`, as soon as `Q ≥ 2α₀`. -/
lemma poisson_boch_scalar {n Q α α₀ lam X Y : ℝ} (hn : 0 < n) (hα : 0 ≤ α) (hαα : α ≤ α₀)
    (hQ : 2 * α₀ ≤ Q)
    (h : 2 / n * (α - Q) ^ 2 + 2 * (-(α * Q) - X) + 2 * (-lam) * Q ≤ Y) :
    2 / (4 * n) * Q ^ 2 - 2 * X - 2 * (lam + α₀) * Q ≤ Y := by
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : Q / 2 ≤ Q - α := by linarith
  have h2 : (Q / 2) ^ 2 ≤ (α - Q) ^ 2 := by
    rw [show (α - Q) ^ 2 = (Q - α) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 2 / (4 * n) * Q ^ 2 ≤ 2 / n * (α - Q) ^ 2 := by
    have e : 2 / (4 * n) * Q ^ 2 = 2 / n * (Q / 2) ^ 2 := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : α * Q ≤ α₀ * Q := mul_le_mul_of_nonneg_right hαα hQ0
  nlinarith

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- For `v > 0` with `Δv = c` at `y`: `Δ log v = c / v - |∇ log v|²`. -/
theorem rlap_log_of_rlap_eq {v : M → ℝ} {y : M} (hv : CMDiffAt 2 v y) (hpos : 0 < v y) {c : ℝ}
    (hΔ : rlap (𝔼 n) v y = c) :
    rlap (𝔼 n) (fun z ↦ Real.log (v z)) y = c / v y - cyQ n v y := by
  rw [rlap_comp (Real.contDiffAt_log.mpr hpos.ne') hv, hΔ,
    cyQ_eq (hv.mdifferentiableAt two_ne_zero) hpos, real_inner_self_eq_norm_sq]
  simp only [Real.deriv_log', deriv_inv']
  ring

lemma hasDerivAt_const_mul_exp_neg (c s : ℝ) :
    HasDerivAt (fun t ↦ c * Real.exp (-t)) (-(c * Real.exp (-s))) s := by
  have h := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul c
  exact h.congr_deriv (by ring)

/-- `Δ(u + c) = Δu`. -/
theorem rlap_add_const_of_contMDiffAt [T2Space M] {u : M → ℝ} (c : ℝ) {z : M}
    (huz : CMDiffAt 2 u z) : rlap (𝔼 n) (fun w ↦ u w + c) z = rlap (𝔼 n) u z := by
  have hgr : rgrad (E := 𝔼 n) (fun w ↦ u w + c) =ᶠ[𝓝 z] rgrad (E := 𝔼 n) u := by
    filter_upwards [eventually_mdifferentiableAt huz] with w hw
    exact rgrad_add_const c hw
  have hG := mdifferentiableAt_rgrad (E := 𝔼 n) huz
  rw [rlap_eq, rdiv_congr (hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)) hG hgr,
    ← rlap_eq]

/-- **Cheng–Yau at a maximum point, Poisson case.** -/
theorem cy_maxPoint_poisson [T2Space M] (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam)
    (hRic : RicciGE n M (-lam)) {U : Set M} (hU : IsOpen U) {v : M → ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U) {c v₀ : ℝ} (hc : 0 ≤ c) (hv₀ : 0 < v₀)
    (hvpos : ∀ y ∈ U, v₀ ≤ v y) (hΔ : ∀ y ∈ U, rlap (𝔼 n) v y = c)
    {x : M} (hx : x ∈ U) {φ : M → ℝ} (hφ : CMDiffAt 2 φ x) (hφpos : 0 < φ x) (hφ1 : φ x ≤ 1)
    {R : ℝ} (hR : 0 < R)
    (hgφ : ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ cyC1 * φ x / R ^ 2)
    (hΔφ : -(cyC4 n (lam * R ^ 2) / R ^ 2) ≤ rlap (𝔼 n) φ x)
    (hmax : IsLocalMax (fun y ↦ φ y * cyQ n v y) x) :
    φ x * cyQ n v x * R ^ 2 ≤ cyConst (4 * n) ((lam + c / v₀) * R ^ 2) ∨
      cyQ n v x < 2 * (c / v₀) := by
  rcases lt_or_ge (cyQ n v x) (2 * (c / v₀)) with hlt | hge
  · exact Or.inr hlt
  left
  have hvp : ∀ y ∈ U, 0 < v y := fun y hy ↦ hv₀.trans_le (hvpos y hy)
  have hvx : ∀ y ∈ U, CMDiffAt ∞ v y := fun y hy ↦ (hv y hy).contMDiffAt (hU.mem_nhds hy)
  set f : M → ℝ := fun z ↦ Real.log (v z) with hfdef
  have hf : CMDiffAt 3 f x :=
    (Real.contDiffAt_log.mpr (hvp x hx).ne').comp_contMDiffAt ((hvx x hx).of_le (by simp))
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
  have hQ : CMDiffAt 2 (cyQ n v) x := contMDiffAt_inner_two hgf hgf
  set h : ℝ → ℝ := fun t ↦ c * Real.exp (-t) with hhdef
  have hlapf : rlap (𝔼 n) f =ᶠ[𝓝 x] fun y ↦ h (f y) - cyQ n v y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [rlap_log_of_rlap_eq ((hvx y hy).of_le (by simp)) (hvp y hy) (hΔ y hy)]
    simp only [hhdef, hfdef, Real.exp_neg, Real.exp_log (hvp y hy), div_eq_mul_inv]
  have hΔf : rlap (𝔼 n) f x = h (f x) - cyQ n v x := hlapf.self_of_nhds
  have hfd : MDiffAt f x := hf.mdifferentiableAt (by norm_num)
  have hhd : MDiffAt (fun y ↦ h (f y)) x :=
    (hasDerivAt_const_mul_exp_neg c (f x)).differentiableAt.comp_mdifferentiableAt hfd
  have hgΔf : rgrad (E := 𝔼 n) (rlap (𝔼 n) f) x =
      (-(h (f x))) • rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) (cyQ n v) x := by
    rw [rgrad_congr hlapf]
    have e := PDE.rgrad_sub (E := 𝔼 n) (f := fun y ↦ h (f y)) (g := cyQ n v) hhd
      (hQ.mdifferentiableAt two_ne_zero)
    have e' : (fun y ↦ h (f y)) - cyQ n v = fun y ↦ h (f y) - cyQ n v y := rfl
    rw [e'] at e
    rw [e, rgrad_comp (hasDerivAt_const_mul_exp_neg c (f x)).differentiableAt hfd,
      (hasDerivAt_const_mul_exp_neg c (f x)).deriv]
  have hboch := rlap_inner_rgrad_self_ge hn hRic hf
  have eQ : ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) f x⟫ = cyQ n v x := rfl
  rw [hΔf, hgΔf, inner_sub_right, real_inner_smul_right, eQ, ← real_inner_self_eq_norm_sq,
    eQ] at hboch
  have e2 : rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) x =
      rlap (𝔼 n) (cyQ n v) x := rfl
  rw [e2] at hboch
  -- `α = c / v(x) ∈ [0, c / v₀]`
  have hα : h (f x) = c / v x := by
    simp only [hhdef, hfdef, Real.exp_neg, Real.exp_log (hvp x hx), div_eq_mul_inv]
  have hα0 : 0 ≤ c / v x := div_nonneg hc (hvp x hx).le
  have hαα : c / v x ≤ c / v₀ := div_le_div_of_nonneg_left hc hv₀ (hvpos x hx)
  rw [hα] at hboch
  have hboch' : 2 / (((4 * n : ℕ) : ℝ)) * cyQ n v x ^ 2 -
      2 * ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) (cyQ n v) x⟫ - 2 * (lam + c / v₀) * cyQ n v x ≤
      rlap (𝔼 n) (cyQ n v) x := by
    push_cast
    refine poisson_boch_scalar (n := (n : ℝ)) (by exact_mod_cast hn) hα0 hαα hge ?_
    have e3 : -(c / v x) * cyQ n v x = -(c / v x * cyQ n v x) := by ring
    rw [e3] at hboch
    linarith
  have hG2 : CMDiffAt 2 (fun y ↦ φ y * cyQ n v y) x := hφ.mul hQ
  have hgrad0 := rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) (hG2.mdifferentiableAt two_ne_zero) hmax
  rw [rgrad_mul (hφ.mdifferentiableAt two_ne_zero) (hQ.mdifferentiableAt two_ne_zero)] at hgrad0
  have hlap0 := rlap_nonpos_of_isLocalMax hG2 hmax
  rw [rlap_mul hφ hQ] at hlap0
  have hlam' : 0 ≤ lam + c / v₀ := add_nonneg hlam (div_nonneg hc hv₀.le)
  have key := cy_vector (n := (((4 * n : ℕ) : ℝ))) (by positivity) hφpos hφ1 hR cyC1_nonneg
    (cyC4_nonneg n (by positivity)) hlam' rfl hgrad0 hlap0 hboch' hgφ hΔφ
  refine key.trans ?_
  have hc4 : cyC4 n (lam * R ^ 2) ≤ cyC4 (4 * n) ((lam + c / v₀) * R ^ 2) := by
    unfold cyC4
    have := cyB_nonneg
    have h1 : lam * R ^ 2 ≤ (lam + c / v₀) * R ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [div_nonneg hc hv₀.le]) (sq_nonneg _)
    have h2 : (n : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    gcongr
  unfold cyConst
  gcongr

/-- **Cheng–Yau gradient estimate for `Δv = c`.** For `v ≥ v₀ > 0` smooth on `B_R(p)` with
`Δv = c ≥ 0` there and `Ric ≥ -λ`, `λ ≥ 0`:
`|∇v|² ≤ (cyConst (4n) ((λ + c/v₀)R²) / R² + 2c/v₀) · v²` on `B_{R/2}(p)`. -/
theorem chengYau_poisson [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (hRic : RicciGE n M (-lam))
    {p : M} {R c v₀ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hv₀ : 0 < v₀) {v : M → ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), v₀ ≤ v y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = c)
    {y : M} (hy : y ∈ eball p (ENNReal.ofReal (R / 2))) :
    ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ≤
      (cyConst (4 * n) ((lam + c / v₀) * R ^ 2) / R ^ 2 + 2 * (c / v₀)) * v y ^ 2 := by
  set U := eball p (ENNReal.ofReal R) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hvp : ∀ z ∈ U, 0 < v z := fun z hz ↦ hv₀.trans_le (hvpos z hz)
  have hvx : ∀ z ∈ U, CMDiffAt ∞ v z := fun z hz ↦ (hv z hz).contMDiffAt (hU.mem_nhds hz)
  have hR2 : 0 < R ^ 2 := by positivity
  set B := cyConst (4 * n) ((lam + c / v₀) * R ^ 2) / R ^ 2 + 2 * (c / v₀) with hB
  have hB0 : 0 ≤ cyConst (4 * n) ((lam + c / v₀) * R ^ 2) :=
    cyConst_nonneg _ (mul_nonneg (add_nonneg hlam (div_nonneg hc hv₀.le)) (sq_nonneg _))
  have hB1 : 0 ≤ 2 * (c / v₀) := by positivity
  set D : M → ℝ := fun z ↦ (edist p z).toReal with hD
  have hDc : Continuous D := continuous_edist_toReal p
  have hmemU : ∀ z, D z < R → z ∈ U := fun z hz ↦ by
    rw [hUdef, mem_eball', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hz
  have hmemB : ∀ z, z ∈ eball p (ENNReal.ofReal (R / 2)) → D z < R / 2 := fun z hz ↦ by
    rw [mem_eball'] at hz
    have := ENNReal.toReal_lt_toReal (edist_ne_top_of_connectedSpace p z) ENNReal.ofReal_ne_top
      |>.mpr hz
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set Q := cyQ n v with hQdef
  have hQc : ∀ z ∈ U, ContinuousAt Q z := fun z hz ↦ by
    have hf : CMDiffAt 3 (fun w ↦ Real.log (v w)) z :=
      (Real.contDiffAt_log.mpr (hvp z hz).ne').comp_contMDiffAt ((hvx z hz).of_le (by simp))
    have hg := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
    exact (contMDiffAt_inner_two hg hg).continuousAt
  set φ : M → ℝ := fun z ↦ cyCutR R (D z) with hφdef
  have hφc : Continuous φ := (contDiff_cyCutR R).continuous.comp hDc
  set G : M → ℝ := fun z ↦ φ z * Q z with hGdef
  set K := closedEBall p (ENNReal.ofReal (3 * R / 4)) with hKdef
  have hK : IsCompact K :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hKD : ∀ z ∈ K, D z ≤ 3 * R / 4 := fun z hz ↦ by
    rw [hKdef, mem_closedEBall'] at hz
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hKU : K ⊆ U := fun z hz ↦ hmemU z (by linarith [hKD z hz])
  have hGc : ContinuousOn G K := fun z hz ↦
    (hφc.continuousAt.mul (hQc z (hKU hz))).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmaxOn⟩ := hK.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGx₀ : G x₀ ≤ B := by
    by_cases hpos : 0 < G x₀
    · have hφ₀ : 0 < φ x₀ := by
        by_contra h
        have : φ x₀ = 0 := le_antisymm (not_lt.mp h) (cyCut_nonneg _)
        simp [hGdef, this] at hpos
      have hD₀ : D x₀ < 3 * R / 4 := by
        have := cyCut_pos_lt hφ₀
        rw [div_lt_iff₀ hR] at this
        linarith
      have hloc : ∀ᶠ z in 𝓝 x₀, z ∈ K := by
        filter_upwards [hDc.continuousAt.eventually (Iio_mem_nhds hD₀)] with z hz
        rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff (x := x₀) (laplacianComparisonBarrier hn) hn hlam hRic hR
      have hφ'x' : φ' x₀ = φ x₀ := hφ'x
      have hmax' : IsLocalMax (fun z ↦ φ' z * Q z) x₀ := by
        refine Filter.Eventually.mono (hloc.and hφ'le) fun z hz ↦ ?_
        have h1 : φ' z * Q z ≤ φ z * Q z := mul_le_mul_of_nonneg_right hz.2 (cyQ_nonneg v z)
        have h2 : φ z * Q z ≤ φ x₀ * Q x₀ := hmaxOn hz.1
        show φ' z * Q z ≤ φ' x₀ * Q x₀
        rw [hφ'x']
        linarith
      have hφ'pos : 0 < φ' x₀ := by rw [hφ'x']; exact hφ₀
      have hφ'1 : φ' x₀ ≤ 1 := by rw [hφ'x']; exact cyCut_le_one _
      rcases cy_maxPoint_poisson (by omega) hlam hRic hU hv hc hv₀ hvpos hΔ (hKU hx₀K) hφ'2
        hφ'pos hφ'1 hR hφ'g hφ'Δ hmax' with key | key
      · rw [hφ'x'] at key
        have : G x₀ ≤ cyConst (4 * n) ((lam + c / v₀) * R ^ 2) / R ^ 2 := by
          rw [le_div_iff₀ hR2]; exact key
        linarith
      · have h1 : G x₀ ≤ Q x₀ := by
          have := cyQ_nonneg (n := n) v x₀
          have h1 : φ x₀ ≤ 1 := cyCut_le_one _
          show φ x₀ * Q x₀ ≤ Q x₀
          nlinarith
        have : 0 ≤ cyConst (4 * n) ((lam + c / v₀) * R ^ 2) / R ^ 2 := div_nonneg hB0 hR2.le
        linarith
    · have : 0 ≤ cyConst (4 * n) ((lam + c / v₀) * R ^ 2) / R ^ 2 := div_nonneg hB0 hR2.le
      linarith [not_lt.mp hpos]
  have hyU : y ∈ U := hmemU y (by linarith [hmemB y hy])
  have hyK : y ∈ K := by
    rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p y)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hmemB y hy])
  have hφy : φ y = 1 := cyCut_eq_one (by rw [div_le_iff₀ hR]; linarith [hmemB y hy])
  have hQy : Q y ≤ B := by
    have := (hmaxOn hyK).trans hGx₀
    simpa [hGdef, hφy] using this
  have hvy := hvp y hyU
  rw [hQdef, cyQ_eq ((hvx y hyU).mdifferentiableAt (by simp)) hvy] at hQy
  have e : ‖rgrad (E := 𝔼 n) v y‖ ^ 2 = v y ^ 2 * ((v y)⁻¹ ^ 2 * ‖rgrad (E := 𝔼 n) v y‖ ^ 2) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hvy.ne', one_pow, one_mul]
  rw [e, mul_comm B]
  exact mul_le_mul_of_nonneg_left hQy (sq_nonneg _)

/-- **Gradient bound for solutions of `ΔU = c`** at the centre of a ball: `ΔU = c ≥ 0` and
`|U| ≤ A` on `B_s(x)`, `c s² ≤ A`, `Ric ≥ -κ`, `κ s² ≤ 1`: `|∇U(x)| ≤ cyPoissonConst n · A / s`. -/
theorem norm_rgrad_le_of_poisson [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {x : M} {s κ c A : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    (hκs : κ * s ^ 2 ≤ 1) (hRic : RicciGE n M (-κ)) (hc : 0 ≤ c) (hA : 0 < A)
    (hcA : c * s ^ 2 ≤ A) {U : M → ℝ}
    (hU : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ U (eball x (ENNReal.ofReal s)))
    (hΔ : ∀ y ∈ eball x (ENNReal.ofReal s), rlap (𝔼 n) U y = c)
    (hbd : ∀ y ∈ eball x (ENNReal.ofReal s), |U y| ≤ A) :
    ‖rgrad (E := 𝔼 n) U x‖ ≤ cyPoissonConst n * A / s := by
  set B := eball x (ENNReal.ofReal s) with hBdef
  have hBo : IsOpen B := Metric.isOpen_eball
  set v : M → ℝ := fun z ↦ U z + 2 * A with hvdef
  have hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v B := hU.add contMDiffOn_const
  have hvpos : ∀ z ∈ B, A ≤ v z := fun z hz ↦ by
    have := (abs_le.mp (hbd z hz)).1
    simp only [hvdef]; linarith
  have hvΔ : ∀ z ∈ B, rlap (𝔼 n) v z = c := fun z hz ↦ by
    rw [rlap_add_const_of_contMDiffAt _ (((hU z hz).contMDiffAt (hBo.mem_nhds hz)).of_le
      (by simp)), hΔ z hz]
  have hxB : x ∈ B := mem_eball_self (ENNReal.ofReal_pos.mpr hs)
  have hxx : x ∈ eball x (ENNReal.ofReal (s / 2)) := mem_eball_self (ENNReal.ofReal_pos.mpr
    (by positivity))
  have key := chengYau_poisson hn hκ hRic hs hc hA hv hvpos hvΔ hxx
  have hUx : MDiffAt U x := ((hU x hxB).contMDiffAt (hBo.mem_nhds hxB)).mdifferentiableAt
    (by simp)
  rw [show rgrad (E := 𝔼 n) v x = rgrad (E := 𝔼 n) U x from rgrad_add_const _ hUx] at key
  have hcA' : c / A ≤ 1 / s ^ 2 := by
    rw [div_le_div_iff₀ hA (by positivity)]; linarith
  have hμ : (κ + c / A) * s ^ 2 ≤ 2 := by
    have : c / A * s ^ 2 ≤ 1 := by
      calc c / A * s ^ 2 ≤ 1 / s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hcA' (sq_nonneg _)
        _ = 1 := by field_simp
    nlinarith
  have hC := cyConst_mono (4 * n) hμ
  have hC0 : 0 ≤ cyConst (4 * n) ((κ + c / A) * s ^ 2) :=
    cyConst_nonneg _ (mul_nonneg (add_nonneg hκ (div_nonneg hc hA.le)) (sq_nonneg _))
  have hvx : v x ≤ 3 * A := by
    have := (abs_le.mp (hbd x hxB)).2; simp only [hvdef]; linarith
  have hvx0 : 0 ≤ v x := hA.le.trans (hvpos x hxB)
  have hs2 : 0 < s ^ 2 := by positivity
  have hsq : ‖rgrad (E := 𝔼 n) U x‖ ^ 2 ≤ (cyPoissonConst n * A / s) ^ 2 := by
    have hK0 : 0 ≤ cyConst (4 * n) 2 + 2 := by linarith
    have e : (cyPoissonConst n * A / s) ^ 2 = 9 * (cyConst (4 * n) 2 + 2) * A ^ 2 / s ^ 2 := by
      unfold cyPoissonConst
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hK0]; ring
    rw [e]
    calc ‖rgrad (E := 𝔼 n) U x‖ ^ 2
        ≤ (cyConst (4 * n) ((κ + c / A) * s ^ 2) / s ^ 2 + 2 * (c / A)) * v x ^ 2 := key
      _ ≤ (cyConst (4 * n) 2 / s ^ 2 + 2 * (1 / s ^ 2)) * (3 * A) ^ 2 := by
          have : 0 ≤ cyConst (4 * n) 2 / s ^ 2 + 2 * (1 / s ^ 2) := by
            have := cyConst_nonneg (4 * n) (by norm_num : (0 : ℝ) ≤ 2); positivity
          gcongr
      _ = 9 * (cyConst (4 * n) 2 + 2) * A ^ 2 / s ^ 2 := by ring
  have hnn : 0 ≤ cyPoissonConst n * A / s :=
    div_nonneg (mul_nonneg (cyPoissonConst_nonneg n) hA.le) hs.le
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).mp hsq

end IntermediateCurvature
