module

public import RicciGeometry.Analysis.Harnack

/-!
# Cheng–Yau with a Ricci bound on a ball, reading (A): the core with a barrier hypothesis

Copies of the (B) proofs of `ChengYauLocal.lean` and `Harnack.lean` with

* (a) compactness of `B̄_a(p)` from `hcpt : IsCompact (closedEBall p (ofReal ρ))` (closed subset),
* (b) finiteness of `edist p ·` from membership in a ball (local continuity of `d(p, ·)`),
* (c) Calabi's barrier family as a hypothesis, written out (it is the body of
  `CalabiBarrierOn n M p ρ lam` of `ChengYauSharpCore.lean` and the conclusion of
  `calabiBarrierOn_of_isCompact`).

No `[CompleteSpace M]`, no `[ConnectedSpace M]`, no `[IsRiemannianManifold]`.  Internal results;
the barrier hypothesis is theorem-shaped.

* `exists_cy_barrier_cutoff_of_barrier`, `chengYau_on_of_barrier`;
* `gradient_estimate_eigen_closedEBall_of_barrier`, `gradient_estimate_eigen_of_barrier`
  (Corollary 11.2, `λ ≤ 0`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `d(p, ·).toReal` is continuous at a point at finite distance (no connectedness). -/
theorem continuousAt_edist_toReal {p x : M} (h : edist p x ≠ ⊤) :
    ContinuousAt (fun y : M ↦ (edist p y).toReal) x :=
  (ENNReal.continuousAt_toReal h).comp (continuous_const.edist continuous_id).continuousAt

/-- Near a point at finite distance from `p`, all distances to `p` are finite. -/
theorem eventually_edist_ne_top {p x : M} (h : edist p x ≠ ⊤) :
    ∀ᶠ y in 𝓝 x, edist p y ≠ ⊤ :=
  (continuous_const.edist continuous_id).continuousAt.eventually
    (ENNReal.isOpen_ne_top.mem_nhds h)

/-- The barrier cutoff at a point `x ∈ B_R(p)`, Calabi's barrier family as hypothesis. -/
theorem exists_cy_barrier_cutoff_of_barrier (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p x : M}
    {R : ℝ} (hR : 0 < R)
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal R → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η)
    (hx : edist p x < ENNReal.ofReal R) :
    ∃ φ : M → ℝ, CMDiffAt 2 φ x ∧ φ x = cyCutR R (edist p x).toReal ∧
      (∀ᶠ y in 𝓝 x, φ y ≤ cyCutR R (edist p y).toReal) ∧
      ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ cyC1 * φ x / R ^ 2 ∧
      -(cyC4 n (lam * R ^ 2) / R ^ 2) ≤ rlap (𝔼 n) φ x := by
  have hB := cyB_nonneg
  have hR2 : 0 < R ^ 2 := by positivity
  have hc4 : 0 ≤ cyC4 n (lam * R ^ 2) := cyC4_nonneg n (by positivity)
  set D : M → ℝ := fun y ↦ (edist p y).toReal with hD
  have hxtop : edist p x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
  have hDc : ContinuousAt D x := continuousAt_edist_toReal hxtop
  by_cases hA : D x < R / 2
  · have hev : ∀ᶠ y in 𝓝 x, D y < R / 2 := hDc.eventually (Iio_mem_nhds hA)
    have h1 : ∀ y, D y < R / 2 → cyCutR R (D y) = 1 := fun y hy ↦ by
      refine cyCut_eq_one ?_
      rw [div_le_iff₀ hR]; linarith
    refine ⟨fun _ ↦ 1, contMDiffAt_const, (h1 x hA).symm, ?_, ?_, ?_⟩
    · filter_upwards [hev] with y hy
      exact (h1 y hy).ge
    · have h0 : (0 : ℝ) ≤ cyC1 * 1 / R ^ 2 := div_nonneg (by simpa using cyC1_nonneg) hR2.le
      rw [rgrad_const, norm_zero]
      simpa using h0
    · rw [rlap_const]
      have : 0 ≤ cyC4 n (lam * R ^ 2) / R ^ 2 := div_nonneg hc4 hR2.le
      linarith
  · have hDx : R / 2 ≤ D x := not_lt.mp hA
    have hDpos : 0 < D x := by linarith
    have hxp : x ≠ p := by
      rintro rfl
      simp [hD] at hDpos
    obtain ⟨β, hβ, hβge, hβx, hβg, hβΔ⟩ := hbar x hxp hx (1 / R) (by positivity)
    have hψ : ContDiffAt ℝ 2 (cyCutR R) (β x) :=
      (contDiff_cyCutR R).contDiffAt.of_le (by simp)
    refine ⟨fun y ↦ cyCutR R (β y), hψ.comp_contMDiffAt hβ,
      (by rw [hβx] : cyCutR R (β x) = cyCutR R (edist p x).toReal), ?_, ?_, ?_⟩
    · filter_upwards [hβge] with y hy
      exact antitone_cyCutR hR hy
    · obtain ⟨-, hsq, -, -⟩ := cyCut_deriv_bounds (β x / R)
      rw [rgrad_comp (hψ.differentiableAt two_ne_zero) (hβ.mdifferentiableAt two_ne_zero),
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, deriv_cyCutR_apply]
      have hg2 : ‖rgrad (E := 𝔼 n) β x‖ ^ 2 ≤ 1 := by
        have := norm_nonneg (rgrad (E := 𝔼 n) β x)
        nlinarith
      have e : (deriv cyCut (β x / R) / R) ^ 2 = deriv cyCut (β x / R) ^ 2 / R ^ 2 := by
        rw [div_pow]
      rw [e]
      calc deriv cyCut (β x / R) ^ 2 / R ^ 2 * ‖rgrad (E := 𝔼 n) β x‖ ^ 2
          ≤ deriv cyCut (β x / R) ^ 2 / R ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hg2 (by positivity)
        _ ≤ 4 * cyB ^ 2 * cyCut (β x / R) / R ^ 2 := by
            rw [mul_one]; exact div_le_div_of_nonneg_right hsq hR2.le
        _ = cyC1 * cyCutR R (β x) / R ^ 2 := rfl
    · obtain ⟨hneg, -, hdd, habs⟩ := cyCut_deriv_bounds (β x / R)
      rw [rlap_comp hψ hβ, deriv_deriv_cyCutR, deriv_cyCutR_apply, real_inner_self_eq_norm_sq]
      set s := β x / R
      set N := ‖rgrad (E := 𝔼 n) β x‖ ^ 2 with hN
      have hN0 : 0 ≤ N := sq_nonneg _
      have hN1 : N ≤ 1 := by
        have := norm_nonneg (rgrad (E := 𝔼 n) β x)
        nlinarith
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      set A := ((n : ℝ) - 1) / D x + √(((n : ℝ) - 1) * lam) + 1 / R with hAdef
      have hA0 : 0 ≤ A := add_nonneg (add_nonneg (div_nonneg hn1 hDpos.le) (Real.sqrt_nonneg _))
        (by positivity)
      have hAR : A * R ≤ 3 * n + lam * R ^ 2 := by
        have h1 : ((n : ℝ) - 1) / D x * R ≤ 2 * ((n : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
          nlinarith
        have h2 : √(((n : ℝ) - 1) * lam) * R ≤ (((n : ℝ) - 1) + lam * R ^ 2) / 2 := by
          have := sqrt_le_of_amgm hn1 hlam hR
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith
        have h3 : 1 / R * R = 1 := by field_simp
        have e : A * R = ((n : ℝ) - 1) / D x * R + √(((n : ℝ) - 1) * lam) * R + 1 / R * R := by
          rw [hAdef]; ring
        rw [e, h3]
        have hμ0 : 0 ≤ lam * R ^ 2 := by positivity
        linarith
      have t1 : -(2 * cyB) * A / R ≤ deriv cyCut s / R * rlap (𝔼 n) β x := by
        have hd : deriv cyCut s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hR.le
        have k1 : deriv cyCut s / R * A ≤ deriv cyCut s / R * rlap (𝔼 n) β x :=
          mul_le_mul_of_nonpos_left hβΔ hd
        have k2 : -(2 * cyB) / R * A ≤ deriv cyCut s / R * A := by
          refine mul_le_mul_of_nonneg_right ?_ hA0
          exact div_le_div_of_nonneg_right (neg_le_of_abs_le habs) hR.le
        have e : -(2 * cyB) * A / R = -(2 * cyB) / R * A := by ring
        linarith
      have t2 : -(2 * cyB) / R ^ 2 ≤ deriv (deriv cyCut) s / R ^ 2 * N := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hR2.le
        nlinarith
      have t3 : -(2 * cyB) * (3 * n + lam * R ^ 2) / R ^ 2 ≤ -(2 * cyB) * A / R := by
        have e : -(2 * cyB) * A / R = -(2 * cyB) * (A * R) / R ^ 2 := by
          have hR0 : R ≠ 0 := hR.ne'
          field_simp
        rw [e]
        refine div_le_div_of_nonneg_right ?_ hR2.le
        have : (2 * cyB) * (A * R) ≤ (2 * cyB) * (3 * n + lam * R ^ 2) :=
          mul_le_mul_of_nonneg_left hAR (by positivity)
        linarith
      have e : -(cyC4 n (lam * R ^ 2) / R ^ 2) =
          -(2 * cyB) * (3 * n + lam * R ^ 2) / R ^ 2 + -(2 * cyB) / R ^ 2 := by
        unfold cyC4; ring
      rw [e]
      linarith

/-- **Cheng–Yau, Ricci bound on the ball, `Δv = c v` with `c ≤ 0`, reading (A) core.**
`chengYau_on` with `hcpt : IsCompact B̄_R(p)` and Calabi's barrier family (`ρ = R`) as hypotheses
instead of `[CompleteSpace M] [ConnectedSpace M]`. -/
theorem chengYau_on_of_barrier (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {R : ℝ}
    (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal R)))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal R → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-lam)) {c : ℝ} (hc : c ≤ 0)
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = c * v y)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal (R / 2))) :
    ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ≤ cyConst n (lam * R ^ 2) / R ^ 2 * v y ^ 2 := by
  set U := eball p (ENNReal.ofReal R) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hvx : ∀ z ∈ U, CMDiffAt ∞ v z := fun z hz ↦ (hv z hz).contMDiffAt (hU.mem_nhds hz)
  have hR2 : 0 < R ^ 2 := by positivity
  have hC : 0 ≤ cyConst n (lam * R ^ 2) := cyConst_nonneg n (by positivity)
  set D : M → ℝ := fun z ↦ (edist p z).toReal with hD
  set Q := cyQ n v with hQdef
  have hQc : ∀ z ∈ U, ContinuousAt Q z := fun z hz ↦ by
    have hf : CMDiffAt 3 (fun w ↦ Real.log (v w)) z :=
      (Real.contDiffAt_log.mpr (hvpos z hz).ne').comp_contMDiffAt
        ((hvx z hz).of_le (by simp))
    have hg := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
    exact (contMDiffAt_inner_two hg hg).continuousAt
  set φ : M → ℝ := fun z ↦ cyCutR R (D z) with hφdef
  set G : M → ℝ := fun z ↦ φ z * Q z with hGdef
  set K := closedEBall p (ENNReal.ofReal (3 * R / 4)) with hKdef
  have h34 : ENNReal.ofReal (3 * R / 4) < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith)
  have hK : IsCompact K :=
    hcpt.of_isClosed_subset isClosed_closedEBall
      (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)))
  have hKU : K ⊆ U := fun z hz ↦ mem_eball'.mpr (lt_of_le_of_lt (mem_closedEBall'.mp hz) h34)
  have hKtop : ∀ z ∈ K, edist p z ≠ ⊤ := fun z hz ↦
    ((mem_eball'.mp (hKU hz)).trans ENNReal.ofReal_lt_top).ne
  have hDc : ∀ z ∈ K, ContinuousAt D z := fun z hz ↦ continuousAt_edist_toReal (hKtop z hz)
  have hGc : ContinuousOn G K := fun z hz ↦
    (((contDiff_cyCutR R).continuous.continuousAt.comp (hDc z hz)).mul
      (hQc z (hKU hz))).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmaxOn⟩ := hK.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGx₀ : G x₀ ≤ cyConst n (lam * R ^ 2) / R ^ 2 := by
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
        filter_upwards [(hDc x₀ hx₀K).eventually (Iio_mem_nhds hD₀),
          eventually_edist_ne_top (hKtop x₀ hx₀K)] with z hz hzt
        rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal hzt]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      have hx₀U : edist p x₀ < ENNReal.ofReal R := mem_eball'.mp (hKU hx₀K)
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff_of_barrier hn hlam hR hbar hx₀U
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
      have key := cy_maxPoint_on (by omega) hlam hU hRic hv hvpos hc hΔ (hKU hx₀K) hφ'2 hφ'pos
        hφ'1 hR cyC1_nonneg (cyC4_nonneg n (by positivity)) hφ'g hφ'Δ hmax'
      rw [hφ'x'] at key
      rw [le_div_iff₀ hR2]
      exact key
    · exact (not_lt.mp hpos).trans (div_nonneg hC hR2.le)
  have hyK : y ∈ K :=
    mem_closedEBall'.mpr ((mem_closedEBall'.mp hy).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
  have hyU : y ∈ U := hKU hyK
  have hφy : φ y = 1 := by
    refine cyCut_eq_one ?_
    have h1 : D y ≤ R / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_closedEBall'.mp hy)
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [div_le_iff₀ hR]; linarith
  have hQy : Q y ≤ cyConst n (lam * R ^ 2) / R ^ 2 := by
    have := (hmaxOn hyK).trans hGx₀
    simpa [hGdef, hφy] using this
  have hvy := hvpos y hyU
  rw [hQdef, cyQ_eq ((hvx y hyU).mdifferentiableAt (by simp)) hvy] at hQy
  have e : ‖rgrad (E := 𝔼 n) v y‖ ^ 2 = v y ^ 2 * ((v y)⁻¹ ^ 2 * ‖rgrad (E := 𝔼 n) v y‖ ^ 2) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hvy.ne', one_pow, one_mul]
  rw [e, mul_comm (cyConst n (lam * R ^ 2) / R ^ 2)]
  exact mul_le_mul_of_nonneg_left hQy (sq_nonneg _)

/-- The gradient bound on the **closed** ball `B̄_R(p)` (Corollary 11.2, `λ ≤ 0`; used for
Theorem 11.3), reading (A) core: `hcpt` at radius `2R` and the barrier family at `ρ = 2R`,
`lam = (n - 1) k`. -/
theorem gradient_estimate_eigen_closedEBall_of_barrier (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M}
    {R : ℝ} (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal (2 * R) → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal +
          √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} (hlam : lam ≤ 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    ‖rgrad (E := 𝔼 n) u y‖ ≤ cyLocalConst n * (1 / R + √k) * u y := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hy' : y ∈ closedEBall p (ENNReal.ofReal (2 * R / 2)) := by
    rwa [show 2 * R / 2 = R by ring]
  have key := chengYau_on_of_barrier hn (mul_nonneg hn1 hk) (by positivity) hcpt hbar hRic hlam hu
    hpos hΔ hy'
  have hyU : y ∈ eball p (ENNReal.ofReal (2 * R)) :=
    mem_eball'.mpr (lt_of_le_of_lt (mem_closedEBall'.mp hy)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have hX : 0 ≤ cyLocalConst n * (1 / R + √k) * u y := by
    have := cyLocalConst_pos n
    have := hpos y hyU
    positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hX two_ne_zero).mp ?_
  calc ‖rgrad (E := 𝔼 n) u y‖ ^ 2
      ≤ cyConst n (((n : ℝ) - 1) * k * (2 * R) ^ 2) / (2 * R) ^ 2 * u y ^ 2 := key
    _ ≤ (cyLocalConst n * (1 / R + √k)) ^ 2 * u y ^ 2 :=
        mul_le_mul_of_nonneg_right (cyConst_div_le_sq n hn hk hR) (sq_nonneg _)
    _ = (cyLocalConst n * (1 / R + √k) * u y) ^ 2 := by ring

/-- **Corollary 11.2, case `λ ≤ 0`, reading (A) core** (the literal §2.1 conclusion). -/
theorem gradient_estimate_eigen_of_barrier (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ}
    (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal (2 * R) → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal +
          √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} (hlam : lam ≤ 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) u y‖ ≤ cyLocalConst n * (1 / R + √k) * u y :=
  fun _ hy ↦ gradient_estimate_eigen_closedEBall_of_barrier hn hk hR hcpt hbar hRic hlam hu hpos
    hΔ (eball_subset_closedEBall hy)

end RicciGeometry
