module

public import IntermediateCurvature.Analysis.ChengYau

/-!
# The Cheng–Yau gradient estimate on a Riemannian manifold (conditional)

See `Analysis/ChengYau.lean` for the scalar and vector algebra.

* `LaplacianComparisonBarrier n M`: the barrier (Calabi) form of the Laplacian comparison for the
  distance function — the only outstanding premise.
* `cy_maxPoint`: the estimate `φQ R² ≤ n(n c₁ + 2c₁ + c₄ + 2λR²)` at a local maximum of `φQ`,
  `Q = |∇ log v|²`, for `v > 0` harmonic near the point.
* `exists_cy_barrier_cutoff`: the cutoff `ψ(d_p/R)` admits, at each point where it is positive, a
  `C²` lower barrier with the required gradient and Laplacian bounds.
* **`chengYau_of_laplacianComparisonBarrier`**, **`norm_rgrad_le_of_laplacianComparisonBarrier`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- **Laplacian comparison for the distance function, barrier (Calabi) form.** Under
`Ric ≥ -λ` (`λ ≥ 0`), for all `p ≠ x` at finite distance and every `η > 0` there is a function
`β`, `C²` at `x`, with `β ≥ d(p, ·)` near `x`, `β x = d(p, x)`, `|∇β(x)| ≤ 1` and
`Δβ(x) ≤ (n-1)/d(p,x) + √((n-1)λ) + η`.

Caveat: the `Prop` does not mention completeness and it is **false for some
incomplete `M`** (e.g. a slit plane). It holds for complete `M`: the discharge
`laplacianComparisonBarrier` assumes `[CompleteSpace M]`, as do all consumers. -/
def LaplacianComparisonBarrier (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] :
    Prop :=
  ∀ lam : ℝ, 0 ≤ lam → RicciGE n M (-lam) → ∀ p x : M, x ≠ p → edist p x ≠ ⊤ →
    ∀ η : ℝ, 0 < η → ∃ β : M → ℝ, CMDiffAt 2 β x ∧
      (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
      ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
      rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### Elementary facts -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  in
theorem rgrad_const (c : ℝ) (y : M) : rgrad (E := 𝔼 n) (fun _ : M ↦ c) y = 0 := by
  refine (eq_rgrad_iff.2 fun v ↦ ?_).symm
  rw [inner_zero_left, mvfderiv_const]
  rfl

theorem rlap_const (c : ℝ) (x : M) : rlap (𝔼 n) (fun _ : M ↦ c) x = 0 := by
  have h0 : rgrad (E := 𝔼 n) (fun _ : M ↦ c) = 0 := funext fun y ↦ rgrad_const c y
  rw [rlap_eq, h0, rdiv, CovariantDerivative.zero]
  simp

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  in
theorem rgrad_add_const {u : M → ℝ} (c : ℝ) {y : M} (hu : MDiffAt u y) :
    rgrad (E := 𝔼 n) (fun z ↦ u z + c) y = rgrad (E := 𝔼 n) u y := by
  refine (eq_rgrad_iff.2 fun v ↦ ?_).symm
  rw [inner_rgrad, mvfderiv_fun_add hu mdifferentiableAt_const, mvfderiv_const]
  simp

variable (n) in
/-- `Q = |∇ log v|²`. -/
def cyQ (v : M → ℝ) (y : M) : ℝ :=
  ⟪rgrad (E := 𝔼 n) (fun z ↦ Real.log (v z)) y, rgrad (E := 𝔼 n) (fun z ↦ Real.log (v z)) y⟫

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  in
theorem cyQ_nonneg (v : M → ℝ) (y : M) : 0 ≤ cyQ n v y := real_inner_self_nonneg

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  in
theorem cyQ_eq {v : M → ℝ} {y : M} (hv : MDiffAt v y) (hpos : 0 < v y) :
    cyQ n v y = ((v y)⁻¹) ^ 2 * ‖rgrad (E := 𝔼 n) v y‖ ^ 2 := by
  rw [cyQ, rgrad_comp (Real.differentiableAt_log hpos.ne') hv, Real.deriv_log,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- For `v > 0` harmonic at `y`: `Δ log v = -|∇ log v|²`. -/
theorem rlap_log {v : M → ℝ} {y : M} (hv : CMDiffAt 2 v y) (hpos : 0 < v y)
    (hharm : rlap (𝔼 n) v y = 0) :
    rlap (𝔼 n) (fun z ↦ Real.log (v z)) y = -cyQ n v y := by
  rw [rlap_comp (Real.contDiffAt_log.mpr hpos.ne') hv, hharm,
    cyQ_eq (hv.mdifferentiableAt two_ne_zero) hpos, real_inner_self_eq_norm_sq]
  simp only [Real.deriv_log', deriv_inv']
  ring

/-! ### The estimate at a maximum point -/

/-- **Cheng–Yau at a maximum point.** -/
theorem cy_maxPoint (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) (hRic : RicciGE n M (-lam))
    {U : Set M} (hU : IsOpen U) {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U)
    (hvpos : ∀ y ∈ U, 0 < v y) (hharm : ∀ y ∈ U, rlap (𝔼 n) v y = 0)
    {x : M} (hx : x ∈ U) {φ : M → ℝ} (hφ : CMDiffAt 2 φ x) (hφpos : 0 < φ x) (hφ1 : φ x ≤ 1)
    {R c₁ c₄ : ℝ} (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄)
    (hgφ : ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ c₁ * φ x / R ^ 2)
    (hΔφ : -(c₄ / R ^ 2) ≤ rlap (𝔼 n) φ x)
    (hmax : IsLocalMax (fun y ↦ φ y * cyQ n v y) x) :
    φ x * cyQ n v x * R ^ 2 ≤ n * (n * c₁ + 2 * c₁ + c₄ + 2 * (lam * R ^ 2)) := by
  have hvx : ∀ y ∈ U, CMDiffAt ∞ v y := fun y hy ↦ (hv y hy).contMDiffAt (hU.mem_nhds hy)
  set f : M → ℝ := fun z ↦ Real.log (v z) with hfdef
  have hf : CMDiffAt 3 f x :=
    (Real.contDiffAt_log.mpr (hvpos x hx).ne').comp_contMDiffAt
      ((hvx x hx).of_le (by simp))
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
  have hQ : CMDiffAt 2 (cyQ n v) x := contMDiffAt_inner_two hgf hgf
  have hlapf : rlap (𝔼 n) f =ᶠ[𝓝 x] fun y ↦ -cyQ n v y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact rlap_log ((hvx y hy).of_le (by simp)) (hvpos y hy) (hharm y hy)
  have hΔf : rlap (𝔼 n) f x = -cyQ n v x := hlapf.self_of_nhds
  have hgΔf : rgrad (E := 𝔼 n) (rlap (𝔼 n) f) x = -rgrad (E := 𝔼 n) (cyQ n v) x := by
    rw [rgrad_congr hlapf, rgrad_neg]
  have hboch := rlap_inner_rgrad_self_ge hn hRic hf
  rw [hΔf, hgΔf, inner_neg_right, neg_sq, ← real_inner_self_eq_norm_sq] at hboch
  have hboch' : 2 / (n : ℝ) * cyQ n v x ^ 2 -
      2 * ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) (cyQ n v) x⟫ - 2 * lam * cyQ n v x ≤
      rlap (𝔼 n) (cyQ n v) x := by
    have e : ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) f x⟫ = cyQ n v x := rfl
    rw [e] at hboch
    have e2 : rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) x =
        rlap (𝔼 n) (cyQ n v) x := rfl
    rw [e2] at hboch
    linarith
  have hG2 : CMDiffAt 2 (fun y ↦ φ y * cyQ n v y) x := hφ.mul hQ
  have hgrad0 := rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) (hG2.mdifferentiableAt two_ne_zero) hmax
  rw [rgrad_mul (hφ.mdifferentiableAt two_ne_zero) (hQ.mdifferentiableAt two_ne_zero)] at hgrad0
  have hlap0 := rlap_nonpos_of_isLocalMax hG2 hmax
  rw [rlap_mul hφ hQ] at hlap0
  exact cy_vector (n := (n : ℝ)) (by exact_mod_cast hn) hφpos hφ1 hR hc₁ hc₄ hlam rfl hgrad0
    hlap0 hboch' hgφ hΔφ

/-! ### The cutoff at a maximum point -/

lemma antitone_cyCutR {R : ℝ} (hR : 0 < R) : Antitone (cyCutR R) := fun _ _ hab ↦
  antitone_cyCut (div_le_div_of_nonneg_right hab hR.le)

lemma continuous_edist_toReal [ConnectedSpace M] (p : M) :
    Continuous fun y : M ↦ (edist p y).toReal :=
  ENNReal.continuousOn_toReal.comp_continuous (continuous_const.edist continuous_id)
    fun y ↦ edist_ne_top_of_connectedSpace p y

/-- `√((n-1)λ) ≤ ((n-1) + λR²)/(2R)`. -/
lemma sqrt_le_of_amgm {a lam R : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hR : 0 < R) :
    √(a * lam) ≤ (a + lam * R ^ 2) / (2 * R) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - lam * R ^ 2)]

/-- The barrier cutoff at a point where `ψ(d_p/R) > 0`. -/
theorem exists_cy_barrier_cutoff [ConnectedSpace M] (hLC : LaplacianComparisonBarrier n M)
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (hRic : RicciGE n M (-lam)) {p x : M} {R : ℝ}
    (hR : 0 < R) :
    ∃ φ : M → ℝ, CMDiffAt 2 φ x ∧ φ x = cyCutR R (edist p x).toReal ∧
      (∀ᶠ y in 𝓝 x, φ y ≤ cyCutR R (edist p y).toReal) ∧
      ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ cyC1 * φ x / R ^ 2 ∧
      -(cyC4 n (lam * R ^ 2) / R ^ 2) ≤ rlap (𝔼 n) φ x := by
  have hB := cyB_nonneg
  have hR2 : 0 < R ^ 2 := by positivity
  have hc4 : 0 ≤ cyC4 n (lam * R ^ 2) := cyC4_nonneg n (by positivity)
  set D : M → ℝ := fun y ↦ (edist p y).toReal with hD
  have hDc : Continuous D := continuous_edist_toReal p
  by_cases hA : D x < R / 2
  · -- near `p`: the constant function `1`
    have hev : ∀ᶠ y in 𝓝 x, D y < R / 2 := hDc.continuousAt.eventually (Iio_mem_nhds hA)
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
  · -- Calabi barrier
    have hDx : R / 2 ≤ D x := not_lt.mp hA
    have hDpos : 0 < D x := by linarith
    have hxp : x ≠ p := by
      rintro rfl
      simp [hD] at hDpos
    obtain ⟨β, hβ, hβge, hβx, hβg, hβΔ⟩ := hLC lam hlam hRic p x hxp
      (edist_ne_top_of_connectedSpace p x) (1 / R) (by positivity)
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
      -- `A R ≤ 3n + λR²`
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
      -- the two terms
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

/-! ### The estimate -/

/-- **Cheng–Yau gradient estimate** (conditional on `LaplacianComparisonBarrier`). For `v > 0`
smooth and harmonic on `B_R(p)` and `Ric ≥ -λ`, `λ ≥ 0`:
`|∇v|² ≤ cyConst n (λR²) / R² · v²` on `B_{R/2}(p)`. -/
theorem chengYau_of_laplacianComparisonBarrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [ConnectedSpace M] [CompleteSpace M] (hLC : LaplacianComparisonBarrier n M) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) (hRic : RicciGE n M (-lam)) {p : M} {R : ℝ} (hR : 0 < R)
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = 0)
    {y : M} (hy : y ∈ eball p (ENNReal.ofReal (R / 2))) :
    ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ≤ cyConst n (lam * R ^ 2) / R ^ 2 * v y ^ 2 := by
  set U := eball p (ENNReal.ofReal R) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hvx : ∀ z ∈ U, CMDiffAt ∞ v z := fun z hz ↦ (hv z hz).contMDiffAt (hU.mem_nhds hz)
  have hR2 : 0 < R ^ 2 := by positivity
  have hC : 0 ≤ cyConst n (lam * R ^ 2) := cyConst_nonneg n (by positivity)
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
      (Real.contDiffAt_log.mpr (hvpos z hz).ne').comp_contMDiffAt
        ((hvx z hz).of_le (by simp))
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
  -- the bound at the maximum point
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
        filter_upwards [hDc.continuousAt.eventually (Iio_mem_nhds hD₀)] with z hz
        rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff (x := x₀) hLC hn hlam hRic hR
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
      have key := cy_maxPoint (by omega) hlam hRic hU hv hvpos hharm (hKU hx₀K) hφ'2 hφ'pos
        hφ'1 hR cyC1_nonneg (cyC4_nonneg n (by positivity)) hφ'g hφ'Δ hmax'
      rw [hφ'x'] at key
      rw [le_div_iff₀ hR2]
      exact key
    · exact (not_lt.mp hpos).trans (div_nonneg hC hR2.le)
  -- conclusion at `y`
  have hyU : y ∈ U := hmemU y (by linarith [hmemB y hy])
  have hyK : y ∈ K := by
    rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p y)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hmemB y hy])
  have hφy : φ y = 1 := cyCut_eq_one (by rw [div_le_iff₀ hR]; linarith [hmemB y hy])
  have hQy : Q y ≤ cyConst n (lam * R ^ 2) / R ^ 2 := by
    have := (hmaxOn hyK).trans hGx₀
    simpa [hGdef, hφy] using this
  have hvy := hvpos y hyU
  rw [hQdef, cyQ_eq ((hvx y hyU).mdifferentiableAt (by simp)) hvy] at hQy
  have e : ‖rgrad (E := 𝔼 n) v y‖ ^ 2 = v y ^ 2 * ((v y)⁻¹ ^ 2 * ‖rgrad (E := 𝔼 n) v y‖ ^ 2) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hvy.ne', one_pow, one_mul]
  rw [e, mul_comm (cyConst n (lam * R ^ 2) / R ^ 2)]
  exact mul_le_mul_of_nonneg_left hQy (sq_nonneg _)

/-- **Gradient bound for bounded harmonic functions** (conditional on
`LaplacianComparisonBarrier`): `u` smooth and harmonic on `B_{4r}(x)`, `|u| ≤ L r` there,
`Ric ≥ -ε/r²` with `0 ≤ ε ≤ 1`: `|∇u| ≤ cyGradConst n L` on `B_{2r}(x)`. -/
theorem norm_rgrad_le_of_laplacianComparisonBarrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [ConnectedSpace M] [CompleteSpace M] (hLC : LaplacianComparisonBarrier n M) (hn : 1 ≤ n)
    {x : M} {r ε L : ℝ} (hr : 0 < r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball x (ENNReal.ofReal (4 * r))))
    (hharm : ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) u y = 0)
    (hbd : ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), |u y| ≤ L * r) :
    ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) u y‖ ≤ cyGradConst n L := by
  intro y hy
  set c := (L + 1) * r with hc
  set v : M → ℝ := fun z ↦ u z + c with hvdef
  have hsub : eball y (ENNReal.ofReal (2 * r)) ⊆ eball x (ENNReal.ofReal (4 * r)) := by
    intro z hz
    rw [mem_eball] at hy hz ⊢
    calc edist z x ≤ edist z y + edist y x := edist_triangle _ _ _
      _ < ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hz hy
      _ = ENNReal.ofReal (4 * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hU : IsOpen (eball x (ENNReal.ofReal (4 * r))) := Metric.isOpen_eball
  have hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball y (ENNReal.ofReal (2 * r))) :=
    (hu.add contMDiffOn_const).mono hsub
  have hvpos : ∀ z ∈ eball y (ENNReal.ofReal (2 * r)), 0 < v z := fun z hz ↦ by
    have := (abs_le.mp (hbd z (hsub hz))).1
    simp only [hvdef, hc]
    nlinarith
  have hvharm : ∀ z ∈ eball y (ENNReal.ofReal (2 * r)), rlap (𝔼 n) v z = 0 := fun z hz ↦ by
    have huz : CMDiffAt 2 u z :=
      ((hu z (hsub hz)).contMDiffAt (hU.mem_nhds (hsub hz))).of_le (by simp)
    -- `Δ(u + c) = Δu` through the gradient
    have hgr : rgrad (E := 𝔼 n) v =ᶠ[𝓝 z] rgrad (E := 𝔼 n) u := by
      filter_upwards [eventually_mdifferentiableAt huz] with w hw
      exact rgrad_add_const c hw
    have hG := mdifferentiableAt_rgrad (E := 𝔼 n) huz
    rw [rlap_eq, rdiv_congr (hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)) hG hgr,
      ← rlap_eq, hharm z (hsub hz)]
  have hyy : y ∈ eball y (ENNReal.ofReal (2 * r / 2)) := by
    rw [mem_eball, edist_self]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have key := chengYau_of_laplacianComparisonBarrier hLC hn (lam := ε / r ^ 2) (by positivity)
    hRic (by positivity) hv hvpos hvharm hyy
  have hyx : y ∈ eball x (ENNReal.ofReal (4 * r)) := hsub (mem_eball_self (by positivity))
  have huy : MDiffAt u y :=
    ((hu y hyx).contMDiffAt (hU.mem_nhds hyx)).mdifferentiableAt (by simp)
  rw [show rgrad (E := 𝔼 n) v y = rgrad (E := 𝔼 n) u y from rgrad_add_const c huy] at key
  have hμ : ε / r ^ 2 * (2 * r) ^ 2 = 4 * ε := by
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    ring
  rw [hμ] at key
  have hv0 : 0 < v y := hvpos y (mem_eball_self (by positivity))
  have hvle : v y ≤ (2 * L + 1) * r := by
    have := (abs_le.mp (hbd y hyx)).2
    simp only [hvdef, hc]
    nlinarith
  have hCm : cyConst n (4 * ε) ≤ cyConst n 4 := cyConst_mono n (by linarith)
  have hC0 : 0 ≤ cyConst n (4 * ε) := cyConst_nonneg n (by positivity)
  have hsq : ‖rgrad (E := 𝔼 n) u y‖ ^ 2 ≤ ((2 * L + 1) * √(cyConst n 4) / 2) ^ 2 := by
    have hs : √(cyConst n 4) ^ 2 = cyConst n 4 := Real.sq_sqrt (hC0.trans hCm)
    calc ‖rgrad (E := 𝔼 n) u y‖ ^ 2 ≤ cyConst n (4 * ε) / (2 * r) ^ 2 * v y ^ 2 := key
      _ ≤ cyConst n 4 / (2 * r) ^ 2 * ((2 * L + 1) * r) ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hCm (by positivity))
            (pow_le_pow_left₀ hv0.le hvle 2) (sq_nonneg _)
            (div_nonneg (hC0.trans hCm) (by positivity))
      _ = ((2 * L + 1) * √(cyConst n 4) / 2) ^ 2 := by
          have e : ((2 * L + 1) * √(cyConst n 4) / 2) ^ 2 =
              (2 * L + 1) ^ 2 * √(cyConst n 4) ^ 2 / 4 := by ring
          rw [e, hs, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
          ring
  have hnn : 0 ≤ (2 * L + 1) * √(cyConst n 4) / 2 := by positivity
  rw [cyGradConst]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).mp hsq

end IntermediateCurvature
