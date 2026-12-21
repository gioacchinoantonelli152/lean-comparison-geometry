module

public import RicciGeometry.Analysis.ChengYauLocal
public import RicciGeometry.Analysis.MeanValue

/-!
# Theorem 11.1 (general Cheng–Yau, `Δu = K(u)`) and Corollary 11.2, reading (B)

Lecture notes, Theorem 11.1 (p. 59, sketch pp. 59–60) and Corollary 11.2 (p. 60), in the
intermediate reading (B): `M` complete (not necessarily connected), the
Ricci bound `Ric ≥ −(n − 1)k`, `k ≥ 0`, on `B_{2R}(p)` only; the constant `C(n)` is existential
("12n is enough" is not formalized). Here `C(n) = cyGenConst n`, an explicit
(but non-numerical: it contains the source project's cutoff bound `cyB`) function of `n`.

Readings: `A`, `B` are real upper bounds of `(K(u)/u)₊` and `(K(u)/u − K′(u))₊` on `B_{2R}(p)`
(the sup is the least such bound), `K′ = deriv K`; `K ∈ C¹([0, ∞))` is
`ContDiffOn ℝ 1 K (Ici 0)`; `|∇ log u|` is `‖rgrad (log ∘ u)‖`.

Proof (the notes' sketch, with the source project's cutoff `ψ(d_p/R)` and Calabi's trick in place
of `h = a² − r²`, which is allowed since the constant is not explicit): `f = log u`,
`w = |∇f|²`, `F = K(u)/u`, `Δf = F − w`, `⟪∇f, ∇F⟫ = (K′(u) − K(u)/u) w ≥ −B w`; at a maximum
point of `φ w` either `w ≤ 2A`, or `(w − F)² ≥ w²/4` and Bochner gives
`Δw ≥ w²/(2n) − 2(B + (n − 1)k) w − 2⟪∇f, ∇w⟫`, i.e. the classical inequality with `n` replaced by
`4n` and `λ` by `D = B + (n − 1)k`, which `cy_vector` turns into the bound.

* `cyK_maxPoint`: the estimate at an interior maximum point;
* `chengYau_general_on_of_connected`, `chengYau_general_closedEBall_of_complete`: the bound on
  `B̄_R(p)` for `u` smooth on `B_{2R}(p)` only (stronger than printed);
* **`chengYau_general_of_complete`** (Theorem 11.1, reading (B), `u ∈ C^∞(M)` as printed);
* **`gradient_estimate_eigen_general_of_complete`** (Corollary 11.2, every `λ ∈ ℝ`, reading (B)).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-! ### Constants -/

/-- `C₀(n) = n (4n c₁ + 2c₁ + c₄(n, 0))`. -/
def cyGenC0 (n : ℕ) : ℝ := n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n 0)

/-- `T(n) = C₀(n) + 2 + 8n + 8n²(1 + B)`. -/
def cyGenT (n : ℕ) : ℝ := cyGenC0 n + 2 + 8 * n + 8 * n ^ 2 * (1 + cyB)

/-- The constant `C(n) = √T(n)` of Theorem 11.1 and Corollary 11.2. -/
def cyGenConst (n : ℕ) : ℝ := √(cyGenT n)

theorem cyGenC0_nonneg (n : ℕ) : 0 ≤ cyGenC0 n := by
  unfold cyGenC0
  have := cyC1_nonneg
  have := cyC4_nonneg n le_rfl
  positivity

theorem cyGenT_pos (n : ℕ) : 0 < cyGenT n := by
  unfold cyGenT
  have := cyGenC0_nonneg n
  have := cyB_nonneg
  positivity

theorem cyGenConst_pos (n : ℕ) : 0 < cyGenConst n := Real.sqrt_pos.mpr (cyGenT_pos n)

/-- The final scalar bound. -/
theorem cyGen_bound (n : ℕ) (hn : 1 ≤ n) {k A B R : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : 0 < R) :
    max (2 * A) (4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (((n : ℝ) - 1) * k * (2 * R) ^ 2) +
      2 * ((B + ((n : ℝ) - 1) * k) * (2 * R) ^ 2)) / (2 * R) ^ 2) ≤
    (cyGenConst n * (1 / R + √k + √A + √B)) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcB := cyB_nonneg
  have hC0 := cyGenC0_nonneg n
  set T := cyGenT n with hT
  have hT0 : 0 < T := cyGenT_pos n
  have hX0 : 0 ≤ 4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (((n : ℝ) - 1) * k * (2 * R) ^ 2) +
      2 * ((B + ((n : ℝ) - 1) * k) * (2 * R) ^ 2)) / (2 * R) ^ 2 := by
    have := cyC1_nonneg
    have := cyC4_nonneg n (by have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
                              positivity : (0 : ℝ) ≤ ((n : ℝ) - 1) * k * (2 * R) ^ 2)
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    positivity
  refine (max_le_add_of_nonneg (by linarith) hX0).trans ?_
  have e : 4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (((n : ℝ) - 1) * k * (2 * R) ^ 2) +
      2 * ((B + ((n : ℝ) - 1) * k) * (2 * R) ^ 2)) / (2 * R) ^ 2 =
      cyGenC0 n / R ^ 2 + 8 * n * B + 8 * n * (1 + cyB) * (((n : ℝ) - 1) * k) := by
    unfold cyGenC0 cyC4
    field_simp
    ring
  rw [e]
  set s1 := 1 / R
  have hs1 : s1 ^ 2 = 1 / R ^ 2 := by rw [one_div_pow]
  have hk2 : √k ^ 2 = k := Real.sq_sqrt hk
  have hA2 : √A ^ 2 = A := Real.sq_sqrt hA
  have hB2 : √B ^ 2 = B := Real.sq_sqrt hB
  have hs10 : 0 ≤ s1 := by positivity
  have hsq : s1 ^ 2 + √k ^ 2 + √A ^ 2 + √B ^ 2 ≤ (s1 + √k + √A + √B) ^ 2 := by
    have := Real.sqrt_nonneg k
    have := Real.sqrt_nonneg A
    have := Real.sqrt_nonneg B
    linarith [mul_nonneg hs10 (Real.sqrt_nonneg k), mul_nonneg hs10 (Real.sqrt_nonneg A),
      mul_nonneg hs10 (Real.sqrt_nonneg B), mul_nonneg (Real.sqrt_nonneg k) (Real.sqrt_nonneg A),
      mul_nonneg (Real.sqrt_nonneg k) (Real.sqrt_nonneg B),
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  rw [hs1, hk2, hA2, hB2] at hsq
  have hCsq : cyGenConst n ^ 2 = T := Real.sq_sqrt hT0.le
  rw [mul_pow, hCsq]
  have hTC0 : cyGenC0 n ≤ T := by rw [hT]; unfold cyGenT; nlinarith
  have hT2 : 2 ≤ T := by rw [hT]; unfold cyGenT; nlinarith
  have hT8 : 8 * n ≤ T := by rw [hT]; unfold cyGenT; nlinarith
  have hTk : 8 * n * (1 + cyB) * ((n : ℝ) - 1) ≤ T := by
    rw [hT]; unfold cyGenT; nlinarith
  have hR2 : 0 < R ^ 2 := by positivity
  have k1 : cyGenC0 n / R ^ 2 ≤ T * (1 / R ^ 2) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hTC0 hR2.le
  have k2 : 2 * A ≤ T * A := mul_le_mul_of_nonneg_right hT2 hA
  have k3 : 8 * n * B ≤ T * B := mul_le_mul_of_nonneg_right hT8 hB
  have k4 : 8 * n * (1 + cyB) * (((n : ℝ) - 1) * k) ≤ T * k := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hTk hk
  have k5 := mul_le_mul_of_nonneg_left hsq hT0.le
  linarith

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem rgrad_fun_sub {f g : M → ℝ} {y : M} (hf : MDiffAt f y) (hg : MDiffAt g y) :
    rgrad (E := 𝔼 n) (fun z ↦ f z - g z) y = rgrad (E := 𝔼 n) f y - rgrad (E := 𝔼 n) g y := by
  symm
  refine eq_rgrad_iff.2 fun v ↦ ?_
  rw [inner_sub_left, inner_rgrad, inner_rgrad, mvfderiv_fun_sub hf hg]
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `⟪∇ log v, ∇(K(v)/v)⟫ = (K′(v) − K(v)/v) |∇ log v|²`. -/
theorem inner_rgrad_log_rgrad_div {K : ℝ → ℝ} {v : M → ℝ} {y : M} (hv : MDiffAt v y)
    (hpos : 0 < v y) (hK : DifferentiableAt ℝ K (v y)) :
    ⟪rgrad (E := 𝔼 n) (fun z ↦ Real.log (v z)) y,
        rgrad (E := 𝔼 n) (fun z ↦ K (v z) * (v z)⁻¹) y⟫ =
      (deriv K (v y) - K (v y) / v y) * cyQ n v y := by
  have hKv : MDiffAt (fun z ↦ K (v z)) y := hK.comp_mdifferentiableAt hv
  have hinv : MDiffAt (fun z ↦ (v z)⁻¹) y :=
    (differentiableAt_inv hpos.ne').comp_mdifferentiableAt hv
  rw [rgrad_mul hKv hinv, rgrad_comp hK hv,
    rgrad_comp (h := fun t : ℝ ↦ t⁻¹) (differentiableAt_inv hpos.ne') hv,
    rgrad_comp (Real.differentiableAt_log hpos.ne') hv,
    cyQ_eq hv hpos, Real.deriv_log, deriv_inv]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-! ### The estimate at a maximum point -/

/-- **General Cheng–Yau at a maximum point.** `Ric ≥ −λ` on `U` (open), `v > 0` smooth on `U` with
`Δv = K(v)`, `K` of class `C¹` on `(0, ∞)`, `(K(v)/v) ≤ A` and `K(v)/v − K′(v) ≤ B` on `U`
(`A, B ≥ 0`); cutoff data as in `cy_maxPoint_on`. Then
`φQ ≤ max(2A, 4n(4n c₁ + 2c₁ + c₄ + 2(B + λ)R²)/R²)` at a local maximum of `φQ`. -/
theorem cyK_maxPoint (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) {U : Set M} (hU : IsOpen U)
    (hRic : RicciGEOn n M U (-lam)) {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ioi 0))
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U) (hvpos : ∀ y ∈ U, 0 < v y)
    (hΔ : ∀ y ∈ U, rlap (𝔼 n) v y = K (v y)) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ y ∈ U, K (v y) / v y ≤ A) (hB : ∀ y ∈ U, K (v y) / v y - deriv K (v y) ≤ B)
    {x : M} (hx : x ∈ U) {φ : M → ℝ} (hφ : CMDiffAt 2 φ x) (hφpos : 0 < φ x) (hφ1 : φ x ≤ 1)
    {R c₁ c₄ : ℝ} (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄)
    (hgφ : ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ c₁ * φ x / R ^ 2)
    (hΔφ : -(c₄ / R ^ 2) ≤ rlap (𝔼 n) φ x)
    (hmax : IsLocalMax (fun y ↦ φ y * cyQ n v y) x) :
    φ x * cyQ n v x ≤
      max (2 * A) (4 * n * (4 * n * c₁ + 2 * c₁ + c₄ + 2 * ((B + lam) * R ^ 2)) / R ^ 2) := by
  have hQ0 : 0 ≤ cyQ n v x := cyQ_nonneg v x
  by_cases hQA : cyQ n v x ≤ 2 * A
  · refine le_trans ?_ (le_max_left _ _)
    calc φ x * cyQ n v x ≤ 1 * cyQ n v x := mul_le_mul_of_nonneg_right hφ1 hQ0
      _ ≤ 2 * A := by linarith
  push Not at hQA
  refine le_trans ?_ (le_max_right _ _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvx : ∀ y ∈ U, CMDiffAt ∞ v y := fun y hy ↦ (hv y hy).contMDiffAt (hU.mem_nhds hy)
  have hKd : ∀ y ∈ U, DifferentiableAt ℝ K (v y) := fun y hy ↦
    ((hK.contDiffAt (Ioi_mem_nhds (hvpos y hy))).differentiableAt one_ne_zero)
  set f : M → ℝ := fun z ↦ Real.log (v z) with hfdef
  set F : M → ℝ := fun z ↦ K (v z) * (v z)⁻¹ with hFdef
  have hf : CMDiffAt 3 f x :=
    (Real.contDiffAt_log.mpr (hvpos x hx).ne').comp_contMDiffAt ((hvx x hx).of_le (by simp))
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
  have hQ : CMDiffAt 2 (cyQ n v) x := contMDiffAt_inner_two hgf hgf
  have hvmd : MDiffAt v x := (hvx x hx).mdifferentiableAt (by simp)
  have hFmd : MDiffAt F x :=
    ((hKd x hx).comp_mdifferentiableAt hvmd).mul
      ((differentiableAt_inv (hvpos x hx).ne').comp_mdifferentiableAt hvmd)
  have hlapf : rlap (𝔼 n) f =ᶠ[𝓝 x] fun y ↦ F y - cyQ n v y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [rlap_log_of_rlap_eq ((hvx y hy).of_le (by simp)) (hvpos y hy) (hΔ y hy), div_eq_mul_inv]
  have hΔf : rlap (𝔼 n) f x = F x - cyQ n v x := hlapf.self_of_nhds
  have hgΔf : rgrad (E := 𝔼 n) (rlap (𝔼 n) f) x =
      rgrad (E := 𝔼 n) F x - rgrad (E := 𝔼 n) (cyQ n v) x := by
    rw [rgrad_congr hlapf, rgrad_fun_sub hFmd (hQ.mdifferentiableAt two_ne_zero)]
  have hboch := rlap_inner_rgrad_self_ge_on hn hRic hx hf
  rw [hΔf, hgΔf, inner_sub_right] at hboch
  have hgF : ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) F x⟫ =
      (deriv K (v x) - K (v x) / v x) * cyQ n v x :=
    inner_rgrad_log_rgrad_div hvmd (hvpos x hx) (hKd x hx)
  rw [hgF] at hboch
  have hFA : F x ≤ A := by
    have := hA x hx
    rwa [div_eq_mul_inv] at this
  have hboch' : 2 / (4 * (n : ℝ)) * cyQ n v x ^ 2 -
      2 * ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) (cyQ n v) x⟫ -
        2 * (B + lam) * cyQ n v x ≤ rlap (𝔼 n) (cyQ n v) x := by
    have e : ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) f x⟫ = cyQ n v x := rfl
    have e1 : ‖rgrad (E := 𝔼 n) f x‖ ^ 2 = cyQ n v x := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    have e2 : rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) x =
        rlap (𝔼 n) (cyQ n v) x := rfl
    rw [e1, e2] at hboch
    have hsq : cyQ n v x ^ 2 / 4 ≤ (F x - cyQ n v x) ^ 2 := by nlinarith
    have hBQ : -(B * cyQ n v x) ≤ (deriv K (v x) - K (v x) / v x) * cyQ n v x := by
      have := mul_le_mul_of_nonneg_right (hB x hx) hQ0
      linarith
    have k1 : 2 / (4 * (n : ℝ)) * cyQ n v x ^ 2 ≤ 2 / (n : ℝ) * (F x - cyQ n v x) ^ 2 := by
      have e3 : 2 / (4 * (n : ℝ)) * cyQ n v x ^ 2 = 2 / (n : ℝ) * (cyQ n v x ^ 2 / 4) := by
        field_simp
      rw [e3]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hG2 : CMDiffAt 2 (fun y ↦ φ y * cyQ n v y) x := hφ.mul hQ
  have hgrad0 := rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) (hG2.mdifferentiableAt two_ne_zero) hmax
  rw [rgrad_mul (hφ.mdifferentiableAt two_ne_zero) (hQ.mdifferentiableAt two_ne_zero)] at hgrad0
  have hlap0 := rlap_nonpos_of_isLocalMax hG2 hmax
  rw [rlap_mul hφ hQ] at hlap0
  have key : φ x * cyQ n v x * R ^ 2 ≤
      4 * (n : ℝ) * (4 * (n : ℝ) * c₁ + 2 * c₁ + c₄ + 2 * ((B + lam) * R ^ 2)) :=
    cy_vector (n := 4 * (n : ℝ)) (lam := B + lam) (by positivity) hφpos hφ1 hR hc₁ hc₄
      (by linarith) rfl hgrad0 hlap0 hboch' hgφ hΔφ
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### The estimate on `B̄_{R/2}(p)`, connected `M` -/

/-- **General Cheng–Yau, connected `M`, ball of radius `R`.** For `M` complete and connected,
`Ric ≥ −λ` on `B_R(p)`, `v > 0` smooth on `B_R(p)` with `Δv = K(v)` there and the bounds `A`,
`B`: `|∇ log v|² ≤ max(2A, 4n(4n c₁ + 2c₁ + c₄(n, λR²) + 2(B + λ)R²)/R²)` on `B̄_{R/2}(p)`. -/
theorem chengYau_general_on_of_connected [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-lam)) {K : ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K (Ioi 0))
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = K (v y)) {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ y ∈ eball p (ENNReal.ofReal R), K (v y) / v y ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal R), K (v y) / v y - deriv K (v y) ≤ B)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal (R / 2))) :
    cyQ n v y ≤ max (2 * A) (4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (lam * R ^ 2) +
      2 * ((B + lam) * R ^ 2)) / R ^ 2) := by
  set U := eball p (ENNReal.ofReal R) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hvx : ∀ z ∈ U, CMDiffAt ∞ v z := fun z hz ↦ (hv z hz).contMDiffAt (hU.mem_nhds hz)
  set Mx := max (2 * A) (4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (lam * R ^ 2) +
      2 * ((B + lam) * R ^ 2)) / R ^ 2) with hMx
  have hMx0 : 0 ≤ Mx := le_max_of_le_left (by linarith)
  set D : M → ℝ := fun z ↦ (edist p z).toReal with hD
  have hDc : Continuous D := continuous_edist_toReal p
  have hmemU : ∀ z, D z < R → z ∈ U := fun z hz ↦ by
    rw [hUdef, mem_eball', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hz
  have hmemB : D y ≤ R / 2 := by
    rw [mem_closedEBall'] at hy
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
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
  set Kb := closedEBall p (ENNReal.ofReal (3 * R / 4)) with hKdef
  have hK' : IsCompact Kb :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hKD : ∀ z ∈ Kb, D z ≤ 3 * R / 4 := fun z hz ↦ by
    rw [hKdef, mem_closedEBall'] at hz
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hKU : Kb ⊆ U := fun z hz ↦ hmemU z (by linarith [hKD z hz])
  have hGc : ContinuousOn G Kb := fun z hz ↦
    (hφc.continuousAt.mul (hQc z (hKU hz))).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmaxOn⟩ := hK'.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGx₀ : G x₀ ≤ Mx := by
    by_cases hpos : 0 < G x₀
    · have hφ₀ : 0 < φ x₀ := by
        by_contra h
        have : φ x₀ = 0 := le_antisymm (not_lt.mp h) (cyCut_nonneg _)
        simp [hGdef, this] at hpos
      have hD₀ : D x₀ < 3 * R / 4 := by
        have := cyCut_pos_lt hφ₀
        rw [div_lt_iff₀ hR] at this
        linarith
      have hloc : ∀ᶠ z in 𝓝 x₀, z ∈ Kb := by
        filter_upwards [hDc.continuousAt.eventually (Iio_mem_nhds hD₀)] with z hz
        rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      have hx₀U : edist p x₀ < ENNReal.ofReal R := mem_eball'.mp (hKU hx₀K)
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff_on hn hlam hR hRic hx₀U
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
      have key := cyK_maxPoint (by omega) hlam hU hRic hK hv hvpos hΔ hA0 hB0 hA hB
        (hKU hx₀K) hφ'2 hφ'pos hφ'1 hR cyC1_nonneg (cyC4_nonneg n (by positivity)) hφ'g hφ'Δ
        hmax'
      rw [hφ'x'] at key
      exact key
    · exact (not_lt.mp hpos).trans hMx0
  have hyK : y ∈ Kb := by
    rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p y)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hφy : φ y = 1 := cyCut_eq_one (by rw [div_le_iff₀ hR]; linarith)
  have := (hmaxOn hyK).trans hGx₀
  simpa [hGdef, hφy] using this

/-! ### Reduction to the connected component and the theorems -/

section Component

open OpenSubset TopologicalSpace

/-- **General Cheng–Yau on the closed ball, reading (B).** `M` complete (not necessarily
connected), `n ≥ 1`, `k ≥ 0`, `R > 0`; on `B_{2R}(p)`: `Ric ≥ −(n − 1)k`, `u > 0` smooth,
`Δu = K(u)` with `K ∈ C¹((0, ∞))`, `(K(u)/u)₊ ≤ A`, `(K(u)/u − K′(u))₊ ≤ B`. Then
`|∇ log u| ≤ C(n)(1/R + √k + √A + √B)` on `B̄_R(p)`. -/
theorem chengYau_general_closedEBall_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ioi 0)) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y)) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) := by
  have hpU : p ∈ eball p (ENNReal.ofReal (2 * R)) :=
    mem_eball_self (ENNReal.ofReal_pos.mpr (by linarith))
  have hA0 : 0 ≤ A := (le_max_right _ _).trans (hA p hpU)
  have hB0 : 0 ≤ B := (le_max_right _ _).trans (hB p hpU)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set W := eball p (ENNReal.ofReal (2 * R)) with hW
  have hWo : IsOpen W := isOpen_eball
  have hyC := mem_componentOpens_of_mem_closedEBall (n := n) ENNReal.ofReal_ne_top hy
  set C := componentOpens (𝔼 n) p
  set p' : C := ⟨p, mem_componentOpens _ p⟩
  have hu2 : ∀ z ∈ W, CMDiffAt 2 u z := fun z hz ↦
    ((hu z hz).contMDiffAt (hWo.mem_nhds hz)).of_le (by simp)
  have hu' : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z : C ↦ u z)
      (eball p' (ENNReal.ofReal (2 * R))) :=
    hu.comp contMDiff_subtype_val.contMDiffOn (fun z hz ↦ hz)
  have hΔ' : ∀ z ∈ eball p' (ENNReal.ofReal (2 * R)),
      rlap (𝔼 n) (fun z : C ↦ u z) z = K (u z) := fun z hz ↦ by
    rw [rlap_comp_subtypeVal_of_two hWo hu2 z hz]
    exact hΔ z hz
  have hy' : (⟨y, hyC⟩ : C) ∈ closedEBall p' (ENNReal.ofReal (2 * R / 2)) := by
    rw [show 2 * R / 2 = R by ring]; exact hy
  have key := chengYau_general_on_of_connected (M := C) hn (mul_nonneg hn1 hk) (by linarith)
    (ricciGEOn_component hRic) hK hu' (fun z hz ↦ hpos z hz) hΔ' hA0 hB0
    (fun z hz ↦ (le_max_left _ _).trans (hA z hz))
    (fun z hz ↦ (le_max_left _ _).trans (hB z hz)) hy'
  have hbound := cyGen_bound n hn hk hA0 hB0 hR
  have hyU : y ∈ W := by
    show edist y p < _
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hy0 := hpos y hyU
  have hmd : MDiffAt u y := (hu2 y hyU).mdifferentiableAt two_ne_zero
  have hmdl : MDiffAt (fun z ↦ Real.log (u z)) y :=
    (Real.differentiableAt_log hy0.ne').comp_mdifferentiableAt hmd
  have hQ : cyQ n (fun z : C ↦ u z) ⟨y, hyC⟩ =
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ^ 2 := by
    rw [cyQ, real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) (norm_rgrad_comp_subtypeVal (f := fun z ↦ Real.log (u z))
      (⟨y, hyC⟩ : C) hmdl)
  rw [hQ] at key
  have hX : 0 ≤ cyGenConst n * (1 / R + √k + √A + √B) := by
    have := cyGenConst_pos n
    positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hX two_ne_zero).mp ?_
  exact key.trans hbound

/-- **Theorem 11.1 (general Cheng–Yau gradient estimate), reading (B)** (lecture notes p. 59).
`M` complete (not necessarily connected), `n ≥ 1`, `R > 0`, `k ≥ 0`;
`u ∈ C^∞(M)`, `K ∈ C¹([0, ∞))`; on `B_{2R}(p)`: `Δu = K(u)`, `u > 0`, `Ric ≥ −(n − 1)k`; `A`, `B`
upper bounds of `(K(u)/u)₊` and `(K(u)/u − K′(u))₊` on `B_{2R}(p)`. Then
`sup_{B_R(p)} |∇ log u| ≤ C(n)(1/R + √k + √A + √B)` with `C(n) = cyGenConst n`. -/
theorem chengYau_general_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ici 0)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) :=
  fun _ hy ↦ chengYau_general_closedEBall_of_complete hn hk hR hRic (hK.mono Ioi_subset_Ici_self)
    hu.contMDiffOn hpos hΔ hA hB (eball_subset_closedEBall hy)

/-- **Corollary 11.2, every `λ ∈ ℝ`, reading (B)** (lecture notes p. 60). `M` complete (not
necessarily connected), `n ≥ 1`, `k ≥ 0`, `R > 0`; on `B_{2R}(p)`: `u > 0` smooth, `Δu = λu`,
`Ric ≥ −(n − 1)k`. Then `sup_{B_R(p)} |∇ log u| ≤ C(n)(1/R + √k + √λ₊)`, `C(n) = cyGenConst n`
(for `λ ≤ 0` the last term is zero). -/
theorem gradient_estimate_eigen_general_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤
        cyGenConst n * (1 / R + √k + √(max lam 0)) := by
  intro y hy
  have hK : ContDiffOn ℝ 1 (fun s : ℝ ↦ lam * s) (Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hA : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)), max (lam * u z / u z) 0 ≤ max lam 0 :=
    fun z hz ↦ by rw [mul_div_assoc, div_self (hpos z hz).ne', mul_one]
  have hB : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)),
      max (lam * u z / u z - deriv (fun s : ℝ ↦ lam * s) (u z)) 0 ≤ 0 := fun z hz ↦ by
    rw [mul_div_assoc, div_self (hpos z hz).ne', mul_one]
    simp
  have key := chengYau_general_closedEBall_of_complete hn hk hR hRic hK hu hpos hΔ hA hB
    (eball_subset_closedEBall hy)
  simpa using key

end Component

end RicciGeometry
