module

public import RicciGeometry.Analysis.ChengYauLocal

/-!
# Corollary 11.2 (`λ ≤ 0`) and the Harnack inequality (Theorem 11.3), reading (B)

Lecture notes, Corollary 11.2 and Theorem 11.3 (pp. 60–61), in the intermediate reading (B):
`M` complete (not necessarily connected), `Ric ≥ −(n − 1)k`, `k ≥ 0`, on
`B_{2R}(p)` only. The faithful local reading (A) (`B̄_{2R}(p)` compact, `M` arbitrary) is not
formalized here.

Conventions: `RicciGEOn n M S κ` is `Ric ≥ κ` on `S` with no factor `n − 1`, so the notes'
`Ric ≥ −(n − 1)k` is `RicciGEOn n M (B_{2R}(p)) (−((n − 1)k))`; `rlap = div grad`; balls
`B_r(p) = eball p (ofReal r)`, `B̄_r(p) = closedEBall p (ofReal r)`; `|∇ log u| ≤ K` is written
`‖∇u‖ ≤ K u` (`u > 0`). `u` is `C^∞` on `B_{2R}(p)`.

* `cyLocalConst n = √(cyConst n 0) + n √(2 cyB + 2) + 1`, the `C(n)` of Corollary 11.2 (it depends
  only on `n`; `cyB` is the non-explicit derivative bound of the source project's cutoff);
* `abs_sub_le_of_norm_rgrad_le`: `|f(y) − f(x)| ≤ B d(x, y)` if `|∇f| ≤ B` on `B̄_{d(x,y)}(x)`
  (complete connected `M`; FTC along a minimizing segment);
* **`gradient_estimate_eigen_of_complete`** (Corollary 11.2, case `λ ≤ 0`, reading (B)):
  `sup_{B_R(p)} |∇ log u| ≤ C(n)(1/R + √k)` for `u > 0`, `Δu = λu`, `λ ≤ 0` on `B_{2R}(p)`;
* **`harnack_of_complete`** (Theorem 11.3, reading (B)):
  `u(x) ≤ e^{C(n)(1 + R√k)} u(y)` for `x, y ∈ B̄_R(p)` (reading of `sup ≤ e^… inf`),
  with `C(n) = harnackConst n = 2 cyLocalConst n`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature OpenSubset TopologicalSpace

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The constant `C(n)` of Corollary 11.2: `√(cyConst n 0) + n √(2 cyB + 2) + 1`. -/
def cyLocalConst (n : ℕ) : ℝ := √(cyConst n 0) + n * √(2 * cyB + 2) + 1

/-- The constant `C(n)` of Theorem 11.3: `2 · cyLocalConst n`. -/
def harnackConst (n : ℕ) : ℝ := 2 * cyLocalConst n

theorem cyLocalConst_pos (n : ℕ) : 0 < cyLocalConst n := by
  unfold cyLocalConst
  positivity

theorem harnackConst_pos (n : ℕ) : 0 < harnackConst n := by
  unfold harnackConst
  linarith [cyLocalConst_pos n]

theorem cyConst_eq_add (n : ℕ) (μ : ℝ) : cyConst n μ = cyConst n 0 + n * (2 * cyB + 2) * μ := by
  unfold cyConst cyC4
  ring

/-- `cyConst n ((n − 1)k(2R)²) / (2R)² ≤ (C(n)(1/R + √k))²`. -/
theorem cyConst_div_le_sq (n : ℕ) (hn : 1 ≤ n) {k R : ℝ} (hk : 0 ≤ k) (hR : 0 < R) :
    cyConst n (((n : ℝ) - 1) * k * (2 * R) ^ 2) / (2 * R) ^ 2 ≤
      (cyLocalConst n * (1 / R + √k)) ^ 2 := by
  have hc0 : 0 ≤ cyConst n 0 := cyConst_nonneg n le_rfl
  have hB0 : 0 ≤ 2 * cyB + 2 := by linarith [cyB_nonneg]
  set A := √(cyConst n 0) with hAdef
  set B := √(2 * cyB + 2) with hBdef
  set S := √k with hSdef
  have hA : A ^ 2 = cyConst n 0 := Real.sq_sqrt hc0
  have hB : B ^ 2 = 2 * cyB + 2 := Real.sq_sqrt hB0
  have hS : S ^ 2 = k := Real.sq_sqrt hk
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hBn : 0 ≤ B := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : cyConst n (((n : ℝ) - 1) * k * (2 * R) ^ 2) / (2 * R) ^ 2 =
      cyConst n 0 / (4 * R ^ 2) + n * (2 * cyB + 2) * (((n : ℝ) - 1) * k) := by
    rw [cyConst_eq_add]
    field_simp
    ring
  have h1 : cyConst n 0 / (4 * R ^ 2) ≤ (A / R) ^ 2 := by
    rw [div_pow, hA]
    exact div_le_div_of_nonneg_left hc0 (by positivity) (by nlinarith)
  have h2 : n * (2 * cyB + 2) * (((n : ℝ) - 1) * k) ≤ (n * B * S) ^ 2 := by
    rw [mul_pow, mul_pow, hB, hS]
    have : 0 ≤ (n : ℝ) * (2 * cyB + 2) * k := by positivity
    nlinarith
  have h4 : 0 ≤ A / R + n * B * S := by positivity
  have h3 : A / R + n * B * S ≤ cyLocalConst n * (1 / R + S) := by
    have hC : cyLocalConst n = A + n * B + 1 := rfl
    have k1 : A / R ≤ cyLocalConst n * (1 / R) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by rw [hC]; nlinarith) hR.le
    have k2 : n * B * S ≤ cyLocalConst n * S := by
      rw [hC]
      nlinarith
    linarith
  rw [e]
  calc cyConst n 0 / (4 * R ^ 2) + n * (2 * cyB + 2) * (((n : ℝ) - 1) * k)
      ≤ (A / R) ^ 2 + (n * B * S) ^ 2 := add_le_add h1 h2
    _ ≤ (A / R + n * B * S) ^ 2 := by
        have : 0 ≤ A / R * (n * B * S) := by positivity
        nlinarith
    _ ≤ (cyLocalConst n * (1 / R + S)) ^ 2 := pow_le_pow_left₀ h4 h3 2

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The gradient bound on the **closed** ball `B̄_R(p)` (used for Theorem 11.3). -/
theorem gradient_estimate_eigen_closedEBall_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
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
  have key := chengYau_on_of_complete hn (mul_nonneg hn1 hk) (by positivity) hRic hlam hu hpos
    hΔ hy'
  have hyU : y ∈ eball p (ENNReal.ofReal (2 * R)) := by
    show edist y p < _
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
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

/-- **Corollary 11.2, case `λ ≤ 0`, reading (B)** (lecture notes p. 60). `M` complete, `n ≥ 1`,
`k ≥ 0`, `R > 0`, and on `B_{2R}(p)`: `Ric ≥ −(n − 1)k`, `u > 0` smooth, `Δu = λu` with `λ ≤ 0`.
Then `|∇ log u| ≤ C(n)(1/R + √k)` on `B_R(p)` ("if `λ ≤ 0`, the last term `√λ₊` is zero"), with
`C(n) = cyLocalConst n`. -/
theorem gradient_estimate_eigen_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} (hlam : lam ≤ 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) u y‖ ≤ cyLocalConst n * (1 / R + √k) * u y :=
  fun _ hy ↦ gradient_estimate_eigen_closedEBall_of_complete hn hk hR hRic hlam hu hpos hΔ
    (eball_subset_closedEBall hy)

/-- **FTC along a minimizing segment.** On a complete connected Riemannian manifold, if `f` is
differentiable with `|∇f| ≤ B` on `B̄_{d(x,y)}(x)`, then `|f(y) − f(x)| ≤ B d(x, y)`. -/
theorem abs_sub_le_of_norm_rgrad_le [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] {f : M → ℝ} {x y : M} {B : ℝ}
    (hf : ∀ z ∈ closedEBall x (edist x y), MDiffAt f z ∧ ‖rgrad (E := 𝔼 n) f z‖ ≤ B) :
    |f y - f x| ≤ B * (edist x y).toReal := by
  obtain ⟨v, hvseg, hvexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) x y
  set L := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with hLdef
  have hd : edist x y = ENNReal.ofReal L := by rw [← hvexp]; exact hvseg
  have hL0 : 0 ≤ L := tnorm_nonneg x v
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      expMap (E := 𝔼 n) x (t • v : 𝔼 n) ∈ closedEBall x (edist x y) := by
    intro t ht
    rw [mem_closedEBall', hd]
    refine (edist_expMap_le_ofReal x (t • v : 𝔼 n)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [tnorm_smul, abs_of_nonneg ht.1]
    nlinarith [ht.2]
  set g : ℝ → ℝ := fun t ↦ f (expMap (E := 𝔼 n) x (t • v : 𝔼 n)) with hg
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (mvfderiv 𝓘(ℝ, 𝔼 n) f (expMap (E := 𝔼 n) x (t • v : 𝔼 n)) (dExp x (t • v) v))
      (Icc 0 1) t :=
    fun t ht ↦ (hasDerivAt_comp_expMap_smul (hf _ (hmem t ht)).1).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖mvfderiv 𝓘(ℝ, 𝔼 n) f (expMap (E := 𝔼 n) x (t • v : 𝔼 n)) (dExp x (t • v) v)‖ ≤
        B * L := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (abs_mvfderiv_le_norm_rgrad f _ _).trans ?_
    rw [norm_dExp_smul_self (mem_geodesicDomain_of_complete x v t)]
    exact mul_le_mul_of_nonneg_right (hf _ (hmem t (Ico_subset_Icc_self ht))).2 hL0
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd 1 ⟨zero_le_one, le_rfl⟩
  have g1 : g 1 = f y := by simp only [hg, one_smul, hvexp]
  have g0 : g 0 = f x := by simp only [hg]; rw [expMap_zero_smul]
  rw [g1, g0, Real.norm_eq_abs, sub_zero, mul_one] at key
  rwa [hd, ENNReal.toReal_ofReal hL0]

/-- Harnack on a complete **connected** manifold (auxiliary to `harnack_of_complete`). -/
theorem harnack_of_complete_of_connected [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0)
    {x y : M} (hx : x ∈ closedEBall p (ENNReal.ofReal R))
    (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    u x ≤ Real.exp (harnackConst n * (1 + R * √k)) * u y := by
  set K := cyLocalConst n * (1 / R + √k) with hK
  have hΔ : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u z = 0 * u z := fun z hz ↦ by
    rw [hharm z hz, zero_mul]
  have hsub : closedEBall p (ENNReal.ofReal R) ⊆ eball p (ENNReal.ofReal (2 * R)) := fun z hz ↦
    lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  set f : M → ℝ := fun z ↦ Real.log (u z) with hfdef
  have hgrad : ∀ z ∈ closedEBall p (ENNReal.ofReal R),
      MDiffAt f z ∧ ‖rgrad (E := 𝔼 n) f z‖ ≤ K := by
    intro z hz
    have hzU := hsub hz
    have hmd : MDiffAt u z :=
      ((hu z hzU).contMDiffAt (isOpen_eball.mem_nhds hzU)).mdifferentiableAt (by simp)
    have hlog : DifferentiableAt ℝ Real.log (u z) :=
      Real.differentiableAt_log (hpos z hzU).ne'
    refine ⟨hlog.comp_mdifferentiableAt hmd, ?_⟩
    have hb := gradient_estimate_eigen_closedEBall_of_complete hn hk hR hRic le_rfl hu hpos hΔ hz
    rw [← hK] at hb
    rw [hfdef, rgrad_comp hlog hmd, Real.deriv_log, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hpos z hzU), inv_mul_le_iff₀ (hpos z hzU)]
    linarith
  have hball : ∀ w ∈ closedEBall p (ENNReal.ofReal R),
      |f w - f p| ≤ K * R := by
    intro w hw
    have hpw : edist p w ≤ ENNReal.ofReal R := by rw [edist_comm]; exact hw
    have h1 := abs_sub_le_of_norm_rgrad_le (n := n) (f := f) (x := p) (y := w) (B := K)
      (fun z hz ↦ hgrad z (closedEBall_subset_closedEBall hpw hz))
    have hK0 : 0 ≤ K := by have := cyLocalConst_pos n; positivity
    have h2 : (edist p w).toReal ≤ R := ENNReal.toReal_le_of_le_ofReal hR.le hpw
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  have hxy : f x - f y ≤ harnackConst n * (1 + R * √k) := by
    have e : harnackConst n * (1 + R * √k) = 2 * (K * R) := by
      rw [hK, harnackConst]
      field_simp
    have h1 := (abs_le.mp (hball x hx)).2
    have h2 := (abs_le.mp (hball y hy)).1
    linarith
  have hux : u x = Real.exp (f x) := (Real.exp_log (hpos x (hsub hx))).symm
  have huy : u y = Real.exp (f y) := (Real.exp_log (hpos y (hsub hy))).symm
  rw [hux, huy, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Theorem 11.3 (Harnack inequality), reading (B)** (lecture notes pp. 60–61). `M` complete
(not necessarily connected), `n ≥ 1`, `k ≥ 0`, `R > 0`, and on `B_{2R}(p)`: `Ric ≥ −(n − 1)k`,
`u > 0` smooth, `Δu = 0`. Then for all `x, y ∈ B̄_R(p)`: `u(x) ≤ e^{C(n)(1 + R√k)} u(y)`
(equivalently `sup_{B̄_R(p)} u ≤ e^{C(n)(1 + R√k)} inf_{B̄_R(p)} u`), `C(n) = harnackConst n`. -/
theorem harnack_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ x ∈ closedEBall p (ENNReal.ofReal R), ∀ y ∈ closedEBall p (ENNReal.ofReal R),
      u x ≤ Real.exp (harnackConst n * (1 + R * √k)) * u y := by
  intro x hx y hy
  have hxC := mem_componentOpens_of_mem_closedEBall (n := n) ENNReal.ofReal_ne_top hx
  have hyC := mem_componentOpens_of_mem_closedEBall (n := n) ENNReal.ofReal_ne_top hy
  have hΔ : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u z = 0 * u z := fun z hz ↦ by
    rw [hharm z hz, zero_mul]
  obtain ⟨hu', hΔ'⟩ := component_data hu hΔ
  exact harnack_of_complete_of_connected (M := componentOpens (𝔼 n) p) hn hk hR
    (ricciGEOn_component hRic) hu' (fun z hz ↦ hpos z hz)
    (fun z hz ↦ by rw [hΔ' z hz, zero_mul]) (x := ⟨x, hxC⟩) (y := ⟨y, hyC⟩) hx hy

end RicciGeometry
