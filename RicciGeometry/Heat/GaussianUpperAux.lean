module

public import RicciGeometry.Heat.DaviesGaffney
public import RicciGeometry.Heat.GaussianDiag
public import RicciGeometry.Comparison.BallMassBound

/-!
# Harnack in both variables, averaged, and Bishop–Gromov scaling

Ingredients of the Gaussian upper bound (`GaussianUpper.lean`), for `M` complete and connected with `Ric ≥ 0`,
`μ` the Riemannian volume and `H` with `IsHeatKernel n μ H`:

* `gauss_exponent_alg`: the elementary inequality fixing the parameter `θ = ε/20`;
* `IsHeatKernel.harnack_close`, `harnack_close_right`: the Harnack inequality from `(s, x)` to
  `((1 + θ) s, x')` with `d(x, x')² ≤ θ s` (constant `C(n) = lyDiagUpperConst n`), in either variable;
* `IsHeatKernel.volumes_mul_le_integral`: `V_x(r) V_y(r) H(x, y, t) ≤ C(n)² ∫_{B_x(r)} ∫_{B_y(r)} H(x', z, t₂)`,
  `r = √(θ t)`, `t₂ = (1 + θ)² t`;
* `ballVolume_sqrt_le`: Bishop–Gromov (`k = 0`, `n ≥ 1`) `V_x(√t) ≤ θ^{-n/2} V_x(√(θ t))`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section GaussAlg

/-- The elementary inequality behind the choice of parameters: with `s² = θ t`,
`d²/((4 + 20θ) t) - 1 ≤ (max (d - 2s) 0)² / (4 (1 + θ)² t)` for `0 < θ ≤ 1/3`. -/
theorem gauss_exponent_alg {θ t d s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 3) (ht : 0 < t)
    (hd : 0 ≤ d) (hs : s ^ 2 = θ * t) :
    d ^ 2 / ((4 + 20 * θ) * t) - 1 ≤ (max (d - 2 * s) 0) ^ 2 / (4 * ((1 + θ) ^ 2 * t)) := by
  have hm : (1 - θ) * (d ^ 2 - 4 * t) ≤ (max (d - 2 * s) 0) ^ 2 := by
    rcases le_or_gt (2 * s) d with h | h
    · rw [max_eq_left (by linarith)]
      have e : θ * (θ * d ^ 2 - 4 * s * d + 4 * t) = (θ * d - 2 * s) ^ 2 := by
        linear_combination (-4) * hs
      have h1 : 0 ≤ θ * d ^ 2 - 4 * s * d + 4 * t := by
        by_contra hneg
        push Not at hneg
        nlinarith [sq_nonneg (θ * d - 2 * s), mul_pos hθ0 (neg_pos.2 hneg)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      have : d ^ 2 < 4 * θ * t := by nlinarith
      nlinarith
  have hP : 0 < (4 + 20 * θ) * t := by positivity
  have hQ : 0 < 4 * ((1 + θ) ^ 2 * t) := by positivity
  rw [div_sub_one hP.ne', div_le_div_iff₀ hP hQ]
  have hc : 0 ≤ 1 - θ := by linarith
  have key : (4 * (1 + θ) ^ 2) ≤ (1 - θ) * (4 + 20 * θ) := by nlinarith
  have h4 : 4 * (1 - θ) ≤ 4 * (1 + θ) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (4 + 20 * θ) * t)
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 key), mul_nonneg ht.le (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 + 20 * θ) (sub_nonneg.2 h4)), mul_nonneg ht.le (sub_nonneg.2 key), mul_nonneg ht.le ht.le]

end GaussAlg

section GaussHarnack

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

omit [BorelSpace M] in
/-- Harnack for the heat kernel in the first variable, from `(s, x)` to `((1 + θ) s, x')` with
`d(x, x')² ≤ θ s`, `0 < θ ≤ 1`. -/
theorem IsHeatKernel.harnack_close (hRic : RicciGE n M 0) (hH : IsHeatKernel n μ H) (y : M)
    {s θ : ℝ} (hs : 0 < s) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {x x' : M}
    (hxx : (edist x x').toReal ^ 2 ≤ θ * s) :
    H x y s ≤ lyDiagUpperConst n * H x' y ((1 + θ) * s) := by
  have hst : s < (1 + θ) * s := by nlinarith
  have h := li_yau_harnack hRic (u := fun τ w ↦ H w y τ) (hH.smooth_slice y)
    (fun τ w hτ ↦ hH.pos w y τ hτ) (fun τ w hτ ↦ hH.heat w y τ hτ) hs hst x x'
  have h2 : ((1 + θ) * s) / s = 1 + θ := by field_simp
  have h3 : (1 + θ) * s - s = θ * s := by ring
  rw [h2, h3] at h
  have hex : Real.exp ((edist x x').toReal ^ 2 / (4 * (θ * s))) ≤ Real.exp (1 / 4) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hp := hH.pos x' y ((1 + θ) * s) (by positivity)
  have hq : (1 + θ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  calc H x y s ≤ H x' y ((1 + θ) * s) * (1 + θ) ^ ((n : ℝ) / 2) *
        Real.exp ((edist x x').toReal ^ 2 / (4 * (θ * s))) := h
    _ ≤ H x' y ((1 + θ) * s) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (1 / 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq hp.le) hex (Real.exp_pos _).le (by positivity)
    _ = lyDiagUpperConst n * H x' y ((1 + θ) * s) := by unfold lyDiagUpperConst; ring

omit [BorelSpace M] in
/-- The same Harnack inequality in the second variable (by symmetry). -/
theorem IsHeatKernel.harnack_close_right (hRic : RicciGE n M 0) (hH : IsHeatKernel n μ H) (x : M)
    {s θ : ℝ} (hs : 0 < s) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {y y' : M}
    (hyy : (edist y y').toReal ^ 2 ≤ θ * s) :
    H x y s ≤ lyDiagUpperConst n * H x y' ((1 + θ) * s) := by
  have h := hH.harnack_close hRic x hs hθ0 hθ1 hyy
  rwa [hH.symm x y s hs, hH.symm x y' _ (by positivity)]

omit [BorelSpace M] in
/-- Triangle inequality for `(edist · ·).toReal` on a connected space. -/
theorem heat_toReal_edist_triangle (x y z : M) :
    (edist x z).toReal ≤ (edist x y).toReal + (edist y z).toReal := by
  rw [← ENNReal.toReal_add (edist_ne_top_of_connectedSpace x y) (edist_ne_top_of_connectedSpace y z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨edist_ne_top_of_connectedSpace x y,
    edist_ne_top_of_connectedSpace y z⟩) (edist_triangle _ _ _)

omit [BorelSpace M] in
theorem toReal_edist_le_of_mem_eball {x z : M} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ eball x (ENNReal.ofReal r)) : (edist x z).toReal ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr (mem_eball'.mp hz).le

include n in
theorem isCompact_closure_eball (x : M) (r : ℝ) :
    IsCompact (closure (eball x (ENNReal.ofReal r))) :=
  (isCompact_closedEBall_of_completeSpace (n := n) x r).closure_of_subset eball_subset_closedEBall

/-- **Harnack in both variables, averaged.**  With `r = √(θ t)`, `t₂ = (1 + θ)((1 + θ) t)`:
`V_x(r) V_y(r) H(x, y, t) ≤ C(n)² ∫_{B_x(r)} ∫_{B_y(r)} H(x', z, t₂) dμ(z) dμ(x')`. -/
theorem IsHeatKernel.volumes_mul_le_integral (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 < t) (x y : M) :
    ballVolume μ x (√(θ * t)) * ballVolume μ y (√(θ * t)) * H x y t ≤
      lyDiagUpperConst n ^ 2 * ∫ x' in eball x (ENNReal.ofReal (√(θ * t))),
        ∫ z in eball y (ENNReal.ofReal (√(θ * t))), H x' z ((1 + θ) * ((1 + θ) * t)) ∂μ ∂μ := by
  set r := √(θ * t) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = θ * t := Real.sq_sqrt (by positivity)
  set Bx := eball x (ENNReal.ofReal r) with hBx
  set By := eball y (ENNReal.ofReal r) with hBy
  set t₁ := (1 + θ) * t with ht₁
  set t₂ := (1 + θ) * t₁ with ht₂
  have ht₁0 : 0 < t₁ := by positivity
  have ht₂0 : 0 < t₂ := by positivity
  have hBxm : MeasurableSet Bx := isOpen_eball.measurableSet
  have hBym : MeasurableSet By := isOpen_eball.measurableSet
  have hBxf : μ Bx ≠ ⊤ := measure_eball_lt_top_of_connected hμ x r
  have hByf : μ By ≠ ⊤ := measure_eball_lt_top_of_connected hμ y r
  have hC := lyDiagUpperConst_pos n
  have hpt : ∀ x' ∈ Bx, ∀ z ∈ By, H x y t ≤ lyDiagUpperConst n ^ 2 * H x' z t₂ := by
    intro x' hx' z hz
    have hxx : (edist x x').toReal ^ 2 ≤ θ * t := by
      rw [← hr2]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg (toReal_edist_le_of_mem_eball hr0 hx') 2
    have hyy : (edist y z).toReal ^ 2 ≤ θ * t₁ := by
      have : (edist y z).toReal ^ 2 ≤ θ * t := by
        rw [← hr2]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg (toReal_edist_le_of_mem_eball hr0 hz) 2
      have : θ * t ≤ θ * t₁ := by rw [ht₁]; nlinarith
      linarith
    calc H x y t ≤ lyDiagUpperConst n * H x' y t₁ := hH.harnack_close hRic y ht hθ0 hθ1 hxx
      _ ≤ lyDiagUpperConst n * (lyDiagUpperConst n * H x' z t₂) :=
          mul_le_mul_of_nonneg_left (hH.harnack_close_right hRic x' ht₁0 hθ0 hθ1 hyy) hC.le
      _ = _ := by ring
  have hin : ∀ x' ∈ Bx, ballVolume μ y r * H x y t ≤
      lyDiagUpperConst n ^ 2 * ∫ z in By, H x' z t₂ ∂μ := by
    intro x' hx'
    have hi : IntegrableOn (fun z ↦ H x' z t₂) By μ := by
      have : (fun z ↦ H x' z t₂) = fun z ↦ H z x' t₂ := funext fun z ↦ hH.symm x' z t₂ ht₂0
      rw [this]; exact (hH.integrable x' t₂ ht₂0).integrableOn
    have := setIntegral_mono_on (integrableOn_const hByf) (hi.const_mul (lyDiagUpperConst n ^ 2))
      hBym (fun z hz ↦ hpt x' hx' z hz)
    rw [setIntegral_const, integral_const_mul, smul_eq_mul] at this
    simpa [ballVolume, Measure.real, mul_comm] using this
  have hv : IntegrableOn (fun x' ↦ ∫ z in By, H x' z t₂ ∂μ) Bx μ :=
    (integrable_daviesV hH hμ (isCompact_closure_eball (n := n) y r) ht₂0).integrableOn
  have := setIntegral_mono_on (integrableOn_const hBxf) (hv.const_mul (lyDiagUpperConst n ^ 2))
    hBxm (fun x' hx' ↦ hin x' hx')
  rw [setIntegral_const, integral_const_mul, smul_eq_mul] at this
  simpa [ballVolume, Measure.real, mul_comm, mul_assoc, mul_left_comm] using this

/-- Bishop–Gromov at the scales `√(θ t) ≤ √t` (`k = 0`): `V_x(√t) ≤ θ^{-n/2} V_x(√(θ t))`. -/
theorem ballVolume_sqrt_le (hn : 1 ≤ n) (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (x : M) {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 < t) :
    ballVolume μ x (√t) ≤ (1 / √θ) ^ n * ballVolume μ x (√(θ * t)) := by
  have hR0 : RicciGE n M (((n : ℝ) - 1) * 0) := by rw [mul_zero]; exact hRic
  have hr : 0 < √(θ * t) := Real.sqrt_pos.2 (by positivity)
  have hrs : √(θ * t) ≤ √t + 0 := by
    rw [add_zero]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h := measure_eball_le_mul_measure_eball_of_edist_le hn le_rfl hR0 hμ (x := x) (y := x)
    (s := √t) (d := 0) (r := √(θ * t)) (Real.sqrt_nonneg _) le_rfl
    (by simp) hr hrs
  have hfin := measure_eball_lt_top_of_connected hμ x (√(θ * t))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have e : Real.cosh √(-0 * (√t + 0) ^ 2) ^ (n - 1) * ((√t + 0) / √(θ * t)) ^ n =
      (1 / √θ) ^ n := by
    have hθ : 0 < √θ := Real.sqrt_pos.2 hθ0
    have ht' : 0 < √t := Real.sqrt_pos.2 ht
    rw [Real.sqrt_mul hθ0.le]
    simp only [neg_zero, zero_mul, Real.sqrt_zero, Real.cosh_zero, one_pow, one_mul, add_zero]
    congr 1
    field_simp
  rw [e] at h2
  exact h2

end GaussHarnack

end RicciGeometry
