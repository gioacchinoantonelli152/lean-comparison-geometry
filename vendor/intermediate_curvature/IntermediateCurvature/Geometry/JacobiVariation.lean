module

public import IntermediateCurvature.Geometry.JacobiCurvature
public import IntermediateCurvature.Geometry.Gauss

/-!
# Geodesic variations in a chart: the Jacobi equation (BG3, part 2)

Abstract calculus in a chart. Let `F : Q → E` be a smooth map on an open set `U` of a real normed
space `Q` (the parameter space of a variation) with values in the target of the preferred chart
at `x₀`, and `e ∈ Q` a "time" direction such that every line `t ↦ F(q + t e)` solves the chart
geodesic equation (`IsChartGeodesicFamily`). Write `P = ∂_e F`, `S_d = ∂_d F`, `G = chartMetric x₀`,
`Γ = christoffelBilin x₀`, and `jacCov x₀ F e d = ∂_d P + Γ(P, S_d)` (the covariant derivative
`D_e ∂_d F = D_d ∂_e F` in coordinates). Along a time line `ℓ` (`ℓ' = e`):

* `hasDerivAt_jacCov` — **Jacobi equation**: `D_e (D_e S_d) = -R(S_d, P) P` with the coordinate
  curvature `chartRiemann` (`JacobiCurvature.lean`);
* `hasDerivAt_gram` — `(G(S₁, S₂))' = G(D S₁, S₂) + G(S₁, D S₂)`;
* `hasDerivAt_gramDeriv` — `(G(D S₁, S₂) + G(S₁, D S₂))' =
  -G(R(S₁,P)P, S₂) + 2 G(D S₁, D S₂) - G(S₁, R(S₂,P)P)`;
* `chartMetric_jacCov_symm_of` — symmetry `G(D S₁, S₂) = G(S₁, D S₂)` from the equality of the
  derivatives of `G(P, S₂)` along `d₁` and `G(P, S₁)` along `d₂` (supplied by the Gauss lemma).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance instNACGBilinJV : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinJV : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTrilinJV : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTrilinJV : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Symmetry of second directional derivatives of a `C²` map. -/
lemma fderiv_fderiv_apply_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Q → V} {q : Q} (hf : ContDiffAt ℝ 2 f q) (d₁ d₂ : Q) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q d₂) q d₁ = fderiv ℝ (fun q ↦ fderiv ℝ f q d₁) q d₂ := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [(hD.clm_apply (hasFDerivAt_const d₂ q)).fderiv,
    (hD.clm_apply (hasFDerivAt_const d₁ q)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) d₁ d₂

/-- Derivative along a line. -/
lemma hasDerivAt_along_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Q → V} {g' : Q →L[ℝ] V} {q d : Q} (hg : HasFDerivAt g g' q) :
    HasDerivAt (fun τ : ℝ ↦ g (q + τ • d)) (g' d) 0 := by
  have hl : HasDerivAt (fun τ : ℝ ↦ q + τ • d) d 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add q).congr_deriv (one_smul ℝ d)
  exact hg.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_comp_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℓ : ℝ → Q} {e : Q} (hℓ : ∀ t, HasDerivAt ℓ e t)
    {g : Q → V} {g' : Q →L[ℝ] V} {t : ℝ} (hg : HasFDerivAt g g' (ℓ t)) :
    HasDerivAt (fun t ↦ g (ℓ t)) (g' e) t :=
  hg.comp_hasDerivAt t (hℓ t)

lemma eventually_mem_line {U : Set Q} (hU : IsOpen U) {q : Q} (hq : q ∈ U) (d : Q) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), q + τ • d ∈ U := by
  have hc : ContinuousAt (fun τ : ℝ ↦ q + τ • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds hq)

/-- Additivity of the bilinear Christoffel form in the second argument. -/
lemma christoffelBilin_add_right {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (u w w' : E) :
    christoffelBilin x₀ y u (w + w') = christoffelBilin x₀ y u w + christoffelBilin x₀ y u w' := by
  rw [christoffelBilin_comm hy, christoffelBilin_add_left hy, christoffelBilin_comm hy w,
    christoffelBilin_comm hy w']

lemma christoffelBilin_neg_left {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (u w : E) : christoffelBilin x₀ y (-u) w = -christoffelBilin x₀ y u w := by
  rw [← neg_one_smul ℝ u, christoffelBilin_smul_left hy, neg_one_smul]

/-- Metric compatibility in the form used along curves. -/
lemma chartMetricDeriv_eq_compat {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (a u w : E) :
    chartMetricDeriv x₀ y a u w = chartMetric x₀ y (christoffelBilin x₀ y a u) w +
      chartMetric x₀ y u (christoffelBilin x₀ y a w) :=
  (chartMetric_christoffelBilin_compat hy a u w).symm

variable (Q) in
/-- A smooth chart family of geodesics: `F : Q → E` is smooth on the open set `U`, takes values
in the target of the preferred chart at `x₀`, and `∂_e ∂_e F = -Γ(F)(∂_e F, ∂_e F)` on `U`. -/
structure IsChartGeodesicFamily (x₀ : M) (F : Q → E) (U : Set Q) (e : Q) : Prop where
  isOpen : IsOpen U
  contDiffAt : ∀ q ∈ U, ContDiffAt ℝ ∞ F q
  mem_target : ∀ q ∈ U, F q ∈ (extChartAt 𝓘(ℝ, E) x₀).target
  geodesic : ∀ q ∈ U, fderiv ℝ (fun q ↦ fderiv ℝ F q e) q e =
    -christoffel x₀ (F q) (fderiv ℝ F q e)

variable (x₀ : M) (F : Q → E) (e : Q) in
/-- The covariant derivative `D_e ∂_d F = ∂_d ∂_e F + Γ(F)(∂_e F, ∂_d F)` in coordinates. -/
def jacCov (d q : Q) : E :=
  fderiv ℝ (fun q ↦ fderiv ℝ F q e) q d +
    christoffelBilin x₀ (F q) (fderiv ℝ F q e) (fderiv ℝ F q d)

namespace IsChartGeodesicFamily

variable {x₀ : M} {F : Q → E} {U : Set Q} {e : Q} (h : IsChartGeodesicFamily Q x₀ F U e)
include h

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma contDiffAt_two {q : Q} (hq : q ∈ U) : ContDiffAt ℝ 2 F q :=
  (h.contDiffAt q hq).of_le (by simp)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma contDiffAt_two_fderiv {q : Q} (hq : q ∈ U) (d : Q) :
    ContDiffAt ℝ 2 (fun q ↦ fderiv ℝ F q d) q :=
  ((h.contDiffAt q hq).fderiv_right (m := 2) (by simp)).clm_apply
    contDiffAt_const

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma hasFDerivAt {q : Q} (hq : q ∈ U) : HasFDerivAt F (fderiv ℝ F q) q :=
  ((h.contDiffAt q hq).differentiableAt (by simp)).hasFDerivAt

lemma hasFDerivAt_fderiv {q : Q} (hq : q ∈ U) (d : Q) :
    HasFDerivAt (fun q ↦ fderiv ℝ F q d) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q) q :=
  ((h.contDiffAt_two_fderiv hq d).differentiableAt (by simp)).hasFDerivAt

lemma hasFDerivAt_fderiv_fderiv {q : Q} (hq : q ∈ U) (d d' : Q) :
    HasFDerivAt (fun q ↦ fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d')
      (fderiv ℝ (fun q ↦ fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d') q) q := by
  have h1 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d') q :=
    ((h.contDiffAt_two_fderiv hq d).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  exact (h1.differentiableAt (by simp)).hasFDerivAt

/-- `∂_{d₁} ∂_{d₂} F = ∂_{d₂} ∂_{d₁} F`. -/
lemma fderiv_comm {q : Q} (hq : q ∈ U) (d₁ d₂ : Q) :
    fderiv ℝ (fun q ↦ fderiv ℝ F q d₂) q d₁ = fderiv ℝ (fun q ↦ fderiv ℝ F q d₁) q d₂ :=
  fderiv_fderiv_apply_comm (h.contDiffAt_two hq) d₁ d₂

/-- The geodesic equation with the bilinear Christoffel form. -/
lemma geodesic' {q : Q} (hq : q ∈ U) :
    fderiv ℝ (fun q ↦ fderiv ℝ F q e) q e =
      -christoffelBilin x₀ (F q) (fderiv ℝ F q e) (fderiv ℝ F q e) := by
  rw [h.geodesic q hq, christoffelBilin_self (h.mem_target q hq)]

/-- Differentiating the geodesic equation in the direction `d`:
`∂_e ∂_d P = -(DΓ[S_d](P, P) + Γ(∂_d P, P) + Γ(P, ∂_d P))` with `P = ∂_e F`, `S_d = ∂_d F`. -/
theorem fderiv_fderiv_vel {q : Q} (hq : q ∈ U) (d : Q) :
    fderiv ℝ (fun q ↦ fderiv ℝ (fun q ↦ fderiv ℝ F q e) q d) q e =
      -(christoffelDeriv x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q e) (fderiv ℝ F q e) +
        christoffelBilin x₀ (F q) (fderiv ℝ (fun q ↦ fderiv ℝ F q e) q d) (fderiv ℝ F q e) +
        christoffelBilin x₀ (F q) (fderiv ℝ F q e) (fderiv ℝ (fun q ↦ fderiv ℝ F q e) q d)) := by
  rw [fderiv_fderiv_apply_comm (h.contDiffAt_two_fderiv hq e) e d]
  -- derivative along the line `τ ↦ q + τ • d` of `∂_e P`
  have h1 := hasDerivAt_along_line (d := d) (h.hasFDerivAt_fderiv_fderiv hq e e)
  -- the same function is `-Γ(F)(P, P)` near `τ = 0`
  have hc := hasDerivAt_along_line (d := d) (h.hasFDerivAt hq)
  have hP := hasDerivAt_along_line (d := d) (h.hasFDerivAt_fderiv hq e)
  have hy : (fun τ : ℝ ↦ F (q + τ • d)) 0 ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa using h.mem_target q hq
  have h2 := (hasDerivAt_christoffelBilin_curve (x₀ := x₀) hy hc hP hP).neg
  simp only [zero_smul, add_zero] at h2
  have hev : (fun τ : ℝ ↦ fderiv ℝ (fun q ↦ fderiv ℝ F q e) (q + τ • d) e) =ᶠ[𝓝 0]
      fun τ ↦ -christoffelBilin x₀ (F (q + τ • d)) (fderiv ℝ F (q + τ • d) e)
        (fderiv ℝ F (q + τ • d) e) := by
    filter_upwards [eventually_mem_line h.isOpen hq d] with τ hτ
    exact h.geodesic' hτ
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-! ### Along a time line -/

variable {ℓ : ℝ → Q} (hℓ : ∀ t, HasDerivAt ℓ e t)
include hℓ

/-- `t ↦ ∂_d F (ℓ t)` has derivative `∂_d P (ℓ t)`. -/
lemma hasDerivAt_fderiv_line {t : ℝ} (ht : ℓ t ∈ U) (d : Q) :
    HasDerivAt (fun t ↦ fderiv ℝ F (ℓ t) d)
      (fderiv ℝ (fun q ↦ fderiv ℝ F q e) (ℓ t) d) t := by
  have := hasDerivAt_comp_line hℓ (h.hasFDerivAt_fderiv ht d)
  rwa [h.fderiv_comm ht e d] at this

/-- **Jacobi equation** in coordinates along a time line: the derivative of `D S_d` is
`-R(S_d, P) P - Γ(P, D S_d)`. -/
theorem hasDerivAt_jacCov {t : ℝ} (ht : ℓ t ∈ U) (d : Q) :
    HasDerivAt (fun t ↦ jacCov x₀ F e d (ℓ t))
      (-chartRiemann x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d) (fderiv ℝ F (ℓ t) e)
          (fderiv ℝ F (ℓ t) e) -
        christoffelBilin x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e) (jacCov x₀ F e d (ℓ t))) t := by
  set q := ℓ t with hq
  have hy := h.mem_target q ht
  have h1 := hasDerivAt_comp_line hℓ (h.hasFDerivAt_fderiv_fderiv ht e d)
  rw [h.fderiv_fderiv_vel ht d] at h1
  have hc := hasDerivAt_comp_line hℓ (h.hasFDerivAt ht)
  have hP := hasDerivAt_comp_line hℓ (h.hasFDerivAt_fderiv ht e)
  rw [h.geodesic' ht] at hP
  have hS := h.hasDerivAt_fderiv_line hℓ ht d
  have h2 := hasDerivAt_christoffelBilin_curve (x₀ := x₀) hy hc hP hS
  refine (h1.add h2).congr_deriv ?_
  -- algebra with the symmetries of `Γ` and `DΓ`
  set P := fderiv ℝ F q e
  set S := fderiv ℝ F q d
  set A := fderiv ℝ (fun q ↦ fderiv ℝ F q e) q d
  simp only [jacCov, chartRiemann]
  rw [christoffelBilin_neg_left hy, christoffelBilin_add_right hy,
    christoffelDeriv_comm hy P S P, christoffelBilin_comm hy S (christoffelBilin x₀ (F q) P P),
    christoffelBilin_comm hy S P, christoffelBilin_comm hy A P]
  abel

/-- Derivative of the Gram entry `G(F)(S₁, S₂)` along a time line. -/
theorem hasDerivAt_gram {t : ℝ} (ht : ℓ t ∈ U) (d₁ d₂ : Q) :
    HasDerivAt (fun t ↦ chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d₁) (fderiv ℝ F (ℓ t) d₂))
      (chartMetric x₀ (F (ℓ t)) (jacCov x₀ F e d₁ (ℓ t)) (fderiv ℝ F (ℓ t) d₂) +
        chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d₁) (jacCov x₀ F e d₂ (ℓ t))) t := by
  have hy := h.mem_target (ℓ t) ht
  have hc := hasDerivAt_comp_line hℓ (h.hasFDerivAt ht)
  have h1 := h.hasDerivAt_fderiv_line hℓ ht d₁
  have h2 := h.hasDerivAt_fderiv_line hℓ ht d₂
  refine (hasDerivAt_chartMetric_curve hy hc h1 h2).congr_deriv ?_
  simp only [jacCov, map_add, add_apply]
  rw [chartMetricDeriv_eq_compat hy]
  ring

/-- Second derivative of the Gram entry along a time line (with the Jacobi equation). -/
theorem hasDerivAt_gramDeriv {t : ℝ} (ht : ℓ t ∈ U) (d₁ d₂ : Q) :
    HasDerivAt (fun t ↦ chartMetric x₀ (F (ℓ t)) (jacCov x₀ F e d₁ (ℓ t)) (fderiv ℝ F (ℓ t) d₂) +
        chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d₁) (jacCov x₀ F e d₂ (ℓ t)))
      (-chartMetric x₀ (F (ℓ t)) (chartRiemann x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d₁)
            (fderiv ℝ F (ℓ t) e) (fderiv ℝ F (ℓ t) e)) (fderiv ℝ F (ℓ t) d₂) +
        2 * chartMetric x₀ (F (ℓ t)) (jacCov x₀ F e d₁ (ℓ t)) (jacCov x₀ F e d₂ (ℓ t)) -
        chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d₁) (chartRiemann x₀ (F (ℓ t))
            (fderiv ℝ F (ℓ t) d₂) (fderiv ℝ F (ℓ t) e) (fderiv ℝ F (ℓ t) e))) t := by
  have hy := h.mem_target (ℓ t) ht
  have hc := hasDerivAt_comp_line hℓ (h.hasFDerivAt ht)
  have hS₁ := h.hasDerivAt_fderiv_line hℓ ht d₁
  have hS₂ := h.hasDerivAt_fderiv_line hℓ ht d₂
  have hJ₁ := h.hasDerivAt_jacCov hℓ ht d₁
  have hJ₂ := h.hasDerivAt_jacCov hℓ ht d₂
  refine ((hasDerivAt_chartMetric_curve hy hc hJ₁ hS₂).add
    (hasDerivAt_chartMetric_curve hy hc hS₁ hJ₂)).congr_deriv ?_
  rw [chartMetricDeriv_eq_compat hy, chartMetricDeriv_eq_compat hy]
  simp only [jacCov, map_add, map_sub, map_neg, add_apply,
    sub_apply, neg_apply]
  rw [chartMetric_symm x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) d₁)]
  ring

omit hℓ in
/-- Derivative of `G(F)(P, S₂)` along the line `τ ↦ q + τ d₁`. -/
theorem hasDerivAt_vel_line {q : Q} (hq : q ∈ U) (d₁ d₂ : Q) :
    HasDerivAt (fun τ : ℝ ↦ chartMetric x₀ (F (q + τ • d₁)) (fderiv ℝ F (q + τ • d₁) e)
        (fderiv ℝ F (q + τ • d₁) d₂))
      (chartMetric x₀ (F q) (jacCov x₀ F e d₁ q) (fderiv ℝ F q d₂) +
        chartMetric x₀ (F q) (fderiv ℝ F q e)
          (fderiv ℝ (fun q ↦ fderiv ℝ F q d₂) q d₁ +
            christoffelBilin x₀ (F q) (fderiv ℝ F q d₁) (fderiv ℝ F q d₂))) 0 := by
  have hy : (fun τ : ℝ ↦ F (q + τ • d₁)) 0 ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa using h.mem_target q hq
  have hc := hasDerivAt_along_line (d := d₁) (h.hasFDerivAt hq)
  have hP := hasDerivAt_along_line (d := d₁) (h.hasFDerivAt_fderiv hq e)
  have hS := hasDerivAt_along_line (d := d₁) (h.hasFDerivAt_fderiv hq d₂)
  have h1 := hasDerivAt_chartMetric_curve hy hc hP hS
  simp only [zero_smul, add_zero] at h1 hy
  refine h1.congr_deriv ?_
  rw [chartMetricDeriv_eq_compat hy]
  simp only [jacCov, map_add, add_apply]
  rw [christoffelBilin_comm hy (fderiv ℝ F q d₁) (fderiv ℝ F q e)]
  ring

omit hℓ in
/-- **Symmetry of `G(D S₁, S₂)`** (Wronskian-type identity) from the symmetry of the derivatives
of `G(P, S₂)` along `d₁` and of `G(P, S₁)` along `d₂`. -/
theorem chartMetric_jacCov_symm_of {q : Q} (hq : q ∈ U) (d₁ d₂ : Q) {A : ℝ}
    (h₁ : HasDerivAt (fun τ : ℝ ↦ chartMetric x₀ (F (q + τ • d₁)) (fderiv ℝ F (q + τ • d₁) e)
        (fderiv ℝ F (q + τ • d₁) d₂)) A 0)
    (h₂ : HasDerivAt (fun τ : ℝ ↦ chartMetric x₀ (F (q + τ • d₂)) (fderiv ℝ F (q + τ • d₂) e)
        (fderiv ℝ F (q + τ • d₂) d₁)) A 0) :
    chartMetric x₀ (F q) (jacCov x₀ F e d₁ q) (fderiv ℝ F q d₂) =
      chartMetric x₀ (F q) (fderiv ℝ F q d₁) (jacCov x₀ F e d₂ q) := by
  have hy := h.mem_target q hq
  have e1 := h₁.unique (h.hasDerivAt_vel_line hq d₁ d₂)
  have e2 := h₂.unique (h.hasDerivAt_vel_line hq d₂ d₁)
  rw [h.fderiv_comm hq d₂ d₁, christoffelBilin_comm hy (fderiv ℝ F q d₂)] at e2
  rw [chartMetric_symm x₀ (F q) (fderiv ℝ F q d₁)]
  linarith

end IsChartGeodesicFamily

end IntermediateCurvature
