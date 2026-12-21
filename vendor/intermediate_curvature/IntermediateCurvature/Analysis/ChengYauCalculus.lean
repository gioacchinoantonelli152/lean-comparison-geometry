module

public import IntermediateCurvature.Analysis.MaxPrinciple

/-!
# Germ calculus for the gradient and the Laplacian (CY3)

Product and chain rules, at a point, for functions that are only differentiable (resp. `C²`) at
that point:

* `rgrad_mul`: `∇(ab) = a ∇b + b ∇a`; `rgrad_comp`: `∇(h ∘ g) = h'(g) ∇g`; `rgrad_neg`;
* `rlap_mul`: `Δ(ab) = a Δb + b Δa + 2⟪∇a, ∇b⟫`;
* `rlap_comp`: `Δ(h ∘ g) = h'(g) Δg + h''(g) |∇g|²`.

The chain rule for `mvfderiv` is proved in the chart at the point (`mvfderiv_eq_fderiv_chart`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

section Diff

omit [FiniteDimensional ℝ E] in
lemma differentiableAt_chart {g : M → ℝ} {x : M} (hg : MDiffAt g x) :
    DifferentiableAt ℝ (g ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  have htgt : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target :=
    mem_extChartAt_target x
  have hsymm : MDiffAt (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) := by
    have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds htgt)
    exact h1.mdifferentiableAt one_ne_zero
  have hg' : MDiffAt g ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)) := by
    rwa [(extChartAt 𝓘(ℝ, E) x).left_inv hx]
  exact mdifferentiableAt_iff_differentiableAt.mp (hg'.comp _ hsymm)

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- `dg_x(v)` in the chart at `x`. -/
lemma mvfderiv_eq_fderiv_chart {g : M → ℝ} {x : M} (hg : MDiffAt g x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) g x v = fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (extChartAt 𝓘(ℝ, E) x x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x v) := by
  rw [mvfderiv_congr_of_eventuallyEq (eventuallyEq_comp_extChartAt (E := E) g x),
    mvfderiv_comp_extChartAt (mem_extChartAt_source x) (differentiableAt_chart hg)]

omit [FiniteDimensional ℝ E] in
/-- **Chain rule** `d(h ∘ g) = h'(g) dg`. -/
theorem mvfderiv_comp_real {h : ℝ → ℝ} {g : M → ℝ} {x : M} (hh : DifferentiableAt ℝ h (g x))
    (hg : MDiffAt g x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun z ↦ h (g z)) x v = deriv h (g x) * mvfderiv 𝓘(ℝ, E) g x v := by
  have hx : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x :=
    (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)
  have hG := differentiableAt_chart hg
  have hh' : HasDerivAt h (deriv h (g x))
      ((g ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)) := by
    simp only [comp_apply, hx]
    exact hh.hasDerivAt
  have hhg : MDiffAt (fun z ↦ h (g z)) x := hh.comp_mdifferentiableAt hg
  rw [mvfderiv_eq_fderiv_chart hhg, mvfderiv_eq_fderiv_chart hg]
  have hc := (hh'.comp_hasFDerivAt (extChartAt 𝓘(ℝ, E) x x) hG.hasFDerivAt).fderiv
  have hfun : ((fun z ↦ h (g z)) ∘ (extChartAt 𝓘(ℝ, E) x).symm) =
      h ∘ (g ∘ (extChartAt 𝓘(ℝ, E) x).symm) := rfl
  rw [hfun, hc]
  rfl

end Diff

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

section Grad

/-- **Product rule** for the gradient. -/
theorem rgrad_mul {a b : M → ℝ} {y : M} (ha : MDiffAt a y) (hb : MDiffAt b y) :
    rgrad (E := E) (fun z ↦ a z * b z) y = a y • rgrad (E := E) b y + b y • rgrad (E := E) a y := by
  symm
  refine eq_rgrad_iff.2 fun v ↦ ?_
  rw [mvfderiv_fun_mul ha hb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_rgrad, inner_rgrad]
  simp

/-- **Chain rule** for the gradient: `∇(h ∘ g) = h'(g) ∇g`. -/
theorem rgrad_comp {h : ℝ → ℝ} {g : M → ℝ} {y : M} (hh : DifferentiableAt ℝ h (g y))
    (hg : MDiffAt g y) : rgrad (E := E) (fun z ↦ h (g z)) y = deriv h (g y) • rgrad (E := E) g y := by
  symm
  refine eq_rgrad_iff.2 fun v ↦ ?_
  rw [real_inner_smul_left, inner_rgrad, mvfderiv_comp_real hh hg]

theorem rgrad_neg {g : M → ℝ} {y : M} : rgrad (E := E) (fun z ↦ -g z) y = -rgrad (E := E) g y := by
  symm
  refine eq_rgrad_iff.2 fun v ↦ ?_
  rw [inner_neg_left, inner_rgrad, mvfderiv_fun_neg]
  rfl

end Grad

section Lap

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma eventually_mdifferentiableAt {g : M → ℝ} {x : M} (hg : CMDiffAt 2 g x) :
    ∀ᶠ z in 𝓝 x, MDiffAt g z :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hg).mono fun _ hz ↦
    hz.mdifferentiableAt two_ne_zero

/-- **Product rule** for the Laplacian: `Δ(ab) = a Δb + b Δa + 2⟪∇a, ∇b⟫`. -/
theorem rlap_mul {a b : M → ℝ} {x : M} (ha : CMDiffAt 2 a x) (hb : CMDiffAt 2 b x) :
    rlap E (fun z ↦ a z * b z) x =
      a x * rlap E b x + b x * rlap E a x + 2 * ⟪rgrad (E := E) a x, rgrad (E := E) b x⟫ := by
  have hgr : rgrad (E := E) (fun z ↦ a z * b z) =ᶠ[𝓝 x]
      a • rgrad (E := E) b + b • rgrad (E := E) a := by
    filter_upwards [eventually_mdifferentiableAt ha, eventually_mdifferentiableAt hb] with z hza hzb
    rw [rgrad_mul hza hzb]
    rfl
  have hab : CMDiffAt 2 (fun z ↦ a z * b z) x := ha.mul hb
  have hGa := contMDiffAt_rgrad (E := E) (k := 1) le_rfl ha
  have hGb := contMDiffAt_rgrad (E := E) (k := 1) le_rfl hb
  have h1 : MDiffAt (T% (a • rgrad (E := E) b)) x :=
    ((ha.of_le (by norm_num)).smul_section hGb).mdifferentiableAt one_ne_zero
  have h2 : MDiffAt (T% (b • rgrad (E := E) a)) x :=
    ((hb.of_le (by norm_num)).smul_section hGa).mdifferentiableAt one_ne_zero
  have h12 : MDiffAt (T% (a • rgrad (E := E) b + b • rgrad (E := E) a)) x :=
    (((ha.of_le (by norm_num)).smul_section hGb).add_section
      ((hb.of_le (by norm_num)).smul_section hGa)).mdifferentiableAt one_ne_zero
  rw [rlap_eq, rdiv_congr (mdifferentiableAt_rgrad hab) h12 hgr, rdiv_add h1 h2,
    rdiv_smul' (hGb.mdifferentiableAt one_ne_zero) (ha.mdifferentiableAt two_ne_zero),
    rdiv_smul' (hGa.mdifferentiableAt one_ne_zero) (hb.mdifferentiableAt two_ne_zero),
    rlap_eq, rlap_eq, real_inner_comm (rgrad (E := E) b x)]
  ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma contDiffAt_deriv_of_two {h : ℝ → ℝ} {t : ℝ} (hh : ContDiffAt ℝ 2 h t) :
    ContDiffAt ℝ 1 (deriv h) t := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) t := hh.fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ h s 1) t := h1.clm_apply contDiffAt_const
  have e : deriv h = fun s ↦ fderiv ℝ h s 1 := funext fun s ↦ fderiv_apply_one_eq_deriv.symm
  rw [e]
  exact h2

/-- **Chain rule** for the Laplacian: `Δ(h ∘ g) = h'(g) Δg + h''(g) |∇g|²`. -/
theorem rlap_comp {h : ℝ → ℝ} {g : M → ℝ} {x : M} (hh : ContDiffAt ℝ 2 h (g x))
    (hg : CMDiffAt 2 g x) :
    rlap E (fun z ↦ h (g z)) x = deriv h (g x) * rlap E g x +
      deriv (deriv h) (g x) * ⟪rgrad (E := E) g x, rgrad (E := E) g x⟫ := by
  have hhd : ∀ᶠ s in 𝓝 (g x), DifferentiableAt ℝ h s :=
    (hh.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt two_ne_zero
  have hgc : ContinuousAt g x := hg.continuousAt
  have hgr : rgrad (E := E) (fun z ↦ h (g z)) =ᶠ[𝓝 x]
      (fun z ↦ deriv h (g z)) • rgrad (E := E) g := by
    filter_upwards [hgc.eventually hhd, eventually_mdifferentiableAt hg] with z hz hgz
    rw [rgrad_comp hz hgz]
    rfl
  have hhg : CMDiffAt 2 (fun z ↦ h (g z)) x := hh.comp_contMDiffAt hg
  have hd1 : ContDiffAt ℝ 1 (deriv h) (g x) := contDiffAt_deriv_of_two hh
  have hdg : CMDiffAt 1 (fun z ↦ deriv h (g z)) x := hd1.comp_contMDiffAt (hg.of_le (by norm_num))
  have hG := contMDiffAt_rgrad (E := E) (k := 1) le_rfl hg
  have hS : MDiffAt (T% ((fun z ↦ deriv h (g z)) • rgrad (E := E) g)) x :=
    (hdg.smul_section hG).mdifferentiableAt one_ne_zero
  rw [rlap_eq, rdiv_congr (mdifferentiableAt_rgrad hhg) hS hgr,
    rdiv_smul' (hG.mdifferentiableAt one_ne_zero) (hdg.mdifferentiableAt one_ne_zero),
    rgrad_comp (hd1.differentiableAt one_ne_zero) (hg.mdifferentiableAt two_ne_zero),
    real_inner_smul_left, rlap_eq]

end Lap

end IntermediateCurvature
