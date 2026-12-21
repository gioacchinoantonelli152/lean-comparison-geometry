module

public import RicciGeometry.Forms.HodgeLapBasicAux

/-!
# Basic properties of the Hodge Laplacian

* `hodgeLap_zero_apply`: for a smooth function `f`, `Δ_H f = -Δ f` with
  `Δ = rlap = div ∘ grad`;
* `formD_hodgeLap`, `codiff_hodgeLap`: `d` and `δ` commute with `Δ_H`
  (from `d² = 0` and `δ² = 0`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Exercise 4.5 (2)**: on a function `f`, `Δ_H f = -Δ f` (`Δ = rlap`). -/
theorem hodgeLap_zero_apply (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (x : M) :
    hodgeLap 0 (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, E) z) (Fin 0) (f z)) x Fin.elim0 = -rlap E f x :=
  codiff_formD_zero_apply hf (fun _ ↦ rfl) x

/-! ### `d` and `δ` commute with `Δ_H` -/

variable {p : ℕ}

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
  (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem formD_zero_form : formD (0 : Form E M p) = 0 := by
  have h := formD_smul (E := E) (M := M) 0 (0 : Form E M p)
  simpa using h

theorem chartRep_zero_form (x : M) : chartRep (0 : Form E M p) x = 0 := by
  funext y
  ext m
  exact rfl

theorem codiff_zero_form : codiff (0 : Form E M (p + 1)) = 0 := by
  funext x
  have h : ∀ v : TangentSpace 𝓘(ℝ, E) x, formCov (0 : Form E M (p + 1)) x v = 0 := fun v ↦ by
    have h0 := formCov_smul_form (η := (0 : Form E M (p + 1))) x 0
      (by rw [chartRep_zero_form]; exact differentiableAt_const _) v
    simpa using h0
  show -∑ i, interior (onb x i) (formCov (0 : Form E M (p + 1)) x (onb x i)) = 0
  have hz : ∀ v : TangentSpace 𝓘(ℝ, E) x, (interior v (0 : FormAt E (p + 1) x) : FormAt E p x) = 0 :=
    fun v ↦ by ext w; simp [interior_apply]
  simp [h, hz]

theorem codiff_add {a b : Form E M (p + 1)} (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    codiff (a + b) = codiff a + codiff b := by
  funext x
  have hda := (ha.contDiffAt x (mem_extChartAt_target x)).differentiableAt (by simp)
  have hdb := (hb.contDiffAt x (mem_extChartAt_target x)).differentiableAt (by simp)
  show -∑ i, interior (onb x i) (formCov (a + b) x (onb x i)) =
    (-∑ i, interior (onb x i) (formCov a x (onb x i))) +
      (-∑ i, interior (onb x i) (formCov b x (onb x i)))
  simp only [formCov_add_form x hda hdb, interior_add, Finset.sum_add_distrib, neg_add]

/-- **S7 (3)** (Ex 4.5 (3)): `d Δ_H = Δ_H d` on smooth forms (by `d² = 0`). -/
theorem formD_hodgeLap {om : Form E M p} (h : IsSmoothForm om) :
    formD (hodgeLap p om) = hodgeLap (p + 1) (formD om) := by
  have hdd := formD_formD h
  cases p with
  | zero =>
    show formD (codiff (formD om)) = formD (codiff (formD om)) + codiff (formD (formD om))
    rw [hdd, codiff_zero_form, add_zero]
  | succ q =>
    have hc := isSmoothForm_codiff h
    have h1 : IsSmoothForm (formD (codiff om)) := isSmoothForm_formD hc
    have h2 : IsSmoothForm (codiff (formD om)) := isSmoothForm_codiff (isSmoothForm_formD h)
    show formD (formD (codiff om) + codiff (formD om)) =
      formD (codiff (formD om)) + codiff (formD (formD om))
    rw [formD_add h1 h2, formD_formD hc, hdd, codiff_zero_form, zero_add, add_zero]

/-- **S7 (3)** (Ex 4.5 (3)): `δ Δ_H = Δ_H δ` on smooth forms (by `δ² = 0`). -/
theorem codiff_hodgeLap (om : Form E M (p + 1)) (h : IsSmoothForm om) :
    codiff (hodgeLap (p + 1) om) = hodgeLap p (codiff om) := by
  have h1 : IsSmoothForm (formD (codiff om)) := isSmoothForm_formD (isSmoothForm_codiff h)
  have h2 : IsSmoothForm (codiff (formD om)) := isSmoothForm_codiff (isSmoothForm_formD h)
  have hd := isSmoothForm_formD h
  cases p with
  | zero =>
    show codiff (formD (codiff om) + codiff (formD om)) = codiff (formD (codiff om))
    rw [codiff_add h1 h2, codiff_codiff (p := 0) (formD om) hd, add_zero]
  | succ q =>
    show codiff (formD (codiff om) + codiff (formD om)) =
      formD (codiff (codiff om)) + codiff (formD (codiff om))
    rw [codiff_add h1 h2, codiff_codiff (p := q + 1) (formD om) hd, add_zero,
      codiff_codiff (p := q) om h, formD_zero_form, zero_add]

end RicciGeometry
