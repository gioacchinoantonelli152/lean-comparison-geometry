module

public import RicciGeometry.Forms.WeitzenbockAlg
public import RicciGeometry.Forms.Contractions
public import RicciGeometry.Forms.RicciIdentity
public import RicciGeometry.Forms.WeitzAlgebra

/-!
# The Weitzenböck formula `Δ_H = ∇*∇ + R_p` and `δ² = 0`

* `roughLap ω x = −Σ_i ∇²_{e_i,e_i} ω`, the rough Laplacian `∇*∇` (frame formula of Lemma 4.4);
* `hodgeLap_eq_roughLap_add_weitz`: for a smooth `p`-form `ω` and every `x`,
  `Δ_H ω (x) = ∇*∇ ω (x) + R_p (ω x)`, in every degree `p` (for `p = 0`, `R_0 = 0` and
  `Δ_H = δ d`);
* `codiff_codiff`: `δ δ ω = 0` for a smooth form `ω`.

Proof of the Weitzenböck formula (frame-free version of the printed one): by `∇` commuting with `d` and `δ`
(`formCov_formD`, `formCov_codiff`), `dδω + δdω = −Σ_{ij} (ε_j ι_i ∇²_{j,i} + ι_i ε_j ∇²_{i,j}) ω`;
then `ι_i ε_j + ε_j ι_i = δ_{ij}` and the Ricci identity `∇²_{u,v} ω − ∇²_{v,u} ω = R_{u,v} ω`.
For `δ²`: `δδω = Σ_{ij} ι_i ι_j ∇²_{i,j} ω` and the Ricci identity reduces it to the first Bianchi
identity (`sum_interior_derivAct_curv`).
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

/-- The rough Laplacian `∇*∇ ω = −Σ_i ∇²_{e_i,e_i} ω` (frame formula of Lemma 4.4). -/
def roughLap {p : ℕ} (om : Form E M p) : Form E M p := fun x ↦
  -∑ i, formHess om x (onb x i) (onb x i)

/-- Lemma 4.3 (1) (S3) does not use smoothness of the form: the proof only uses the pointwise
definition of `formCov` and the symmetry of the Christoffel symbols. -/
theorem formD_eq_sum_wedge_formCov_any {p : ℕ} (om : Form E M p) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    formD om x = ∑ j, wedge1 (innerSL ℝ (b j)) (formCov om x (b j)) := by
  let D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ := fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x)
  exact (formD_eq_alt_tangent om x).trans
    (alternatizeUncurryFin_eq_sum_wedge1 (V := TangentSpace 𝓘(ℝ, E) x) b D
      (christoffelAct (E := E) (M := M) x (om x : E [⋀^Fin p]→L[ℝ] ℝ)) (alt_christoffelAct_tangent x _)
      (formCov om x) (fun v ↦ formCov_eq_sub_act om x v))

/-- **S8**: the Weitzenböck formula `Δ_H ω = ∇*∇ ω + R_p ω`, in every degree. -/
theorem hodgeLap_eq_roughLap_add_weitz {p : ℕ} (om : Form E M p) (h : IsSmoothForm om) (x : M) :
    hodgeLap p om x = roughLap om x + weitz p (om x) := by
  cases p with
  | zero =>
    have e := lap_alg_zero (onb x) (fun i j ↦ formHess om x (onb x i) (onb x j))
    have e2 : codiff (formD om) x = -∑ i, interior (onb x i) (formCov (formD om) x (onb x i)) := rfl
    show codiff (formD om) x = roughLap om x + weitz 0 (om x)
    rw [e2]
    simp only [formCov_formD h x]
    rw [e]
    simp [roughLap, weitz]
  | succ p =>
    have e := lap_alg (onb x) (fun i j ↦ formHess om x (onb x i) (onb x j))
      (fun i j ↦ curvAct (onb x i) (onb x j) (om x))
      (fun i j ↦ formHess_sub_formHess h x (onb x i) (onb x j))
    have e1 : formD (codiff om) x = ∑ j, wedge1 (innerSL ℝ (onb x j))
        (-∑ i, interior (onb x i) (formHess om x (onb x j) (onb x i))) := by
      rw [formD_eq_sum_wedge_formCov_any (codiff om) x (onb x)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [formCov_codiff h x (onb x j)]
    have e2 : codiff (formD om) x = -∑ i, interior (onb x i)
        (∑ j, wedge1 (innerSL ℝ (onb x j)) (formHess om x (onb x i) (onb x j))) := by
      show -∑ i, interior (onb x i) (formCov (formD om) x (onb x i)) = _
      simp only [formCov_formD h x]
    show formD (codiff om) x + codiff (formD om) x = _
    rw [e1, e2, e]
    rfl

/-- **`δ² = 0`**, pointwise on any manifold (Ricci identity and the first Bianchi identity). -/
theorem codiff_codiff {p : ℕ} (om : Form E M (p + 2)) (h : IsSmoothForm om) :
    codiff (codiff om) = 0 := by
  funext x
  have e1 : codiff (codiff om) x = ∑ i, ∑ j, interior (onb x i)
      (interior (onb x j) (formHess om x (onb x i) (onb x j))) := by
    show -∑ i, interior (onb x i) (formCov (codiff om) x (onb x i)) = _
    simp only [formCov_codiff h x, interior_neg, interior_sum, neg_neg, Finset.sum_neg_distrib]
  rw [e1]
  exact sum_interior_interior_hess (onb x) (curvTensor x) (om x)
    (fun i j ↦ formHess om x (onb x i) (onb x j))
    (fun i j ↦ formHess_sub_formHess h x (onb x i) (onb x j))

end RicciGeometry
