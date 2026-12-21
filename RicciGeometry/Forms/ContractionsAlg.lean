module

public import RicciGeometry.Forms.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Algebra and calculus behind `∇δ` and `∇d`

* `sum_bilin_dual`: basis independence of `Σ_i Φ(E^i, E_i)` for a basis and its metric dual;
* `sum_bilin_dual_cancel`: the cancellation of the connection terms of a frame and its dual;
* the product rule for `y ↦ ι_{c(y)} r(y)` and `y ↦ θ ∧ r(y)` in a normed space (`fderiv_interior`,
  `fderiv_wedge1_const`);
* the pure algebra of the two Leibniz rules.
-/

@[expose] public section

noncomputable section

open Function Filter
open scoped RealInnerProductSpace Topology

namespace RicciGeometry

section FrameAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {N : Type*} [AddCommGroup N] [Module ℝ N]

/-- Basis independence of `Σ_i Φ(E^i, E_i)` for a basis `B` of `V` and its metric dual `D`. -/
theorem sum_bilin_dual (B : Module.Basis ι ℝ V) {D : ι → V}
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (e : OrthonormalBasis κ ℝ V)
    (Φ : V →ₗ[ℝ] V →ₗ[ℝ] N) :
    ∑ i, Φ (D i) (B i) = ∑ k, Φ (e k) (e k) := by
  classical
  have hexp : ∀ u : V, u = ∑ k, ⟪e k, u⟫ • e k := fun u ↦ (e.sum_repr' u).symm
  have key : ∀ k l : κ, ∑ i, ⟪e k, D i⟫ * ⟪e l, B i⟫ = if l = k then 1 else 0 := by
    intro k l
    have h1 : e k = ∑ i, ⟪D i, e k⟫ • B i := by
      conv_lhs => rw [← B.sum_repr (e k)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hD]
    have h2 : ⟪e l, e k⟫ = ∑ i, ⟪D i, e k⟫ * ⟪e l, B i⟫ := by
      conv_lhs => rw [h1]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
    rw [orthonormal_iff_ite.mp e.orthonormal] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (e k)]
  have step : ∀ i, Φ (D i) (B i) =
      ∑ k, ∑ l, (⟪e k, D i⟫ * ⟪e l, B i⟫) • Φ (e k) (e l) := by
    intro i
    conv_lhs => rw [hexp (D i), hexp (B i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, key]
  simp

/-- The connection terms of a frame and of its dual frame cancel: if `⟪A' u, w⟫ = ⟪u, -A w⟫`,
then `Σ_i Φ(A' E^i, E_i) + Σ_i Φ(E^i, A E_i) = 0`. -/
theorem sum_bilin_dual_cancel (B : Module.Basis ι ℝ V) {D : ι → V}
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (e : OrthonormalBasis κ ℝ V)
    (A A' : V →L[ℝ] V) (hskew : ∀ u w, ⟪A' u, w⟫ = ⟪u, (-A) w⟫)
    (Φ : V →ₗ[ℝ] V →ₗ[ℝ] N) :
    ∑ i, Φ (A' (D i)) (B i) + ∑ i, Φ (D i) (A (B i)) = 0 := by
  classical
  let Ψ : V →ₗ[ℝ] V →ₗ[ℝ] N := LinearMap.mk₂ ℝ (fun u w ↦ Φ (A' u) w + Φ u (A w))
    (fun u u' w ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c u w ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun u w w' ↦ by simp only [map_add]; abel)
    (fun c u w ↦ by simp only [map_smul, smul_add])
  have h := sum_bilin_dual B hD e Ψ
  have h' : ∑ i, Φ (A' (D i)) (B i) + ∑ i, Φ (D i) (A (B i)) = ∑ k, (Φ (A' (e k)) (e k) +
      Φ (e k) (A (e k))) := by
    rw [← Finset.sum_add_distrib]
    exact h
  rw [h', Finset.sum_add_distrib]
  have hexp : ∀ u : V, u = ∑ k, ⟪e k, u⟫ • e k := fun u ↦ (e.sum_repr' u).symm
  have e1 : ∀ k, Φ (A' (e k)) (e k) = -∑ l, ⟪e k, A (e l)⟫ • Φ (e l) (e k) := by
    intro k
    conv_lhs => rw [hexp (A' (e k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have : ⟪e l, A' (e k)⟫ = -⟪e k, A (e l)⟫ := by
      rw [real_inner_comm, hskew, neg_apply, inner_neg_right]
    rw [this, neg_smul]
  have e2 : ∀ k, Φ (e k) (A (e k)) = ∑ l, ⟪e l, A (e k)⟫ • Φ (e k) (e l) := by
    intro k
    conv_lhs => rw [hexp (A (e k))]
    simp only [map_sum, map_smul]
  simp_rw [e1, e2]
  rw [Finset.sum_neg_distrib, Finset.sum_comm (f := fun k l ↦ ⟪e k, A (e l)⟫ • Φ (e l) (e k))]
  exact neg_add_cancel _

end FrameAlgebra

section Leibniz

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ}

theorem neg_one_smul_alt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}
    (α : V [⋀^Fin p]→L[ℝ] ℝ) : (-1 : ℝ) • α = -α := by
  ext w
  simp

/-- Algebra of the Leibniz rule for `ι_V η` in a chart. -/
theorem interior_leibniz_alg (Γ : W →L[ℝ] W) (c0 dc : W) (r0 Dr : W [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    (interior dc r0 + interior c0 Dr) - derivAct Γ (interior c0 r0) =
      interior (dc + Γ c0) r0 + interior c0 (Dr - derivAct Γ r0) := by
  rw [derivAct_interior, interior_add_left, interior_sub]
  abel

/-- Algebra of the Leibniz rule for `θ ∧ η` with a constant coefficient covector. -/
theorem wedge1_leibniz_alg (Γ : W →L[ℝ] W) (c : W →L[ℝ] ℝ) (r0 Dr : W [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 c Dr - derivAct Γ (wedge1 c r0) =
      wedge1 c (Dr - derivAct Γ r0) - wedge1 (c.comp Γ) r0 := by
  rw [derivAct_wedge1, wedge1_sub_right]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- `ι_c r` as a continuous bilinear expression. -/
theorem fderiv_interior {f : Type*} [NormedAddCommGroup f] [NormedSpace ℝ f]
    {c : f → W} {r : f → W [⋀^Fin (p + 1)]→L[ℝ] ℝ} {y : f}
    (hc : DifferentiableAt ℝ c y) (hr : DifferentiableAt ℝ r y) (u : f) :
    fderiv ℝ (fun y' ↦ interior (c y') (r y')) y u =
      interior (fderiv ℝ c y u) (r y) + interior (c y) (fderiv ℝ r y u) := by
  let ℓ := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := p)).toContinuousLinearMap
  have hℓr : HasFDerivAt (fun y' ↦ ℓ (r y')) (ℓ.comp (fderiv ℝ r y)) y :=
    ℓ.hasFDerivAt.comp y hr.hasFDerivAt
  have h := hℓr.clm_apply hc.hasFDerivAt
  have e : (fun y' ↦ interior (c y') (r y')) = fun y' ↦ (ℓ (r y')) (c y') := rfl
  rw [e, h.fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `θ ∧ r` for a constant covector. -/
theorem fderiv_wedge1_const {f : Type*} [NormedAddCommGroup f] [NormedSpace ℝ f]
    (θ : W →L[ℝ] ℝ) {r : f → W [⋀^Fin p]→L[ℝ] ℝ} {y : f}
    (hr : DifferentiableAt ℝ r y) (u : f) :
    fderiv ℝ (fun y' ↦ wedge1 θ (r y')) y u = wedge1 θ (fderiv ℝ r y u) := by
  let ℓ : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ (n := p)).comp
      (ContinuousLinearMap.smulRightL ℝ W (W [⋀^Fin p]→L[ℝ] ℝ) θ)
  have h : HasFDerivAt (fun y' ↦ ℓ (r y')) (ℓ.comp (fderiv ℝ r y)) y :=
    ℓ.hasFDerivAt.comp y hr.hasFDerivAt
  have e : (fun y' ↦ wedge1 θ (r y')) = fun y' ↦ ℓ (r y') := rfl
  rw [e, h.fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem differentiableAt_interior {f : Type*} [NormedAddCommGroup f] [NormedSpace ℝ f]
    {c : f → W} {r : f → W [⋀^Fin (p + 1)]→L[ℝ] ℝ} {y : f}
    (hc : DifferentiableAt ℝ c y) (hr : DifferentiableAt ℝ r y) :
    DifferentiableAt ℝ (fun y' ↦ interior (c y') (r y')) y := by
  let ℓ := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := p)).toContinuousLinearMap
  exact ((ℓ.differentiableAt.comp y hr).clm_apply hc :)

set_option backward.isDefEq.respectTransparency false in
theorem differentiableAt_wedge1_const {f : Type*} [NormedAddCommGroup f] [NormedSpace ℝ f]
    (θ : W →L[ℝ] ℝ) {r : f → W [⋀^Fin p]→L[ℝ] ℝ} {y : f}
    (hr : DifferentiableAt ℝ r y) :
    DifferentiableAt ℝ (fun y' ↦ wedge1 θ (r y')) y := by
  let ℓ : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ (n := p)).comp
      (ContinuousLinearMap.smulRightL ℝ W (W [⋀^Fin p]→L[ℝ] ℝ) θ)
  exact ℓ.differentiableAt.comp y hr

end Leibniz

end RicciGeometry
