module

public import IntermediateCurvature.Geometry.ChristoffelLC
public import IntermediateCurvature.Foundations.Curvature

/-!
# The Riemann curvature tensor in coordinates

Let `M` be a Riemannian manifold modelled on `𝓘(ℝ, E)`, `x₀ : M`, `φ = extChartAt 𝓘(ℝ, E) x₀`,
`Γ = christoffelBilin x₀` the bilinear Christoffel form of the preferred chart at `x₀`.

* `christoffelDeriv x₀ y a u w = ∂_a (y ↦ Γ(y)(u, w))`;
  `contDiffAt_christoffelBilin` (smoothness in `y`),
  `hasDerivAt_christoffelBilin_curve` (**chain rule** along curves:
  `(Γ(c)(X, Y))' = DΓ(c)[c'](X, Y) + Γ(c)(X', Y) + Γ(c)(X, Y')`).
* `chartRiemann x₀ y a b c = DΓ[a](b,c) - DΓ[b](a,c) + Γ(a, Γ(b,c)) - Γ(b, Γ(a,c))`, the classical
  coordinate expression of `R(a,b)c = ∇_a∇_b c - ∇_b∇_a c - ∇_[a,b] c`.
* **`curvVec_eq_chartRiemann`**: at the centre of the preferred chart at `x₀`, the Riemann
  curvature `curvVec x₀ a b c` (= `riemannCurvature`, `Foundations/Curvature`) of
  Mathlib's Levi-Civita connection is `chartRiemann x₀ (φ x₀) a b c`. Proof: the curvature field
  formula on the coordinate frame fields `z ↦ e⁻¹(z, a)` (tensoriality `curvField_eq_curvVec`),
  whose coordinate expressions are constant, together with `leviCivitaConnection_eq_coord` and
  `coordVF_leviCivitaConnection'`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Instance shortcuts for nested continuous-linear-map spaces (as in `Geometry/Christoffel`).
local instance instNACGBilinJC : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinJC : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Smoothness of the bilinear Christoffel form and the chain rule -/

section ChainRule

variable {x₀ : M} {y : E}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The derivative of the bilinear Christoffel form in the base point:
`christoffelDeriv x₀ y a u w = ∂_a Γ(y)(u, w)`. -/
def christoffelDeriv (x₀ : M) (y a u w : E) : E :=
  fderiv ℝ (fun y' ↦ christoffelBilin x₀ y' u w) y a

/-- Joint smoothness of `(y, u, w) ↦ Γ(y)(u, w)` on (chart target) × `E` × `E`. -/
lemma contDiffAt_christoffelBilin_joint (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u w : E) :
    ContDiffAt ℝ ∞ (fun q : E × E × E ↦ christoffelBilin x₀ q.1 q.2.1 q.2.2) (y, u, w) := by
  have hq : ∀ v : E, ∀ f : E × E × E → E, ContDiffAt ℝ ∞ f (y, u, w) → f (y, u, w) = v →
      ContDiffAt ℝ ∞ (fun q : E × E × E ↦ christoffel x₀ q.1 (f q)) (y, u, w) := by
    intro v f hf hfv
    have h := contDiffAt_christoffel (x₀ := x₀) hy v
    have hpair : ContDiffAt ℝ ∞ (fun q : E × E × E ↦ (q.1, f q)) (y, u, w) :=
      contDiffAt_fst.prodMk hf
    rw [← hfv] at h
    exact h.comp (y, u, w) hpair
  have h1 := hq (u + w) (fun q ↦ q.2.1 + q.2.2)
    ((contDiffAt_fst.comp _ contDiffAt_snd).add (contDiffAt_snd.comp _ contDiffAt_snd)) rfl
  have h2 := hq u (fun q ↦ q.2.1) (contDiffAt_fst.comp _ contDiffAt_snd) rfl
  have h3 := hq w (fun q ↦ q.2.2) (contDiffAt_snd.comp _ contDiffAt_snd) rfl
  exact ((h1.sub h2).sub h3).const_smul (1 / 2 : ℝ)

/-- Smoothness of `y ↦ Γ(y)(u, w)` on the chart target. -/
lemma contDiffAt_christoffelBilin (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u w : E) :
    ContDiffAt ℝ ∞ (fun y' ↦ christoffelBilin x₀ y' u w) y := by
  have h := contDiffAt_christoffelBilin_joint (x₀ := x₀) hy u w
  have hl : ContDiffAt ℝ ∞ (fun y' : E ↦ ((y', u, w) : E × E × E)) y :=
    contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)
  exact ContDiffAt.comp (f := fun y' : E ↦ ((y', u, w) : E × E × E)) y h hl

lemma hasFDerivAt_christoffelBilin (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u w : E) :
    HasFDerivAt (fun y' ↦ christoffelBilin x₀ y' u w)
      (fderiv ℝ (fun y' ↦ christoffelBilin x₀ y' u w) y) y :=
  ((contDiffAt_christoffelBilin hy u w).differentiableAt (by simp)).hasFDerivAt

lemma christoffelBilin_smul_right (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (c : ℝ) (u w : E) :
    christoffelBilin x₀ y u (c • w) = c • christoffelBilin x₀ y u w := by
  rw [christoffelBilin_comm hy, christoffelBilin_smul_left hy, christoffelBilin_comm hy]

/-- **Chain rule** for the bilinear Christoffel form along curves:
`(Γ(c)(X, Y))' = DΓ(c)[c'](X, Y) + Γ(c)(X', Y) + Γ(c)(X, Y')`. -/
theorem hasDerivAt_christoffelBilin_curve {c X Y : ℝ → E} {c' X' Y' : E} {τ : ℝ}
    (hy : c τ ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (hc : HasDerivAt c c' τ)
    (hX : HasDerivAt X X' τ) (hY : HasDerivAt Y Y' τ) :
    HasDerivAt (fun τ ↦ christoffelBilin x₀ (c τ) (X τ) (Y τ))
      (christoffelDeriv x₀ (c τ) c' (X τ) (Y τ) + christoffelBilin x₀ (c τ) X' (Y τ) +
        christoffelBilin x₀ (c τ) (X τ) Y') τ := by
  set f : E × E × E → E := fun q ↦ christoffelBilin x₀ q.1 q.2.1 q.2.2 with hf
  set q₀ : E × E × E := (c τ, X τ, Y τ) with hq₀
  have hfd : HasFDerivAt f (fderiv ℝ f q₀) q₀ :=
    ((contDiffAt_christoffelBilin_joint hy (X τ) (Y τ)).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun τ ↦ ((c τ, X τ, Y τ) : E × E × E)) (c', X', Y') τ :=
    hc.prodMk (hX.prodMk hY)
  have hcomp := hfd.comp_hasDerivAt τ hcurve
  refine hcomp.congr_deriv ?_
  set L := fderiv ℝ f q₀ with hL
  have hsplit : L (c', X', Y') = L (c', 0, 0) + L (0, X', 0) + L (0, 0, Y') := by
    rw [← map_add, ← map_add]
    simp
  rw [hsplit]
  -- the three partial derivatives
  have p1 : L (c', 0, 0) = christoffelDeriv x₀ (c τ) c' (X τ) (Y τ) := by
    show L (c', (0 : E × E)) = _
    have hl : HasFDerivAt (fun y' : E ↦ ((y', X τ, Y τ) : E × E × E))
        ((ContinuousLinearMap.id ℝ E).prod 0) (c τ) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have h := hfd.comp (c τ) hl
    have h2 := hasFDerivAt_christoffelBilin (x₀ := x₀) hy (X τ) (Y τ)
    have := congrArg (fun T : E →L[ℝ] E ↦ T c') (h.unique h2)
    simpa [christoffelDeriv] using this
  have p2 : L (0, X', 0) = christoffelBilin x₀ (c τ) X' (Y τ) := by
    have hl : HasDerivAt (fun s : ℝ ↦ ((c τ, X τ + s • X', Y τ) : E × E × E)) (0, X', 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (c τ)).prodMk ((((hasDerivAt_id (0 : ℝ)).smul_const X').const_add
        (X τ)).congr_deriv (by simp) |>.prodMk (hasDerivAt_const (0 : ℝ) (Y τ)))
    have h := hfd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hq₀])
    have hlin : (fun s : ℝ ↦ f ((c τ, X τ + s • X', Y τ) : E × E × E)) =
        fun s ↦ christoffelBilin x₀ (c τ) (X τ) (Y τ) + s • christoffelBilin x₀ (c τ) X' (Y τ) := by
      funext s
      simp only [hf]
      rw [christoffelBilin_add_left hy, christoffelBilin_smul_left hy]
    have h2 : HasDerivAt (fun s : ℝ ↦ f ((c τ, X τ + s • X', Y τ) : E × E × E))
        (christoffelBilin x₀ (c τ) X' (Y τ)) 0 := by
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (by simp)
    exact h.unique h2
  have p3 : L (0, 0, Y') = christoffelBilin x₀ (c τ) (X τ) Y' := by
    have hl : HasDerivAt (fun s : ℝ ↦ ((c τ, X τ, Y τ + s • Y') : E × E × E)) (0, 0, Y') 0 := by
      refine (hasDerivAt_const (0 : ℝ) (c τ)).prodMk ((hasDerivAt_const (0 : ℝ) (X τ)).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const Y').const_add (Y τ)).congr_deriv (by simp)))
    have h := hfd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hq₀])
    have hlin : (fun s : ℝ ↦ f ((c τ, X τ, Y τ + s • Y') : E × E × E)) =
        fun s ↦ christoffelBilin x₀ (c τ) (X τ) (Y τ) + s • christoffelBilin x₀ (c τ) (X τ) Y' := by
      funext s
      simp only [hf]
      rw [christoffelBilin_comm hy, christoffelBilin_add_left hy, christoffelBilin_smul_left hy,
        christoffelBilin_comm hy (Y τ), christoffelBilin_comm hy Y']
    have h2 : HasDerivAt (fun s : ℝ ↦ f ((c τ, X τ, Y τ + s • Y') : E × E × E))
        (christoffelBilin x₀ (c τ) (X τ) Y') 0 := by
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (by simp)
    exact h.unique h2
  rw [p1, p2, p3]

/-- `DΓ(y)[a](u, w)` is symmetric in `(u, w)`. -/
lemma christoffelDeriv_comm (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (a u w : E) :
    christoffelDeriv x₀ y a u w = christoffelDeriv x₀ y a w u := by
  have hev : (fun y' ↦ christoffelBilin x₀ y' u w) =ᶠ[𝓝 y]
      fun y' ↦ christoffelBilin x₀ y' w u := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
    exact christoffelBilin_comm hy' u w
  simp only [christoffelDeriv, hev.fderiv_eq]

end ChainRule

/-! ### The curvature tensor in coordinates -/

section Riemann

variable (x₀ : M)

/-- The coordinate expression of the Riemann curvature in the preferred chart at `x₀`:
`R(a,b)c = DΓ[a](b,c) - DΓ[b](a,c) + Γ(a, Γ(b,c)) - Γ(b, Γ(a,c))`. -/
def chartRiemann (y a b c : E) : E :=
  christoffelDeriv x₀ y a b c - christoffelDeriv x₀ y b a c +
    christoffelBilin x₀ y a (christoffelBilin x₀ y b c) -
    christoffelBilin x₀ y b (christoffelBilin x₀ y a c)

/-- The coordinate frame field `∂_a : z ↦ e⁻¹(z, a)` of the preferred chart at `x₀`
(`e` the tangent trivialization at `x₀`). -/
def chartCoordField (a : E) : Π z : M, TangentSpace 𝓘(ℝ, E) z :=
  fun z ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x₀).symm z a

variable {x₀}

lemma contMDiffAt_chartCoordField {z : M} (hz : z ∈ (chartAt E x₀).source) (a : E) :
    CMDiffAt ∞ (T% (chartCoordField x₀ a)) z :=
  ((contMDiffOn_trivializationAt_symm x₀ a) z hz).contMDiffAt
    ((chartAt E x₀).open_source.mem_nhds hz)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coordinate expression of `∂_a` is the constant `a` on the chart target. -/
lemma coordVF_chartCoordField {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (a : E) :
    coordVF x₀ (chartCoordField x₀ a) y = a := by
  have hz := symm_mem_chart_source hy
  have h1 := coordVF_apply (x₀ := x₀) (chartCoordField x₀ a) hz
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h1
  rw [h1]
  exact ((chartFrame_isInvertible hz).inverse_apply_eq).mpr (chartFrame_eq_symm hz a).symm

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma coordVF_chartCoordField_eventuallyEq {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (a : E) : coordVF x₀ (chartCoordField x₀ a) =ᶠ[𝓝 y] fun _ ↦ a := by
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
  exact coordVF_chartCoordField hy' a

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma fderiv_coordVF_chartCoordField {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (a : E) : fderiv ℝ (coordVF x₀ (chartCoordField x₀ a)) y = 0 := by
  rw [(coordVF_chartCoordField_eventuallyEq hy a).fderiv_eq]
  exact fderiv_const_apply a

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma chartCoordField_self (a : E) : chartCoordField x₀ a x₀ = a :=
  (coordVF_self (x₀ := x₀) (chartCoordField x₀ a)).symm.trans
    (coordVF_chartCoordField (mem_extChartAt_target x₀) a)

/-- The coordinate expression of `∇_{∂_b} ∂_c` is `y ↦ Γ(y)(b, c)` near the centre. -/
lemma coordVF_cov_chartCoordField (b c : E) :
    coordVF x₀ (fun z ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
        (chartCoordField x₀ c) z (chartCoordField x₀ b z)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀)]
      fun y ↦ christoffelBilin x₀ y b c := by
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)] with y hy
  have hz := symm_mem_chart_source hy
  have h := coordVF_leviCivitaConnection' hz
    ((contMDiffAt_chartCoordField hz b).mdifferentiableAt (by simp))
    ((contMDiffAt_chartCoordField hz c).mdifferentiableAt (by simp))
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h
  rw [h, fderiv_coordVF_chartCoordField hy, coordVF_chartCoordField hy,
    coordVF_chartCoordField hy, zero_apply, zero_add]

/-- `∇_{∂_a} ∇_{∂_b} ∂_c` at the centre of the chart. -/
lemma cov_cov_chartCoordField (a b c : E) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
        (fun z ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
          (chartCoordField x₀ c) z (chartCoordField x₀ b z)) x₀ (chartCoordField x₀ a x₀) =
      christoffelDeriv x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) a b c +
        christoffelBilin x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) a
          (christoffelBilin x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) b c) := by
  have hs := mem_chart_source E x₀
  have hA := contMDiffAt_chartCoordField hs a
  have hB := contMDiffAt_chartCoordField hs b
  have hC := contMDiffAt_chartCoordField hs c
  have hBC := IsC2.cov (hB.of_le (by simp)) (hC.of_le (by simp))
  have h := leviCivitaConnection_eq_coord (hA.mdifferentiableAt (by simp))
    (hBC.mdifferentiableAt one_ne_zero)
  have hev := coordVF_cov_chartCoordField (x₀ := x₀) b c
  have hval : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M (chartCoordField x₀ c) x₀
      (chartCoordField x₀ b x₀) = christoffelBilin x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) b c :=
    (coordVF_self (x₀ := x₀) (fun z ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
      (chartCoordField x₀ c) z (chartCoordField x₀ b z))).symm.trans hev.self_of_nhds
  rw [h, hev.fderiv_eq, hval, chartCoordField_self]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The Riemann curvature in coordinates** at the centre of the preferred chart at `x₀`:
`R(a,b)c = DΓ[a](b,c) - DΓ[b](a,c) + Γ(a, Γ(b,c)) - Γ(b, Γ(a,c))`, for the curvature
`curvVec` (= `curvTensor`, = `riemannCurvature`) of Mathlib's Levi-Civita connection. -/
theorem curvVec_eq_chartRiemann (a b c : E) :
    curvVec x₀ a b c = chartRiemann x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) a b c := by
  have hs := mem_chart_source E x₀
  have hA := contMDiffAt_chartCoordField hs a
  have hB := contMDiffAt_chartCoordField hs b
  have hC := contMDiffAt_chartCoordField hs c
  have h := curvField_eq_curvVec (hA.of_le (by simp)) (hB.of_le (by simp)) (hC.of_le (by simp))
  rw [chartCoordField_self, chartCoordField_self, chartCoordField_self] at h
  rw [← h, curvField]
  have hbr : mlieBracket 𝓘(ℝ, E) (chartCoordField x₀ a) (chartCoordField x₀ b) x₀ = 0 := by
    rw [mlieBracket_eq_coord, fderiv_coordVF_chartCoordField (mem_extChartAt_target x₀),
      fderiv_coordVF_chartCoordField (mem_extChartAt_target x₀)]
    simp
  rw [hbr, map_zero, sub_zero, cov_cov_chartCoordField, cov_cov_chartCoordField, chartRiemann]
  abel

/-- The curvature in coordinates, paired with the metric at the centre of the chart. -/
theorem inner_curvVec_eq_chartRiemann (a b c d : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) x₀) _ (curvVec x₀ a b c) d =
      chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀)
        (chartRiemann x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) a b c) d := by
  rw [curvVec_eq_chartRiemann, chartMetric_center]

end Riemann

end IntermediateCurvature
