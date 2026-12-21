module

public import IntermediateCurvature.Geometry.ExpMap
public import IntermediateCurvature.Foundations.LeviCivitaSmooth
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The chart Christoffel form is the Levi-Civita connection (G2)

Let `M` be a Riemannian manifold modelled on `𝓘(ℝ, E)`, `x₀ : M`, `φ = extChartAt 𝓘(ℝ, E) x₀`,
`G = chartMetric x₀` and `Γ = christoffel x₀` (`Geometry/Christoffel`).

* `christoffelBilin x₀ y u w`: the symmetric bilinear Christoffel form, the polarization of the
  quadratic form `christoffel x₀ y`; `chartMetric_christoffelBilin` is the classical Koszul
  formula `G(Γ(u,w), z) = ½ (∂_u G(w,z) + ∂_w G(u,z) - ∂_z G(u,w))`;
  `christoffelBilin_self`, `christoffelBilin_comm`, `christoffelBilin_add_left`,
  `christoffelBilin_smul_left`; metric compatibility `chartMetric_christoffelBilin_compat`:
  `G(Γ(a,u), w) + G(u, Γ(a,w)) = ∂_a G(u,w)`.
* `coordVF x₀ V : E → E`: the coordinate expression of a vector field `V` in the chart at `x₀`
  (the pull-back of `V` by `φ⁻¹`, as used in Mathlib's definition of `mlieBracket`);
  `chartFrame_coordVF`: `V z = ∂(coordVF x₀ V (φ z))` (coordinate frame expansion).
* **`leviCivitaConnection_eq_coord`** (G2): for vector fields `X`, `Y` differentiable at `x₀`,
  `∇_X Y (x₀) = D(coordVF x₀ Y)(φ x₀)(X x₀) + Γ(φ x₀)(X x₀, Y x₀)`, where
  `∇ = CovariantDerivative.leviCivitaConnection` is Mathlib's Levi-Civita connection.
* **`coordVF_leviCivitaConnection`** (G2 at every point of the chart): for `z` in the chart
  domain and `X`, `Y` differentiable at `z`, the coordinates of `∇_X Y (z)` in the chart at `x₀`
  are `DŶ(φ z)(X̂(φ z)) + Γ(φ z)(X̂, Ŷ)` (`coordVF_leviCivitaConnection'`: the same for the
  coordinate expression of the field `∇_X Y`); proved from the centre case by the transformation
  laws `christoffelBilin_transition` and `coordVF_chartTrans`.
* **`isChartGeodesicAt_iff_leviCivita`**: for an integral curve `γ` of a vector field `Y`
  differentiable at `γ t` (so `γ' = Y ∘ γ` near `t`), the geodesic equation holds at `t` iff
  `∇_{γ'(t)} Y = 0`, i.e. the velocity is parallel in the Levi-Civita sense;
  `isGeodesicOn_iff_leviCivita` is the version on an open set of times.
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
local notation "⟪" X ", " Y "⟫ᶠ" => fun x ↦ inner ℝ (X x) (Y x)

local instance instNACGBilinLC : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinLC : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTrilinLC : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTrilinLC : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### The bilinear Christoffel form -/

section Bilin

variable {x₀ : M} {y : E}

/-- The derivative of the chart metric is symmetric in its last two arguments. -/
lemma chartMetricDeriv_symm (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (a u w : E) :
    chartMetricDeriv x₀ y a u w = chartMetricDeriv x₀ y a w u := by
  have h := ((contDiffAt_chartMetric hy).differentiableAt (by simp)).hasFDerivAt
  have h1 := (h.clm_apply (hasFDerivAt_const u y)).clm_apply (hasFDerivAt_const w y)
  have h2 := (h.clm_apply (hasFDerivAt_const w y)).clm_apply (hasFDerivAt_const u y)
  have heq : (fun y' ↦ chartMetric x₀ y' u w) = fun y' ↦ chartMetric x₀ y' w u :=
    funext fun y' ↦ chartMetric_symm x₀ y' u w
  rw [heq] at h1
  have := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) (h1.unique h2)
  simpa using this

/-- The **bilinear Christoffel form** `Γ(y)(u, w)` of the preferred chart at `x₀`: the
polarization of the quadratic form `christoffel x₀ y`. -/
def christoffelBilin (x₀ : M) (y u w : E) : E :=
  (1 / 2 : ℝ) • (christoffel x₀ y (u + w) - christoffel x₀ y u - christoffel x₀ y w)

/-- **Koszul formula** for the bilinear Christoffel form:
`G(Γ(u,w), z) = ½ (∂_u G(w,z) + ∂_w G(u,z) - ∂_z G(u,w))`. -/
theorem chartMetric_christoffelBilin (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u w z : E) :
    chartMetric x₀ y (christoffelBilin x₀ y u w) z =
      1 / 2 * (chartMetricDeriv x₀ y u w z + chartMetricDeriv x₀ y w u z -
        chartMetricDeriv x₀ y z u w) := by
  simp only [christoffelBilin, map_smul, map_sub, smul_apply,
    sub_apply, smul_eq_mul, chartMetric_christoffel hy]
  have s1 := chartMetricDeriv_symm hy z w u
  simp only [map_add, add_apply]
  rw [s1]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma christoffelBilin_ext (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) {q q' : E}
    (h : ∀ z, chartMetric x₀ y q z = chartMetric x₀ y q' z) : q = q' :=
  chartMetric_injective hy (ContinuousLinearMap.ext h)

theorem christoffelBilin_self (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    christoffelBilin x₀ y v v = christoffel x₀ y v := by
  refine christoffelBilin_ext hy fun z ↦ ?_
  rw [chartMetric_christoffelBilin hy, chartMetric_christoffel hy]
  ring

theorem christoffelBilin_comm (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u w : E) :
    christoffelBilin x₀ y u w = christoffelBilin x₀ y w u := by
  refine christoffelBilin_ext hy fun z ↦ ?_
  rw [chartMetric_christoffelBilin hy, chartMetric_christoffelBilin hy,
    chartMetricDeriv_symm hy z u w]
  ring

theorem christoffelBilin_add_left (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u u' w : E) :
    christoffelBilin x₀ y (u + u') w = christoffelBilin x₀ y u w + christoffelBilin x₀ y u' w := by
  refine christoffelBilin_ext hy fun z ↦ ?_
  rw [map_add, add_apply, chartMetric_christoffelBilin hy,
    chartMetric_christoffelBilin hy, chartMetric_christoffelBilin hy]
  simp only [map_add, add_apply]
  ring

theorem christoffelBilin_smul_left (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (c : ℝ)
    (u w : E) : christoffelBilin x₀ y (c • u) w = c • christoffelBilin x₀ y u w := by
  refine christoffelBilin_ext hy fun z ↦ ?_
  rw [map_smul, smul_apply, chartMetric_christoffelBilin hy,
    chartMetric_christoffelBilin hy]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- **Metric compatibility** of the Christoffel form:
`G(Γ(a,u), w) + G(u, Γ(a,w)) = ∂_a G(u,w)`. -/
theorem chartMetric_christoffelBilin_compat (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (a u w : E) :
    chartMetric x₀ y (christoffelBilin x₀ y a u) w +
        chartMetric x₀ y u (christoffelBilin x₀ y a w) = chartMetricDeriv x₀ y a u w := by
  rw [chartMetric_symm x₀ y u, chartMetric_christoffelBilin hy, chartMetric_christoffelBilin hy,
    chartMetricDeriv_symm hy a w u]
  ring

end Bilin

/-! ### Coordinate expressions of vector fields -/

section Coord

variable {x₀ : M}

variable (x₀) in
/-- The **coordinate expression** of a vector field `V` in the preferred chart at `x₀`: the
pull-back of `V` by `φ⁻¹`, `y ↦ (Dφ⁻¹(y))⁻¹ V(φ⁻¹ y)`. This is the expression used in Mathlib's
definition of `VectorField.mlieBracket`. -/
def coordVF (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) : E → E :=
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm V (range 𝓘(ℝ, E))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The derivative of `φ⁻¹` is the coordinate frame. -/
lemma mfderivWithin_extChartAt_symm_eq_chartFrame {z : M} (hz : z ∈ (chartAt E x₀).source) :
    (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) x₀ z) : E →L[ℝ] E) = chartFrame (E := E) x₀ z := by
  rw [← TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hz]
  ext u
  rw [Trivialization.symmL_apply (R := ℝ) _ hz u]
  exact (chartFrame_eq_symm hz u).symm

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma chartFrame_isInvertible {z : M} (hz : z ∈ (chartAt E x₀).source) :
    (chartFrame (E := E) x₀ z).IsInvertible := by
  rw [← mfderivWithin_extChartAt_symm_eq_chartFrame hz]
  exact isInvertible_mfderivWithin_extChartAt_symm
    ((extChartAt 𝓘(ℝ, E) x₀).map_source (by rwa [extChartAt_source]))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma chartFrame_inverse_apply {z : M} (hz : z ∈ (chartAt E x₀).source) (v : E) :
    chartFrame (E := E) x₀ z ((chartFrame (E := E) x₀ z).inverse v) = v :=
  (((chartFrame_isInvertible hz).inverse_apply_eq (y := v)).mp rfl).symm

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma chartFrame_inverse_eq {z : M} (hz : z ∈ (chartAt E x₀).source) (v : E) :
    (chartFrame (E := E) x₀ z).inverse v = tangentCoordChange 𝓘(ℝ, E) z x₀ z v := by
  rw [(chartFrame_isInvertible hz).inverse_apply_eq]
  have h₀ : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  exact (tangentCoordChange_self (mem_extChartAt_source z)).symm.trans
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source z, h₀⟩, mem_extChartAt_source z⟩).symm

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma coordVF_apply (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) {z : M}
    (hz : z ∈ (chartAt E x₀).source) :
    coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ z) = (chartFrame (E := E) x₀ z).inverse (V z) := by
  have hz' : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ z) = z :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
  have key : ∀ z' : M, z' = z →
      ((mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) x₀ z) : E →L[ℝ] E)).inverse (V z') =
        (chartFrame (E := E) x₀ z).inverse (V z) := by
    rintro _ rfl
    rw [mfderivWithin_extChartAt_symm_eq_chartFrame hz]
    rfl
  exact key _ hz'

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Coordinate frame expansion**: `V z = ∂(coordVF x₀ V (φ z))`. -/
lemma chartFrame_coordVF (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) {z : M}
    (hz : z ∈ (chartAt E x₀).source) :
    chartFrame (E := E) x₀ z (coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ z)) = V z := by
  rw [coordVF_apply V hz]
  exact chartFrame_inverse_apply hz (V z)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coordinate expression in terms of the tangent coordinate change. -/
lemma coordVF_eq_tangentCoordChange (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) {z : M}
    (hz : z ∈ (chartAt E x₀).source) :
    coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ z) = tangentCoordChange 𝓘(ℝ, E) z x₀ z (V z) := by
  rw [coordVF_apply V hz]
  exact chartFrame_inverse_eq hz (V z)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- At the centre of the chart, the coordinate expression is the vector itself. -/
lemma coordVF_self (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) :
    coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ x₀) = V x₀ := by
  rw [coordVF_eq_tangentCoordChange V (mem_chart_source E x₀)]
  exact tangentCoordChange_self (mem_extChartAt_source x₀)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coordinate expression of a vector field differentiable at `x₀` is differentiable at the
centre of the chart. -/
lemma differentiableAt_coordVF {V : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : MDiffAt (T% V) x₀) :
    DifferentiableAt ℝ (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀ x₀) := by
  have h := (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  have hs : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' univ ∩ range 𝓘(ℝ, E) = univ := by simp
  rw [hs] at h
  exact h.differentiableAt univ_mem

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chart metric at the centre of the chart is the Riemannian metric at `x₀`. -/
lemma chartMetric_center (u w : E) :
    chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) u w =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x₀) _ u w := by
  rw [chartMetric_apply]
  have key : ∀ z : M, z = x₀ →
      @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (chartFrame (E := E) x₀ z u)
        (chartFrame (E := E) x₀ z w) = @inner ℝ (TangentSpace 𝓘(ℝ, E) x₀) _ u w := by
    intro z hz
    subst z
    have h1 : chartFrame (E := E) x₀ x₀ u = u := tangentCoordChange_self (mem_extChartAt_source x₀)
    have h2 : chartFrame (E := E) x₀ x₀ w = w := tangentCoordChange_self (mem_extChartAt_source x₀)
    rw [h1, h2]
  exact key _ (extChartAt_to_inv x₀)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The inner product of two vector fields in coordinates. -/
lemma inner_eq_chartMetric_coordVF (V W : Π x : M, TangentSpace 𝓘(ℝ, E) x) {z : M}
    (hz : z ∈ (chartAt E x₀).source) :
    ⟪V, W⟫ᶠ z =
      chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ z) (coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ z))
        (coordVF x₀ W (extChartAt 𝓘(ℝ, E) x₀ z)) := by
  have hz' : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ z) = z :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
  have key : ∀ z' : M, z' = z →
      @inner ℝ (TangentSpace 𝓘(ℝ, E) z') _
        (chartFrame (E := E) x₀ z' (coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ z)))
        (chartFrame (E := E) x₀ z' (coordVF x₀ W (extChartAt 𝓘(ℝ, E) x₀ z))) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (V z) (W z) := by
    rintro _ rfl
    rw [chartFrame_coordVF V hz, chartFrame_coordVF W hz]
  rw [chartMetric_apply]
  exact (key _ hz').symm

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- **The Lie bracket in coordinates** at the centre of the chart. -/
lemma mlieBracket_eq_coord (V W : Π x : M, TangentSpace 𝓘(ℝ, E) x) :
    mlieBracket 𝓘(ℝ, E) V W x₀ =
      fderiv ℝ (coordVF x₀ W) (extChartAt 𝓘(ℝ, E) x₀ x₀)
          (coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ x₀)) -
        fderiv ℝ (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀ x₀)
          (coordVF x₀ W (extChartAt 𝓘(ℝ, E) x₀ x₀)) := by
  have hs : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' univ ∩ range 𝓘(ℝ, E) = univ := by simp
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id, hs, lieBracketWithin_univ]
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma inner_mlieBracket_eq_coord (U V W : Π x : M, TangentSpace 𝓘(ℝ, E) x) :
    ⟪U, mlieBracket 𝓘(ℝ, E) V W⟫ᶠ x₀ =
      chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) (U x₀)
          (fderiv ℝ (coordVF x₀ W) (extChartAt 𝓘(ℝ, E) x₀ x₀) (V x₀)) -
        chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) (U x₀)
          (fderiv ℝ (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀ x₀) (W x₀)) := by
  rw [← map_sub, chartMetric_center (E := E) (x₀ := x₀) (U x₀)]
  have h := mlieBracket_eq_coord (E := E) (x₀ := x₀) V W
  rw [coordVF_self V, coordVF_self W] at h
  exact congrArg _ h

/-- **Derivative of an inner product in coordinates** at the centre of the chart:
`d⟪V, W⟫(x₀)(a) = ∂_a G(V̂, Ŵ) + G(DV̂ a, Ŵ) + G(V̂, DŴ a)`. -/
lemma mvfderiv_inner_eq_coord {V W : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : MDiffAt (T% V) x₀) (hW : MDiffAt (T% W) x₀) (a : E) :
    mvfderiv 𝓘(ℝ, E) ⟪V, W⟫ᶠ x₀ a =
      chartMetricDeriv x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) a (V x₀) (W x₀) +
        chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀)
          (fderiv ℝ (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀ x₀) a) (W x₀) +
        chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) (V x₀)
          (fderiv ℝ (coordVF x₀ W) (extChartAt 𝓘(ℝ, E) x₀ x₀) a) := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set y₀ := φ x₀ with hy₀
  set g : E → ℝ := fun y ↦ chartMetric x₀ y (coordVF x₀ V y) (coordVF x₀ W y) with hg
  have hG : HasFDerivAt (chartMetric x₀) (chartMetricDeriv x₀ y₀) y₀ :=
    ((contDiffAt_chartMetric (mem_extChartAt_target x₀)).differentiableAt (by simp)).hasFDerivAt
  have hgd := (hG.clm_apply (differentiableAt_coordVF hV).hasFDerivAt).clm_apply
      (differentiableAt_coordVF hW).hasFDerivAt
  have hev : ⟪V, W⟫ᶠ =ᶠ[𝓝 x₀] g ∘ φ := by
    filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with z hz
    exact inner_eq_chartMetric_coordVF V W hz
  have hφm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀) :=
    (mdifferentiableAt_extChartAt (mem_chart_source E x₀)).hasMFDerivAt
  have hφm' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ (ContinuousLinearMap.id ℝ E) := by
    have h := hφm
    rwa [mfderiv_extChartAt_self] at h
  have hgm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y₀ (fderiv ℝ g y₀) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hgd.differentiableAt.hasFDerivAt
  have hf := (hgm.comp x₀ hφm').congr_of_eventuallyEq hev
  have hval : mvfderiv 𝓘(ℝ, E) ⟪V, W⟫ᶠ x₀ a = fderiv ℝ g y₀ a := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ⟪V, W⟫ᶠ x₀ a = _
    rw [hf.mfderiv]
    rfl
  rw [hval, hgd.fderiv]
  have e1 : coordVF x₀ V y₀ = V x₀ := coordVF_self V
  have e2 : coordVF x₀ W y₀ = W x₀ := coordVF_self W
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [e1, e2]
  ring

end Coord

/-! ### The Levi-Civita connection in coordinates -/

section LeviCivita

variable {x₀ : M}

set_option backward.isDefEq.respectTransparency false in
/-- **G2: the chart Christoffel form is Mathlib's Levi-Civita connection.** For vector fields
`X`, `Y` differentiable at `x₀`, in the preferred chart at `x₀` (whose coordinate frame is the
identity at `x₀`):
`∇_X Y (x₀) = D(coordVF x₀ Y)(φ x₀)(X x₀) + Γ(φ x₀)(X x₀, Y x₀)`. -/
theorem leviCivitaConnection_eq_coord {X Y : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : MDiffAt (T% X) x₀) (hY : MDiffAt (T% Y) x₀) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x₀ (X x₀) =
      fderiv ℝ (coordVF x₀ Y) (extChartAt 𝓘(ℝ, E) x₀ x₀) (X x₀) +
        christoffelBilin x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) (X x₀) (Y x₀) := by
  have hy₀ : extChartAt 𝓘(ℝ, E) x₀ x₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    mem_extChartAt_target x₀
  refine christoffelBilin_ext hy₀ fun a ↦ ?_
  -- the coordinate frame field `∂_a`
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x₀ with he
  set Z : Π x : M, TangentSpace 𝓘(ℝ, E) x := fun z ↦ e.symm z a with hZdef
  have hZ : MDiffAt (T% Z) x₀ :=
    (((contMDiffOn_trivializationAt_symm x₀ a) x₀ (mem_chart_source E x₀)).contMDiffAt
      ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))).mdifferentiableAt
      (by simp)
  have hZc : coordVF x₀ Z =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀)] fun _ ↦ a := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy₀] with y hy
    have hz := symm_mem_chart_source hy
    have h1 := coordVF_apply (x₀ := x₀) Z hz
    rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h1
    rw [h1]
    exact ((chartFrame_isInvertible hz).inverse_apply_eq).mpr (chartFrame_eq_symm hz a).symm
  have hZ0 : Z x₀ = a := (coordVF_self (x₀ := x₀) Z).symm.trans hZc.self_of_nhds
  have hDZ : fderiv ℝ (coordVF x₀ Z) (extChartAt 𝓘(ℝ, E) x₀ x₀) = 0 := by
    rw [hZc.fderiv_eq]; exact fderiv_const_apply a
  -- Koszul formula
  have hK : inner ℝ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x₀ (X x₀)) (Z x₀) =
      koszul X Y Z x₀ :=
    CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, E) hX hY hZ
  unfold koszul at hK
  rw [mvfderiv_inner_eq_coord (E := E) hY hZ (X x₀),
    mvfderiv_inner_eq_coord (E := E) hZ hX (Y x₀),
    mvfderiv_inner_eq_coord (E := E) hX hY (Z x₀), inner_mlieBracket_eq_coord,
    inner_mlieBracket_eq_coord, inner_mlieBracket_eq_coord, hDZ] at hK
  have hZ0' : (Z x₀ : E) = a := hZ0
  rw [← hZ0', chartMetric_center (E := E) (x₀ := x₀)
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x₀ (X x₀)) (Z x₀), hK,
    map_add, add_apply, chartMetric_christoffelBilin hy₀,
    chartMetricDeriv_symm (E := E) hy₀ (Y x₀) (Z x₀) (X x₀),
    chartMetric_symm (E := E) x₀ _ (Y x₀) (fderiv ℝ (coordVF x₀ X) (extChartAt 𝓘(ℝ, E) x₀ x₀) (Z x₀)),
    chartMetric_symm (E := E) x₀ _ (Z x₀)
      (fderiv ℝ (coordVF x₀ X) (extChartAt 𝓘(ℝ, E) x₀ x₀) (Y x₀)),
    chartMetric_symm (E := E) x₀ _ (Z x₀)
      (fderiv ℝ (coordVF x₀ Y) (extChartAt 𝓘(ℝ, E) x₀ x₀) (X x₀))]
  simp only [zero_apply, map_zero]
  ring

end LeviCivita

/-! ### Geodesics have parallel velocity -/

section Geodesic

set_option backward.isDefEq.respectTransparency false in
/-- **Geodesic equation = parallel velocity (Levi-Civita sense).** Let `γ` be an integral curve
near `t` of a vector field `Y` (so `γ' = Y ∘ γ` near `t`) with `Y` differentiable at `γ t`.
Then `γ` satisfies the geodesic equation at `t` iff `∇_{γ'(t)} Y = 0`, where `∇` is Mathlib's
`CovariantDerivative.leviCivitaConnection`. -/
theorem isChartGeodesicAt_iff_leviCivita {γ : ℝ → M} {Y : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    {t : ℝ} (hγ : IsMIntegralCurveAt γ Y t) (hY : MDiffAt (T% Y) (γ t)) :
    IsChartGeodesicAt E (γ t) γ t ↔
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y (γ t) (Y (γ t)) = 0 := by
  have hcont : ContinuousAt γ t := hγ.self_of_nhds.continuousAt
  have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E (γ t)).source :=
    hcont.preimage_mem_nhds ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t)))
  have hder : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E (γ t)).source ∧
      HasDerivAt (chartCurve E (γ t) γ) (coordVF (γ t) Y (chartCurve E (γ t) γ s)) s := by
    filter_upwards [hγ, hsrc] with s hs hsx
    refine ⟨hsx, ?_⟩
    have h1 := hasDerivAt_chartCurve_of_hasMFDerivAt hs
    have h2 := hasDerivAt_chartCurve_change hs.continuousAt (mem_chart_source E (γ s)) hsx h1
    rw [← coordVF_eq_tangentCoordChange Y hsx] at h2
    exact h2
  have hy₀ : extChartAt 𝓘(ℝ, E) (γ t) (γ t) ∈ (extChartAt 𝓘(ℝ, E) (γ t)).target :=
    mem_extChartAt_target (γ t)
  have hcd : HasDerivAt (chartCurve E (γ t) γ) (Y (γ t)) t := by
    have h := hder.self_of_nhds.2
    rwa [show chartCurve E (γ t) γ t = extChartAt 𝓘(ℝ, E) (γ t) (γ t) from rfl,
      coordVF_self] at h
  have hdct : deriv (chartCurve E (γ t) γ) t = Y (γ t) := hcd.deriv
  have hderiv : deriv (chartCurve E (γ t) γ) =ᶠ[𝓝 t]
      coordVF (γ t) Y ∘ chartCurve E (γ t) γ := hder.mono fun s hs ↦ hs.2.deriv
  have hcomp : HasDerivAt (coordVF (γ t) Y ∘ chartCurve E (γ t) γ)
      (fderiv ℝ (coordVF (γ t) Y) (extChartAt 𝓘(ℝ, E) (γ t) (γ t)) (Y (γ t))) t :=
    (differentiableAt_coordVF hY).hasFDerivAt.comp_hasDerivAt t hcd
  have hdd := hcomp.congr_of_eventuallyEq hderiv
  rw [leviCivitaConnection_eq_coord hY hY, christoffelBilin_self hy₀]
  constructor
  · intro h
    have h2 := h.2
    rw [hdct] at h2
    rw [hdd.unique h2]
    exact neg_add_cancel _
  · intro h
    refine ⟨hder.mono fun s hs ↦ ⟨hs.1, hs.2.differentiableAt.hasDerivAt⟩, ?_⟩
    rw [hdct]
    have : fderiv ℝ (coordVF (γ t) Y) (extChartAt 𝓘(ℝ, E) (γ t) (γ t)) (Y (γ t)) =
        -christoffel (γ t) (extChartAt 𝓘(ℝ, E) (γ t) (γ t)) (Y (γ t)) :=
      eq_neg_of_add_eq_zero_left h
    rw [this] at hdd
    exact hdd

/-- **Geodesics = curves with parallel velocity**, on a set of times: for an integral curve `γ`
of a vector field `Y` differentiable along `γ`, `γ` is a geodesic on `s` iff
`∇_{γ'} Y = 0` along `γ` on `s`. -/
theorem isGeodesicOn_iff_leviCivita {γ : ℝ → M} {Y : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    {s : Set ℝ} (hγ : ∀ t ∈ s, IsMIntegralCurveAt γ Y t)
    (hY : ∀ t ∈ s, MDiffAt (T% Y) (γ t)) :
    IsGeodesicOn E γ s ↔ ∀ t ∈ s,
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y (γ t) (Y (γ t)) = 0 := by
  rw [isGeodesicOn_iff_chartAt]
  exact forall₂_congr fun t ht ↦ isChartGeodesicAt_iff_leviCivita (hγ t ht) (hY t ht)

end Geodesic

/-! ### Change of chart -/

section Transition

/-- **Transformation law of the bilinear Christoffel form** under `τ = φ₁ ∘ φ₀⁻¹`:
`Dτ(y) Γ₀(y)(u,w) = Γ₁(τ y)(Dτ(y) u, Dτ(y) w) + D²τ(y)(u,w)`. -/
theorem christoffelBilin_transition {x₀ x₁ : M} {y : E}
    (hy : y ∈ chartTransSource (E := E) x₀ x₁) (u w : E) :
    fderiv ℝ (chartTrans x₀ x₁) y (christoffelBilin x₀ y u w) =
      christoffelBilin x₁ (chartTrans x₀ x₁ y) (fderiv ℝ (chartTrans x₀ x₁) y u)
          (fderiv ℝ (chartTrans x₀ x₁) y w) +
        fderiv ℝ (fderiv ℝ (chartTrans x₀ x₁)) y u w := by
  have hτ : ContDiffAt ℝ ∞ (chartTrans (E := E) x₀ x₁) y := contDiffAt_chartTrans hy
  have hBsymm : ∀ a b, fderiv ℝ (fderiv ℝ (chartTrans (E := E) x₀ x₁)) y a b =
      fderiv ℝ (fderiv ℝ (chartTrans (E := E) x₀ x₁)) y b a := fun a b ↦
    (hτ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) a b
  simp only [christoffelBilin, map_smul, map_sub, christoffel_transition hy, map_add, add_apply]
  rw [hBsymm w u]
  module

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Change of chart for coordinate expressions of vector fields**:
`V̂₁(φ₁ w) = Dτ(φ₀ w) V̂₀(φ₀ w)` for `τ = φ₁ ∘ φ₀⁻¹`. -/
lemma coordVF_chartTrans (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) {x₀ x₁ w : M}
    (h₀ : w ∈ (chartAt E x₀).source) (h₁ : w ∈ (chartAt E x₁).source) :
    coordVF x₁ V (extChartAt 𝓘(ℝ, E) x₁ w) =
      fderiv ℝ (chartTrans x₀ x₁) (extChartAt 𝓘(ℝ, E) x₀ w)
        (coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ w)) := by
  have h₀' : w ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have h₁' : w ∈ (extChartAt 𝓘(ℝ, E) x₁).source := by rwa [extChartAt_source]
  rw [coordVF_eq_tangentCoordChange V h₁, coordVF_eq_tangentCoordChange V h₀,
    fderiv_chartTrans ((extChartAt 𝓘(ℝ, E) x₀).map_source h₀'),
    (extChartAt 𝓘(ℝ, E) x₀).left_inv h₀']
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source w, h₀'⟩, h₁'⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- **G2 at an arbitrary point of the chart.** For vector fields `X`, `Y` differentiable at a
point `z` of the domain of the preferred chart at `x₀`, the coordinates of `∇_X Y (z)` in that
chart are `DŶ(φ z)(X̂(φ z)) + Γ(φ z)(X̂(φ z), Ŷ(φ z))`, with `V̂ = coordVF x₀ V`. -/
theorem coordVF_leviCivitaConnection {x₀ z : M} (hz : z ∈ (chartAt E x₀).source)
    {X Y : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : MDiffAt (T% X) z) (hY : MDiffAt (T% Y) z) :
    tangentCoordChange 𝓘(ℝ, E) z x₀ z (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y z (X z)) =
      fderiv ℝ (coordVF x₀ Y) (extChartAt 𝓘(ℝ, E) x₀ z) (coordVF x₀ X (extChartAt 𝓘(ℝ, E) x₀ z)) +
        christoffelBilin x₀ (extChartAt 𝓘(ℝ, E) x₀ z) (coordVF x₀ X (extChartAt 𝓘(ℝ, E) x₀ z))
          (coordVF x₀ Y (extChartAt 𝓘(ℝ, E) x₀ z)) := by
  set τ := chartTrans (E := E) z x₀ with hτdef
  set σ := chartTrans (E := E) x₀ z with hσdef
  set y₁ := extChartAt 𝓘(ℝ, E) z z with hy₁def
  set y₀ := extChartAt 𝓘(ℝ, E) x₀ z with hy₀def
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hy₁t : y₁ ∈ (extChartAt 𝓘(ℝ, E) z).target := mem_extChartAt_target z
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hz'
  have hsymm₁ : (extChartAt 𝓘(ℝ, E) z).symm y₁ = z := extChartAt_to_inv z
  have hsymm₀ : (extChartAt 𝓘(ℝ, E) x₀).symm y₀ = z := (extChartAt 𝓘(ℝ, E) x₀).left_inv hz'
  have hy₁s : y₁ ∈ chartTransSource (E := E) z x₀ :=
    mem_chartTransSource_iff.mpr ⟨hy₁t, by rw [hsymm₁]; exact hz⟩
  have hy₀s : y₀ ∈ chartTransSource (E := E) x₀ z :=
    mem_chartTransSource_iff.mpr ⟨hy₀t, by rw [hsymm₀]; exact mem_chart_source E z⟩
  have hτy₁ : τ y₁ = y₀ := by
    show extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) z).symm y₁) = y₀
    rw [hsymm₁]
  have hσy₀ : σ y₀ = y₁ := by
    show extChartAt 𝓘(ℝ, E) z ((extChartAt 𝓘(ℝ, E) x₀).symm y₀) = y₁
    rw [hsymm₀]
  have hA : fderiv ℝ τ y₁ = tangentCoordChange 𝓘(ℝ, E) z x₀ z := by
    rw [hτdef, fderiv_chartTrans hy₁t, hsymm₁]
  -- smoothness of the transitions
  have hτs : ContDiffAt ℝ ∞ τ y₁ := contDiffAt_chartTrans hy₁s
  have hσs : ContDiffAt ℝ ∞ σ y₀ := contDiffAt_chartTrans hy₀s
  have hAd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y₁) y₁ :=
    ((hτs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  -- coordinates of `Y` in the two charts
  set Ŷ₁ := coordVF z Y with hŶ₁
  set Ŷ₀ := coordVF x₀ Y with hŶ₀
  have hŶ₁d : HasFDerivAt Ŷ₁ (fderiv ℝ Ŷ₁ y₁) y₁ := (differentiableAt_coordVF hY).hasFDerivAt
  -- `Ŷ₀ ∘ τ = Dτ · Ŷ₁` near `y₁`
  have hev₁ : Ŷ₀ ∘ τ =ᶠ[𝓝 y₁] fun y ↦ fderiv ℝ τ y (Ŷ₁ y) := by
    filter_upwards [(isOpen_chartTransSource (E := E) z x₀).mem_nhds hy₁s] with y hy
    obtain ⟨hyt, hyx⟩ := mem_chartTransSource_iff.mp hy
    have hw := symm_mem_chart_source hyt
    have h := coordVF_chartTrans (x₀ := z) (x₁ := x₀) Y hw hyx
    rw [(extChartAt 𝓘(ℝ, E) z).right_inv hyt] at h
    exact h
  -- `Ŷ₀ = Dτ(σ ·) · Ŷ₁(σ ·)` near `y₀`, hence `Ŷ₀` is differentiable at `y₀`
  have hev₀ : Ŷ₀ =ᶠ[𝓝 y₀] fun y ↦ fderiv ℝ τ (σ y) (Ŷ₁ (σ y)) := by
    filter_upwards [(isOpen_chartTransSource (E := E) x₀ z).mem_nhds hy₀s] with y hy
    obtain ⟨hyt, hyz⟩ := mem_chartTransSource_iff.mp hy
    have hw := symm_mem_chart_source hyt
    have h := coordVF_chartTrans (x₀ := z) (x₁ := x₀) Y hyz hw
    rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hyt] at h
    exact h
  have hŶ₀d : DifferentiableAt ℝ Ŷ₀ y₀ := by
    have hσd : DifferentiableAt ℝ σ y₀ := hσs.differentiableAt (by simp)
    have h1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ τ (σ y)) y₀ := by
      have := hAd.differentiableAt
      rw [← hσy₀] at this
      exact this.comp y₀ hσd
    have h2 : DifferentiableAt ℝ (fun y ↦ Ŷ₁ (σ y)) y₀ := by
      have := hŶ₁d.differentiableAt
      rw [← hσy₀] at this
      exact this.comp y₀ hσd
    exact (h1.clm_apply h2).congr_of_eventuallyEq hev₀
  -- differentiate `Ŷ₀ ∘ τ = Dτ · Ŷ₁` at `y₁`
  have hL : HasFDerivAt (Ŷ₀ ∘ τ) ((fderiv ℝ Ŷ₀ y₀).comp (fderiv ℝ τ y₁)) y₁ := by
    have h := hŶ₀d.hasFDerivAt
    rw [← hτy₁] at h
    have := h.comp y₁ (hτs.differentiableAt (by simp)).hasFDerivAt
    rwa [hτy₁] at this
  have hR := hAd.clm_apply hŶ₁d
  have hD := congrArg (fun L : E →L[ℝ] E ↦ L (X z)) (hL.unique (hR.congr_of_eventuallyEq hev₁))
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply] at hD
  -- the identity at the centre `z`, transported by `Dτ(y₁)`
  have hc : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y z (X z) =
      fderiv ℝ Ŷ₁ y₁ (X z) + christoffelBilin z y₁ (X z) (Y z) :=
    leviCivitaConnection_eq_coord hX hY
  have hX₀ : coordVF x₀ X y₀ = fderiv ℝ τ y₁ (X z) := by
    have h := coordVF_chartTrans (x₀ := z) (x₁ := x₀) X (mem_chart_source E z) hz
    rw [coordVF_self] at h
    exact h
  have hY₀ : Ŷ₀ y₀ = fderiv ℝ τ y₁ (Y z) := by
    have h := coordVF_chartTrans (x₀ := z) (x₁ := x₀) Y (mem_chart_source E z) hz
    rw [coordVF_self] at h
    exact h
  have hY₁ : Ŷ₁ y₁ = Y z := coordVF_self Y
  have hΓ : fderiv ℝ τ y₁ (christoffelBilin z y₁ (X z) (Y z)) =
      christoffelBilin x₀ y₀ (fderiv ℝ τ y₁ (X z)) (fderiv ℝ τ y₁ (Y z)) +
        fderiv ℝ (fderiv ℝ τ) y₁ (X z) (Y z) := by
    rw [← hτy₁]
    exact christoffelBilin_transition hy₁s (X z) (Y z)
  rw [← hA, hc, map_add, hΓ, hX₀, hY₀]
  rw [hY₁] at hD
  rw [hD]
  abel

/-- `coordVF` form of `coordVF_leviCivitaConnection`: the coordinate expression of the vector
field `∇_X Y` in the chart at `x₀` is `DŶ · X̂ + Γ(X̂, Ŷ)` at every point where `X`, `Y` are
differentiable. -/
theorem coordVF_leviCivitaConnection' {x₀ z : M} (hz : z ∈ (chartAt E x₀).source)
    {X Y : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : MDiffAt (T% X) z) (hY : MDiffAt (T% Y) z) :
    coordVF x₀ (fun w ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y w (X w))
        (extChartAt 𝓘(ℝ, E) x₀ z) =
      fderiv ℝ (coordVF x₀ Y) (extChartAt 𝓘(ℝ, E) x₀ z) (coordVF x₀ X (extChartAt 𝓘(ℝ, E) x₀ z)) +
        christoffelBilin x₀ (extChartAt 𝓘(ℝ, E) x₀ z) (coordVF x₀ X (extChartAt 𝓘(ℝ, E) x₀ z))
          (coordVF x₀ Y (extChartAt 𝓘(ℝ, E) x₀ z)) := by
  rw [coordVF_eq_tangentCoordChange _ hz]
  exact coordVF_leviCivitaConnection hz hX hY

end Transition

end IntermediateCurvature
