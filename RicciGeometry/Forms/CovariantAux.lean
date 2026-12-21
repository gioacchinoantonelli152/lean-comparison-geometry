module

public import RicciGeometry.Forms.Covariant
public import RicciGeometry.Forms.Metric
public import IntermediateCurvature.Geometry.JacobiCurvature
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Chart independence, smoothness and tensoriality of `∇` on forms

* `formCov_eq_chart`: `formCov` computed in *any* preferred chart `x₀` whose domain contains the
  point (chart independence);
* `isSmoothForm_formCov`: `z ↦ (∇_{V z} ω)(z)` is a smooth form for a smooth field `V`;
* `TensorField`, `IsSmoothTensor`, `exists_tensor_formCov`: `∇ω` bundled as a smooth section of
  `T*M ⊗ Λ^p T*M`;
* `tensorCov`, `formHess` (second covariant derivative) and their bilinearity.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

open IntermediateCurvature (coordVF)

/-! ### Chart independence -/

/-- **Chart independence of `∇` on forms.** At every point `z` of the domain of the preferred
chart at `x₀`, `∇_v ω` is given by the chart formula of the chart at `x₀` (not only of the chart
centred at `z`), in the coordinates `A = tangentCoordChange z x₀ z`. -/
theorem formCov_eq_chart {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) {x₀ z : M}
    (hz : z ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) z)
    (w : Fin p → TangentSpace 𝓘(ℝ, E) z) :
    formCov om z v w =
      (fderiv ℝ (chartRep om x₀) (extChartAt 𝓘(ℝ, E) x₀ z)
          (tangentCoordChange 𝓘(ℝ, E) z x₀ z v) -
        derivAct (V := E) (LinearMap.toContinuousLinearMap
          (IntermediateCurvature.christoffelLin (E := E) x₀ (extChartAt 𝓘(ℝ, E) x₀ z)
            (tangentCoordChange 𝓘(ℝ, E) z x₀ z v)))
          (chartRep om x₀ (extChartAt 𝓘(ℝ, E) x₀ z)) : E [⋀^Fin p]→L[ℝ] ℝ)
        (fun i ↦ tangentCoordChange 𝓘(ℝ, E) z x₀ z (w i)) := by
  set W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z :=
    fun i ↦ FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E (w i) with hWdef
  have hW : ∀ i, MDiffAt (T% (W i)) z := fun i ↦
    (IntermediateCurvature.contMDiffAt_extend_two (x := z) (w i)).mdifferentiableAt two_ne_zero
  have h1 := chartCov_apply_fields om h hz v W hW
  have h2 := formCov_apply_fields h z v W hW
  have e1 : (fun i ↦ coordVF x₀ (W i) (extChartAt 𝓘(ℝ, E) x₀ z)) =
      fun i ↦ tangentCoordChange 𝓘(ℝ, E) z x₀ z (w i) := funext fun i ↦ by
    rw [IntermediateCurvature.coordVF_eq_tangentCoordChange _ hz]
    exact congrArg _ (FiberBundle.extend_apply_self E (w i))
  have e2 : (fun i ↦ W i z) = w := funext fun i ↦ FiberBundle.extend_apply_self E (w i)
  have h3 := h2.trans h1.symm
  rw [e1, e2] at h3
  exact h3

/-! ### `derivAct` as a bounded bilinear map -/

section DerivActL

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}

theorem norm_derivAct_le (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    ‖derivAct A α‖ ≤ p * ‖A‖ * ‖α‖ := by
  classical
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m ↦ ?_
  rw [derivAct_apply]
  have hterm : ∀ i : Fin p, ‖α (Function.update m i (A (m i)))‖ ≤ ‖α‖ * (‖A‖ * ∏ j, ‖m j‖) :=
    fun i ↦ by
    refine (α.le_opNorm _).trans ?_
    gcongr
    have h1 : ∏ j, ‖Function.update m i (A (m i)) j‖ =
        ‖A (m i)‖ * ∏ j ∈ Finset.univ \ {i}, ‖m j‖ := by
      rw [← Finset.prod_update_of_mem (Finset.mem_univ i)
        (fun j ↦ ‖m j‖) ‖A (m i)‖]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Function.apply_update (fun _ x ↦ ‖x‖)]
    have h2 : ∏ j, ‖m j‖ = ‖m i‖ * ∏ j ∈ Finset.univ \ {i}, ‖m j‖ :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ‖m j‖) (Finset.mem_univ i)).symm.trans
        (by rw [Finset.sdiff_singleton_eq_erase])
    have hP : 0 ≤ ∏ j ∈ Finset.univ \ {i}, ‖m j‖ := Finset.prod_nonneg fun j _ ↦ norm_nonneg _
    rw [h1, h2]
    calc ‖A (m i)‖ * ∏ j ∈ Finset.univ \ {i}, ‖m j‖
        ≤ (‖A‖ * ‖m i‖) * ∏ j ∈ Finset.univ \ {i}, ‖m j‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm _) hP
      _ = ‖A‖ * (‖m i‖ * ∏ j ∈ Finset.univ \ {i}, ‖m j‖) := by ring
  calc ‖∑ i, α (Function.update m i (A (m i)))‖
      ≤ ∑ i, ‖α (Function.update m i (A (m i)))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin p, ‖α‖ * (‖A‖ * ∏ j, ‖m j‖) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = p * ‖A‖ * ‖α‖ * ∏ j, ‖m j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `derivAct` as a continuous bilinear map. -/
def derivActL : (V →L[ℝ] V) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) ↦ derivAct A α)
      derivAct_add derivAct_smul derivAct_add_right
      fun c A α ↦ derivAct_smul_right A c α)
    p fun A α ↦ by simpa [mul_assoc] using norm_derivAct_le A α

theorem derivActL_apply (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivActL A α = derivAct A α := rfl

end DerivActL

/-! ### The Christoffel form as a continuous bilinear map -/

section Christoffel

theorem christoffelLin_of_notMem (x₀ : M) {y : E} (hy : y ∉ (extChartAt 𝓘(ℝ, E) x₀).target)
    (u : E) : IntermediateCurvature.christoffelLin (E := E) x₀ y u = 0 := by
  unfold IntermediateCurvature.christoffelLin
  exact dite_eq_right hy

theorem christoffelLin_add_right (x₀ : M) (y u u' : E) :
    IntermediateCurvature.christoffelLin (E := E) x₀ y (u + u') =
      IntermediateCurvature.christoffelLin x₀ y u + IntermediateCurvature.christoffelLin x₀ y u' := by
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target
  · refine LinearMap.ext fun w ↦ ?_
    rw [LinearMap.add_apply, IntermediateCurvature.christoffelLin_apply hy,
      IntermediateCurvature.christoffelLin_apply hy, IntermediateCurvature.christoffelLin_apply hy,
      IntermediateCurvature.christoffelBilin_comm hy w (u + u'),
      IntermediateCurvature.christoffelBilin_add_left hy,
      IntermediateCurvature.christoffelBilin_comm hy u w,
      IntermediateCurvature.christoffelBilin_comm hy u' w]
  · simp [christoffelLin_of_notMem x₀ hy]

theorem christoffelLin_smul_right (x₀ : M) (y : E) (c : ℝ) (u : E) :
    IntermediateCurvature.christoffelLin (E := E) x₀ y (c • u) =
      c • IntermediateCurvature.christoffelLin x₀ y u := by
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target
  · refine LinearMap.ext fun w ↦ ?_
    rw [LinearMap.smul_apply, IntermediateCurvature.christoffelLin_apply hy,
      IntermediateCurvature.christoffelLin_apply hy,
      IntermediateCurvature.christoffelBilin_smul_right hy c w u]
  · simp [christoffelLin_of_notMem x₀ hy]

/-- `u ↦ Γ(y)(·, u)` as a continuous linear map `E →L (E →L E)`. -/
def christoffelCLM (x₀ : M) (y : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap (IntermediateCurvature.christoffelLin (E := E) x₀ y u)
      map_add' := fun u u' ↦ ContinuousLinearMap.ext fun w ↦ by
        show IntermediateCurvature.christoffelLin (E := E) x₀ y (u + u') w =
          IntermediateCurvature.christoffelLin (E := E) x₀ y u w +
            IntermediateCurvature.christoffelLin (E := E) x₀ y u' w
        rw [christoffelLin_add_right]; rfl
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun w ↦ by
        show IntermediateCurvature.christoffelLin (E := E) x₀ y (c • u) w =
          c • IntermediateCurvature.christoffelLin (E := E) x₀ y u w
        rw [christoffelLin_smul_right]; rfl }

theorem christoffelCLM_apply (x₀ : M) (y u w : E) :
    christoffelCLM x₀ y u w = IntermediateCurvature.christoffelLin (E := E) x₀ y u w := rfl

theorem christoffelCLM_apply' (x₀ : M) (y u : E) :
    christoffelCLM x₀ y u = LinearMap.toContinuousLinearMap
      (IntermediateCurvature.christoffelLin (E := E) x₀ y u) := rfl

theorem contDiffOn_christoffelCLM (x₀ : M) :
    ContDiffOn ℝ ∞ (christoffelCLM (E := E) x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro w
  have h1 : ContDiffOn ℝ ∞ (fun y ↦ IntermediateCurvature.christoffelBilin x₀ y w u)
      (extChartAt 𝓘(ℝ, E) x₀).target := fun y hy ↦
    (IntermediateCurvature.contDiffAt_christoffelBilin hy w u).contDiffWithinAt
  refine h1.congr fun y hy ↦ ?_
  exact IntermediateCurvature.christoffelLin_apply hy u w

end Christoffel

/-! ### Smoothness of the coordinate expression of a field at a point -/

set_option backward.isDefEq.respectTransparency false in
omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coordinate expression of a vector field `C^m` at `z` is `C^m` at `φ z`. -/
theorem contDiffAt_coordVF {m : WithTop ℕ∞} (hm : m + 1 ≤ ∞) {x₀ z : M}
    (hz : z ∈ (chartAt E x₀).source)
    {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hV : CMDiffAt m (T% V) z) :
    ContDiffAt ℝ m (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀ z) := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hy : extChartAt 𝓘(ℝ, E) x₀ z ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hz'
  have hV' : CMDiffAt m (T% V) ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ z)) := by
    rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hz']
  have h := ContMDiffWithinAt.mpullbackWithin_vectorField' (t := univ) (n := ∞) (m := m)
    (s := (extChartAt 𝓘(ℝ, E) x₀).target) (u := range 𝓘(ℝ, E))
    hV'.contMDiffWithinAt (contMDiffWithinAt_extChartAt_symm_range x₀ hy)
    (isInvertible_mfderivWithin_extChartAt_symm hy) hy
    (isOpen_extChartAt_target x₀).uniqueMDiffOn hm (by simp)
    (extChartAt_target_subset_range x₀)
  exact (contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mp h).contDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy)

/-! ### The chart representative of `∇_V ω` -/

theorem chartRep_formCov {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    (V : Π z : M, TangentSpace 𝓘(ℝ, E) z) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    chartRep (fun z ↦ formCov om z (V z)) x₀ y =
      (fderiv ℝ (chartRep om x₀) y (coordVF x₀ V y) -
        derivActL (christoffelCLM x₀ y (coordVF x₀ V y)) (chartRep om x₀ y) :
          E [⋀^Fin p]→L[ℝ] ℝ) := by
  ext m
  rw [chartRep_apply_eq _ x₀ hy m]
  have hz : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have key := formCov_eq_chart h hz (V ((extChartAt 𝓘(ℝ, E) x₀).symm y))
    (fun i ↦ IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) (m i))
  have hφ : extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) = y :=
    (extChartAt 𝓘(ℝ, E) x₀).right_inv hy
  rw [hφ] at key
  have hv : coordVF x₀ V y = tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm y) x₀
      ((extChartAt 𝓘(ℝ, E) x₀).symm y) (V ((extChartAt 𝓘(ℝ, E) x₀).symm y)) := by
    have := IntermediateCurvature.coordVF_eq_tangentCoordChange (x₀ := x₀) V hz
    rwa [hφ] at this
  have hAc : (fun i ↦ tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm y) x₀
      ((extChartAt 𝓘(ℝ, E) x₀).symm y)
      (IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) (m i))) =
      m := funext fun i ↦ IntermediateCurvature.tangentCoordChange_chartFrame hz (m i)
  rw [hAc] at key
  show formCov om _ (V _) _ = _
  rw [key, hv]
  rfl

theorem contDiffAt_chartRep_formCov {k : WithTop ℕ∞} (hk : k ≤ ∞) (hk1 : k + 1 ≤ ∞) {p : ℕ}
    {om : Form E M p} (h : IsSmoothForm om)
    {V : Π z : M, TangentSpace 𝓘(ℝ, E) z} (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hV : ContDiffAt ℝ k (coordVF x₀ V) y) :
    ContDiffAt ℝ k (chartRep (fun z ↦ formCov om z (V z)) x₀) y := by
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀)
  have hc := h.contDiffAt x₀ hy
  have h1 : ContDiffAt ℝ k (fun y' ↦ fderiv ℝ (chartRep om x₀) y' (coordVF x₀ V y')) y :=
    (hc.fderiv_right (m := k) hk1).clm_apply hV
  have hΓ : ContDiffAt ℝ k (christoffelCLM (E := E) x₀) y :=
    ((contDiffOn_christoffelCLM x₀).contDiffAt (ho.mem_nhds hy)).of_le hk
  have h2 : ContDiffAt ℝ k (fun y' ↦ christoffelCLM (E := E) x₀ y' (coordVF x₀ V y')) y :=
    hΓ.clm_apply hV
  have hL : ContDiff ℝ k (derivActL (V := E) (p := p)) := ContinuousLinearMap.contDiff _
  have h3 : ContDiffAt ℝ k (fun y' ↦ derivActL (christoffelCLM (E := E) x₀ y' (coordVF x₀ V y'))
      (chartRep om x₀ y')) y :=
    (hL.comp_contDiffAt y h2).clm_apply (hc.of_le hk)
  refine (h1.sub h3).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hy] with y' hy'
  exact chartRep_formCov h V x₀ hy'

/-- **Smoothness of `∇_V ω`.** For a smooth field `V` and a smooth form `ω`,
`z ↦ (∇_{V z} ω)(z)` is a smooth form. -/
theorem isSmoothForm_formCov {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    {V : Π z : M, TangentSpace 𝓘(ℝ, E) z} (hV : CMDiff ∞ (T% V)) :
    IsSmoothForm (fun z ↦ formCov om z (V z)) := fun x₀ y hy ↦ by
  have hz : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have h1 := contDiffAt_coordVF (by simp) hz (hV ((extChartAt 𝓘(ℝ, E) x₀).symm y))
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h1
  exact (contDiffAt_chartRep_formCov le_rfl (by simp) h x₀ hy h1).contDiffWithinAt

/-! ### `∇ω` as a section of `T*M ⊗ Λ^p T*M` -/

/-- Sections of `T*M ⊗ Λ^p T*M`. -/
abbrev TensorField (p : ℕ) : Type _ := Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] FormAt E p x

/-- Chart representative of a section of `T*M ⊗ Λ^p T*M` (pull-back in both slots). -/
def tensorChartRep {p : ℕ} (T : TensorField (M := M) (E := E) p) (x : M) (y : E) :
    E →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y) ∘L
    T ((extChartAt 𝓘(ℝ, E) x).symm y) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y

/-- Smooth section of `T*M ⊗ Λ^p T*M`: every preferred-chart representative is `C^∞` on the
chart target. -/
def IsSmoothTensor {p : ℕ} (T : TensorField (M := M) (E := E) p) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (tensorChartRep T x) (extChartAt 𝓘(ℝ, E) x).target

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem mfderiv_symm_eq_chartFrame_of_target {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y u =
      IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) u := by
  have h := mfderiv_symm_eq_chartFrame (E := E) (IntermediateCurvature.symm_mem_chart_source hy)
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h
  exact congrArg (fun L : E →L[ℝ] E ↦ L u) h

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem tensorChartRep_apply {p : ℕ} (T : TensorField (M := M) (E := E) p) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u : E) (m : Fin p → E) :
    tensorChartRep T x₀ y u m =
      T ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) u)
        (fun i ↦ IntermediateCurvature.chartFrame (E := E) x₀
          ((extChartAt 𝓘(ℝ, E) x₀).symm y) (m i)) := by
  show T ((extChartAt 𝓘(ℝ, E) x₀).symm y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y u)
    (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y (m i)) = _
  exact congrArg₂ (fun a b ↦ T ((extChartAt 𝓘(ℝ, E) x₀).symm y) a b)
    (mfderiv_symm_eq_chartFrame_of_target hy u)
    (funext fun i ↦ mfderiv_symm_eq_chartFrame_of_target hy (m i))

/-- `∇ω` as a section of `T*M ⊗ Λ^p T*M`: `v ↦ (∇_v ω)(x)`, linear in `v` (in the chart at `x`). -/
def covTensor {p : ℕ} (om : Form E M p) : TensorField (M := M) (E := E) p := fun x ↦
  (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) -
    (derivActL (V := E) (p := p)).flip (om x : E [⋀^Fin p]→L[ℝ] ℝ) ∘L
      christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) : E →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ))

theorem covTensor_apply {p : ℕ} (om : Form E M p) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    covTensor om x v = formCov om x v := rfl

theorem tensorChartRep_covTensor {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x₀ : M)
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    tensorChartRep (covTensor om) x₀ y = fderiv ℝ (chartRep om x₀) y -
      (derivActL (V := E) (p := p)).flip (chartRep om x₀ y) ∘L christoffelCLM x₀ y := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousAlternatingMap.ext fun m ↦ ?_
  rw [tensorChartRep_apply _ x₀ hy u m]
  have hz : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have key := formCov_eq_chart h hz
    (IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) u)
    (fun i ↦ IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) (m i))
  have hφ : extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) = y :=
    (extChartAt 𝓘(ℝ, E) x₀).right_inv hy
  rw [hφ] at key
  have e1 := IntermediateCurvature.tangentCoordChange_chartFrame hz u
  have e2 : (fun i ↦ tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm y) x₀
      ((extChartAt 𝓘(ℝ, E) x₀).symm y)
      (IntermediateCurvature.chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) (m i))) =
      m := funext fun i ↦ IntermediateCurvature.tangentCoordChange_chartFrame hz (m i)
  rw [e1, e2] at key
  exact key

/-- **`∇ω` is a smooth section of `T*M ⊗ Λ^p T*M`.** -/
theorem isSmoothTensor_covTensor {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) :
    IsSmoothTensor (covTensor om) := fun x₀ ↦ by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀
  have h1 : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (chartRep om x₀) y)
      (extChartAt 𝓘(ℝ, E) x₀).target := (h x₀).fderiv_of_isOpen ho (by simp)
  have hL : ContDiff ℝ ∞ ((derivActL (V := E) (p := p)).flip) := ContinuousLinearMap.contDiff _
  have h2 := (hL.comp_contDiffOn (h x₀)).clm_comp (contDiffOn_christoffelCLM x₀)
  exact (h1.sub h2).congr fun y hy ↦ tensorChartRep_covTensor h x₀ hy

/-- The bundled `∇ω`: a smooth section `T` of `T*M ⊗ Λ^p T*M` with `T x v = (∇_v ω)(x)`. -/
theorem exists_isSmoothTensor_formCov {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) :
    ∃ T : TensorField (M := M) (E := E) p, IsSmoothTensor T ∧ ∀ x v, T x v = formCov om x v :=
  ⟨covTensor om, isSmoothTensor_covTensor h, fun _ _ ↦ rfl⟩

end RicciGeometry
