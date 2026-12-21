module

public import RicciGeometry.Forms.AdjointSmooth
public import RicciGeometry.Forms.Prop47Aux
public import RicciGeometry.Forms.Weitzenbock

/-!
# Lemma 4.4: definitions and smoothness of tensor pairings

* `nablaStar T = -Σ_i (∇_{e_i} T)(e_i)` and `covPair ω T = Σ_i ⟨∇_{e_i} ω, T(e_i)⟩`;
* `contMDiffAt_tensor_apply_fields`: `z ↦ T_z(W₀ z)(W₁ z, …, W_p z)` is `C¹` for a smooth tensor `T`;
* `chartRep_tensor_apply`, `differentiableAt_chartRep_tensor_apply`: the chart representative of
  `z ↦ T_z(W z)` for a field `W` differentiable at the base point;
* `continuous_tensorPair`: `z ↦ Σ_i ⟨T₁(e_i), T₂(e_i)⟩` is continuous for smooth tensors.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

open IntermediateCurvature (frameF dualFrame frameTriv coordVF chartFrame)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

/-- **`∇*T`** for a section `T` of `T*M ⊗ Λ^p T*M`: `∇*T = -Σ_i (∇_{e_i} T)(e_i)` (Lemma 4.4 as
definition; adjointness is `integral_covPair`). -/
def nablaStar {p : ℕ} (T : TensorField (M := M) (E := E) p) : Form E M p := fun x ↦
  -∑ i, tensorCov T x (onb x i) (onb x i)

/-- The pairing `⟨∇ω, T⟩ = Σ_i ⟨∇_{e_i} ω, T(e_i)⟩`. -/
def covPair {p : ℕ} (om : Form E M p) (T : TensorField (M := M) (E := E) p) (x : M) : ℝ :=
  ∑ i, formInner (formCov om x (onb x i)) (T x (onb x i))

/-- The pairing `Σ_i ⟨T₁(e_i), T₂(e_i)⟩` of two sections of `T*M ⊗ Λ^p T*M`. -/
def tensorPair {p : ℕ} (T₁ T₂ : TensorField (M := M) (E := E) p) (x : M) : ℝ :=
  ∑ i, formInner (T₁ x (onb x i)) (T₂ x (onb x i))

theorem covPair_eq_tensorPair {p : ℕ} (om : Form E M p) (T : TensorField (M := M) (E := E) p) :
    covPair om T = tensorPair (covTensor om) T := rfl

/-- `∇*∇ = ∇*(∇ ·)` (first line of §4.3, p. 19). -/
theorem roughLap_eq_nablaStar {p : ℕ} (om : Form E M p) :
    roughLap om = nablaStar (covTensor om) := rfl

/-- Frame expansion `∇*∇ω = Σ_i (-∇_{e_i}∇_{E_i}ω + ∇_{∇_{e_i}E_i}ω)`, `E_i = extend e_i`. -/
theorem roughLap_eq_frame {p : ℕ} (om : Form E M p) (x : M) :
    roughLap om x = ∑ i, (-formCov (fun z ↦ formCov om z (extend E (onb x i) z)) x (onb x i) +
      formCov om x (cov (extend E (onb x i)) x (onb x i))) := by
  unfold roughLap formHess
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_sub, sub_eq_neg_add]

/-! ### Smoothness of `z ↦ T_z(W₀ z)(W₁ z, …, W_p z)` -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem contMDiffAt_tensor_apply_fields {p : ℕ} {T : TensorField (M := M) (E := E) p}
    (h : IsSmoothTensor T) {x : M} (W₀ : Π z : M, TangentSpace 𝓘(ℝ, E) z)
    (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW₀ : CMDiffAt 1 (T% W₀) x)
    (hW : ∀ i, CMDiffAt 1 (T% (W i)) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun z ↦ T z (W₀ z) (fun i ↦ W i z)) x := by
  classical
  have hz : x ∈ (chartAt E x).source := mem_chart_source E x
  set φ₀ := extChartAt 𝓘(ℝ, E) x with hφ
  set y := φ₀ x with hy
  have hz' : x ∈ φ₀.source := mem_extChartAt_source x
  have hyt : y ∈ φ₀.target := φ₀.map_source hz'
  have hW₀d : ContDiffAt ℝ 1 (coordVF x W₀) y := contDiffAt_coordVF (m := 1) (by simp) hz hW₀
  have hWd : ∀ i, ContDiffAt ℝ 1 (coordVF x (W i)) y := fun i ↦
    contDiffAt_coordVF (m := 1) (by simp) hz (hW i)
  set f : M → ℝ := fun w ↦ T w (W₀ w) (fun i ↦ W i w) with hf
  set g : E → ℝ := fun y' ↦ tensorChartRep T x y' (coordVF x W₀ y') (fun i ↦ coordVF x (W i) y')
    with hg
  have hfg : f =ᶠ[𝓝 x] g ∘ φ₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds hz'] with w hw
    have hw' : w ∈ (chartAt E x).source := by rwa [extChartAt_source] at hw
    show T w (W₀ w) (fun i ↦ W i w) =
      tensorChartRep T x (φ₀ w) (coordVF x W₀ (φ₀ w)) (fun i ↦ coordVF x (W i) (φ₀ w))
    rw [tensorChartRep_apply T x (φ₀.map_source hw)]
    suffices H : ∀ w' : M, w' = w →
        T w (W₀ w) (fun i ↦ W i w) = T w' (chartFrame (E := E) x w' (coordVF x W₀ (φ₀ w)))
          (fun i ↦ chartFrame (E := E) x w' (coordVF x (W i) (φ₀ w))) from H _ (φ₀.left_inv hw)
    intro w' hw''
    subst hw''
    rw [IntermediateCurvature.chartFrame_coordVF W₀ hw']
    congr 1
    funext i
    exact (IntermediateCurvature.chartFrame_coordVF (W i) hw').symm
  have hTd : ContDiffAt ℝ 1 (tensorChartRep T x) y :=
    ((h x).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hyt)).of_le (by simp)
  have hgd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g y :=
    ContMDiffAt.continuousAlternatingMap_apply (hTd.clm_apply hW₀d).contMDiffAt
      (fun i ↦ (hWd i).contMDiffAt)
  have hφm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ₀ x :=
    (contMDiffAt_extChartAt' (n := ∞) hz).of_le (by simp)
  exact (hgd.comp x hφm).congr_of_eventuallyEq hfg

set_option backward.isDefEq.respectTransparency false in
omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Chart representative of the form `z ↦ T_z(W z)`. -/
theorem chartRep_tensor_apply {p : ℕ} (T : TensorField (M := M) (E := E) p)
    (W : Π z : M, TangentSpace 𝓘(ℝ, E) z) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    chartRep (fun z ↦ (T z (W z) : FormAt E p z)) x y =
      (tensorChartRep T x y (coordVF x W y) : E [⋀^Fin p]→L[ℝ] ℝ) := by
  ext m
  have hz : (extChartAt 𝓘(ℝ, E) x).symm y ∈ (chartAt E x).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have hφ : extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm y) = y :=
    (extChartAt 𝓘(ℝ, E) x).right_inv hy
  have hW := IntermediateCurvature.chartFrame_coordVF W hz
  rw [hφ] at hW
  rw [chartRep_apply_eq _ x hy m, tensorChartRep_apply T x hy, hW]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem differentiableAt_chartRep_tensor_apply {p : ℕ} {T : TensorField (M := M) (E := E) p}
    (h : IsSmoothTensor T) (W : Π z : M, TangentSpace 𝓘(ℝ, E) z) (x : M)
    (hW : MDiffAt (T% W) x) :
    DifferentiableAt ℝ (chartRep (fun z ↦ (T z (W z) : FormAt E p z)) x)
      (extChartAt 𝓘(ℝ, E) x x) := by
  have hz : x ∈ (chartAt E x).source := mem_chart_source E x
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hyt := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have h1 : DifferentiableAt ℝ (tensorChartRep T x) (extChartAt 𝓘(ℝ, E) x x) :=
    ((h x).contDiffAt (ho.mem_nhds hyt)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (coordVF x W) (extChartAt 𝓘(ℝ, E) x x) :=
    differentiableAt_coordVF_of_mem hz hW
  refine (h1.clm_apply h2).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hyt] with y' hy'
  exact chartRep_tensor_apply T W x hy'

/-! ### Continuity of `Σ_i ⟨T₁(e_i), T₂(e_i)⟩` -/

theorem tensorPair_eq_frame {p : ℕ} (T₁ T₂ : TensorField (M := M) (E := E) p) (x : M) {z : M}
    (hz : z ∈ (frameTriv E x).baseSet) :
    tensorPair T₁ T₂ z = ∑ i, formInner (T₁ z (dualFrame E x i z)) (T₂ z (frameF E x i z)) := by
  set B := (frameTriv E x).basisAt (Module.finBasis ℝ E) hz with hB
  have hΦ := adjSumBilinDual B (D := fun i ↦ dualFrame E x i z)
    (fun i w ↦ IntermediateCurvature.inner_dualFrame hz i w) (onb z)
    (LinearMap.mk₂ ℝ (fun u v : TangentSpace 𝓘(ℝ, E) z ↦ formInner (T₁ z u) (T₂ z v))
      (fun u u' v ↦ by rw [map_add, formInner_add_left])
      (fun c u v ↦ by rw [map_smul, formInner_smul_left]; rfl)
      (fun u v v' ↦ by rw [map_add, formInner_add_right])
      (fun c u v ↦ by rw [map_smul, formInner_smul_right]; rfl))
  have hΦ' : ∑ i, formInner (T₁ z (dualFrame E x i z)) (T₂ z (B i)) = tensorPair T₁ T₂ z := hΦ
  simp_rw [hB, ← IntermediateCurvature.frameF_apply hz] at hΦ'
  exact hΦ'.symm

theorem continuousAt_tensorPair {p : ℕ} {T₁ T₂ : TensorField (M := M) (E := E) p}
    (h₁ : IsSmoothTensor T₁) (h₂ : IsSmoothTensor T₂) (x : M) :
    ContinuousAt (tensorPair T₁ T₂) x := by
  classical
  have hev : tensorPair T₁ T₂ =ᶠ[𝓝 x] fun z ↦ ∑ i, ∑ s : Set.powersetCard
      (Fin (Module.finrank ℝ E)) p, T₁ z (dualFrame E x i z) (fun j ↦ dualFrame E x (emb s j) z) *
        T₂ z (frameF E x i z) (fun j ↦ frameF E x (emb s j) z) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    rw [tensorPair_eq_frame T₁ T₂ x hz]
    exact Finset.sum_congr rfl fun i _ ↦
      formInner_eq_sum_frame x hz (T₁ z (dualFrame E x i z)) (T₂ z (frameF E x i z))
  refine ContinuousAt.congr ?_ hev.symm
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun s _ ↦ ?_
  have h1 := contMDiffAt_tensor_apply_fields h₁ (dualFrame E x i)
    (fun j ↦ dualFrame E x (emb s j))
    (IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _) fun j ↦
    IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _
  have h2 := contMDiffAt_tensor_apply_fields h₂ (frameF E x i)
    (fun j ↦ frameF E x (emb s j))
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x _) fun j ↦
    IntermediateCurvature.contMDiffAt_frameF (k := 1) x _
  exact h1.continuousAt.mul h2.continuousAt

theorem continuous_tensorPair {p : ℕ} {T₁ T₂ : TensorField (M := M) (E := E) p}
    (h₁ : IsSmoothTensor T₁) (h₂ : IsSmoothTensor T₂) : Continuous (tensorPair T₁ T₂) :=
  continuous_iff_continuousAt.2 (continuousAt_tensorPair h₁ h₂)

end RicciGeometry
