module

public import RicciGeometry.Forms.Lemma43
public import RicciGeometry.Forms.AdjointAlg

/-!
# Smoothness and support for the adjointness of `d` and `δ`

* `contMDiffAt_apply_fields`: `z ↦ ω_z(W_1 z, …, W_p z)` is `C¹` at `x` for a smooth form `ω` and
  fields `C¹` at `x`;
* `continuous_formInner`: `z ↦ ⟨ω_z, η_z⟩` is continuous for smooth forms (frame formula);
* `chartRep_interior_field`, `isSmoothForm_codiff`: `δω` is a smooth form (frame formula
  `δω = -Σ_i ι_{E^i} ∇_{E_i} ω` near every point, chart representatives);
* `formD_eq_zero_of_notMem`, `codiff_eq_zero_of_notMem`: `d` and `δ` are local.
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

/-! ### Smoothness of `z ↦ ω_z(W_1 z, …, W_p z)` -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem contMDiffAt_apply_fields {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) {x : M}
    (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW : ∀ i, CMDiffAt 1 (T% (W i)) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun z ↦ om z (fun i ↦ W i z)) x := by
  classical
  have hz : x ∈ (chartAt E x).source := mem_chart_source E x
  set φ₀ := extChartAt 𝓘(ℝ, E) x with hφ
  set y := φ₀ x with hy
  have hz' : x ∈ φ₀.source := mem_extChartAt_source x
  have hyt : y ∈ φ₀.target := φ₀.map_source hz'
  have hWd : ∀ i, ContDiffAt ℝ 1 (coordVF x (W i)) y := fun i ↦
    contDiffAt_coordVF (m := 1) (by simp) hz (hW i)
  set f : M → ℝ := fun w ↦ om w (fun i ↦ W i w) with hf
  set g : E → ℝ := fun y' ↦ chartRep om x y' (fun i ↦ coordVF x (W i) y')
    with hg
  have hfg : f =ᶠ[𝓝 x] g ∘ φ₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds hz'] with w hw
    have hw' : w ∈ (chartAt E x).source := by rwa [extChartAt_source] at hw
    show om w (fun i ↦ W i w) =
      chartRep om x (φ₀ w) (fun i ↦ coordVF x (W i) (φ₀ w))
    rw [chartRep_apply_eq om x (φ₀.map_source hw)]
    suffices H : ∀ w' : M, w' = w →
        om w (fun i ↦ W i w) = om w' (fun i ↦ chartFrame (E := E) x w'
          (coordVF x (W i) (φ₀ w))) from H _ (φ₀.left_inv hw)
    intro w' hw''
    subst hw''
    congr 1
    funext i
    exact (IntermediateCurvature.chartFrame_coordVF (W i) hw').symm
  have hcr : ContDiffAt ℝ 1 (chartRep om x) y :=
    (h.contDiffAt x hyt).of_le (by simp)
  have hgd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g y :=
    ContMDiffAt.continuousAlternatingMap_apply hcr.contMDiffAt (fun i ↦ (hWd i).contMDiffAt)
  have hφm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ₀ x :=
    (contMDiffAt_extChartAt' (n := ∞) hz).of_le (by simp)
  exact (hgd.comp x hφm).congr_of_eventuallyEq hfg

/-! ### Continuity of `⟨ω, η⟩` -/

theorem continuousAt_formInner {p : ℕ} {om eta : Form E M p} (h : IsSmoothForm om)
    (h' : IsSmoothForm eta) (x : M) :
    ContinuousAt (fun z ↦ formInner (om z) (eta z)) x := by
  classical
  have hev : (fun z ↦ formInner (om z) (eta z)) =ᶠ[𝓝 x]
      fun z ↦ ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
        om z (fun i ↦ dualFrame E x (emb s i) z) * eta z (fun i ↦ frameF E x (emb s i) z) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    exact formInner_eq_sum_frame x hz (om z) (eta z)
  refine ContinuousAt.congr ?_ hev.symm
  refine tendsto_finsetSum _ fun s _ ↦ ?_
  have h1 := contMDiffAt_apply_fields h (fun i ↦ dualFrame E x (emb s i)) fun i ↦
    IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _
  have h2 := contMDiffAt_apply_fields h' (fun i ↦ frameF E x (emb s i)) fun i ↦
    IntermediateCurvature.contMDiffAt_frameF (k := 1) x _
  exact h1.continuousAt.mul h2.continuousAt

theorem continuous_formInner {p : ℕ} {om eta : Form E M p} (h : IsSmoothForm om)
    (h' : IsSmoothForm eta) : Continuous fun z ↦ formInner (om z) (eta z) :=
  continuous_iff_continuousAt.2 (continuousAt_formInner h h')

/-! ### Locality of `d` and `δ` -/

theorem chartRep_eq_zero_of_notMem {p : ℕ} {om : Form E M p} {K : Set M} (hK : IsClosed K)
    (hom : ∀ z ∉ K, om z = 0) {x : M} (hx : x ∉ K) :
    chartRep om x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun _ ↦ 0 := by
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have h' : ∀ᶠ z in 𝓝 ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)), z ∉ K := by
    rw [extChartAt_to_inv x]
    exact hK.isOpen_compl.mem_nhds hx
  filter_upwards [hcont.eventually h'] with y hy
  show (om _).compContinuousLinearMap _ = 0
  rw [hom _ hy]
  ext m; rfl

theorem formD_eq_zero_of_notMem {p : ℕ} {om : Form E M p} {K : Set M} (hK : IsClosed K)
    (hom : ∀ z ∉ K, om z = 0) {x : M} (hx : x ∉ K) : formD om x = 0 := by
  rw [formD_eq_alt]
  have h0 : fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) = 0 := by
    rw [(chartRep_eq_zero_of_notMem hK hom hx).fderiv_eq]
    exact fderiv_const_apply _
  rw [h0]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

theorem formCov_eq_zero_of_notMem {p : ℕ} {om : Form E M p} {K : Set M} (hK : IsClosed K)
    (hom : ∀ z ∉ K, om z = 0) {x : M} (hx : x ∉ K) (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov om x v = 0 := by
  have h0 : fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) = 0 := by
    rw [(chartRep_eq_zero_of_notMem hK hom hx).fderiv_eq]
    exact fderiv_const_apply _
  have h1 : (om x : E [⋀^Fin p]→L[ℝ] ℝ) = 0 := hom x hx
  ext m
  refine (congrArg (fun F : E [⋀^Fin p]→L[ℝ] ℝ ↦ F m) (formCov_eq_sub om x v)).trans ?_
  have h2 : ∀ A : E →L[ℝ] E, derivAct (V := E) A (om x : E [⋀^Fin p]→L[ℝ] ℝ) = 0 := fun A ↦
    (congrArg (derivAct (V := E) A) h1).trans (derivAct_zero_right A)
  have h4 : ∀ w : E, (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) :
      E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) w -
        derivAct (V := E) (christoffelDirCLM x w) (om x : E [⋀^Fin p]→L[ℝ] ℝ) = 0 := fun w ↦ by
    rw [h0, h2]; simp
  exact congrArg (fun F : E [⋀^Fin p]→L[ℝ] ℝ ↦ F m) (h4 v)

theorem codiff_eq_zero_of_notMem {p : ℕ} {om : Form E M (p + 1)} {K : Set M} (hK : IsClosed K)
    (hom : ∀ z ∉ K, om z = 0) {x : M} (hx : x ∉ K) : codiff om x = 0 := by
  unfold codiff
  simp only [formCov_eq_zero_of_notMem hK hom hx]
  ext m
  simp [interior_apply]

/-! ### `δ` in a frame -/

theorem codiff_eq_frame {p : ℕ} (om : Form E M (p + 1)) (x : M) {z : M}
    (hz : z ∈ (frameTriv E x).baseSet) :
    codiff om z =
      -∑ i, (interior (dualFrame E x i z) (formCov om z (frameF E x i z)) : FormAt E p z) := by
  set B := (frameTriv E x).basisAt (Module.finBasis ℝ E) hz with hB
  have hΦ := adjSumBilinDual B (D := fun i ↦ dualFrame E x i z)
    (fun i w ↦ IntermediateCurvature.inner_dualFrame hz i w) (onb z)
    (LinearMap.mk₂ ℝ (fun u v : TangentSpace 𝓘(ℝ, E) z ↦
      (interior u (formCov om z v) : FormAt E p z))
      (fun u u' v ↦ interior_add_left u u' _) (fun c u v ↦ interior_smul_left c u _)
      (fun u v v' ↦ by rw [formCov_add_dir, interior_add])
      (fun c u v ↦ by rw [formCov_smul_dir, interior_smul]))
  have hΦ' : ∑ i, (interior (dualFrame E x i z) (formCov om z (B i)) : FormAt E p z) =
      ∑ k, interior (onb z k) (formCov om z (onb z k)) := hΦ
  simp_rw [hB, ← IntermediateCurvature.frameF_apply hz] at hΦ'
  exact congrArg Neg.neg hΦ'.symm

/-! ### Chart representatives of contractions -/

set_option backward.isDefEq.respectTransparency false in
theorem chartRep_interior_field {p : ℕ} (W : Π z : M, TangentSpace 𝓘(ℝ, E) z)
    (Xi : Form E M (p + 1)) (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    chartRep (fun z ↦ (interior (V := E) (W z) (Xi z) : FormAt E p z)) x y =
      (interior (coordVF x W y) (chartRep Xi x y) : E [⋀^Fin p]→L[ℝ] ℝ) := by
  ext m
  have hz : (extChartAt 𝓘(ℝ, E) x).symm y ∈ (chartAt E x).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have hφ : extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm y) = y :=
    (extChartAt 𝓘(ℝ, E) x).right_inv hy
  have hW := IntermediateCurvature.chartFrame_coordVF W hz
  rw [hφ] at hW
  have key : (fun i : Fin (p + 1) ↦ chartFrame (E := E) x ((extChartAt 𝓘(ℝ, E) x).symm y)
      (Matrix.vecCons (coordVF x W y) m i)) =
      Matrix.vecCons (W ((extChartAt 𝓘(ℝ, E) x).symm y))
        (fun i ↦ chartFrame (E := E) x ((extChartAt 𝓘(ℝ, E) x).symm y) (m i)) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hW
    · rfl
  rw [chartRep_apply_eq _ x hy m, interior_apply (V := E), chartRep_apply_eq _ x hy, key]
  rfl

theorem chartRep_finsetSum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Form E M p) (x : M)
    (y : E) :
    chartRep (fun z ↦ ∑ i ∈ s, f i z) x y = ∑ i ∈ s, chartRep (f i) x y := by
  ext m
  show (∑ i ∈ s, f i _) (fun j ↦ _) = (∑ i ∈ s, chartRep (f i) x y) m
  rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply]
  rfl

theorem chartRep_fun_neg {p : ℕ} (f : Form E M p) (x : M) (y : E) :
    chartRep (fun z ↦ -f z) x y = -chartRep f x y := chartRep_neg f x y

/-! ### Smoothness of `δω` -/

set_option backward.isDefEq.respectTransparency false in
/-- `δω` is a smooth form. -/
theorem isSmoothForm_codiff {p : ℕ} {om : Form E M (p + 1)} (h : IsSmoothForm om) :
    IsSmoothForm (codiff om) := fun x₀ y hy ↦ by
  set a := (extChartAt 𝓘(ℝ, E) x₀).symm y with ha
  have hz : a ∈ (chartAt E x₀).source := IntermediateCurvature.symm_mem_chart_source hy
  have hφ : extChartAt 𝓘(ℝ, E) x₀ a = y := (extChartAt 𝓘(ℝ, E) x₀).right_inv hy
  have hF : ∀ i, ContDiffAt ℝ ∞ (coordVF x₀ (frameF E a i)) y := fun i ↦ by
    have := contDiffAt_coordVF (m := ∞) (by simp) hz
      (IntermediateCurvature.contMDiffAt_frameF (k := ⊤) a i)
    rwa [hφ] at this
  have hD : ∀ i, ContDiffAt ℝ ∞ (coordVF x₀ (dualFrame E a i)) y := fun i ↦ by
    have := contDiffAt_coordVF (m := ∞) (by simp) hz
      (IntermediateCurvature.contMDiffAt_dualFrame (k := ⊤) a i)
    rwa [hφ] at this
  set Xi : Fin (Module.finrank ℝ E) → Form E M (p + 1) := fun i z ↦ formCov om z (frameF E a i z)
    with hXi
  have hX : ∀ i, ContDiffAt ℝ ∞ (chartRep (Xi i) x₀) y := fun i ↦
    contDiffAt_chartRep_formCov le_rfl (by simp) h x₀ hy (hF i)
  have hcand : ContDiffAt ℝ ∞ (fun y'' ↦ -∑ i, (interior (coordVF x₀ (dualFrame E a i) y'')
      (chartRep (Xi i) x₀ y'') : E [⋀^Fin p]→L[ℝ] ℝ)) y := by
    refine ContDiffAt.neg (ContDiffAt.sum fun i _ ↦ ?_)
    exact ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := p)).toContinuousLinearMap.contDiff.comp_contDiffAt
      y (hX i)).clm_apply (hD i)
  refine (hcand.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀).symm y :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hy,
    hcont.preimage_mem_nhds (IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) a)]
    with y'' hy'' hb
  have hb' : (extChartAt 𝓘(ℝ, E) x₀).symm y'' ∈ (frameTriv E a).baseSet := hb
  have e1 : chartRep (codiff om) x₀ y'' = chartRep (fun z ↦ -∑ i,
      (interior (V := E) (dualFrame E a i z) (Xi i z) : FormAt E p z)) x₀ y'' := by
    show (codiff om _).compContinuousLinearMap _ = (_ : FormAt E p _).compContinuousLinearMap _
    rw [codiff_eq_frame om a hb']
    rfl
  rw [e1]
  refine (chartRep_fun_neg (fun z ↦ ∑ i,
    (interior (V := E) (dualFrame E a i z) (Xi i z) : FormAt E p z)) x₀ y'').trans ?_
  rw [chartRep_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ chartRep_interior_field (dualFrame E a i) (Xi i) x₀ hy''

end RicciGeometry
