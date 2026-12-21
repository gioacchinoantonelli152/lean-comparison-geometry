module

public import RicciGeometry.Forms.CovariantMetric
public import RicciGeometry.Forms.CovariantHess

/-!
# Local versions of the first-order calculus of forms

Proposition 4.7 differentiates `z ↦ ⟨∇_{W z} ω, ω⟩` along a vector, where `W` is only a local
extension; `M` is not assumed Hausdorff, so no global smooth extension is available. We therefore
reprove the characterization of `∇` on forms and metric compatibility with the smoothness
hypothesis weakened to *differentiability of the chart representative at the base point*
(the original proofs use no more), and the `C²` smoothness of `z ↦ ω_z(W_1 z, …)` and of `⟨ω, ω⟩`.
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

open IntermediateCurvature (chartFrame coordVF frameF dualFrame frameTriv)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

/-- **Chart form of the characterization of `∇` on forms.** In the preferred chart at `x₀`, at a
point `z` of its domain, `ω̂ := chartRep om x₀` and the coordinate expressions `Ŵᵢ` of fields
`Wᵢ` differentiable at `z`:
`(D_{v̂} ω̂ − Σᵢ ω̂(…, Γ(·, v̂), …))(Ŵ₁,…,Ŵ_p) = v(ω(W₁,…,W_p)) − Σᵢ ω(W₁,…,∇_v Wᵢ,…,W_p)`. -/
theorem chartCov_apply_fields_loc {p : ℕ} (om : Form E M p) {x₀ z : M}
    (hcr : DifferentiableAt ℝ (chartRep om x₀) (extChartAt 𝓘(ℝ, E) x₀ z)) (hz : z ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) z)
    (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW : ∀ i, MDiffAt (T% (W i)) z) :
    (fderiv ℝ (chartRep om x₀) (extChartAt 𝓘(ℝ, E) x₀ z)
        (tangentCoordChange 𝓘(ℝ, E) z x₀ z v) -
      derivAct (V := E) (LinearMap.toContinuousLinearMap
        (IntermediateCurvature.christoffelLin (E := E) x₀ (extChartAt 𝓘(ℝ, E) x₀ z)
          (tangentCoordChange 𝓘(ℝ, E) z x₀ z v)))
        (chartRep om x₀ (extChartAt 𝓘(ℝ, E) x₀ z)) : E [⋀^Fin p]→L[ℝ] ℝ)
      (fun i ↦ coordVF x₀ (W i) (extChartAt 𝓘(ℝ, E) x₀ z)) =
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun w ↦ om w (fun i ↦ W i w)) z v) -
      ∑ i, om z (Function.update (fun j ↦ W j z) i (cov (W i) z v)) := by
  classical
  set φ₀ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set y := φ₀ z with hy
  set A : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) z x₀ z with hA
  set cfr : E →L[ℝ] E := chartFrame (E := E) x₀ z with hcfr
  have hz' : z ∈ φ₀.source := by rwa [hφ, extChartAt_source]
  have hyt : y ∈ φ₀.target := φ₀.map_source hz'
  have hcA : ∀ u : E, cfr (A u) = u := fun u ↦ by
    rw [hcfr, hA, ← IntermediateCurvature.chartFrame_inverse_eq hz u]
    exact IntermediateCurvature.chartFrame_inverse_apply hz u
  have hWd : ∀ i, DifferentiableAt ℝ (coordVF x₀ (W i)) y := fun i ↦
    differentiableAt_coordVF_of_mem hz (hW i)
  have hWy : ∀ i, cfr (coordVF x₀ (W i) y) = W i z := fun i ↦
    IntermediateCurvature.chartFrame_coordVF (W i) hz
  -- the chart representative at `z` in terms of the coordinate frame
  have hrep : ∀ m : Fin p → E, chartRep om x₀ y m = om z (fun i ↦ cfr (m i)) := fun m ↦ by
    rw [chartRep_apply_eq om x₀ hyt m]
    suffices H : ∀ w : M, w = z →
        om w (fun i ↦ chartFrame (E := E) x₀ w (m i)) = om z (fun i ↦ cfr (m i)) from
      H _ (φ₀.left_inv hz')
    intro w hw
    subst hw
    rfl
  -- the scalar function and its coordinate expression
  set f : M → ℝ := fun w ↦ om w (fun i ↦ W i w) with hf
  set g : E → ℝ := fun y' ↦ chartRep om x₀ y' (fun i ↦ coordVF x₀ (W i) y') with hg
  have hfg : f =ᶠ[𝓝 z] g ∘ φ₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds hz'] with w hw
    have hw' : w ∈ (chartAt E x₀).source := by rwa [extChartAt_source] at hw
    show om w (fun i ↦ W i w) = chartRep om x₀ (φ₀ w) (fun i ↦ coordVF x₀ (W i) (φ₀ w))
    rw [chartRep_apply_eq om x₀ (φ₀.map_source hw)]
    suffices H : ∀ w' : M, w' = w →
        om w (fun i ↦ W i w) = om w' (fun i ↦ chartFrame (E := E) x₀ w'
          (coordVF x₀ (W i) (φ₀ w))) from H _ (φ₀.left_inv hw)
    intro w' hw''
    subst hw''
    congr 1
    funext i
    exact (IntermediateCurvature.chartFrame_coordVF (W i) hw').symm
  have hgd : DifferentiableAt ℝ g y := hcr.continuousAlternatingMap_apply hWd
  have hgz : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (φ₀ z) := hgd.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ z :=
    mdifferentiableAt_extChartAt hz
  have hmf : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z v) = fderiv ℝ g y (A v) := by
    rw [hfg.mfderiv_eq, mfderiv_comp z hgz hφm, mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ g y) (mfderiv_extChartAt_eq_tcc hz v)
  -- the product rule
  have hD := fderiv_continuousAlternatingMap_apply_apply hcr hWd (A v)
  -- the connection in coordinates
  have hX : MDiffAt (T% (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E v)) z :=
    (IntermediateCurvature.contMDiffAt_extend_two (x := z) v).mdifferentiableAt two_ne_zero
  have hconn : ∀ i, fderiv ℝ (coordVF x₀ (W i)) y (A v) =
      A (cov (W i) z v) - IntermediateCurvature.christoffelBilin x₀ y (A v)
        (coordVF x₀ (W i) y) := fun i ↦ by
    have h1 := IntermediateCurvature.coordVF_leviCivitaConnection (x₀ := x₀) hz hX (hW i)
    rw [FiberBundle.extend_apply_self] at h1
    have h2 : coordVF x₀ (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E v) y =
        A v := by
      rw [hy, IntermediateCurvature.coordVF_eq_tangentCoordChange _ hz, FiberBundle.extend_apply_self]
    rw [h2] at h1
    rw [h1]; abel
  have hupd : ∀ (i : Fin p) (c : E), chartRep om x₀ y
      (Function.update (fun j ↦ coordVF x₀ (W j) y) i (A c)) =
      om z (Function.update (fun j ↦ W j z) i c) := fun i c ↦ by
    rw [hrep]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      have e1 : cfr (Function.update (fun j ↦ coordVF x₀ (W j) y) j (A c) j) = c := by
        rw [Function.update_self, hcA]
      exact e1.trans (Function.update_self (β := fun _ : Fin p ↦ TangentSpace 𝓘(ℝ, E) z) j c
        (fun j ↦ W j z)).symm
    · have e1 : cfr (Function.update (fun j ↦ coordVF x₀ (W j) y) i (A c) j) = W j z := by
        rw [Function.update_of_ne hji, hWy]
      exact e1.trans (Function.update_of_ne (β := fun _ : Fin p ↦ TangentSpace 𝓘(ℝ, E) z) hji c
        (fun j ↦ W j z)).symm
  have hΓ : ∀ w : E, LinearMap.toContinuousLinearMap
      (IntermediateCurvature.christoffelLin (E := E) x₀ y (A v)) w =
      IntermediateCurvature.christoffelBilin x₀ y (A v) w := fun w ↦ by
    show IntermediateCurvature.christoffelLin (E := E) x₀ y (A v) w = _
    rw [IntermediateCurvature.christoffelLin_apply hyt, IntermediateCurvature.christoffelBilin_comm hyt]
  have hL : derivAct (V := E) (LinearMap.toContinuousLinearMap
      (IntermediateCurvature.christoffelLin (E := E) x₀ y (A v))) (chartRep om x₀ y)
        (fun i ↦ coordVF x₀ (W i) y) =
      ∑ i, chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
        (IntermediateCurvature.christoffelBilin x₀ y (A v) (coordVF x₀ (W i) y))) := by
    rw [derivAct_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hΓ]
  have hR : ∀ i : Fin p, chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
      (fderiv ℝ (coordVF x₀ (W i)) y (A v))) =
      om z (Function.update (fun j ↦ W j z) i (cov (W i) z v)) -
        chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
          (IntermediateCurvature.christoffelBilin x₀ y (A v) (coordVF x₀ (W i) y))) := fun i ↦ by
    rw [hconn i, ContinuousAlternatingMap.map_update_sub]
    exact congrArg (fun t ↦ t - chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
      (IntermediateCurvature.christoffelBilin x₀ y (A v) (coordVF x₀ (W i) y))))
      (hupd i (cov (W i) z v))
  rw [hmf, hD, ContinuousAlternatingMap.sub_apply, hL]
  rw [Finset.sum_congr rfl fun i _ ↦ hR i, Finset.sum_sub_distrib]
  ring

/-- **S2: invariant characterization of `∇` on forms.** For fields `W₁,…,W_p` differentiable at
`x`: `(∇_v ω)(W₁,…,W_p) = v(ω(W₁,…,W_p)) − Σᵢ ω(W₁,…,∇_v Wᵢ,…,W_p)`, `∇` Mathlib's
Levi-Civita connection on `TM`. -/
theorem formCov_apply_fields_loc {p : ℕ} {om : Form E M p} (x : M)
    (hd : DifferentiableAt ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z)
    (hW : ∀ i, MDiffAt (T% (W i)) x) :
    formCov om x v (fun i ↦ W i x) =
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ om z (fun i ↦ W i z)) x v) -
        ∑ i, om x (Function.update (fun j ↦ W j x) i (cov (W i) x v)) := by
  have := chartCov_apply_fields_loc om hd (x₀ := x) (z := x) (mem_chart_source E x) v W hW
  have eA : (tangentCoordChange 𝓘(ℝ, E) x x x v : E) = v :=
    tangentCoordChange_self (mem_extChartAt_source x)
  have e1 : (fun i ↦ coordVF x (W i) (extChartAt 𝓘(ℝ, E) x x)) = fun i ↦ (W i x : E) :=
    funext fun i ↦ IntermediateCurvature.coordVF_self (W i)
  rw [eA, e1, chartRep_center] at this
  exact this

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem mdifferentiableAt_apply_fields_loc {p : ℕ} {om : Form E M p} {x : M}
    (hd : DifferentiableAt ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x))
    (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW : ∀ i, MDiffAt (T% (W i)) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ om z (fun i ↦ W i z)) x := by
  classical
  have hz : x ∈ (chartAt E x).source := mem_chart_source E x
  set φ₀ := extChartAt 𝓘(ℝ, E) x with hφ
  set y := φ₀ x with hy
  have hz' : x ∈ φ₀.source := mem_extChartAt_source x
  have hyt : y ∈ φ₀.target := φ₀.map_source hz'
  have hWd : ∀ i, DifferentiableAt ℝ (IntermediateCurvature.coordVF x (W i)) y := fun i ↦
    differentiableAt_coordVF_of_mem hz (hW i)
  set f : M → ℝ := fun w ↦ om w (fun i ↦ W i w) with hf
  set g : E → ℝ := fun y' ↦ chartRep om x y' (fun i ↦ IntermediateCurvature.coordVF x (W i) y')
    with hg
  have hfg : f =ᶠ[𝓝 x] g ∘ φ₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds hz'] with w hw
    have hw' : w ∈ (chartAt E x).source := by rwa [extChartAt_source] at hw
    show om w (fun i ↦ W i w) =
      chartRep om x (φ₀ w) (fun i ↦ IntermediateCurvature.coordVF x (W i) (φ₀ w))
    rw [chartRep_apply_eq om x (φ₀.map_source hw)]
    suffices H : ∀ w' : M, w' = w →
        om w (fun i ↦ W i w) = om w' (fun i ↦ IntermediateCurvature.chartFrame (E := E) x w'
          (IntermediateCurvature.coordVF x (W i) (φ₀ w))) from H _ (φ₀.left_inv hw)
    intro w' hw''
    subst hw''
    congr 1
    funext i
    exact (IntermediateCurvature.chartFrame_coordVF (W i) hw').symm
  have hgd : DifferentiableAt ℝ g y := hd.continuousAlternatingMap_apply hWd
  have hgz : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (φ₀ x) := hgd.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x := mdifferentiableAt_extChartAt hz
  exact (hgz.comp x hφm).congr_of_eventuallyEq hfg

/-- **Metric compatibility of `∇` on forms** (S2):
`v ⟨ω, η⟩ = ⟨∇_v ω, η⟩ + ⟨ω, ∇_v η⟩`. -/
theorem mfderiv_formInner_loc {p : ℕ} {om eta : Form E M p} (x : M)
    (h : DifferentiableAt ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x))
    (h' : DifferentiableAt ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ formInner (om z) (eta z)) x v) =
      formInner (formCov om x v) (eta x) + formInner (om x) (formCov eta x v) := by
  classical
  have hxb : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  set Dfld : Set.powersetCard (Fin (Module.finrank ℝ E)) p → Fin p →
      Π z : M, TangentSpace 𝓘(ℝ, E) z := fun s i ↦ dualFrame E x (emb s i) with hDfld
  set Ffld : Set.powersetCard (Fin (Module.finrank ℝ E)) p → Fin p →
      Π z : M, TangentSpace 𝓘(ℝ, E) z := fun s i ↦ frameF E x (emb s i) with hFfld
  have hDd : ∀ s i, MDiffAt (T% (Dfld s i)) x := fun s i ↦
    (IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _).mdifferentiableAt one_ne_zero
  have hFd : ∀ s i, MDiffAt (T% (Ffld s i)) x := fun s i ↦
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x _).mdifferentiableAt one_ne_zero
  set ps : Set.powersetCard (Fin (Module.finrank ℝ E)) p → M → ℝ :=
    fun s z ↦ om z (fun i ↦ Dfld s i z) with hps
  set qs : Set.powersetCard (Fin (Module.finrank ℝ E)) p → M → ℝ :=
    fun s z ↦ eta z (fun i ↦ Ffld s i z) with hqs
  have hpd : ∀ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x := fun s ↦
    mdifferentiableAt_apply_fields_loc h (Dfld s) (hDd s)
  have hqd : ∀ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x := fun s ↦
    mdifferentiableAt_apply_fields_loc h' (Ffld s) (hFd s)
  have hev : (fun z ↦ formInner (om z) (eta z)) =ᶠ[𝓝 x]
      ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p, (ps s * qs s) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    rw [Finset.sum_apply]
    exact formInner_eq_sum_frame x hz (om z) (eta z)
  set dp : Set.powersetCard (Fin (Module.finrank ℝ E)) p → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
    fun s ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x with hdp
  set dq : Set.powersetCard (Fin (Module.finrank ℝ E)) p → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
    fun s ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x with hdq
  have hpH : ∀ s, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x (dp s) := fun s ↦ (hpd s).hasMFDerivAt
  have hqH : ∀ s, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x (dq s) := fun s ↦ (hqd s).hasMFDerivAt
  have hHas := HasMFDerivAt.sum (I := 𝓘(ℝ, E)) (z := x)
    (t := (Finset.univ : Finset (Set.powersetCard (Fin (Module.finrank ℝ E)) p)))
    (f := fun s ↦ ps s * qs s) fun s _ ↦ (hpH s).mul (hqH s)
  have hEq := (hHas.congr_of_eventuallyEq hev).mfderiv
  have hmf : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ formInner (om z) (eta z)) x v) =
      ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
        (ps s x * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x v) +
          qs s x * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x v)) := by
    dsimp only
    rw [hEq]
    refine (show _ = (∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (ps s x • dq s + qs s x • dp s)) v from rfl).trans ?_
    rw [sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ rfl
  have s2p : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x v) =
        formCov om x v (fun i ↦ Dfld s i x) +
          ∑ i : Fin p, om x (Function.update (fun j ↦ Dfld s j x) i (cov (Dfld s i) x v)) :=
    fun s ↦ by
      have := formCov_apply_fields_loc x h v (Dfld s) (hDd s)
      linarith
  have s2q : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x v) =
        formCov eta x v (fun i ↦ Ffld s i x) +
          ∑ i : Fin p, eta x (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x v)) :=
    fun s ↦ by
      have := formCov_apply_fields_loc x h' v (Ffld s) (hFd s)
      linarith
  have hc := frame_connection_terms_cancel x v (om x) (eta x)
  rw [formInner_eq_sum_frame x hxb (formCov om x v) (eta x),
    formInner_eq_sum_frame x hxb (om x) (formCov eta x v), hmf]
  simp_rw [s2p, s2q]
  have hsplit : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      ps s x * (formCov eta x v (fun i ↦ Ffld s i x) +
          ∑ i : Fin p, eta x (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x v))) +
        qs s x * (formCov om x v (fun i ↦ Dfld s i x) +
          ∑ i : Fin p, om x (Function.update (fun j ↦ Dfld s j x) i (cov (Dfld s i) x v))) =
      (formCov om x v (fun i ↦ Dfld s i x) * eta x (fun i ↦ Ffld s i x) +
          om x (fun i ↦ Dfld s i x) * formCov eta x v (fun i ↦ Ffld s i x)) +
        (om x (fun i ↦ Dfld s i x) * ∑ i : Fin p, eta x (Function.update (fun j ↦ Ffld s j x) i
            (cov (Ffld s i) x v)) +
          eta x (fun i ↦ Ffld s i x) * ∑ i : Fin p, om x (Function.update
            (fun j ↦ Dfld s j x) i (cov (Dfld s i) x v))) := fun s ↦ by
    show om x (fun i ↦ Dfld s i x) * _ + eta x (fun i ↦ Ffld s i x) * _ = _
    ring
  rw [Finset.sum_congr rfl fun s _ ↦ hsplit s, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hc' : ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (om x (fun i ↦ Dfld s i x) * ∑ i : Fin p, eta x (Function.update (fun j ↦ Ffld s j x) i
            (cov (Ffld s i) x v)) +
          eta x (fun i ↦ Ffld s i x) * ∑ i : Fin p, om x (Function.update
            (fun j ↦ Dfld s j x) i (cov (Dfld s i) x v))) = 0 := hc
  rw [hc']
  ring
omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem contMDiffAt_two_apply_fields {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) {x : M}
    (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW : ∀ i, CMDiffAt 2 (T% (W i)) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun z ↦ om z (fun i ↦ W i z)) x := by
  classical
  have hz : x ∈ (chartAt E x).source := mem_chart_source E x
  set φ₀ := extChartAt 𝓘(ℝ, E) x with hφ
  set y := φ₀ x with hy
  have hz' : x ∈ φ₀.source := mem_extChartAt_source x
  have hyt : y ∈ φ₀.target := φ₀.map_source hz'
  have hWd : ∀ i, ContDiffAt ℝ 2 (coordVF x (W i)) y := fun i ↦
    contDiffAt_coordVF (m := 2) (by simp) hz (hW i)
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
  have hcr : ContDiffAt ℝ 2 (chartRep om x) y :=
    (h.contDiffAt x hyt).of_le (by simp)
  have hgd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 g y :=
    ContMDiffAt.continuousAlternatingMap_apply hcr.contMDiffAt (fun i ↦ (hWd i).contMDiffAt)
  have hφm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ₀ x :=
    (contMDiffAt_extChartAt' (n := ∞) hz).of_le (by simp)
  exact (hgd.comp x hφm).congr_of_eventuallyEq hfg


/-- `z ↦ ⟨ω_z, ω_z⟩` is `C²` for a smooth form. -/
theorem contMDiff_two_formInner_self {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun z ↦ formInner (om z) (om z)) := fun x ↦ by
  classical
  have hev : (fun z ↦ formInner (om z) (om z)) =ᶠ[𝓝 x]
      fun z ↦ ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
        om z (fun i ↦ dualFrame E x (emb s i) z) * om z (fun i ↦ frameF E x (emb s i) z) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    exact formInner_eq_sum_frame x hz (om z) (om z)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContMDiffAt.sum fun s _ ↦ ?_
  have h1 := contMDiffAt_two_apply_fields h (fun i ↦ dualFrame E x (emb s i)) fun i ↦
    IntermediateCurvature.contMDiffAt_dualFrame (k := 2) x _
  have h2 := contMDiffAt_two_apply_fields h (fun i ↦ frameF E x (emb s i)) fun i ↦
    IntermediateCurvature.contMDiffAt_frameF (k := 2) x _
  exact h1.mul h2

end RicciGeometry
