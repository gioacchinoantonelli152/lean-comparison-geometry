module

public import RicciGeometry.Forms.CovariantAux
public import IntermediateCurvature.Analysis.DualFrame

/-!
# Metric compatibility of `∇` on forms

`mfderiv_formInner`: `v ⟨ω, η⟩ = ⟨∇_v ω, η⟩ + ⟨ω, ∇_v η⟩`. The proof uses a (non-orthonormal)
local frame `E_i` and its metric dual frame `E^i` (`IntermediateCurvature` `Analysis/DualFrame`): near `x`,
`⟨α, β⟩ = Σ_I α(E^I) β(E_I)` (`formInner_eq_sum_dual`), the connection terms cancel because
`⟨∇_v E^i, E_j⟩ = −⟨E^i, ∇_v E_j⟩` and `derivAct` of adjoint endomorphisms are adjoint.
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

open Module exteriorPower

/-- `⟨α, β⟩ = Σ_I α(E^I) β(E_I)` for a basis `B = (E_i)` of `T_xM` and a dual family
`D = (E^i)` (`⟪E^i, w⟫ = (i-th coordinate of w)`), `I` ranging over `p`-element subsets. -/
theorem formInner_eq_sum_dual {p : ℕ} {x : M} {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) (D : ι → TangentSpace 𝓘(ℝ, E) x)
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (α β : FormAt E p x) :
    formInner α β = ∑ s : Set.powersetCard ι p,
      α (fun i ↦ D (Set.powersetCard.ofFinEmbEquiv.symm s i)) *
        β (fun i ↦ B (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  classical
  have key : ∀ (s : Set.powersetCard ι p) (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)),
      ⟪ιMulti ℝ p (fun i ↦ D (Set.powersetCard.ofFinEmbEquiv.symm s i)), ξ⟫ =
        ιMultiDual ℝ p B s ξ := by
    intro s ξ
    induction ξ using wedge_induction with
    | h0 => simp
    | hadd a b ha hb => rw [inner_add_right, map_add, ha, hb]
    | hsmul c a ha =>
      have h1 : ⟪ιMulti ℝ p (fun i ↦ D (Set.powersetCard.ofFinEmbEquiv.symm s i)), c • a⟫ =
          c * ⟪ιMulti ℝ p (fun i ↦ D (Set.powersetCard.ofFinEmbEquiv.symm s i)), a⟫ :=
        real_inner_smul_right _ _ _
      rw [h1, ha, map_smul]; rfl
    | hgen u =>
      rw [ιMultiDual_apply_ιMulti, inner_ιMulti_ιMulti]
      congr 1
      ext i j
      simp [hD, Module.Basis.coord_apply]
  have hrepr : ∀ (s : Set.powersetCard ι p) (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)),
      (B.exteriorPower p).repr ξ s =
        ⟪ιMulti ℝ p (fun i ↦ D (Set.powersetCard.ofFinEmbEquiv.symm s i)), ξ⟫ := fun s ξ ↦ by
    rw [key, basis_repr_apply]
  have hB : ∀ s : Set.powersetCard ι p, (B.exteriorPower p) s =
      ιMulti ℝ p (fun i ↦ B (Set.powersetCard.ofFinEmbEquiv.symm s i)) := fun s ↦ by
    rw [basis_apply]; rfl
  have hexp := (B.exteriorPower p).sum_repr (formToVec α)
  calc formInner α β
      = ⟪∑ s, (B.exteriorPower p).repr (formToVec α) s • (B.exteriorPower p) s,
          formToVec β⟫ := by rw [hexp]; rfl
    _ = ∑ s, (B.exteriorPower p).repr (formToVec α) s * ⟪(B.exteriorPower p) s, formToVec β⟫ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun s _ ↦ real_inner_smul_left _ _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hrepr, real_inner_comm, inner_formToVec_ιMulti, hB, real_inner_comm,
          inner_formToVec_ιMulti]

/-! ### Differentiability of `z ↦ ω_z(W_1(z),…,W_p(z))` -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem mdifferentiableAt_apply_fields {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) {x : M}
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
  have hcr : DifferentiableAt ℝ (chartRep om x) y :=
    h.contDiffAt x hyt |>.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g y := hcr.continuousAlternatingMap_apply hWd
  have hgz : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (φ₀ x) := hgd.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x := mdifferentiableAt_extChartAt hz
  exact (hgz.comp x hφm).congr_of_eventuallyEq hfg

/-! ### The frame formula for `formInner` -/

open IntermediateCurvature (frameF dualFrame frameTriv)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

theorem formInner_eq_sum_frame {p : ℕ} (x : M) {y : M} (hy : y ∈ (frameTriv E x).baseSet)
    (α β : FormAt E p y) :
    formInner α β = ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      α (fun i ↦ dualFrame E x (emb s i) y) * β (fun i ↦ frameF E x (emb s i) y) := by
  rw [formInner_eq_sum_dual ((frameTriv E x).basisAt (Module.finBasis ℝ E) hy)
    (fun i ↦ dualFrame E x i y) (fun i w ↦ IntermediateCurvature.inner_dualFrame hy i w) α β]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2
  funext i
  exact (IntermediateCurvature.frameF_apply hy _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem eq_of_inner_basis {ι : Type*} [Fintype ι] {x : M}
    (B : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) {u u' : TangentSpace 𝓘(ℝ, E) x}
    (h : ∀ k, ⟪u, B k⟫ = ⟪u', B k⟫) : u = u' :=
  ext_inner_right ℝ fun w ↦ by
    rw [← B.sum_repr w, inner_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_smul_right, real_inner_smul_right, h k]

/-- The endomorphisms `A`, `A'` of `T_xM` with `A E_j = ∇_v E_j`, `A' E^j = ∇_v E^j`, and
`A' = −Aᵀ` (metric compatibility of the Levi-Civita connection). -/
theorem exists_frame_endomorphisms (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃ A A' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      (∀ j, A (frameF E x j x) = cov (frameF E x j) x v) ∧
      (∀ j, A' (dualFrame E x j x) = cov (dualFrame E x j) x v) ∧
      ∀ u w, ⟪A' u, w⟫ = ⟪u, (-A) w⟫ := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hx : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  set Bx := (frameTriv E x).basisAt (Module.finBasis ℝ E) hx with hBx
  have hF : ∀ j, frameF E x j x = Bx j := fun j ↦ IntermediateCurvature.frameF_apply hx j
  set Alin : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    Bx.constr ℝ (fun j ↦ cov (frameF E x j) x v) with hAlin
  have hAB : ∀ j, Alin (Bx j) = cov (frameF E x j) x v := fun j ↦ Bx.constr_basis ℝ _ j
  refine ⟨LinearMap.toContinuousLinearMap Alin,
    -LinearMap.toContinuousLinearMap (LinearMap.adjoint Alin), ?_, ?_, ?_⟩
  · intro j
    rw [hF j]
    exact hAB j
  · intro j
    refine eq_of_inner_basis Bx fun k ↦ ?_
    have h1 := IntermediateCurvature.inner_cov_dualFrame x j k v
    rw [hF k] at h1
    rw [h1, neg_apply, inner_neg_left]
    show -⟪(LinearMap.adjoint Alin) (dualFrame E x j x), Bx k⟫ = _
    rw [LinearMap.adjoint_inner_left, hAB k]
  · intro u w
    rw [neg_apply, inner_neg_left, neg_apply,
      inner_neg_right]
    show -⟪(LinearMap.adjoint Alin) u, w⟫ = -⟪u, Alin w⟫
    rw [LinearMap.adjoint_inner_left]

/-- The connection terms cancel: for `α, β` at `x`,
`Σ_I (α(E^I) · (∇_v-term of β)(E_I) + β(E_I) · (∇_v-term of α)(E^I)) = 0`. -/
theorem frame_connection_terms_cancel {p : ℕ} (x : M) (v : TangentSpace 𝓘(ℝ, E) x)
    (α β : FormAt E p x) :
    ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (α (fun i ↦ dualFrame E x (emb s i) x) *
          ∑ i : Fin p, β (Function.update (fun j ↦ frameF E x (emb s j) x) i
            (cov (frameF E x (emb s i)) x v)) +
        β (fun i ↦ frameF E x (emb s i) x) *
          ∑ i : Fin p, α (Function.update (fun j ↦ dualFrame E x (emb s j) x) i
            (cov (dualFrame E x (emb s i)) x v))) = 0 := by
  classical
  obtain ⟨A, A', hA, hA', hskew⟩ := exists_frame_endomorphisms x v
  have hx : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  have e1 : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      ∑ i : Fin p, β (Function.update (fun j ↦ frameF E x (emb s j) x) i
        (cov (frameF E x (emb s i)) x v)) =
      derivAct (V := TangentSpace 𝓘(ℝ, E) x) A β (fun i ↦ frameF E x (emb s i) x) := fun s ↦ by
    rw [derivAct_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hA]
  have e2 : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      ∑ i : Fin p, α (Function.update (fun j ↦ dualFrame E x (emb s j) x) i
        (cov (dualFrame E x (emb s i)) x v)) =
      derivAct (V := TangentSpace 𝓘(ℝ, E) x) A' α (fun i ↦ dualFrame E x (emb s i) x) := fun s ↦ by
    rw [derivAct_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hA']
  simp_rw [e1, e2]
  have h1 := formInner_eq_sum_frame x hx α (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A β)
  have h2 := formInner_eq_sum_frame x hx (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A' α) β
  have h3 := formInner_derivAct A' (-A) hskew α β
  rw [derivAct_neg, formInner_neg_right] at h3
  have h4 : ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      β (fun i ↦ frameF E x (emb s i) x) *
        derivAct (V := TangentSpace 𝓘(ℝ, E) x) A' α (fun i ↦ dualFrame E x (emb s i) x) =
      formInner (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A' α) β := by
    rw [h2]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [Finset.sum_add_distrib, h4, ← h1, h3]
  ring

/-- **Metric compatibility of `∇` on forms** (S2):
`v ⟨ω, η⟩ = ⟨∇_v ω, η⟩ + ⟨ω, ∇_v η⟩`. -/
theorem mfderiv_formInner {p : ℕ} {om eta : Form E M p} (h : IsSmoothForm om)
    (h' : IsSmoothForm eta) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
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
    mdifferentiableAt_apply_fields h (Dfld s) (hDd s)
  have hqd : ∀ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x := fun s ↦
    mdifferentiableAt_apply_fields h' (Ffld s) (hFd s)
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
      have := formCov_apply_fields h x v (Dfld s) (hDd s)
      linarith
  have s2q : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x v) =
        formCov eta x v (fun i ↦ Ffld s i x) +
          ∑ i : Fin p, eta x (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x v)) :=
    fun s ↦ by
      have := formCov_apply_fields h' x v (Ffld s) (hFd s)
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

end RicciGeometry
