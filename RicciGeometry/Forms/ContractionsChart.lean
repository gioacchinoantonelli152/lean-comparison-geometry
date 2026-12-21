module

public import RicciGeometry.Forms.ContractionsAlg
public import RicciGeometry.Forms.CovariantMetric
public import RicciGeometry.Forms.CovariantHess
public import RicciGeometry.Forms.Lemma43

/-!
# Chart-level Leibniz rules for `∇` on forms

For a field `V` differentiable at `x` and a form `η` whose chart representative is differentiable at
the centre of the chart at `x`:

* `formCov_interior`: `∇_v (ι_V η) = ι_{∇_v V} η + ι_V ∇_v η`;
* `formCov_wedge1_const`: `∇_v (θ ∧ η) = θ ∧ ∇_v η − (θ ∘ Γ(v)) ∧ η` for a covector field `θ` whose
  chart expression is a constant `c` (so `θ x = c`, `∇_v θ = −c ∘ Γ(v)`);
* `formCov_sum`: additivity of `∇_v` over finite sums;
* `formCov_formCov_field` (tensoriality): `∇_v (∇_F ω) = ∇²_{v,F x} ω + ∇_{∇_v F} ω` for every `F`
  differentiable at `x`; in particular `formHess` does not depend on the extension.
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

open IntermediateCurvature (coordVF chartFrame)

/-- The identity `T_zM → E` (the two carriers are defeq, but only at default transparency). -/
abbrev toE {z : M} (v : TangentSpace 𝓘(ℝ, E) z) : E := v

/-- `α : FormAt` viewed in the model world. -/
abbrev toEF {p : ℕ} {z : M} (α : FormAt E p z) : E [⋀^Fin p]→L[ℝ] ℝ := α

/-- `ι_v α` on `T_zM` (instances fixed on the Riemannian side). -/
abbrev intT {p : ℕ} {z : M} (v : TangentSpace 𝓘(ℝ, E) z) (α : FormAt E (p + 1) z) : FormAt E p z :=
  @interior (TangentSpace 𝓘(ℝ, E) z) inferInstance inferInstance p v α

/-- `θ ∧ α` on `T_zM` (instances fixed on the Riemannian side). -/
abbrev wedgeT {p : ℕ} {z : M} (θ : TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) (α : FormAt E p z) :
    FormAt E (p + 1) z :=
  @wedge1 (TangentSpace 𝓘(ℝ, E) z) inferInstance inferInstance p θ α

theorem eventually_mem_target (x : M) :
    ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) x x), y ∈ (extChartAt 𝓘(ℝ, E) x).target :=
  (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x)

/-! ### Chart representatives of contractions -/

theorem chartRep_interior {p : ℕ} (V : Π z : M, TangentSpace 𝓘(ℝ, E) z) (eta : Form E M (p + 1))
    (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (chartRep (fun z ↦ intT (V z) (eta z)) x y : E [⋀^Fin p]→L[ℝ] ℝ) =
      interior (V := E) (coordVF x V y) (chartRep eta x y : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) := by
  ext m
  rw [chartRep_apply_eq _ x hy m]
  show _ = chartRep eta x y (Matrix.vecCons (coordVF x V y) m)
  rw [chartRep_apply_eq eta x hy]
  have hz := IntermediateCurvature.symm_mem_chart_source hy
  have hW : chartFrame (E := E) x ((extChartAt 𝓘(ℝ, E) x).symm y) (coordVF x V y) =
      V ((extChartAt 𝓘(ℝ, E) x).symm y) := by
    have := IntermediateCurvature.chartFrame_coordVF (x₀ := x) V hz
    rwa [(extChartAt 𝓘(ℝ, E) x).right_inv hy] at this
  show eta ((extChartAt 𝓘(ℝ, E) x).symm y) (Matrix.vecCons (V ((extChartAt 𝓘(ℝ, E) x).symm y))
    (fun i ↦ chartFrame (E := E) x ((extChartAt 𝓘(ℝ, E) x).symm y) (m i))) = _
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Matrix.cons_val_zero]
    exact hW.symm
  · rfl

theorem chartRep_wedge1 {p : ℕ} (θ : Π z : M, TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) (c : E →L[ℝ] ℝ)
    (eta : Form E M p) (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target)
    (hθ : ∀ u : E, θ ((extChartAt 𝓘(ℝ, E) x).symm y)
      (chartFrame (E := E) x ((extChartAt 𝓘(ℝ, E) x).symm y) u) = c u) :
    (chartRep (fun z ↦ wedgeT (θ z) (eta z)) x y : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) =
      wedge1 (V := E) c (chartRep eta x y : E [⋀^Fin p]→L[ℝ] ℝ) := by
  ext m
  rw [chartRep_apply_eq _ x hy m]
  refine (wedge1_apply (V := TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm y)) _ _ _).trans ?_
  refine Eq.trans ?_ (wedge1_apply (V := E) c _ m).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hθ (m i), chartRep_apply_eq eta x hy]
  rfl

/-! ### Differentiability and Leibniz rules -/

theorem differentiableAt_coordVF_center {V : Π z : M, TangentSpace 𝓘(ℝ, E) z} {x : M}
    (hV : MDiffAt (T% V) x) :
    DifferentiableAt ℝ (coordVF x V) (extChartAt 𝓘(ℝ, E) x x) :=
  IntermediateCurvature.differentiableAt_coordVF hV

theorem christoffelAt_eq_bilin (x : M) (u w : E) :
    christoffelAt (E := E) x u w =
      IntermediateCurvature.christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) u w := by
  show IntermediateCurvature.christoffelLin (E := E) x (extChartAt 𝓘(ℝ, E) x x) u w = _
  rw [IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
    IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x)]

/-- The derivative of the coordinate expression of a field at the centre:
`D V̂(v) = ∇_v V − Γ(v, V)`. -/
theorem fderiv_coordVF_center {V : Π z : M, TangentSpace 𝓘(ℝ, E) z} {x : M}
    (hV : MDiffAt (T% V) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    (fderiv ℝ (coordVF x V) (extChartAt 𝓘(ℝ, E) x x) v : E) =
      toE (cov V x v) - christoffelAt (E := E) x (toE v) (toE (V x)) := by
  have hz : x ∈ (chartAt E x).source := mem_chart_source E x
  have hX : MDiffAt (T% (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E v)) x :=
    (IntermediateCurvature.contMDiffAt_extend_two (x := x) v).mdifferentiableAt two_ne_zero
  have h1 := IntermediateCurvature.coordVF_leviCivitaConnection (x₀ := x) hz hX hV
  rw [FiberBundle.extend_apply_self] at h1
  have h2 : coordVF x (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E v)
      (extChartAt 𝓘(ℝ, E) x x) = v := by
    rw [IntermediateCurvature.coordVF_self, FiberBundle.extend_apply_self]
  have h3 : (tangentCoordChange 𝓘(ℝ, E) x x x (cov V x v) : E) = toE (cov V x v) :=
    tangentCoordChange_self (mem_extChartAt_source x)
  rw [h2, h3] at h1
  have h4 : christoffelAt (E := E) x (toE v) (toE (V x)) =
      IntermediateCurvature.christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) v
        (coordVF x V (extChartAt 𝓘(ℝ, E) x x)) := by
    rw [IntermediateCurvature.coordVF_self]
    exact christoffelAt_eq_bilin (E := E) x (toE v) (toE (V x))
  rw [h4, h1]
  abel

/-- The coordinate expression of a field, as a function equal to a constant near the centre. -/
theorem fderiv_coordVF_center_of_eventuallyEq {V : Π z : M, TangentSpace 𝓘(ℝ, E) z} {x : M}
    (a : E) (h : coordVF x V =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun _ ↦ a) :
    fderiv ℝ (coordVF x V) (extChartAt 𝓘(ℝ, E) x x) = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply a

theorem differentiableAt_chartRep_interior {p : ℕ} {V : Π z : M, TangentSpace 𝓘(ℝ, E) z}
    {eta : Form E M (p + 1)} {x : M} (hV : MDiffAt (T% V) x)
    (hη : DifferentiableAt ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x)) :
    DifferentiableAt ℝ (chartRep (fun z ↦ intT (V z) (eta z)) x) (extChartAt 𝓘(ℝ, E) x x) := by
  have hev : chartRep (fun z ↦ intT (V z) (eta z)) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ interior (V := E) (coordVF x V y) (chartRep eta x y : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
    (eventually_mem_target x).mono
      fun y hy ↦ chartRep_interior V eta x hy
  exact (differentiableAt_interior (differentiableAt_coordVF_center hV) hη).congr_of_eventuallyEq hev

/-- Leibniz rule for the interior product: `∇_v (ι_V η) = ι_{∇_v V} η + ι_V ∇_v η`. -/
theorem formCov_interior {p : ℕ} {V : Π z : M, TangentSpace 𝓘(ℝ, E) z} {eta : Form E M (p + 1)}
    {x : M} (hV : MDiffAt (T% V) x)
    (hη : DifferentiableAt ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (fun z ↦ intT (V z) (eta z)) x v =
      intT (cov V x v) (eta x) + intT (V x) (formCov eta x v) := by
  have hev : chartRep (fun z ↦ intT (V z) (eta z)) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ interior (V := E) (coordVF x V y) (chartRep eta x y : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
    (eventually_mem_target x).mono
      fun y hy ↦ chartRep_interior V eta x hy
  have hc := differentiableAt_coordVF_center hV
  have hD := fderiv_coordVF_center hV v
  have key := interior_leibniz_alg (W := E) (christoffelAt (E := E) x (toE v)) (V x : E)
    (fderiv ℝ (coordVF x V) (extChartAt 𝓘(ℝ, E) x x) v)
    (eta x : E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
    (fderiv ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x) v)
  have e1 : fderiv ℝ (coordVF x V) (extChartAt 𝓘(ℝ, E) x x) v + christoffelAt (E := E) x (toE v) (toE (V x)) =
      toE (cov V x v) := by rw [hD]; exact sub_add_cancel _ _
  rw [e1] at key
  refine (formCov_eq_sub (fun z ↦ intT (V z) (eta z)) x v).trans ?_
  have hf : (formCov eta x v : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) = _ := formCov_eq_sub eta x v
  rw [hev.fderiv_eq, fderiv_interior hc hη v, IntermediateCurvature.coordVF_self,
    chartRep_center, hf]
  exact key

theorem differentiableAt_chartRep_wedge1 {p : ℕ} {θ : Π z : M, TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ}
    {c : E →L[ℝ] ℝ} {x : M}
    (hθ : ∀ z ∈ (chartAt E x).source, ∀ u : E, θ z (chartFrame (E := E) x z u) = c u)
    {eta : Form E M p}
    (hη : DifferentiableAt ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x)) :
    DifferentiableAt ℝ (chartRep (fun z ↦ wedgeT (θ z) (eta z)) x) (extChartAt 𝓘(ℝ, E) x x) := by
  have hev : chartRep (fun z ↦ wedgeT (θ z) (eta z)) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ wedge1 (V := E) c (chartRep eta x y : E [⋀^Fin p]→L[ℝ] ℝ) :=
    (eventually_mem_target x).mono
      fun y hy ↦ chartRep_wedge1 θ c eta x hy
        (hθ _ (IntermediateCurvature.symm_mem_chart_source hy))
  exact (differentiableAt_wedge1_const c hη).congr_of_eventuallyEq hev

theorem wedgeT_eq {p : ℕ} {x : M} (θ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (β : E [⋀^Fin p]→L[ℝ] ℝ) :
    (wedgeT θ β : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) = wedge1 (V := E) (θ : E →L[ℝ] ℝ) β :=
  ContinuousAlternatingMap.ext fun w ↦
    (wedge1_apply (V := TangentSpace 𝓘(ℝ, E) x) θ β w).trans
      (wedge1_apply (V := E) (θ : E →L[ℝ] ℝ) β w).symm

/-- Leibniz rule for `θ ∧ η` with a covector field of constant chart expression `c`:
`∇_v (θ ∧ η) = θ ∧ ∇_v η − (c ∘ Γ(v)) ∧ η`. -/
theorem formCov_wedge1_const {p : ℕ} {θ : Π z : M, TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ}
    {c : E →L[ℝ] ℝ} {x : M}
    (hθ : ∀ z ∈ (chartAt E x).source, ∀ u : E, θ z (chartFrame (E := E) x z u) = c u)
    {eta : Form E M p}
    (hη : DifferentiableAt ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (fun z ↦ wedgeT (θ z) (eta z)) x v =
      wedgeT (θ x) (formCov eta x v) -
        wedgeT (c.comp (christoffelAt (E := E) x (toE v)) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (eta x) := by
  have hev : chartRep (fun z ↦ wedgeT (θ z) (eta z)) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ wedge1 (V := E) c (chartRep eta x y : E [⋀^Fin p]→L[ℝ] ℝ) :=
    (eventually_mem_target x).mono
      fun y hy ↦ chartRep_wedge1 θ c eta x hy
        (hθ _ (IntermediateCurvature.symm_mem_chart_source hy))
  have hθx : (θ x : E →L[ℝ] ℝ) = c := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have h1 := hθ x (mem_chart_source E x) u
    have h2 : (chartFrame (E := E) x x u : E) = u := tangentCoordChange_self (mem_extChartAt_source x)
    rw [h2] at h1
    exact h1
  have key := wedge1_leibniz_alg (W := E) (christoffelAt (E := E) x (toE v)) c
    (eta x : E [⋀^Fin p]→L[ℝ] ℝ) (fderiv ℝ (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x) v)
  refine (formCov_eq_sub (fun z ↦ wedgeT (θ z) (eta z)) x v).trans ?_
  have hf : (formCov eta x v : E [⋀^Fin p]→L[ℝ] ℝ) = _ := formCov_eq_sub eta x v
  rw [hev.fderiv_eq, fderiv_wedge1_const c hη v, hf]
  have e1 : ∀ β : E [⋀^Fin p]→L[ℝ] ℝ, (wedgeT (θ x) β : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) =
      wedge1 (V := E) c β := fun β ↦ (wedgeT_eq (θ x) β).trans (by rw [hθx])
  have e2 := wedgeT_eq (c.comp (christoffelAt (E := E) x (toE v)) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (eta x : E [⋀^Fin p]→L[ℝ] ℝ)
  rw [e1, e2]
  rw [← e1 (eta x : E [⋀^Fin p]→L[ℝ] ℝ)] at key
  exact key

theorem formCov_zero_form {p : ℕ} (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (0 : Form E M p) x v = 0 := by
  have hc : chartRep (0 : Form E M p) x = fun _ ↦ 0 := funext (chartRep_zero x)
  have hd : DifferentiableAt ℝ (chartRep (0 : Form E M p) x) (extChartAt 𝓘(ℝ, E) x x) := by
    rw [hc]; exact differentiableAt_const _
  have h := formCov_smul_form (η := (0 : Form E M p)) x 0 hd v
  rwa [zero_smul, zero_smul] at h

/-- `∇_v` of a finite sum of forms. -/
theorem formCov_sum {p : ℕ} {ι : Type*} (s : Finset ι) (eta : ι → Form E M p) (x : M)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (chartRep (eta i) x) (extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    DifferentiableAt ℝ (chartRep (fun z ↦ ∑ i ∈ s, eta i z) x) (extChartAt 𝓘(ℝ, E) x x) ∧
      formCov (fun z ↦ ∑ i ∈ s, eta i z) x v = ∑ i ∈ s, formCov (eta i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun z ↦ ∑ i ∈ (∅ : Finset ι), eta i z) = (0 : Form E M p) := by
      funext z; simp
    rw [h0]
    refine ⟨?_, ?_⟩
    · have : chartRep (0 : Form E M p) x = fun _ ↦ 0 := funext (chartRep_zero x)
      rw [this]
      exact differentiableAt_const _
    · rw [formCov_zero_form, Finset.sum_empty]
  | insert a s ha ih =>
    have hs := ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
    have ha' := hd a (Finset.mem_insert_self a s)
    have e : (fun z ↦ ∑ i ∈ insert a s, eta i z) =
        eta a + (fun z ↦ ∑ i ∈ s, eta i z) := by
      funext z; simp [Finset.sum_insert ha]
    rw [e]
    refine ⟨?_, ?_⟩
    · have : chartRep (eta a + (fun z ↦ ∑ i ∈ s, eta i z)) x =
          chartRep (eta a) x + chartRep (fun z ↦ ∑ i ∈ s, eta i z) x :=
        funext (chartRep_add (eta a) (fun z ↦ ∑ i ∈ s, eta i z) x)
      rw [this]
      exact ha'.add hs.1
    · rw [formCov_add_form x ha' hs.1 v, hs.2, Finset.sum_insert ha]

/-! ### Tensoriality of the second covariant derivative -/

theorem chartRep_formCov_eq_tensor {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    (F : Π z : M, TangentSpace 𝓘(ℝ, E) z) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (chartRep (fun z ↦ formCov om z (F z)) x y : E [⋀^Fin p]→L[ℝ] ℝ) =
      tensorChartRep (covTensor om) x y (coordVF x F y) := by
  rw [chartRep_formCov h F x hy, tensorChartRep_covTensor h x hy]
  rfl

theorem differentiableAt_tensorChartRep_covTensor {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    (x : M) :
    DifferentiableAt ℝ (tensorChartRep (covTensor om) x) (extChartAt 𝓘(ℝ, E) x x) :=
  (((isSmoothTensor_covTensor h) x).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x))).differentiableAt
    (by simp)

theorem tensorChartRep_covTensor_center {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M) :
    tensorChartRep (covTensor om) x (extChartAt 𝓘(ℝ, E) x x) =
      (covTensor om x : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) := by
  rw [tensorChartRep_covTensor h x (mem_extChartAt_target x), chartRep_center]
  rfl

theorem differentiableAt_chartRep_formCov_field {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    {F : Π z : M, TangentSpace 𝓘(ℝ, E) z} {x : M} (hF : MDiffAt (T% F) x) :
    DifferentiableAt ℝ (chartRep (fun z ↦ formCov om z (F z)) x) (extChartAt 𝓘(ℝ, E) x x) := by
  have hev : chartRep (fun z ↦ formCov om z (F z)) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ tensorChartRep (covTensor om) x y (coordVF x F y) :=
    (eventually_mem_target x).mono
      fun y hy ↦ chartRep_formCov_eq_tensor h F x hy
  exact ((differentiableAt_tensorChartRep_covTensor h x).clm_apply
    (differentiableAt_coordVF_center hF)).congr_of_eventuallyEq hev

/-- The second derivative of the chart representative in the direction `v` and the field value `w`,
a function of `w` only. -/
def contrHessChartC {p : ℕ} (om : Form E M p) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (w : E) :
    E [⋀^Fin p]→L[ℝ] ℝ :=
  fderiv ℝ (tensorChartRep (covTensor om) x) (extChartAt 𝓘(ℝ, E) x x) v w -
    tensorChartRep (covTensor om) x (extChartAt 𝓘(ℝ, E) x x) (christoffelAt (E := E) x (toE v) w) -
      derivAct (V := E) (christoffelAt (E := E) x (toE v))
        (tensorChartRep (covTensor om) x (extChartAt 𝓘(ℝ, E) x x) w)

theorem formCov_formCov_field_aux {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    {F : Π z : M, TangentSpace 𝓘(ℝ, E) z} {x : M} (hF : MDiffAt (T% F) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (formCov (fun z ↦ formCov om z (F z)) x v : E [⋀^Fin p]→L[ℝ] ℝ) =
      toEF (formCov om x (cov F x v)) + contrHessChartC om x v (toE (F x)) := by
  have hev : chartRep (fun z ↦ formCov om z (F z)) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ tensorChartRep (covTensor om) x y (coordVF x F y) :=
    (eventually_mem_target x).mono
      fun y hy ↦ chartRep_formCov_eq_tensor h F x hy
  have hΞ := differentiableAt_tensorChartRep_covTensor h x
  have hc := differentiableAt_coordVF_center hF
  have hfd := (hΞ.hasFDerivAt.clm_apply hc.hasFDerivAt).fderiv
  have hD := fderiv_coordVF_center hF v
  have h0 := tensorChartRep_covTensor_center h x
  have hQ : (formCov om x (F x) : E [⋀^Fin p]→L[ℝ] ℝ) =
      tensorChartRep (covTensor om) x (extChartAt 𝓘(ℝ, E) x x) (toE (F x)) := by
    rw [h0]; rfl
  have hQ' : (formCov om x (cov F x v) : E [⋀^Fin p]→L[ℝ] ℝ) =
      tensorChartRep (covTensor om) x (extChartAt 𝓘(ℝ, E) x x) (toE (cov F x v)) := by
    rw [h0]; rfl
  refine (formCov_eq_sub (fun z ↦ formCov om z (F z)) x v).trans ?_
  have hfdv : (fderiv ℝ (fun y ↦ tensorChartRep (covTensor om) x y (coordVF x F y))
      (extChartAt 𝓘(ℝ, E) x x)) v =
      tensorChartRep (covTensor om) x (extChartAt 𝓘(ℝ, E) x x)
        (fderiv ℝ (coordVF x F) (extChartAt 𝓘(ℝ, E) x x) v) +
      fderiv ℝ (tensorChartRep (covTensor om) x) (extChartAt 𝓘(ℝ, E) x x) v
        (coordVF x F (extChartAt 𝓘(ℝ, E) x x)) := by rw [hfd]; rfl
  rw [hev.fderiv_eq, hfdv, hQ', contrHessChartC, hD, map_sub, IntermediateCurvature.coordVF_self]
  show _ - derivAct (V := E) (christoffelAt (E := E) x (toE v)) (formCov om x (F x) : E [⋀^Fin p]→L[ℝ] ℝ) = _
  rw [hQ]
  abel

theorem contr_formHess_eq_hessChartC {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (formHess om x v w : E [⋀^Fin p]→L[ℝ] ℝ) = contrHessChartC om x v (toE w) := by
  have hext := mdifferentiableAt_extend_tangent x w
  have e2 := formCov_formCov_field_aux h hext v
  rw [FiberBundle.extend_apply_self] at e2
  exact sub_eq_of_eq_add' e2

/-- **Tensoriality of `∇²`**: for every field `F` differentiable at `x`,
`∇_v (∇_F ω) = ∇²_{v,F x} ω + ∇_{∇_v F} ω` (so `formHess` does not depend on the extension). -/
theorem formCov_formCov_field {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    {F : Π z : M, TangentSpace 𝓘(ℝ, E) z} {x : M} (hF : MDiffAt (T% F) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (fun z ↦ formCov om z (F z)) x v = formHess om x v (F x) + formCov om x (cov F x v) := by
  have e1 := formCov_formCov_field_aux h hF v
  have e3 := contr_formHess_eq_hessChartC h x v (F x)
  exact e1.trans ((congrArg (fun t ↦ toEF (formCov om x (cov F x v)) + t) e3.symm).trans
    (add_comm _ _))

end RicciGeometry
