module

public import RicciGeometry.Forms.ContractionsFrame

/-!
# `∇` commutes with the contractions `δ` and `d`

For a smooth form `ω` on `M`, a point `x` and a direction `v ∈ T_xM`:

* `formCov_codiff`: `∇_v (δω) = −Σ_i ι_{e_i} ∇²_{v,e_i} ω`;
* `formCov_formD`: `∇_v (dω) = Σ_i e^i ∧ ∇²_{v,e_i} ω`,

for the orthonormal basis `e = onb x` of `T_xM`.

Proof (frame-free version of the printed one). Near `x` both `δω` and `dω` are frame sums
`Σ_i Φ(E^i, ∇_{E_i} ω)` over the coordinate frame `E_i` and its metric dual `E^i` (the frame formulas
for `δ` and `d`, and basis
independence of `Σ Φ(E^i, E_i)`), so `∇_v` is computed by the Leibniz rules of
`Forms/ContractionsChart`, the second derivative by tensoriality of `∇²`; the connection terms
`∇_v E_i = A E_i`, `∇_v E^i = A' E^i` cancel because `A' = −Aᵀ` (metric compatibility).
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

open IntermediateCurvature (frameF dualFrame frameTriv chartFrame)

/-- `(u, w) ↦ ι_u ∇_w ω` as a bilinear map on `T_zM`. -/
def interiorCovBil {p : ℕ} (om : Form E M (p + 1)) (z : M) :
    TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] FormAt E p z :=
  LinearMap.mk₂ ℝ (fun u w ↦ (interior (V := TangentSpace 𝓘(ℝ, E) z) u (formCov om z w) : FormAt E p z))
    (fun u u' w ↦ interior_add_left u u' _) (fun c u w ↦ interior_smul_left c u _)
    (fun u w w' ↦ by rw [formCov_add_dir, interior_add])
    (fun c u w ↦ by rw [formCov_smul_dir, interior_smul])

/-- `(u, w) ↦ u^♭ ∧ ∇_w ω` as a bilinear map on `T_zM`. -/
def wedgeCovBil {p : ℕ} (om : Form E M p) (z : M) :
    TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] FormAt E (p + 1) z :=
  LinearMap.mk₂ ℝ (fun u w ↦ (wedge1 (innerSL ℝ u) (formCov om z w) : FormAt E (p + 1) z))
    (fun u u' w ↦ by rw [map_add, wedge1_add_left])
    (fun c u w ↦ by rw [map_smul, wedge1_smul_left])
    (fun u w w' ↦ by rw [formCov_add_dir, wedge1_add_right])
    (fun c u w ↦ by rw [formCov_smul_dir, wedge1_smul_right])

/-- `(u, w) ↦ ι_u ∇²_{v,w} ω` as a bilinear map on `T_xM`. -/
def interiorHessBil {p : ℕ} {om : Form E M (p + 1)} (h : IsSmoothForm om) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] FormAt E p x :=
  LinearMap.mk₂ ℝ (fun u w ↦ (interior (V := TangentSpace 𝓘(ℝ, E) x) u (formHess om x v w) : FormAt E p x))
    (fun u u' w ↦ interior_add_left u u' _) (fun c u w ↦ interior_smul_left c u _)
    (fun u w w' ↦ by rw [formHess_add_right h, interior_add])
    (fun c u w ↦ by rw [formHess_smul_right h, interior_smul])

/-- `(u, w) ↦ u^♭ ∧ ∇²_{v,w} ω` as a bilinear map on `T_xM`. -/
def wedgeHessBil {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] FormAt E (p + 1) x :=
  LinearMap.mk₂ ℝ (fun u w ↦ (wedge1 (innerSL ℝ u) (formHess om x v w) : FormAt E (p + 1) x))
    (fun u u' w ↦ by rw [map_add, wedge1_add_left])
    (fun c u w ↦ by rw [map_smul, wedge1_smul_left])
    (fun u w w' ↦ by rw [formHess_add_right h, wedge1_add_right])
    (fun c u w ↦ by rw [formHess_smul_right h, wedge1_smul_right])

theorem aux_add_codiff {G : Type*} [AddCommGroup G] (A' H C : G) (h : A' + C = 0) :
    A' + (H + C) = H := by
  rw [add_left_comm, h, add_zero]

theorem aux_add_formD {G : Type*} [AddCommGroup G] (H C A' : G) (h : A' + C = 0) :
    H + (C + A') = H := by
  rw [add_comm C A', h, add_zero]

/-- **`∇` commutes with `δ`**: `∇_v (δω) = −Σ_i ι_{e_i} ∇²_{v,e_i} ω`. -/
theorem formCov_codiff {p : ℕ} {om : Form E M (p + 1)} (h : IsSmoothForm om) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (codiff om) x v = -∑ i, interior (onb x i) (formHess om x v (onb x i)) := by
  classical
  have hxb : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  have hFd : ∀ i : Fin (Module.finrank ℝ E), MDiffAt (T% (frameF E x i)) x := fun i ↦
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x i).mdifferentiableAt one_ne_zero
  have hDd : ∀ i : Fin (Module.finrank ℝ E), MDiffAt (T% (dualFrame E x i)) x := fun i ↦
    (IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x i).mdifferentiableAt one_ne_zero
  have hQd : ∀ i : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (chartRep (fun z ↦ formCov om z (frameF E x i z)) x) (extChartAt 𝓘(ℝ, E) x x) := fun i ↦
    differentiableAt_chartRep_formCov_field h (hFd i)
  have hRd : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))), DifferentiableAt ℝ
      (chartRep (fun z ↦ intT (dualFrame E x i z) (formCov om z (frameF E x i z))) x)
      (extChartAt 𝓘(ℝ, E) x x) := fun i _ ↦
    differentiableAt_chartRep_interior (hDd i) (hQd i)
  have hS := formCov_sum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i z ↦ intT (dualFrame E x i z) (formCov om z (frameF E x i z))) x hRd v
  have hev : ∀ᶠ z in 𝓝 x, codiff om z = ((-1 : ℝ) • (fun z ↦ ∑ i : Fin (Module.finrank ℝ E),
      intT (dualFrame E x i z) (formCov om z (frameF E x i z)) : Form E M p)) z := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    have hsum := sum_frame_bilin (N := FormAt E p z) x hz (interiorCovBil om z)
    show -∑ k, interior (onb z k) (formCov om z (onb z k)) =
      (-1 : ℝ) • ∑ i, intT (dualFrame E x i z) (formCov om z (frameF E x i z))
    exact (congrArg Neg.neg hsum.symm).trans (neg_one_smul_alt (V := TangentSpace 𝓘(ℝ, E) z) _).symm
  rw [formCov_congr x hev v, formCov_smul_form x (-1) hS.1 v, hS.2]
  refine (neg_one_smul_alt (V := TangentSpace 𝓘(ℝ, E) x) _).trans (congrArg Neg.neg ?_)
  obtain ⟨A, A', hA, hA', hskew⟩ := exists_frame_endomorphisms (E := E) x v
  have hB : ∀ i, (frameTriv E x).basisAt (Module.finBasis ℝ E) hxb i = frameF E x i x :=
    fun i ↦ (IntermediateCurvature.frameF_apply hxb i).symm
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      formCov (fun z ↦ intT (dualFrame E x i z) (formCov om z (frameF E x i z))) x v =
        interiorCovBil om x (A' (dualFrame E x i x)) (frameF E x i x) +
          (interiorHessBil h x v (dualFrame E x i x) (frameF E x i x) +
            interiorCovBil om x (dualFrame E x i x) (A (frameF E x i x))) := by
    intro i
    rw [formCov_interior (hDd i) (hQd i) v, formCov_formCov_field h (hFd i) v, ← hA' i, ← hA i]
    simp only [intT]
    rw [interior_add]
    rfl
  have cancel := sum_bilin_dual_cancel ((frameTriv E x).basisAt (Module.finBasis ℝ E) hxb)
    (D := fun i ↦ dualFrame E x i x) (fun i w ↦ IntermediateCurvature.inner_dualFrame hxb i w)
    (onb x) A A' hskew (interiorCovBil om x)
  simp only [hB] at cancel
  have hsum2 := sum_frame_bilin (N := FormAt E p x) x hxb (interiorHessBil h x v)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact (aux_add_codiff _ _ _ cancel).trans hsum2

/-- In the coordinate frame, `A = Γ(v)` at the centre. -/
theorem endo_eq_christoffelAt (x : M) (v : TangentSpace 𝓘(ℝ, E) x)
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hA : ∀ j, A (frameF E x j x) = cov (frameF E x j) x v) (w : TangentSpace 𝓘(ℝ, E) x) :
    toE (A w) = christoffelAt (E := E) x (toE v) (toE w) := by
  have hxb : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  have hexp := IntermediateCurvature.eq_sum_dualFrame (E := E) (p := x) (y := x) hxb w
  have e1 : A w = ∑ i, ⟪dualFrame E x i x, w⟫ • A (frameF E x i x) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul]
  have e2 : christoffelAt (E := E) x (toE v) (toE w) =
      ∑ i, ⟪dualFrame E x i x, w⟫ • christoffelAt (E := E) x (toE v) (toE (frameF E x i x)) := by
    have hw : toE w = ∑ i, ⟪dualFrame E x i x, w⟫ • toE (frameF E x i x) := hexp
    rw [hw, map_sum]
    simp only [map_smul]
  rw [e1, e2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hA i]; congr 1; exact cov_frameF x v i

/-- **`∇` commutes with `d`**: `∇_v (dω) = Σ_i e^i ∧ ∇²_{v,e_i} ω`. -/
theorem formCov_formD {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (formD om) x v =
      ∑ i, wedge1 (innerSL ℝ (onb x i)) (formHess om x v (onb x i)) := by
  classical
  have hxb : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  have hFd : ∀ i : Fin (Module.finrank ℝ E), MDiffAt (T% (frameF E x i)) x := fun i ↦
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x i).mdifferentiableAt one_ne_zero
  have hQd : ∀ i : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (chartRep (fun z ↦ formCov om z (frameF E x i z)) x) (extChartAt 𝓘(ℝ, E) x x) := fun i ↦
    differentiableAt_chartRep_formCov_field h (hFd i)
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)
  have hθ : ∀ i : Fin (Module.finrank ℝ E), ∀ z ∈ (chartAt E x).source, ∀ u : E,
      innerSL ℝ (dualFrame E x i z) (chartFrame (E := E) x z u) = c i u := by
    intro i z hz u
    rw [innerSL_dualFrame_chartFrame hz i u]
    simp [c]
  have hRd : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))), DifferentiableAt ℝ
      (chartRep (fun z ↦ wedgeT (innerSL ℝ (dualFrame E x i z))
        (formCov om z (frameF E x i z))) x) (extChartAt 𝓘(ℝ, E) x x) := fun i _ ↦
    differentiableAt_chartRep_wedge1 (θ := fun z ↦ innerSL ℝ (dualFrame E x i z)) (hθ i) (hQd i)
  have hS := formCov_sum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i z ↦ wedgeT (innerSL ℝ (dualFrame E x i z)) (formCov om z (frameF E x i z))) x hRd v
  have hev : ∀ᶠ z in 𝓝 x, formD om z = ∑ i : Fin (Module.finrank ℝ E),
      wedgeT (innerSL ℝ (dualFrame E x i z)) (formCov om z (frameF E x i z)) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    have hsum := sum_frame_bilin (N := FormAt E (p + 1) z) x hz (wedgeCovBil om z)
    exact (formD_eq_sum_wedge_formCov h z (onb z)).trans hsum.symm
  rw [formCov_congr x hev v, hS.2]
  obtain ⟨A, A', hA, hA', hskew⟩ := exists_frame_endomorphisms (E := E) x v
  have hB : ∀ i, (frameTriv E x).basisAt (Module.finBasis ℝ E) hxb i = frameF E x i x :=
    fun i ↦ (IntermediateCurvature.frameF_apply hxb i).symm
  have hAΓ := endo_eq_christoffelAt (E := E) x v A hA
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      formCov (fun z ↦ wedgeT (innerSL ℝ (dualFrame E x i z)) (formCov om z (frameF E x i z))) x v =
        wedgeHessBil h x v (dualFrame E x i x) (frameF E x i x) +
          (wedgeCovBil om x (dualFrame E x i x) (A (frameF E x i x)) +
            wedgeCovBil om x (A' (dualFrame E x i x)) (frameF E x i x)) := by
    intro i
    rw [formCov_wedge1_const (θ := fun z ↦ innerSL ℝ (dualFrame E x i z)) (c := c i) (hθ i) (hQd i) v,
      formCov_formCov_field h (hFd i) v, ← hA i]
    simp only [wedgeT]
    have hθx : ∀ u : E, innerSL ℝ (dualFrame E x i x) u = c i u := fun u ↦ by
      have h1 := hθ i x (mem_chart_source E x) u
      have h2 : (chartFrame (E := E) x x u : E) = u :=
        tangentCoordChange_self (mem_extChartAt_source x)
      rw [h2] at h1
      exact h1
    have hΓ : ((c i).comp (christoffelAt (E := E) x (toE v)) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) =
        (-1 : ℝ) • innerSL ℝ (A' (dualFrame E x i x)) := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have h1 : ⟪A' (dualFrame E x i x), w⟫ = -⟪dualFrame E x i x, A w⟫ := by
        rw [hskew, neg_apply, inner_neg_right]
      show c i (christoffelAt (E := E) x (toE v) (toE w)) = (-1 : ℝ) * ⟪A' (dualFrame E x i x), w⟫
      rw [h1, ← hAΓ w]
      have h3' : ⟪dualFrame E x i x, A w⟫ = c i (toE (A w)) := hθx (A w)
      rw [h3']
      ring
    rw [hΓ, wedge1_smul_left, neg_one_smul_alt (V := TangentSpace 𝓘(ℝ, E) x), sub_neg_eq_add,
      wedge1_add_right, add_assoc]
    rfl
  have cancel := sum_bilin_dual_cancel ((frameTriv E x).basisAt (Module.finBasis ℝ E) hxb)
    (D := fun i ↦ dualFrame E x i x) (fun i w ↦ IntermediateCurvature.inner_dualFrame hxb i w)
    (onb x) A A' hskew (wedgeCovBil om x)
  simp only [hB] at cancel
  have hsum2 := sum_frame_bilin (N := FormAt E (p + 1) x) x hxb (wedgeHessBil h x v)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact (aux_add_formD _ _ _ cancel).trans hsum2

end RicciGeometry
