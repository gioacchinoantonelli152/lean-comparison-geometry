module

public import IntermediateCurvature.Analysis.Hessian
public import IntermediateCurvature.Foundations.FrameSmooth

/-!
# Local frames and their metric duals

Fix `p : M` and the trivialization `e = trivializationAt` of the tangent bundle at `p`, with
base set `e.baseSet` (the chart domain at `p`). For the basis `b = Module.finBasis ℝ E`:

* `frameF p i = e.localFrame b i`: the coordinate frame `E_i` (smooth on `e.baseSet`);
* `dualFrame p i y`: the metric dual frame `E^i`, the Riesz representative of the `i`-th frame
  coefficient, so `⟪E^i, E_j⟫ = δ_ij` on `e.baseSet` (`inner_dualFrame_frameF`). It is smooth
  at `p` (`contMDiffAt_dualFrame`), by `contMDiffAt_section_of_inner_localFrame`.

Frame formulas on `e.baseSet`:
* `trace_eq_sum_dualFrame`: `tr A = Σ_i ⟪E^i, A E_i⟫`;
* `rdiv_eq_sum_dualFrame`: `div X = Σ_i ⟪E^i, ∇_{E_i} X⟫`;
* `ricci_eq_sum_dualFrame`: `Ric(u,v) = Σ_i ⟪E^i, R(E_i,u)v⟫`.

Derivatives at `p`:
* `inner_cov_dualFrame`: `⟪∇_v E^i, E_j⟫ = -⟪E^i, ∇_v E_j⟫` (metric compatibility);
* `sum_inner_cancel`: the algebraic cancellation `Σ_i ⟪E^i, A(∇_v E_i)⟫ + Σ_i ⟪∇_v E^i, A E_i⟫ = 0`
  used by the Bochner identity.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Pure linear algebra -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- Expansion in a basis whose coefficients are inner products with dual vectors. -/
lemma eq_sum_inner_dual_smul (B : Module.Basis ι ℝ V) {D : ι → V}
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (w : V) : w = ∑ i, ⟪D i, w⟫ • B i := by
  simp_rw [hD]; exact (B.sum_repr w).symm

/-- Trace through a basis and its dual vectors. -/
lemma trace_eq_sum_inner_dual (B : Module.Basis ι ℝ V) {D : ι → V}
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V A = ∑ i, ⟪D i, A (B i)⟫ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hD]

/-- **Algebraic cancellation.** If `⟪F_i, B_j⟫ = -⟪D_i, G_j⟫`, then
`Σ_i ⟪D_i, A G_i⟫ + Σ_i ⟪F_i, A B_i⟫ = 0`. -/
lemma sum_inner_cancel (B : Module.Basis ι ℝ V) {D : ι → V}
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (A : V →ₗ[ℝ] V) (G F : ι → V)
    (hF : ∀ i j, ⟪F i, B j⟫ = -⟪D i, G j⟫) :
    ∑ i, ⟪D i, A (G i)⟫ + ∑ i, ⟪F i, A (B i)⟫ = 0 := by
  have hexp := eq_sum_inner_dual_smul B hD
  have h1 : ∑ i, ⟪F i, A (B i)⟫ = -∑ j, ∑ i, ⟪D j, A (B i)⟫ * ⟪D i, G j⟫ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    conv_lhs => rw [hexp (A (B i))]
    rw [inner_sum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    rw [real_inner_smul_right, hF]
    ring
  have h2 : ∀ j, ∑ i, ⟪D j, A (B i)⟫ * ⟪D i, G j⟫ = ⟪D j, A (G j)⟫ := by
    intro j
    conv_rhs => rw [hexp (G j)]
    rw [map_sum, inner_sum]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    rw [map_smul, real_inner_smul_right, mul_comm]
  simp_rw [h1, h2]
  ring

end Algebra

/-! ### The frame and its dual -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
local notation "ι" => Fin (Module.finrank ℝ E)
local notation "bE" => Module.finBasis ℝ E

variable (E) in
/-- The trivialization of the tangent bundle at `p` used for frames. -/
abbrev frameTriv (p : M) := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) p

variable (E) in
/-- The coordinate frame `E_i` at `p` (zero outside the chart domain). -/
def frameF (p : M) (i : ι) : Π y : M, TangentSpace 𝓘(ℝ, E) y :=
  (frameTriv E p).localFrame bE i

variable (E) in
/-- The metric dual frame `E^i` at `p`: `⟪E^i, w⟫` is the `i`-th coefficient of `w` in the
frame `E_j`. -/
def dualFrame (p : M) (i : ι) (y : M) : TangentSpace 𝓘(ℝ, E) y :=
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) y)).symm
    (LinearMap.toContinuousLinearMap ((frameTriv E p).localFrameCoeff 𝓘(ℝ, E) bE i y))

variable {p y : M}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma mem_frameTriv_baseSet (p : M) : p ∈ (frameTriv E p).baseSet :=
  FiberBundle.mem_baseSet_trivializationAt' p

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma frameTriv_baseSet_mem_nhds (p : M) : (frameTriv E p).baseSet ∈ 𝓝 p :=
  (frameTriv E p).open_baseSet.mem_nhds (mem_frameTriv_baseSet p)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma frameF_apply (hy : y ∈ (frameTriv E p).baseSet) (i : ι) :
    frameF E p i y = (frameTriv E p).basisAt bE hy i :=
  Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hy

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma inner_dualFrame_apply (i : ι) (w : TangentSpace 𝓘(ℝ, E) y) :
    ⟪dualFrame E p i y, w⟫ = (frameTriv E p).localFrameCoeff 𝓘(ℝ, E) bE i y w := by
  rw [dualFrame, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma inner_dualFrame (hy : y ∈ (frameTriv E p).baseSet) (i : ι) (w : TangentSpace 𝓘(ℝ, E) y) :
    ⟪dualFrame E p i y, w⟫ = ((frameTriv E p).basisAt bE hy).repr w i := by
  rw [inner_dualFrame_apply]
  have h := (frameTriv E p).localFrameCoeff_apply_of_mem_baseSet (I := 𝓘(ℝ, E)) bE hy
    (extend E w) i
  simpa only [extend_apply_self] using h

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma inner_dualFrame_frameF (hy : y ∈ (frameTriv E p).baseSet) (i j : ι) :
    ⟪dualFrame E p i y, frameF E p j y⟫ = if i = j then 1 else 0 := by
  rw [inner_dualFrame hy, frameF_apply hy, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma eventuallyEq_inner_dualFrame_frameF (p : M) (i j : ι) :
    (fun y ↦ ⟪dualFrame E p i y, frameF E p j y⟫) =ᶠ[𝓝 p]
      fun _ ↦ if i = j then (1 : ℝ) else 0 := by
  filter_upwards [frameTriv_baseSet_mem_nhds (E := E) p] with y hy
  exact inner_dualFrame_frameF hy i j

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma contMDiffAt_frameF (p : M) (i : ι) {k : ℕ∞} : CMDiffAt k (T% (frameF E p i)) p :=
  (contMDiffAt_localFrame_of_mem (I := 𝓘(ℝ, E)) ∞ (frameTriv E p) bE i
    (mem_frameTriv_baseSet p)).of_le (by exact_mod_cast le_top)

/-- The dual frame is smooth at `p`. -/
lemma contMDiffAt_dualFrame (p : M) (i : ι) {k : ℕ∞} : CMDiffAt k (T% (dualFrame E p i)) p := by
  refine contMDiffAt_section_of_inner_localFrame (I := 𝓘(ℝ, E))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) bE fun l ↦ ?_
  exact contMDiffAt_const.congr_of_eventuallyEq (eventuallyEq_inner_dualFrame_frameF p i l)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Expansion in the frame on the chart domain. -/
lemma eq_sum_dualFrame (hy : y ∈ (frameTriv E p).baseSet) (w : TangentSpace 𝓘(ℝ, E) y) :
    w = ∑ i, ⟪dualFrame E p i y, w⟫ • frameF E p i y := by
  simp_rw [frameF_apply hy]
  exact eq_sum_inner_dual_smul _ (inner_dualFrame hy) w

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Trace in the frame**: `tr A = Σ_i ⟪E^i, A E_i⟫` on the chart domain. -/
lemma trace_eq_sum_dualFrame (hy : y ∈ (frameTriv E p).baseSet)
    (A : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y) :
    LinearMap.trace ℝ _ A = ∑ i, ⟪dualFrame E p i y, A (frameF E p i y)⟫ := by
  simp_rw [frameF_apply hy]
  exact trace_eq_sum_inner_dual _ (inner_dualFrame hy) A

/-- **Divergence in the frame**: `div X = Σ_i ⟪E^i, ∇_{E_i} X⟫` on the chart domain. -/
lemma rdiv_eq_sum_dualFrame (hy : y ∈ (frameTriv E p).baseSet)
    (X : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
    rdiv X y = ∑ i, ⟪dualFrame E p i y, cov X y (frameF E p i y)⟫ :=
  trace_eq_sum_dualFrame hy _

/-- **Ricci curvature in the frame**: `Ric(u,v) = Σ_i ⟪E^i, R(E_i,u)v⟫` on the chart domain. -/
lemma ricci_eq_sum_dualFrame (hy : y ∈ (frameTriv E p).baseSet)
    (u v : TangentSpace 𝓘(ℝ, E) y) :
    (curvTensor y).ricci u v = ∑ i, ⟪dualFrame E p i y, curvTensor y (frameF E p i y) u v⟫ :=
  trace_eq_sum_dualFrame hy _

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The algebraic cancellation in the frame. -/
lemma sum_inner_cancel_frame (hy : y ∈ (frameTriv E p).baseSet)
    (A : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (G F : ι → TangentSpace 𝓘(ℝ, E) y)
    (hF : ∀ i j, ⟪F i, frameF E p j y⟫ = -⟪dualFrame E p i y, G j⟫) :
    ∑ i, ⟪dualFrame E p i y, A (G i)⟫ + ∑ i, ⟪F i, A (frameF E p i y)⟫ = 0 := by
  simp_rw [frameF_apply hy] at hF ⊢
  exact sum_inner_cancel _ (inner_dualFrame hy) A G F hF

/-- Metric compatibility for the dual frame: `⟪∇_v E^i, E_j⟫ = -⟪E^i, ∇_v E_j⟫` at `p`. -/
lemma inner_cov_dualFrame (p : M) (i j : ι) (v : TangentSpace 𝓘(ℝ, E) p) :
    ⟪cov (dualFrame E p i) p v, frameF E p j p⟫ =
      -⟪dualFrame E p i p, cov (frameF E p j) p v⟫ := by
  have h := mvfderiv_inner_eq_cov (extend E v)
    ((contMDiffAt_dualFrame (k := 1) p i).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_frameF (k := 1) p j).mdifferentiableAt one_ne_zero)
  rw [mvfderiv_congr_of_eventuallyEq (eventuallyEq_inner_dualFrame_frameF p i j),
    mvfderiv_const] at h
  simp only [extend_apply_self, zero_apply] at h
  linarith

end IntermediateCurvature
