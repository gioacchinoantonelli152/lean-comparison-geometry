module

public import IntermediateCurvature.Analysis.DualFrame
public import IntermediateCurvature.Analysis.CurvatureIdentity

/-!
# The integrated polarized Bochner identity for vector fields (W1)

For vector fields `X Y` of class `C²` (`ricci_eq_bochner`, pointwise):

`Ric(X,Y) = div(∇_X Y) - div((div Y) X) + div X · div Y - tr(∇Y ∘ ∇X)`.

The proof differentiates `div Y = Σ_i ⟪E^i, ∇_{E_i} Y⟫` along `X` in a local frame `E_i` with
metric dual frame `E^i` (`Analysis/DualFrame.lean`); the connection terms of the frame cancel
(`sum_inner_cancel_frame`). Integrating, for `X` vanishing outside a compact set:

**`integral_ricci`**: `∫ Ric(X,Y) dμ = ∫ (div X · div Y - tr(∇Y ∘ ∇X)) dμ`,
with `tr(∇Y ∘ ∇X) = covTraceComp X Y`.

Side results: `contMDiffAt_rdiv` (the divergence of a `C²` field is `C¹`) and
`continuous_trace_cov_comp`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma mvfderiv_finset_sum {ι : Type*} (s : Finset ι) {g : ι → M → ℝ} {x : M}
    (hg : ∀ i ∈ s, MDiffAt (g i) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, mvfderiv 𝓘(ℝ, E) (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvfderiv_const (I := 𝓘(ℝ, E)) (0 : ℝ) (x := x)
  | insert a s ha ih =>
    have hs : MDiffAt (fun y ↦ ∑ i ∈ s, g i y) x := by
      have h := MDifferentiableAt.sum (t := s) (f := g) fun i hi ↦
        hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_fn] at h
    simp only [Finset.sum_insert ha]
    rw [mvfderiv_fun_add (hg a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- `tr(∇Y ∘ ∇X)` at `z`: the trace of the composition of the endomorphisms `v ↦ ∇_v X` and
`v ↦ ∇_v Y` of `T_zM`. -/
def covTraceComp (X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y) (z : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) z)
    ((cov Y z ∘L cov X z : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z) :
      TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) z)

/-- The divergence of a `C²` vector field is `C¹`. -/
theorem contMDiffAt_rdiv {Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hY : CMDiff 2 (T% Y)) (p : M) :
    CMDiffAt 1 (rdiv Y) p := by
  have hev : rdiv Y =ᶠ[𝓝 p] fun y ↦ ∑ i, ⟪dualFrame E p i y, cov Y y (frameF E p i y)⟫ := by
    filter_upwards [frameTriv_baseSet_mem_nhds (E := E) p] with y hy
    exact rdiv_eq_sum_dualFrame hy Y
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact contMDiffAt_finsetSum fun i _ ↦
    contMDiffAt_inner_two (contMDiffAt_dualFrame p i) (IsC2.cov (contMDiffAt_frameF p i) (hY p))

/-- `y ↦ tr(∇Y ∘ ∇X)` is continuous for `C²` fields. -/
theorem continuous_trace_cov_comp {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiff 2 (T% X)) (hY : CMDiff 2 (T% Y)) :
    Continuous (covTraceComp X Y) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have hev : covTraceComp X Y =ᶠ[𝓝 p]
      fun y ↦ ∑ i, ⟪dualFrame E p i y, cov Y y (cov X y (frameF E p i y))⟫ := by
    filter_upwards [frameTriv_baseSet_mem_nhds (E := E) p] with y hy
    exact trace_eq_sum_dualFrame hy _
  refine ContinuousAt.congr ?_ hev.symm
  have : CMDiffAt 0 (fun y ↦ ∑ i, ⟪dualFrame E p i y, cov Y y (cov X y (frameF E p i y))⟫) p :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_inner_two (contMDiffAt_dualFrame p i)
      (contMDiffAt_cov_zero (IsC2.cov (contMDiffAt_frameF p i) (hX p))
        ((hY p).of_le (by norm_num)))
  exact this.continuousAt

/-- The covariant derivative of a field vanishing near `z` vanishes at `z`. -/
lemma cov_eq_zero_of_eventuallyEq_zero {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} {z : M}
    (hX : MDiffAt (T% X) z) (h : ∀ᶠ w in 𝓝 z, X w = 0) : cov X z = 0 := by
  have hcov : IsCovariantDerivativeOn E
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).toFun univ :=
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
  have h0 : MDiffAt (T% (0 : Π x : M, TangentSpace 𝓘(ℝ, E) x)) z :=
    mdifferentiable_zeroSection ℝ (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (IB := 𝓘(ℝ, E))
      (F := E) z
  have hc : cov X z = cov (0 : Π x : M, TangentSpace 𝓘(ℝ, E) x) z :=
    hcov.congr_of_eventuallyEq (x := z) (σ := X) (σ' := 0) hX h0 univ_mem h
  rw [hc, CovariantDerivative.zero]
  rfl

/-- **Pointwise polarized Bochner identity** for `C²` vector fields:
`Ric(X,Y) = div(∇_X Y) - div((div Y) X) + div X · div Y - tr(∇Y ∘ ∇X)`. -/
theorem ricci_eq_bochner {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hX : CMDiff 2 (T% X))
    (hY : CMDiff 2 (T% Y)) (p : M) :
    (curvTensor p).ricci (X p) (Y p) =
      rdiv (fun y ↦ cov Y y (X y)) p - rdiv (rdiv Y • X) p + rdiv X p * rdiv Y p -
        covTraceComp X Y p := by
  have hp := mem_frameTriv_baseSet (E := E) p
  -- derivative of `div Y` along `X`
  have hev : rdiv Y =ᶠ[𝓝 p] fun y ↦ ∑ i, ⟪dualFrame E p i y, cov Y y (frameF E p i y)⟫ := by
    filter_upwards [frameTriv_baseSet_mem_nhds (E := E) p] with y hy
    exact rdiv_eq_sum_dualFrame hy Y
  have hD : ∀ i, MDiffAt (T% (dualFrame E p i)) p := fun i ↦
    (contMDiffAt_dualFrame (k := 1) p i).mdifferentiableAt one_ne_zero
  have hYE : ∀ i, MDiffAt (T% (fun y ↦ cov Y y (frameF E p i y))) p := fun i ↦
    (IsC2.cov (contMDiffAt_frameF p i) (hY p)).mdifferentiableAt one_ne_zero
  have hderiv : mvfderiv 𝓘(ℝ, E) (rdiv Y) p (X p) =
      ∑ i, (⟪cov (dualFrame E p i) p (X p), cov Y p (frameF E p i p)⟫ +
        ⟪dualFrame E p i p, cov (fun y ↦ cov Y y (frameF E p i y)) p (X p)⟫) := by
    rw [mvfderiv_congr_of_eventuallyEq hev, mvfderiv_finset_sum
      (g := fun i y ↦ ⟪dualFrame E p i y, cov Y y (frameF E p i y)⟫) _ fun i _ ↦
      MDifferentiableAt.inner_bundle (hD i) (hYE i)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    exact mvfderiv_inner_eq_cov X (hD i) (hYE i)
  -- second covariant derivative through curvature and torsion
  have hX2 := hX p
  have hsec : ∀ i, cov (fun y ↦ cov Y y (frameF E p i y)) p (X p) =
      -curvTensor p (frameF E p i p) (X p) (Y p) + cov (fun y ↦ cov Y y (X y)) p (frameF E p i p) +
        cov Y p (cov (frameF E p i) p (X p)) - cov Y p (cov X p (frameF E p i p)) := by
    intro i
    have hR := curvField_eq_curvVec hX2 (contMDiffAt_frameF p i) (hY p)
    have hT := cov_sub_cov_eq_mlieBracket (IsC2.mdiff hX2)
      ((contMDiffAt_frameF (k := 2) p i).mdifferentiableAt two_ne_zero)
    have e1 : cov (fun y ↦ cov Y y (frameF E p i y)) p (X p) =
        curvField M X (frameF E p i) Y p + cov (fun y ↦ cov Y y (X y)) p (frameF E p i p) +
          cov Y p (mlieBracket 𝓘(ℝ, E) X (frameF E p i) p) := by
      simp only [curvField]; abel
    rw [e1, hR, curvVec_antisymm, ← hT, map_sub, curvTensor_apply]
    abel
  -- the four frame sums
  have hric := ricci_eq_sum_dualFrame hp (X p) (Y p)
  have hdiv := rdiv_eq_sum_dualFrame hp (fun y ↦ cov Y y (X y))
  have htr := trace_eq_sum_dualFrame hp
    ((cov Y p ∘L cov X p : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p) :
      TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p)
  have hcan := sum_inner_cancel_frame hp (cov Y p : TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] _)
    (fun i ↦ cov (frameF E p i) p (X p)) (fun i ↦ cov (dualFrame E p i) p (X p))
    (fun i j ↦ inner_cov_dualFrame p i j (X p))
  have hsum : mvfderiv 𝓘(ℝ, E) (rdiv Y) p (X p) =
      -(curvTensor p).ricci (X p) (Y p) + rdiv (fun y ↦ cov Y y (X y)) p -
        covTraceComp X Y p := by
    rw [hderiv, hric, hdiv, covTraceComp, htr]
    simp_rw [hsec, inner_sub_right, inner_add_right, inner_neg_right]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at hcan ⊢
    linarith
  -- Leibniz for `div ((div Y) X)`
  have hL := rdiv_smul (IsC2.mdiff hX2) ((contMDiffAt_rdiv hY p).mdifferentiableAt one_ne_zero)
  rw [hL, hsum]
  ring

end General

/-! ### The integrated identity -/

section Integral

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The integrated polarized Bochner identity (W1).** On a σ-compact Riemannian manifold with
Riemannian volume `μ`, for `C²` vector fields `X Y` with `X` vanishing outside a compact set,
`∫ Ric(X,Y) dμ = ∫ (div X · div Y - tr(∇Y ∘ ∇X)) dμ`. -/
theorem integral_ricci [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {X Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 2 (T% X)) (hY : CMDiff 2 (T% Y))
    {K : Set M} (hK : IsCompact K) (hXK : ∀ z ∉ K, X z = 0) :
    ∫ z, (curvTensor z).ricci (X z) (Y z) ∂μ =
      ∫ z, (rdiv X z * rdiv Y z - covTraceComp X Y z) ∂μ := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set A : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
    fun y ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Y y (X y) with hA
  set B : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := rdiv Y • X with hB
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by norm_num)
  have hAC : CMDiff 1 (T% A) := fun z ↦ IsC2.cov (hX z) (hY z)
  have hBC : CMDiff 1 (T% B) := fun z ↦ (contMDiffAt_rdiv hY z).smul_section (hX1 z)
  have hAK : ∀ z ∉ K, A z = 0 := fun z hz ↦ by simp [hA, hXK z hz]
  have hBK : ∀ z ∉ K, B z = 0 := fun z hz ↦ by simp [hB, hXK z hz]
  have hiA : Integrable (rdiv A) μ :=
    (continuous_rdiv hAC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ rdiv_eq_zero_of_notMem hAC hK.isClosed hAK hz)
  have hiB : Integrable (rdiv B) μ :=
    (continuous_rdiv hBC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ rdiv_eq_zero_of_notMem hBC hK.isClosed hBK hz)
  have hcovX : ∀ z ∉ K, CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M X z = 0 :=
    fun z hz ↦ cov_eq_zero_of_eventuallyEq_zero ((hX1 z).mdifferentiableAt one_ne_zero)
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) fun w hw ↦ hXK w hw)
  have hiR : Integrable (fun z ↦ rdiv X z * rdiv Y z -
        covTraceComp X Y z) μ := by
    refine Continuous.integrable_of_hasCompactSupport
      (((continuous_rdiv hX1).mul (continuous_rdiv (hY.of_le (by norm_num)))).sub
        (continuous_trace_cov_comp hX hY)) (HasCompactSupport.intro hK fun z hz ↦ ?_)
    rw [rdiv_eq_zero_of_notMem hX1 hK.isClosed hXK hz, covTraceComp, hcovX z hz]
    simp
  have hpt : ∀ z, (curvTensor z).ricci (X z) (Y z) = rdiv A z - rdiv B z +
      (rdiv X z * rdiv Y z -
        covTraceComp X Y z) := fun z ↦ by
    rw [ricci_eq_bochner hX hY z]
    ring
  simp_rw [hpt]
  rw [integral_add (f := fun z ↦ rdiv A z - rdiv B z) (hiA.sub hiB) hiR,
    integral_sub hiA hiB, integral_rdiv_eq_zero hμ hAC hK hAK,
    integral_rdiv_eq_zero hμ hBC hK hBK]
  ring

end Integral

end IntermediateCurvature
