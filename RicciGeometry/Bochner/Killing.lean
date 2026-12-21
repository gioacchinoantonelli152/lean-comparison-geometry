module

public import IntermediateCurvature.Analysis.Bochner
public import IntermediateCurvature.Analysis.Hessian
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann
public import IntermediateCurvature.PDE.Dirichlet2
public import RicciGeometry.Volume

/-!
# Killing fields on closed manifolds with `Ric ≤ 0` (lecture notes, pp. 25-26)

* `IsKillingField X`: the covariant derivative `∇X` is skew, `⟨∇_a X, b⟩ + ⟨a, ∇_b X⟩ = 0`
  (the Killing equation `∇_i X_j + ∇_j X_i = 0`);
* `IsParallelField X`: `∇X = 0`;
* `killing_parallel_of_ricci_nonpos`: on a closed connected manifold, a smooth Killing field with
  `Ric ≤ 0` is parallel (integrated Bochner identity of `intermediate_curvature`);
* `killing_eq_zero_of_ricci_neg`: with `Ric < 0` it vanishes.

The sentence on finiteness of `Iso(M, g)` (Myers-Steenrod) is not formalized.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Killing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- **Killing field** (pp. 25-26): the covariant derivative `∇X` is skew,
`⟨∇_a X, b⟩ + ⟨a, ∇_b X⟩ = 0` (the Killing equation `∇_i X_j + ∇_j X_i = 0`). -/
def IsKillingField (X : Π x : M, TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (x : M) (a b : TangentSpace 𝓘(ℝ, E) x), ⟪cov X x a, b⟫ + ⟪a, cov X x b⟫ = 0

/-- **Parallel field**: `∇X = 0`. -/
def IsParallelField (X : Π x : M, TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ x : M, cov X x = 0

end Killing

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A skew endomorphism has trace zero. -/
theorem trace_eq_zero_of_skew (A : V →L[ℝ] V) (h : ∀ a b : V, ⟪A a, b⟫ + ⟪a, A b⟫ = 0) :
    LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) = 0 := by
  rw [trace_eq_sum_inner' A (stdOrthonormalBasis ℝ V)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have := h (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i)
  rw [real_inner_comm] at this
  linarith

/-- For a skew endomorphism, `tr (A ∘ A) = -|A|²_HS`. -/
theorem trace_comp_self_of_skew (A : V →L[ℝ] V) (h : ∀ a b : V, ⟪A a, b⟫ + ⟪a, A b⟫ = 0) :
    LinearMap.trace ℝ V ((A ∘L A : V →L[ℝ] V) : V →ₗ[ℝ] V) = -hsNormSq A := by
  rw [trace_eq_sum_inner' (A ∘L A) (stdOrthonormalBasis ℝ V),
    hsNormSq_eq_sum A (stdOrthonormalBasis ℝ V), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := h (A (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i)
  rw [real_inner_comm (A (stdOrthonormalBasis ℝ V i))] at this
  simp only [ContinuousLinearMap.comp_apply]
  rw [← real_inner_self_eq_norm_sq]
  rw [real_inner_comm] at this
  linarith

/-- An endomorphism with `|A|²_HS = 0` vanishes. -/
theorem eq_zero_of_hsNormSq_eq_zero (A : V →L[ℝ] V) (h : hsNormSq A = 0) : A = 0 := by
  rw [hsNormSq_eq_sum A (stdOrthonormalBasis ℝ V)] at h
  have h0 : ∀ i, A (stdOrthonormalBasis ℝ V i) = 0 := fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).1 h i (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  refine ContinuousLinearMap.coe_injective ((stdOrthonormalBasis ℝ V).toBasis.ext fun i ↦ ?_)
  simpa using h0 i

end Algebra

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The pointwise Ricci form is nonpositive under the (printed) frame hypothesis. -/
theorem ricci_nonpos_of_frame
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫ ≤ 0)
    (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) : (curvTensor (E := 𝔼 n) x).ricci v v ≤ 0 := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
  set e := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)).reindex (finCongr hdim)
  rw [← sum_inner_riemannCurvature_eq_ricci x e v]
  exact hRic x e v

/-- **Killing fields, `Ric ≤ 0` (pp. 25-26).** On a closed connected Riemannian manifold, a
smooth Killing field with `Ric ≤ 0` is parallel. -/
theorem killing_parallel_of_ricci_nonpos [CompactSpace M] [ConnectedSpace M]
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff ∞ (T% X)) (hK : IsKillingField X)
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫ ≤ 0) :
    IsParallelField X := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hX2 : CMDiff 2 (T% X) := hX.of_le (by simp)
  have hrd : ∀ z, rdiv X z = 0 := fun z ↦ trace_eq_zero_of_skew _ (hK z)
  have hct : ∀ z, covTraceComp X X z = -hsNormSq (CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, 𝔼 n) M X z) := fun z ↦ trace_comp_self_of_skew _ (hK z)
  set h : M → ℝ := fun z ↦ hsNormSq (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M X z)
    with hh
  have hh0 : ∀ z, 0 ≤ h z := fun z ↦ hsNormSq_nonneg _
  have hhc : Continuous h := by
    have : h = fun z ↦ -covTraceComp X X z := funext fun z ↦ by simp [hct z, hh]
    rw [this]; exact (continuous_trace_cov_comp hX2 hX2).neg
  have hint := integral_ricci hμ hX2 hX2 (isCompact_univ (X := M))
    (fun z hz ↦ absurd (mem_univ z) hz)
  have hcomp : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hc ↦
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hR : ∫ z, (curvTensor z).ricci (X z) (X z) ∂μ ≤ 0 :=
    integral_nonpos fun z ↦ ricci_nonpos_of_frame hRic z (X z)
  have e : (fun z ↦ rdiv X z * rdiv X z - covTraceComp X X z) = h := funext fun z ↦ by
    simp [hrd z, hct z, hh]
  rw [e] at hint
  have hI : ∫ z, h z ∂μ = 0 := le_antisymm (hint ▸ hR) (integral_nonneg hh0)
  have hz := (integral_eq_zero_iff_of_nonneg hh0 (hcomp h hhc)).1 hI
  have hz' := (Continuous.ae_eq_iff_eq μ hhc continuous_zero).1 hz
  exact fun z ↦ eq_zero_of_hsNormSq_eq_zero _ (by simpa [hh] using congrFun hz' z)

/-- **Killing fields, `Ric < 0` (pp. 25-26).** On a closed connected Riemannian manifold, a smooth
Killing field with `Ric < 0` vanishes. -/
theorem killing_eq_zero_of_ricci_neg [CompactSpace M] [ConnectedSpace M]
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff ∞ (T% X)) (hK : IsKillingField X)
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 → ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫ < 0) :
    ∀ x, X x = 0 := by
  have hpar : IsParallelField X := by
    refine killing_parallel_of_ricci_nonpos hX hK fun x e v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hRic x e v hv).le
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hX2 : CMDiff 2 (T% X) := hX.of_le (by simp)
  intro p
  by_contra hp
  have hb := ricci_eq_bochner hX2 hX2 p
  have hrd : ∀ z, rdiv X z = 0 := fun z ↦ by simp [rdiv, hpar z]
  have hcz : ∀ z, covTraceComp X X z = 0 := fun z ↦ by simp [covTraceComp, hpar z]
  have h1 : (fun y ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M X y (X y)) =
      (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) := funext fun y ↦ by simp [hpar y]
  have h2 : (rdiv X • X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) =
      (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) := funext fun y ↦ by simp [hrd y]
  have hr0 : rdiv (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) p = 0 := by
    simp only [rdiv]
    rw [CovariantDerivative.zero]
    simp
  rw [h1, h2, hr0, hrd p, hcz p] at hb
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) = n := finrank_euclideanSpace_fin
  set e := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p)).reindex (finCongr hdim)
  have hneg := hRic p e (X p) hp
  rw [sum_inner_riemannCurvature_eq_ricci p e (X p)] at hneg
  linarith

end RicciGeometry
