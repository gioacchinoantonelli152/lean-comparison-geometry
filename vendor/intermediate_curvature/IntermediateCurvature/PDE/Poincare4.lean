module

public import IntermediateCurvature.PDE.Poincare3
public import IntermediateCurvature.PDE.Dirichlet6
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# The Dirichlet Poincaré inequality and the Dirichlet problem

* **`dirichletPoincare_of_closure_ne_univ`**: on a connected Riemannian manifold, every open `U`
  with compact closure `closure U ≠ M` satisfies a Poincaré inequality
  `∫ φ² ≤ C ∫ ‖∇φ‖²` for test functions on `U`.
  (`closure U = M` is excluded: then `M` is compact and constants violate it for `U = M`.)
* **`exists_harmonic_dirichlet`**: on a connected Riemannian manifold with Riemannian volume `μ`,
  for every such `U` and every smooth `h` there is `u`, smooth and harmonic on `U`, with
  `u - h ∈ H¹₀(U)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [BorelSpace M] in
theorem isOpen_poincareGood (U : Set M) : IsOpen (poincareGood (n := n) μ U) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨V, hV, hP⟩ ↦ ?_
  filter_upwards [eventually_mem_nhds_iff.2 hV] with y hy
  exact ⟨V, hy, hP⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [BorelSpace M] in
theorem mem_poincareGood_of_notMem_closure {U : Set M} {x : M} (hx : x ∉ closure U) :
    x ∈ poincareGood (n := n) μ U := by
  refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx, 0, le_rfl, fun φ hφ ↦ ?_⟩
  rw [zero_mul, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_]
  have : y ∉ tsupport φ := fun h ↦ hy (subset_closure (hφ.2.2 h))
  simp [image_eq_zero_of_notMem_tsupport this]

/-- **Dirichlet Poincaré inequality** on open sets with compact closure different from `M`. -/
theorem dirichletPoincare_of_closure_ne_univ [ConnectedSpace M]
    (hμ : IsRiemannianVolume n M μ) {U : Set M} (hUc : IsCompact (closure U))
    (hUM : closure U ≠ univ) : ∃ C : ℝ, 0 ≤ C ∧ DirichletPoincare (n := n) μ U C := by
  have hG : poincareGood (n := n) μ U = univ := by
    refine IsClopen.eq_univ ⟨isClosed_iff_clusterPt.2 fun x hx ↦ ?_, isOpen_poincareGood U⟩ ?_
    · exact mem_poincareGood_of_mem_closure hμ (mem_closure_iff_clusterPt.2 hx)
    · obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hUM
      exact ⟨x, mem_poincareGood_of_notMem_closure hx⟩
  have hgood : ∀ x : M, ∃ V ∈ 𝓝 x, HasLocPoincare (n := n) μ U V := fun x ↦
    (hG ▸ mem_univ x : x ∈ poincareGood (n := n) μ U)
  choose V hV C hC0 hC using hgood
  obtain ⟨t, -, hcov⟩ := hUc.elim_nhds_subcover (fun x ↦ interior (V x))
    fun x _ ↦ interior_mem_nhds.2 (hV x)
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x _ ↦ hC0 x, fun φ hφ ↦ ?_⟩
  have hφ2 := integrable_sq_of_isTestFnOn hμ hφ
  have hind : ∀ x, Integrable ((interior (V x)).indicator fun y ↦ φ y ^ 2) μ := fun x ↦
    hφ2.indicator isOpen_interior.measurableSet
  have hpt : ∀ y, φ y ^ 2 ≤ ∑ x ∈ t, (interior (V x)).indicator (fun y ↦ φ y ^ 2) y := by
    intro y
    by_cases hy : y ∈ closure U
    · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      calc φ y ^ 2 = (interior (V x)).indicator (fun y ↦ φ y ^ 2) y := by
            rw [indicator_of_mem hyx]
        _ ≤ ∑ x ∈ t, (interior (V x)).indicator (fun y ↦ φ y ^ 2) y :=
            Finset.single_le_sum (f := fun x ↦ (interior (V x)).indicator (fun y ↦ φ y ^ 2) y)
              (fun x _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hxt
    · have : y ∉ tsupport φ := fun h ↦ hy (subset_closure (hφ.2.2 h))
      rw [image_eq_zero_of_notMem_tsupport this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun x _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  calc ∫ y, φ y ^ 2 ∂μ ≤ ∫ y, ∑ x ∈ t, (interior (V x)).indicator (fun y ↦ φ y ^ 2) y ∂μ :=
        integral_mono hφ2 (integrable_finsetSum _ fun x _ ↦ hind x) hpt
    _ = ∑ x ∈ t, ∫ y in interior (V x), φ y ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun x _ ↦ hind x]
        exact Finset.sum_congr rfl fun x _ ↦ integral_indicator isOpen_interior.measurableSet
    _ ≤ ∑ x ∈ t, C x * ∫ y, ‖rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ := by
        refine Finset.sum_le_sum fun x _ ↦ le_trans ?_ (hC x φ hφ)
        exact setIntegral_mono_set hφ2.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun z hz ↦ interior_subset hz)
    _ = (∑ x ∈ t, C x) * ∫ y, ‖rgrad (E := 𝔼 n) φ y‖ ^ 2 ∂μ := (Finset.sum_mul _ _ _).symm

/-- **The Dirichlet problem for the Laplacian.** Let `M` be a connected Riemannian manifold with
Riemannian volume `μ`, `U ⊆ M` open with compact closure `closure U ≠ M`, and `h` smooth. Then
there is `u`, smooth on `U` with `Δu = 0` on `U`, such that `u - h ∈ H¹₀(U)`. -/
theorem exists_harmonic_dirichlet [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUM : closure U ≠ univ)
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) :
    ∃ u : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U ∧ (∀ x ∈ U, rlap (𝔼 n) u x = 0) ∧
      IsH10Limit (n := n) μ U (u - h) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨C, hC, hP⟩ := dirichletPoincare_of_closure_ne_univ hμ hUc hUM
  exact exists_dirichlet_solution hμ hU hUc hC hP hh

end IntermediateCurvature.PDE
