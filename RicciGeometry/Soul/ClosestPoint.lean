module

public import RicciGeometry.Soul.ConeMap
public import IntermediateCurvature.Geometry.Gauss
public import IntermediateCurvature.Geometry.SegmentDomain

/-!
# First variation at a closest point

Lecture notes, Lemma 13.7, pp. 74-75 (item 2: the geodesic from `y` to a closest point of a
submanifold is orthogonal to it).

Let `φ : 𝔼 j → M` be smooth at `w₀`, `y ∈ M`, `v ∈ T_yM` with `exp_y v = φ(w₀)` minimizing
(`d(y, φ(w₀)) = ‖v‖`) and `D exp_y(v)` injective, and suppose `w₀` is a local minimum of
`w ↦ d(y, φ(w))`. Then the radial velocity `R = D exp_y(v)[v]` of the geodesic at `φ(w₀)` is
orthogonal to the range of `Dφ(w₀)` (`inner_dExp_radial_eq_zero_of_closest`); for `v ≠ 0` it is
therefore not tangent (`dExp_radial_not_mem_range_of_closest`), which is the transversality used by
the cone engine (`injective_coneDeriv_iff`).

No smoothness of `d(y, ·)²` is needed: a local inverse `V` of `exp_y` at `v` gives
`d(y, φ w) ≤ ‖V(φ w)‖`, with equality at `w₀`, so `w₀` is a local minimum of the smooth function
`w ↦ ‖V(φ w)‖²`; then Gauss' lemma.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- The inner product of `T_yM` as a continuous bilinear form on `𝔼 n`. -/
theorem exists_innerBilin (y : M) :
    ∃ B : (𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] ℝ, ∀ a b : 𝔼 n,
      B a b = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ a b := by
  let bl : (𝔼 n) →ₗ[ℝ] (𝔼 n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b : 𝔼 n ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ a b)
      (fun a b c ↦ @inner_add_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ a b c)
      (fun r a b ↦ @inner_smul_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ a b r)
      (fun a b c ↦ @inner_add_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ a b c)
      (fun r a b ↦ @inner_smul_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ a b r)
  refine ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((𝔼 n) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((𝔼 n) →L[ℝ] ℝ)).toLinearMap ∘ₗ bl),
    fun a b ↦ ?_⟩
  rfl

/-- **First variation at a closest point** (R4). If `v` is a minimizing vector at `y` with
`D exp_y(v)` injective, `exp_y v = φ(w₀)`, and `w₀` is a local minimum of `w ↦ d(y, φ w)`, then the
radial velocity `D exp_y(v)[v]` is orthogonal to the range of `Dφ(w₀)`. -/
theorem inner_dExp_radial_eq_zero_of_closest {j : ℕ} {y : M} {v : 𝔼 n}
    (hv : Injective (dExp y v)) {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w₀)
    (hφv : φ w₀ = expMap (E := 𝔼 n) y v)
    (hnorm : edist y (φ w₀) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v))
    (hmin : ∀ᶠ w in 𝓝 w₀, edist y (φ w₀) ≤ edist y (φ w)) (ξ : 𝔼 j) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) y v)) _ (dExp y v v)
      (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ ξ : 𝔼 n) = 0 := by
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse (E := 𝔼 n) hv
  rw [← hφv] at hVs hVv hVr
  have heq : ∀ᶠ w in 𝓝 w₀, expMap (E := 𝔼 n) y (V (φ w)) = φ w :=
    hφ.continuousAt.eventually hVr
  have hf : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w₀ :=
    ContMDiffAt.comp w₀ hVs hφ
  have hA : HasFDerivAt (fun w ↦ V (φ w)) (fderiv ℝ (fun w ↦ V (φ w)) w₀) w₀ :=
    ((contMDiffAt_iff_contDiffAt.1 hf).differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (fun w ↦ V (φ w)) w₀ with hAdef
  have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) y (V (φ w₀)))
  have hAm : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) (fun w ↦ V (φ w)) w₀ A :=
    hasMFDerivAt_iff_hasFDerivAt.2 hA
  have hcomp := HasMFDerivAt.comp w₀ hexp hAm
  have hcomp' : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ ((dExp y (V (φ w₀))).comp A) :=
    hcomp.congr_of_eventuallyEq (heq.mono fun w hw ↦ hw.symm)
  have hL : (dExp y v).comp A = mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ := by
    rw [← hVv]; exact hcomp'.mfderiv.symm
  obtain ⟨B, hB⟩ := exists_innerBilin (n := n) y
  have hg := B.hasFDerivAt_of_bilinear hA hA
  have hBn : ∀ a : 𝔼 n, B a a = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ a ^ 2 := fun a ↦ by
    rw [hB]; exact @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ a
  have hlm : IsLocalMin (fun w ↦ B (V (φ w)) (V (φ w))) w₀ := by
    filter_upwards [heq, hmin] with w hw hw2
    have h1 : edist y (φ w) ≤
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (V (φ w))) := by
      have := edist_expMap_le (E := 𝔼 n) y (V (φ w))
      rwa [hw] at this
    have h2 := hnorm ▸ hw2.trans h1
    have h3 := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h2
    show B (V (φ w₀)) (V (φ w₀)) ≤ B (V (φ w)) (V (φ w))
    rw [hBn, hBn, hVv]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h0 := hlm.hasFDerivAt_eq_zero hg
  have h1 := congrArg (fun T ↦ T ξ) h0
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    zero_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hVv] at h1
  have h2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v (A ξ) = 0 := by
    rw [← hB]
    have hc : B (A ξ) v = B v (A ξ) := by
      rw [hB, hB]; exact real_inner_comm _ _
    rw [hc] at h1
    linarith
  have hgauss := inner_dExp_gauss (mem_expDomain_of_completeSpace (E := 𝔼 n) y v) (A ξ)
  rw [← hL]
  exact hgauss.trans h2

/-- For `v ≠ 0` the radial velocity at a closest point is not tangent to the submanifold:
`D exp_y(v)[v] ∉ range Dφ(w₀)`. -/
theorem dExp_radial_not_mem_range_of_closest {j : ℕ} {y : M} {v : 𝔼 n}
    (hv : Injective (dExp y v)) (hv0 : v ≠ 0) {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w₀)
    (hφv : φ w₀ = expMap (E := 𝔼 n) y v)
    (hnorm : edist y (φ w₀) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v))
    (hmin : ∀ᶠ w in 𝓝 w₀, edist y (φ w₀) ≤ edist y (φ w)) :
    (dExp y v v : 𝔼 n) ∉
      Set.range (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 j) →L[ℝ] (𝔼 n)) := by
  rintro ⟨ξ, hξ⟩
  have h0 := inner_dExp_radial_eq_zero_of_closest hv hφ hφv hnorm hmin ξ
  have hξ' : (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ ξ : 𝔼 n) = dExp y v v := hξ
  rw [hξ'] at h0
  have hg := inner_dExp_gauss (mem_expDomain_of_completeSpace (E := 𝔼 n) y v) v
  have h1 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v v = 0 := hg.symm.trans h0
  exact hv0 (@inner_self_eq_zero ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ |>.1 h1)

end RicciGeometry
