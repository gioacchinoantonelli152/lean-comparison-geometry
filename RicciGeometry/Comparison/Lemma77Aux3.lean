module

public import RicciGeometry.Comparison.HessianComparisonUpper

/-!
# Lemma 7.7(A), support: the Hessian comparison with a local curvature bound

`hessianComparison_ge` and `hessianComparison_le` (Theorem 9.1) require the sectional curvature
bound at *every* point of `U_p ∖ {p}`. Their proofs use it only at the points `exp_p(τ θ)`,
`0 < τ ≤ r(x)`, of the ray to the point `x` under consideration. Here the same proofs are run with
the bound assumed only on `{y ∈ U_p ∖ {p} | d(p, y) < R}` for the points `x` with `d(p, x) < R`.

* `edist_expMap_ray`: `d(p, exp_p(τ θ)) = τ` for `τ ≤ t₀`, `t₀ θ ∈ seg°(p)`;
* `hessianComparison_ge_local`, `hessianComparison_le_local`.
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- Along a ray in `seg°(p)`, `d(p, exp_p(τ θ)) = τ`. -/
theorem edist_expMap_ray [CompleteSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmem : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) {τ : ℝ} (hτ : τ ∈ Ioc 0 t₀) :
    edist p (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1))) = ENNReal.ofReal τ := by
  have hτmem : (τ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
    have h1 := smul_mem_segInt hmem (t := τ / t₀)
      ⟨div_nonneg hτ.1.le ht₀.le, (div_le_one ht₀).2 hτ.2⟩
    rwa [smul_smul, div_mul_cancel₀ τ ht₀.ne'] at h1
  have h2 : edist p (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1))) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (τ • θ : 𝔼 (m + 1))) :=
    segInt_subset_segDom hτmem
  rw [h2, tnorm_unit_smul p hθ hτ.1.le]

/-- **Theorem 9.1, direction `sect ≤ k`, with a local curvature bound.** -/
theorem hessianComparison_ge_local [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → edist p x < ENNReal.ofReal R → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X ≤ k)
    {x : M} (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) (hxR : edist p x < ENNReal.ofReal R)
    (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) ≤
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ := by
  obtain ⟨θ, t₀, hθ, ht₀, hmem, hxe, hed, hdist, hsmooth, hred⟩ := hessian_reduction hx hxp
  have hsn := sn_pos_of_edist_lt hed hxk
  refine ⟨hsmooth, fun z ↦ ?_⟩
  obtain ⟨b, hθb, hq, hn⟩ := hred z
  rw [hq, hn, hdist]
  have hinj := (localData_of_mem_segInt hθ ht₀ hmem).choose_spec.choose_spec.2.2.2.2.2
  refine jacobi_sturm_ge ht₀ hinj (fun τ hτ ↦ ?_) hsn
  obtain ⟨hU, hne, hgr, hperp⟩ := ray_data hθ ht₀ hmem hτ
  have hlt : edist p (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1))) < ENNReal.ofReal R := by
    rw [edist_expMap_ray hθ ht₀ hmem hτ]
    rw [hed] at hxR
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) hxR
  have hs := hsect _ hU hne hlt
  rw [hgr] at hs
  exact inner_curvVec_le_of_sect_le (hperp b hθb) hs

/-- **Theorem 9.1, direction `sect ≥ k`, with a local curvature bound.** -/
theorem hessianComparison_le_local [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → edist p x < ENNReal.ofReal R → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          k ≤ sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X)
    {x : M} (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) (hxR : edist p x < ENNReal.ofReal R)
    (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ ≤
          cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) := by
  obtain ⟨θ, t₀, hθ, ht₀, hmem, -, hed, hdist, hsmooth, hred⟩ := hessian_reduction hx hxp
  have hT : k ≤ 0 ∨ t₀ < π / √k := by
    rcases hxk with h | h
    · exact Or.inl h
    · rw [hed] at h
      exact Or.inr (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  refine ⟨hsmooth, fun z ↦ ?_⟩
  obtain ⟨b, hθb, hq, hn⟩ := hred z
  rw [hq, hn, hdist]
  have hinj := (localData_of_mem_segInt hθ ht₀ hmem).choose_spec.choose_spec.2.2.2.2.2
  refine jacobi_riccati_le hθ ht₀ hT hinj (fun τ hτ a ha ↦ ?_) hθb
  obtain ⟨hU, hne, hgr, hperp⟩ := ray_data hθ ht₀ hmem hτ
  have hlt : edist p (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1))) < ENNReal.ofReal R := by
    rw [edist_expMap_ray hθ ht₀ hmem hτ]
    rw [hed] at hxR
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) hxR
  have hs := hsect _ hU hne hlt
  rw [hgr] at hs
  exact inner_curvVec_ge_of_sect_ge (hperp a ha) hs

end RicciGeometry
