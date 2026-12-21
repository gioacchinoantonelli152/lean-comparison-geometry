module

public import IntermediateCurvature.Analysis.LaplacianComparisonRay

/-!
# Sharp mean-curvature comparison along rays, every `κ`

Inputs for the Laplacian comparison (lecture notes, Thm 7.5) with the sharp model bound
`(n − 1) sn_κ′ / sn_κ` and `κ : ℝ` arbitrary (the pinned `intermediate_curvature` proves only the
non-sharp bound `(n − 1)/t + √((n − 1)λ)` under `Ric ≥ −λ`, `λ ≥ 0`).

* `jacobiMeanCurv_le_sharp`: under `Ric(γ′, γ′) ≥ m κ` and `det G > 0` on `(0, T′)`, at every
  `T ∈ (0, T′)`: `sn_κ(T) > 0` and `u(T) ≤ m cs_κ(T) / sn_κ(T)` (`u = jacobiMeanCurv`);
* `polarDensity_ray_sharp`: along every ray of polar coordinates before the truncated cut time,
  `J′ = J H` with `H` continuous and `H(t) ≤ m cs_κ(t) / sn_κ(t)`, under `Ric ≥ m κ`.

The proofs are those of `jacobiMeanCurv_le` and `polarDensity_ray` of `intermediate_curvature`,
stopping before the `κ ≤ 0` model estimate `cs_le_sn_mul`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M]

/-- **Sharp mean-curvature bound at a nondegenerate point**, every `κ` (`m > 0`): under
`Ric(γ′, γ′) ≥ m κ` and `det G > 0` on `(0, T′)`, for `T ∈ (0, T′)`: `0 < sn_κ(T)` and
`jacobiMeanCurv p θ w T ≤ m cs_κ(T) / sn_κ(T)`. -/
theorem jacobiMeanCurv_le_sharp {m : ℕ} (hm : 0 < m) (hdim : Module.finrank ℝ E = m + 1)
    {p : M} {θ : E} {w : Fin m → E} (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) {κ T T' : ℝ}
    (hT : 0 < T) (hTT' : T < T')
    (hdom : ∀ t ∈ Ioo 0 T', t ∈ geodesicDomain p θ)
    (hdet : ∀ t ∈ Ioo 0 T', 0 < (jacobiGram (E := E) p θ w t).det)
    (hRic : ∀ t ∈ Ioo 0 T', (m : ℝ) * κ ≤
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t)) :
    0 < sn κ T ∧ jacobiMeanCurv (E := E) p θ w T ≤ m * cs κ T / sn κ T := by
  obtain ⟨hsn, hanti, -⟩ := jacobiDensity_comparison hm hdim hθ hw hwθ hdom hdet hRic
  have hTm : T ∈ Ioo 0 T' := ⟨hT, hTT'⟩
  have hJT : 0 < jacobiDensity (E := E) p θ w T := Real.sqrt_pos.mpr (hdet T hTm)
  have hsnT : 0 < sn κ T := hsn T hTm
  have hJd := hasDerivAt_jacobiDensity (hdom T hTm) (hdet T hTm)
  have hSd := (hasDerivAt_sn κ T).pow m
  have hg := hJd.div hSd (pow_pos hsnT m).ne'
  have hacc : AccPt T (𝓟 (Ioo 0 T')) := by
    rw [accPt_iff_frequently]
    have hne : ∃ᶠ y in 𝓝 T, y ≠ T := (frequently_nhdsWithin_iff.mp
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ ↦ trivial) :
        ∃ᶠ y in 𝓝[≠] T, True)).mono fun y hy ↦ hy.2
    exact hne.and_eventually (isOpen_Ioo.mem_nhds hTm)
  have hle := (hg.hasDerivWithinAt (s := Ioo 0 T')).nonpos_of_antitoneOn hacc hanti
  have hden : 0 < (sn κ T ^ m) ^ 2 := by positivity
  have key : ∀ a b : ℝ, 0 < b → a / b ≤ 0 → a ≤ 0 := fun a b hb h ↦ by
    have := mul_nonpos_of_nonpos_of_nonneg h hb.le
    rwa [div_mul_cancel₀ a hb.ne'] at this
  have hnum := key _ _ hden hle
  rw [Pi.pow_apply] at hnum
  have hpow : sn κ T ^ m = sn κ T ^ (m - 1) * sn κ T := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hpow] at hnum
  have hpos : 0 < jacobiDensity (E := E) p θ w T * sn κ T ^ (m - 1) :=
    mul_pos hJT (pow_pos hsnT _)
  have hkey : jacobiMeanCurv (E := E) p θ w T * sn κ T ≤ m * cs κ T := by nlinarith
  exact ⟨hsnT, (le_div_iff₀ hsnT).mpr hkey⟩

end General

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Ray

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M]

/-- **The polar density along a ray, sharp form**, every `κ`: before the truncated cut time,
`J′ = J H` with `H` continuous, `sn_κ > 0` and `H(t) ≤ m cs_κ(t) / sn_κ(t)` under `Ric ≥ m κ`. -/
theorem polarDensity_ray_sharp (hm : 0 < m) {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {p : M}
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) {θ : 𝔼 (m + 1)}
    (hθ : ‖θ‖ = 1) (R : ℝ) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Ioo 0 (truncCutTime p (L θ) R)) ∧
      ∀ t ∈ Ioo 0 (truncCutTime p (L θ) R),
        HasDerivAt (polarDensity p L θ) (polarDensity p L θ t * H t) t ∧
        0 < sn κ t ∧ H t ≤ m * cs κ t / sn κ t := by
  set c := truncCutTime p (L θ) R with hc
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have hu' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (L θ) = 1 := by
    rw [hL θ θ, real_inner_self_eq_norm_sq, hθ, one_pow]
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hu
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hdomU : ∀ t, t ∈ geodesicDomain p (L θ) := fun t ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  have hdet : ∀ t ∈ Ioo 0 c, 0 < (jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t).det := by
    intro t ht
    have h1 := ((lt_truncCutTime_iff (p := p) (θ := L θ) (R := R) ht.1).mp ht.2).1
    obtain ⟨s, hs, hsv⟩ := (smul_mem_segInt_iff (E := 𝔼 (m + 1)) (p := p) ht.1).mpr h1
    rw [smul_smul] at hsv
    exact det_jacobiGram_pos hdim hu hw hwθ hsv ⟨ht.1, lt_mul_left ht.1 hs⟩
  have hRic' : ∀ t ∈ Ioo 0 c, (m : ℝ) * κ ≤
      (curvTensor (expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)))).ricci
        (radialVel (E := 𝔼 (m + 1)) p (L θ) t) (radialVel (E := 𝔼 (m + 1)) p (L θ) t) := by
    intro t _
    set x := expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)) with hx
    obtain ⟨e⟩ := exists_orthonormalBasis_tangent (m := m) x
    have h1 := hRic x e (radialVel (E := 𝔼 (m + 1)) p (L θ) t)
    have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ (radialVel (E := 𝔼 (m + 1)) p (L θ) t) =
        1 := (norm_dExp_smul_self (hdomU t)).trans hu
    rw [h2, one_pow, mul_one, sum_inner_riemannCurvature_eq_ricci] at h1
    exact_mod_cast h1
  have hpe : ∀ s, 0 < s → polarDensity p L θ s = jacobiDensity (E := 𝔼 (m + 1)) p (L θ) w s :=
    fun s hs ↦ polarDensity_eq_jacobiDensity hL rfl hθ hw hwθ hs
  refine ⟨jacobiMeanCurv (E := 𝔼 (m + 1)) p (L θ) w, fun t ht ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (hasDerivAt_jacobiMeanCurv (hdomU t) (hdet t ht).ne').continuousAt.continuousWithinAt
  · have h1 := hasDerivAt_jacobiDensity (w := w) (hdomU t) (hdet t ht)
    rw [hpe t ht.1]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    exact hpe s hs
  · exact jacobiMeanCurv_le_sharp hm hdim hu' hw hwθ ht.1 ht.2 (fun s _ ↦ hdomU s) hdet hRic'

end Ray

end RicciGeometry
