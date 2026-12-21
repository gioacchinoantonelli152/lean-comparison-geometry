module

public import RicciGeometry.Soul.DistSqConcave

/-!
# Toponogov for `K ≥ 0`: point on a side (Stewart form)

Lecture notes, Lecture 13, p. 76 (∗), second inequality.

* `concaveOn_le_of_hasDerivAt_support` -- a concave function on `ℝ` that touches a function `g`
  differentiable at `0` from below lies below the tangent line of `g` (supergradient lemma);
* `toponogov_point_on_side` -- `d(p, c(s))² ≥ (1 − s) d(p, c(0))² + s d(p, c(1))² − s(1 − s) |c′|²`
  for every geodesic `c` (Rem 13.5 after rescaling).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- **Supergradient lemma.** If `φ` is concave on `ℝ`, `φ ≤ g` near `0`, `φ 0 = g 0` and `g` has
derivative `c` at `0`, then `φ s ≤ φ 0 + c s` for all `s`. -/
theorem concaveOn_le_of_hasDerivAt_support {φ g : ℝ → ℝ} {c ε : ℝ}
    (hφ : ConcaveOn ℝ univ φ) (hε : 0 < ε) (hg : HasDerivAt g c 0)
    (hle : ∀ s ∈ Ioo (-ε) ε, φ s ≤ g s) (h0 : φ 0 = g 0) (s : ℝ) :
    φ s ≤ φ 0 + c * s := by
  by_contra hcon
  push Not at hcon
  set D : ℝ := φ s - φ 0 - c * s with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [hD] at hDpos
  have hsabs : 0 < |s| := abs_pos.2 hs0
  set η : ℝ := D / (2 * |s|) with hη
  have hηpos : 0 < η := by rw [hη]; positivity
  have hlo := (hg.isLittleO.def hηpos)
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖g τ - g 0 - (τ - 0) • c‖ ≤ η * ‖τ - 0‖ ∧ τ ∈ Ioo (-ε) ε :=
    hlo.and (Ioo_mem_nhds (by linarith) hε)
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  set t : ℝ := min 1 (δ0 / (2 * |s|)) with ht
  have htpos : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * |s| ≤ δ0 / 2 := by
    have : t ≤ δ0 / (2 * |s|) := min_le_right _ _
    calc t * |s| ≤ δ0 / (2 * |s|) * |s| := by gcongr
      _ = δ0 / 2 := by field_simp
  have hτ : dist (t * s) 0 < δ0 := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos htpos]
    linarith
  obtain ⟨h1, h2⟩ := hδ hτ
  have hconc := hφ.2 (mem_univ (0 : ℝ)) (mem_univ s) (sub_nonneg.2 ht1) htpos.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconc
  have h3 := hle (t * s) h2
  have h4 : t * D ≤ g (t * s) - g 0 - (t * s) * c := by
    rw [hD]; nlinarith
  have h5 : g (t * s) - g 0 - (t * s) * c ≤ η * |t * s| := by
    have := (le_abs_self _).trans h1
    simpa [smul_eq_mul, Real.norm_eq_abs, mul_comm] using this
  have h6 : η * |t * s| = t * D / 2 := by
    rw [abs_mul, abs_of_pos htpos, hη]
    field_simp
  nlinarith [mul_pos htpos hDpos]

section Complete

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Toponogov, `K ≥ 0`, point on a side** (p. 76 (∗), second inequality; Stewart form). -/
theorem toponogov_point_on_side (hK : NonnegSectionalCurvature n M) (p x : M)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * (edist p x).toReal ^ 2 + s * (edist p (geodesic x v 1)).toReal ^ 2
        - s * (1 - s) * (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v) ^ 2 ≤
      (edist p (geodesic x v s)).toReal ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ t : ℝ, geodesic x (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x) t = x := by
      intro t
      have h := expMap_smul (E := 𝔼 n) (mem_geodesicDomain_of_complete (E := 𝔼 n) x
        (0 : 𝔼 n) t)
      have h2 : (t • (0 : 𝔼 n) : 𝔼 n) = 0 := smul_zero t
      exact h.symm.trans ((congrArg (expMap (E := 𝔼 n) x) h2).trans (expMap_zero x))
    rw [h0 1, h0 s]
    simp only [norm_zero]
    nlinarith [hs.1, hs.2, sq_nonneg (edist p x).toReal]
  set L : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with hL
  have hLpos : 0 < L := norm_pos_iff.2 hv
  set ν : 𝔼 n := L⁻¹ • v with hν
  have hνn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ ν = 1 := by
    have h := tnorm_smul (E := 𝔼 n) x L⁻¹ (v : 𝔼 n)
    rw [hν]
    refine h.trans ?_
    rw [abs_inv, abs_of_pos hLpos, ← hL, inv_mul_cancel₀ hLpos.ne']
  have hLν : (L • ν : 𝔼 n) = v := by
    rw [hν]
    exact (smul_smul L L⁻¹ (v : 𝔼 n)).trans
      ((congrArg (· • (v : 𝔼 n)) (mul_inv_cancel₀ hLpos.ne')).trans (one_smul ℝ _))
  have hgeo : ∀ t : ℝ, geodesic x v t = geodesic x ν (t * L) := by
    intro t
    have a := expMap_smul (E := 𝔼 n) (mem_geodesicDomain_of_complete (E := 𝔼 n) x v t)
    have b := expMap_smul (E := 𝔼 n) (mem_geodesicDomain_of_complete (E := 𝔼 n) x ν (t * L))
    have e : (t • (v : 𝔼 n) : 𝔼 n) = ((t * L) • ν : 𝔼 n) :=
      ((congrArg (t • ·) hLν.symm).trans (mul_smul t L ν).symm)
    exact a.symm.trans ((congrArg (expMap (E := 𝔼 n) x) e).trans b)
  have hc := (concaveOn_edist_sq_sub_sq hK p x hνn).2 (mem_univ (0 : ℝ)) (mem_univ L)
    (sub_nonneg.2 hs.2) hs.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hc
  have e0 : geodesic x ν 0 = x := geodesic_zero _ _
  rw [e0] at hc
  have e1 : geodesic x ν L = geodesic x v 1 := by rw [hgeo 1, one_mul]
  have e2 : geodesic x ν (s * L) = geodesic x v s := by rw [hgeo s]
  rw [e1, e2] at hc
  nlinarith [hc]

end Complete

end RicciGeometry
