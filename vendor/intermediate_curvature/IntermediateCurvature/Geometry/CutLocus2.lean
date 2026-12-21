module

public import IntermediateCurvature.Geometry.CutLocus
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.Geometry.JacobiRiccati

/-!
# No conjugate points before the cut time, I: one-variable lemmas and the touching inequality

* `hasDerivAt_eq_zero_and_nonneg_of_localMin`: second-order necessary condition at a local
  minimum (`h' = 0`, `h'' ≥ 0`);
* `pos_of_deriv_ge_neg_mul`: Grönwall-type persistence of positivity
  (`φ' ≥ -C φ`, `φ(a) > 0` ⇒ `φ(b) > 0`);
* `edist_expMap_ge_of_mem_segDom` (**touching inequality**): if `T θ ∈ segDom` (unit `θ`) and
  `t ≤ t₁ ≤ T`, then `d(exp_p(t(θ + u)), exp_p(t₁ θ)) ≥ t₁ - t ‖θ + u‖` for every `u`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

/-! ### One-variable calculus -/

/-- **Second-order necessary condition** at a local minimum. -/
theorem hasDerivAt_eq_zero_and_nonneg_of_localMin {h h' : ℝ → ℝ} {h'' : ℝ}
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h' s) s) (hd2 : HasDerivAt h' h'' 0)
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ), h 0 ≤ h s) : h' 0 = 0 ∧ 0 ≤ h'' := by
  have h0 : h' 0 = 0 := IsLocalMin.hasDerivAt_eq_zero hmin hd.self_of_nhds
  refine ⟨h0, not_lt.mp fun hneg ↦ ?_⟩
  have hsl := hd2.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hsl
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * h' s < 0 := hsl (Iio_mem_nhds hneg)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.mp (hd.and hmin)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  set s := min δ₁ δ₂ / 2 with hs
  have hspos : 0 < s := by positivity
  have hsδ : ∀ r ∈ Icc 0 s, dist r 0 < δ₁ ∧ dist r 0 < δ₂ := fun r hr ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    constructor <;> linarith [hr.2, min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  have hcont : ContinuousOn h (Icc 0 s) := fun r hr ↦
    ((hδ₁' (hsδ r hr).1).1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope h h' hspos hcont fun r hr ↦
    (hδ₁' (hsδ r (Ioo_subset_Icc_self hr)).1).1
  have hc1 : c⁻¹ * h' c < 0 := hδ₂' (hsδ c (Ioo_subset_Icc_self hc)).2 hc.1
  have hc2 : h' c < 0 := by
    have := (inv_pos.mpr hc.1)
    nlinarith [mul_pos this this]
  have hmin' : h 0 ≤ h s := (hδ₁' (hsδ s ⟨hspos.le, le_rfl⟩).1).2
  rw [hc', div_lt_iff₀ (by linarith)] at hc2
  linarith

/-- **Persistence of positivity** (Grönwall): if `φ' ≥ -C φ` on `(a, b)`, `φ` is continuous on
`[a, b]` and `φ(a) > 0`, then `φ(b) > 0`. -/
theorem pos_of_deriv_ge_neg_mul {φ φ' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hineq : ∀ t ∈ Ioo a b, -C * φ t ≤ φ' t) (ha : 0 < φ a) : 0 < φ b := by
  set ψ : ℝ → ℝ := fun t ↦ Real.exp (C * t) * φ t with hψ
  have hψc : ContinuousOn ψ (Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hc
  have hmono : MonotoneOn ψ (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hψc
      (f' := fun t ↦ Real.exp (C * t) * (C * φ t + φ' t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun t ↦ Real.exp (C * t)) (Real.exp (C * t) * C) t := by
        have := ((hasDerivAt_id t).const_mul C).exp
        simpa [mul_comm] using this
      have h2 := h1.mul (hd t ht)
      refine (h2.congr_deriv ?_).hasDerivWithinAt
      ring
    · rw [interior_Icc] at ht
      have := hineq t ht
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h1 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 : 0 < ψ a := mul_pos (Real.exp_pos _) ha
  have h3 : 0 < ψ b := h2.trans_le h1
  exact (pos_iff_pos_of_mul_pos h3).mp (Real.exp_pos _)

/-! ### The touching inequality -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- **Touching inequality**: points `exp_p(t(θ + u))` near the minimizing ray stay at distance
at least `t₁ - t ‖θ + u‖` from `exp_p(t₁ θ)`. -/
theorem edist_expMap_ge_of_mem_segDom [CompleteSpace M] {p : M} {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    {t t₁ : ℝ} (ht : 0 ≤ t) (ht₁ : t₁ ≤ T) (htt₁ : t ≤ t₁) (u : E) :
    ENNReal.ofReal (t₁ - t * @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + u)) ≤
      edist (expMap (E := E) p (t • (θ + u) : E)) (expMap (E := E) p (t₁ • θ : E)) := by
  have h1 : edist p (expMap (E := E) p (t₁ • θ : E)) = ENNReal.ofReal t₁ :=
    edist_expMap_smul_eq_of_mem_segDom hθ hT ⟨ht.trans htt₁, ht₁⟩
  have h2 : edist p (expMap (E := E) p (t • (θ + u) : E)) ≤
      ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + u)) := by
    have := edist_expMap_le p (t • (θ + u) : E)
    rwa [tnorm_smul, abs_of_nonneg ht] at this
  refine ofReal_sub_le_of_le_add (mul_nonneg ht (tnorm_nonneg p _)) h2 ?_
  rw [← h1]
  exact edist_triangle _ _ _

end IntermediateCurvature
