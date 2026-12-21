module

public import IntermediateCurvature.Geometry.BishopGromov
public import RicciGeometry.Comparison.DoublingManifold

/-!
# Theorem 14.1: polar volume comparison (lecture notes, p. 82; setting p. 81)

Let `M^n` be complete with `Ric ≥ (n-1)k`, `k ∈ ℝ`, `p ∈ M`, and write the Riemannian measure in
polar coordinates as `m = I_p(r,v) dr dμ_{𝕊^{n-1}}`. The ratio
`(0, c_p(v)) ∋ r ↦ I_p(r,v) / sn_k^{n-1}(r)` is non-increasing and tends to `1` as `r → 0⁺`.

Readings. `n = m + 1 ≥ 1`, `M` modelled on `𝔼 (m+1)`, `Ric ≥ m κ` is
`RicciGE (m + 1) M (m * κ)`. `I_p(r, v)` is `polarDensity p L θ r` for an orthonormal coordinate
`L : 𝔼 n ≃L 𝔼 n` of `(T_pM, g_p)` and `v = L θ`, `‖θ‖ = 1`; it is frame independent
(`= r^{n-1}` times the Jacobian of `exp_p` on `v^⊥`), and every unit `v` is of this form, so the
claim holds for every unit vector (the notes' exceptional null set `Z` of the frame is not needed).
`c_p(v)` is `cutTime p v ∈ [0, ∞]` and the interval `(0, c_p(v))` is
`{r | 0 < r ∧ ofReal r < cutTime p v}`. No connectedness is needed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology ENNReal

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

/-- **Theorem 14.1** (p. 82): `M^{m+1}` complete with `Ric ≥ m κ`, `p ∈ M`, `L` an orthonormal
coordinate of `T_pM` and `θ` a unit vector (so `v = L θ` is an arbitrary unit tangent vector). Then
`r ↦ I_p(r,v) / sn_κ(r)^m` is non-increasing on `(0, c_p(v))` and tends to `1` as `r → 0⁺`. -/
theorem polarDensity_div_sn_pow_antitoneOn_and_tendsto [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) :
    AntitoneOn (fun t ↦ polarDensity p L θ t / sn κ t ^ m)
        {t | 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)} ∧
      Tendsto (fun t ↦ polarDensity p L θ t / sn κ t ^ m) (𝓝[>] 0) (𝓝 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : ∀ t : ℝ, 0 < t → polarDensity p L θ t / sn κ t ^ 0 = 1 := fun t ht ↦ by
      rw [polarDensity_eq_one_of_dim_one' rfl hL hθ ht]; simp
    refine ⟨fun a ha b hb _ ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · simp only [h1 a ha.1, h1 b hb.1, le_refl]
    · filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm
  constructor
  · intro a ha b hb hab
    have hmem : ∀ {t : ℝ}, 0 < t → ENNReal.ofReal t < cutTime p (L θ) → t ≤ b →
        t ∈ Ioo 0 (truncCutTime p (L θ) (b + 1)) := fun {t} ht hc htb ↦
      ⟨ht, (lt_truncCutTime_iff ht).2 ⟨hc, by linarith⟩⟩
    exact (polarDensity_comparison hm hRic hL hθ (b + 1)).2.1 (hmem ha.1 ha.2 hab)
      (hmem hb.1 hb.2 le_rfl) hab
  · have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
    obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hu
    have hJ := tendsto_jacobiDensity_div_pow (E := 𝔼 (m + 1)) (p := p) (θ := L θ) (w := w) hw
    have hs : Tendsto (fun t ↦ sn κ t / t) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have hq := hJ.div (hs.pow m) (by simp)
    rw [one_pow, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [Pi.div_apply]
    rw [polarDensity_eq_jacobiDensity hL rfl hθ hw hwθ ht0, div_pow, div_div_eq_mul_div,
      div_mul_cancel₀ _ (pow_ne_zero m ht0.ne')]

end RicciGeometry
