module

public import IntermediateCurvature.Geometry.BishopGromov

/-!
# Bonnet–Myers

Lecture notes, Corollary 8.3 (p. 45), with the corrections ruled by the author on 2026-11-25
(`n ≥ 2`, `M` connected).

Setting: `M` modelled on `𝔼 (m + 1)` (`n = m + 1`), complete, connected, `Ric ≥ (n − 1) k`
written `RicciGE (m + 1) M (m * k)` (no factor `n − 1` in `RicciGE`), `k > 0`, `0 < m`.

* `tnorm_lt_of_mem_segInt`: a vector of the radial interior `segInt` of the segment domain at `p`
  has Riemannian norm `< π / √k` (the inclusion `U_p ⊂ B_{T_k}(p)` of Thm 7.5, at the level of
  tangent vectors);
* `tnorm_le_of_mem_segDom`: a vector of the segment domain has norm `≤ π / √k`;
* `bonnetMyers` (**Corollary 8.3**): `diam M ≤ π / √k`.

The proof uses only the `κ`-generic polar-density comparison `polarDensity_comparison` of
`intermediate_curvature`: along every ray, `sn_k > 0` strictly before the cut time, while
`sn_k (π / √k) = 0`. Hopf–Rinow enters through `exists_mem_segDom_expMap_eq`.
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real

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

/-- A unit vector `u` with `t u` in the radial interior of the segment domain has `t < π / √k`
under `Ric ≥ m k`, `k > 0`. -/
lemma lt_pi_div_sqrt_of_smul_mem_segInt [CompleteSpace M] (hm : 0 < m) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE (m + 1) M (m * k)) {p : M} {u : 𝔼 (m + 1)}
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u = 1) {t : ℝ} (ht : 0 < t)
    (htu : (t • u : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) : t < π / √k := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  set θ : 𝔼 (m + 1) := L.symm u with hθdef
  have hLθ : L θ = u := L.apply_symm_apply u
  have hθ : ‖θ‖ = 1 := by rw [← hL.tnorm θ, hLθ, hu]
  have hcut : ENNReal.ofReal t < cutTime p (L θ) := by
    rw [hLθ]; exact (smul_mem_segInt_iff ht).mp htu
  have htr : t < truncCutTime p (L θ) (t + 1) :=
    (lt_truncCutTime_iff ht).mpr ⟨hcut, by linarith⟩
  have hsn := (polarDensity_comparison hm hRic hL hθ (t + 1)).1
  by_contra hle
  rw [not_lt] at hle
  have hpos : 0 < π / √k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have := hsn (π / √k) ⟨hpos, hle.trans_lt htr⟩
  rw [sn_pi_div_sqrt hk] at this
  exact lt_irrefl _ this

/-- **`U_p ⊂ B_{T_k}(p)` at the level of tangent vectors.** Under `Ric ≥ m k`, `k > 0`, every vector
of the radial interior `segInt` of the segment domain at `p` has Riemannian norm `< π / √k`. -/
theorem tnorm_lt_of_mem_segInt [CompleteSpace M] (hm : 0 < m) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE (m + 1) M (m * k)) {p : M} {v : 𝔼 (m + 1)}
    (hv : v ∈ segInt (𝔼 (m + 1)) p) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v < π / √k := by
  have hpos : 0 < π / √k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  by_cases hv0 : v = 0
  · rw [hv0, (tnorm_eq_zero p).mpr rfl]; exact hpos
  set c := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v with hc
  have hcpos : 0 < c :=
    lt_of_le_of_ne (tnorm_nonneg p v) (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  set u : 𝔼 (m + 1) := c⁻¹ • v with hudef
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u = 1 := by
    rw [hudef, tnorm_smul, abs_of_pos (inv_pos.mpr hcpos), ← hc, inv_mul_cancel₀ hcpos.ne']
  have hcu : (c • u : 𝔼 (m + 1)) = v := by
    rw [hudef, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  exact lt_pi_div_sqrt_of_smul_mem_segInt hm hk hRic hu hcpos (by rw [hcu]; exact hv)

/-- Under `Ric ≥ m k`, `k > 0`, every vector of the segment domain at `p` has Riemannian norm
`≤ π / √k`. -/
theorem tnorm_le_of_mem_segDom [CompleteSpace M] (hm : 0 < m) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE (m + 1) M (m * k)) {p : M} {v : 𝔼 (m + 1)}
    (hv : v ∈ segDom (𝔼 (m + 1)) p) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v ≤ π / √k := by
  set c := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v with hc
  have hc0 : 0 ≤ c := tnorm_nonneg p v
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  rcases lt_or_ge a 0 with ha0 | ha0
  · exact ha0.le.trans (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).le
  have hcpos : 0 < c := ha0.trans_lt ha
  set t : ℝ := a / c with htdef
  have ht0 : 0 ≤ t := div_nonneg ha0 hc0
  have ht1 : t < 1 := (div_lt_one hcpos).mpr ha
  have hseg : (t • v : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
    rcases eq_or_lt_of_le ht0 with h0 | htpos
    · rw [← h0, zero_smul]; exact zero_mem_segInt p
    refine ⟨t⁻¹, one_lt_inv_iff₀.mpr ⟨htpos, ht1⟩, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]; exact hv
  have h := tnorm_lt_of_mem_segInt hm hk hRic hseg
  rw [tnorm_smul, abs_of_nonneg ht0, ← hc, htdef, div_mul_cancel₀ _ hcpos.ne'] at h
  exact h.le

/-- **Corollary 8.3 (Bonnet–Myers)**, corrected as ruled on 2026-11-25 (`n ≥ 2`, `M` connected).
Let `(Mⁿ, g)`, `n = m + 1 ≥ 2`, be a complete connected Riemannian manifold with
`Ric ≥ (n − 1) k` for some `k > 0`. Then `diam(M) ≤ π / √k`. -/
theorem bonnetMyers [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE (m + 1) M (m * k)) :
    Metric.ediam (univ : Set M) ≤ ENNReal.ofReal (π / √k) := by
  refine Metric.ediam_le fun p _ q _ ↦ ?_
  obtain ⟨v, hv, hvq⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) p q
  have hd : edist p q = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v) := by
    rw [← hvq]; exact hv
  rw [hd]
  exact ENNReal.ofReal_le_ofReal (tnorm_le_of_mem_segDom hm hk hRic hv)

end RicciGeometry
