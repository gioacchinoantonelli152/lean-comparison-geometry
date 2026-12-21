module

public import RicciGeometry.Soul.DistBdConcaveCore
public import RicciGeometry.Soul.ToponogovStrict
public import RicciGeometry.Soul.SectCompact

/-!
# Strict concavity of `d(·, bd C)` at equal endpoint values under `sec > 0`

The proof of `distBd_concave_core` with the strict hinge `toponogov_hinge_strict`: in the planar
core `concave_plane_main` the comparison side `c` is a free parameter, so one runs it with
`c' = |u₀ − u₁|` (the largest value allowed by the angle inequality); `c < c'` makes Stewart's
inequality strict.  The parallel case (`u₀, u₁` dependent, positively proportional by item 9) is
excluded by Stewart's inequality directly.

* `distBd_core_strict` -- if `ρ_C(x₀) = ρ_C(x₁)` for the endpoints of a nonconstant minimizing
  geodesic `c`, then `ρ_C(c(s)) > ρ_C(x₀)` for `s ∈ (0, 1)`.  Hypotheses as in
  `distBd_concave_core`, with `sec > 0` in place of `K ≥ 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem alg_dep_false {a b c d h s : ℝ} (hs0 : 0 < s) (hs1 : 0 < 1 - s) (hcpos : 0 < c)
    (hh0 : 0 ≤ h) (hd0 : 0 ≤ d) (hdh : d ≤ h) (hha : h ≤ a) (hhb : h ≤ b)
    (hc2 : c ^ 2 ≤ (a - b) ^ 2)
    (hstew : (1 - s) * a ^ 2 + s * b ^ 2 - s * (1 - s) * c ^ 2 ≤ d ^ 2) : False := by
  have hdm : ((1 - s) * a + s * b) ^ 2 ≤ d ^ 2 := by
    have e2 := mul_le_mul_of_nonneg_left hc2 (mul_pos hs0 hs1).le
    calc ((1 - s) * a + s * b) ^ 2
        = (1 - s) * a ^ 2 + s * b ^ 2 - s * (1 - s) * (a - b) ^ 2 := by ring
      _ ≤ (1 - s) * a ^ 2 + s * b ^ 2 - s * (1 - s) * c ^ 2 := sub_le_sub_left e2 _
      _ ≤ d ^ 2 := hstew
  by_cases hab : a = b
  · rw [hab, sub_self] at hc2
    have := pow_pos hcpos 2
    linarith
  · have hm : h < (1 - s) * a + s * b := by
      by_contra hcon
      push Not at hcon
      have n1 := mul_nonneg hs1.le (sub_nonneg.2 hha)
      have n2 := mul_nonneg hs0.le (sub_nonneg.2 hhb)
      have h1 : (1 - s) * (a - h) = 0 := by linarith
      have h2 : s * (b - h) = 0 := by linarith
      have h3 : a = h := by
        rcases mul_eq_zero.1 h1 with h | h
        · linarith
        · linarith
      have h4 : b = h := by
        rcases mul_eq_zero.1 h2 with h | h
        · linarith
        · linarith
      exact hab (h3.trans h4.symm)
    have hm2 : h ^ 2 < ((1 - s) * a + s * b) ^ 2 := pow_lt_pow_left₀ hm hh0 two_ne_zero
    have hd2 : d ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hd0 hdh 2
    linarith

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

theorem inner_lt_norm_mul_of_linIndep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (h : LinearIndependent ℝ ![x, y]) : @inner ℝ V _ x y < ‖x‖ * ‖y‖ := by
  refine lt_of_le_of_ne (real_inner_le_norm x y) fun heq ↦ ?_
  have h1 := (inner_eq_norm_mul_iff_real.1 heq)
  have h2 := (LinearIndependent.pair_iff.1 h) ‖y‖ (-‖x‖) (by rw [neg_smul, h1]; simp)
  have hy : y ≠ 0 := by simpa using h.ne_zero 1
  exact hy (norm_eq_zero.1 h2.1)

/-- **Strict version of `distBd_concave_core`** under `sec > 0`: if `ρ_C(x₀) = ρ_C(x₁)` for the
endpoints of a nonconstant minimizing geodesic, then `ρ_C(c(s)) > ρ_C(x₀)` for `s ∈ (0, 1)`. -/
theorem distBd_core_strict (hK : PosSectionalCurvature n M) {C : Set M}
    (hCc : IsCompact C) (hBcl : IsClosed (relBd (n := n) C)) (hBne : (relBd (n := n) C).Nonempty)
    (Ep : M → Submodule ℝ (𝔼 n))
    (hopen : ∀ p ∈ relBd (n := n) C,
      IsOpen {w : Ep p | expMap (E := 𝔼 n) p (w : 𝔼 n) ∈ relInt (n := n) C})
    (hcone : ∀ p ∈ relBd (n := n) C, ∀ (w : 𝔼 n) (t : ℝ), w ≠ 0 → 0 < t →
      expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C → w ∈ Ep p)
    (hinward : ∀ p ∈ relBd (n := n) C, ∃ e : 𝔼 n, ∀ w : 𝔼 n, w ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C) →
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e w)
    {x₀ : M} (v : TangentSpace 𝓘(ℝ, 𝔼 n) x₀) (hx₀ : x₀ ∈ relInt (n := n) C)
    (hx₁ : geodesic x₀ v 1 ∈ relInt (n := n) C)
    (hmin : edist x₀ (geodesic x₀ v 1) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v))
    (hv : v ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hρ : (Metric.infEDist x₀ (relBd (n := n) C)).toReal =
      (Metric.infEDist (geodesic x₀ v 1) (relBd (n := n) C)).toReal) :
    (Metric.infEDist x₀ (relBd (n := n) C)).toReal <
      (Metric.infEDist (geodesic x₀ v s) (relBd (n := n) C)).toReal := by
  have hK0 := nonneg_of_posSect hK
  by_contra hle
  push Not at hle
  have h0 := hs.1
  have h1 := hs.2
  set B := relBd (n := n) C with hB
  set N := relInt (n := n) C with hN
  set x₁ := geodesic x₀ v 1 with hx₁def
  set q := geodesic x₀ v s with hqdef
  have hBcpt : IsCompact B := hCc.of_isClosed_subset hBcl (relBd_subset C)
  obtain ⟨p, hpB, hpq⟩ := hBcpt.exists_infEDist_eq_edist hBne q
  have hHR : ∀ x : M, ∃ u : TangentSpace 𝓘(ℝ, 𝔼 n) p, expMap (E := 𝔼 n) p u = x ∧
      edist p x = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u) := fun x ↦ by
    obtain ⟨u, h1, h2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) p x
    exact ⟨u, h1, h2⟩
  obtain ⟨u₀, hu₀e, hu₀d⟩ := hHR x₀
  obtain ⟨u₁, hu₁e, hu₁d⟩ := hHR x₁
  have hpne : ∀ x, x ∈ N → p ≠ x := fun x hx h ↦ hpB.2 (h ▸ hx)
  have hune : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, 𝔼 n) p), x ∈ N → expMap (E := 𝔼 n) p u = x → u ≠ 0 := by
    rintro x u hx rfl rfl
    exact hpne _ hx (expMap_zero p).symm
  have hu₀0 := hune x₀ u₀ hx₀ hu₀e
  have hu₁0 := hune x₁ u₁ hx₁ hu₁e
  -- the distance from `x` to `bd C` is at most `‖u‖`
  have hρle : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, 𝔼 n) p), edist p x = ENNReal.ofReal
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u) →
      (Metric.infEDist x B).toReal ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u := by
    intro x u hu
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
    rw [← hu, edist_comm]
    exact Metric.infEDist_le_edist_of_mem hpB
  -- the closure condition
  have hcl : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, 𝔼 n) p), expMap (E := 𝔼 n) p u = x →
      edist p x = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u) →
      ∀ w ∈ closure {w : TangentSpace 𝓘(ℝ, 𝔼 n) p | expMap (E := 𝔼 n) p w ∈ N},
        w ∉ {w : TangentSpace 𝓘(ℝ, 𝔼 n) p | expMap (E := 𝔼 n) p w ∈ N} →
        (Metric.infEDist x B).toReal ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u - w) := by
    intro x u hux hu w hw hwG
    have hz : expMap (E := 𝔼 n) p w ∈ closure N :=
      map_mem_closure (continuous_expMap_fiber (E := 𝔼 n) p) hw (fun _ h ↦ h)
    have hzC : expMap (E := 𝔼 n) p w ∈ C :=
      closure_minimal (relInt_subset C) hCc.isClosed hz
    have hzB : expMap (E := 𝔼 n) p w ∈ B := ⟨hzC, hwG⟩
    have hh0 := toponogov_hinge hK0 p w u (hux ▸ hu)
    rw [hux, edist_comm] at hh0
    have hh : edist x (expMap (E := 𝔼 n) p w) ≤
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (w - u)) := hh0
    have h2 : (Metric.infEDist x B).toReal ≤ (edist x (expMap (E := 𝔼 n) p w)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)
        (Metric.infEDist_le_edist_of_mem hzB)
    have h3 := ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hh
    rw [norm_sub_rev] at h3
    exact h2.trans h3
  have hnorm0 : (edist p x₀).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ := by
    rw [hu₀d, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hnorm1 : (edist p x₁).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁ := by
    rw [hu₁d, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hcv : (edist x₀ x₁).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v := by
    rw [hmin, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hstew := toponogov_point_on_side hK0 p x₀ v (s := s) (Ioo_subset_Icc_self hs)
  rw [hnorm0, hnorm1] at hstew
  have hang := toponogov_angle_inner hK0 p u₀ u₁ (hu₀e ▸ hu₀d) (hu₁e ▸ hu₁d)
  rw [hu₀e, hu₁e, hcv] at hang
  have hone : ∀ (w : TangentSpace 𝓘(ℝ, 𝔼 n) p), expMap (E := 𝔼 n) p w ∈ N →
      expMap (E := 𝔼 n) p ((1 : ℝ) • (w : 𝔼 n) : 𝔼 n) ∈ N := fun w hw ↦
    (congrArg (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v ∈ N) (one_smul ℝ (w : 𝔼 n))).mpr hw
  have hρq : (Metric.infEDist q B).toReal = (edist p q).toReal := by rw [hpq, edist_comm]
  rw [hρq] at hle
  set a : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ with ha
  set b : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁ with hb
  set c : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v with hc
  set d : ℝ := (edist p q).toReal with hd
  set h : ℝ := (Metric.infEDist x₀ B).toReal with hh
  have hcpos : 0 < c := norm_pos_iff.2 hv
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hha : h ≤ a := hρle x₀ u₀ hu₀d
  have hhb : h ≤ b := hρ ▸ hρle x₁ u₁ hu₁d
  have hdh : d ≤ h := hle
  have hapos : 0 < a := norm_pos_iff.2 hu₀0
  have hbpos : 0 < b := norm_pos_iff.2 hu₁0
  have hs0 : 0 < s := h0
  have hs1 : 0 < 1 - s := by linarith
  by_cases hind : LinearIndependent ℝ ![u₀, u₁]
  · have hst := toponogov_hinge_strict hK p u₀ u₁ (hu₁e ▸ hu₁d) hind
    rw [hu₀e, hu₁e] at hst
    set c' : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u₀ - u₁) with hc'
    have hcc' : c < c' := by
      have := ENNReal.toReal_lt_of_lt_ofReal hst
      rwa [hcv] at this
    have hnsq : c' ^ 2 = a ^ 2 - 2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ u₁ + b ^ 2 :=
      norm_sub_sq_real u₀ u₁
    have hlt := inner_lt_norm_mul_of_linIndep (V := TangentSpace 𝓘(ℝ, 𝔼 n) p) hind
    have hcab : (a - b) ^ 2 < c' ^ 2 := by rw [hnsq]; nlinarith
    have hd'sq : (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ ((1 - s) • u₀ + s • u₁)) ^ 2 =
        (1 - s) * a ^ 2 + s * b ^ 2 - s * (1 - s) * c' ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hnsq,
        Real.norm_of_nonneg hs1.le, Real.norm_of_nonneg hs0.le]
      ring
    obtain ⟨e, he⟩ := hinward p hpB
    have hpos : ∀ w ∈ {w : TangentSpace 𝓘(ℝ, 𝔼 n) p | expMap (E := 𝔼 n) p w ∈ N}, w ≠ 0 →
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e w :=
      fun w hw hw0 ↦ he w hw0 ⟨1, one_pos, hone w hw⟩
    have hmain := concave_plane_main (W := TangentSpace 𝓘(ℝ, 𝔼 n) p) (Ep p)
      {w | expMap (E := 𝔼 n) p w ∈ N} e hpos (hopen p hpB)
      (hcone p hpB u₀ 1 hu₀0 one_pos (hone u₀ (by rw [hu₀e]; exact hx₀)))
      (hcone p hpB u₁ 1 hu₁0 one_pos (hone u₁ (by rw [hu₁e]; exact hx₁)))
      (show expMap (E := 𝔼 n) p u₀ ∈ N by rw [hu₀e]; exact hx₀)
      (show expMap (E := 𝔼 n) p u₁ ∈ N by rw [hu₁e]; exact hx₁) hu₀0 hu₁0 hs0 h1
      (norm_nonneg ((1 - s) • u₀ + s • u₁)) hcab (by rw [hnsq]; linarith)
      (by rw [hd'sq]) (hcl x₀ u₀ hu₀e hu₀d) (hcl x₁ u₁ hu₁e hu₁d)
    rw [← hρ] at hmain
    have hmain' : h ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ ((1 - s) • u₀ + s • u₁) := by
      have : (1 - s) * h + s * h = h := by ring
      linarith
    have h2 : h ^ 2 ≤ (1 - s) * a ^ 2 + s * b ^ 2 - s * (1 - s) * c' ^ 2 := by
      rw [← hd'sq]; exact pow_le_pow_left₀ hh0 hmain' 2
    have h3 : c ^ 2 < c' ^ 2 := by nlinarith
    nlinarith [mul_pos (mul_pos hs0 hs1) (sub_pos.2 h3), mul_nonneg hd0 (sub_nonneg.2 hdh)]
  · have hdep : ∃ l : ℝ, u₁ = l • u₀ := by
      by_contra hnc
      apply hind
      rw [LinearIndependent.pair_iff]
      intro s' t' hst
      by_cases ht : t' = 0
      · subst ht
        simp only [zero_smul, add_zero] at hst
        exact ⟨(smul_eq_zero.1 hst).resolve_right hu₀0, rfl⟩
      · exfalso
        apply hnc
        refine ⟨-(s' / t'), ?_⟩
        have h2 : t' • u₁ = -(s' • u₀) := eq_neg_of_add_eq_zero_right hst
        have h3 : u₁ = t'⁻¹ • (t' • u₁) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [h3, h2, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    obtain ⟨l, hl⟩ := hdep
    obtain ⟨e, he⟩ := hinward p hpB
    have he0 := he u₀ hu₀0 ⟨1, one_pos, hone u₀ (by rw [hu₀e]; exact hx₀)⟩
    have he1 := he u₁ hu₁0 ⟨1, one_pos, hone u₁ (by rw [hu₁e]; exact hx₁)⟩
    have hlpos : 0 < l := by
      have h5 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e u₁ =
          l * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e u₀ := by
        rw [hl]; exact @real_inner_smul_right (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ e u₀ l
      rw [h5] at he1
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonneg (neg_nonneg.2 hneg) he0.le]
    have hbl : b = l * a := by rw [hb, hl, norm_smul, Real.norm_of_nonneg hlpos.le]
    have hsub : u₀ - u₁ = (1 - l) • u₀ := by rw [hl, sub_smul, one_smul]
    have hc'eq : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u₀ - u₁) = |1 - l| * a := by
      rw [hsub, norm_smul, Real.norm_eq_abs]
    have hw := toponogov_hinge hK0 p u₀ u₁ (hu₁e ▸ hu₁d)
    rw [hu₀e, hu₁e] at hw
    have hcle : c ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u₀ - u₁) := by
      have := ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hw
      rwa [hcv] at this
    have hc2 : c ^ 2 ≤ (a - b) ^ 2 := by
      have h1 := pow_le_pow_left₀ hcpos.le (hc'eq ▸ hcle) 2
      rw [mul_pow, sq_abs] at h1
      rw [hbl]
      calc c ^ 2 ≤ (1 - l) ^ 2 * a ^ 2 := h1
        _ = (a - l * a) ^ 2 := by ring
    exact alg_dep_false hs0 hs1 hcpos hh0 hd0 hdh hha hhb hc2 hstew

end Manifold

end RicciGeometry
