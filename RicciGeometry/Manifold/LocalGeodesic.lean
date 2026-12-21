module

public import IntermediateCurvature.Geometry.SegmentDomain

/-!
# Local geodesic layer: extension in a compact set and `_of_dom` distance estimates

For Theorems 10.4, 11.1-11.3, this layer replaces
the completeness hypothesis `[CompleteSpace M]` of the Intermediate Curvature (IC) library by
explicit domain hypotheses `T ∈ geodesicDomain p θ`.

* `mem_geodesicDomain_of_isCompact`, `neg_mem_geodesicDomain_of_isCompact`: a geodesic whose
  forward (resp. backward) trace stays in a compact set is defined at the endpoint of the time
  interval (localization of IC `nonneg_mem_geodesicDomain`);
* `edist_expMap_smul_le_of_dom`, `edist_expMap_le_of_dom`, `edist_expMap_le_ofReal_of_dom`,
  `edist_expMap_toReal_le_of_dom`: `d(p, exp_p v) ≤ ‖v‖` and the radial-segment estimate;
* `edist_expMap_smul_of_mem_segDom_of_dom`, `edist_expMap_smul_eq_of_mem_segDom_of_dom`,
  `smul_mem_segDom_of_dom`: minimizing rays and star-shapedness of `segDom`;
* `continuousOn_expMap_fiber`: `exp_p` is continuous on the open fibre domain.

The statements are the IC statements with `[CompleteSpace M]` replaced by the stated domain
hypotheses only.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-! ### Geodesic extension in a compact set -/

/-- **Forward extension in a compact set.** If the maximal geodesic `γ_{p,v}` is defined on
`[0, b)` and stays in a compact set `K` there, then `b ∈ geodesicDomain p v`.

Localizes the Cauchy-limit argument of IC `nonneg_mem_geodesicDomain`
(`IntermediateCurvature/Geometry/HopfRinowRiemannianComplete.lean:245`): completeness of `M` is
replaced by compactness of `K` (the limit of the Cauchy sequence `γ(b - ρₙ)` is taken in `K`). -/
theorem mem_geodesicDomain_of_isCompact (p : M) (v : E) {b : ℝ} (hb : 0 < b)
    (hdom : ∀ t : ℝ, 0 ≤ t → t < b → t ∈ geodesicDomain p v)
    {K : Set M} (hK : IsCompact K)
    (hKmem : ∀ t : ℝ, 0 ≤ t → t < b → geodesic p v t ∈ K) : b ∈ geodesicDomain p v := by
  by_contra hbn
  have hbelow := hdom
  have hcontra : ∀ t', b < t' → t' ∈ geodesicDomain p v → False := by
    intro t' hbt ht'
    exact hbn ((ordConnected_geodesicDomain p v).out (zero_mem_geodesicDomain p v) ht'
      ⟨hb.le, hbt.le⟩)
  set c := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hc
  have hc0 : 0 ≤ c := @norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ v
  set γ : ℝ → M := fun t ↦ expMap (E := E) p (t • v : E) with hγ
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → t < b →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (c * (t - s)) := by
    intro s t hs hst htb
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact riemannianEDist_expMap_smul_le hst (hbelow s hs (hst.trans_lt htb))
      (hbelow t (hs.trans hst) htb)
  set ρ : ℕ → ℝ := fun n ↦ b / 2 * (1 / ((n : ℝ) + 1)) with hρ
  have hρpos : ∀ n, 0 < ρ n := fun n ↦ by positivity
  have hρle : ∀ n, ρ n ≤ b / 2 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc ρ n = b / 2 * (1 / ((n : ℝ) + 1)) := rfl
      _ ≤ b / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = b / 2 := mul_one _
  have hρanti : ∀ m n, m ≤ n → ρ n ≤ ρ m := fun m n hmn ↦ by
    have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    simp only [hρ]
    gcongr
  have hρt : Tendsto ρ atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b / 2)
    rwa [mul_zero] at this
  set τ : ℕ → ℝ := fun n ↦ b - ρ n with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n ↦ by simp only [hτ]; linarith [hρle n]
  have hτb : ∀ n, τ n < b := fun n ↦ by simp only [hτ]; linarith [hρpos n]
  have hcauchy : CauchySeq fun n ↦ γ (τ n) := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun N ↦ ENNReal.ofReal (c * ρ N), fun n m N hn hm ↦ ?_, ?_⟩
    · rcases le_total (τ n) (τ m) with h | h
      · refine (hlip _ _ (hτ0 n) h (hτb m)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left ?_ hc0
        simp only [hτ]
        linarith [hρanti N n hn, hρpos m]
      · rw [edist_comm]
        refine (hlip _ _ (hτ0 m) h (hτb n)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left ?_ hc0
        simp only [hτ]
        linarith [hρanti N m hm, hρpos n]
    · have h1 := hρt.const_mul c
      rw [mul_zero] at h1
      have h2 := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at h2
  have hγK : ∀ n, γ (τ n) ∈ K := fun n ↦ by
    have h := hKmem _ (hτ0 n) (hτb n)
    rw [← expMap_smul (hbelow _ (hτ0 n) (hτb n))] at h
    exact h
  obtain ⟨x, -, hx⟩ := cauchySeq_tendsto_of_isComplete hK.isComplete hγK hcauchy
  obtain ⟨U, hU, δ, hδ, hUδ⟩ := exists_forall_mem_expDomain (E := E) x
  set κ := δ / (2 * (c + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  have hκc : κ * c < δ := by
    rw [hκ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n, hnU, hnρ⟩ := ((hx.eventually hU).and (hρt.eventually (gt_mem_nhds hκpos))).exists
  have ht₁ : τ n ∈ geodesicDomain p v := hbelow _ (hτ0 n) (hτb n)
  have hy : geodesic p v (τ n) ∈ U := by
    rw [← expMap_smul ht₁]
    exact hnU
  have hmem := hUδ _ hy (κ • curveVel E (geodesic p v) (τ n)) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκpos, norm_curveVel_geodesic ht₁]
    exact hκc)
  have h1 : κ ∈ geodesicDomain (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) (τ n)).1
      (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) (τ n)).2 :=
    smul_mem_expDomain_iff.mp hmem
  have h2 := (mem_geodesicDomain_geodesicFlow_iff
    (q := (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M)) ht₁).mp h1
  refine hcontra (τ n + κ) ?_ h2
  simp only [hτ]
  linarith

/-- **Backward extension in a compact set.** If `γ_{p,v}` is defined on `(-b, 0]` and stays in a
compact set `K` there, then `-b ∈ geodesicDomain p v`.

Obtained from `mem_geodesicDomain_of_isCompact` for `(-1) • v` through
`mem_geodesicDomain_smul_iff (-1)` and `geodesic_smul`, as in IC `geodesicDomain_eq_univ`
(`IntermediateCurvature/Geometry/HopfRinowRiemannianComplete.lean:337`). -/
theorem neg_mem_geodesicDomain_of_isCompact (p : M) (v : E) {b : ℝ} (hb : 0 < b)
    (hdom : ∀ t : ℝ, -b < t → t ≤ 0 → t ∈ geodesicDomain p v)
    {K : Set M} (hK : IsCompact K)
    (hKmem : ∀ t : ℝ, -b < t → t ≤ 0 → geodesic p v t ∈ K) : -b ∈ geodesicDomain p v := by
  have h := mem_geodesicDomain_of_isCompact (E := E) p ((-1 : ℝ) • v) hb
    (fun t ht0 htb ↦ (mem_geodesicDomain_smul_iff (p := p) (v := v) (-1) t).mpr
      (hdom _ (by linarith) (by linarith)))
    hK (fun t ht0 htb ↦ by
      have e : geodesic p ((-1 : ℝ) • v) t = geodesic p v (-1 * t) :=
        geodesic_smul (hdom _ (by linarith) (by linarith))
      rw [e]
      exact hKmem _ (by linarith) (by linarith))
  have h2 := (mem_geodesicDomain_smul_iff (p := p) (v := v) (-1) b).mp h
  rwa [neg_one_mul] at h2

/-! ### Distance estimates with domain hypotheses -/

/-- **Radial segments** (`_of_dom`): `d(exp_p(a v), exp_p(b v)) ≤ ‖v‖ (b - a)` for `a ≤ b` in the
domain of `γ_{p,v}`. Localizes IC `edist_expMap_smul_le`
(`IntermediateCurvature/Geometry/SegmentDomain.lean:115`): `[CompleteSpace M]` is replaced by
`a, b ∈ geodesicDomain p v`. -/
theorem edist_expMap_smul_le_of_dom (p : M) (v : E) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ geodesicDomain p v) (hb : b ∈ geodesicDomain p v) :
    edist (expMap (E := E) p (a • v : E)) (expMap (E := E) p (b • v : E)) ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v * (b - a)) := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  exact riemannianEDist_expMap_smul_le hab ha hb

/-- `d(p, exp_p v) ≤ ‖v‖` (`_of_dom`). Localizes IC `edist_expMap_le`
(`IntermediateCurvature/Geometry/SegmentDomain.lean:122`): `[CompleteSpace M]` is replaced by
`1 ∈ geodesicDomain p v` (equivalently `exp_p v` is defined). -/
theorem edist_expMap_le_of_dom (p : M) (v : E) (hv : (1 : ℝ) ∈ geodesicDomain p v) :
    edist p (expMap (E := E) p v) ≤ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
  have h := edist_expMap_smul_le_of_dom p v zero_le_one (zero_mem_geodesicDomain p v) hv
  rw [expMap_zero_smul, sub_zero, mul_one] at h
  have h1 : ((1 : ℝ) • v : E) = v := one_smul ℝ v
  rwa [h1] at h

/-- `d(q, exp_q v) ≤ ‖v‖_q` (`_of_dom`). Localizes IC `edist_expMap_le_ofReal`
(`IntermediateCurvature/Analysis/LaplacianComparison.lean:89`): `[CompleteSpace M]` is replaced by
`1 ∈ geodesicDomain q v`. -/
theorem edist_expMap_le_ofReal_of_dom (q : M) (v : E) (hv : (1 : ℝ) ∈ geodesicDomain q v) :
    edist q (expMap (E := E) q v) ≤ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) q) _ v) := by
  have h := riemannianEDist_expMap_le (E := E) (p := q) (v := v) hv
  rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) q (expMap (E := E) q v)] at h

/-- `d(q, exp_q v) ≤ ‖v‖_q`, in `ℝ` (`_of_dom`). Localizes IC `edist_expMap_toReal_le`
(`IntermediateCurvature/Geometry/ExpLocalInverse.lean:93`): `[CompleteSpace M]` is replaced by
`1 ∈ geodesicDomain q v`. -/
theorem edist_expMap_toReal_le_of_dom (q : M) (v : E) (hv : (1 : ℝ) ∈ geodesicDomain q v) :
    (edist q (expMap (E := E) q v)).toReal ≤ @norm (TangentSpace 𝓘(ℝ, E) q) _ v :=
  ENNReal.toReal_le_of_le_ofReal (tnorm_nonneg q v) (edist_expMap_le_ofReal_of_dom q v hv)

/-! ### The segment domain with domain hypotheses -/

variable {p : M}

/-- **Minimizing rays** (`_of_dom`). Localizes IC `edist_expMap_smul_of_mem_segDom`
(`IntermediateCurvature/Geometry/SegmentDomain.lean:147`): `[CompleteSpace M]` is replaced by
`T ∈ geodesicDomain p θ`. -/
theorem edist_expMap_smul_of_mem_segDom_of_dom {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    (hdom : T ∈ geodesicDomain p θ)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    edist (expMap (E := E) p (a • θ : E)) (expMap (E := E) p (b • θ : E)) =
      ENNReal.ofReal |a - b| := by
  have hD : ∀ s ∈ Icc (0 : ℝ) T, s ∈ geodesicDomain p θ := fun s hs ↦
    (ordConnected_geodesicDomain p θ).out (zero_mem_geodesicDomain p θ) hdom hs
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  have hT0 : 0 ≤ T := ha.1.trans ha.2
  have h1 := edist_expMap_smul_le_of_dom p θ hab (hD a ha) (hD b hb)
  rw [hθ, one_mul] at h1
  have h2 := edist_expMap_smul_le_of_dom p θ ha.1 (zero_mem_geodesicDomain p θ) (hD a ha)
  rw [hθ, one_mul, sub_zero, expMap_zero_smul] at h2
  have h3 := edist_expMap_smul_le_of_dom p θ hb.2 (hD b hb) hdom
  rw [hθ, one_mul] at h3
  have hTd : edist p (expMap (E := E) p (T • θ : E)) = ENNReal.ofReal T := by
    rw [show edist p (expMap (E := E) p (T • θ : E)) = _ from hT, tnorm_unit_smul p hθ hT0]
  have htri : ENNReal.ofReal T ≤ edist p (expMap (E := E) p (a • θ : E)) +
      edist (expMap (E := E) p (a • θ : E)) (expMap (E := E) p (b • θ : E)) +
      edist (expMap (E := E) p (b • θ : E)) (expMap (E := E) p (T • θ : E)) := by
    rw [← hTd, add_assoc]
    exact (edist_triangle _ _ _).trans (add_le_add le_rfl (edist_triangle _ _ _))
  have hy : edist p (expMap (E := E) p (a • θ : E)) +
      edist (expMap (E := E) p (b • θ : E)) (expMap (E := E) p (T • θ : E)) ≤
      ENNReal.ofReal (a + (T - b)) := by
    rw [ENNReal.ofReal_add ha.1 (sub_nonneg.mpr hb.2)]
    exact add_le_add h2 h3
  refine eq_ofReal_of_add_le (by linarith [ha.1, hb.2]) h1 hy ?_
  calc ENNReal.ofReal (b - a + (a + (T - b))) = ENNReal.ofReal T := by ring_nf
    _ ≤ _ := htri
    _ = _ := by ring

/-- Points of a minimizing ray are at distance `t` from `p` (`_of_dom`). Localizes IC
`edist_expMap_smul_eq_of_mem_segDom`
(`IntermediateCurvature/Geometry/SegmentDomain.lean:181`): `[CompleteSpace M]` is replaced by
`T ∈ geodesicDomain p θ`. -/
theorem edist_expMap_smul_eq_of_mem_segDom_of_dom {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    (hdom : T ∈ geodesicDomain p θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    edist p (expMap (E := E) p (t • θ : E)) = ENNReal.ofReal t := by
  have h := edist_expMap_smul_of_mem_segDom_of_dom hθ hT hdom ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rwa [expMap_zero_smul, zero_sub, abs_neg, abs_of_nonneg ht.1] at h

/-- `segDom` is star-shaped with respect to `0` (`_of_dom`). Localizes IC `smul_mem_segDom`
(`IntermediateCurvature/Geometry/SegmentDomain.lean:196`): `[CompleteSpace M]` is replaced by
`1 ∈ geodesicDomain p v`. -/
theorem smul_mem_segDom_of_dom {v : E} (hv : v ∈ segDom E p)
    (hdom : (1 : ℝ) ∈ geodesicDomain p v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t • v : E) ∈ segDom E p := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [smul_zero]
    exact zero_mem_segDom p
  set c := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hc
  have hcpos : 0 < c := lt_of_le_of_ne (tnorm_nonneg p v) (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  set θ : E := c⁻¹ • v with hθdef
  have hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1 := by
    rw [tnorm_smul, abs_of_pos (inv_pos.mpr hcpos), ← hc, inv_mul_cancel₀ hcpos.ne']
  have hvθ : ∀ s : ℝ, (s • v : E) = (s * c) • θ := fun s ↦ by
    rw [hθdef, smul_smul, mul_assoc, mul_inv_cancel₀ hcpos.ne', mul_one]
  have hT : (c • θ : E) ∈ segDom E p := by
    have := hvθ 1
    rw [one_smul, one_mul] at this
    rwa [← this]
  have hTdom : c ∈ geodesicDomain p θ := by
    have h1 : (c • θ : E) = v := by
      have := hvθ 1
      rw [one_smul, one_mul] at this
      exact this.symm
    have hd : (1 : ℝ) ∈ geodesicDomain p (c • θ) := by rw [h1]; exact hdom
    have h2 := (mem_geodesicDomain_smul_iff (p := p) (v := θ) c 1).mp hd
    rwa [mul_one] at h2
  have h := edist_expMap_smul_eq_of_mem_segDom_of_dom hθ hT hTdom (t := t * c)
    ⟨mul_nonneg ht.1 hcpos.le, by nlinarith [ht.2]⟩
  show edist p (expMap (E := E) p (t • v : E)) = _
  rw [hvθ t, h, tnorm_smul, hθ, mul_one, abs_of_nonneg (mul_nonneg ht.1 hcpos.le)]

/-! ### Continuity of `exp_p` on its domain -/

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
variable (p) in
/-- `exp_p` is continuous on the open fibre domain `{v | (p, v) ∈ expDomain E M}`
(`isOpen_expDomain_fiber`). Replaces IC `continuous_expMap_fiber`
(`IntermediateCurvature/Geometry/SegmentDomain.lean:104`), whose completeness hypothesis only
served to make this domain all of `E`. -/
theorem continuousOn_expMap_fiber :
    ContinuousOn (fun v : E ↦ expMap (E := E) p v)
      {v : E | (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} :=
  (contMDiffOn_expMap_fiber (E := E) p).continuousOn

end RicciGeometry
