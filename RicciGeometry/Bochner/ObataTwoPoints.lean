module

public import RicciGeometry.Bochner.ObataGeodesic
public import RicciGeometry.Comparison.BonnetMyers
public import RicciGeometry.Comparison.CutTimeContinuous
public import RicciGeometry.Manifold.HopfRinowNotes
public import IntermediateCurvature.Analysis.MaxPrinciple

/-!
# Obata rigidity, Step 2b: exactly two critical points at distance `π/√k`
(lecture notes, Theorem 5.6, p. 25)

* `eq_mul_cos_distFn_of_rgrad_eq_zero`: on a complete connected manifold, if `Hess f = -k f g` and
  `∇f(p) = 0`, then `f = f(p) cos(√k d(p, ·))`.
* `obata_two_points`: on a closed connected manifold of dimension `n ≥ 2` with `Ric ≥ (n-1)k`,
  `k > 0`, a nonconstant `f` with `Hess f = -k f g` has a maximum point `p` and a minimum point `q`
  with `f(q) = -f(p) < 0`, `d(p,q) = π/√k`, `f = f(p) cos(√k d(p,·))`, `d(p,·) + d(q,·) = π/√k`,
  critical set `{p, q}`, and every unit geodesic from `p` is minimizing up to time `π/√k` and
  reaches `q` there.

Proof: at an extremum `∇f = 0`; the cosine formula from both extrema evaluated at the other one gives
`A = A c²`, hence `c = -1`; Bonnet–Myers bounds all distances by `π/√k`, and `cos` is injective on
`[0, π]`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal Real

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Generic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Cosine formula from a critical point.** If `Hess f = -k f g` and `∇f(p) = 0`, then
`f(x) = f(p) cos(√k d(p, x))` for every `x`. -/
theorem eq_mul_cos_distFn_of_rgrad_eq_zero {k : ℝ} (hk : 0 < k) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hH : ∀ x, rhess (𝔼 n) f x =
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    {p : M} (hp : rgrad (E := 𝔼 n) f p = 0) (x : M) :
    f x = f p * Real.cos (√k * distFn p x) := by
  obtain ⟨v, hv, hd, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) p x
  set d := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v with hddef
  have hd0 : 0 ≤ d := tnorm_nonneg p v
  have hdist : distFn p x = d := by
    simp only [distFn, hd, ENNReal.toReal_ofReal hd0]
  rw [hdist]
  by_cases h0 : d = 0
  · have hv0 : v = 0 := (tnorm_eq_zero p).1 h0
    have hx : x = p := hv.symm.trans
      ((congrArg (fun w : 𝔼 n ↦ expMap (E := 𝔼 n) p w) hv0).trans (expMap_zero p))
    rw [hx, h0]
    simp
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
    set θ : 𝔼 n := d⁻¹ • v with hθdef
    have hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1 := by
      rw [hθdef, tnorm_smul, abs_of_pos (inv_pos.mpr hdpos), ← hddef, inv_mul_cancel₀ hdpos.ne']
    have hvθ : (d • θ : 𝔼 n) = v := by
      rw [hθdef, smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    have h := comp_expMap_eq_cos_of_rhess hk hf hH p hθ d
    have hz : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) θ = 0 :=
      inner_zero_left (E := TangentSpace 𝓘(ℝ, 𝔼 n) p) θ
    rw [hvθ, hv, hp, hz, zero_mul, add_zero] at h
    exact h

end Generic

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Obata, Step 2b** (Theorem 5.6, equality case, p. 25): a nonconstant `f` with
`Hess f = -k f g` on a closed connected manifold with `Ric ≥ (n-1) k` has exactly two critical
points `p` (maximum) and `q` (minimum), `f(q) = -f(p) < 0`, `d(p, q) = π/√k`,
`f = f(p) cos(√k d(p, ·))`, `d(p, ·) + d(q, ·) = π/√k`, and every unit geodesic from `p` is
minimizing on `[0, π/√k]` and ends at `q` there. -/
theorem obata_two_points [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {f : M → ℝ}
    (hf : CMDiff ∞ f)
    (hH : ∀ x, rhess (𝔼 n) f x =
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (hnc : ∃ x y, f x ≠ f y) :
    ∃ p q : M, 0 < f p ∧ (∀ x, f x ≤ f p) ∧ (∀ x, f q ≤ f x) ∧ f q = -f p ∧
      edist p q = ENNReal.ofReal (π / √k) ∧
      (∀ x, f x = f p * Real.cos (√k * distFn p x)) ∧
      (∀ x, distFn p x + distFn q x = π / √k) ∧
      (∀ x, rgrad (E := 𝔼 n) f x = 0 → x = p ∨ x = q) ∧
      ∀ θ : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1 →
        ENNReal.ofReal (π / √k) ≤ cutTime p θ ∧
          expMap (E := 𝔼 n) p ((π / √k) • θ : 𝔼 n) = q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hRic' : RicciGE (m + 1) M (m * k) := by
    have e : (((m + 1 : ℕ) : ℝ) - 1) * k = m * k := by push_cast; ring
    rwa [e] at hRic
  have : CompleteSpace M := inferInstance
  have hfc : Continuous f := hf.continuous
  obtain ⟨x0, y0, hxy⟩ := hnc
  have : Nonempty M := ⟨x0⟩
  obtain ⟨p, -, hpmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hfc.continuousOn
  obtain ⟨q, -, hqmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfc.continuousOn
  have hpM : ∀ x, f x ≤ f p := fun x ↦ hpmax (Set.mem_univ x)
  have hqm : ∀ x, f q ≤ f x := fun x ↦ hqmin (Set.mem_univ x)
  have hmd : ∀ x, MDiffAt f x := fun x ↦ (hf x).mdifferentiableAt (by simp)
  have hgp : rgrad (E := 𝔼 (m + 1)) f p = 0 :=
    rgrad_eq_zero_of_isLocalMax (hmd p) (hpmax.isLocalMax Filter.univ_mem)
  have hgq : rgrad (E := 𝔼 (m + 1)) f q = 0 :=
    by
    have h1 : rgrad (E := 𝔼 (m + 1)) (fun z ↦ -f z) q = 0 :=
      rgrad_eq_zero_of_isLocalMax (hmd q).neg
        ((show ∀ᶠ z in 𝓝 q, f q ≤ f z from
          Filter.Eventually.of_forall hqm).mono fun z hz ↦ neg_le_neg hz)
    rw [rgrad_neg] at h1
    simpa using h1
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  set s := √k with hs
  have hdiam : ∀ x y : M, edist x y ≤ ENNReal.ofReal (π / s) := fun x y ↦
    (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)).trans
      (bonnetMyers hm hk hRic')
  have hpis : 0 ≤ π / s := div_nonneg Real.pi_pos.le hsk.le
  have hdle : ∀ x y : M, distFn x y ≤ π / s := fun x y ↦
    ENNReal.toReal_le_of_le_ofReal hpis (hdiam x y)
  have hdnn : ∀ x y : M, 0 ≤ distFn x y := fun _ _ ↦ ENNReal.toReal_nonneg
  have hdsymm : ∀ x y : M, distFn x y = distFn y x := fun x y ↦ by simp [distFn, edist_comm]
  have hedist : ∀ x y : M, edist x y = ENNReal.ofReal (distFn x y) := fun x y ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam x y))).symm
  have hd0 : ∀ x y : M, distFn x y = 0 → x = y := fun x y h ↦
    edist_eq_zero.1 (by rw [hedist, h]; simp)
  have hang : ∀ x y : M, s * distFn x y ∈ Set.Icc (0 : ℝ) π := fun x y ↦
    ⟨mul_nonneg hsk.le (hdnn x y), by
      have := (le_div_iff₀ hsk).1 (hdle x y); linarith⟩
  have hcos := eq_mul_cos_distFn_of_rgrad_eq_zero hk hf hH hgp
  have hcosq := eq_mul_cos_distFn_of_rgrad_eq_zero hk hf hH hgq
  -- the cosine algebra
  have hAne : f p ≠ 0 := by
    intro h0
    apply hxy
    rw [hcos x0, hcos y0, h0]; simp
  set c := Real.cos (s * distFn p q) with hc
  have hfq : f q = f p * c := hcos q
  have hfp : f p = f q * c := by
    have := hcosq p
    rwa [hdsymm q p] at this
  have hcc : c * c = 1 := by
    have : f p * (c * c) = f p * 1 := by
      calc f p * (c * c) = (f p * c) * c := by ring
        _ = f q * c := by rw [← hfq]
        _ = f p * 1 := by rw [← hfp]; ring
    exact mul_left_cancel₀ hAne this
  have hcm : c = -1 := by
    rcases mul_self_eq_one_iff.1 hcc with h | h
    · exfalso
      apply hxy
      have h1 : f q = f p := by rw [hfq, h, mul_one]
      have h2 : ∀ x, f x = f p := fun x ↦ le_antisymm (hpM x) (h1 ▸ hqm x)
      rw [h2 x0, h2 y0]
    · exact h
  have hBA : f q = -f p := by rw [hfq, hcm]; ring
  have hApos : 0 < f p := by
    have h1 : f q ≤ f p := hqm p
    rw [hBA] at h1
    exact lt_of_le_of_ne (by linarith) (Ne.symm hAne)
  have hpi : Real.cos π = -1 := Real.cos_pi
  have hdpq : distFn p q = π / s := by
    have h : s * distFn p q = π := Real.injOn_cos (hang p q) ⟨Real.pi_pos.le, le_rfl⟩
      (by rw [← hc, hcm, hpi])
    rw [eq_div_iff hsk.ne']; linarith
  have hepq : edist p q = ENNReal.ofReal (π / s) := by rw [hedist, hdpq]
  -- distance sum
  have hsum : ∀ x, distFn p x + distFn q x = π / s := by
    intro x
    have h1 : f p * Real.cos (s * distFn p x) = -f p * Real.cos (s * distFn q x) := by
      rw [← hcos x, ← hBA, ← hcosq x]
    have h2 : Real.cos (s * distFn p x) = Real.cos (π - s * distFn q x) := by
      rw [Real.cos_pi_sub]
      have : f p * (Real.cos (s * distFn p x) + Real.cos (s * distFn q x)) = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hAne
      · linarith
    have h3 := Real.injOn_cos (hang p x) ⟨by linarith [(hang q x).2], by linarith [(hang q x).1]⟩ h2
    rw [← sub_eq_zero]
    have : (distFn p x + distFn q x - π / s) * s = 0 := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hsk.ne']; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hsk.ne'
  have hdq : ∀ x, distFn p x = π / s → x = q := fun x h ↦ by
    have := hsum x
    rw [h] at this
    exact (hd0 q x (by linarith)).symm
  refine ⟨p, q, hApos, hpM, hqm, hBA, hepq, hcos, hsum, ?_, ?_⟩
  · intro x hx
    have h1 := eq_mul_cos_distFn_of_rgrad_eq_zero hk hf hH hx p
    rw [hdsymm x p, hcos x] at h1
    have hcc2 : Real.cos (s * distFn p x) * Real.cos (s * distFn p x) = 1 := by
      have : f p * (Real.cos (s * distFn p x) * Real.cos (s * distFn p x)) = f p * 1 := by
        calc f p * (Real.cos (s * distFn p x) * Real.cos (s * distFn p x))
            = f p * Real.cos (s * distFn p x) * Real.cos (s * distFn p x) := by ring
          _ = f p * 1 := by rw [← h1]; ring
      exact mul_left_cancel₀ hAne this
    rcases mul_self_eq_one_iff.1 hcc2 with h | h
    · left
      have : s * distFn p x = 0 := Real.injOn_cos (hang p x) ⟨le_rfl, Real.pi_pos.le⟩
        (by rw [h, Real.cos_zero])
      have : distFn p x = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hsk.ne'
        · exact h
      exact (hd0 p x this).symm
    · right
      have h' : s * distFn p x = π := Real.injOn_cos (hang p x) ⟨Real.pi_pos.le, le_rfl⟩
        (by rw [h, hpi])
      exact hdq x (by rw [eq_div_iff hsk.ne']; linarith)
  · intro θ hθ
    set γ := expMap (E := 𝔼 (m + 1)) p ((π / s) • θ : 𝔼 (m + 1)) with hγ
    have hf1 : f γ = f p * Real.cos (s * (π / s)) := by
      have h := comp_expMap_eq_cos_of_rhess hk hf hH p hθ (π / s)
      have hz : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _
          (0 : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) θ = 0 :=
          inner_zero_left (E := TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) θ
      rw [hgp, hz, zero_mul, add_zero] at h
      exact h
    have hf2 : f γ = f p * Real.cos (s * distFn p γ) := hcos γ
    have hcg : Real.cos (s * distFn p γ) = -1 := by
      rw [mul_div_cancel₀ _ hsk.ne', hpi] at hf1
      have : f p * (Real.cos (s * distFn p γ) + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hAne
      · linarith
    have hdg : distFn p γ = π / s := by
      have h : s * distFn p γ = π := Real.injOn_cos (hang p γ) ⟨Real.pi_pos.le, le_rfl⟩
        (by rw [hcg, hpi])
      rw [eq_div_iff hsk.ne']; linarith
    have hseg : ((π / s) • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
      show edist p (expMap (E := 𝔼 (m + 1)) p ((π / s) • θ : 𝔼 (m + 1))) = _
      rw [tnorm_smul, hθ, abs_of_nonneg hpis, mul_one, ← hγ, hedist, hdg]
    exact ⟨(smul_mem_segDom_iff_ofReal_le_cutTime p θ hpis).1 hseg, hdq γ hdg⟩

end Main

end RicciGeometry
