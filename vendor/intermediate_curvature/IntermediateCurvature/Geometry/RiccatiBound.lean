module

public import IntermediateCurvature.Geometry.JacobiRiccati

/-!
# Pointwise mean-curvature bound from the Riccati comparison

* `cs_le_sn_mul`: for `κ ≤ 0`, `t > 0`: `cs_κ(t) ≤ sn_κ(t) (1/t + √(-κ))`;
* **`jacobiMeanCurv_le`**: under `Ric(γ', γ') ≥ -λ` and `det G > 0` on `(0, T')`, at every
  `T ∈ (0, T')`: `u(T) = jacobiMeanCurv p θ w T ≤ m/T + √(m λ)` (the Laplacian comparison
  `Δr ≤ (n-1)/r + √((n-1)λ)` at a nondegenerate point).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Matrix
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

/-- **Model bound** `cs_κ(t) ≤ sn_κ(t) (1/t + √(-κ))` for `κ ≤ 0`, `t > 0`. -/
lemma cs_le_sn_mul {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 < t) :
    cs κ t ≤ sn κ t * (1 / t + √(-κ)) := by
  set k := √(-κ) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hkk : k * k = -κ := Real.mul_self_sqrt (by linarith)
  have hcs : ∀ s, 0 ≤ s → k * sn κ s ≤ cs κ s := by
    intro s hs
    rcases hκ.lt_or_eq with hneg | rfl
    · rw [sn_of_neg hneg, cs_of_neg hneg]
      simp only
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by linarith)).ne']
      exact (Real.sinh_lt_cosh _).le
    · simp [hk, cs_zero_curv]
  set φ : ℝ → ℝ := fun s ↦ sn κ s * (1 + k * s) - s * cs κ s with hφ
  set φ' : ℝ → ℝ := fun s ↦ k * (s * (cs κ s - k * sn κ s) + sn κ s) with hφ'
  have hderiv : ∀ s, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 := (hasDerivAt_sn κ s).mul (((hasDerivAt_id' s).const_mul k).const_add 1)
    have h2 := (hasDerivAt_id' s).mul (hasDerivAt_cs κ s)
    refine (h1.sub h2).congr_deriv ?_
    simp only [hφ']
    linear_combination (s * sn κ s) * hkk
  have hmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have := hcs s hs0
    have := sn_nonneg_of_nonpos hκ hs0
    simp only [hφ']
    have : 0 ≤ s * (cs κ s - k * sn κ s) := mul_nonneg hs0 (by linarith)
    positivity
  have h0 : φ 0 = 0 := by
    simp only [hφ]
    rw [show sn κ 0 = 0 by
      rcases lt_trichotomy κ 0 with h | rfl | h
      · rw [sn_of_neg h]; simp
      · rw [sn_zero_curv]
      · linarith]
    ring
  have hφt : 0 ≤ φ t := h0 ▸ hmono (Set.mem_Ici.mpr le_rfl) ht.le ht.le
  simp only [hφ] at hφt
  have heq : sn κ t * (1 / t + k) = (sn κ t * (1 + k * t)) / t := by field_simp
  rw [heq, le_div_iff₀ ht]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M]

/-- **Mean-curvature bound at a nondegenerate point** (`m > 0`, `λ ≥ 0`). -/
theorem jacobiMeanCurv_le {m : ℕ} (hm : 0 < m) (hdim : Module.finrank ℝ E = m + 1) {p : M}
    {θ : E} {w : Fin m → E} (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) {lam T T' : ℝ}
    (hlam : 0 ≤ lam) (hT : 0 < T) (hTT' : T < T')
    (hdom : ∀ t ∈ Ioo 0 T', t ∈ geodesicDomain p θ)
    (hdet : ∀ t ∈ Ioo 0 T', 0 < (jacobiGram (E := E) p θ w t).det)
    (hRic : ∀ t ∈ Ioo 0 T', -lam ≤
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t)) :
    jacobiMeanCurv (E := E) p θ w T ≤ m / T + √(m * lam) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := -lam / m with hκ
  have hmκ : (m : ℝ) * κ = -lam := by rw [hκ]; field_simp
  have hκ0 : κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm'.le
  have hRic' : ∀ t ∈ Ioo 0 T', (m : ℝ) * κ ≤
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t) := fun t ht ↦ hmκ ▸ hRic t ht
  obtain ⟨hsn, hanti, -⟩ := jacobiDensity_comparison hm hdim hθ hw hwθ hdom hdet hRic'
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
  have hpos : 0 < jacobiDensity (E := E) p θ w T * sn κ T ^ (m - 1) := mul_pos hJT (pow_pos hsnT _)
  have hkey : jacobiMeanCurv (E := E) p θ w T * sn κ T ≤ m * cs κ T := by nlinarith
  have hmod := cs_le_sn_mul hκ0 hT
  have hsq : (m : ℝ) * √(-κ) = √(m * lam) := by
    have hk : 0 ≤ -κ := by linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m * √(-κ)), mul_pow, Real.sq_sqrt hk, hκ]
    congr 1
    field_simp
  have hu' : jacobiMeanCurv (E := E) p θ w T ≤ m * (1 / T + √(-κ)) := by
    rw [← mul_le_mul_iff_of_pos_right hsnT]
    nlinarith
  calc jacobiMeanCurv (E := E) p θ w T ≤ m * (1 / T + √(-κ)) := hu'
    _ = m / T + √(m * lam) := by rw [mul_add, ← hsq]; ring

end IntermediateCurvature
