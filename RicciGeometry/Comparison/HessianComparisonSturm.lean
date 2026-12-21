module

public import IntermediateCurvature.Geometry.ModelSpace

/-!
# A Sturm comparison for squared Jacobi norms (supporting Theorem 9.1)

Scalar input for the Hessian comparison (lecture notes, Theorem 9.1, p. 50, direction
`sect ≤ k`). For `G = |J|²` with `J` a Jacobi field, `J(0) = 0`, the curvature bound
`⟨R(J, γ')γ', J⟩ ≤ k |J|²` and Cauchy–Schwarz give `2 G G'' ≥ (G')² − 4 k G²`; then
`G' sn_k ≥ 2 cs_k G`, i.e. `½ G' ≥ (cs_k / sn_k) G`, as long as `sn_k > 0` and `G > 0`.

* `cs_sq_add_mul_sn_sq`: `cs_k(t)² + k sn_k(t)² = 1`;
* `sturm_sq_comparison`: the comparison on `(0, T]`. Only `G(0) = 0` and the continuity of `G` at
  `0` (from the right) are used at the endpoint.

Proof: `χ = (G' sn − 2 G cs) / √G` is nondecreasing on `(0, T]`; if `χ(T) = −c < 0`, then
`(√G − (c/2) cs) / sn` is nonincreasing on `(0, T]`, which is impossible as `t → 0⁺` since
`√G − (c/2) cs → −c/2 < 0` while `sn → 0`.
-/

public section

noncomputable section

open Set Filter Topology

namespace RicciGeometry

open IntermediateCurvature

/-- `cs_k(t)² + k sn_k(t)² = 1`. -/
theorem cs_sq_add_mul_sn_sq (k t : ℝ) : cs k t ^ 2 + k * sn k t ^ 2 = 1 := by
  have hd : ∀ s, HasDerivAt (fun s ↦ cs k s * cs k s + k * (sn k s * sn k s)) 0 s := fun s ↦ by
    have h := ((hasDerivAt_cs k s).mul (hasDerivAt_cs k s)).add
      (((hasDerivAt_sn k s).mul (hasDerivAt_sn k s)).const_mul k)
    convert h using 1
    ring
  have hc := is_const_of_deriv_eq_zero (f := fun s ↦ cs k s * cs k s + k * (sn k s * sn k s))
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  rw [sq, sq]
  simpa using hc

/-- **Sturm comparison for `G = |J|²`.** If `G(0) = 0`, `G` is continuous at `0` from the right,
twice differentiable with `G > 0` on `(0, T]`, `2 G G'' ≥ (G')² − 4 k G²` and `sn_k > 0` there,
then `2 cs_k(T) G(T) ≤ G'(T) sn_k(T)`. -/
theorem sturm_sq_comparison {G G1 G2 : ℝ → ℝ} {k T : ℝ} (hT : 0 < T) (hG0 : G 0 = 0)
    (hGc : ContinuousWithinAt G (Ioi 0) 0)
    (hG : ∀ t ∈ Ioc 0 T, HasDerivAt G (G1 t) t)
    (hG1 : ∀ t ∈ Ioc 0 T, HasDerivAt G1 (G2 t) t)
    (hpos : ∀ t ∈ Ioc 0 T, 0 < G t)
    (hineq : ∀ t ∈ Ioc 0 T, G1 t ^ 2 - 4 * k * G t ^ 2 ≤ 2 * G t * G2 t)
    (hsn : ∀ t ∈ Ioc 0 T, 0 < sn k t) :
    2 * cs k T * G T ≤ G1 T * sn k T := by
  set χ : ℝ → ℝ := fun t ↦ (G1 t * sn k t - 2 * G t * cs k t) / √(G t) with hχ
  -- derivative of `χ`
  set χ' : ℝ → ℝ := fun t ↦ (((G2 t * sn k t + G1 t * cs k t - 2 * (G1 t * cs k t + G t * (-k * sn k t))) * √(G t) -
        (G1 t * sn k t - 2 * G t * cs k t) * (G1 t / (2 * √(G t)))) / √(G t) ^ 2) with hχ'
  have hχd : ∀ t ∈ Ioc 0 T, HasDerivAt χ (χ' t) t := by
    intro t ht
    have hψ : HasDerivAt (fun y ↦ G1 y * sn k y - 2 * G y * cs k y)
        (G2 t * sn k t + G1 t * cs k t - (2 * G1 t * cs k t + 2 * G t * (-k * sn k t))) t :=
      ((hG1 t ht).mul (hasDerivAt_sn k t)).sub (((hG t ht).const_mul 2).mul (hasDerivAt_cs k t))
    have hs := (hG t ht).sqrt (hpos t ht).ne'
    have h := hψ.div hs (Real.sqrt_pos.2 (hpos t ht)).ne'
    convert h using 1
    simp only [hχ']
    ring
  have hχnn : ∀ t ∈ Ioc 0 T, 0 ≤ χ' t := by
    intro t ht
    simp only [hχ']
    obtain ⟨s, hsG⟩ : ∃ s, √(G t) = s := ⟨_, rfl⟩
    have hs : 0 < s := hsG ▸ Real.sqrt_pos.2 (hpos t ht)
    have hGs : G t = s ^ 2 := by rw [← hsG, Real.sq_sqrt (hpos t ht).le]
    have hi := hineq t ht
    have hsn' := (hsn t ht).le
    rw [hsG]
    rw [hGs] at hi ⊢
    refine div_nonneg ?_ (sq_nonneg _)
    rw [mul_div_assoc', sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hsn' (sub_nonneg.2 hi)]
  have hmono : MonotoneOn χ (Ioc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := χ') (convex_Ioc 0 T)
      (fun t ht ↦ (hχd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ioc] at ht
      exact (hχd t (Ioo_subset_Ioc_self ht)).hasDerivWithinAt
    · rw [interior_Ioc] at ht
      exact hχnn t (Ioo_subset_Ioc_self ht)
  have hTmem : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  by_contra hcon
  push Not at hcon
  have hsT : 0 < √(G T) := Real.sqrt_pos.2 (hpos T hTmem)
  set c := -χ T with hc
  have hcpos : 0 < c := by
    have h1 : G1 T * sn k T - 2 * G T * cs k T < 0 := by linarith
    have h2 := div_neg_of_neg_of_pos h1 hsT
    simp only [hc, hχ]
    linarith
  -- the function `h = (√G − (c/2) cs) / sn` is nonincreasing on `(0, T]`
  set h : ℝ → ℝ := fun t ↦ (√(G t) - c / 2 * cs k t) / sn k t with hh
  set h' : ℝ → ℝ := fun t ↦ (((G1 t / (2 * √(G t)) - c / 2 * (-k * sn k t)) * sn k t -
        (√(G t) - c / 2 * cs k t) * cs k t) / sn k t ^ 2) with hh'
  have hhd : ∀ t ∈ Ioc 0 T, HasDerivAt h (h' t) t := by
    intro t ht
    have hs := (hG t ht).sqrt (hpos t ht).ne'
    exact (hs.sub ((hasDerivAt_cs k t).const_mul (c / 2))).div (hasDerivAt_sn k t)
      (hsn t ht).ne'
  have hhnp : ∀ t ∈ Ioc 0 T, h' t ≤ 0 := by
    intro t ht
    simp only [hh']
    have hχt : χ t ≤ -c := by rw [hc, neg_neg]; exact hmono ht hTmem ht.2
    simp only [hχ] at hχt
    obtain ⟨s, hsG⟩ : ∃ s, √(G t) = s := ⟨_, rfl⟩
    have hs : 0 < s := hsG ▸ Real.sqrt_pos.2 (hpos t ht)
    have hGs : G t = s ^ 2 := by rw [← hsG, Real.sq_sqrt (hpos t ht).le]
    rw [hsG] at hχt ⊢
    rw [hGs] at hχt
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hid := cs_sq_add_mul_sn_sq k t
    have key : (G1 t / (2 * s) - c / 2 * (-k * sn k t)) * sn k t - (s - c / 2 * cs k t) * cs k t =
        (G1 t * sn k t - 2 * s ^ 2 * cs k t) / s / 2 +
          c / 2 * (cs k t ^ 2 + k * sn k t ^ 2) := by
      field_simp
      ring
    rw [key, hid]
    linarith
  have hanti : AntitoneOn h (Ioc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Ioc 0 T)
      (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ioc] at ht
      exact (hhd t (Ioo_subset_Ioc_self ht)).hasDerivWithinAt
    · rw [interior_Ioc] at ht
      exact hhnp t (Ioo_subset_Ioc_self ht)
  -- `h T · sn t ≤ √(G t) − (c/2) cs t` on `(0, T]`; let `t → 0⁺`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h T * sn k t ≤ √(G t) - c / 2 * cs k t := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have ht' : t ∈ Ioc 0 T := Ioo_subset_Ioc_self ht
    have h1 := hanti ht' hTmem ht.2.le
    have h2 : h t * sn k t = √(G t) - c / 2 * cs k t := by
      simp only [hh]; field_simp [(hsn t ht').ne']
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (hsn t ht').le
  have hL : Tendsto (fun t ↦ h T * sn k t) (𝓝[>] (0 : ℝ)) (𝓝 (h T * sn k 0)) :=
    (((continuous_sn k).tendsto 0).const_mul (h T)).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t ↦ √(G t) - c / 2 * cs k t) (𝓝[>] (0 : ℝ))
      (𝓝 (√(G 0) - c / 2 * cs k 0)) := by
    refine (hGc.tendsto.sqrt).sub ?_
    exact (((continuous_cs k).tendsto 0).const_mul (c / 2)).mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  rw [sn_zero, cs_zero, hG0, Real.sqrt_zero] at hlim
  linarith

end RicciGeometry
