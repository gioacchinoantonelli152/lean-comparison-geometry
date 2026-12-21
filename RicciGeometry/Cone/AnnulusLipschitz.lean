module

public import RicciGeometry.Cone.AnnulusSupPointwise
public import RicciGeometry.Cone.AnnulusGradient

/-!
# Local Lipschitz bounds from gradient bounds (proof of Proposition 18.8, step (d))

Lecture notes, proof of Proposition 18.8, p. 124: "Now (γ) and (δ) imply
`sup_{B_1(p) ∖ B_ε(p)} |h − d_p²| ≤ Ψ`", through Lemma 18.9 applied to `f = (h − d_p²)/C`.
Lemma 18.9 is used in the centre-to-point reading: `|f z − f y| ≤ d(y, z)`
whenever `z ∈ B_ρ(y) ⊆ A′`. This file proves that premise from a gradient bound on `h`.

* `edist_le_of_norm_rgrad_le_of_eball` — if `f` is `C¹` on an open `U ⊇ B_r(y)` with `‖∇f‖ ≤ K`
  on `U`, then `|f z − f y| ≤ K d(y, z)` for `z ∈ B_r(y)` (FTC along almost minimizing `C¹`
  paths from `y` to `z`, which stay in `B_r(y)`; no convexity of balls is needed);
* `abs_sub_le_of_norm_rgrad_le_of_eball` — the real form;
* `abs_distFn_sq_sub_le` — `|d_p(z)² − d_p(y)²| ≤ (d_p(z) + d_p(y)) d(y, z)`;
* `conical_pointwise_premise` — the premise of `lemma_18_9_pointwise` for `(h − d_p²)/(G + 2R)`
  when `‖∇h‖ ≤ G` on an open `U ⊇ A′` and `d_p ≤ R` on `A′`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Local

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

set_option backward.isDefEq.respectTransparency false in
/-- **Local Lipschitz bound from a gradient bound.** If `f` is `C¹` on an open set `U` containing
the ball `B_r(y)` and `‖∇f‖ ≤ K` on `U`, then `|f y − f z| ≤ K d(y, z)` for every `z ∈ B_r(y)`. -/
theorem edist_le_of_norm_rgrad_le_of_eball {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 1 f U) {K : ℝ≥0}
    (hK : ∀ y ∈ U, ‖rgrad (E := 𝔼 n) f y‖ ≤ K) {y : M} {r : ℝ≥0∞} (hB : eball y r ⊆ U)
    {z : M} (hz : z ∈ eball y r) : edist (f y) (f z) ≤ K * edist y z := by
  -- the bound along one `C¹` path of length `< r`
  have key : ∀ γ : ℝ → M, γ 0 = y → γ 1 = z →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) 1 γ (Icc 0 1) → pathELength 𝓘(ℝ, 𝔼 n) γ 0 1 < r →
      edist (f y) (f z) ≤ K * pathELength 𝓘(ℝ, 𝔼 n) γ 0 1 := by
    intro γ h0 h1 hγ hlen
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
      refine hB (mem_eball'.2 ?_)
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n)) y (γ t)]
      calc riemannianEDist 𝓘(ℝ, 𝔼 n) y (γ t) ≤ pathELength 𝓘(ℝ, 𝔼 n) γ 0 t :=
            riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
        _ ≤ pathELength 𝓘(ℝ, 𝔼 n) γ 0 1 := pathELength_mono le_rfl ht.2
        _ < r := hlen
    have hg : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp hγ fun t ht ↦ hmem t ht)
    have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hg zero_le_one
    rw [Function.comp_apply, Function.comp_apply, h0, h1, ← edist_eq_enorm_sub, edist_comm] at h
    refine h.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ t :=
      ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
        one_ne_zero
    have hU' : γ t ∈ U := hmem t (Ioo_subset_Icc_self ht)
    have hft : MDiffAt f (γ t) :=
      ((hf (γ t) hU').contMDiffAt (hU.mem_nhds hU')).mdifferentiableAt one_ne_zero
    rw [(hasDerivAt_comp_curve hγt hft).deriv]
    set v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ t 1
    have hb : |mvfderiv 𝓘(ℝ, 𝔼 n) f (γ t) v| ≤ K * ‖v‖ :=
      (abs_mvfderiv_le_norm_rgrad f (γ t) v).trans
        (mul_le_mul_of_nonneg_right (hK (γ t) hU') (norm_nonneg _))
    rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hb
  -- pass to the infimum over paths of length `< r`
  have hzr : riemannianEDist 𝓘(ℝ, 𝔼 n) y z < r := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n)) y z]; exact mem_eball'.1 hz
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n)) y z]
  have hlim : Tendsto (fun s : ℝ≥0∞ ↦ (K : ℝ≥0∞) * s) (𝓝[>] (riemannianEDist 𝓘(ℝ, 𝔼 n) y z))
      (𝓝 (K * riemannianEDist 𝓘(ℝ, 𝔼 n) y z)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.coe_ne_top)).mono_left
      nhdsWithin_le_nhds
  have : (𝓝[>] (riemannianEDist 𝓘(ℝ, 𝔼 n) y z)).NeBot := nhdsGT_neBot_of_exists_gt ⟨r, hzr⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hzr] with s hs
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hs.1
  exact (key γ h0 h1 hγ (hlen.trans hs.2)).trans (by gcongr)

/-- Real form of `edist_le_of_norm_rgrad_le_of_eball`. -/
theorem abs_sub_le_of_norm_rgrad_le_of_eball {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 1 f U) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ U, ‖rgrad (E := 𝔼 n) f y‖ ≤ K) {y : M} {r : ℝ≥0∞} (hB : eball y r ⊆ U)
    {z : M} (hz : z ∈ eball y r) : |f z - f y| ≤ K * (edist y z).toReal := by
  have h := edist_le_of_norm_rgrad_le_of_eball (K := K.toNNReal) hU hf
    (fun x hx ↦ (hK x hx).trans_eq (Real.coe_toNNReal K hK0).symm) hB hz
  have hfin : edist y z ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hz)
  rw [edist_dist, Real.dist_eq, abs_sub_comm, ← ENNReal.ofReal_toReal hfin] at h
  change ENNReal.ofReal |f z - f y| ≤ ENNReal.ofReal K * ENNReal.ofReal (edist y z).toReal at h
  rw [← ENNReal.ofReal_mul hK0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 ENNReal.toReal_nonneg)] at h
  exact h

end Local

/-- `|d_p(z)² − d_p(y)²| ≤ (d_p(z) + d_p(y)) d(y, z)` in a connected space. -/
theorem abs_distFn_sq_sub_le {M : Type u} [EMetricSpace M] [ConnectedSpace M] (p y z : M) :
    |distFn p z ^ 2 - distFn p y ^ 2| ≤ (distFn p z + distFn p y) * distFn y z := by
  have h1 := abs_distFn_sub_le p y z
  have e : distFn p z ^ 2 - distFn p y ^ 2 =
      (distFn p z + distFn p y) * (distFn p z - distFn p y) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (distFn_nonneg p z) (distFn_nonneg p y))]
  exact mul_le_mul_of_nonneg_left h1 (add_nonneg (distFn_nonneg p z) (distFn_nonneg p y))

section Premise

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]

/-- **The premise of Lemma 18.9 for `(h − d_p²)/(G + 2R)`.** If `h` is `C¹` on an open `U ⊇ A`
with `‖∇h‖ ≤ G` on `U` and `d_p ≤ R` on `A`, then `f = (h − d_p²)/(G + 2R)` satisfies
`|f z − f y| ≤ d(y, z)` whenever `z ∈ B_r(y) ⊆ A`. -/
theorem conical_pointwise_premise {h : M → ℝ} {U A : Set M} (hU : IsOpen U) (hAU : A ⊆ U)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 1 h U) {G R : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ y ∈ U, ‖rgrad (E := 𝔼 n) h y‖ ≤ G) (p : M) (hR : ∀ y ∈ A, distFn p y ≤ R)
    (hGR : 0 < G + 2 * R) :
    ∀ (y : M) (r : ℝ), eball y (ENNReal.ofReal r) ⊆ A →
      ∀ z ∈ eball y (ENNReal.ofReal r),
        |(fun x ↦ (h x - distFn p x ^ 2) / (G + 2 * R)) z -
          (fun x ↦ (h x - distFn p x ^ 2) / (G + 2 * R)) y| ≤ (edist y z).toReal := by
  intro y r hA z hz
  have hy : y ∈ eball y (ENNReal.ofReal r) := mem_eball_self (pos_of_gt (mem_eball'.1 hz))
  have h1 := abs_sub_le_of_norm_rgrad_le_of_eball hU hh hG0 hG (hA.trans hAU) hz
  have h2 := abs_distFn_sq_sub_le p y z
  have hRz := hR z (hA hz)
  have hRy := hR y (hA hy)
  have hd : distFn y z = (edist y z).toReal := rfl
  rw [← hd] at h1
  have hd0 : 0 ≤ distFn y z := distFn_nonneg y z
  have h3 : (distFn p z + distFn p y) * distFn y z ≤ 2 * R * distFn y z :=
    mul_le_mul_of_nonneg_right (by linarith) hd0
  simp only
  rw [← sub_div, abs_div, abs_of_pos hGR, div_le_iff₀ hGR, ← hd]
  have e : h z - distFn p z ^ 2 - (h y - distFn p y ^ 2) =
      (h z - h y) - (distFn p z ^ 2 - distFn p y ^ 2) := by ring
  rw [e]
  calc |(h z - h y) - (distFn p z ^ 2 - distFn p y ^ 2)|
      ≤ |h z - h y| + |distFn p z ^ 2 - distFn p y ^ 2| := abs_sub _ _
    _ ≤ G * distFn y z + 2 * R * distFn y z := by linarith
    _ = distFn y z * (G + 2 * R) := by ring

end Premise

end RicciGeometry
