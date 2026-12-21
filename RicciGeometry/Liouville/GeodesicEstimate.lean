module

public import RicciGeometry.Liouville.UnitTangentBundle
public import IntermediateCurvature.Analysis.HessGeodesic

/-!
# The one-geodesic estimate in Colding's lemma

Infrastructure for Lemma 17.4 (Colding 1997): along a
unit-speed geodesic `γ(s) = exp_q(s w)`, `‖w‖ = 1`, of a complete Riemannian manifold and for
`f ∈ C^∞(M)`, `ℓ > 0`, `0 ≤ t ≤ ℓ`,
`|(f∘γ)′(t) − (f(γ ℓ) − f(γ 0))/ℓ| ≤ 2 ∫_0^ℓ |∇²f(γ̇, γ̇)| ≤ 2 ∫_0^ℓ |∇²f|_HS(γ)`.

* `ofReal_abs_sub_le_lintegral_of_hasDerivAt`: `|g b − g a| ≤ ∫_0^ℓ |g′|` for `a, b ∈ [0, ℓ]`;
* `ofReal_abs_deriv_sub_slope_le`: the sharper bound with constant `1` (mean value theorem);
* `ofReal_abs_deriv_sub_slope_le_two_mul` (the notes' bound, constant `2`);
* `lintegral_abs_inner_rhess_le_hessNormE`: `∫_0^ℓ |∇²f(γ̇, γ̇)| ≤ ∫_0^ℓ |∇²f|_HS(γ)`
  (`|∇²f|_HS` is the source's `hessNormE`);
* `ofReal_abs_deriv_sub_slope_le_hessNormE`: the combined chain;
* `UnitTangentBundle.geodesic`, `UnitTangentBundle.ofReal_abs_deriv_sub_slope_le_hessNormE`:
  the same for `w ∈ SM`, with `γ_w(s) = exp_{π w}(s w)`.

The identification `(f∘γ)″ = ∇²f(γ̇, γ̇)` and `|γ̇| = |w|` are the source lemmas
`IntermediateCurvature.hasDerivAt_mvfderiv_expMap_smul` and `norm_dExp_smul_self`. All bounds are in
`ℝ≥0∞` (lower Lebesgue integrals; no integrability or measurability assumption).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

/-- `|g b − g a| ≤ ∫_0^ℓ G` for `a, b ∈ [0, ℓ]` if `|g′| ≤ G` everywhere. -/
theorem ofReal_abs_sub_le_lintegral_of_hasDerivAt {g g' : ℝ → ℝ} {G : ℝ → ℝ≥0∞} {ℓ a b : ℝ}
    (ha : a ∈ Icc 0 ℓ) (hb : b ∈ Icc 0 ℓ) (hd : ∀ s, HasDerivAt g (g' s) s)
    (hG : ∀ s, ENNReal.ofReal |g' s| ≤ G s) :
    ENNReal.ofReal |g b - g a| ≤ ∫⁻ s in Ioo 0 ℓ, G s := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm]; exact this hb ha (le_of_not_ge hab)
  have hc : ContinuousOn g (Icc a b) := fun s _ ↦ (hd s).continuousAt.continuousWithinAt
  have hmono : ∫⁻ s in Icc a b, G s ≤ ∫⁻ s in Ioo 0 ℓ, G s := by
    rw [restrict_Ioo_eq_restrict_Icc]
    exact lintegral_mono_set (Icc_subset_Icc ha.1 hb.2)
  have h1 := ofReal_sub_le_lintegral hab hc (fun s _ ↦ hd s) (g := G)
    fun s _ ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (hG s)
  have h2 := ofReal_sub_le_lintegral (f := fun s ↦ -g s) hab hc.neg (fun s _ ↦ (hd s).neg)
    (g := G) fun s _ ↦ (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans (hG s)
  refine ofReal_abs_le_of_le (h1.trans hmono) ?_
  refine le_trans (le_of_eq ?_) (h2.trans hmono)
  congr 1; ring

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

/-- **One-geodesic estimate, constant `1`**: along `γ(s) = exp_q(s w)` (any `w`),
`|(f∘γ)′(t) − (f(γ ℓ) − f(γ 0))/ℓ| ≤ ∫_0^ℓ |∇²f(γ̇, γ̇)|` for `0 ≤ t ≤ ℓ`, `ℓ > 0`. -/
theorem ofReal_abs_deriv_sub_slope_le {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (q : M)
    (w : E) {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Icc 0 ℓ) :
    ENNReal.ofReal |deriv (fun s : ℝ ↦ f (expMap (E := E) q (s • w : E))) t -
        (f (expMap (E := E) q (ℓ • w : E)) - f (expMap (E := E) q ((0 : ℝ) • w : E))) / ℓ| ≤
      ∫⁻ s in Ioo 0 ℓ, ENNReal.ofReal |⟪rhess E f (expMap (E := E) q (s • w : E))
        (dExp q (s • w) w), dExp q (s • w) w⟫| := by
  set h : ℝ → ℝ := fun s ↦ f (expMap (E := E) q (s • w : E)) with hh
  set h' : ℝ → ℝ := fun s ↦
    mvfderiv 𝓘(ℝ, E) f (expMap (E := E) q (s • w : E)) (dExp q (s • w) w) with hh'
  have hd : ∀ s, HasDerivAt h (h' s) s := fun s ↦
    hasDerivAt_comp_expMap_smul (hf.contMDiffAt.mdifferentiableAt (by simp))
  have hd2 : ∀ s, HasDerivAt h' (⟪rhess E f (expMap (E := E) q (s • w : E))
      (dExp q (s • w) w), dExp q (s • w) w⟫) s := fun s ↦
    hasDerivAt_mvfderiv_expMap_smul isOpen_univ hf.contMDiffOn (mem_univ _)
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope h h' hℓ
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
  have hslope : (h ℓ - h 0) / ℓ = h' c := by rw [hcs, sub_zero]
  rw [(hd t).deriv, hslope]
  exact ofReal_abs_sub_le_lintegral_of_hasDerivAt (Ioo_subset_Icc_self hc) ht hd2 fun _ ↦ le_rfl

/-- **One-geodesic estimate, as printed (constant `2`)**:
`|(f∘γ)′(t) − (f(γ ℓ) − f(γ 0))/ℓ| ≤ 2 ∫_0^ℓ |∇²f(γ̇, γ̇)|`. -/
theorem ofReal_abs_deriv_sub_slope_le_two_mul {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (q : M) (w : E) {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Icc 0 ℓ) :
    ENNReal.ofReal |deriv (fun s : ℝ ↦ f (expMap (E := E) q (s • w : E))) t -
        (f (expMap (E := E) q (ℓ • w : E)) - f (expMap (E := E) q ((0 : ℝ) • w : E))) / ℓ| ≤
      2 * ∫⁻ s in Ioo 0 ℓ, ENNReal.ofReal |⟪rhess E f (expMap (E := E) q (s • w : E))
        (dExp q (s • w) w), dExp q (s • w) w⟫| :=
  (ofReal_abs_deriv_sub_slope_le hf q w hℓ ht).trans
    (le_mul_of_one_le_left (zero_le) one_le_two)

/-- `∫_0^ℓ |∇²f(γ̇, γ̇)| ≤ ∫_0^ℓ |∇²f|_HS(γ)` along a unit-speed geodesic. -/
theorem lintegral_abs_inner_rhess_le_hessNormE (f : M → ℝ) (q : M) {w : E}
    (hw : @norm (TangentSpace 𝓘(ℝ, E) q) _ w = 1) (ℓ : ℝ) :
    ∫⁻ s in Ioo 0 ℓ, ENNReal.ofReal |⟪rhess E f (expMap (E := E) q (s • w : E))
        (dExp q (s • w) w), dExp q (s • w) w⟫| ≤
      ∫⁻ s in Ioo 0 ℓ, hessNormE E f (expMap (E := E) q (s • w : E)) :=
  lintegral_mono fun s ↦ ofReal_abs_inner_rhess_le f
    ((norm_dExp_smul_self (mem_geodesicDomain_of_complete q w s)).trans hw)

/-- **One-geodesic estimate (item (f))**: for a unit vector `w ∈ T_qM`, `γ(s) = exp_q(s w)`,
`f ∈ C^∞(M)`, `ℓ > 0`, `0 ≤ t ≤ ℓ`:
`|(f∘γ)′(t) − (f(γ ℓ) − f(γ 0))/ℓ| ≤ 2 ∫_0^ℓ |∇²f(γ̇, γ̇)| ≤ 2 ∫_0^ℓ |∇²f|_HS(γ)`. -/
theorem ofReal_abs_deriv_sub_slope_le_hessNormE {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (q : M) {w : E}
    (hw : @norm (TangentSpace 𝓘(ℝ, E) q) _ w = 1) {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Icc 0 ℓ) :
    ENNReal.ofReal |deriv (fun s : ℝ ↦ f (expMap (E := E) q (s • w : E))) t -
        (f (expMap (E := E) q (ℓ • w : E)) - f (expMap (E := E) q ((0 : ℝ) • w : E))) / ℓ| ≤
      2 * ∫⁻ s in Ioo 0 ℓ, hessNormE E f (expMap (E := E) q (s • w : E)) :=
  (ofReal_abs_deriv_sub_slope_le_two_mul hf q w hℓ ht).trans
    (mul_le_mul_right (lintegral_abs_inner_rhess_le_hessNormE f q hw ℓ) 2)

end Geodesic

section UnitBundle

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The unit-speed geodesic `γ_w(s) = exp_{π w}(s w)` with `γ_w(0) = π w`, `γ̇_w(0) = w`. -/
def UnitTangentBundle.geodesic (w : UnitTangentBundle n M) (s : ℝ) : M :=
  expMap (E := 𝔼 n) w.proj (s • w.val.2 : 𝔼 n)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Item (f) on `SM`**: for `w ∈ SM`, `f ∈ C^∞(M)`, `ℓ > 0`, `0 ≤ t ≤ ℓ`:
`|(f∘γ_w)′(t) − (f(γ_w ℓ) − f(γ_w 0))/ℓ| ≤ 2 ∫_0^ℓ |∇²f|_HS(γ_w)`. -/
theorem UnitTangentBundle.ofReal_abs_deriv_sub_slope_le_hessNormE {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (w : UnitTangentBundle n M) {ℓ t : ℝ} (hℓ : 0 < ℓ)
    (ht : t ∈ Icc 0 ℓ) :
    ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
        (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ≤
      2 * ∫⁻ s in Ioo 0 ℓ, hessNormE (𝔼 n) f (w.geodesic s) :=
  RicciGeometry.ofReal_abs_deriv_sub_slope_le_hessNormE hf w.proj w.norm_val hℓ ht

end UnitBundle

end RicciGeometry
