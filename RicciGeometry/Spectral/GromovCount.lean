module

public import RicciGeometry.Spectral.MinMaxBasic
public import RicciGeometry.Analysis.PoincareTwo
public import RicciGeometry.Comparison.SeparatedNetScale

/-!
# The counting core of the Gromov estimate (proof of Theorem 5.16(1))

Lecture notes, pp. 29–30. If a `(j+1)`-dimensional space
`V` of smooth functions has Rayleigh quotients `∫ |∇f|² ≤ Λ ∫ f²`, and `M` is covered by at most `j`
balls `B_r(y)`, `y ∈ s`, with overlap at most `K` of the balls `B_{2r}(y)`, then
`1 ≤ 2 segConst (n−1) (k r²) r² K Λ`.

The proof: the linear map `V → (s → ℝ)`, `f ↦ (∫_{B_r(y)} f)_y`, has a nonzero kernel element `f`;
the zero-mean `L²` Poincaré inequality on each ball, the cover and the overlap bound give
`∫ f² ≤ 2 segConst r² K ∫ |∇f|² ≤ 2 segConst r² K Λ ∫ f²`, and `∫ f² > 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Count

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- The ball-average functional `f ↦ (∫_{B_r(y)} f)_{y ∈ s}` restricted to the continuous
functions in `V`, as a linear map `V → (s → ℝ)`. -/
def ballIntegralMap [CompactSpace M] {μ : Measure M} [IsFiniteMeasure μ] (V : Submodule ℝ (M → ℝ))
    (hV : ∀ f ∈ V, Continuous f) (s : Finset M) (r : ℝ≥0∞) : V →ₗ[ℝ] (s → ℝ) where
  toFun f := fun y ↦ ∫ x in eball (y : M) r, (f : M → ℝ) x ∂μ
  map_add' f g := by
    ext y
    have hf : IntegrableOn (f : M → ℝ) (eball (y : M) r) μ :=
      ((hV _ f.2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have hg : IntegrableOn (g : M → ℝ) (eball (y : M) r) μ :=
      ((hV _ g.2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    simp only [Submodule.coe_add, Pi.add_apply]
    exact integral_add hf hg
  map_smul' c f := by
    ext y
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

open scoped Classical in
/-- **Counting core.** Let `M` be compact and connected, `n ≥ 1`, `Ric ≥ (n − 1)k`, `k ≤ 0`, `μ`
the Riemannian volume. If `V` is a `(j+1)`-dimensional space of smooth functions with
`∫ |∇f|² ≤ Λ ∫ f²` for all `f ∈ V`, and `s` is a finset of at most `j` points whose `r`-balls cover
`M` with overlap at most `K` of the `2r`-balls, then `1 ≤ 2 segConst (n−1) (k r²) r² K Λ`. -/
theorem one_le_of_rayleigh_of_cover [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {j : ℕ} {Λ : ℝ} {V : Submodule ℝ (M → ℝ)}
    (hV : Module.finrank ℝ V = j + 1) (hsm : ∀ f ∈ V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f)
    (hray : ∀ f ∈ V, ∫ z, ‖rgrad (E := 𝔼 n) f z‖ ^ 2 ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ)
    {r K : ℝ} (s : Finset M) (hr : 0 < r) (hs : s.card ≤ j)
    (hcov : ∀ x : M, ∃ y ∈ s, x ∈ eball y (ENNReal.ofReal r))
    (hK : ∀ x : M, ((s.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * r))).card : ℝ) ≤ K) :
    1 ≤ 2 * segConst (n - 1) (k * r ^ 2) * r ^ 2 * K * Λ := by
  classical
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : IsFiniteMeasure μ := inferInstance
  have hVc : ∀ f ∈ V, Continuous f := fun f hf ↦ (hsm f hf).continuous
  -- the kernel element
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by rw [hV]; omega)
  have hlt : Module.finrank ℝ (s → ℝ) < Module.finrank ℝ V := by
    rw [hV, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := ballIntegralMap (μ := μ) V hVc s
    (ENNReal.ofReal r)) hlt
  obtain ⟨v, hvker, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hvz : ∀ y ∈ s, ∫ x in eball y (ENNReal.ofReal r), (v : M → ℝ) x ∂μ = 0 := fun y hy ↦
    congr_fun (LinearMap.mem_ker.1 hvker) ⟨y, hy⟩
  set f : M → ℝ := (v : M → ℝ) with hf
  have hfm : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f := hsm f v.2
  have hf0 : f ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 hf0
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK x0)
  set I := ∫ z, f z ^ 2 ∂μ with hI
  have hIpos : 0 < I := integral_sq_pos_of_ne_zero hμ hfm.continuous hf0
  have hgm : Measurable fun x ↦ ENNReal.ofReal (‖rgrad (E := 𝔼 n) f x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm_rgrad hfm).pow 2).measurable
  set P := 2 * segConst (n - 1) (k * r ^ 2) * r ^ 2 with hP
  have hP0 : 0 ≤ P := by
    have := segConst_pos (n - 1) (k * r ^ 2)
    positivity
  -- chain of inequalities
  have h1 : ENNReal.ofReal I ≤ ∑ y ∈ s, ∫⁻ x in eball y (ENNReal.ofReal r),
      ENNReal.ofReal (f x ^ 2) ∂μ := by
    rw [hI, ofReal_integral_sq_eq_lintegral hfm.continuous]
    calc ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ
        = ∫⁻ x in univ, ENNReal.ofReal (f x ^ 2) ∂μ := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in ⋃ y : s, eball (y : M) (ENNReal.ofReal r), ENNReal.ofReal (f x ^ 2) ∂μ := by
          refine lintegral_mono_set fun x _ ↦ ?_
          obtain ⟨y, hy, hxy⟩ := hcov x
          exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
      _ ≤ ∑' y : s, ∫⁻ x in eball (y : M) (ENNReal.ofReal r), ENNReal.ofReal (f x ^ 2) ∂μ :=
          lintegral_iUnion_le _ _
      _ = ∑ y ∈ s, ∫⁻ x in eball y (ENNReal.ofReal r), ENNReal.ofReal (f x ^ 2) ∂μ := by
          rw [tsum_fintype]; exact Finset.sum_coe_sort s fun y ↦ ∫⁻ x in eball y (ENNReal.ofReal r),
            ENNReal.ofReal (f x ^ 2) ∂μ
  have h2 : ∑ y ∈ s, ∫⁻ x in eball y (ENNReal.ofReal r), ENNReal.ofReal (f x ^ 2) ∂μ ≤
      ∑ y ∈ s, ENNReal.ofReal P * ∫⁻ x in eball y (ENNReal.ofReal (2 * r)),
        ENNReal.ofReal (‖rgrad (E := 𝔼 n) f x‖ ^ 2) ∂μ :=
    Finset.sum_le_sum fun y _ ↦
      lintegral_sq_le_of_integral_eq_zero hn hk hRic hμ hfm y hr (hvz y ‹_›)
  have h3 : ∑ y ∈ s, ENNReal.ofReal P * ∫⁻ x in eball y (ENNReal.ofReal (2 * r)),
        ENNReal.ofReal (‖rgrad (E := 𝔼 n) f x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal P * (ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (‖rgrad (E := 𝔼 n) f x‖ ^ 2) ∂μ) := by
    rw [← Finset.mul_sum]
    gcongr
    exact sum_setLIntegral_eball_le_of_overlap s hgm hK
  have hgrad : ∫⁻ x, ENNReal.ofReal (‖rgrad (E := 𝔼 n) f x‖ ^ 2) ∂μ =
      ENNReal.ofReal (∫ z, ‖rgrad (E := 𝔼 n) f z‖ ^ 2 ∂μ) :=
    (ofReal_integral_sq_eq_lintegral (continuous_norm_rgrad hfm)).symm
  have h4 : ENNReal.ofReal I ≤ ENNReal.ofReal (P * K * (Λ * I)) := by
    refine (h1.trans (h2.trans h3)).trans ?_
    rw [hgrad, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul hP0]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hray f v.2
    have hPK : 0 ≤ P * K := mul_nonneg hP0 hK0
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left this hPK
  have h5 : I ≤ P * K * (Λ * I) := by
    rcases (ENNReal.ofReal_le_ofReal_iff' ).1 h4 with h | h
    · exact h
    · exact absurd h (not_le.2 hIpos)
  have h6 : 1 * I ≤ (P * K * Λ) * I := by nlinarith
  have := le_of_mul_le_mul_right h6 hIpos
  simpa [hP, mul_assoc] using this

end Count

end RicciGeometry
