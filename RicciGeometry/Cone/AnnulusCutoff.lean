module

public import RicciGeometry.Cone.AnnulusRadial
public import RicciGeometry.Cone.AnnulusEnergy

/-!
# Radial test functions for the annulus (proof of Proposition 18.8, (II))

Lecture notes, proof of Proposition 18.8, p. 123, display (II), in the radial-test-function form:
for every compact `K` inside the open annulus `Ω = {a < d_p < b}` there is a
radial Lipschitz test function `R = ρ ∘ d_p` with `0 ≤ R ≤ 1`, `R = 1` on `K`, support in `Ω`,
and `−T(R) = 2n ∫R + ∫ ⟪∇d_p², ∇R⟫ ≤ 4K₃₅`, where `K₃₅` bounds `|n|B_s| − s P(s)|` on `(0, b]`
(this is `(35)`, `K₃₅ = Cδ`).

* `exists_radial_profile` — the one-dimensional profile `ρ` (`C¹`, values in `[0, 1]`, equal to
  `1` on `[α, β]`, supported in `[a', b'] ⊂ (a, b)`, total variation `≤ 2`);
* `exists_annulus_radial_test` — the test functions `R`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **The radial profile.** For `a < α ≤ β < b` there is `ρ` of class `C¹` with values in `[0, 1]`,
`ρ = 1` on `[α, β]`, vanishing outside some `[a', b'] ⊂ (a, b)`, and `∫_{(c, d]} |ρ'| ≤ 2` for all
`c ≤ d`. -/
theorem exists_radial_profile {a b α β : ℝ} (haα : a < α) (hαβ : α ≤ β) (hβb : β < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ 1 ρ ∧ (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧ (∀ t ∈ Icc α β, ρ t = 1) ∧
      ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧ (∀ t, ρ t ≠ 0 → t ∈ Icc a' b') ∧
        ∀ c d, c ≤ d → ∫ t in Ioc c d, |deriv ρ t| ≤ 2 := by
  set τ := min (α - a) (b - β) / 2 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; exact half_pos (lt_min (by linarith) (by linarith))
  have hτ1 : 2 * τ ≤ α - a := by rw [hτ]; linarith [min_le_left (α - a) (b - β)]
  have hτ2 : 2 * τ ≤ b - β := by rw [hτ]; linarith [min_le_right (α - a) (b - β)]
  set s := Real.smoothTransition with hs
  set f₁ : ℝ → ℝ := fun t ↦ s ((t - a) / τ - 1) with hf₁
  set f₂ : ℝ → ℝ := fun t ↦ s ((b - t) / τ - 1) with hf₂
  have hsd : ContDiff ℝ 1 s := Real.smoothTransition.contDiff
  have hs' : Continuous (deriv s) := hsd.continuous_deriv le_rfl
  have hs'0 : ∀ x, 0 ≤ deriv s x := fun x ↦ Real.smoothTransition.monotone.deriv_nonneg
  have hd₁ : ∀ t, HasDerivAt f₁ (deriv s ((t - a) / τ - 1) * (1 / τ)) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) / τ - 1) (1 / τ) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const τ |>.sub_const 1
    exact (hsd.differentiable one_ne_zero _).hasDerivAt.comp t h1
  have hd₂ : ∀ t, HasDerivAt f₂ (deriv s ((b - t) / τ - 1) * (-1 / τ)) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (b - t) / τ - 1) (-1 / τ) t := by
      simpa using ((hasDerivAt_id t).const_sub b).div_const τ |>.sub_const 1
    exact (hsd.differentiable one_ne_zero _).hasDerivAt.comp t h1
  have hρd : ∀ t, HasDerivAt (fun t ↦ f₁ t * f₂ t)
      (deriv s ((t - a) / τ - 1) * (1 / τ) * f₂ t +
        f₁ t * (deriv s ((b - t) / τ - 1) * (-1 / τ))) t := fun t ↦ (hd₁ t).mul (hd₂ t)
  have hρc : ContDiff ℝ 1 (fun t ↦ f₁ t * f₂ t) := by
    have h1 : ContDiff ℝ 1 f₁ := hsd.comp ((contDiff_id.sub contDiff_const).div_const τ
      |>.sub contDiff_const)
    have h2 : ContDiff ℝ 1 f₂ := hsd.comp ((contDiff_const.sub contDiff_id).div_const τ
      |>.sub contDiff_const)
    exact h1.mul h2
  have hs01 : ∀ x, 0 ≤ s x ∧ s x ≤ 1 := fun x ↦
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨fun t ↦ f₁ t * f₂ t, hρc, fun t ↦ ⟨mul_nonneg (hs01 _).1 (hs01 _).1,
    by nlinarith [hs01 ((t - a) / τ - 1), hs01 ((b - t) / τ - 1)]⟩, fun t ht ↦ ?_, a + τ, b - τ,
    by linarith, by linarith, by linarith, fun t ht ↦ ?_, fun c d hcd ↦ ?_⟩
  · have e1 : f₁ t = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hτ0]; linarith [ht.1])
    have e2 : f₂ t = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hτ0]; linarith [ht.2])
    simp only [e1, e2, mul_one]
  · constructor
    · by_contra h
      apply ht
      have : f₁ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hτ0]; linarith)
      simp [this]
    · by_contra h
      apply ht
      have : f₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hτ0]; linarith)
      simp [this]
  · have hderiv : ∀ t, deriv (fun t ↦ f₁ t * f₂ t) t =
        deriv s ((t - a) / τ - 1) * (1 / τ) * f₂ t +
          f₁ t * (deriv s ((b - t) / τ - 1) * (-1 / τ)) := fun t ↦ (hρd t).deriv
    have hbound : ∀ t, |deriv (fun t ↦ f₁ t * f₂ t) t| ≤
        deriv s ((t - a) / τ - 1) * (1 / τ) + -(deriv s ((b - t) / τ - 1) * (-1 / τ)) := by
      intro t
      rw [hderiv]
      have h1 := hs'0 ((t - a) / τ - 1)
      have h2 := hs'0 ((b - t) / τ - 1)
      have hτi : 0 < 1 / τ := by positivity
      set A := deriv s ((t - a) / τ - 1) * (1 / τ) with hA
      set B := deriv s ((b - t) / τ - 1) * (1 / τ) with hB
      have hA0 : 0 ≤ A := mul_nonneg h1 hτi.le
      have hB0 : 0 ≤ B := mul_nonneg h2 hτi.le
      have e1 : deriv s ((t - a) / τ - 1) * (1 / τ) * f₂ t +
          f₁ t * (deriv s ((b - t) / τ - 1) * (-1 / τ)) = A * f₂ t - f₁ t * B := by
        rw [hA, hB]; ring
      have e2 : -(deriv s ((b - t) / τ - 1) * (-1 / τ)) = B := by rw [hB]; ring
      rw [e1, e2, abs_le]
      have h3 := hs01 ((b - t) / τ - 1)
      have h4 := hs01 ((t - a) / τ - 1)
      constructor <;> nlinarith [mul_nonneg hA0 h3.1, mul_nonneg hB0 h4.1,
        mul_le_mul_of_nonneg_left h3.2 hA0, mul_le_mul_of_nonneg_left h4.2 hB0]
    have hc₁ : Continuous fun t ↦ deriv s ((t - a) / τ - 1) * (1 / τ) :=
      (hs'.comp ((continuous_id.sub continuous_const).div_const τ |>.sub continuous_const)).mul
        continuous_const
    have hc₂ : Continuous fun t ↦ deriv s ((b - t) / τ - 1) * (-1 / τ) :=
      (hs'.comp ((continuous_const.sub continuous_id).div_const τ |>.sub continuous_const)).mul
        continuous_const
    have hI : ∫ t in Ioc c d, |deriv (fun t ↦ f₁ t * f₂ t) t| ≤
        ∫ t in Ioc c d, (deriv s ((t - a) / τ - 1) * (1 / τ) +
          -(deriv s ((b - t) / τ - 1) * (-1 / τ))) :=
      setIntegral_mono_on (((hρc.continuous_deriv le_rfl).abs).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) ((hc₁.add hc₂.neg).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun t _ ↦ hbound t
    rw [integral_add (g := fun t ↦ -(deriv s ((b - t) / τ - 1) * (-1 / τ)))
      (hc₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hc₂.neg.integrableOn_Icc.mono_set Ioc_subset_Icc_self), integral_neg,
      ← intervalIntegral.integral_of_le hcd, ← intervalIntegral.integral_of_le hcd,
      ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd₁ t)
        (hc₁.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd₂ t)
        (hc₂.intervalIntegrable _ _)] at hI
    have := hs01 ((d - a) / τ - 1)
    have := hs01 ((c - a) / τ - 1)
    have := hs01 ((b - d) / τ - 1)
    have := hs01 ((b - c) / τ - 1)
    simp only [hf₁, hf₂] at hI
    rw [← intervalIntegral.integral_of_le hcd]
    linarith

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {p : M}
  {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- **Radial test functions** (II): if `|n|B_s(p)| − s P(s)| ≤ K` for `0 < s ≤ b`, then for every
compact `K' ⊆ Ω = {a < d_p < b}` there is a Lipschitz test function `R` on `Ω` with `0 ≤ R ≤ 1`,
`R = 1` on `K'` and `−T(R) ≤ 4K`. -/
theorem exists_annulus_radial_test (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {K : ℝ}
    (hE : ∀ s, 0 < s → s ≤ b →
      |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ K) :
    ∀ K' : Set M, IsCompact K' → K' ⊆ openAnnulus p a b → ∃ R : M → ℝ,
      IsLipTestOn (openAnnulus p a b) R ∧ (∀ y, 0 ≤ R y ∧ R y ≤ 1) ∧ (∀ y ∈ K', R y = 1) ∧
        -annulusT (m + 1) μ p R ≤ 4 * K := by
  intro K' hK' hK'Ω
  have hb : 0 < b := ha.trans hab
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hE b hb le_rfl)
  rcases K'.eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ ↦ 0, ⟨⟨0, LipschitzWith.const 0⟩, HasCompactSupport.zero, by simp⟩,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [he], ?_⟩
    have h0 : annulusT (m + 1) μ p (fun _ : M ↦ (0 : ℝ)) = 0 := by
      unfold annulusT
      simp only [integral_zero, mul_zero, neg_zero, zero_sub, neg_eq_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      simp [rgrad_eq_zero_of_notMem_tsupport (f := fun _ : M ↦ (0 : ℝ)) (by simp)]
    rw [h0]; linarith
  obtain ⟨y₀, hy₀, hmin⟩ := hK'.exists_isMinOn hne (continuous_distFn p).continuousOn
  obtain ⟨y₁, hy₁, hmax⟩ := hK'.exists_isMaxOn hne (continuous_distFn p).continuousOn
  have hα : a < distFn p y₀ := (hK'Ω hy₀).1
  have hβ : distFn p y₁ < b := (hK'Ω hy₁).2
  have hαβ : distFn p y₀ ≤ distFn p y₁ := isMinOn_iff.1 hmin y₁ hy₁
  obtain ⟨ρ, hρ, hρ01, hρ1, a', b', haa', ha'b', hb'b, hsupp, hvar⟩ :=
    exists_radial_profile hα hαβ hβ
  have hρcs : HasCompactSupport ρ := HasCompactSupport.intro isCompact_Icc fun t ht ↦ by
    by_contra h; exact ht (hsupp t h)
  obtain ⟨Cρ, hCρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hρcs hρ one_ne_zero
  have hRL : LipschitzWith (Cρ * 1) (fun y ↦ ρ (distFn p y)) := hCρ.comp (lipschitzWith_distFn p)
  have hb' : 0 ≤ b' := by linarith
  have hts : tsupport (fun y ↦ ρ (distFn p y)) ⊆ {y | a' ≤ distFn p y ∧ distFn p y ≤ b'} :=
    closure_minimal (fun y hy ↦ hsupp _ hy)
      ((isClosed_le continuous_const (continuous_distFn p)).inter
        (isClosed_le (continuous_distFn p) continuous_const))
  have hcs : HasCompactSupport (fun y ↦ ρ (distFn p y)) :=
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p (r := ENNReal.ofReal b')
      ENNReal.ofReal_ne_top).of_isClosed_subset (isClosed_tsupport _) fun y hy ↦
        (mem_closedEBall_ofReal_iff hb').2 (hts hy).2
  refine ⟨fun y ↦ ρ (distFn p y), ⟨⟨_, hRL⟩, hcs, fun y hy ↦
    ⟨by linarith [(hts hy).1], by linarith [(hts hy).2]⟩⟩, fun y ↦ hρ01 _,
    fun y hy ↦ hρ1 _ ⟨isMinOn_iff.1 hmin y hy, isMaxOn_iff.1 hmax y hy⟩, ?_⟩
  have hr := abs_integral_radial_le hμ hL hκ hRic hρ (by linarith : 0 < a') ha'b' hb'b hsupp hE
  have hv := hvar 0 b hb.le
  have h2 : 2 * K * ∫ t in Ioc 0 b, |deriv ρ t| ≤ 2 * K * 2 :=
    mul_le_mul_of_nonneg_left hv (by linarith)
  have h3 := le_abs_self (∫ y, ⟪rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y,
    rgrad (E := 𝔼 (m + 1)) (fun z ↦ ρ (distFn p z)) y⟫ ∂μ +
      2 * ((m + 1 : ℕ) : ℝ) * ∫ y, ρ (distFn p y) ∂μ)
  unfold annulusT
  linarith

end RicciGeometry
