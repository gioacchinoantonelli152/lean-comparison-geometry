module

public import RicciGeometry.Analysis.MoserAbstractGlobal
public import RicciGeometry.Analysis.MoserWeakStep

/-!
# Theorem 15.14 for the strong class `H^{1,2}_loc`

* `le_moser_H12_lintegral`: the ess-sup form of the Moser bound, with the lintegral average, for
  `u ≥ 0` a.e. in the strong class on an open `Ω ⊇ B_R(p)`, `Δu ≥ -λu` weakly on `Ω`:
  `ess sup_{B_{R/2}(p)} u ≤ C(n,θ,A,B) ((|B_R|⁻¹ ∫⁻_{B_R} u^θ)^{1/θ})`, constant of `le_moser_theta`;
* `le_moser_H12`: the same in the form `eLpNorm u ∞ ≤ C |B_R|^{-1/θ} ‖u‖_{L^θ(B_R)}`, for
  `u ∈ L²(B_R)` in the strong class.

Assembly of `mw_step` (the `hstep` family) with `le_moser_theta_abstract_global`: balls centred at a
countable cover of `B_{R/2}(p)` of radius `r = R / 2^N` (`N = moserScaleExp A B`), the doubling
estimate of `le_moser_theta`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 15.14 for the strong class, ess-sup form with the lintegral average**: see the module
docstring.  `Ω ⊇ B_R(p)` open carries the class, the subsolution and the sign. -/
theorem le_moser_H12_lintegral (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {Ω : Set M} (hΩ : IsOpen Ω)
    (hGΩ : eball p (ENNReal.ofReal R) ⊆ Ω) {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hu : IsH12LocLimit μ Ω u V)
    (hum : AEStronglyMeasurable u (μ.restrict Ω))
    (hVm : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω))
    (hu0 : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ u x) {lam : ℝ} (hlam : 0 ≤ lam) (hB : lam * R ^ 2 ≤ B)
    (hs : IsWeakSubsolution (n := n) μ Ω u lam) {θ : ℝ} (hθ : 0 < θ)
    (hL2 : θ < 2 → ∫⁻ x in eball p (ENNReal.ofReal R), ENNReal.ofReal (u x) ^ (2 : ℝ) ∂μ ≠ ⊤) :
    essSup (fun x ↦ ENNReal.ofReal (u x)) (μ.restrict (eball p (ENNReal.ofReal (R / 2)))) ≤
      ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
        ((μ (eball p (ENNReal.ofReal R)))⁻¹ *
          ∫⁻ x in eball p (ENNReal.ofReal R), ENNReal.ofReal (u x) ^ θ ∂μ) ^ (1 / θ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  set G := eball p (ENNReal.ofReal R) with hG
  set E := eball p (ENNReal.ofReal (R / 2)) with hE
  have hGm : MeasurableSet G := isOpen_eball.measurableSet
  have hEm : MeasurableSet E := isOpen_eball.measurableSet
  set N := moserScaleExp A B with hN
  set D := moserDoublingBound n A with hD
  have hD0 : 0 ≤ D := moserDoublingBound_nonneg n A
  have hA0 : 0 ≤ A := by nlinarith [sq_nonneg R]
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  set P : ℝ := 2 ^ N with hP
  have hPN : A + B + 1 < P := by
    have h1 : (N : ℝ) < P := by rw [hP]; exact_mod_cast Nat.lt_two_pow_self
    have h2 : A + B ≤ (⌈A + B⌉₊ : ℝ) := Nat.le_ceil _
    have : (N : ℝ) = ⌈A + B⌉₊ + 1 := by rw [hN, moserScaleExp]; push_cast; ring
    linarith
  have hP1 : 1 < P := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP0 : 0 < P := by linarith
  set r : ℝ := R / P with hr
  have hr0 : 0 < r := div_pos hR hP0
  have hrR : r * P = R := by rw [hr]; field_simp
  have hr2 : r ≤ R / 2 := by
    have hN1 : 1 ≤ N := by simp [hN, moserScaleExp]
    have : (2 : ℝ) ≤ P := by
      rw [hP]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN1
    rw [hr, div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
  have hrP2 : k * r ^ 2 = (k * R ^ 2) / P ^ 2 := by rw [hr]; field_simp
  have hkr : -1 ≤ k * r ^ 2 := by
    rw [hrP2, le_div_iff₀ (by positivity)]; nlinarith
  have hlamr : lam * r ^ 2 ≤ 1 := by
    have : lam * r ^ 2 = (lam * R ^ 2) / P ^ 2 := by rw [hr]; field_simp
    rw [this, div_le_one (by positivity)]; nlinarith
  -- countable cover of `E` by the balls `B_{r/2}(y)`, `y ∈ E`
  obtain ⟨t, htE, htc, hEt⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y : M ↦ eball y (ENNReal.ofReal (r / 2))) (s := E) fun y _ ↦
      mem_nhdsWithin_of_mem_nhds (isOpen_eball.mem_nhds
        (mem_eball_self (ENNReal.ofReal_pos.2 (by positivity))))
  have : Countable t := htc.to_subtype
  set S : t → ℝ → Set M := fun i s ↦ eball (i : M) (ENNReal.ofReal s) with hSd
  have hS : ∀ i s s', s ≤ s' → S i s ⊆ S i s' := fun i s s' h ↦
    eball_subset_eball (ENNReal.ofReal_le_ofReal h)
  have hcover : E ⊆ ⋃ i, S i (r / 2) := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hEt hy)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
  have hsub : ∀ i, S i r ⊆ G := fun i ↦
    eball_ofReal_subset_of_edist_lt (a := r) (d := R / 2) (b := R) hr0.le (by positivity)
      (mem_eball.1 (htE i.2)) (by linarith)
  have hGT : μ G ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hV0 : ∀ i, μ (S i r) ≠ 0 := fun i ↦ (measure_eball_pos hμ (i : M) hr0).ne'
  have hdbl : ∀ i, μ G ≤ ENNReal.ofReal (moserDoublingBound n A) ^ (moserScaleExp A B + 1) *
      μ (S i r) := by
    intro i
    set y : M := (↑i : M) with hydef
    have hy : y ∈ E := htE i.2
    have hdbl : ∀ j ≤ N + 1, μ (eball y (ENNReal.ofReal (2 ^ j * r))) ≤
        ENNReal.ofReal D ^ j * μ (eball y (ENNReal.ofReal r)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hjN : j ≤ N := by omega
        have h2j : 2 ^ j * r ≤ R := by
          calc 2 ^ j * r ≤ 2 ^ N * r :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjN) hr0.le
            _ = R := by rw [← hP, mul_comm]; exact hrR
        have hpos : 0 < 2 ^ j * r := by positivity
        have h1 := measure_eball_two_mul_le_of_connected hn hk hRic hμ y hpos h2j
        have hc : ENNReal.ofReal (doublingConst n k R) ≤ ENNReal.ofReal D :=
          ENNReal.ofReal_le_ofReal (doublingConst_le_moserDoublingBound n hA)
        have e : ENNReal.ofReal (2 ^ (j + 1) * r) = ENNReal.ofReal (2 * (2 ^ j * r)) := by
          congr 1; ring
        calc μ (eball y (ENNReal.ofReal (2 ^ (j + 1) * r)))
            = μ (eball y (ENNReal.ofReal (2 * (2 ^ j * r)))) := by rw [e]
          _ ≤ ENNReal.ofReal (doublingConst n k R) * μ (eball y (ENNReal.ofReal (2 ^ j * r))) := h1
          _ ≤ ENNReal.ofReal D * (ENNReal.ofReal D ^ j * μ (eball y (ENNReal.ofReal r))) :=
              mul_le_mul' hc (ih (by omega))
          _ = ENNReal.ofReal D ^ (j + 1) * μ (eball y (ENNReal.ofReal r)) := by
              rw [pow_succ]; ring
    have hbig := hdbl (N + 1) le_rfl
    have e2 : (2 : ℝ) ^ (N + 1) * r = 2 * R := by rw [pow_succ, ← hP, ← hrR]; ring
    rw [e2] at hbig
    have hsub2 : G ⊆ eball y (ENNReal.ofReal (2 * R)) :=
      eball_ofReal_subset_of_edist_lt (a := R) (d := R / 2) (b := 2 * R) hR.le (by positivity)
        (by rw [edist_comm]; exact mem_eball.1 hy) (by linarith)
    exact (measure_mono hsub2).trans hbig
  have hstep := fun i : t ↦ mw_step hn hk hRic hμ hΩ hu hum hVm hVn hu0 hlam hs
    (y := (i : M)) hr0 hkr hlamr ((hsub i).trans hGΩ)
  -- the globally measurable replacement `f'`
  set f : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u x) with hf
  set f' : M → ℝ≥0∞ := G.indicator f with hf'
  have hfG : AEMeasurable f (μ.restrict G) :=
    (hum.mono_measure (Measure.restrict_mono hGΩ le_rfl)).aemeasurable.ennreal_ofReal
  have hf'm : AEMeasurable f' μ := (aemeasurable_indicator_iff hGm).2 hfG
  have hconv : ∀ (T : Set M), MeasurableSet T → T ⊆ G → ∀ γ : ℝ,
      ∫⁻ x in T, f' x ^ γ ∂μ = ∫⁻ x in T, f x ^ γ ∂μ := fun T hTm hT γ ↦
    setLIntegral_congr_fun hTm fun x hx ↦ by simp only [hf', indicator_of_mem (hT hx)]
  have hmain := le_moser_theta_abstract_global n (μ := μ) (S := S) hS hf'm hr0 (E := E) (G := G)
    (A := A) (B := B) hcover hsub hGT hV0 hdbl
    (f := f') (fun i ρ σ β h1 h2 h3 h4 ↦ by
      have hρr : ρ ≤ r := (h2.trans h3).le
      have hσr : σ ≤ r := h3.le
      have hSρ : S i ρ ⊆ G := (hS i _ _ hρr).trans (hsub i)
      have hSσ : S i σ ⊆ G := (hS i _ _ hσr).trans (hsub i)
      rw [hconv _ isOpen_eball.measurableSet hSρ, hconv _ isOpen_eball.measurableSet hSσ]
      exact hstep i ρ σ β h1 h2 h3 h4) hθ
    (fun h ↦ by rw [hconv G hGm subset_rfl]; exact hL2 h)
  rw [hconv G hGm subset_rfl] at hmain
  refine le_trans (le_of_eq (essSup_congr_ae ?_)) hmain
  exact (ae_restrict_iff' hEm).2 (Eventually.of_forall fun x hx ↦
    (indicator_of_mem (eball_subset_eball (ENNReal.ofReal_le_ofReal
      (by linarith : R / 2 ≤ R)) hx) f).symm)

/-- **Theorem 15.14 for the strong class (S-H)**: `u ∈ L²(B_R(p))` in `H^{1,2}_loc(B_R(p))` with
gradient `V`, `u ≥ 0` a.e. on `B_R(p)`, `Δu ≥ -λu` weakly on `B_R(p)`:
`‖u‖_{L^∞(B_{R/2}(p))} ≤ C(n,θ,A,B) |B_R|^{-1/θ} ‖u‖_{L^θ(B_R)}`, with the constant of
`le_moser_theta`.  The measurability of the pairings of `V` and of `‖V‖` are the (conditional)
side hypotheses of the weak Caccioppoli argument. -/
theorem le_moser_H12 (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hu : IsH12LocLimit μ (eball p (ENNReal.ofReal R)) u V)
    (hL2 : MemLp u 2 (μ.restrict (eball p (ENNReal.ofReal R))))
    (hVm : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x,
      IsTestFieldOn (eball p (ENNReal.ofReal R)) X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict (eball p (ENNReal.ofReal R))))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict (eball p (ENNReal.ofReal R))))
    (hu0 : ∀ᵐ x ∂(μ.restrict (eball p (ENNReal.ofReal R))), 0 ≤ u x)
    {lam : ℝ} (hlam : 0 ≤ lam) (hB : lam * R ^ 2 ≤ B)
    (hs : IsWeakSubsolution (n := n) μ (eball p (ENNReal.ofReal R)) u lam)
    {θ : ℝ} (hθ : 0 < θ) :
    eLpNorm u ∞ (μ.restrict (eball p (ENNReal.ofReal (R / 2)))) ≤
      ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
        (μ (eball p (ENNReal.ofReal R)))⁻¹ ^ (1 / θ) *
          eLpNorm u (ENNReal.ofReal θ) (μ.restrict (eball p (ENNReal.ofReal R))) := by
  set G := eball p (ENNReal.ofReal R) with hG
  have hGo : IsOpen G := isOpen_eball
  have hGm : MeasurableSet G := hGo.measurableSet
  have hmain := le_moser_H12_lintegral hn hk hRic hμ hR hA hGo (subset_refl G) hu
    hL2.aestronglyMeasurable hVm hVn hu0 hlam hB hs hθ (fun h2 ↦ by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) hL2.eLpNorm_lt_top
      simp only [ENNReal.toReal_ofNat] at h
      refine ne_top_of_le_ne_top h.ne (setLIntegral_mono' hGm fun x _ ↦ ?_)
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hθ' : (ENNReal.ofReal θ).toReal = θ := ENNReal.toReal_ofReal hθ.le
  have hnorm : eLpNorm u (ENNReal.ofReal θ) (μ.restrict G) =
      (∫⁻ x in G, ENNReal.ofReal (u x) ^ θ ∂μ) ^ (1 / θ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hθ) ENNReal.ofReal_ne_top
      hL2.aestronglyMeasurable, hθ']
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hu0] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx]
  have hE : eLpNorm u ∞ (μ.restrict (eball p (ENNReal.ofReal (R / 2)))) =
      essSup (fun x ↦ ENNReal.ofReal (u x))
        (μ.restrict (eball p (ENNReal.ofReal (R / 2)))) := by
    have hsub : eball p (ENNReal.ofReal (R / 2)) ⊆ G :=
      eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
    rw [eLpNorm_exponent_top (hL2.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hsub le_rfl)), eLpNormEssSup_eq_essSup_enorm]
    refine essSup_congr_ae ?_
    have hu0' : ∀ᵐ x ∂(μ.restrict (eball p (ENNReal.ofReal (R / 2)))), 0 ≤ u x :=
      ae_restrict_of_ae_restrict_of_subset hsub hu0
    filter_upwards [hu0'] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx]
  rw [hE, hnorm, mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact hmain

end RicciGeometry
