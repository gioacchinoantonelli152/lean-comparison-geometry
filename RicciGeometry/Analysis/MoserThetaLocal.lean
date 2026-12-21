module

public import RicciGeometry.Analysis.MoserTheta

/-!
# Theorem 15.14, `0 < θ < 2`, normalized radius, and the combined local statement

* `le_moser_theta_of_lt_two`: Step 5 of the proof of Theorem 15.14 (lecture notes, p. 93) for
  `0 < θ < 2`, pointwise at the centre of the normalized ball `B_r(p)`;
* `le_moser_theta_local`: every `θ > 0`, with the constant `moserThetaConst n θ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem youngC_nonneg {t : ℝ} (ht : t < 1) (ht0 : 0 < t) : 0 ≤ youngC t := by
  unfold youngC
  have : 0 ≤ 2 * (1 - t) := by linarith
  positivity

section Theta

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 15.14, `0 < θ < 2`**, at the centre of a normalized ball. -/
theorem le_moser_theta_of_lt_two (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F) (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamr : lam * r ^ 2 ≤ 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal r), -(lam * F y) ≤ rlap (𝔼 n) F y) :
    F p ≤ iterConst (sobNu n / (θ / 2)) * (youngC (θ / 2) * moserB n ^ (1 / (θ / 2))) *
      2 ^ (sobNu n / (θ / 2)) *
      ((∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ) /
        μ.real (eball p (ENNReal.ofReal r))) ^ (1 / θ) := by
  set t := θ / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t < 1 := by rw [ht]; linarith
  set α := sobNu n / t with hα
  have hα0 : 0 < α := div_pos (by linarith [two_le_sobNu n]) ht0
  have hB0 := moserB_nonneg n
  have hV0 : 0 < μ.real (eball p (ENNReal.ofReal r)) :=
    ENNReal.toReal_pos (measure_eball_pos hμ p hr).ne' (measure_eball_lt_top_of_connected hμ p r)
  set V := μ.real (eball p (ENNReal.ofReal r)) with hV
  set W := (∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ) / V with hW
  have hW0 : 0 ≤ W :=
    div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hFpos x).le _) hV0.le
  have hFc : Continuous F := hF.continuous
  have cθ : Continuous fun x ↦ F x ^ θ := hFc.rpow_const (fun x ↦ Or.inl (hFpos x).ne')
  have c2 : Continuous fun x ↦ F x ^ (2 : ℝ) := hFc.rpow_const (fun x ↦ Or.inl (hFpos x).ne')
  have hiθ := integrableOn_eball_of_continuous hμ cθ p r
  have hK := isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p
    (ENNReal.ofReal_ne_top (r := r))
  obtain ⟨Mb, hMb⟩ := hK.bddAbove_image hFc.continuousOn
  have hsubset : ∀ s, s ≤ r → eball p (ENNReal.ofReal s) ⊆ closedEBall p (ENNReal.ofReal r) :=
    fun s hs ↦ (eball_subset_eball (ENNReal.ofReal_le_ofReal hs)).trans eball_subset_closedEBall
  have hpmem : ∀ s, 0 < s → p ∈ eball p (ENNReal.ofReal s) := fun s hs ↦ by
    rw [mem_eball, edist_self]; exact ENNReal.ofReal_pos.2 hs
  set f : ℝ → ℝ := fun s ↦ sSup (F '' eball p (ENNReal.ofReal s)) with hf
  have hbdd : ∀ s, s ≤ r → BddAbove (F '' eball p (ENNReal.ofReal s)) := fun s hs ↦
    ⟨Mb, fun z ⟨y, hy, hz⟩ ↦ hz ▸ hMb ⟨y, hsubset s hs hy, rfl⟩⟩
  have hFf : ∀ s ≤ r, ∀ y ∈ eball p (ENNReal.ofReal s), F y ≤ f s := fun s hs y hy ↦
    le_csSup (hbdd s hs) ⟨y, hy, rfl⟩
  have hf0 : ∀ s, 0 < s → s ≤ r → 0 ≤ f s := fun s hs hsr ↦
    (hFpos p).le.trans (hFf s hsr p (hpmem s hs))
  have hfM : ∀ s ∈ Ico (r / 2) r, f s ≤ Mb := fun s hs ↦
    csSup_le ⟨F p, p, hpmem s (by linarith [hs.1]), rfl⟩
      (fun z ⟨y, hy, hz⟩ ↦ hz ▸ hMb ⟨y, hsubset s hs.2.le hy, rfl⟩)
  have hkey : ∀ ρ σ, r / 2 ≤ ρ → ρ < σ → σ < r →
      f ρ ≤ f σ / 2 + (youngC t * moserB n ^ (1 / t) * W ^ (1 / θ) * r ^ α) / (σ - ρ) ^ α := by
    intro ρ σ hρ hρσ hσ
    have hρ0 : 0 < ρ := by linarith
    have hσ0 : 0 < σ := by linarith
    have hσρ : 0 < σ - ρ := by linarith
    have hfσ := hf0 σ hσ0 hσ.le
    have hint : ∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ ≤
        f σ ^ (2 - θ) * ∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ := by
      have hiσ := integrableOn_eball_of_continuous hμ cθ p σ
      calc _ ≤ ∫ x in eball p (ENNReal.ofReal σ), f σ ^ (2 - θ) * F x ^ θ ∂μ := by
            refine setIntegral_mono_on (integrableOn_eball_of_continuous hμ c2 p σ)
              (hiσ.const_mul _) measurableSet_eball (fun x hx ↦ ?_)
            have e : F x ^ (2 : ℝ) = F x ^ (2 - θ) * F x ^ θ := by
              rw [← Real.rpow_add (hFpos x)]; congr 1; ring
            rw [e]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hFpos x).le (hFf σ hσ.le x hx) (by linarith))
              (Real.rpow_nonneg (hFpos x).le _)
        _ = f σ ^ (2 - θ) * ∫ x in eball p (ENNReal.ofReal σ), F x ^ θ ∂μ :=
            integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hiθ (Filter.Eventually.of_forall fun x ↦
              Real.rpow_nonneg (hFpos x).le _)
              (Filter.Eventually.of_forall (eball_subset_eball
                (ENNReal.ofReal_le_ofReal hσ.le))))
            (Real.rpow_nonneg hfσ _)
    have hg0 : 0 < r / (σ - ρ) := div_pos hr hσρ
    have hpt : ∀ y ∈ eball p (ENNReal.ofReal ρ),
        F y ≤ f σ / 2 + (youngC t * moserB n ^ (1 / t) * W ^ (1 / θ) * r ^ α) / (σ - ρ) ^ α := by
      intro y hy
      have h1 := le_moser_sup hn hk hRic hμ hr hkr hF hFpos hlam hlamr hρ0.le hρσ hσ
        (fun z hz ↦ hsub z (eball_subset_eball (ENNReal.ofReal_le_ofReal hσ.le) hz)) hy
      have hI0 : 0 ≤ (∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V :=
        div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hFpos x).le _) hV0.le
      have h2 : ((∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V) ^ (1 / 2 : ℝ) ≤
          f σ ^ (1 - t) * W ^ (1 / 2 : ℝ) := by
        calc _ ≤ (f σ ^ (2 - θ) * W) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hI0 (by
                rw [hW, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hint hV0.le)
                (by norm_num)
          _ = f σ ^ (1 - t) * W ^ (1 / 2 : ℝ) := by
              rw [Real.mul_rpow (Real.rpow_nonneg hfσ _) hW0, ← Real.rpow_mul hfσ]
              congr 2; rw [ht]; ring
      have hZ0 : 0 ≤ moserB n * (r / (σ - ρ)) ^ sobNu n * W ^ (1 / 2 : ℝ) := by positivity
      have hZt : (moserB n * (r / (σ - ρ)) ^ sobNu n * W ^ (1 / 2 : ℝ)) ^ (1 / t) =
          moserB n ^ (1 / t) * (r ^ α / (σ - ρ) ^ α) * W ^ (1 / θ) := by
        have e : (1 : ℝ) / 2 * (1 / t) = 1 / θ := by rw [ht]; field_simp
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hW0 _),
          Real.mul_rpow hB0 (Real.rpow_nonneg hg0.le _), ← Real.rpow_mul hg0.le,
          ← Real.rpow_mul hW0, Real.div_rpow hr.le hσρ.le, hα, mul_one_div, e]
      calc F y ≤ moserB n * (r / (σ - ρ)) ^ sobNu n * (f σ ^ (1 - t) * W ^ (1 / 2 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = f σ ^ (1 - t) * (moserB n * (r / (σ - ρ)) ^ sobNu n * W ^ (1 / 2 : ℝ)) := by ring
        _ ≤ f σ / 2 + youngC t * (moserB n * (r / (σ - ρ)) ^ sobNu n * W ^ (1 / 2 : ℝ)) ^ (1 / t) :=
            young_half hfσ hZ0 ht0 ht1
        _ = _ := by rw [hZt]; ring
    exact csSup_le ⟨F p, p, hpmem ρ hρ0, rfl⟩ (fun z ⟨y, hy, hz⟩ ↦ hz ▸ hpt y hy)
  have hA : 0 ≤ youngC t * moserB n ^ (1 / t) * W ^ (1 / θ) * r ^ α := by
    have := youngC_nonneg ht1 ht0
    positivity
  have hit := iter_lemma (f := f) (a := r / 2) (b := r) (M := Mb) (by linarith) hA hα0 hfM hkey
  have hFp : F p ≤ f (r / 2) := hFf (r / 2) (by linarith) p (hpmem _ (by linarith))
  refine hFp.trans (hit.trans (le_of_eq ?_))
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  rw [show r - r / 2 = r / 2 by ring, Real.div_rpow hr.le (by norm_num)]
  field_simp

/-- **Theorem 15.14, every `θ > 0`**, at the centre of a normalized ball. -/
theorem le_moser_theta_local (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F) (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamr : lam * r ^ 2 ≤ 1) {θ : ℝ} (hθ : 0 < θ)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal r), -(lam * F y) ≤ rlap (𝔼 n) F y) :
    F p ≤ moserThetaConst n θ *
      ((∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ) /
        μ.real (eball p (ENNReal.ofReal r))) ^ (1 / θ) := by
  unfold moserThetaConst
  split_ifs with h
  · exact le_moser_theta_of_lt_two hn hk hRic hμ hr hkr hF hFpos hlam hlamr hθ h hsub
  · exact le_moser_theta_of_two_le hn hk hRic hμ hr hkr hF hFpos hlam hlamr (not_lt.1 h) hsub

end Theta

end RicciGeometry
