module

public import RicciGeometry.Analysis.MoserIteration

/-!
# The `L¹` mean-value inequality for positive subsolutions (connected `M`)

* `le_div_rpow_of_le_half_add` (iteration lemma, lecture notes, proof of Theorem 15.14, Step 5):
  if `0 ≤ Φ ≤ C` on `[a, b]` and `Φ(ρ) ≤ Φ(σ)/2 + K/(σ − ρ)^γ` for `a ≤ ρ < σ ≤ b`, then
  `Φ(a) ≤ itConst γ · K/(b − a)^γ`.
* `le_meanValue_of_subsolution`: setting of `RicciGeometry.le_moser_sup` (connected complete `M`,
  `n ≥ 1`, `Ric ≥ (n − 1)k`, `k r² ≥ −1`, `F > 0` of class `C²`, `ΔF ≥ −λF` on `B_{3r/4}(p)`,
  `λ r² ≤ 1`): for `y ∈ B_{r/2}(p)`, `F(y) ≤ mvConst n · |B_r(p)|⁻¹ ∫_{B_{3r/4}(p)} F`
  (the case `θ = 1` of Theorem 15.14 for smooth positive subsolutions).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The constant of the iteration lemma. -/
def itConst (γ : ℝ) : ℝ :=
  1 / ((1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ (1 / (2 * γ))) ^ γ)

/-- **Iteration lemma.** -/
theorem le_div_rpow_of_le_half_add {Φ : ℝ → ℝ} {a b K γ C : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (hγ : 0 < γ) (hΦ0 : ∀ s, a ≤ s → s ≤ b → 0 ≤ Φ s) (hΦC : ∀ s, a ≤ s → s ≤ b → Φ s ≤ C)
    (h : ∀ ρ σ, a ≤ ρ → ρ < σ → σ ≤ b → Φ ρ ≤ Φ σ / 2 + K / (σ - ρ) ^ γ) :
    Φ a ≤ itConst γ * K / (b - a) ^ γ := by
  set τ : ℝ := (1 / 2 : ℝ) ^ (1 / (2 * γ)) with hτ
  set s₀ : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ) with hs₀
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hτ1 : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hs0 : 0 < s₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hs1 : s₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hτγ : τ ^ γ = s₀ := by
    rw [hτ, ← Real.rpow_mul (by norm_num)]; congr 1; field_simp
  have hs2 : s₀ ^ 2 = 1 / 2 := by
    rw [hs₀, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hba : 0 < b - a := by linarith
  set ρs : ℕ → ℝ := fun j ↦ b - (b - a) * τ ^ j with hρs
  have hρs0 : ρs 0 = a := by simp [hρs]
  have hρsa : ∀ j, a ≤ ρs j := fun j ↦ by
    simp only [hρs]
    have : (b - a) * τ ^ j ≤ (b - a) * 1 := by gcongr; exact pow_le_one₀ hτ0.le hτ1.le
    linarith
  have hρsb : ∀ j, ρs j < b := fun j ↦ by
    simp only [hρs]; have : 0 < (b - a) * τ ^ j := by positivity
    linarith
  have hgap : ∀ j, ρs (j + 1) - ρs j = (b - a) * (1 - τ) * τ ^ j := fun j ↦ by
    simp only [hρs]; rw [pow_succ]; ring
  have hgap0 : ∀ j, ρs j < ρs (j + 1) := fun j ↦ by
    have := hgap j
    have : 0 < (b - a) * (1 - τ) * τ ^ j := by
      have : 0 < 1 - τ := by linarith
      positivity
    linarith
  set D := ((b - a) * (1 - τ)) ^ γ with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos (mul_pos hba (by linarith)) _
  have hstep : ∀ j, Φ (ρs j) ≤ Φ (ρs (j + 1)) / 2 + K / D * (1 / s₀) ^ j := by
    intro j
    refine (h _ _ (hρsa j) (hgap0 j) (hρsb (j + 1)).le).trans (le_of_eq ?_)
    congr 1
    rw [hgap j, Real.mul_rpow (mul_pos hba (by linarith)).le (pow_nonneg hτ0.le _),
      ← Real.rpow_natCast τ j, ← Real.rpow_mul hτ0.le, mul_comm (j : ℝ) γ,
      Real.rpow_mul hτ0.le, hτγ, Real.rpow_natCast, one_div_pow, ← hD]
    field_simp
  have hhalf : (1 / 2 : ℝ) * (1 / s₀) = s₀ := by
    field_simp
    nlinarith [hs2]
  have hind : ∀ j, Φ a ≤ (1 / 2) ^ j * Φ (ρs j) + K / D * ∑ i ∈ range j, s₀ ^ i := by
    intro j
    induction j with
    | zero => simp [hρs0]
    | succ j ih =>
      refine ih.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hstep j) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j)
      rw [sum_range_succ]
      have e : (1 / 2 : ℝ) ^ j * (K / D * (1 / s₀) ^ j) = K / D * s₀ ^ j := by
        rw [show K / D * s₀ ^ j = K / D * ((1 / 2) * (1 / s₀)) ^ j by rw [hhalf], mul_pow]
        ring
      have e2 : (1 / 2 : ℝ) ^ j * (Φ (ρs (j + 1)) / 2) = (1 / 2) ^ (j + 1) * Φ (ρs (j + 1)) := by
        rw [pow_succ]; ring
      nlinarith [e, e2]
  have hgeom : ∀ j, ∑ i ∈ range j, s₀ ^ i ≤ (1 - s₀)⁻¹ := fun j ↦ by
    rw [← tsum_geometric_of_lt_one hs0.le hs1]
    exact (summable_geometric_of_lt_one hs0.le hs1).sum_le_tsum _ (fun i _ ↦ pow_nonneg hs0.le i)
  have hC0 : 0 ≤ C := (hΦ0 a le_rfl hab.le).trans (hΦC a le_rfl hab.le)
  have hlim : ∀ j, Φ a ≤ (1 / 2) ^ j * C + K / D * (1 - s₀)⁻¹ := fun j ↦ by
    refine (hind j).trans ?_
    gcongr
    · exact hΦC _ (hρsa j) (hρsb j).le
    · exact hgeom j
  have htend : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * C + K / D * (1 - s₀)⁻¹) atTop
      (𝓝 (0 * C + K / D * (1 - s₀)⁻¹)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C).add_const _
  have hfin := ge_of_tendsto htend (Eventually.of_forall hlim)
  rw [zero_mul, zero_add] at hfin
  refine hfin.trans (le_of_eq ?_)
  have hitc : itConst γ = 1 / ((1 - s₀) * (1 - τ) ^ γ) := rfl
  rw [hD, Real.mul_rpow hba.le (by linarith), hitc]
  have : 0 < 1 - s₀ := by linarith
  have : 0 < (1 - τ) ^ γ := Real.rpow_pos_of_pos (by linarith) _
  have : 0 < (b - a) ^ γ := Real.rpow_pos_of_pos hba _
  field_simp

/-- The constant of the `L¹` mean-value inequality. -/
def mvConst (n : ℕ) : ℝ :=
  itConst (2 * sobNu n) * (1 / 2 * moserB n ^ 2 * 8 ^ (2 * sobNu n))

theorem itConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < itConst γ := by
  unfold itConst
  have h1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ (1 / (2 * γ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have h3 : 0 < (1 - (1 / 2 : ℝ) ^ (1 / (2 * γ))) ^ γ := Real.rpow_pos_of_pos (by linarith) _
  have h4 : 0 < 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by linarith
  positivity

theorem mvConst_nonneg (n : ℕ) : 0 ≤ mvConst n := by
  unfold mvConst
  have := itConst_pos (by linarith [two_le_sobNu n] : 0 < 2 * sobNu n)
  positivity

section MeanValue

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **`L¹` mean-value inequality for positive smooth subsolutions** (connected `M`): see the module
docstring. -/
theorem le_meanValue_of_subsolution (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F) (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamr : lam * r ^ 2 ≤ 1)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal (3 * r / 4)), -(lam * F y) ≤ rlap (𝔼 n) F y)
    {y : M} (hy : y ∈ eball p (ENNReal.ofReal (r / 2))) :
    F y ≤ mvConst n * ((∫ x in eball p (ENNReal.ofReal (3 * r / 4)), F x ∂μ) /
      μ.real (eball p (ENNReal.ofReal r))) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set ν := sobNu n with hν
  have hν2 : 2 ≤ ν := two_le_sobNu n
  set V := μ.real (eball p (ENNReal.ofReal r)) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_eball_pos hμ p hr).ne'
    (measure_eball_lt_top_of_connected hμ p r)
  set I := (∫ x in eball p (ENNReal.ofReal (3 * r / 4)), F x ∂μ) / V with hI
  have hI0 : 0 ≤ I :=
    div_nonneg (setIntegral_nonneg measurableSet_eball fun x _ ↦ (hFpos x).le) hV0.le
  set MB := moserB n with hMB
  have hMB0 : 0 ≤ MB := moserB_nonneg n
  -- the supremum function
  obtain ⟨C, hC⟩ : BddAbove (F '' closedEBall p (ENNReal.ofReal (5 * r / 8))) :=
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p
      ENNReal.ofReal_ne_top).bddAbove_image hF.continuous.continuousOn
  set Φ : ℝ → ℝ := fun s ↦ sSup (F '' eball p (ENNReal.ofReal s)) with hΦd
  have hsubC : ∀ s, s ≤ 5 * r / 8 →
      eball p (ENNReal.ofReal s) ⊆ closedEBall p (ENNReal.ofReal (5 * r / 8)) := fun s hs ↦
    (eball_subset_eball (ENNReal.ofReal_le_ofReal hs)).trans eball_subset_closedEBall
  have hbdd : ∀ s, s ≤ 5 * r / 8 → BddAbove (F '' eball p (ENNReal.ofReal s)) := fun s hs ↦
    ⟨C, fun z hz ↦ hC (image_mono (hsubC s hs) hz)⟩
  have hle : ∀ s, s ≤ 5 * r / 8 → ∀ x ∈ eball p (ENNReal.ofReal s), F x ≤ Φ s :=
    fun s hs x hx ↦ le_csSup (hbdd s hs) (mem_image_of_mem F hx)
  have hpmem : ∀ s, 0 < s → p ∈ eball p (ENNReal.ofReal s) := fun s hs ↦
    mem_eball_self (ENNReal.ofReal_pos.2 hs)
  have hΦ0 : ∀ s, r / 2 ≤ s → s ≤ 5 * r / 8 → 0 ≤ Φ s := fun s h1 h2 ↦
    (hFpos p).le.trans (hle s h2 p (hpmem s (by linarith)))
  have hΦC : ∀ s, r / 2 ≤ s → s ≤ 5 * r / 8 → Φ s ≤ C := fun s h1 h2 ↦
    csSup_le ⟨F p, mem_image_of_mem F (hpmem s (by linarith))⟩
      fun z hz ↦ hC (image_mono (hsubC s h2) hz)
  -- the key inequality
  set K := 1 / 2 * MB ^ 2 * r ^ (2 * ν) * I with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ r ^ (2 * ν) := Real.rpow_nonneg hr.le _
    positivity
  have hkey : ∀ ρ σ, r / 2 ≤ ρ → ρ < σ → σ ≤ 5 * r / 8 →
      Φ ρ ≤ Φ σ / 2 + K / (σ - ρ) ^ (2 * ν) := by
    intro ρ σ hρ hρσ hσ
    refine csSup_le ⟨F p, mem_image_of_mem F (hpmem ρ (by linarith))⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hsub' : ∀ y ∈ eball p (ENNReal.ofReal σ), -(lam * F y) ≤ rlap (𝔼 n) F y :=
      fun y hy ↦ hsub y (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy)
    have hM := le_moser_sup hn hk hRic hμ hr hkr hF hFpos hlam hlamr (by linarith) hρσ
      (by linarith) hsub' hz
    have hσρ : 0 < σ - ρ := by linarith
    have hΦσ := hΦ0 σ (by linarith) hσ
    have hint : IntegrableOn F (eball p (ENNReal.ofReal σ)) μ :=
      integrableOn_eball_of_continuous hμ hF.continuous p σ
    have h2 : ∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ ≤ Φ σ * (I * V) := by
      calc ∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ
          ≤ ∫ x in eball p (ENNReal.ofReal σ), Φ σ * F x ∂μ := by
            refine setIntegral_mono_on (integrableOn_eball_of_continuous hμ
              ((contMDiff_rpow_of_pos hF hFpos _).continuous) p σ) (hint.const_mul _)
              measurableSet_eball fun x hx ↦ ?_
            rw [Real.rpow_two, sq]
            exact mul_le_mul_of_nonneg_right (hle σ hσ x hx) (hFpos x).le
        _ = Φ σ * ∫ x in eball p (ENNReal.ofReal σ), F x ∂μ := integral_const_mul _ _
        _ ≤ Φ σ * ∫ x in eball p (ENNReal.ofReal (3 * r / 4)), F x ∂μ := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_set
              (integrableOn_eball_of_continuous hμ hF.continuous p _)
              (Eventually.of_forall fun x ↦ (hFpos x).le)
              (Eventually.of_forall (eball_subset_eball (ENNReal.ofReal_le_ofReal
                (by linarith))))) hΦσ
        _ = Φ σ * (I * V) := by rw [hI, div_mul_cancel₀ _ hV0.ne']
    set w := MB * (r / (σ - ρ)) ^ ν with hw
    have hw0 : 0 ≤ w := mul_nonneg hMB0 (Real.rpow_nonneg (div_nonneg hr.le hσρ.le) _)
    have hX : (∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V ≤ Φ σ * I := by
      rw [div_le_iff₀ hV0]; linarith
    have hX0 : 0 ≤ (∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V :=
      div_nonneg (setIntegral_nonneg measurableSet_eball fun x _ ↦
        Real.rpow_nonneg (hFpos x).le _) hV0.le
    have hsq : w * ((∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V) ^ (1 / 2 : ℝ) ≤
        w * (Φ σ * I) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hX (by norm_num)) hw0
    have hamgm : w * (Φ σ * I) ^ (1 / 2 : ℝ) ≤ Φ σ / 2 + w ^ 2 * I / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hΦσ I]
      nlinarith [sq_nonneg (Real.sqrt (Φ σ) - w * Real.sqrt I), Real.sq_sqrt hΦσ,
        Real.sq_sqrt hI0, Real.sqrt_nonneg (Φ σ), Real.sqrt_nonneg I]
    have hw2 : w ^ 2 * I / 2 = K / (σ - ρ) ^ (2 * ν) := by
      have hr2 : (r / (σ - ρ)) ^ (2 * ν) = r ^ (2 * ν) / (σ - ρ) ^ (2 * ν) :=
        Real.div_rpow hr.le hσρ.le _
      have hsq2 : ((r / (σ - ρ)) ^ ν) ^ 2 = (r / (σ - ρ)) ^ (2 * ν) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr.le hσρ.le)]
        congr 1; push_cast; ring
      have hpos : 0 < (σ - ρ) ^ (2 * ν) := Real.rpow_pos_of_pos hσρ _
      rw [hw, hK, mul_pow, hsq2, hr2]
      field_simp
    calc F z ≤ w * ((∫ x in eball p (ENNReal.ofReal σ), F x ^ (2 : ℝ) ∂μ) / V) ^ (1 / 2 : ℝ) :=
          hM
      _ ≤ w * (Φ σ * I) ^ (1 / 2 : ℝ) := hsq
      _ ≤ Φ σ / 2 + w ^ 2 * I / 2 := hamgm
      _ = Φ σ / 2 + K / (σ - ρ) ^ (2 * ν) := by rw [hw2]
  have hit := le_div_rpow_of_le_half_add (Φ := Φ) (a := r / 2) (b := 5 * r / 8)
    (by linarith) hK0 (by linarith) hΦ0 hΦC hkey
  have hfin : itConst (2 * ν) * K / (5 * r / 8 - r / 2) ^ (2 * ν) = mvConst n * I := by
    rw [show 5 * r / 8 - r / 2 = r / 8 by ring, Real.div_rpow hr.le (by norm_num), hK, mvConst,
      ← hν]
    have h1 : 0 < r ^ (2 * ν) := Real.rpow_pos_of_pos hr _
    have h2 : 0 < (8 : ℝ) ^ (2 * ν) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp
    ring
  calc F y ≤ Φ (r / 2) := hle (r / 2) (by linarith) y hy
    _ ≤ itConst (2 * ν) * K / (5 * r / 8 - r / 2) ^ (2 * ν) := hit
    _ = mvConst n * I := hfin

end MeanValue

end RicciGeometry
