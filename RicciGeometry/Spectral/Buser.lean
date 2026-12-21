module

public import RicciGeometry.Spectral.BuserScale
public import RicciGeometry.Spectral.Gromov

/-!
# Theorem 5.16(2) (Buser), conditional on the Croke-type input

Lecture notes, Addendum 2, pp. 29–30. The
estimate is `λ_j ≥ C₂ vol(M)^{−2/n} j^{2/n}` for `j ≥ 3 C₃ vol(M) max{κ^{n/2}, inj(M)^{−n}}`
(min–max eigenvalues; the threshold is written in `ℝ≥0∞`, `inj ∈ [0, ∞]`).

**The result is conditional**: the hypothesis `CrokeInput n` (Croke's inequality
`μ(B_ρ(x)) ≥ c ρⁿ` for `2ρ ≤ inj(M)`, a theorem-shaped `Prop`) is used only as a hypothesis. The proof follows the Gromov counting argument at the scale `r = 2 (vol/(c j))^{1/n}`:
by Croke, an `r`-separated set has at most `j` points (disjoint balls `B_{r/2}`), the threshold gives
`√κ (9r/2) ≤ 1` and `r ≤ inj`, so the comparison constants are bounded by `A(n)`, and the counting
core gives `1 ≤ A r² Λ`.

* `buser_lower_bound`: the estimate for a given manifold, from the Croke-type bound on that manifold;
* `Thm516Two n`, `Thm516TwoCond`: the registered statements;
* `buser_eigenvalue_lower_bound`: `CrokeInput n → Thm516Two n` (conditional Theorem 5.16(2)).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Buser

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

open scoped Classical in
/-- **Theorem 5.16(2) for a given manifold**, from the Croke-type small-ball bound on that manifold
(`hcroke`), with explicit constants `C₂ = c^{2/n}/(4 A(n))`, `C₃ = 9ⁿ/c`. -/
theorem buser_lower_bound [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (hcroke : ∀ (x : M) (ρ : ℝ), 0 < ρ → ENNReal.ofReal (2 * ρ) ≤ injRad n M →
      ENNReal.ofReal (c * ρ ^ n) ≤ μ (eball x (ENNReal.ofReal ρ)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciGE n M (-(((n : ℝ) - 1) * κ))) {j : ℕ}
    (hth : 3 * ENNReal.ofReal ((9 : ℝ) ^ n / c) * μ univ *
      max (ENNReal.ofReal (κ ^ ((n : ℝ) / 2))) ((injRad n M)⁻¹ ^ n) ≤ (j : ℝ≥0∞)) :
    c ^ ((2 : ℝ) / n) / (4 * buserA n) * (μ univ).toReal ^ (-(2 : ℝ) / n) *
        (j : ℝ) ^ ((2 : ℝ) / n) ≤ minMaxEigenvalue n M μ j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : (2 : ℝ) / n ≠ 0 := by positivity
  rcases isEmpty_or_nonempty M with hM | hM
  · have : μ univ = 0 := by simp [Set.univ_eq_empty_iff.2 hM]
    rw [this, ENNReal.toReal_zero, Real.zero_rpow (by simpa [neg_div] using hexp)]
    simpa using minMaxEigenvalue_nonneg hμ j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.cast_zero, Real.zero_rpow hexp]
    simpa using minMaxEigenvalue_nonneg hμ 0
  have hj : 1 ≤ j := hj
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hmt : μ univ ≠ ⊤ := (measure_lt_top μ univ).ne
  obtain ⟨x0⟩ := hM
  have hm0 : μ univ ≠ 0 := by
    have := measure_eball_pos hμ x0 one_pos
    exact (this.trans_le (measure_mono (subset_univ _))).ne'
  set m := (μ univ).toReal with hmdef
  have hm : 0 < m := ENNReal.toReal_pos hm0 hmt
  have hμm : μ univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal hmt).symm
  have hC₃ : (9 : ℝ) ^ n ≤ c * ((9 : ℝ) ^ n / c) := by rw [mul_div_cancel₀ _ hc.ne']
  rw [hμm] at hth
  obtain ⟨hw1, hw2⟩ := buserScale_facts hn hc hC₃ hm hκ hj hth
  set w := buserW n c m j with hwdef
  have hw0 : 0 < w := buserW_pos hc hm hj
  have hwn : w ^ n = m / (c * j) := buserW_pow hn hc hm hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hr : 0 < 2 * w := by positivity
  -- packing: a `2w`-separated finset has at most `j` points
  have hcard : ∀ F : Finset M, (F : Set M).Pairwise
      (fun s s' ↦ ENNReal.ofReal (2 * w) ≤ edist s s') → (F.card : ℝ) ≤ j := by
    intro F hF
    have hdisj := pairwiseDisjoint_eball_half hF
    have e : 2 * w / 2 = w := by ring
    simp only [e] at hdisj
    have hlow : ∀ s ∈ F, ENNReal.ofReal (m / j) ≤ μ (eball s (ENNReal.ofReal w)) := fun s _ ↦ by
      have := hcroke s w hw0 hw2
      have e2 : c * (m / (c * j)) = m / j := by field_simp
      rwa [hwn, e2] at this
    have hsum : ∑ s ∈ F, μ (eball s (ENNReal.ofReal w)) ≤ ENNReal.ofReal m := by
      rw [← measure_biUnion_finset hdisj fun s _ ↦ isOpen_eball.measurableSet, ← hμm]
      exact measure_mono (subset_univ _)
    have h1 := Finset.card_nsmul_le_sum F _ _ hlow
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    have h2 := ENNReal.ofReal_le_ofReal_iff hm.le |>.1 (h1.trans hsum)
    rw [mul_div_assoc', div_le_iff₀ hj0] at h2
    nlinarith
  obtain ⟨S, hS, hcov, hSc⟩ := exists_finset_separated_eball_cover
    (ρ := ENNReal.ofReal (2 * w)) (ENNReal.ofReal_pos.2 hr) (j : ℝ) hcard
  have hk : -κ ≤ 0 := by linarith
  have hRic' : RicciGE n M (((n : ℝ) - 1) * (-κ)) := by
    have e : ((n : ℝ) - 1) * (-κ) = -(((n : ℝ) - 1) * κ) := by ring
    rwa [e]
  have hSj : S.card ≤ j := by exact_mod_cast hSc
  have hK1 : 0 ≤ 9 ^ n * Real.cosh √(-(-κ) * (9 * (2 * w) / 2) ^ 2) ^ (n - 1) := by positivity
  have hK : ∀ x : M, ((S.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * (2 * w)))).card : ℝ) ≤
      9 ^ n * Real.cosh √(-(-κ) * (9 * (2 * w) / 2) ^ 2) ^ (n - 1) := fun x ↦ by
    have h := card_le_of_overlap_scale hn hk hRic' hμ hr x
      (F := S.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * (2 * w))))
      (hS.mono (by intro a ha; exact (Finset.mem_filter.1 ha).1))
      (fun s hs ↦ (Finset.mem_filter.1 hs).2)
    have := (ENNReal.le_ofReal_iff_toReal_le (by simp) hK1).1 h
    simpa using this
  have ha : √(-(-κ)) * (9 * (2 * w) / 2) ≤ 1 := by
    rw [neg_neg]; nlinarith [hw1]
  have hconst := buserConst_le (n := n) hk hr ha
  refine le_minMaxEigenvalue_of_forall hn hμ fun Λ V hV hsm hray ↦ ?_
  have hray' : ∀ f ∈ V, ∫ z, ‖rgrad (E := 𝔼 n) f z‖ ^ 2 ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ := fun f hf ↦ by
    have := hray f hf
    simpa only [real_inner_self_eq_norm_sq] using this
  have hcount := one_le_of_rayleigh_of_cover hn hk hRic' hμ hV hsm hray' S hr hSj hcov hK
  have hΛ : 0 ≤ Λ := nonneg_of_mem_minMaxSet hμ ⟨V, hV, hsm, hray⟩
  refine buser_final_le (buserA_pos n) hc hm hj ?_
  have hr2 : 0 ≤ (2 * w) ^ 2 * Λ := by positivity
  calc (1 : ℝ) ≤ 2 * segConst (n - 1) (-κ * (2 * w) ^ 2) * (2 * w) ^ 2 *
        (9 ^ n * Real.cosh √(-(-κ) * (9 * (2 * w) / 2) ^ 2) ^ (n - 1)) * Λ := hcount
    _ = (2 * segConst (n - 1) (-κ * (2 * w) ^ 2) *
        (9 ^ n * Real.cosh √(-(-κ) * (9 * (2 * w) / 2) ^ 2) ^ (n - 1))) * ((2 * w) ^ 2 * Λ) := by ring
    _ ≤ buserA n * ((2 * w) ^ 2 * Λ) := mul_le_mul_of_nonneg_right hconst hr2
    _ = buserA n * (2 * w) ^ 2 * Λ := by ring

end Buser

section Registered

/-- **Theorem 5.16(2)** (Buser), min–max reading, threshold in `[0, ∞]`: there are
constants `C₂, C₃ > 0`, depending only on `n`, such that every closed connected Riemannian
`n`-manifold with Riemannian volume `μ` and `Ric ≥ −(n − 1) κ g`, `κ ≥ 0`, satisfies
`λ_j ≥ C₂ vol^{−2/n} j^{2/n}` whenever `j ≥ 3 C₃ vol · max{κ^{n/2}, inj^{−n}}`. -/
def Thm516Two (n : ℕ) : Prop :=
  ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M), IsRiemannianVolume n M μ →
      ∀ κ : ℝ, 0 ≤ κ → RicciGE n M (-(((n : ℝ) - 1) * κ)) →
      ∀ j : ℕ, 3 * ENNReal.ofReal C₃ * μ univ *
          max (ENNReal.ofReal (κ ^ ((n : ℝ) / 2))) ((injRad n M)⁻¹ ^ n) ≤ (j : ℝ≥0∞) →
        C₂ * (μ univ).toReal ^ (-(2 : ℝ) / n) * (j : ℝ) ^ ((2 : ℝ) / n) ≤
          minMaxEigenvalue n M μ j

/-- Conditional registered shape of Theorem 5.16(2): for `n ≥ 1`, `CrokeInput n → Thm516Two n`.
The Croke-type input is only a hypothesis. -/
def Thm516TwoCond : Prop := ∀ n : ℕ, 1 ≤ n → CrokeInput.{u} n → Thm516Two.{u} n

/-- **Theorem 5.16(2)** (Buser), conditional on `CrokeInput n`. -/
theorem buser_eigenvalue_lower_bound (n : ℕ) (hn : 1 ≤ n) (hCroke : CrokeInput.{u} n) :
    Thm516Two.{u} n := by
  obtain ⟨c, hc, hcroke⟩ := hCroke
  refine ⟨c ^ ((2 : ℝ) / n) / (4 * buserA n), (9 : ℝ) ^ n / c, by
    have := buserA_pos n
    positivity, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ κ hκ hRic j hj
  exact buser_lower_bound hn hc hμ (fun x ρ hρ hinj ↦ hcroke M μ hμ x ρ hρ hinj) hκ hRic hj

/-- The conditional registered statement of Theorem 5.16(2), proved. -/
theorem thm516TwoCond : Thm516TwoCond.{u} := fun n hn hCroke ↦
  buser_eigenvalue_lower_bound n hn hCroke

end Registered

end RicciGeometry
