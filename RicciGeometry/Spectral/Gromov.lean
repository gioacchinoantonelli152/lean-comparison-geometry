module

public import RicciGeometry.Spectral.GromovCount
public import RicciGeometry.Spectral.GromovScale

/-!
# Theorem 5.16(1) (Gromov): the lower bound `λ_j ≥ C₁^{1+d√κ} d⁻² j^{2/n}`

Lecture notes, Addendum 2, pp. 29–30. Eigenvalues
are the min–max values `minMaxEigenvalue`: `d = diamR M`, the Ricci bound is
`RicciGE n M (-((n − 1) κ))` with `κ ≥ 0`, `1 ≤ n`, `M` closed and connected.

* `gromov_lower_bound`: the estimate for a given manifold with the explicit constant `gromovC1 n`;
* `Thm516One n` and `gromov_eigenvalue_lower_bound`: the registered statement, with the constant
  `C₁ ∈ (0, 1)` chosen before the manifold;
* `minMaxEigenvalue_zero_lt_one`: `λ₀ < λ₁` (the strict step of the printed chain), for a closed
  connected `M` with some lower Ricci bound `Ric ≥ −(n − 1) κ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Gromov

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a compact connected space the extended diameter is finite and bounds every distance. -/
theorem ofReal_diamR_eq [CompactSpace M] [ConnectedSpace M] :
    ENNReal.ofReal (diamR M) = Metric.ediam (univ : Set M) := by
  unfold diamR
  refine ENNReal.ofReal_toReal ?_
  rcases isEmpty_or_nonempty M with h | h
  · simp [Set.univ_eq_empty_iff.2 h]
  · obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set (M × M)))
      ⟨(h.some, h.some), mem_univ _⟩ (continuous_edist (α := M)).continuousOn
    refine ne_top_of_le_ne_top (edist_ne_top_of_connectedSpace p.1 p.2) ?_
    exact Metric.ediam_le fun x _ y _ ↦ hp (mem_univ (x, y))

omit [MeasurableSpace M] [BorelSpace M] in
/-- Two distinct points give a positive diameter. -/
theorem diamR_pos_of_ne [CompactSpace M] [ConnectedSpace M] {a b : M} (hab : a ≠ b) :
    0 < diamR M := by
  have h1 : 0 < Metric.ediam (univ : Set M) :=
    Metric.ediam_pos_iff.2 ⟨a, mem_univ _, b, mem_univ _, hab⟩
  rw [← ofReal_diamR_eq] at h1
  exact ENNReal.ofReal_pos.1 h1

/-- **Theorem 5.16(1), for a given manifold** (explicit constant `C₁ = gromovC1 n ∈ (0,1)`). -/
theorem gromov_lower_bound [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-(((n : ℝ) - 1) * κ))) {j : ℕ} (hj : 1 ≤ j) :
    gromovC1 n ^ (1 + diamR M * √κ) * (j : ℝ) ^ ((2 : ℝ) / n) / diamR M ^ 2 ≤
      minMaxEigenvalue n M μ j := by
  by_cases hsub : (univ : Set M).Subsingleton
  · have h0 : diamR M = 0 := by
      unfold diamR; rw [Metric.ediam_eq_zero_iff.2 hsub]; rfl
    rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    exact minMaxEigenvalue_nonneg hμ j
  · obtain ⟨a, -, b, -, hab⟩ := Set.not_subsingleton_iff.1 hsub
    have : Nonempty M := ⟨a⟩
    have hD : 0 < diamR M := diamR_pos_of_ne hab
    have hdiam : ∀ x y : M, edist x y ≤ ENNReal.ofReal (diamR M) := fun x y ↦ by
      rw [ofReal_diamR_eq]; exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
    have hk : -κ ≤ 0 := by linarith
    have hRic' : RicciGE n M (((n : ℝ) - 1) * (-κ)) := by
      have e : ((n : ℝ) - 1) * (-κ) = -(((n : ℝ) - 1) * κ) := by ring
      rwa [e]
    refine le_minMaxEigenvalue_of_forall hn hμ fun Λ V hV hsm hray ↦ ?_
    obtain ⟨r, hr, hrD, S, hS, hcov, hK, hrj⟩ :=
      exists_scale_net hn hk hRic' hμ hD hdiam hj
    have hray' : ∀ f ∈ V, ∫ z, ‖rgrad (E := 𝔼 n) f z‖ ^ 2 ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ := fun f hf ↦ by
      have := hray f hf
      simpa only [real_inner_self_eq_norm_sq] using this
    have hcount := one_le_of_rayleigh_of_cover hn hk hRic' hμ hV hsm hray' S hr hS hcov hK
    have hconst := gromov_constant_inequality hn hk hD hr hrD hrj
    have e : √(-(-κ)) = √κ := by rw [neg_neg]
    rw [e] at hconst
    have hΛ : 0 ≤ Λ := nonneg_of_mem_minMaxSet hμ ⟨V, hV, hsm, hray⟩
    set X := gromovC1 n ^ (1 + diamR M * √κ) * (j : ℝ) ^ ((2 : ℝ) / n) / diamR M ^ 2 with hX
    set Q := 2 * segConst (n - 1) (-κ * r ^ 2) * r ^ 2 *
      (9 ^ n * Real.cosh √(-(-κ) * (9 * r / 2) ^ 2) ^ (n - 1)) with hQ
    have hX0 : 0 ≤ X := by
      have := gromovC1_pos n
      positivity
    have hQΛ : 1 ≤ Q * Λ := by rw [hQ]; linarith [hcount]
    calc X = X * 1 := (mul_one X).symm
      _ ≤ X * (Q * Λ) := mul_le_mul_of_nonneg_left hQΛ hX0
      _ = (X * Q) * Λ := by ring
      _ ≤ 1 * Λ := mul_le_mul_of_nonneg_right hconst hΛ
      _ = Λ := one_mul _

end Gromov

section Gromov2

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **`λ₀ < λ₁`** (the strict step of the printed chain `0 = λ₀ < λ₁ ≤ λ₂ ≤ ⋯`): for `M` closed
and connected, `n ≥ 1`, with some lower Ricci bound `Ric ≥ −(n − 1) κ`, `κ ≥ 0`. -/
theorem minMaxEigenvalue_zero_lt_one [CompactSpace M] [ConnectedSpace M] [Nonempty M] (hn : 1 ≤ n)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-(((n : ℝ) - 1) * κ))) :
    minMaxEigenvalue n M μ 0 < minMaxEigenvalue n M μ 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne_of_chart hn (M := M)
  have hD := diamR_pos_of_ne (M := M) hab
  have h := gromov_lower_bound hn hμ hκ hRic (le_refl 1)
  rw [minMaxEigenvalue_zero hμ]
  refine lt_of_lt_of_le ?_ h
  have := gromovC1_pos n
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  positivity

end Gromov2

section Registered

/-- **Theorem 5.16(1)** (Gromov), min–max reading: there is a constant
`C₁ ∈ (0, 1)`, depending only on `n`, such that every closed connected Riemannian `n`-manifold with
Riemannian volume `μ` and `Ric ≥ −(n − 1) κ g`, `κ ≥ 0`, satisfies
`λ_j ≥ C₁^{1 + d √κ} d⁻² j^{2/n}` for `j ≥ 1`, `d = diam M`. -/
def Thm516One (n : ℕ) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ < 1 ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M), IsRiemannianVolume n M μ →
      ∀ κ : ℝ, 0 ≤ κ → RicciGE n M (-(((n : ℝ) - 1) * κ)) →
      ∀ j : ℕ, 1 ≤ j →
        C₁ ^ (1 + diamR M * √κ) * (j : ℝ) ^ ((2 : ℝ) / n) / diamR M ^ 2 ≤
          minMaxEigenvalue n M μ j

/-- **Theorem 5.16(1)** (Gromov) for every dimension `n ≥ 1`. -/
theorem gromov_eigenvalue_lower_bound (n : ℕ) (hn : 1 ≤ n) : Thm516One.{u} n :=
  ⟨gromovC1 n, gromovC1_pos n, gromovC1_lt_one n,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hμ _ hκ hRic _ hj ↦ gromov_lower_bound hn hμ hκ hRic hj⟩

end Registered

end RicciGeometry
