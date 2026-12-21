module

public import IntermediateCurvature.Splitting.SupEstimate

/-!
# The Abresch–Gromoll excess estimate

For points `q₁, q₂` and `e = excessFn q₁ q₂` (`e ≥ 0`, `2`-Lipschitz), under `Ric ≥ -κ`:
if `e(x) ≤ η`, `d(x, qᵢ) ≥ T + 3ρ` and `(n - 1) κ (2ρ)² ≤ 1`, then for every `y ∈ B̄_ρ(x)` and
every `0 < ϑ ≤ 1`
`e(y) ≤ η + 2ϑρ + 2^{n+2} (τ ρ² + η) / (n ϑⁿ)`, `τ = agTau n T κ = 2((n - 1)/T + √((n - 1)κ))`
(**`excessFn_le_of_abreschGromoll`**).

Proof (contradiction): put `c = ϑρ`, `c₀ = τ + η/ρ²`, `B = 4c₀ρ²/n` and the radial barrier
`G = B (2ρ)ⁿ max(c, d_y)^{-n} - B` (`ΔG ≥ c₀`, `isDistSubsolOn_radialBarrier`). On the annulus
`Ω = {c < d_y < 2ρ}` (where `d_{qᵢ} ≥ T`, so `Δ(-e) ≥ -τ` weakly by the Laplacian comparison)
the Lipschitz function `G - e` is a weak subsolution; it is `≤ 0` on `∂Ω` when
`e(y) > η + 2c + G(c)`, hence `≤ 0` at `x` by the weak maximum principle
(`le_zero_of_isDistSubsolOn`), i.e. `4c₀ρ² ≤ G(d(y,x)) ≤ e(x) ≤ η`, impossible since `τ > 0`.
If `d(x, y) ≤ c` the bound is the Lipschitz bound `e(y) ≤ e(x) + 2c`.

The free parameter is `ϑ = c/ρ`, with `ϑ ≤ 1` (i.e. `c ≤ ρ`), and no `rpow` appears. The bound
still tends to `0` as `T → ∞`, `η → 0`, `κ → 0` (choose `ϑ` small first).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The Laplacian bound of the excess away from the far points: `Δ e ≤ agTau n T κ` where
`d(·, qᵢ) ≥ T`, `Ric ≥ -κ`. -/
def agTau (n : ℕ) (T κ : ℝ) : ℝ := 2 * (((n : ℝ) - 1) / T + √(((n : ℝ) - 1) * κ))

lemma agTau_pos {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) (κ : ℝ) : 0 < agTau n T κ := by
  have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold agTau
  have : 0 < ((n : ℝ) - 1) / T := by positivity
  have := Real.sqrt_nonneg (((n : ℝ) - 1) * κ)
  linarith

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `Δ d_q ≤ (n - 1)/ρ₀ + √((n - 1)κ)` weakly on any `Ω ⊆ {d_q ≥ ρ₀}`. -/
theorem isDistSubsolOn_neg_distFn_of_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (q : M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {Ω : Set M}
    (hΩ : ∀ z ∈ Ω, ρ₀ ≤ distFn q z) :
    IsDistSubsolOn (n := n) μ Ω (fun z ↦ -distFn q z)
      (-(((n : ℝ) - 1) / ρ₀ + √(((n : ℝ) - 1) * κ))) := by
  intro ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  have key := integral_inner_rgrad_distFn_ge_of_le hn hμ hκ hRic q hψ hψc hψ0 hρ₀
    fun z hz ↦ hΩ z (hψΩ hz)
  have hneg : ∫ y, ⟪rgrad (E := 𝔼 n) (fun y ↦ -distFn q y) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      -∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [rgrad_neg, inner_neg_left]
  rw [hneg]
  linarith

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
/-- The zero function lies in `H¹₀(Ω)`. -/
theorem PDE.isH10Limit_zero (Ω : Set M) : PDE.IsH10Limit (n := n) μ Ω (fun _ ↦ (0 : ℝ)) := by
  have hg : ∀ y, rgrad (E := 𝔼 n) (fun _ : M ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    rw [rgrad, mvfderiv_const, map_zero]
  refine ⟨fun _ _ ↦ 0, fun _ ↦ ⟨contMDiff_const, HasCompactSupport.zero, ?_⟩, fun _ ↦ ?_,
    fun _ ↦ ?_, ?_, ?_⟩
  · rw [show (fun _ : M ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]; exact empty_subset _
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrableOn_zero
  · simp only [hg, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrableOn_zero
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact tendsto_const_nhds
  · simp only [hg, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact tendsto_const_nhds

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `e(y) ≤ e(x) + 2 d(x, y)`. -/
theorem excessFn_le_add (q₁ q₂ x y : M) :
    excessFn q₁ q₂ y ≤ excessFn q₁ q₂ x + 2 * distFn x y := by
  have h1 := distFn_le_add q₁ x y
  have h2 := distFn_le_add q₂ x y
  simp only [excessFn_eq_distFn]
  linarith

/-- **Abresch–Gromoll excess estimate**: see the module docstring. -/
theorem excessFn_le_of_abreschGromoll (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) {q₁ q₂ x y : M} {ρ T η ϑ : ℝ} (hρ : 0 < ρ)
    (hT : 0 < T) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hκρ : ((n : ℝ) - 1) * κ * (2 * ρ) ^ 2 ≤ 1)
    (h₁ : T + 3 * ρ ≤ distFn x q₁) (h₂ : T + 3 * ρ ≤ distFn x q₂)
    (hx : excessFn q₁ q₂ x ≤ η) (hy : distFn x y ≤ ρ) :
    excessFn q₁ q₂ y ≤
      η + 2 * ϑ * ρ + 2 ^ (n + 2) * (agTau n T κ * ρ ^ 2 + η) / (n * ϑ ^ n) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hη : 0 ≤ η := (excessFn_nonneg q₁ q₂ x).trans hx
  set τ := agTau n T κ with hτ
  have hτ0 : 0 < τ := agTau_pos hn hT κ
  set c := ϑ * ρ with hc
  have hc0 : 0 < c := by positivity
  have hcρ : c ≤ ρ := by rw [hc]; nlinarith
  set c₀ := τ + η / ρ ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set B := 4 * c₀ * ρ ^ 2 / n with hB
  have hB0 : 0 < B := by positivity
  set A := B * (2 * ρ) ^ n with hA
  have hA0 : 0 < A := by positivity
  set Gc := 2 ^ (n + 2) * (τ * ρ ^ 2 + η) / (n * ϑ ^ n) with hGc
  have hGc_eq : A / c ^ n = Gc := by
    rw [hA, hB, hGc, hc, hc₀, mul_pow, mul_pow, pow_add]
    field_simp
    ring
  have hGc0 : 0 ≤ Gc := by rw [← hGc_eq]; positivity
  by_contra hlt
  push Not at hlt
  -- the near case
  rcases le_or_gt (distFn y x) c with hyx | hyx
  · have := excessFn_le_add q₁ q₂ x y
    rw [distFn_comm] at hyx
    linarith
  -- the annulus and the barrier
  set Ω : Set M := {z | c < distFn y z} ∩ eball y (ENNReal.ofReal (2 * ρ)) with hΩ
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const (continuous_distFn y)).inter isOpen_eball
  have hΩd : ∀ z ∈ Ω, c ≤ distFn y z ∧ distFn y z ≤ 2 * ρ := fun z hz ↦
    ⟨hz.1.le, (mem_eball_ofReal_iff.1 hz.2).le⟩
  set S : Set M := {z | c ≤ distFn y z ∧ distFn y z ≤ 2 * ρ} with hS
  have hSc : IsClosed S := (isClosed_le continuous_const (continuous_distFn y)).inter
    (isClosed_le (continuous_distFn y) continuous_const)
  have hclS : closure Ω ⊆ S := closure_minimal hΩd hSc
  have hSK : S ⊆ closedEBall y (ENNReal.ofReal (2 * ρ)) := fun z hz ↦ by
    rw [Metric.mem_closedEBall, edist_comm,
      ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace y z)]
    exact ENNReal.ofReal_le_ofReal hz.2
  have hΩc : IsCompact (closure Ω) :=
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) y ENNReal.ofReal_ne_top).of_isClosed_subset
      isClosed_closure (hclS.trans hSK)
  have hΩM : closure Ω ≠ univ := fun h ↦ by
    have := (hclS (h ▸ mem_univ y)).1
    rw [distFn_self] at this
    linarith
  set W : M → ℝ := fun z ↦ radialBarrier n A (-B) (max c (distFn y z)) with hW
  have hWsub : IsDistSubsolOn (n := n) μ Ω W c₀ :=
    isDistSubsolOn_radialBarrier hn1 hμ hκ hRic (p := y) hc0 (by linarith) hκρ
      (le_of_eq (by rw [hA, hB, pow_add]; field_simp; ring)) hc₀0.le hΩo hΩd
  obtain ⟨LW, hLW⟩ := lipschitzWith_radialBarrier hn1 hc0 A (-B) y
  -- the distance functions on the annulus
  have hfar : ∀ q : M, T + 3 * ρ ≤ distFn x q → ∀ z ∈ Ω, T ≤ distFn q z := fun q hq z hz ↦ by
    have h1 := distFn_le_add x y z
    have h2 := distFn_le_add x z q
    have h3 := (hΩd z hz).2
    rw [distFn_comm q z]
    have h4 : distFn y z < 2 * ρ := mem_eball_ofReal_iff.1 hz.2
    linarith
  set w := ((n : ℝ) - 1) / T + √(((n : ℝ) - 1) * κ) with hw
  have hd₁ := isDistSubsolOn_neg_distFn_of_le hn1 hμ hκ hRic q₁ hT (hfar q₁ h₁)
  have hd₂ := (isDistSubsolOn_neg_distFn_of_le hn1 hμ hκ hRic q₂ hT (hfar q₂ h₂)).add_const hμ
    (lipschitzWith_distFn q₂).neg (distFn q₁ q₂)
  have hsum := ((hWsub.add_lipschitz hμ hd₁ hLW (lipschitzWith_distFn q₁).neg).add_lipschitz hμ
    hd₂ (hLW.add (lipschitzWith_distFn q₁).neg)
    ((lipschitzWith_distFn q₂).neg.add (LipschitzWith.const _))).mono_const
    (c := 0) (by
      have : 0 ≤ η / ρ ^ 2 := by positivity
      rw [hc₀, hτ, agTau, ← hw]; linarith)
  set K : M → ℝ := fun z ↦ W z - excessFn q₁ q₂ z with hK
  have hKL : LipschitzWith (LW + 2) K := hLW.sub (lipschitzWith_excessFn q₁ q₂)
  have hsub : IsDistSubsolOn (n := n) μ Ω (fun z ↦ (fun _ ↦ (0 : ℝ)) z + K z) 0 := by
    have e : (fun z ↦ (fun _ ↦ (0 : ℝ)) z + K z) =
        fun z ↦ (W z + -distFn q₁ z) + (-distFn q₂ z + distFn q₁ q₂) := funext fun z ↦ by
      simp only [hK, excessFn_eq_distFn]; ring
    rw [e]; exact hsum
  -- boundary values
  have hKb : ∀ z ∈ frontier Ω, K z ≤ 0 := by
    intro z hz
    have hzS := hclS (frontier_subset_closure hz)
    have hzΩ : z ∉ Ω := fun h ↦ by
      rw [hΩo.frontier_eq] at hz; exact hz.2 h
    have hcases : distFn y z = c ∨ distFn y z = 2 * ρ := by
      by_contra hne
      push Not at hne
      exact hzΩ ⟨lt_of_le_of_ne hzS.1 (Ne.symm hne.1),
        mem_eball_ofReal_iff.2 (lt_of_le_of_ne hzS.2 hne.2)⟩
    have he0 := excessFn_nonneg q₁ q₂ z
    rcases hcases with h | h
    · have hez := excessFn_le_add q₁ q₂ z y
      rw [distFn_comm, h] at hez
      have hWz' : W z = A / c ^ n + -B := by simp only [hW, radialBarrier, h, max_self]
      have hWz : W z = Gc - B := by rw [hWz', hGc_eq]; ring
      simp only [hK, hWz]
      linarith
    · have hWz' : W z = A / (2 * ρ) ^ n + -B := by
        simp only [hW, radialBarrier, h, max_eq_right (show c ≤ 2 * ρ by linarith)]
      have hWz : W z = 0 := by
        rw [hWz', hA, mul_div_assoc, div_self (by positivity), mul_one]; ring
      simp only [hK, hWz]
      linarith
  have hmax := le_zero_of_isDistSubsolOn hμ hΩo hΩc hΩM (Φ := fun _ ↦ (0 : ℝ))
    contMDiffOn_const (PDE.isH10Limit_zero Ω) hKL hKb hsub
  -- evaluation at `x`
  have hxΩ : x ∈ Ω := ⟨hyx, mem_eball_ofReal_iff.2 (by rw [distFn_comm]; linarith)⟩
  have hKx := hmax x hxΩ
  simp only [zero_add, hK, hW, radialBarrier, max_eq_right hyx.le] at hKx
  set d := distFn y x with hd
  have hd0 : 0 < d := hc0.trans hyx
  have hdρ : d ≤ ρ := by rw [hd, distFn_comm]; exact hy
  have hpow : (2 : ℝ) ^ n ≤ (2 * ρ / d) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by rw [le_div_iff₀ hd0]; linarith) n
  have h2n : (n : ℝ) + 1 ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    exact_mod_cast this
  have hAd : A / d ^ n = B * (2 * ρ / d) ^ n := by rw [hA, div_pow, mul_div_assoc]
  rw [hAd] at hKx
  have hn0' : (n : ℝ) ≠ 0 := (show (0 : ℝ) < n by linarith).ne'
  have hBn : B * n = 4 * c₀ * ρ ^ 2 := by rw [hB, div_mul_cancel₀ _ hn0']
  have h4 : 4 * c₀ * ρ ^ 2 = 4 * τ * ρ ^ 2 + 4 * η := by rw [hc₀]; field_simp
  have : B * ((n : ℝ) + 1) ≤ B * (2 * ρ / d) ^ n :=
    mul_le_mul_of_nonneg_left (h2n.trans hpow) hB0.le
  have hτρ : 0 < τ * ρ ^ 2 := by positivity
  nlinarith

end IntermediateCurvature
