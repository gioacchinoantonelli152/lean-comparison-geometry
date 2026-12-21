module

public import IntermediateCurvature.Splitting.Polarization
public import IntermediateCurvature.Splitting.Replacement
public import IntermediateCurvature.Splitting.Frame

/-!
# Step E of Prop 2.2, part 2: orthogonality by polarization

`U = B_{16r}(x)`. A **harmonic replacement** `IsHarmonicRepl μ U β u` (smooth data `β`, `u` smooth
and harmonic on `U`, `u - β ∈ H¹₀(U)`) is what `exists_harmonic_replacement` produces; the frame
versions `IsSplitFrame.exists_repl_q` / `IsSplitFrame.exists_repl_p` read the far bounds and the
excess bounds directly off an `IsSplitFrame`.

For three replacements with `|β₃ - (β₁ + β₂)/√2| ≤ A` on `B̄_{16r}(x)`:
* `H = u₃ - (u₁ + u₂)/√2` is harmonic on `U` with `H - (β₃ - (β₁ + β₂)/√2) ∈ H¹₀(U)` (linearity of
  `IsH10Limit`), so `|H| ≤ A` on `U` (maximum principle), and Caccioppoli at `s = 8r` gives
  **`setIntegral_norm_rgrad_polar_le`**: `∫_{B_{8r}} ‖∇u₃ - (∇u₁ + ∇u₂)/√2‖² ≤ (A/r)² μ(U)`;
* with `‖∇u₃‖ ≤ C` on `B_{8r}` and `abs_inner_le_polar`,
  **`setIntegral_abs_inner_rgrad_le_polar`**:
  `∫_{B_{8r}} |⟪∇u₁, ∇u₂⟫| ≤ ∫_{B_{8r}} |‖∇u₃‖² - 1| + (∫_{B_{8r}} |‖∇u₁‖² - 1| + ∫_{B_{8r}} |‖∇u₂‖² - 1|)/2
    + (2 C (A/r) + (A/r)²) μ(U)`.
For a split frame and replacements within `δ` of the half differences, `A = Ψ r + 3δ`
(`abs_polar_approx_le`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Error arithmetic: data `δ`-close to half differences satisfying the polarization relation
with error `E` satisfy it with error `E + 3δ`. -/
theorem abs_polar_approx_le {β₁ β₂ β₃ b₁ b₂ b₃ δ E : ℝ} (h₁ : |β₁ - b₁| ≤ δ) (h₂ : |β₂ - b₂| ≤ δ)
    (h₃ : |β₃ - b₃| ≤ δ) (hp : |b₃ - (b₁ + b₂) / √2| ≤ E) :
    |β₃ - (β₁ + β₂) / √2| ≤ E + 3 * δ := by
  have hs : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h₁
  have h12 : |(β₁ - b₁ + (β₂ - b₂)) / √2| ≤ 2 * δ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2), div_le_iff₀ (by positivity)]
    calc |β₁ - b₁ + (β₂ - b₂)| ≤ |β₁ - b₁| + |β₂ - b₂| := abs_add_le _ _
      _ ≤ 2 * δ := by linarith
      _ ≤ 2 * δ * √2 := by nlinarith
  have e : β₃ - (β₁ + β₂) / √2 =
      (β₃ - b₃) + (b₃ - (b₁ + b₂) / √2) - (β₁ - b₁ + (β₂ - b₂)) / √2 := by ring
  rw [e]
  calc _ ≤ |(β₃ - b₃) + (b₃ - (b₁ + b₂) / √2)| + |(β₁ - b₁ + (β₂ - b₂)) / √2| := abs_sub _ _
    _ ≤ |β₃ - b₃| + |b₃ - (b₁ + b₂) / √2| + |(β₁ - b₁ + (β₂ - b₂)) / √2| := by
        gcongr; exact abs_add_le _ _
    _ ≤ E + 3 * δ := by linarith

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- A **harmonic replacement** on `U`: smooth compactly supported data `β`, `u` smooth and harmonic on `U`,
`u - β ∈ H¹₀(U)`. -/
structure IsHarmonicRepl (μ : Measure M) (U : Set M) (β u : M → ℝ) : Prop where
  smooth_data : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ β
  supp_data : HasCompactSupport β
  smooth : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U
  harm : ∀ y ∈ U, rlap (𝔼 n) u y = 0
  h10 : PDE.IsH10Limit (n := n) μ U (u - β)

/-! ### Frame versions of the harmonic replacement -/

section Frame

variable {k : ℕ} {Ψ L r ε δ : ℝ} {x : M} {q₁ q₂ : Fin k → M} {p₁ p₂ : Fin k → Fin k → M}

/-- Harmonic replacement of the coordinate half difference `b_a` of a split frame. -/
theorem IsSplitFrame.exists_repl_q (hF : IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂) (hn : 1 ≤ n)
    (hμ : IsRiemannianVolume n M μ) (hε : 0 ≤ ε) (hr : 0 < r) (hL : 128 ≤ L) (hΨ : 0 ≤ Ψ)
    (hδ : 0 < δ) (hδr : δ ≤ r) (hRic : RicciGE n M (-(ε / r ^ 2))) (a : Fin k) :
    ∃ β u : M → ℝ, IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β u ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
        |β y - halfDiffFn (q₁ a) (q₂ a) x y| ≤ δ) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), |u y| ≤ 17 * r) ∧
      ∫ y in eball x (ENNReal.ofReal (16 * r)), ‖rgrad (E := 𝔼 n) u y -
          rgrad (E := 𝔼 n) (halfDiffFn (q₁ a) (q₂ a) x) y‖ ^ 2 ∂μ ≤
        136 * splitTau n ε L * (μ (eball x (ENNReal.ofReal (16 * r)))).toReal +
          Ψ * (2 * splitTau n ε L + 1) * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal +
            6 * δ := by
  obtain ⟨β, u, h1, h1', h2, h3, h4, h5, h6, h7⟩ := exists_harmonic_replacement (μ := μ) hn hμ hε hr
    hL hΨ hδ hδr hRic (hF.far_q a).1 (hF.far_q a).2 (hF.excess_q a)
  exact ⟨β, u, ⟨h1, h1', h3, h4, h5⟩, h2, h6, h7⟩

/-- Harmonic replacement of the diagonal half difference `b_{ab}` (`a < b`) of a split frame. -/
theorem IsSplitFrame.exists_repl_p (hF : IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂) (hn : 1 ≤ n)
    (hμ : IsRiemannianVolume n M μ) (hε : 0 ≤ ε) (hr : 0 < r) (hL : 128 ≤ L) (hΨ : 0 ≤ Ψ)
    (hδ : 0 < δ) (hδr : δ ≤ r) (hRic : RicciGE n M (-(ε / r ^ 2))) {a b : Fin k} (hab : a < b) :
    ∃ β u : M → ℝ, IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β u ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
        |β y - halfDiffFn (p₁ a b) (p₂ a b) x y| ≤ δ) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), |u y| ≤ 17 * r) ∧
      ∫ y in eball x (ENNReal.ofReal (16 * r)), ‖rgrad (E := 𝔼 n) u y -
          rgrad (E := 𝔼 n) (halfDiffFn (p₁ a b) (p₂ a b) x) y‖ ^ 2 ∂μ ≤
        136 * splitTau n ε L * (μ (eball x (ENNReal.ofReal (16 * r)))).toReal +
          Ψ * (2 * splitTau n ε L + 1) * (μ (eball x (ENNReal.ofReal (32 * r)))).toReal +
            6 * δ := by
  obtain ⟨β, u, h1, h1', h2, h3, h4, h5, h6, h7⟩ := exists_harmonic_replacement (μ := μ) hn hμ hε hr
    hL hΨ hδ hδr hRic (hF.far_p a b hab).1 (hF.far_p a b hab).2 (hF.excess_p a b hab)
  exact ⟨β, u, ⟨h1, h1', h3, h4, h5⟩, h2, h6, h7⟩

omit [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The polarization relation for the replacement data of a split frame: if the data are
`δ`-close to the half differences on `B̄_{16r}(x)`, then
`|β_{ab} - (β_a + β_b)/√2| ≤ Ψ r + 3δ` there. -/
theorem IsSplitFrame.abs_polar_data_le (hF : IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂) (hr : 0 < r)
    {a b : Fin k} (hab : a < b) {β₁ β₂ β₃ : M → ℝ}
    (h₁ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₁ y - halfDiffFn (q₁ a) (q₂ a) x y| ≤ δ)
    (h₂ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β₂ y - halfDiffFn (q₁ b) (q₂ b) x y| ≤ δ)
    (h₃ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
      |β₃ y - halfDiffFn (p₁ a b) (p₂ a b) x y| ≤ δ) :
    ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
      |β₃ y - (β₁ y + β₂ y) / √2| ≤ Ψ * r + 3 * δ := fun y hy ↦
  abs_polar_approx_le (h₁ y hy) (h₂ y hy) (h₃ y hy) (hF.polar a b hab y
    (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)) hy))

end Frame

end IntermediateCurvature
