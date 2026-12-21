module

public import IntermediateCurvature.PDE.Poisson2

/-!
# Variational solution of `Δu = f` on a closed manifold

Given a global Poincaré inequality for smooth mean-zero functions (hypothesis `hP`; proved
separately in `RicciGeometry/Poisson/GlobalPoincare`), we produce, for a smooth `f` with `∫ f = 0`,
a *closed Poisson sequence* `φ_k`: smooth mean-zero functions, fast Cauchy in `L²(μ)` (constant
`C`) and in the Dirichlet energy, with the Euler–Lagrange identity in the limit

  `∫ f ψ dμ + ∫ ⟪∇φ_k, ∇ψ⟫ dμ → 0`  for every smooth `ψ`.

This is the closed-manifold, general-right-hand-side analogue of `IntermediateCurvature.PDE.IsPoissonSeq`
(there: test functions on `U`, constant right-hand side).

Route: `J(a) = ½∫‖∇a‖² + ∫ f a` over smooth mean-zero `a` is bounded below by `hP` and
`2 f a ≥ -(a²/C') - C' f²`; `exists_minimizing_seq` gives a fast-Cauchy minimizing sequence;
`hP` upgrades Dirichlet-Cauchy to `L²`-Cauchy; test functions are shifted by their average.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `φ` is a **closed Poisson sequence** for `Δu = f` (`L²` constant `C`): smooth mean-zero
functions, fast Cauchy in `L²(μ)` and in the Dirichlet energy, whose first variation against every
smooth `ψ` tends to `0`: `∫ f ψ + ∫ ⟪∇φ_k, ∇ψ⟫ → 0`. -/
def IsClosedPoissonSeq (μ : Measure M) (f : M → ℝ) (C : ℝ) (φ : ℕ → M → ℝ) : Prop :=
  (∀ k, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ k)) ∧ (∀ k, ∫ x, φ k x ∂μ = 0) ∧
    (∀ N k l, N ≤ k → N ≤ l → ∫ x, (φ k x - φ l x) ^ 2 ∂μ ≤ C * (1 / 4 : ℝ) ^ N) ∧
    (∀ N k l, N ≤ k → N ≤ l →
      ∫ x, ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N) ∧
    ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ →
      Tendsto (fun k ↦ ∫ x, f x * ψ x ∂μ + dirE (n := n) μ (φ k) ψ) atTop (𝓝 0)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The gradient of a constant function vanishes. -/
theorem rgrad_const_fn (c : ℝ) (x : M) : rgrad (E := 𝔼 n) (fun _ : M ↦ c) x = 0 := by
  refine (eq_rgrad_iff.mpr fun v ↦ ?_).symm
  simp [mvfderiv, mfderiv_const]

section Closed

variable [CompactSpace M]

/-- Smooth functions on a closed manifold are integrable. -/
theorem integrable_of_contMDiff_closed (hμ : IsRiemannianVolume n M μ) {g : M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) : Integrable g μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

omit [BorelSpace M] [CompactSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Adding a constant does not change the Dirichlet pairing. -/
theorem dirE_sub_const {a ψ : M → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ) (c : ℝ) :
    dirE (n := n) μ a (fun x ↦ ψ x - c) = dirE (n := n) μ a ψ := by
  unfold dirE
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  have h : (fun x ↦ ψ x - c) = ψ - fun _ ↦ c := rfl
  rw [h, rgrad_sub ((hψ x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    rgrad_const_fn, sub_zero]

/-- **Variational Poisson sequence on a closed manifold.** -/
theorem exists_isClosedPoissonSeq (hμ : IsRiemannianVolume n M μ) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ u : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u → ∫ x, u x ∂μ = 0 →
      ∫ x, u x ^ 2 ∂μ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 ∂μ)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    ∃ φ : ℕ → M → ℝ, IsClosedPoissonSeq (n := n) μ f C φ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hfin : IsFiniteMeasure μ := ⟨by
    have := (isCompact_univ (X := M)).measure_lt_top (μ := μ); exact this⟩
  have hint := fun {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) ↦
    integrable_of_contMDiff_closed hμ hg
  -- the space of smooth mean-zero functions
  let V : Submodule ℝ (M → ℝ) :=
    { carrier := {g | ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g ∧ ∫ x, g x ∂μ = 0}
      add_mem' := fun {a b} ha hb ↦ ⟨ha.1.add hb.1, by
        show ∫ x, (a x + b x) ∂μ = 0
        rw [integral_add (hint ha.1) (hint hb.1), ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨contMDiff_const, by simp⟩
      smul_mem' := fun c {a} ha ↦ ⟨(contMDiff_const (I := 𝓘(ℝ, 𝔼 n)) (I' := 𝓘(ℝ, ℝ))
        (c := c) (n := ∞)).smul ha.1, by
        show ∫ x, c * a x ∂μ = 0
        rw [integral_const_mul, ha.2, mul_zero]⟩ }
  have hV : ∀ a : V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (a : M → ℝ) ∧ ∫ x, (a : M → ℝ) x ∂μ = 0 :=
    fun a ↦ a.2
  set B : V → V → ℝ := fun a b ↦ dirE (n := n) μ (a : M → ℝ) (b : M → ℝ) with hB
  set ℓ : V → ℝ := fun b ↦ ∫ x, f x * (b : M → ℝ) x ∂μ with hℓ
  have hfb : ∀ a : V, Integrable (fun x ↦ f x * (a : M → ℝ) x) μ := fun a ↦ hint (hf.mul (hV a).1)
  have hdirint : ∀ a b : V, Integrable (fun x ↦ ⟪rgrad (E := 𝔼 n) (a : M → ℝ) x,
      rgrad (E := 𝔼 n) (b : M → ℝ) x⟫) μ := fun a b ↦
    integrable_inner_rgrad hμ (hV a).1 (hV b).1 (HasCompactSupport.of_compactSpace _)
  have hBadd : ∀ a b c : V, B (a + b) c = B a c + B b c := fun a b c ↦
    dirE_add_left hμ (U := univ) (φ := (c : M → ℝ)) (hV a).1 (hV b).1
      ⟨(hV c).1, HasCompactSupport.of_compactSpace _, subset_univ _⟩
  have hBsmul : ∀ (t : ℝ) (a b : V), B (t • a) b = t * B a b := fun t a b ↦
    dirE_smul_left (hV a).1 t
  have hℓadd : ∀ a b : V, ℓ (a + b) = ℓ a + ℓ b := fun a b ↦ by
    simp only [hℓ, Submodule.coe_add, Pi.add_apply, mul_add]
    rw [integral_add (hfb a) (hfb b)]
  have hℓsmul : ∀ (t : ℝ) (a : V), ℓ (t • a) = t * ℓ a := fun t a ↦ by
    simp only [hℓ, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  set C' := C + 1 with hC'
  have hC'0 : 0 < C' := by linarith
  have hf2 : Integrable (fun x ↦ C' * f x ^ 2) μ := (hint (hf.pow 2)).const_mul C'
  have hbd : ∀ a : V, -(∫ x, C' * f x ^ 2 ∂μ) ≤ B a a + 2 * ℓ a := by
    intro a
    have ha2 : Integrable (fun x ↦ -(((a : M → ℝ) x ^ 2) / C')) μ :=
      ((hint ((hV a).1.pow 2)).div_const C').neg
    have hpt : (fun x ↦ -(((a : M → ℝ) x ^ 2) / C') - C' * f x ^ 2) ≤
        fun x ↦ 2 * f x * (a : M → ℝ) x := fun x ↦ two_mul_mul_ge (f x) _ C' hC'0
    have hmono : ∫ x, (-(((a : M → ℝ) x ^ 2) / C') - C' * f x ^ 2) ∂μ ≤
        ∫ x, 2 * f x * (a : M → ℝ) x ∂μ :=
      integral_mono (ha2.sub hf2) (((hfb a).const_mul 2).congr
        (Eventually.of_forall fun x ↦ by simp only; ring)) hpt
    rw [integral_sub ha2 hf2, integral_neg, integral_div] at hmono
    have h3 : ∫ x, 2 * f x * (a : M → ℝ) x ∂μ = 2 * ℓ a := by
      rw [hℓ]; simp only; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [h3] at hmono
    have hPa := hP _ (hV a).1 (hV a).2
    have hBa : B a a = ∫ x, ‖rgrad (E := 𝔼 n) (a : M → ℝ) x‖ ^ 2 ∂μ := dirE_self_eq _
    have hB0 : 0 ≤ B a a := dirE_self_nonneg _
    have h1 : (∫ x, (a : M → ℝ) x ^ 2 ∂μ) / C' ≤ B a a := by
      rw [div_le_iff₀ hC'0]
      nlinarith
    linarith
  obtain ⟨φ, hφ1, hφ2⟩ := exists_minimizing_seq B ℓ hBadd hBsmul (fun a b ↦ dirE_comm _ _)
    (fun a ↦ dirE_self_nonneg _) hℓadd hℓsmul hbd
  have hE : ∀ N k l, N ≤ k → N ≤ l →
      dirE (n := n) μ ((φ k : M → ℝ) - (φ l : M → ℝ)) ((φ k : M → ℝ) - (φ l : M → ℝ)) ≤
        (1 / 4 : ℝ) ^ N := fun N k l hk hl ↦ by simpa [hB] using hφ1 N k l hk hl
  refine ⟨fun k ↦ (φ k : M → ℝ), fun k ↦ (hV (φ k)).1, fun k ↦ (hV (φ k)).2,
    fun N k l hk hl ↦ ?_, fun N k l hk hl ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have h1 := hP _ ((hV (φ k)).1.sub (hV (φ l)).1) (by
      have : ((φ k : M → ℝ) - (φ l : M → ℝ)) ∈ V := V.sub_mem (φ k).2 (φ l).2
      exact this.2)
    have h2 := hE N k l hk hl
    rw [dirE_self_eq] at h2
    calc ∫ x, ((φ k : M → ℝ) x - (φ l : M → ℝ) x) ^ 2 ∂μ
        = ∫ x, ((φ k : M → ℝ) - (φ l : M → ℝ)) x ^ 2 ∂μ := rfl
      _ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) ((φ k : M → ℝ) - (φ l : M → ℝ)) x‖ ^ 2 ∂μ := h1
      _ ≤ C * (1 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_left h2 hC
  · have h2 := hE N k l hk hl
    rwa [dirE_self_eq] at h2
  · -- shift ψ by its average
    set c : ℝ := ⨍ x, ψ x ∂μ with hc
    have hψ' : (fun x ↦ ψ x - c) ∈ V := ⟨hψ.sub contMDiff_const, by
      simpa [hc] using integral_sub_average μ ψ⟩
    have h := hφ2 ⟨_, hψ'⟩
    have e1 : ∀ k, ℓ ⟨_, hψ'⟩ + B (φ k) ⟨_, hψ'⟩ =
        ∫ x, f x * ψ x ∂μ + dirE (n := n) μ (φ k) ψ := by
      intro k
      have e2 : ℓ ⟨_, hψ'⟩ = ∫ x, f x * ψ x ∂μ := by
        simp only [hℓ]
        have : ∀ x, f x * (ψ x - c) = f x * ψ x - c * f x := fun x ↦ by ring
        simp_rw [this]
        rw [integral_sub (hint (hf.mul hψ) : Integrable (fun x ↦ f x * ψ x) μ)
          ((hint hf).const_mul c), integral_const_mul, hf0]
        ring
      rw [e2]
      simp only [hB]
      rw [dirE_sub_const hψ]
    simpa only [e1] using h

end Closed

end RicciGeometry
