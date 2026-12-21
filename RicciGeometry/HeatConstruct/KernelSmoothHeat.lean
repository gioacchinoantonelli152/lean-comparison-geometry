module

public import RicciGeometry.HeatConstruct.KernelSmoothJoint
public import RicciGeometry.HeatConstruct.KernelInitSmooth
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The heat equation for the eigen-series

* `heatKSm_hasDerivAt_series`: termwise time derivative of `c₀ + ∑ e^{-λ_i s} β_i`;
* `heatKSm_fundamental`: a continuous function integrating to `0` against every smooth function
  vanishes;
* `heatKSm_rlap_series`: weak-form computation of the Laplacian of a series `c₀ + ∑ β_i φ_i`
  (Green's identity and `Δ φ_i = -λ_i φ_i`), given that the series is smooth.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Termwise time derivative of a heat series. -/
theorem heatKSm_hasDerivAt_series {ι : Type*} {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) (β : ι → ℝ)
    (hβ : ∀ s : ℝ, 0 < s → Summable (fun i => |β i| * (1 + lam i) * Real.exp (-lam i * s)))
    (c₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => c₀ + ∑' i, Real.exp (-lam i * s) * β i)
      (∑' i, -lam i * Real.exp (-lam i * t) * β i) t := by
  have hd : ∀ i (s : ℝ), HasDerivAt (fun s : ℝ => Real.exp (-lam i * s) * β i)
      (-lam i * Real.exp (-lam i * s) * β i) s := fun i s => by
    have := (((hasDerivAt_id' s).const_mul (-lam i)).exp).mul_const (β i)
    convert this using 1
    ring
  have hu : Summable (fun i => |β i| * (1 + lam i) * Real.exp (-lam i * (t / 2))) :=
    hβ (t / 2) (by positivity)
  have hb : ∀ i s, s ∈ Ioi (t / 2) → ‖-lam i * Real.exp (-lam i * s) * β i‖ ≤
      |β i| * (1 + lam i) * Real.exp (-lam i * (t / 2)) := by
    intro i s hs
    have hli := hl i
    have hs' : t / 2 < s := hs
    have e1 : Real.exp (-lam i * s) ≤ Real.exp (-lam i * (t / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hli,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    calc lam i * Real.exp (-lam i * s) * |β i| ≤ (1 + lam i) * Real.exp (-lam i * (t / 2)) * |β i| := by
          gcongr
          linarith
      _ = _ := by ring
  have h0 : ∀ s : ℝ, 0 < s → Summable (fun i => Real.exp (-lam i * s) * β i) := by
    intro s hs
    refine Summable.of_norm_bounded (hβ s hs) fun i => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have := hl i
    calc Real.exp (-lam i * s) * |β i| ≤ Real.exp (-lam i * s) * (|β i| * (1 + lam i)) := by
          gcongr
          nlinarith [abs_nonneg (β i)]
      _ = _ := by ring
  have := hasDerivAt_tsum_of_isPreconnected (t := Ioi (t / 2)) hu isOpen_Ioi isPreconnected_Ioi
    (fun i s _ => hd i s) hb (y₀ := t) (by show t / 2 < t; linarith) (h0 t ht) (y := t) (by show t / 2 < t; linarith)
  exact this.const_add c₀

section Fundamental

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem heatKSm_fundamental_aux {g : M → ℝ} (hg : Continuous g)
    (h0 : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∫ z, g z * ψ z ∂μ = 0) (x : M) :
    ¬ 0 < g x := by
  intro hx
  have hU : {z | 0 < g z} ∈ 𝓝 x := hg.continuousAt.eventually (lt_mem_nhds hx)
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, 𝔼 n)) x).mem_iff.1 hU
  have hpos : 0 < ∫ z, g z * b z ∂μ := by
    refine (hg.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun z ↦ ?_) (x := x) ?_
    · by_cases hz : b z = 0
      · simp [hz]
      · have : z ∈ tsupport b := subset_tsupport _ hz
        have h1 : 0 < g z := hb this
        have h2 : 0 ≤ b z := b.nonneg
        simp only [Pi.zero_apply]
        positivity
    · rw [b.eq_one]
      simpa using hx.ne'
  exact hpos.ne' (h0 b b.contMDiff)

/-- A continuous function integrating to zero against all smooth functions vanishes. -/
theorem heatKSm_fundamental {g : M → ℝ} (hg : Continuous g)
    (h0 : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∫ z, g z * ψ z ∂μ = 0) (x : M) :
    g x = 0 := by
  have h1 := heatKSm_fundamental_aux hg h0 x
  have h2 := heatKSm_fundamental_aux (n := n) (μ := μ) (g := fun z => -g z) hg.neg (fun ψ hψ => by
    simp only [neg_mul, integral_neg, h0 ψ hψ, neg_zero]) x
  simp only [Left.neg_pos_iff, not_lt] at h1 h2
  exact le_antisymm h1 (by linarith)

end Fundamental

end RicciGeometry
