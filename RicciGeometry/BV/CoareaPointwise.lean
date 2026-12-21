module

public import RicciGeometry.BV.Subadditive
public import IntermediateCurvature.Analysis.ChengYauCalculus
public import IntermediateCurvature.Analysis.MaxPrinciple
public import IntermediateCurvature.Analysis.ChengYauEstimate
public import IntermediateCurvature.Analysis.BochnerPointwise

/-!
# The ramp functions `φ_{ε,t}(s) = min (max ((s - t)/ε) 0) 1` and a pointwise gradient bound

Auxiliary step for the "≥" half of the coarea formula for locally Lipschitz functions
(Theorem 6.10, `RicciGeometry/BV/CoareaLipschitz.lean`): `φ_{ε,t} ∘ f` is a locally Lipschitz
approximation of `χ_{f > t}`, and where `f` is differentiable
`|∇(φ_{ε,t} ∘ f)| ≤ ε⁻¹ 1_{t<f<t+ε} |∇f|`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The ramp: `0` below `t`, `1` above `t + ε`, affine with slope `ε⁻¹` in between. -/
def ramp (ε t s : ℝ) : ℝ := min (max ((s - t) / ε) 0) 1

theorem ramp_nonneg (ε t s : ℝ) : 0 ≤ ramp ε t s := le_min (le_max_right _ _) zero_le_one

theorem ramp_le_one (ε t s : ℝ) : ramp ε t s ≤ 1 := min_le_right _ _

theorem ramp_eq_zero {ε t s : ℝ} (h : s ≤ t) (hε : 0 < ε) : ramp ε t s = 0 := by
  have : (s - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [ramp, max_eq_right this]

theorem ramp_eq_one {ε t s : ℝ} (h : t + ε ≤ s) (hε : 0 < ε) : ramp ε t s = 1 := by
  have : 1 ≤ (s - t) / ε := by rw [le_div_iff₀ hε]; linarith
  simp [ramp, max_eq_left (zero_le_one.trans this), this]

theorem ramp_eq_of_mem {ε t s : ℝ} (h1 : t < s) (h2 : s < t + ε) (hε : 0 < ε) :
    ramp ε t s = (s - t) / ε := by
  have a : 0 ≤ (s - t) / ε := div_nonneg (by linarith) hε.le
  have b : (s - t) / ε ≤ 1 := by rw [div_le_iff₀ hε]; linarith
  simp [ramp, max_eq_left a, b]

theorem lipschitzWith_ramp {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    LipschitzWith (Real.toNNReal ε⁻¹) (ramp ε t) := by
  have h1 : LipschitzWith (Real.toNNReal ε⁻¹) (fun s : ℝ ↦ (s - t) / ε) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
      abs_div, abs_of_pos hε, Real.coe_toNNReal _ (inv_nonneg.2 hε.le), div_eq_inv_mul]
  have h2 : LipschitzWith 1 (fun s : ℝ ↦ max s 0) := by
    simpa using (LipschitzWith.id (α := ℝ)).max_const 0
  have h3 : LipschitzWith 1 (fun s : ℝ ↦ min s 1) := by
    simpa using (LipschitzWith.id (α := ℝ)).min_const 1
  have h := h3.comp (h2.comp h1)
  simp only [one_mul, Function.comp_def] at h
  exact h

theorem locallyLipschitzOn_ramp_comp {M : Type u} [EMetricSpace M] {A : Set M} {f : M → ℝ}
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (hf : LocallyLipschitzOn A f) :
    LocallyLipschitzOn A (fun x ↦ ramp ε t (f x)) := by
  intro x hx
  obtain ⟨K, s, hs, hK⟩ := hf hx
  exact ⟨Real.toNNReal ε⁻¹ * K, s, hs, (lipschitzWith_ramp hε t).comp_lipschitzOnWith hK⟩

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The gradient is `0` at points of non-differentiability (junk value). -/
theorem rgrad_eq_zero_of_not_mdifferentiableAt' {g : M → ℝ} {x : M}
    (h : ¬ MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) g x) : rgrad (E := 𝔼 n) g x = 0 := by
  refine (eq_rgrad_iff.2 fun v ↦ ?_).symm
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h]

/-- The gradient vanishes at a local minimum (differentiable or not). -/
theorem rgrad_eq_zero_of_isLocalMin' {g : M → ℝ} {x : M} (hmin : IsLocalMin g x) :
    rgrad (E := 𝔼 n) g x = 0 := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) g x
  · have h1 : rgrad (E := 𝔼 n) (fun z ↦ -g z) x = 0 :=
      rgrad_eq_zero_of_isLocalMax hd.neg
        ((show ∀ᶠ z in 𝓝 x, g x ≤ g z from hmin).mono fun z hz ↦ neg_le_neg hz)
    rw [rgrad_neg] at h1
    simpa using h1
  · exact rgrad_eq_zero_of_not_mdifferentiableAt' hd

theorem rgrad_eq_zero_of_isLocalMax' {g : M → ℝ} {x : M} (hmax : IsLocalMax g x) :
    rgrad (E := 𝔼 n) g x = 0 := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) g x
  · exact rgrad_eq_zero_of_isLocalMax hd hmax
  · exact rgrad_eq_zero_of_not_mdifferentiableAt' hd

/-- Pointwise bound at a point where `f` is continuous and differentiable:
`|∇(φ_{ε,t} ∘ f)| ≤ ε⁻¹ 1_{t < f < t + ε} |∇ f|`. -/
theorem norm_rgrad_ramp_le {f : M → ℝ} {x : M} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (hfc : ContinuousAt f x) (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f x) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ ramp ε t (f z)) x‖ ≤
      (if t < f x ∧ f x < t + ε then ε⁻¹ * ‖rgrad (E := 𝔼 n) f x‖ else 0) := by
  have zero_of : (∀ᶠ z in 𝓝 x, ramp ε t (f z) = ramp ε t (f x)) →
      rgrad (E := 𝔼 n) (fun z ↦ ramp ε t (f z)) x = 0 := fun h ↦ by
    rw [rgrad_congr (g := fun _ ↦ ramp ε t (f x)) h]
    exact rgrad_const _ _
  by_cases h1 : f x < t
  · have : ¬ (t < f x ∧ f x < t + ε) := fun h ↦ by linarith [h.1]
    rw [if_neg this, zero_of]; · simp
    filter_upwards [hfc.eventually (gt_mem_nhds h1)] with z hz
    rw [ramp_eq_zero hz.le hε, ramp_eq_zero h1.le hε]
  by_cases h2 : t + ε < f x
  · have : ¬ (t < f x ∧ f x < t + ε) := fun h ↦ by linarith [h.2]
    rw [if_neg this, zero_of]; · simp
    filter_upwards [hfc.eventually (lt_mem_nhds h2)] with z hz
    rw [ramp_eq_one hz.le hε, ramp_eq_one h2.le hε]
  rcases (not_lt.1 h1).eq_or_lt with h3 | h3
  · -- `f x = t`: a local minimum of the ramp
    have : ¬ (t < f x ∧ f x < t + ε) := fun h ↦ by linarith [h.1]
    rw [if_neg this, rgrad_eq_zero_of_isLocalMin']; · simp
    refine Eventually.of_forall fun z ↦ ?_
    show ramp ε t (f x) ≤ ramp ε t (f z)
    rw [ramp_eq_zero h3.ge hε]
    exact ramp_nonneg _ _ _
  rcases (not_lt.1 h2).eq_or_lt with h4 | h4
  · have : ¬ (t < f x ∧ f x < t + ε) := fun h ↦ by linarith [h.2]
    rw [if_neg this, rgrad_eq_zero_of_isLocalMax']; · simp
    refine Eventually.of_forall fun z ↦ ?_
    show ramp ε t (f z) ≤ ramp ε t (f x)
    rw [ramp_eq_one h4.ge hε]
    exact ramp_le_one _ _ _
  · rw [if_pos ⟨h3, h4⟩]
    have hnear : (fun z ↦ ramp ε t (f z)) =ᶠ[𝓝 x] fun z ↦ (fun s : ℝ ↦ (s - t) / ε) (f z) := by
      filter_upwards [hfc.eventually (lt_mem_nhds h3), hfc.eventually (gt_mem_nhds h4)] with z hz1 hz2
      exact ramp_eq_of_mem hz1 hz2 hε
    have hd : DifferentiableAt ℝ (fun s : ℝ ↦ (s - t) / ε) (f x) := by fun_prop
    rw [rgrad_congr hnear, rgrad_comp hd hf]
    have : deriv (fun s : ℝ ↦ (s - t) / ε) (f x) = ε⁻¹ := by
      simp [deriv_div_const]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]

end RicciGeometry
