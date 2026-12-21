module

public import ReifenbergCheegerColding.Limit.Holder
public import ReifenbergCheegerColding.Limit.CompactCoverage
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Consumer half: a pulled-back approximation package on the Euclidean ball `ball 0 r`
(`r ≤ 1`) with values in a complete metric space yields the exact conclusion of
Theorem 1.2 (bi-Hölder limit, protected coverage, bijective dilation by `r`). -/

@[expose] public section

open Set Metric Filter Topology

universe u

namespace ReifenbergCheegerColding

theorem gigliViolo_conclusion_of_package (n : ℕ) {Z : Type u} [MetricSpace Z] [CompleteSpace Z]
    (z₀ : Z) (r C c₁ c₂ ε b a c₀ d η ρ₀ : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε) (hb : 0 < b) (hb' : b < 1 / 10)
    (hsmall : C * ε < 1 / 100)
    (f : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → Z)
    (ρ : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → ℝ)
    (hρ : ∀ i x y, 0 ≤ ρ i x y)
    (hρ₀ : ∀ x y, ρ 0 x y = dist x y)
    (hinitial : ∀ x y, c₁ * dist x y ≤ ρ 1 x y ∧ ρ 1 x y ≤ c₂ * dist x y)
    (hmul : ∀ i, 1 ≤ i → ∀ x y,
      (1 + 2 * C * ε)⁻¹ * ρ i x y ≤ ρ (i + 1) x y ∧
      ρ (i + 1) x y ≤ (1 + 2 * C * ε) * ρ i x y)
    (herr : ∀ i, 1 ≤ i → ∀ x y,
      |ρ i x y - dist (f i x) (f i y)| ≤ (C * ε * b) * (1 / 2 : ℝ) ^ i)
    (hzero : ∀ x, dist (f 1 x) (f 0 x) ≤ b / 100)
    (hmove : ∀ i, 1 ≤ i → ∀ x,
      dist (f (i + 1) x) (f i x) ≤ 2 * (C * ε * b) * (1 / 2 : ℝ) ^ i)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he_bound : ∀ i, e i ≤ η)
    (he_zero : 2 * (C * ε * b) + b / 100 ≤ e 0)
    (he_pos : ∀ i, 1 ≤ i → 4 * (C * ε * b) * (1 / 2 : ℝ) ^ i ≤ e i)
    (hdense : ∀ i (z : Z), z ∈ Metric.ball z₀ (1 / 2) → ∃ x, dist (f i x) z ≤ e i)
    (hcenter : dist (f 0 ⟨0, Metric.mem_ball_self hr⟩) z₀ ≤ c₀)
    (hdist : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      dist (x : EuclideanSpace ℝ (Fin n)) 0 ≤
        dist (f 0 x) (f 0 ⟨0, Metric.mem_ball_self hr⟩) + a)
    (hmoveAll : ∀ i x, dist (f i x) (f 0 x) ≤ d)
    (hρ₀r : ρ₀ < r) (hbudget : 1 / 2 + a + c₀ + d + η ≤ ρ₀) :
    ∃ (F : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → Z) (β H K : ℝ),
      0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
      (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
      (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) ∧
      Metric.ball z₀ (1 / 2) ⊆ range F := by
  set E := EuclideanSpace ℝ (Fin n) with hE
  have hdiam : ∀ x y : Metric.ball (0 : E) r, dist x y ≤ 2 := by
    intro x y
    have hx := x.2
    have hy := y.2
    rw [mem_ball_zero_iff] at hx hy
    have : dist (x : E) y ≤ ‖(x : E)‖ + ‖(y : E)‖ := by
      simpa [dist_eq_norm] using norm_sub_le (x : E) (y : E)
    change dist (x : E) (y : E) ≤ 2
    linarith
  obtain ⟨F, β, H, K, -, hβ0, hβ1, hH, hK, -, hFi, hF0, hinj, hHold, hlow⟩ :=
    exists_biHolder_limit_of_metric_approximations C c₁ c₂ ε b hC hc₁ hc₂ hε hb hb' hsmall hdiam
      f ρ hρ hρ₀ hinitial hmul herr hzero hmove
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hc : Continuous (fun y : Metric.ball (0 : E) r => H * dist y x ^ β) :=
      continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
        (fun _ => Or.inr hβ0.le))
    have ht := hc.tendsto x
    simp only [dist_self, Real.zero_rpow hβ0.ne', mul_zero] at ht
    exact squeeze_zero (fun _ => dist_nonneg) (fun y => hHold y x) ht
  have hcov : Metric.ball z₀ (1 / 2) ⊆ range F := by
    refine subset_range_of_protected_approximation (U := Metric.ball (0 : E) r)
      ⟨0, Metric.mem_ball_self hr⟩ z₀ (Metric.ball z₀ (1 / 2)) F hcont f (f 0) e he
      a c₀ d η (1 / 2) ρ₀ ?_ hbudget Metric.ball_subset_closedBall he_bound hcenter hdist
      hmoveAll ?_ hdense
    · intro u hu
      rw [mem_closedBall] at hu
      rw [mem_ball]
      change dist u 0 < r
      linarith
    · intro m x
      rcases m with _ | m
      · have := hF0 x
        have := he_zero
        linarith
      · have := hFi (m + 1) (by omega) x
        have := he_pos (m + 1) (by omega)
        linarith
  have hmem : ∀ x : Metric.ball (0 : E) 1, r • (x : E) ∈ Metric.ball (0 : E) r := by
    intro x
    have hx := x.2
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  refine ⟨fun x => F ⟨r • (x : E), hmem x⟩, β, H * r ^ β, K / r, hβ0, hβ1,
    mul_pos hH (Real.rpow_pos_of_pos hr _), div_pos hK hr, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h := hinj hxy
    have h2 : r • (x : E) = r • (y : E) := congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective E hr.ne' h2)
  · intro x y
    have h := hHold ⟨r • (x : E), hmem x⟩ ⟨r • (y : E), hmem y⟩
    have hd : dist (⟨r • (x : E), hmem x⟩ : Metric.ball (0 : E) r) ⟨r • (y : E), hmem y⟩
        = r * dist x y := by
      change dist (r • (x : E)) (r • (y : E)) = r * dist (x : E) (y : E)
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    rw [hd, Real.mul_rpow hr.le dist_nonneg] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  · intro x y
    have h := hlow ⟨r • (x : E), hmem x⟩ ⟨r • (y : E), hmem y⟩
    have hd : dist (⟨r • (x : E), hmem x⟩ : Metric.ball (0 : E) r) ⟨r • (y : E), hmem y⟩
        = r * dist x y := by
      change dist (r • (x : E)) (r • (y : E)) = r * dist (x : E) (y : E)
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    rw [hd] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  · intro z hz
    obtain ⟨u, hu⟩ := hcov hz
    have hu' : ‖r⁻¹ • (u : E)‖ < 1 := by
      have := u.2
      rw [mem_ball_zero_iff] at this
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
      rw [inv_mul_lt_iff₀ hr]
      linarith
    refine ⟨⟨r⁻¹ • (u : E), mem_ball_zero_iff.2 hu'⟩, ?_⟩
    have : (⟨r • (r⁻¹ • (u : E)), hmem ⟨r⁻¹ • (u : E), mem_ball_zero_iff.2 hu'⟩⟩ :
        Metric.ball (0 : E) r) = u :=
      Subtype.ext (by simp [smul_smul, hr.ne'])
    simp only [this]
    exact hu

end ReifenbergCheegerColding
