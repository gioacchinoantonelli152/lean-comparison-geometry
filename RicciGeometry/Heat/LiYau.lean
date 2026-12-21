module

public import RicciGeometry.Heat.LiYauLocal
public import RicciGeometry.Manifold.LocalHopfRinowComplete

/-!
# Theorem 11.6 (1): the Li-Yau gradient estimate

For a complete Riemannian manifold with `Ric ≥ 0` and a positive space-time smooth solution `u` of
the heat equation on `M × (0, ∞)`:
`|∇ log u|² - ∂ₜ log u ≤ n / (2 t)` (no connectedness, no condition on `n`).

Proof: `li_yau_alpha` at `p = x`, `T = t`, then the limits `R → ∞`, `ε → 0`, `α → 1`.  For `n = 0`
the tangent spaces are trivial, so `∇ = 0`, `Δ = 0` and `∂ₜ u = 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [hRB : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] hRB in
/-- In a complete Riemannian manifold every closed extended ball is compact. -/
theorem isCompact_closedEBall_of_completeSpace [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (p : M) (r : ℝ) : IsCompact (closedEBall p (ENNReal.ofReal r)) := by
  refine isCompact_closedEBall_of_isComplete (n := n) p (IsClosed.isComplete ?_)
  have : closedEBall p (ENNReal.ofReal r) = {y | edist p y ≤ ENNReal.ofReal r} := by
    ext y; exact mem_closedEBall'
  rw [this]
  exact isClosed_le (continuous_const.edist continuous_id) continuous_const

/-- **Li-Yau gradient estimate** (Theorem 11.6 (1)). -/
theorem li_yau [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] (hRic : RicciGE n M 0)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {t : ℝ} (ht : 0 < t) (x : M) :
    ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
        deriv (fun s ↦ Real.log (u s x)) t ≤ n / (2 * t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ z : M, Subsingleton (TangentSpace 𝓘(ℝ, 𝔼 0) z) :=
      fun z ↦ inferInstanceAs (Subsingleton (𝔼 0))
    have hgrad : rgrad (E := 𝔼 0) (fun y ↦ Real.log (u t y)) x = 0 := by
      have := h0 x; exact Subsingleton.elim _ _
    have hlap : rlap (𝔼 0) (u t) x = 0 := by
      have := h0 x
      unfold rlap rdiv
      convert LinearMap.map_zero (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, 𝔼 0) x)) using 2
      exact Subsingleton.elim _ _
    have h1 := (hheat t x ht).log (hpos t x ht).ne'
    rw [hlap, zero_div] at h1
    rw [h1.deriv, hgrad]
    simp
  set A : ℝ := ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 with hA
  set B : ℝ := deriv (fun s ↦ Real.log (u s x)) t with hB
  have key1 : ∀ α : ℝ, 1 < α → ∀ ε : ℝ, 0 < ε → ε < t →
      (t - ε) * (A - α * B) ≤ n * α ^ 2 / 2 := by
    intro α hα ε hε hεt
    set C := liYauAlgConst n α cyC1 (cyC4 n 0) with hC
    have hR : ∀ R : ℝ, 0 < R → (t - ε) * (A - α * B) ≤ n * α ^ 2 / 2 + C * (t - ε) / R ^ 2 :=
      fun R hR ↦ li_yau_alpha hn hRic hu hpos hheat hα hR
        (isCompact_closedEBall_of_completeSpace (n := n) x R) hε hεt ⟨hεt, le_rfl⟩
        (by rw [mem_closedEBall']; simp)
    have hlim : Tendsto (fun R : ℝ ↦ n * α ^ 2 / 2 + C * (t - ε) / R ^ 2) atTop
        (𝓝 (n * α ^ 2 / 2 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun R hR0 ↦ hR R hR0)
  have key2 : ∀ α : ℝ, 1 < α → t * (A - α * B) ≤ n * α ^ 2 / 2 := by
    intro α hα
    have hlim : Tendsto (fun ε : ℝ ↦ (t - ε) * (A - α * B)) (𝓝[>] 0) (𝓝 (t * (A - α * B))) := by
      have : Continuous fun ε : ℝ ↦ (t - ε) * (A - α * B) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ht) fun ε hε ↦
      key1 α hα ε hε.1 hε.2)
  have hf1 : Tendsto (fun α : ℝ ↦ t * (A - α * B)) (𝓝[>] 1) (𝓝 (t * (A - 1 * B))) := by
    have : Continuous fun α : ℝ ↦ t * (A - α * B) := by fun_prop
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hf2 : Tendsto (fun α : ℝ ↦ (n : ℝ) * α ^ 2 / 2) (𝓝[>] 1) (𝓝 ((n : ℝ) * 1 ^ 2 / 2)) := by
    have : Continuous fun α : ℝ ↦ (n : ℝ) * α ^ 2 / 2 := by fun_prop
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto hf1 hf2
    (eventually_nhdsWithin_of_forall fun α (hα : 1 < α) ↦ key2 α hα)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end RicciGeometry
