module

public import IntermediateCurvature.Analysis.WeakMaxPrinciple2

/-!
# The weak maximum principle with smooth boundary data

* **`le_of_isDistSubsolOn_of_isH10Limit`**: `u` smooth on `Ω`, `Δu ≥ 0` weakly on `Ω`,
  `u - h ∈ H¹₀(Ω)` with `h` smooth on `M` and `h ≤ c` on `∂Ω` ⇒ `u ≤ c` on `Ω`;
* `le_of_rlap_nonneg_of_isH10Limit` (pointwise `Δu ≥ 0`) and
  **`abs_le_of_harmonic_of_isH10Limit`** (`Δu = 0`, `|h| ≤ c` on `∂Ω` ⇒ `|u| ≤ c` on `Ω`);
* `PDE.IsH10Limit.neg`, `rgrad_sub_const`.

The smooth `h` is replaced by a smooth function with compact support agreeing with `h` near
`closure Ω` (`exists_global_eq_near`), which is Lipschitz, and `le_zero_of_isDistSubsolOn` is
applied with `Φ = u - h`, `K = h - c`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
theorem rgrad_sub_const {u : M → ℝ} (c : ℝ) {y : M} (hu : MDiffAt u y) :
    rgrad (E := 𝔼 n) (fun z ↦ u z - c) y = rgrad (E := 𝔼 n) u y := by
  have h1 := PDE.rgrad_sub (E := 𝔼 n) (f := u) (g := fun _ ↦ c) hu mdifferentiableAt_const
  have h3 : rgrad (E := 𝔼 n) (fun _ : M ↦ c) y = 0 := by rw [rgrad, mvfderiv_const, map_zero]
  simp only [Pi.sub_def] at h1
  rw [h1, h3, sub_zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
theorem PDE.IsH10Limit.neg {Ω : Set M} {v : M → ℝ} (h : PDE.IsH10Limit (n := n) μ Ω v) :
    PDE.IsH10Limit (n := n) μ Ω (fun y ↦ -v y) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  have p1 : ∀ k x, ((-φ k) x - -v x) ^ 2 = (φ k x - v x) ^ 2 := fun k x ↦ by
    simp only [Pi.neg_apply]; ring
  have p2 : ∀ k x, ‖rgrad (E := 𝔼 n) (-φ k) x - rgrad (E := 𝔼 n) (fun y ↦ -v y) x‖ ^ 2 =
      ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ ^ 2 := fun k x ↦ by
    have e : (-φ k) = fun z ↦ -φ k z := rfl
    rw [e, rgrad_neg, rgrad_neg, neg_sub_neg, norm_sub_rev]
  refine ⟨fun k ↦ -φ k, fun k ↦ (PDE.mTestSubmodule (𝔼 n) Ω).neg_mem (h1 k), fun k ↦ ?_,
    fun k ↦ ?_, ?_, ?_⟩
  · simp only [p1]; exact h2 k
  · simp only [p2]; exact h3 k
  · simp only [p1]; exact h4
  · simp only [p2]; exact h5

/-- **Weak maximum principle, smooth boundary data.** -/
theorem le_of_isDistSubsolOn_of_isH10Limit (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {u h : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u Ω) (hsub : IsDistSubsolOn (n := n) μ Ω u 0)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (huh : PDE.IsH10Limit (n := n) μ Ω (u - h)) {c : ℝ}
    (hc : ∀ y ∈ frontier Ω, h y ≤ c) : ∀ y ∈ Ω, u y ≤ c := by
  obtain ⟨h', hh's, hh'c, -, hh'eq⟩ :=
    exists_global_eq_near isOpen_univ hΩc (subset_univ _) hh.contMDiffOn
  obtain ⟨Lh, hLh⟩ := exists_lipschitzWith_of_contMDiff hh's hh'c
  have hval : ∀ y ∈ closure Ω, h' y = h y := fun y hy ↦ (hh'eq y hy).eq_of_nhds
  have hK : LipschitzWith (Lh + 0) fun y ↦ h' y - c := hLh.sub (LipschitzWith.const c)
  have key := le_zero_of_isDistSubsolOn hμ hΩ hΩc hΩM (Φ := fun y ↦ u y - h y)
    (K := fun y ↦ h' y - c) (hu.sub hh.contMDiffOn) huh hK (fun y hy ↦ by
      have := hc y hy
      rw [hval y (frontier_subset_closure hy)]; linarith) ?_
  · intro y hy
    have := key y hy
    rw [hval y (subset_closure hy)] at this
    linarith
  · refine hsub.congr_rgrad fun y hy ↦ ?_
    have hev : (fun z ↦ (u z - h z) + (h' z - c)) =ᶠ[𝓝 y] fun z ↦ u z - c := by
      filter_upwards [hh'eq y (subset_closure hy)] with z hz
      rw [hz]; ring
    rw [rgrad_congr_of_eventuallyEq hev,
      rgrad_sub_const c ((hu.contMDiffAt (hΩ.mem_nhds hy)).mdifferentiableAt (by simp))]

/-- Weak maximum principle for smooth `Δu ≥ 0` with smooth boundary data. -/
theorem le_of_rlap_nonneg_of_isH10Limit (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {u h : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u Ω) (hΔ : ∀ y ∈ Ω, 0 ≤ rlap (𝔼 n) u y)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (huh : PDE.IsH10Limit (n := n) μ Ω (u - h)) {c : ℝ}
    (hc : ∀ y ∈ frontier Ω, h y ≤ c) : ∀ y ∈ Ω, u y ≤ c :=
  le_of_isDistSubsolOn_of_isH10Limit hμ hΩ hΩc hΩM hu (isDistSubsolOn_of_rlap_ge hμ hΩ hu hΔ)
    hh huh hc

/-- **Maximum principle for harmonic functions** with smooth boundary data:
`|u| ≤ c` on `Ω` when `|h| ≤ c` on `∂Ω`. -/
theorem abs_le_of_harmonic_of_isH10Limit (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {u h : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u Ω) (hΔ : ∀ y ∈ Ω, rlap (𝔼 n) u y = 0)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (huh : PDE.IsH10Limit (n := n) μ Ω (u - h)) {c : ℝ}
    (hc : ∀ y ∈ frontier Ω, |h y| ≤ c) : ∀ y ∈ Ω, |u y| ≤ c := by
  have hup := le_of_rlap_nonneg_of_isH10Limit hμ hΩ hΩc hΩM hu (fun y hy ↦ (hΔ y hy).ge) hh huh
    fun y hy ↦ (le_abs_self _).trans (hc y hy)
  have hsub : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -u y) 0 := by
    have := isDistSubsolOn_neg_of_rlap_le hμ hΩ hu (c := 0) fun y hy ↦ (hΔ y hy).le
    rwa [neg_zero] at this
  have hneg : PDE.IsH10Limit (n := n) μ Ω ((fun y ↦ -u y) - fun y ↦ -h y) := by
    have e : ((fun y ↦ -u y) - fun y ↦ -h y) = fun y ↦ -(u - h) y := funext fun y ↦ by
      simp only [Pi.sub_apply]; ring
    rw [e]; exact huh.neg
  have hlow := le_of_isDistSubsolOn_of_isH10Limit hμ hΩ hΩc hΩM hu.neg hsub hh.neg hneg
    (c := c) fun y hy ↦ (neg_le_abs _).trans (hc y hy)
  exact fun y hy ↦ abs_le.2 ⟨by linarith [hlow y hy], hup y hy⟩

end IntermediateCurvature
