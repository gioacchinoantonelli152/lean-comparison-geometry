module

public import RicciGeometry.Analysis.StrongMaxChartTransfer
public import RicciGeometry.Analysis.StrongMaxEuclid

/-!
# Theorem 12.13: the strong maximum principle, printed form

Printed (lecture notes, p. 66): "Let `Ω ⊂ M` be open and connected, `u ∈ W^{1,2}_loc(Ω) ∩ C⁰(Ω̄)`,
`Δu ≤ 0` distributionally, `u ≥ 0` on `Ω`. If `u(x₀) = 0` for some `x₀ ∈ Ω`, then `u ≡ 0` on `Ω`."

Proof: at a zero `z`, `exists_chart_weak_supersolution` transfers `u` to a Euclidean `H¹` weak
supersolution of `div (A ∇·)`, `A = chartA z`, on a chart ball; `euclid_smp_local` shows it vanishes
near the zero; the zero set is open and closed in the connected `Ω`.  No completeness,
connectedness or σ-compactness of `M` is used.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Local step of Theorem 12.13 for `W^{1,2}_loc`.** -/
theorem smp_local_open_of_continuousOn (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {u : M → ℝ}
    (hW : ∀ Ω' : Set M, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω →
      MemW12On (n := n) μ Ω' u)
    (hcont : ContinuousOn u Ω)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {z : M} (hz : z ∈ Ω) (huz : u z = 0) :
    ∀ᶠ x in 𝓝 z, u x = 0 := by
  obtain ⟨r, hr, hrT, hrΩ, v, G, hvu, hG, hv2, hG2, hsup⟩ :=
    exists_chart_weak_supersolution hμ hΩ hW hsuper hz
  set Ψ := extChartAt 𝓘(ℝ, 𝔼 n) z with hΨ
  have hball : ball (Ψ z) r ⊆ closedBall (Ψ z) r := ball_subset_closedBall
  have hvc : ContinuousOn v (ball (Ψ z) r) := by
    have h1 : ContinuousOn (fun y ↦ u (Ψ.symm y)) (ball (Ψ z) r) :=
      hcont.comp ((continuousOn_extChartAt_symm z).mono (hball.trans hrT))
        (fun y hy ↦ hrΩ y (hball hy))
    exact h1.congr hvu
  have hzs : z ∈ Ψ.source := mem_extChartAt_source z
  have hv0 : ∀ y ∈ ball (Ψ z) r, 0 ≤ v y := fun y hy ↦ by
    rw [hvu y hy]; exact hu0 _ (hrΩ y (hball hy))
  have hvz : v (Ψ z) = 0 := by
    rw [hvu _ (mem_ball_self hr), Ψ.left_inv hzs]; exact huz
  have key := euclid_smp_local isOpen_ball
    ((contDiffOn_chartA z).mono (hball.trans hrT))
    (fun y hy ξ hξ ↦ inner_chartA_self_pos (hrT (hball hy)) hξ) hG hv2 hG2 hvc hsup hv0
    (mem_ball_self hr) hvz
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) z).preimage_mem_nhds
    (inter_mem key (isOpen_ball.mem_nhds (mem_ball_self hr))),
    extChartAt_source_mem_nhds (I := 𝓘(ℝ, 𝔼 n)) z] with x hx hxs
  have h1 : v (Ψ x) = 0 := hx.1
  rw [hvu _ hx.2, Ψ.left_inv hxs] at h1
  exact h1

/-- Same conclusion with `u` only continuous on `Ω` (strictly more general; the printed form is a
corollary). -/
theorem strong_maximum_principle_of_continuousOn (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) {u : M → ℝ}
    (hW : ∀ Ω' : Set M, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω →
      MemW12On (n := n) μ Ω' u)
    (hcont : ContinuousOn u Ω)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {x₀ : M} (hx₀ : x₀ ∈ Ω) (hux₀ : u x₀ = 0) :
    ∀ x ∈ Ω, u x = 0 := by
  have hopen : ∀ z ∈ Ω, u z = 0 → ∀ᶠ x in 𝓝 z, u x = 0 := fun z hz huz ↦
    smp_local_open_of_continuousOn hμ hΩ hW hcont hsuper hu0 hz huz
  have hv : IsOpen (Ω ∩ u ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hsub := hΩc.isPreconnected.subset_left_of_subset_union (u := interior {x | u x = 0})
    (v := Ω ∩ u ⁻¹' {0}ᶜ) isOpen_interior hv
    (Set.disjoint_left.mpr fun x hx hx' ↦ by
      have h0 : u x = 0 := interior_subset hx
      exact hx'.2 h0)
    (fun x hx ↦ by
      by_cases h : u x = 0
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hopen x hx h))
      · exact Or.inr ⟨hx, h⟩)
    ⟨x₀, hx₀, mem_interior_iff_mem_nhds.mpr (hopen x₀ hx₀ hux₀)⟩
  exact fun x hx ↦ interior_subset (hsub hx)

/-- **Theorem 12.13 (strong maximum principle; lecture notes, p. 66).** Let `Ω ⊂ M` be open and
connected, `u ∈ W^{1,2}_loc(Ω) ∩ C⁰(Ω̄)`, `Δu ≤ 0` very weakly on `Ω`, `u ≥ 0` on `Ω`.  If
`u x₀ = 0` for some `x₀ ∈ Ω`, then `u ≡ 0` on `Ω`. -/
theorem strong_maximum_principle (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsConnected Ω) {u : M → ℝ}
    (hW : ∀ Ω' : Set M, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω →
      MemW12On (n := n) μ Ω' u)
    (hcont : ContinuousOn u (closure Ω))
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {x₀ : M} (hx₀ : x₀ ∈ Ω) (hux₀ : u x₀ = 0) :
    ∀ x ∈ Ω, u x = 0 :=
  strong_maximum_principle_of_continuousOn hμ hΩ hΩc hW (hcont.mono subset_closure) hsuper hu0
    hx₀ hux₀

end RicciGeometry
