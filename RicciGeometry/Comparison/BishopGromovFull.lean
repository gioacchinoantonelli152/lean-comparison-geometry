module

public import RicciGeometry.Comparison.ComponentReduction
public import RicciGeometry.Comparison.BishopGromovDimOne

/-!
# Bishop–Gromov (lecture notes Thm 8.5(iii)): every dimension, every `k`, no connectedness

Lecture notes, Theorem 8.5(iii), p. 46: if `(Mⁿ, g)` is complete with `Ric ≥ (n-1)k`, `k ∈ ℝ`, and
`p ∈ M`, then `r ↦ Vol(B_r(p)) / v(n,k,r)` is nonincreasing on `(0, T_k)` and
`Vol(B_r(p)) ≤ v(n,k,r)`. Conventions: `Vol` is the Riemannian
volume (`IsRiemannianVolume`, author ruling), `v(n,k,r) = volModel n k r`, open balls and
`T_k = π/√k` for `k > 0`, `∞` otherwise. Proof: the connected versions for `n ≥ 1`
(`antitoneOn_measure_eball_div_volModel_of_one_le`, `measure_eball_le_volModel_of_one_le`) applied
to the connected component of `p` (`ComponentReduction`). The limit `→ 1` as `r → 0` is not
included here.
-/

@[expose] public section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanBG (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Bishop–Gromov, Theorem 8.5(iii) (monotonicity)**: `n ≥ 1`, every `k ∈ ℝ`, `M` complete
(not necessarily connected). -/
theorem antitoneOn_measure_eball_div_volModel_of_ricciGE [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel n k r)) {r | 0 < r ∧ (k ≤ 0 ∨ r < π / √k)} := by
  intro r hr s hs hrs
  have h := antitoneOn_measure_eball_div_volModel_of_one_le hn
    (ricciGE_restrict (componentOpens (𝔼 n) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 n) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ hr hs hrs
  simp only at h ⊢
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 n), comap_eball_component _ 𝓘(ℝ, 𝔼 n)] at h

/-- Closed-window supplement of Theorem 8.5(iii): `Vol(B_r(p)) ≤ v(n,k,r)` for `0 ≤ r` with `k ≤ 0` or
`r ≤ π/√k`; `n ≥ 1`, `M` complete (not necessarily connected). -/
theorem measure_eball_le_volModel_of_ricciGE_of_le [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) {r : ℝ} (hr : 0 ≤ r) (hrk : k ≤ 0 ∨ r ≤ π / √k) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel n k r) := by
  have h := measure_eball_le_volModel_of_one_le hn
    (ricciGE_restrict (componentOpens (𝔼 n) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 n) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ hr hrk
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 n)] at h

/-- **Bishop–Gromov, Theorem 8.5(iii) ("in particular")**, the printed window: `Vol(B_r(p)) ≤ v(n,k,r)`
for every `r ∈ (0, T_k)`; `n ≥ 1`, `M` complete (not necessarily connected). -/
theorem measure_eball_le_volModel_of_ricciGE [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < π / √k) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel n k r) :=
  measure_eball_le_volModel_of_ricciGE_of_le hn hRic hμ p hr.le (hrk.imp id le_of_lt)

end RicciGeometry
