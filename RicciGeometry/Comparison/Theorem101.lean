module

public import RicciGeometry.Comparison.BishopGromovLimit
public import RicciGeometry.Comparison.VolumeConvergenceModel

/-!
# Theorem 10.1(1): the volume of balls under `Ric ≥ 0`

Lecture notes, Theorem 10.1(1), p. 54: for `M` complete with `Ric ≥ 0`, `|B_r(p)| ≤ ω_n rⁿ` for all
`r > 0`. Readings: `n ≥ 1` (as in the Bishop–Gromov entries), `M` not necessarily connected,
`|·|` the Riemannian volume (`IsRiemannianVolume`), balls open, `ω_n = unitBallVolume n`.
It is Bishop–Gromov (Theorem 8.5(iii), `k = 0`: monotone ratio with limit `1`) together with
`v(n,0,r) = ω_n rⁿ` (`volModel_zero_curv_eq`).
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 10.1(1)** (p. 54): `M` complete with `Ric ≥ 0` (`n ≥ 1`), `μ` its Riemannian volume.
Then `μ(B_r(p)) ≤ ω_n rⁿ` for every `p ∈ M` and every `r > 0`. -/
theorem measure_eball_le_unitBallVolume_mul_pow_of_ricciGE_zero [CompleteSpace M]
    (hn : 1 ≤ n) (hRic : RicciGE n M 0) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) {r : ℝ} (hr : 0 < r) :
    μ (eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (unitBallVolume n * r ^ n) := by
  have hRic' : RicciGE n M (((n : ℝ) - 1) * 0) := by simpa using hRic
  obtain ⟨hA, hT⟩ := antitoneOn_and_tendsto_measure_eball_div_volModel_of_ricciGE hn hRic' hμ p
  have hv : ∀ s, volModel n 0 s = unitBallVolume n * s ^ n := volModel_zero_curv_eq hn
  set F : ℝ → ℝ≥0∞ := fun s ↦ μ (eball p (ENNReal.ofReal s)) / ENNReal.ofReal (volModel n 0 s)
    with hF
  have hle : F r ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), F r ≤ F s := by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact hA (show s ∈ {r | 0 < r ∧ (0 ≤ 0 ∨ r < π / √0)} from ⟨hs.1, Or.inl le_rfl⟩)
        (show r ∈ {r | 0 < r ∧ (0 ≤ 0 ∨ r < π / √0)} from ⟨hr, Or.inl le_rfl⟩) hs.2.le
    exact ge_of_tendsto hT hev
  have hpos : 0 < unitBallVolume n * r ^ n :=
    mul_pos (unitBallVolume_pos (Nat.cast_nonneg n)) (pow_pos hr n)
  have h0 : ENNReal.ofReal (volModel n 0 r) ≠ 0 := by
    rw [hv]; exact (ENNReal.ofReal_pos.2 hpos).ne'
  have h1 : ENNReal.ofReal (volModel n 0 r) ≠ ⊤ := ENNReal.ofReal_ne_top
  have := (ENNReal.div_le_iff h0 h1).1 hle
  rwa [one_mul, hv] at this

end RicciGeometry
