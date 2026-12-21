module

public import RicciGeometry.Analysis.MoserH12
public import RicciGeometry.Analysis.MeyersSerrinGlue

/-!
# Theorem 15.14 in its printed `W^{1,2}` form

* `le_moser_W12`: for `u ≥ 0` a.e. in `W^{1,2}(B_R(p))` (`MemW12On`: `u ∈ L²(B_R)` with a weak
  gradient in `L²(B_R)`) with `Δu ≥ -λu` in the distributional sense on `B_R(p)`,
  `‖u‖_{L^∞(B_{R/2}(p))} ≤ C(n,θ,A,B) |B_R(p)|^{-1/θ} ‖u‖_{L^θ(B_R(p))}`, with the constant of
  `le_moser_theta` (encoding `A ≥ -kR²`, `B ≥ λR²`).

Assembly: the local Meyers–Serrin theorem `isH12LocLimit_of_memW12On` puts `u` in the strong class
`H^{1,2}_loc(B_R)` with the same gradient, and `le_moser_H12` applies.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 15.14** (lecture notes p. 91), `W^{1,2}` form: `M` complete and connected,
`Ric ≥ (n-1)k` with `k ≤ 0`, `u ≥ 0` a.e. in `W^{1,2}(B_R(p))` with `Δu ≥ -λu` weakly on `B_R(p)`;
then `ess sup_{B_{R/2}(p)} u ≤ C(n,θ,A,B) |B_R(p)|^{-1/θ} ‖u‖_{L^θ(B_R(p))}` for every `θ > 0`,
where `-A ≤ kR²` and `λR² ≤ B`. -/
theorem le_moser_W12 [CompleteSpace M] [ConnectedSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {u : M → ℝ}
    (hu : MemW12On (n := n) μ (eball p (ENNReal.ofReal R)) u)
    (hu0 : ∀ᵐ x ∂(μ.restrict (eball p (ENNReal.ofReal R))), 0 ≤ u x)
    {lam : ℝ} (hlam : 0 ≤ lam) (hB : lam * R ^ 2 ≤ B)
    (hsub : IsWeakSubsolution (n := n) μ (eball p (ENNReal.ofReal R)) u lam)
    {θ : ℝ} (hθ : 0 < θ) :
    eLpNorm u ∞ (μ.restrict (eball p (ENNReal.ofReal (R / 2)))) ≤
      ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
        (μ (eball p (ENNReal.ofReal R)))⁻¹ ^ (1 / θ) *
          eLpNorm u (ENNReal.ofReal θ) (μ.restrict (eball p (ENNReal.ofReal R))) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨V, -, -, hH, hVm, hVn⟩ := isH12LocLimit_of_memW12On hμ isOpen_eball hu
  exact le_moser_H12 hn hk hRic hμ hR hA hH hu.1 hVm hVn hu0 hlam hB hsub hθ

end RicciGeometry
