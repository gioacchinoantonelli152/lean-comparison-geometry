--
module

public import ReifenbergCheegerColding.Local.ChartFamilyGluing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homeomorph.Defs

public section
open scoped ContDiff
namespace ReifenbergCheegerColding


/-- Carrier-free, smooth, operator-norm specialization of Gigli-Violo Theorem 7.9
(gluing locally defined chartwise maps), with the line-with-two-origins repair
of the independent plan review (section 4.2).

Source index `j = 1..m` is a finite type `ι`; colour classes `I_1..I_N` are the
fibres of `κ : ι → Fin N` (class `I_{c+1}` is `κ ⁻¹' {c}`), so level `l - 1` of the
source is `(κ j₂ : ℕ)`.  `L = 2` is fixed.  The source's chart `φ_j : B_{2t} → M`
is `ϕ j` (total on the Euclidean space, injective on `ball 0 (2t)`); the source's
`h_j ∘ φ_j` is `ψ j`.  The overlap structure of the charts is carried by explicit
global smooth extensions `G j k` of `ϕ_j⁻¹ ∘ ϕ_k`; the source's (7.30)-(7.31) are
carried by a smooth map `T` on the Euclidean overlap domain.  The conclusion
`h (ϕ j x) = ψ j (Hs j x)` is the source's (7.32). -/
theorem chart_family_gluing_smooth :
    ∀ (n N : ℕ), ∃ C ε₃ : ℝ, 0 < C ∧ 0 < ε₃ ∧
    ∀ (t ε : ℝ) (ht : 0 < t) (hε : 0 ≤ ε) (hεε₃ : ε ≤ ε₃)
      {ι : Type*} [Finite ι] (κ : ι → Fin N)
      {M M' : Type*} [Nonempty M']
      (ϕ : ι → EuclideanSpace ℝ (Fin n) → M)
      (ψ : ι → EuclideanSpace ℝ (Fin n) → M')
      (hϕ : ∀ j, Set.InjOn (ϕ j) (Metric.ball 0 (2 * t)))
      (hψ : ∀ j, Set.InjOn (ψ j) (Metric.ball 0 (2 * t)))
      (hdisj : ∀ j k : ι, j ≠ k → κ j = κ k →
        Disjoint (ϕ j '' Metric.ball 0 (2 * t)) (ϕ k '' Metric.ball 0 (2 * t)))
      (G : ι → ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (hG : ∀ j k : ι,
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), ϕ j y ≠ ϕ k x) ∨
        (ContDiff ℝ ∞ (G j k) ∧
          (∀ x, ‖fderiv ℝ (G j k) x‖ ≤ 2) ∧
          (∀ x, t * ‖fderiv ℝ (fderiv ℝ (G j k)) x‖ ≤ 2) ∧
          (∀ x, G k j (G j k x) = x) ∧
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
            (G j k x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) ↔
              ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), ϕ j y = ϕ k x) ∧
            (G j k x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) →
              ϕ j (G j k x) = ϕ k x))))
      (hH : ∀ j₁ j₂ : ι, κ j₁ < κ j₂ →
        (∃ x y : EuclideanSpace ℝ (Fin n),
          ‖x‖ < (2 - ((κ j₂ : ℕ) : ℝ) / N) * t ∧ ‖y‖ < (2 - ((κ j₂ : ℕ) : ℝ) / N) * t ∧
            ϕ j₁ x = ϕ j₂ y) →
        ∀ D : Set (EuclideanSpace ℝ (Fin n)),
          (∀ z, z ∈ D ↔ ‖z‖ < (2 - (((κ j₂ : ℕ) : ℝ) - 1) / N) * t ∧
            ∃ y, ‖y‖ < (2 - (((κ j₂ : ℕ) : ℝ) - 1) / N) * t ∧ ϕ j₁ y = ϕ j₂ z) →
        ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ ∞ T D ∧
          (∀ z ∈ D, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < 2 * t → ϕ j₁ y = ϕ j₂ z →
            ‖T z‖ < 2 * t ∧ ψ j₂ (T z) = ψ j₁ y) ∧
          (∀ z ∈ D, ‖T z - z‖ ≤ ε * t ∧
            ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε)),
    ∃ (h : M → M') (Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
      (∀ j, ContDiff ℝ ∞ (Hs j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
        ContDiff ℝ ∞ ((Hs j).symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ (j : ι) (x : EuclideanSpace ℝ (Fin n)),
        ‖Hs j x - x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ (Hs j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ C * ε ∧
        ‖(Hs j).symm x - x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ ((Hs j).symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ C * ε) ∧
      (∀ (j : ι) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ < t →
        ‖Hs j x‖ < 2 * t ∧ h (ϕ j x) = ψ j (Hs j x)) :=
--
by exact ReifenbergCheegerColding.chart_family_gluing_smooth_proof
--
--
end ReifenbergCheegerColding
--
