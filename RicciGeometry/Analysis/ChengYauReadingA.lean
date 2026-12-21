module

public import RicciGeometry.Analysis.ChengYauSharpCore
public import RicciGeometry.Analysis.ChengYauLocalCoreGeneral
public import RicciGeometry.Analysis.HarnackCore
public import RicciGeometry.Analysis.LocalBarrier
public import RicciGeometry.Manifold.LocalHopfRinowComplete

/-!
# Theorems 10.4, 11.1, Corollary 11.2 and Theorem 11.3, reading (A)

The printed hypothesis "`B̄_{2R}(p)` complete" is read as compactness of the closed
ball `B̄_{2R}(p)` in a possibly incomplete manifold `M`; the Ricci bound is assumed on the open
ball `B_{2R}(p)` only. Each theorem is the corresponding reading-(B) theorem (`*_of_complete`)
with `[CompleteSpace M]` replaced by `hcpt` (and no connectedness).

The proofs combine the barrier cores (`chengYau_sharp_of_barrier`, `chengYau_general_of_barrier`,
`gradient_estimate_eigen(_general)_of_barrier`, `harnack_of_barrier`) with the local Calabi
barrier `calabiBarrierOn_of_isCompact` and the centre barrier `exists_center_sq_barrier_local`.

The `_of_isComplete` corollaries take the printed word literally: completeness of the closed ball
`B̄_{2R}(p)` (as a subspace), which is equivalent to its compactness
(`isCompact_closedEBall_of_isComplete`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `0 ≤ (n - 1) k` for `n ≥ 1`, `k ≥ 0`. -/
lemma readingA_lam_nonneg (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ ((n : ℝ) - 1) * k :=
  mul_nonneg (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                 linarith) hk

/-- **Theorem 10.4 (Cheng–Yau, `Ric ≥ 0`), reading (A)** (p. 56): if `B̄_{2R}(p)` is compact and
`Ric ≥ 0` on `B_{2R}(p)`, a positive harmonic function `u` on `B_{2R}(p)` satisfies
`|∇ log u| ≤ 4n/R` on `B_R(p)`. -/
theorem chengYau_sharp_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ 4 * n / R := by
  have hRic' : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-0) := by
    rwa [neg_zero]
  have hbar : CalabiBarrierOn n M p (2 * R) 0 := by
    intro x hx hxp η hη
    exact calabiBarrierOn_of_isCompact hn le_rfl hcpt hRic' x hx hxp η hη
  exact chengYau_sharp_of_barrier hn hR hcpt (exists_center_sq_barrier_local p) hbar hRic hu hpos hΔ

/-- **Theorem 11.1, reading (A)** (p. 59). -/
theorem chengYau_general_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ici 0)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) :=
  chengYau_general_of_barrier hn hk hR hcpt
    (calabiBarrierOn_of_isCompact hn (readingA_lam_nonneg hn hk) hcpt hRic) hRic hK hu hΔ hpos hA hB

/-- **Corollary 11.2, every `λ`, reading (A)** (p. 60). -/
theorem gradient_estimate_eigen_general_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤
        cyGenConst n * (1 / R + √k + √(max lam 0)) :=
  gradient_estimate_eigen_general_of_barrier hn hk hR hcpt
    (calabiBarrierOn_of_isCompact hn (readingA_lam_nonneg hn hk) hcpt hRic) hRic hu hpos hΔ

/-- **Corollary 11.2, case `λ ≤ 0`, reading (A)** (p. 60, "if λ ≤ 0 the last term is zero"). -/
theorem gradient_estimate_eigen_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} (hlam : lam ≤ 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) u y‖ ≤ cyLocalConst n * (1 / R + √k) * u y :=
  gradient_estimate_eigen_of_barrier hn hk hR hcpt
    (calabiBarrierOn_of_isCompact hn (readingA_lam_nonneg hn hk) hcpt hRic) hRic hlam hu hpos hΔ

/-- **Theorem 11.3 (Harnack), reading (A)** (pp. 60–61). -/
theorem harnack_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ x ∈ closedEBall p (ENNReal.ofReal R), ∀ y ∈ closedEBall p (ENNReal.ofReal R),
      u x ≤ Real.exp (harnackConst n * (1 + R * √k)) * u y :=
  harnack_of_barrier hn hk hR hcpt
    (calabiBarrierOn_of_isCompact hn (readingA_lam_nonneg hn hk) hcpt hRic) hRic hu hpos hharm

/-! ### The printed word "complete": completeness of the closed ball `B̄_{2R}(p)` -/

/-- Theorem 10.4 with `B̄_{2R}(p)` complete (as printed). -/
theorem chengYau_sharp_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ 4 * n / R :=
  chengYau_sharp_of_isCompact hn hR (isCompact_closedEBall_of_isComplete (n := n) p hcpl) hRic hu hpos hΔ

/-- Theorem 11.1 with `B̄_{2R}(p)` complete (as printed). -/
theorem chengYau_general_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ici 0)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) :=
  chengYau_general_of_isCompact hn hk hR (isCompact_closedEBall_of_isComplete (n := n) p hcpl) hRic hK hu
    hΔ hpos hA hB

/-- Corollary 11.2 (every `λ`) with `B̄_{2R}(p)` complete (as printed). -/
theorem gradient_estimate_eigen_general_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤
        cyGenConst n * (1 / R + √k + √(max lam 0)) :=
  gradient_estimate_eigen_general_of_isCompact hn hk hR (isCompact_closedEBall_of_isComplete (n := n) p hcpl)
    hRic hu hpos hΔ

/-- Corollary 11.2 (`λ ≤ 0`) with `B̄_{2R}(p)` complete (as printed). -/
theorem gradient_estimate_eigen_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} (hlam : lam ≤ 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) u y‖ ≤ cyLocalConst n * (1 / R + √k) * u y :=
  gradient_estimate_eigen_of_isCompact hn hk hR (isCompact_closedEBall_of_isComplete (n := n) p hcpl) hRic
    hlam hu hpos hΔ

/-- Theorem 11.3 (Harnack) with `B̄_{2R}(p)` complete (as printed). -/
theorem harnack_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ x ∈ closedEBall p (ENNReal.ofReal R), ∀ y ∈ closedEBall p (ENNReal.ofReal R),
      u x ≤ Real.exp (harnackConst n * (1 + R * √k)) * u y :=
  harnack_of_isCompact hn hk hR (isCompact_closedEBall_of_isComplete (n := n) p hcpl) hRic hu hpos hharm

end RicciGeometry

end
