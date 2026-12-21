module

public import RicciGeometry.Hodge.PetersenWinkBathtub
public import RicciGeometry.Hodge.Vanishing

/-!
# Petersen–Wink, Theorem 5.11 (vanishing of `b_{p}`)

Lecture notes, Theorem 5.11 (p. 27): `M` closed, `1 ≤ p ≤ ⌊n/2⌋`; if
`λ₁(x) + ⋯ + λ_{n-p}(x) > 0` at every `x`, then `b_p(M) = 0`.  Here `λ₁ ≤ ⋯` are the
eigenvalues of `ℜ_x`.  This file proves the degree-`p+1` statement on a closed connected manifold
(conditional on the Hodge input): `EigenvalueSumPos (curvTensor x) (n - (p+1))` at every `x`
gives `H^{p+1}_dR = 0` and `b_{p+1} = 0`.  No range hypothesis on `p` is needed: for
`p + 1 ≥ n` the sum is empty, so the eigenvalue condition is never satisfied.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature

universe u

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The eigenvalue condition of Theorem 5.11 for the curvature operator of `R`: for some (hence
every) ordered orthonormal eigenbasis `Ξ_α`, `ℜ Ξ_α = λ_α Ξ_α`, `λ₁ ≤ ⋯ ≤ λ_{C(n,2)}`, the sum
of the `k` smallest eigenvalues is positive. -/
def EigenvalueSumPos (R : AlgCurvatureTensor E) (k : ℕ) : Prop :=
  ∃ (Ξ : OrthonormalBasis (Fin ((finrank ℝ E).choose 2)) ℝ (⋀[ℝ]^2 E))
    (lam : Fin ((finrank ℝ E).choose 2) → ℝ),
    Monotone lam ∧ (∀ α, R.curvOp (Ξ α) = lam α • Ξ α) ∧ 0 < ∑ α with α.val < k, lam α

/-- If the sum of the `n - p` smallest eigenvalues of `ℜ` is positive, then `⟨R_p w, w⟩ > 0` for
`w ≠ 0` (here `p ≥ 1`; `p ≤ n` is automatic). -/
theorem inner_weitzenbockCurvature_pos (R : AlgCurvatureTensor E) {p : ℕ} (hp : 1 ≤ p)
    (hR : EigenvalueSumPos R (finrank ℝ E - p)) (w : ⋀[ℝ]^p E) (hw : w ≠ 0) :
    0 < ⟪weitzenbockCurvature p R w, w⟫ := by
  obtain ⟨Ξ, lam, hmono, hΞ, hS⟩ := hR
  have hpn : p ≤ finrank ℝ E := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega)] at hS
    simp at hS
  have h := inner_weitzenbockCurvature_ge R Ξ lam hmono hΞ hp hpn w
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hn : 0 < ‖w‖ ^ 2 := by positivity
  exact lt_of_lt_of_le (mul_pos (mul_pos hp0 hS) hn) h

end Algebra

section Closed

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [CompactSpace M] [ConnectedSpace M]

/-- **Theorem 5.11, `H^{p+1}_dR` part** (conditional on the Hodge input): if at every `x` the sum
of the `n - (p+1)` smallest eigenvalues of the curvature operator `ℜ_x` is positive, then
`H^{p+1}_dR(M) = 0`. -/
theorem deRham_subsingleton_of_eigenvalueSum_pos (hH : HodgeRepresentativeInput n M) (p : ℕ)
    (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (n - (p + 1))) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ := by
  refine deRham_subsingleton_of_weitz_pos hH p fun x a ha ↦ ?_
  have hx : EigenvalueSumPos (curvTensor (E := 𝔼 n) x)
      (finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) - (p + 1)) := by
    rw [finrank_tangentSpace_euclidean x]; exact hev x
  show 0 < ⟪formToVec (weitz (p + 1) a), formToVec a⟫
  rw [formToVec_weitz]
  exact inner_weitzenbockCurvature_pos (curvTensor (E := 𝔼 n) x) (Nat.succ_pos p) hx _
    fun h ↦ ha (formToVec_injective (by rw [h, formToVec_zero]))

/-- **Theorem 5.11, `b_{p+1}` part** (conditional on the Hodge input): under the eigenvalue
condition `λ₁ + ⋯ + λ_{n-(p+1)} > 0` at every point, `b_{p+1}(M) = 0`. -/
theorem bettiNumber_succ_eq_zero_of_eigenvalueSum_pos (hH : HodgeRepresentativeInput n M)
    (p : ℕ) (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (n - (p + 1))) :
    bettiNumber (𝔼 n) M (p + 1) = 0 := by
  have hs := deRham_subsingleton_of_eigenvalueSum_pos hH p hev
  show Module.rank ℝ ↥(deRhamSucc (𝔼 n) M p) = 0
  exact rank_zero_iff_forall_zero.2 fun c ↦ hs c 0

end Closed

end RicciGeometry
