module

public import RicciGeometry.Hodge.PetersenWinkStar
public import RicciGeometry.Hodge.PetersenWinkVanishing

/-!
# Petersen–Wink, Theorem 5.11: `b_{n-p} = 0` and the assembled theorem

Lecture notes, Theorem 5.11 (p. 27).  From the dual Lemma 2.2 (c) (`PetersenWinkStar`) the bathtub
principle gives, in degree `q < n`, `⟨R_q w, w⟩ ≥ (n - q)(λ₁ + ⋯ + λ_q)‖w‖²`.  In degree `q = n - p`
the hypothesis `λ₁ + ⋯ + λ_{n-p} > 0` makes this positive.  This avoids the pointwise Hodge star
(no orientation is needed).  `theorem_5_11`: closed connected `M`, `1 ≤ p < n`,
`λ₁ + ⋯ + λ_{n-p} > 0` everywhere (conditional on the Hodge input) gives `b_p = b_{n-p} = 0`.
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

/-- **Dual pointwise Petersen–Wink estimate.** For `q < n` and a sorted orthonormal eigenbasis of `ℜ`:
`⟨R_q w, w⟩ ≥ (n - q)(λ₁ + ⋯ + λ_q)‖w‖²`. -/
theorem inner_weitzenbockCurvature_ge_dual (R : AlgCurvatureTensor E)
    (Ξ : OrthonormalBasis (Fin ((finrank ℝ E).choose 2)) ℝ (⋀[ℝ]^2 E))
    (lam : Fin ((finrank ℝ E).choose 2) → ℝ) (hmono : Monotone lam)
    (hΞ : ∀ α, R.curvOp (Ξ α) = lam α • Ξ α) {q : ℕ} (hq : q < finrank ℝ E)
    (w : ⋀[ℝ]^q E) :
    ((finrank ℝ E - q : ℕ) : ℝ) * (∑ α with α.val < q, lam α) * ‖w‖ ^ 2 ≤
      ⟪weitzenbockCurvature q R w, w⟫ := by
  rw [(proposition_5_10 R Ξ lam hΞ q).2 w]
  by_cases hw : w = 0
  · simp [hw]
  have hm0 : (0 : ℝ) < ((finrank ℝ E - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  have hn : 0 < ‖w‖ ^ 2 := by positivity
  have hd : 0 < ((finrank ℝ E - q : ℕ) : ℝ) * ‖w‖ ^ 2 := mul_pos hm0 hn
  set wt : Fin ((finrank ℝ E).choose 2) → ℝ :=
    fun α ↦ ‖wedgeDeriv q (soMap (Ξ α)) w‖ ^ 2 / (((finrank ℝ E - q : ℕ) : ℝ) * ‖w‖ ^ 2)
    with hwt
  have h0 : ∀ α, 0 ≤ wt α := fun α ↦ by positivity
  have h1 : ∀ α, wt α ≤ 1 := fun α ↦ by
    rw [hwt]
    dsimp only
    rw [div_le_one hd]
    have := norm_sq_wedgeDeriv_soMap_le_dual (Ξ α) q w
    rwa [Ξ.orthonormal.1 α, one_pow, mul_one] at this
  have h2 : ∑ α, wt α = (q : ℝ) := by
    rw [hwt]
    dsimp only
    have hne : ((finrank ℝ E : ℝ) - q) ≠ 0 := by
      rw [← Nat.cast_sub hq.le]; exact hm0.ne'
    rw [← Finset.sum_div, sum_norm_sq_wedgeDeriv_soMap Ξ q w, Nat.cast_sub hq.le]
    have hn' := hn.ne'
    field_simp
  have h3 := bathtub_fin _ wt hmono h0 h1 q h2
  have h4 : ∑ α, lam α * ‖wedgeDeriv q (soMap (Ξ α)) w‖ ^ 2 =
      (((finrank ℝ E - q : ℕ) : ℝ) * ‖w‖ ^ 2) * ∑ α, lam α * wt α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hwt]
    dsimp only
    field_simp
  rw [h4]
  have := mul_le_mul_of_nonneg_left h3 hd.le
  calc ((finrank ℝ E - q : ℕ) : ℝ) * (∑ α with α.val < q, lam α) * ‖w‖ ^ 2
      = (((finrank ℝ E - q : ℕ) : ℝ) * ‖w‖ ^ 2) * ∑ α with α.val < q, lam α := by ring
    _ ≤ _ := this

/-- If the sum of the `q` smallest eigenvalues of `ℜ` is positive and `q < n`, then
`⟨R_q w, w⟩ > 0` for `w ≠ 0`. -/
theorem inner_weitzenbockCurvature_pos_dual (R : AlgCurvatureTensor E) {q : ℕ}
    (hq : q < finrank ℝ E) (hR : EigenvalueSumPos R q) (w : ⋀[ℝ]^q E) (hw : w ≠ 0) :
    0 < ⟪weitzenbockCurvature q R w, w⟫ := by
  obtain ⟨Ξ, lam, hmono, hΞ, hS⟩ := hR
  have h := inner_weitzenbockCurvature_ge_dual R Ξ lam hmono hΞ hq w
  have hm0 : (0 : ℝ) < ((finrank ℝ E - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  have hn : 0 < ‖w‖ ^ 2 := by positivity
  exact lt_of_lt_of_le (mul_pos (mul_pos hm0 hS) hn) h

end Algebra

section Closed

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [CompactSpace M] [ConnectedSpace M]

/-- **Theorem 5.11, `H^{r+1}_dR` part, dual form** (conditional on the Hodge input): if `r + 1 < n`
and at every `x` the sum of the `r + 1` smallest eigenvalues of `ℜ_x` is positive, then
`H^{r+1}_dR(M) = 0`. -/
theorem deRham_subsingleton_of_eigenvalueSum_pos_dual (hH : HodgeRepresentativeInput n M) (r : ℕ)
    (hr : r + 1 < n) (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (r + 1)) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M r), c₁ = c₂ := by
  refine deRham_subsingleton_of_weitz_pos hH r fun x a ha ↦ ?_
  have hq : r + 1 < finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) := by
    rw [finrank_tangentSpace_euclidean x]; exact hr
  show 0 < ⟪formToVec (weitz (r + 1) a), formToVec a⟫
  rw [formToVec_weitz]
  exact inner_weitzenbockCurvature_pos_dual (curvTensor (E := 𝔼 n) x) hq (hev x) _
    fun h ↦ ha (formToVec_injective (by rw [h, formToVec_zero]))

/-- **Theorem 5.11, `b_{r+1}` part, dual form** (conditional on the Hodge input). -/
theorem bettiNumber_succ_eq_zero_of_eigenvalueSum_pos_dual (hH : HodgeRepresentativeInput n M)
    (r : ℕ) (hr : r + 1 < n)
    (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (r + 1)) :
    bettiNumber (𝔼 n) M (r + 1) = 0 := by
  have hs := deRham_subsingleton_of_eigenvalueSum_pos_dual hH r hr hev
  show Module.rank ℝ ↥(deRhamSucc (𝔼 n) M r) = 0
  exact rank_zero_iff_forall_zero.2 fun c ↦ hs c 0

/-- **Theorem 5.11** (Petersen–Wink; conditional on the Hodge input): `M` closed and connected,
`1 ≤ p < n`; if the sum of the `n - p` smallest eigenvalues of the curvature operator is positive at
every point, then `b_p(M) = b_{n-p}(M) = 0`.  No orientation of `M` is assumed.  (The printed range
`1 ≤ p ≤ ⌊n/2⌋` is contained in `1 ≤ p < n`.) -/
theorem theorem_5_11 (hH : HodgeRepresentativeInput n M) {p : ℕ} (hp : 1 ≤ p) (hpn : p < n)
    (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (n - p)) :
    bettiNumber (𝔼 n) M p = 0 ∧ bettiNumber (𝔼 n) M (n - p) = 0 := by
  constructor
  · obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    exact bettiNumber_succ_eq_zero_of_eigenvalueSum_pos hH r hev
  · obtain ⟨r, hr⟩ : ∃ r, n - p = r + 1 := ⟨n - p - 1, by omega⟩
    rw [hr]
    rw [hr] at hev
    exact bettiNumber_succ_eq_zero_of_eigenvalueSum_pos_dual hH r (by omega) hev

/-- **Theorem 5.11 in the printed range** `1 ≤ p ≤ ⌊n/2⌋`. -/
theorem theorem_5_11_printed (hH : HodgeRepresentativeInput n M) {p : ℕ} (hp : 1 ≤ p)
    (hpn : p ≤ n / 2)
    (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (n - p)) :
    bettiNumber (𝔼 n) M p = 0 ∧ bettiNumber (𝔼 n) M (n - p) = 0 :=
  theorem_5_11 hH hp (by omega) hev

end Closed

end RicciGeometry
