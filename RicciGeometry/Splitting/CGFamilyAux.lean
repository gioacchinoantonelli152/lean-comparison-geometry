module

public import RicciGeometry.Splitting.CGProduct
public import RicciGeometry.Splitting.CGLemma52

/-!
# Splitting families: orthogonality and iterated projections (auxiliary)

For `ℕ`-indexed families `v` of Cheeger-Gromoll
time functions (smooth, harmonic, orthonormal gradients for indices `< d`):

* `cgFlow_orth`, `cgProj_orth`: `v j` is constant along the flow of `∇ v i` (`j ≠ i`), hence
  `v j ∘ cgProj (v i) = v j`;
* `cgPk n v k = cgProj (v (k-1)) ∘ ⋯ ∘ cgProj (v 0)`, with `cgPk_level`, `cgPk_keep`, the distance formula
  `cgPk_dist` (from `cgProduct_formula`) and the lifting statement `cgPk_surj`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- (F2): `uj` is constant along the flow of `∇ ui` when `⟪∇ uj, ∇ ui⟫ = 0`. -/
theorem cgFlow_orth {ui uj : M → ℝ} (hRic : RicciGE n M 0) (hui : CMDiff ∞ ui)
    (hΔ : ∀ x, rlap (𝔼 n) ui x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) ui x‖ ^ 2 = 1)
    (huj : CMDiff ∞ uj)
    (horth : ∀ x, ⟪rgrad (E := 𝔼 n) uj x, rgrad (E := 𝔼 n) ui x⟫ = 0) (t : ℝ) (x : M) :
    uj (cgFlow n ui t x) = uj x := by
  have hmd : ∀ y, MDiffAt uj y := fun y ↦ (huj y).mdifferentiableAt (by simp)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ uj (cgFlow n ui s x)) 0 s := fun s ↦ by
    have h := (hmd _).hasMFDerivAt.comp s (cgFlow_isMIntegralCurve hRic hui hΔ hg x s)
    have h1 := hasMFDerivAt_iff_hasFDerivAt.mp h
    refine h1.hasDerivAt.congr_deriv ?_
    change mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) uj (cgFlow n ui s x)
      ((1 : ℝ →L[ℝ] ℝ) 1 • rgrad (E := 𝔼 n) ui (cgFlow n ui s x)) = 0
    rw [show (1 : ℝ →L[ℝ] ℝ) 1 = 1 from rfl, one_smul]
    have := inner_rgrad (E := 𝔼 n) uj (cgFlow n ui s x) (rgrad (E := 𝔼 n) ui (cgFlow n ui s x))
    rw [horth] at this
    exact this.symm
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa using hc

section Family

variable [ConnectedSpace M]

variable (n) in
/-- `v 0, …, v (d-1)` are Cheeger-Gromoll time functions with orthonormal gradients. -/
def CGFamN (d : ℕ) (v : ℕ → M → ℝ) : Prop :=
  (∀ i < d, CMDiff ∞ (v i)) ∧ (∀ i < d, ∀ x : M, rlap (𝔼 n) (v i) x = 0) ∧
    ∀ i < d, ∀ j < d, ∀ x : M,
      ⟪rgrad (E := 𝔼 n) (v i) x, rgrad (E := 𝔼 n) (v j) x⟫ = if i = j then 1 else 0

variable {d : ℕ} {v : ℕ → M → ℝ}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
theorem CGFamN.norm_sq (hF : CGFamN n d v) {i : ℕ} (hi : i < d) (x : M) :
    ‖rgrad (E := 𝔼 n) (v i) x‖ ^ 2 = 1 := by
  have := hF.2.2 i hi i hi x
  rw [real_inner_self_eq_norm_sq] at this
  simpa using this

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
theorem CGFamN.orth (hF : CGFamN n d v) {i j : ℕ} (hi : i < d) (hj : j < d) (hij : j ≠ i) (x : M) :
    ⟪rgrad (E := 𝔼 n) (v j) x, rgrad (E := 𝔼 n) (v i) x⟫ = 0 := by
  have := hF.2.2 j hj i hi x
  simpa [hij] using this

omit [ConnectedSpace M] in
theorem CGFamN.cgFlow_eq (hRic : RicciGE n M 0) (hF : CGFamN n d v) {i j : ℕ} (hi : i < d)
    (hj : j < d) (hij : j ≠ i) (t : ℝ) (x : M) : v j (cgFlow n (v i) t x) = v j x :=
  cgFlow_orth hRic (hF.1 i hi) (hF.2.1 i hi) (hF.norm_sq hi) (hF.1 j hj) (hF.orth hi hj hij) t x

omit [ConnectedSpace M] in
theorem CGFamN.cgProj_eq (hRic : RicciGE n M 0) (hF : CGFamN n d v) {i j : ℕ} (hi : i < d)
    (hj : j < d) (hij : j ≠ i) (x : M) : v j (cgProj n (v i) x) = v j x :=
  hF.cgFlow_eq hRic hi hj hij _ x

variable (n) in
/-- `cgPk n v k = cgProj (v (k-1)) ∘ ⋯ ∘ cgProj (v 0)`. -/
def cgPk (v : ℕ → M → ℝ) : ℕ → M → M
  | 0 => id
  | k + 1 => fun p ↦ cgProj n (v k) (cgPk v k p)

omit [ConnectedSpace M] in
theorem cgPk_level (hRic : RicciGE n M 0) (hF : CGFamN n d v) :
    ∀ k ≤ d, ∀ j < k, ∀ p, v j (cgPk n v k p) = 0 := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro hk j hj p
    show v j (cgProj n (v k) (cgPk n v k p)) = 0
    by_cases hjk : j = k
    · subst hjk
      exact cgProj_level hRic (hF.1 j (by omega)) (hF.2.1 j (by omega)) (hF.norm_sq (by omega)) _
    · rw [hF.cgProj_eq hRic (by omega) (by omega) hjk]
      exact ih (by omega) j (by omega) p

omit [ConnectedSpace M] in
theorem cgPk_keep (hRic : RicciGE n M 0) (hF : CGFamN n d v) :
    ∀ k ≤ d, ∀ j, k ≤ j → j < d → ∀ p, v j (cgPk n v k p) = v j p := by
  intro k
  induction k with
  | zero => intro _ j _ _ p; rfl
  | succ k ih =>
    intro hk j hkj hj p
    show v j (cgProj n (v k) (cgPk n v k p)) = v j p
    rw [hF.cgProj_eq hRic (by omega) hj (by omega)]
    exact ih (by omega) j (by omega) hj p

theorem cgPk_dist (hRic : RicciGE n M 0) (hF : CGFamN n d v) :
    ∀ k ≤ d, ∀ p q : M, (edist p q).toReal ^ 2 =
      ∑ i ∈ Finset.range k, (v i p - v i q) ^ 2 +
        (edist (cgPk n v k p) (cgPk n v k q)).toReal ^ 2 := by
  intro k
  induction k with
  | zero => intro _ p q; simp [cgPk]
  | succ k ih =>
    intro hk p q
    rw [ih (by omega) p q, Finset.sum_range_succ]
    have hkd : k < d := by omega
    have := cgProduct_formula hRic (hF.1 k hkd) (hF.2.1 k hkd) (hF.norm_sq hkd)
      (cgPk n v k p) (cgPk n v k q)
    rw [cgPk_keep hRic hF k (by omega) k le_rfl hkd, cgPk_keep hRic hF k (by omega) k le_rfl hkd] at this
    show _ = _ + (v k p - v k q) ^ 2 + (edist (cgProj n (v k) (cgPk n v k p))
      (cgProj n (v k) (cgPk n v k q))).toReal ^ 2
    rw [this]; ring

omit [ConnectedSpace M] in
theorem cgPk_surj (hRic : RicciGE n M 0) (hF : CGFamN n d v) (a : ℕ → ℝ) :
    ∀ k ≤ d, ∀ y : M, (∀ j < k, v j y = 0) → ∃ p : M, (∀ j < k, v j p = a j) ∧
      (∀ j, k ≤ j → j < d → v j p = v j y) ∧ cgPk n v k p = y := by
  intro k
  induction k with
  | zero => intro _ y _; exact ⟨y, by simp, by simp, rfl⟩
  | succ k ih =>
    intro hk y hy
    have hkd : k < d := by omega
    have hy' : ∀ j < k, v j (cgFlow n (v k) (a k) y) = 0 := fun j hj ↦ by
      rw [hF.cgFlow_eq hRic hkd (by omega) (by omega), hy j (by omega)]
    obtain ⟨p, h1, h2, h3⟩ := ih (by omega) _ hy'
    have hyk : v k y = 0 := hy k (by omega)
    refine ⟨p, fun j hj ↦ ?_, fun j hj hjd ↦ ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        rw [h2 j le_rfl hkd, u_cgFlow hRic (hF.1 j hkd) (hF.2.1 j hkd) (hF.norm_sq hkd), hyk]
        ring
      · exact h1 j (by omega)
    · rw [h2 j (by omega) hjd, hF.cgFlow_eq hRic hkd hjd (by omega)]
    · show cgProj n (v k) (cgPk n v k p) = y
      rw [h3]
      exact cgProj_flow hRic (hF.1 k hkd) (hF.2.1 k hkd) (hF.norm_sq hkd) _ hyk

end Family

end RicciGeometry
