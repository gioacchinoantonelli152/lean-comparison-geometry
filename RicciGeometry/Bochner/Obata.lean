module

public import RicciGeometry.Bochner.ObataHessian
public import RicciGeometry.Bochner.ObataTwoPoints
public import RicciGeometry.Bochner.ObataModelBall
public import RicciGeometry.Bochner.ObataLipschitzInv

/-!
# Obata's rigidity theorem (lecture notes, Theorem 5.6, equality case, p. 25)

* `sphereDist k a b = ∠(a, b)/√k`: the intrinsic distance of the round sphere of radius `1/√k`.
* `IsRoundSphereIsometry n k F`: `F : M → 𝔼 (n+1)` maps `M` onto the sphere of radius `1/√k` and
  `d(x, y) = sphereDist k (F x) (F y)` (`M ≃ Sⁿ(1/√k)` as metric spaces).
* `obata`: `M` closed, connected, `n ≥ 2`, `Ric ≥ (n-1)k` with `k > 0`, and `f ∈ C^∞(M)` nonconstant
  with `Δf = -nk f`: then `M` is isometric to `Sⁿ(1/√k)`.
* `obata_height`: moreover `f = c ⟪e₀, F ·⟫` is a height function (`c > 0`, `‖e₀‖ = 1`).

The proof assembles Step 1 (`obata_hessian`), Step 2b (`obata_two_points`), Step 3a
(`obata_isModelBall`) and Step 3b (`ObataFData.edist_eq_angle`, `ObataFData.range_eq`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Intrinsic distance of the round sphere of radius `1/√k`. -/
def sphereDist (k : ℝ) {N : ℕ} (a b : 𝔼 N) : ℝ := InnerProductGeometry.angle a b / √k

/-- `M ≃ Sⁿ(1/√k)` as metric spaces: `F` maps `M` onto the sphere of radius `1/√k` in
`𝔼 (n+1)` and `d(x, y) = sphereDist k (F x) (F y)`. -/
def IsRoundSphereIsometry (n : ℕ) {M : Type u} [EMetricSpace M] (k : ℝ) (F : M → 𝔼 (n + 1)) :
    Prop :=
  range F = sphere (0 : 𝔼 (n + 1)) (1 / √k) ∧
    ∀ x y : M, edist x y = ENNReal.ofReal (sphereDist k (F x) (F y))

section Assembly

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompactSpace M] [ConnectedSpace M]
  {k : ℝ} {p q : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {V : M → 𝔼 (m + 1)}

/-- The map `F` of `ObataFData` is an isometry onto the round sphere. -/
theorem ObataFData.isRoundSphereIsometry (h : ObataFData k p q L V) :
    IsRoundSphereIsometry (m + 1) k (obataF k q V) :=
  ⟨h.range_eq, fun x y ↦ h.edist_eq_angle x y⟩

/-- The data of Step 3b exists in the situation of Obata's theorem, `n = m + 1`. -/
theorem obata_exists_data (hm : 1 ≤ m) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * k)) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hlamf : ∀ x, rlap (𝔼 (m + 1)) f x = -(((m + 1 : ℕ) : ℝ) * k) * f x)
    (hnc : ∃ x y, f x ≠ f y) :
    ∃ (p q : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))) (V : M → 𝔼 (m + 1)),
      ObataFData k p q L V ∧ 0 < f p ∧ ∀ x, f x = f p * Real.cos (√k * distFn p x) := by
  have hH := fun x ↦ obata_hessian (n := m + 1) (by omega) hk hRic hf hlamf hnc x
  obtain ⟨p, q, hApos, hpM, -, -, -, hcos, hsum, -, hcutd⟩ :=
    obata_two_points (n := m + 1) (by omega) hk hRic hf hH hnc
  have hRic' : RicciGE (m + 1) M (m * k) := by
    have e : (((m + 1 : ℕ) : ℝ) - 1) * k = m * k := by push_cast; ring
    rwa [e] at hRic
  obtain ⟨hball, hfar⟩ := obata_isModelBall (by omega) hk hRic' hf hH hApos hpM hcos hsum
    (fun θ hθ ↦ (hcutd θ hθ).1)
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hmodel := hball L hL
  obtain ⟨V, hVs, hVinv⟩ := hmodel.smooth_inv
  exact ⟨p, q, L, V, ⟨hk, hL, hmodel, hVs, hVinv, hfar, hsum⟩, hApos, hcos⟩

end Assembly

section Obata

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]

/-- **Theorem 5.6 (Obata), equality case** (p. 25). Let `M` be closed and connected, `n ≥ 2`,
`Ric ≥ (n-1)k` with `k > 0`, and `f ∈ C^∞(M)` nonconstant with `Δf = -n k f`. Then `M` is isometric
to the round sphere `Sⁿ(1/√k)`. -/
theorem obata (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) (hRic : RicciGE n M ((n - 1 : ℝ) * k))
    {f : M → ℝ} (hf : CMDiff ∞ f) (hlamf : ∀ x, rlap (𝔼 n) f x = -((n : ℝ) * k) * f x)
    (hnc : ∃ x y, f x ≠ f y) : ∃ F : M → 𝔼 (n + 1), IsRoundSphereIsometry n k F := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, q, L, V, hD, -, -⟩ := obata_exists_data (m := m) (by omega) hk hRic hf hlamf hnc
  exact ⟨obataF k q V, hD.isRoundSphereIsometry⟩

/-- **Obata, height function.** In the situation of `obata`, the function `f` is a height function
on the sphere: `f = c ⟪e₀, F ·⟫` with `c > 0`, `‖e₀‖ = 1`. -/
theorem obata_height (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) (hRic : RicciGE n M ((n - 1 : ℝ) * k))
    {f : M → ℝ} (hf : CMDiff ∞ f) (hlamf : ∀ x, rlap (𝔼 n) f x = -((n : ℝ) * k) * f x)
    (hnc : ∃ x y, f x ≠ f y) :
    ∃ (F : M → 𝔼 (n + 1)) (e₀ : 𝔼 (n + 1)) (c : ℝ), ‖e₀‖ = 1 ∧ 0 < c ∧
      IsRoundSphereIsometry n k F ∧ ∀ x, f x = c * ⟪e₀, F x⟫ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, q, L, V, hD, hApos, hcos⟩ :=
    obata_exists_data (m := m) (by omega) hk hRic hf hlamf hnc
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  refine ⟨obataF k q V, sphereE0 (m + 1), f p * √k, norm_sphereE0 _, mul_pos hApos hs,
    hD.isRoundSphereIsometry, fun x ↦ ?_⟩
  by_cases hx : x = q
  · subst hx
    have hd : distFn p x = π / √k := by
      have := hD.dsum x
      rw [distFn_self] at this
      linarith
    rw [hcos x, hd, obataF_q, mul_div_cancel₀ _ hs.ne', Real.cos_pi]
    simp only [sphereSouth, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sphereE0]
    field_simp
  · rw [obataF_of_ne hx, inner_e₀_polarSphere (norm_sphereE0 _) (inner_sphereE0_sphereIota _),
      hD.norm_V hx, hcos x]
    field_simp

end Obata

end RicciGeometry
