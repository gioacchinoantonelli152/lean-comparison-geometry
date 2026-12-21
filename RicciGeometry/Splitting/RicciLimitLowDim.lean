module

public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.GromovHausdorff.LimitProduct
public import RicciGeometry.GromovHausdorff.Line
public import RicciGeometry.GromovHausdorff.Precompactness
public import RicciGeometry.Splitting.AlmostSplittingLowDim

/-!
# Theorem 16.2 (splitting of Ricci limits) for `n ≤ 1`

Lemma 4.1 of arXiv:2608.14507 needs `n ≥ 2`; the low dimensions are treated directly. The curvature hypothesis is not
used.

* `n = 0`: a complete connected `0`-manifold is a point (Hopf–Rinow,
  `eq_of_finrank_zero_manifold`), so every limit is a point and contains no line
  (`ricciLimit_false_of_eq_zero`).
* `n = 1`: in a complete connected `1`-manifold, `s ↦ exp_q(s u)` (`u` a unit vector) is
  `1`-Lipschitz and every point is `exp_q(c u)` with `|c| = d(q, ·)`; if two points at distance
  `≥ T` from `q` have excess `≤ E < 2T`, it is a pointed `E`-approximation `[-T, T] → B̄_T(q)`
  (`exists_isPointedApprox_real_of_dim_one`). Lifting `γ(±S/2)` of the line of the limit gives
  such points, so the constant sequence `(ℝ, 0)` converges to `(X, γ 0)` and `X ≃ᵢ ℝ`
  (`ricciLimit_isometryEquiv_real_of_eq_one`).
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclidean''' (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- A complete connected Riemannian `0`-manifold is a point. -/
theorem eq_of_finrank_zero_manifold {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 0) M]
    [IsManifold 𝓘(ℝ, 𝔼 0) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 0) ∞ (𝔼 0) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 0) M] [CompleteSpace M] [ConnectedSpace M] (x y : M) :
    x = y := by
  obtain ⟨v, -, hd, -⟩ := exists_expMap_eq_edist (E := 𝔼 0) x y
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  rw [(tnorm_eq_zero (E := 𝔼 0) x).2 rfl, ENNReal.ofReal_zero] at hd
  exact edist_eq_zero.1 hd

section DimOneMetric

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Balls of a complete connected `1`-manifold are approximated by intervals.** If
`d(q₀, q±) ≥ T > 0` and the excess `d(q₀,q⁺) + d(q₀,q⁻) - d(q⁺,q⁻)` is at most `E < 2T`, then
`s ↦ exp_{q₀}(s u)` is a pointed `E`-approximation `[-T, T] → B̄_T(q₀)`. -/
theorem exists_isPointedApprox_real_of_dim_one (q₀ qp qm : M) {T E : ℝ} (hT : 0 < T)
    (hTp : T ≤ dist (toMetricOf q₀) (toMetricOf qp))
    (hTm : T ≤ dist (toMetricOf q₀) (toMetricOf qm))
    (hE : dist (toMetricOf q₀) (toMetricOf qp) + dist (toMetricOf q₀) (toMetricOf qm) -
      dist (toMetricOf qp) (toMetricOf qm) ≤ E) (hE2 : E < 2 * T) :
    ∃ σ : ℝ → MetricOf M, IsPointedApprox σ 0 (toMetricOf q₀) T E := by
  set a := dist (toMetricOf q₀) (toMetricOf qp) with hadef
  set b := dist (toMetricOf q₀) (toMetricOf qm) with hbdef
  have tri : ∀ x y z : M, dist (toMetricOf x) (toMetricOf z) ≤
      dist (toMetricOf x) (toMetricOf y) + dist (toMetricOf y) (toMetricOf z) :=
    fun x y z ↦ dist_triangle _ _ _
  have hdc : ∀ x y : M, dist (toMetricOf x) (toMetricOf y) = dist (toMetricOf y) (toMetricOf x) :=
    fun x y ↦ dist_comm _ _
  obtain ⟨v, hv, hvd, -⟩ := exists_expMap_eq_edist (E := 𝔼 1) q₀ qp
  have hva : @norm (TangentSpace 𝓘(ℝ, 𝔼 1) q₀) _ v = a := by
    rw [hadef, dist_toMetricOf, hvd, ENNReal.toReal_ofReal (tnorm_nonneg (E := 𝔼 1) q₀ _)]
  have ha : 0 < a := by linarith
  set u : 𝔼 1 := a⁻¹ • v with hudef
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 1) q₀) _ u = 1 := by
    rw [hudef, tnorm_smul, hva, abs_of_pos (inv_pos.2 ha), inv_mul_cancel₀ ha.ne']
  set γ : ℝ → M := fun s => expMap (E := 𝔼 1) q₀ (s • u : 𝔼 1) with hγdef
  have hL : ∀ s t, dist (toMetricOf (γ s)) (toMetricOf (γ t)) ≤ |s - t| :=
    edist_expMap_smul_toReal_le q₀ hu
  have hγa : γ a = qp := by
    simp only [hγdef, hudef, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    exact hv
  have hγ0 : γ 0 = q₀ := by
    simp only [hγdef, zero_smul]
    exact expMap_zero q₀
  obtain ⟨c, hc, hcb⟩ := exists_eq_expMap_smul_dim_one q₀ hu qm
  have hγc : γ c = qm := hc
  have hcb' : b = |c| := hcb
  have hex0 := tri qp q₀ qm
  rw [hdc qp q₀] at hex0
  -- `q⁻` lies on the other side of `q₀`
  have hcneg : c < 0 := by
    by_contra hc0
    replace hc0 := not_lt.1 hc0
    rw [abs_of_nonneg hc0] at hcb'
    have h1 := hL a c
    rw [hγa, hγc, ← hcb'] at h1
    rcases abs_cases (a - b) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
  have hcb'' : c = -b := by rw [hcb', abs_of_neg hcneg]; ring
  refine ⟨fun s ↦ toMetricOf (γ s), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hs
    show dist (toMetricOf (γ s)) (toMetricOf q₀) ≤ T
    have := hL s 0
    rw [hγ0, sub_zero] at this
    linarith
  · show toMetricOf (γ 0) = toMetricOf q₀
    rw [hγ0]
  · intro s hs t ht
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hs ht
    show |dist (toMetricOf (γ s)) (toMetricOf (γ t)) - dist s t| ≤ E
    rw [Real.dist_eq]
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm s t]
      exact this t ht s hs (le_of_not_ge hst)
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hst' : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
    have h1 := hL s t
    rw [hst'] at h1 ⊢
    have h2 := hL a t
    rw [hγa, abs_of_nonneg (by linarith)] at h2
    have h3 := hL s c
    rw [hγc, hcb'', abs_of_nonneg (by linarith)] at h3
    have h4 := tri qp (γ t) qm
    have h5 := tri (γ t) (γ s) qm
    rw [hdc (γ t) (γ s)] at h5
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro y hy
    rw [mem_closedBall] at hy
    obtain ⟨c', hc', hcd⟩ := exists_eq_expMap_smul_dim_one q₀ hu (ofMetricOf y)
    refine ⟨c', ?_, ?_⟩
    · rw [mem_closedBall, Real.dist_eq, sub_zero, ← hcd]
      have : dist (toMetricOf q₀) y = (edist q₀ (ofMetricOf y)).toReal := rfl
      rw [← this, dist_comm]
      exact hy
    · show dist (toMetricOf (γ c')) y ≤ E
      have hγc' : γ c' = ofMetricOf y := hc'
      rw [hγc', toMetricOf_ofMetricOf, dist_self]
      linarith

end DimOneMetric

section LowDim

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **`n = 0`**: a pointed limit of complete `0`-manifolds contains no line. -/
theorem ricciLimit_false_of_eq_zero (hn : n = 0) (p : ∀ i, M i) {X : Type v} [MetricSpace X]
    [ProperSpace X] {x : X} (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    {γ : ℝ → X} (hγ : IsLine γ) : False := by
  subst hn
  obtain ⟨T, ε, f, hT, hε, hf⟩ := hconv.pointedGHCloseConverges
  set R₀ := dist (γ 0) x + dist (γ 1) x with hR₀
  have hev : ∀ᶠ i in atTop, (dist (f i (PointedComponent.base 0 (p i))) x ≤ ε i ∧
      DistortionLE (f i) (closedBall (PointedComponent.base 0 (p i)) (T i)) (ε i) ∧
      ∀ w ∈ closedBall x (T i - ε i), ∃ a ∈ closedBall (PointedComponent.base 0 (p i)) (T i),
        dist (f i a) w ≤ ε i) ∧ R₀ + 1 ≤ T i ∧ ε i ≤ 1 / 4 :=
    hf.and ((hT.eventually_ge_atTop _).and (hε.eventually (ge_mem_nhds (by norm_num))))
  obtain ⟨i, ⟨-, -, h3⟩, hTi, hεi⟩ := hev.exists
  have h0 : dist (γ 0) x ≤ R₀ := by rw [hR₀]; linarith [dist_nonneg (x := γ 1) (y := x)]
  have h1 : dist (γ 1) x ≤ R₀ := by rw [hR₀]; linarith [dist_nonneg (x := γ 0) (y := x)]
  obtain ⟨a₀, -, ha₀⟩ := h3 (γ 0) (mem_closedBall.2 (by linarith))
  obtain ⟨a₁, -, ha₁⟩ := h3 (γ 1) (mem_closedBall.2 (by linarith))
  have hEq : a₀ = a₁ := eq_of_finrank_zero_manifold (ofMetricOf a₀) (ofMetricOf a₁)
  rw [hEq] at ha₀
  have hγ01 := hγ 0 1
  norm_num at hγ01
  linarith [dist_triangle (γ 0) (f i a₁) (γ 1), dist_comm (γ 0) (f i a₁)]

/-- **`n = 1`**: a pointed limit of complete `1`-manifolds containing a line is isometric to `ℝ`. -/
theorem ricciLimit_isometryEquiv_real_of_eq_one (hn : n = 1) (p : ∀ i, M i) {X : Type v}
    [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    {γ : ℝ → X} (hγ : IsLine γ) : Nonempty (X ≃ᵢ ℝ) := by
  classical
  subst hn
  have hX : IsGeodesicSpace X := isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconv.pointedGHCloseConverges
  obtain ⟨q, hq, -⟩ := PointedConverges.exists_recenter hX
    (hconv.pointedGHCloseConverges.pointedConverges hX) (γ 0)
  obtain ⟨S, η, h, hS, hη, hh⟩ := hq
  set T : ℕ → ℝ := fun i ↦ S i / 2 - 3 * η i with hTdef
  set E : ℕ → ℝ := fun i ↦ 9 * η i + 2 * (7 * η i) with hEdef
  have hσ : ∀ i, ∃ σ : ℝ → X, (IsPointedApprox (h i) (q i) (γ 0) (S i) (η i) ∧ 1 ≤ S i ∧
      η i ≤ 1 / 100) → IsPointedApprox σ 0 (γ 0) (T i) (E i) := by
    intro i
    by_cases hi : IsPointedApprox (h i) (q i) (γ 0) (S i) (η i) ∧ 1 ≤ S i ∧ η i ≤ 1 / 100
    · obtain ⟨hi1, hS1, hη1⟩ := hi
      have hη0 : 0 ≤ η i := hi1.nonneg (by linarith)
      obtain ⟨hbar, hbar1, -, -⟩ := hi1.exists_quasiInverse
      set A := S i / 2 with hA
      have hmem : ∀ t : ℝ, |t| ≤ A → γ t ∈ closedBall (γ 0) (S i) := fun t ht ↦ by
        rw [mem_closedBall, hγ t 0, sub_zero]
        linarith
      have hA0 : 0 ≤ A := by linarith
      have hp := hmem A (by rw [abs_of_nonneg hA0])
      have hm := hmem (-A) (by rw [abs_neg, abs_of_nonneg hA0])
      have h0 := hmem 0 (by rw [abs_zero]; linarith)
      have gA : dist (γ 0) (γ A) = A := by rw [hγ 0 A, zero_sub, abs_neg, abs_of_nonneg hA0]
      have gmA : dist (γ 0) (γ (-A)) = A := by
        rw [hγ 0 (-A), zero_sub, neg_neg, abs_of_nonneg hA0]
      have gpm : dist (γ A) (γ (-A)) = 2 * A := by
        rw [hγ A (-A), sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      have dp := hbar1.distortion _ h0 _ hp
      have dm := hbar1.distortion _ h0 _ hm
      have dpm := hbar1.distortion _ hp _ hm
      rw [hbar1.map_base, gA, abs_le] at dp
      rw [hbar1.map_base, gmA, abs_le] at dm
      rw [gpm, abs_le] at dpm
      obtain ⟨σ₀, hσ₀⟩ := exists_isPointedApprox_real_of_dim_one (M := componentOpens (𝔼 1) (p i))
        (ofMetricOf (q i)) (ofMetricOf (hbar (γ A))) (ofMetricOf (hbar (γ (-A))))
        (T := T i) (E := 9 * η i) (show 0 < S i / 2 - 3 * η i by linarith)
        (show S i / 2 - 3 * η i ≤ dist (q i) (hbar (γ A)) by linarith)
        (show S i / 2 - 3 * η i ≤ dist (q i) (hbar (γ (-A))) by linarith)
        (show dist (q i) (hbar (γ A)) + dist (q i) (hbar (γ (-A))) -
          dist (hbar (γ A)) (hbar (γ (-A))) ≤ 9 * η i by linarith)
        (show 9 * η i < 2 * (S i / 2 - 3 * η i) by linarith)
      obtain ⟨h', hh', -⟩ := (hi1.ghClose (by linarith)).exists_isPointedApprox hX
        (show (0 : ℝ) ≤ S i / 2 - 3 * η i by linarith)
        (show S i / 2 - 3 * η i ≤ S i by linarith)
      exact ⟨fun t ↦ h' (σ₀ t), fun _ ↦ hσ₀.comp hh'⟩
    · exact ⟨fun _ ↦ γ 0, fun h' ↦ absurd h' hi⟩
  choose σ hσ using hσ
  have hTt : Tendsto T atTop atTop := by
    have h3 : Tendsto (fun i ↦ -(3 * η i)) atTop (𝓝 (-(3 * 0))) := (hη.const_mul 3).neg
    have := (hS.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add h3
    refine this.congr fun i ↦ ?_
    simp only [hTdef]
    ring
  have hEt : Tendsto E atTop (𝓝 0) := by
    have := (hη.const_mul 9).add ((hη.const_mul 7).const_mul 2)
    have h0 : (9 : ℝ) * 0 + 2 * (7 * 0) = 0 := by norm_num
    rw [h0] at this
    exact this
  have hconst : PointedConverges (Z := fun _ : ℕ ↦ ℝ) (fun _ ↦ (0 : ℝ)) (γ 0) := by
    refine ⟨T, E, σ, hTt, hEt, ?_⟩
    filter_upwards [hh, hS.eventually_ge_atTop 1, hη.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 100))] with i h1 h2 h3
    exact hσ i ⟨h1, h2, h3⟩
  obtain ⟨e, -⟩ := exists_isometryEquiv_of_pointedConverges hconst
  exact ⟨e.symm⟩

end LowDim

end RicciGeometry
