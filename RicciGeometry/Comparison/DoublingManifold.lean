module

public import RicciGeometry.Comparison.Doubling
public import RicciGeometry.Volume
public import IntermediateCurvature.Geometry.BishopGromov2
public import IntermediateCurvature.Analysis.Prop31Aux

/-!
# Uniform local doubling under `Ric ≥ (n − 1)k`, `k ≤ 0` (lecture notes, Theorem 9.5, p. 52)

Setting: `M` modelled on `𝔼 n`, `n ≥ 1`, smooth Riemannian metric whose extended distance is the
Riemannian distance (`IsRiemannianManifold`), complete, `μ` the Riemannian volume
(`IsRiemannianVolume`), `Ric ≥ (n − 1)k` written `RicciGE n M ((n − 1) * k)` (`RicciGE` has no
factor `n − 1`), `k ≤ 0` (convention R10), open balls `B_r(p) = eball p (ofReal r)`.

Intermediate versions (`_of_connected`): `M` is assumed connected (the source volume tools
`antitoneOn_measure_eball_div_volModel`, `measure_inter_eball_eq_polar`, `measure_eball_lt_top`,
`exists_isRiemannianVolume` require `ConnectedSpace M`). The notes' statement has no connectedness
hypothesis; the reduction to the component of the centre is not done here.

* `doublingConst n k R = 2ⁿ cosh(√(-k (2R)²))ⁿ⁻¹` (explicit; `≥ sup_{0<r≤R} v(n,k,2r)/v(n,k,r)`);
* `measure_eball_two_mul_le_of_connected`: `μ(B_{2r}(p)) ≤ doublingConst n k R · μ(B_r(p))` for
  `0 < r ≤ R` (for `n = 1` the constant is `2` and no curvature hypothesis is used);
* `exists_measure_eball_two_mul_le_of_connected`: Theorem 9.5(i) (connected `M`);
* `exists_finset_cover_of_connected`: Theorem 9.5(ii) (connected `M`), constant
  `doublingConst n k (2R) ^ 5`;
* `isLocallyDoubling_of_connected`, `isLocallyMetricallyDoubling_of_connected`: the
  per-manifold consequences in the language of Definitions 9.2–9.3.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The explicit doubling constant `C(n, k, R) = 2ⁿ cosh(√(-k (2R)²))ⁿ⁻¹` of Theorem 9.5(i). -/
def doublingConst (n : ℕ) (k R : ℝ) : ℝ := 2 ^ n * Real.cosh √(-k * (2 * R) ^ 2) ^ (n - 1)

theorem doublingConst_pos (n : ℕ) (k R : ℝ) : 0 < doublingConst n k R := by
  unfold doublingConst
  have := Real.cosh_pos √(-k * (2 * R) ^ 2)
  positivity

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- `truncCutTime p θ r = min (truncCutTime p θ R) r` for `0 ≤ r ≤ R`. -/
lemma truncCutTime_eq_min_truncCutTime (p : M) (θ : 𝔼 n) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r ≤ R) : truncCutTime p θ r = min (truncCutTime p θ R) r := by
  unfold truncCutTime
  have h : min (cutTime p θ) (ENNReal.ofReal r) =
      min (min (cutTime p θ) (ENNReal.ofReal R)) (ENNReal.ofReal r) := by
    rw [min_assoc, min_eq_right (ENNReal.ofReal_le_ofReal hrR)]
  rw [h, ENNReal.toReal_min (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- In dimension one the polar density is `1` (empty Jacobi frame). -/
lemma polarDensity_eq_one_of_dim_one' [CompleteSpace M] (hn : n = 1) {p : M}
    {L : (𝔼 n) ≃L[ℝ] (𝔼 n)} (hL : IsOrthonormalCoord p L) {θ : 𝔼 n} (hθ : ‖θ‖ = 1) {t : ℝ}
    (ht : 0 < t) : polarDensity p L θ t = 1 := by
  rw [polarDensity_eq_jacobiDensity hL (m := 0) hn hθ (w := Fin.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) ht]
  simp [jacobiDensity, Matrix.det_isEmpty]

variable [MeasurableSpace M] [BorelSpace M]

/-- Dimension one: `μ(B_ρ(p)) = ∫_θ min(c(θ), ρ) dσ(θ)`. -/
lemma measure_eball_eq_of_dim_one' [CompleteSpace M] [ConnectedSpace M] (hn : n = 1)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {p : M} {L : (𝔼 n) ≃L[ℝ] (𝔼 n)}
    (hL : IsOrthonormalCoord p L) (ρ : ℝ) :
    μ (eball p (ENNReal.ofReal ρ)) =
      ∫⁻ θ : sphere (0 : 𝔼 n) 1, ENNReal.ofReal (truncCutTime p (L θ) ρ)
        ∂(volume : Measure (𝔼 n)).toSphere := by
  have h := measure_inter_eball_eq_polar (by omega) hμ hL MeasurableSet.univ ρ
  rw [univ_inter] at h
  rw [h]
  refine lintegral_congr fun θ ↦ ?_
  have hθ : ‖(θ : 𝔼 n)‖ = 1 := by simp
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞)) (fun t ht ↦ by
    rw [indicator_univ, Pi.one_apply, one_mul, polarDensity_eq_one_of_dim_one' hn hL hθ ht.1,
      ENNReal.ofReal_one]), setLIntegral_one, Real.volume_Ioo, sub_zero]

/-- **Dimension one, comparable radii**: `μ(B_{ρ₂}(x)) ≤ (ρ₂/ρ₁) μ(B_{ρ₁}(x))` for
`0 < ρ₁ ≤ ρ₂` (no curvature hypothesis). -/
theorem measure_eball_le_div_mul_of_dim_one [CompleteSpace M] [ConnectedSpace M] (hn : n = 1)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (x : M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁)
    (h₁₂ : ρ₁ ≤ ρ₂) :
    μ (eball x (ENNReal.ofReal ρ₂)) ≤
      ENNReal.ofReal (ρ₂ / ρ₁) * μ (eball x (ENNReal.ofReal ρ₁)) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := n) x
  rw [measure_eball_eq_of_dim_one' hn hμ hL, measure_eball_eq_of_dim_one' hn hμ hL,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ ↦ ?_
  have hq : 1 ≤ ρ₂ / ρ₁ := (one_le_div h₁).2 h₁₂
  set c := truncCutTime x (L θ) ρ₂ with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc2 : c ≤ ρ₂ := by
    rw [hc, truncCutTime]
    calc (min (cutTime x (L θ)) (ENNReal.ofReal ρ₂)).toReal ≤ (ENNReal.ofReal ρ₂).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
      _ = ρ₂ := ENNReal.toReal_ofReal (h₁.le.trans h₁₂)
  rw [truncCutTime_eq_min_truncCutTime x (L θ) h₁.le h₁₂, ← hc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total c ρ₁ with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h, div_mul_cancel₀ _ h₁.ne']
    exact hc2

/-- **Doubling at every scale `r ≤ R`, connected `M`.** Under `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`:
`μ(B_{2r}(p)) ≤ doublingConst n k R · μ(B_r(p))` for `0 < r ≤ R`. -/
theorem measure_eball_two_mul_le_of_connected [CompleteSpace M] [ConnectedSpace M] (hn : 1 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ (eball p (ENNReal.ofReal (2 * r))) ≤
      ENNReal.ofReal (doublingConst n k R) * μ (eball p (ENNReal.ofReal r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine (measure_eball_le_div_mul_of_dim_one rfl hμ p hr (by linarith)).trans ?_
    rw [mul_div_assoc, div_self hr.ne', mul_one]
    simp [doublingConst]
  · have hRic' : RicciGE (m + 1) M (m * k) := by
      convert hRic using 1
      push_cast
      ring
    have hV1 := volModel_pos (Nat.add_one_pos m) hk hr
    have hV2 := volModel_pos (Nat.add_one_pos m) hk (by linarith : (0 : ℝ) < 2 * r)
    have hA := antitoneOn_measure_eball_div_volModel hm hk hRic' hμ p
      (show r ∈ Ioi 0 from hr) (show 2 * r ∈ Ioi 0 by simp only [mem_Ioi]; linarith)
      (by linarith)
    simp only at hA
    have ha0 : ENNReal.ofReal (volModel (m + 1) k (2 * r)) ≠ 0 := (ENNReal.ofReal_pos.2 hV2).ne'
    rw [ENNReal.div_le_iff ha0 ENNReal.ofReal_ne_top] at hA
    have hL : -k * (2 * r) ^ 2 ≤ -k * (2 * R) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith)
    have hB := volModel_div_le (Nat.add_one_pos m) hk hr (by linarith : (0 : ℝ) ≤ 2 * r) hL
    rw [mul_div_assoc, div_self hr.ne', mul_one] at hB
    refine hA.trans (le_of_eq_of_le ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hB.trans_eq (mul_comm _ _))) _))
    rw [ENNReal.ofReal_div_of_pos hV1, div_eq_mul_inv, div_eq_mul_inv]
    ring

end Manifold

/-- **Theorem 9.5(i), connected `M`** (lecture notes, p. 52; intermediate version: `M` connected).
Given `n ≥ 1`, `k ≤ 0`, `R > 0`, there is `C = C(n, k, R)` such that for every complete connected
Riemannian `n`-manifold `M` with `Ric ≥ (n − 1)k` and Riemannian volume `μ`,
`μ(B_{2r}(p)) ≤ C μ(B_r(p))` for every `p ∈ M` and `0 < r < R`. -/
theorem exists_measure_eball_two_mul_le_of_connected (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : k ≤ 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
      IsRiemannianVolume n M μ → RicciGE n M (((n : ℝ) - 1) * k) →
      ∀ p : M, ∀ r : ℝ, 0 < r → r < R →
        μ (eball p (ENNReal.ofReal (2 * r))) ≤
          ENNReal.ofReal C * μ (eball p (ENNReal.ofReal r)) := by
  -- `R > 0` is a hypothesis of the notes; the proof does not need it.
  have _hR := hR
  exact ⟨doublingConst n k R, fun M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p r hr hrR ↦
    measure_eball_two_mul_le_of_connected hn hk hRic hμ p hr hrR.le⟩

/-- **Theorem 9.5(ii), connected `M`** (lecture notes, p. 52; intermediate version: `M` connected).
Given `n ≥ 1`, `k ≤ 0`, `R > 0`, there is `C = C(n, k, R)` such that for every complete connected
Riemannian `n`-manifold `M` with `Ric ≥ (n − 1)k`, every ball `B_r(x) ⊆ M` with `0 < r < R` is
covered by at most `C` balls of radius `r/2`. -/
theorem exists_finset_cover_of_connected (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : k ≤ 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M],
      RicciGE n M (((n : ℝ) - 1) * k) →
      ∀ x : M, ∀ r : ℝ, 0 < r → r < R → ∃ s : Finset M, (s.card : ℝ) ≤ C ∧
        eball x (ENNReal.ofReal r) ⊆ ⋃ y ∈ s, eball y (ENNReal.ofReal (r / 2)) := by
  -- `R > 0` is a hypothesis of the notes; the proof does not need it.
  have _hR := hR
  refine ⟨doublingConst n k (2 * R) ^ 5, fun M _ _ _ _ _ _ _ _ hRic x r hr hrR ↦ ?_⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  obtain ⟨s, hcard, hcov⟩ := exists_finset_cover_of_doubling (m := μ)
    (K := ENNReal.ofReal (doublingConst n k (2 * R))) ENNReal.ofReal_ne_top hr
    (fun y s hs hs2 ↦ measure_eball_two_mul_le_of_connected hn hk hRic hμ y hs (by linarith)) x
    (fun y ↦ measure_eball_pos hμ y (by positivity)) (measure_eball_lt_top hμ x _).ne
  exact ⟨s, natCast_le_pow_five_of_le (doublingConst_pos n k (2 * R)).le hcard, hcov⟩

section Consequences

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- A complete connected Riemannian `n`-manifold with `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`, is
locally doubling for its Riemannian volume (Definition 9.2). -/
theorem isLocallyDoubling_of_connected [MeasurableSpace M] [BorelSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : IsLocallyDoubling μ := fun R _ ↦
  ⟨doublingConst n k R, fun p _ hr hrR ↦
    measure_eball_two_mul_le_of_connected hn hk hRic hμ p hr hrR.le⟩

/-- A complete connected Riemannian `n`-manifold with `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`, is
locally metrically doubling (Definition 9.3). -/
theorem isLocallyMetricallyDoubling_of_connected (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) : IsLocallyMetricallyDoubling M := fun R hR ↦ by
  obtain ⟨C, hC⟩ := exists_finset_cover_of_connected.{u} n hn k hk R hR
  exact ⟨C, hC M hRic⟩

end Consequences

end RicciGeometry
