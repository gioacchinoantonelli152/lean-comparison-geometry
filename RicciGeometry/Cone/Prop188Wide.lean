module

public import RicciGeometry.Cone.Prop188
public import RicciGeometry.Cone.Lemma1810Hessian

/-!
# Proposition 18.8 on a wider annulus (supporting Lemma 18.10)

Lecture notes, proof of Lemma 18.10 (p. 128): "I am neglecting the possible issue that some
geodesics in the construction go outside `B_1(p) ∖ B_ε(p)`. This can be easily fixed by … taking
slightly bigger annuli". Segments between points of `B_1(p)` stay in `B_2(p)`, so the
conical estimates are needed on `B_{5/2}(p) ∖ B_ε(p)`. This file reruns the proof of
Proposition 18.8 with the Dirichlet problem on `{ε/8 < d_p < 12}` instead of `{ε/8 < d_p < 8}`:

* `eq_thirtyfive_twelve` — (35) for `0 < s ≤ 12` under `ratio(12) − ratio(16) < δ` (the same
  monotone-quantity argument as `eq_thirtyfive`);
* `pinching_twelve_of_pinching` — (#2′) implies `ratio(12) − ratio(16) < δ` (Bishop–Gromov).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Uniform model bound: `|n V(s) − s S(s)| ≤ C₁ δ` for `0 < s ≤ 12`, `0 < δ ≤ 1`. -/
theorem abs_volModel_sub_modelArea_le_twelve (m : ℕ) {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : 0 < s) (hs12 : s ≤ 12) :
    |((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s - s * modelArea (m + 1) (-δ) s| ≤
      sphereArea (m + 1) * 12 ^ (m + 1) * (72 * m * Real.exp (72 * m)) * δ := by
  have hκ : -δ ≤ 0 := by linarith
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  set A := sphereArea (m + 1) with hA
  set c := Real.cosh √(δ * 12 ^ 2) ^ m with hc
  have hL : -(-δ) * s ^ 2 ≤ δ * 12 ^ 2 := by
    have : s ^ 2 ≤ 12 ^ 2 := pow_le_pow_left₀ hs.le hs12 2
    nlinarith
  set X := A * s ^ (m + 1) with hX
  have hX0 : 0 ≤ X := mul_nonneg hA0.le (pow_nonneg hs.le _)
  have hNV0 : ((m + 1 : ℕ) : ℝ) * volModel (m + 1) 0 s = X := by
    rw [volModel_zero_curv (Nat.add_one_pos m) s, ← hA, hX]
    field_simp
  have i1 : X ≤ ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s := by
    rw [← hNV0]
    exact mul_le_mul_of_nonneg_left (volModel_zero_le (Nat.add_one_pos m) hκ hs.le)
      (Nat.cast_nonneg _)
  have i2 : ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s ≤ c * X := by
    have h : volModel (m + 1) (-δ) s ≤ c * volModel (m + 1) 0 s := by
      have h' := volModel_le_mul_volModel_zero (n := m + 1) hκ hs.le hL
      rwa [Nat.add_sub_cancel] at h'
    rw [← hNV0]
    calc ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s
        ≤ ((m + 1 : ℕ) : ℝ) * (c * volModel (m + 1) 0 s) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsn1 : s ≤ sn (-δ) s := self_le_sn hκ hs.le
  have hsn2 : sn (-δ) s ≤ Real.cosh √(δ * 12 ^ 2) * s := sn_le_cosh_mul hκ hs.le hL
  have hSdef : s * modelArea (m + 1) (-δ) s = A * s * sn (-δ) s ^ m := by
    simp only [modelArea, Nat.add_sub_cancel, ← hA]; ring
  have hXdef : X = A * s * s ^ m := by rw [hX, pow_succ]; ring
  have i3 : X ≤ s * modelArea (m + 1) (-δ) s := by
    rw [hSdef, hXdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsn1 m)
      (mul_nonneg hA0.le hs.le)
  have i4 : s * modelArea (m + 1) (-δ) s ≤ c * X := by
    rw [hSdef, hXdef]
    have h := pow_le_pow_left₀ (hs.le.trans hsn1) hsn2 m
    rw [mul_pow, ← hc] at h
    calc A * s * sn (-δ) s ^ m ≤ A * s * (c * s ^ m) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hA0.le hs.le)
      _ = c * (A * s * s ^ m) := by ring
  have hab : |((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s - s * modelArea (m + 1) (-δ) s| ≤
      (c - 1) * X := by
    rw [abs_le]; constructor <;> nlinarith
  have hcexp : c ≤ Real.exp (m * (72 * δ)) := by
    rw [hc, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.cosh_pos _).le ?_ m
    refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
  have hu : 0 ≤ (m : ℝ) * (72 * δ) := by positivity
  have hexp1 : Real.exp (m * (72 * δ)) - 1 ≤ m * (72 * δ) * Real.exp (m * (72 * δ)) := by
    have h := Real.add_one_le_exp (-(m * (72 * δ)))
    have he : Real.exp (-(m * (72 * δ))) * Real.exp (m * (72 * δ)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (m * (72 * δ))).le]
  have hexp2 : Real.exp (m * (72 * δ)) ≤ Real.exp (72 * m) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hc' : c - 1 ≤ 72 * m * Real.exp (72 * m) * δ := by
    have : m * (72 * δ) * Real.exp (m * (72 * δ)) ≤ m * (72 * δ) * Real.exp (72 * m) :=
      mul_le_mul_of_nonneg_left hexp2 hu
    nlinarith
  have hs8' : X ≤ A * 12 ^ (m + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hs12 _) hA0.le
  calc _ ≤ (c - 1) * X := hab
    _ ≤ (72 * m * Real.exp (72 * m) * δ) * (A * 12 ^ (m + 1)) :=
        mul_le_mul hc' hs8' hX0 (mul_nonneg (by positivity) hδ.le)
    _ = _ := by ring

/-- **(35) up to radius `12`**: there is `C = C(n)`, `n = m + 1`, such that for every
`δ ∈ (0, 1]`, every complete connected Riemannian `n`-manifold with `Ric ≥ −(n − 1)δ` and
`|B_12|/V(12) − |B_16|/V(16) < δ` at `p`: `|n |B_s(p)| − s P(s)| ≤ C δ` for `0 < s ≤ 12`. -/
theorem eq_thirtyfive_twelve (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))), IsOrthonormalCoord p L →
        ballVolume μ p 12 / volModel (m + 1) (-δ) 12 -
          ballVolume μ p 16 / volModel (m + 1) (-δ) 16 < δ →
        ∀ s : ℝ, 0 < s → s ≤ 12 →
          |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ C * δ := by
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  set A := sphereArea (m + 1) with hA
  set V0 := volModel (m + 1) 0 with hV0
  set c16 := Real.cosh 16 ^ m with hc16
  set D0 := V0 16 - V0 12 with hD0
  have hD0pos : 0 < D0 := by
    rw [hD0, hV0, volModel_zero_curv (Nat.add_one_pos m), volModel_zero_curv (Nat.add_one_pos m),
      ← sub_div]
    apply div_pos _ (by positivity)
    rw [← mul_sub]
    exact mul_pos hA0 (sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)))
  set K := (c16 * V0 16) ^ 2 / D0 with hK
  set C₁ := A * 12 ^ (m + 1) * (72 * m * Real.exp (72 * m)) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg hA0.le (by positivity)) (by positivity)
  have hK0 : 0 ≤ K := div_nonneg (sq_nonneg _) hD0pos.le
  refine ⟨((m + 1 : ℕ) : ℝ) * K + C₁, add_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0) hC₁0, ?_⟩
  intro δ hδ hδ1 M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p L hL h2 s hs hs8
  have hκ : -δ ≤ 0 := by linarith
  have hR := ricciGE_mul_neg_of_pinching hRic
  have hn1 : 0 < m + 1 := Nat.add_one_pos m
  set V := volModel (m + 1) (-δ) with hV
  have hV8 : 0 < V 12 := volModel_pos hn1 hκ (by norm_num)
  have hV16 : 0 < V 16 := volModel_pos hn1 hκ (by norm_num)
  have hV16le : V 16 ≤ c16 * V0 16 := by
    have h := volModel_le_mul_volModel_zero (n := m + 1) hκ (r := 16) (by norm_num)
      (L := 16 ^ 2) (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num), Nat.add_sub_cancel] at h
  have hD : D0 ≤ V 16 - V 12 := by
    rw [hD0, hV0, hV, ← integral_modelArea, ← integral_modelArea]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_modelArea _ _).intervalIntegrable _ _)
      ((continuous_modelArea _ _).intervalIntegrable _ _) fun t ht ↦ ?_
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    simp only [modelArea, sn_zero_curv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (self_le_sn hκ ht0) _) hA0.le
  have hV8le : V 12 ≤ V 16 := by
    have := volModel_sub_nonneg (m + 1) hκ (by norm_num : (0 : ℝ) ≤ 12)
      (by norm_num : (12 : ℝ) ≤ 16)
    linarith
  have hKb : V 12 * V 16 ≤ K * (V 16 - V 12) := by
    have hKD : K * D0 = (c16 * V0 16) ^ 2 := div_mul_cancel₀ _ hD0pos.ne'
    have h1 : K * D0 ≤ K * (V 16 - V 12) := mul_le_mul_of_nonneg_left hD hK0
    have h2 : V 16 ^ 2 ≤ (c16 * V0 16) ^ 2 := pow_le_pow_left₀ hV16.le hV16le 2
    have h3 : V 12 * V 16 ≤ V 16 * V 16 := mul_le_mul_of_nonneg_right hV8le hV16.le
    linarith
  have hDpos : 0 < V 16 - V 12 := hD0pos.trans_le hD
  exact thirtyfive_core (Nat.cast_nonneg _) (modelArea_pos hn1 hκ hs)
    (modelArea_pos hn1 hκ (by norm_num)) (volModel_pos hn1 hκ hs).le hV8 hV16 hδ.le hDpos
    ENNReal.toReal_nonneg (perimeter_le_modelArea_real hκ hR hL hs)
    (perimeter_mul_le_real hκ hR hL hs hs8)
    (by simpa [volModel_zero_radius, ballVolume_zero] using
      perimeter_mul_volModel_le hμ hκ hR hL hs le_rfl hs.le le_rfl)
    (perimeter_mul_volModel_le hμ hκ hR hL (r := 12) (by norm_num) hs.le hs8 le_rfl)
    (volModel_mul_le_perimeter hμ hκ hR hL (r := 12) (by norm_num) le_rfl
      (by norm_num : (12 : ℝ) ≤ 16))
    h2 hKb (abs_volModel_sub_modelArea_le_twelve m hδ hδ1 hs hs8)

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- (#2′) implies the pinching between the radii `12` and `16` (`0 < δ ≤ 12`). -/
theorem pinching_twelve_of_pinching [CompleteSpace M] {δ : ℝ} (hδ : 0 < δ) (hδ12 : δ ≤ 12)
    (hRic : RicciGE n M (-(((n : ℝ) - 1) * δ))) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M)
    (h2' : ballVolume μ p δ / volModel n (-δ) δ - ballVolume μ p 16 / volModel n (-δ) 16 < δ) :
    ballVolume μ p 12 / volModel n (-δ) 12 - ballVolume μ p 16 / volModel n (-δ) 16 < δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ r, volModel 0 (-δ) r = 0 := fun r ↦ by simp [volModel, sphereArea]
    simp only [h0, div_zero, sub_zero]
    exact hδ
  · have hRic' : RicciGE n M (((n : ℝ) - 1) * (-δ)) := by rw [mul_neg]; exact hRic
    have := ballVolume_div_volModel_antitone hn (by linarith) hRic' hμ p hδ hδ12
    linarith

end General

/-! ### The explicit bounds on the wide annulus -/

/-- `V(n, −1, 12)`, an upper bound for `|B_12(p)|`. -/
def w188V (m : ℕ) : ℝ := volModel (m + 1) (-1) 12

/-- The sup bound (α) on `{ε/8 < d_p < 12}`. -/
def w188A (m : ℕ) (ε : ℝ) : ℝ := 2 * 12 ^ (m + 1 + 2) / (ε / 8) ^ (m + 1) + 12 ^ 2 + 1

/-- The gradient bound (γ′) on `{ε/4 ≤ d_p ≤ 10}`. -/
def w188G (m : ℕ) (ε : ℝ) : ℝ :=
  cyPoissonConst (m + 1) * (w188A m ε + 2 * ((m + 1 : ℕ) : ℝ)) / (ε / 8)

/-- The energy bound. -/
def w188E (m : ℕ) (ε C δ : ℝ) : ℝ :=
  2 * ((w188A m ε + 12 ^ 2 + 1 + 1) * (2 * (2 * 12 * √(m * (m * δ))) * w188V m + 4 * (C * δ)) + δ)

/-- The bound for (c). -/
def w188L (m : ℕ) (ε C δ : ℝ) : ℝ := √(w188E m ε C δ) * (1 + w188V m) / 2

/-- The bound (γ) for `∫ |h − d_p²|`. -/
def w188Γ (m : ℕ) (ν ε C δ : ℝ) : ℝ :=
  segConst m (-δ * 12 ^ 2) * 12 * (2 * w188V m) *
      ((√(w188E m ε C δ) + √δ) * (1 + w188V m) / 2) / p188c m ν ε + δ * w188V m

/-- The bound for (b). -/
def w188B (m : ℕ) (ν ε C δ : ℝ) : ℝ :=
  (w188G m ε + 2 * 10) * w188L m ε C δ + 4 * w188Γ m ν ε C δ

/-- The bound for the `L²` form of (a). -/
def w188H (m : ℕ) (ν ε C δ : ℝ) : ℝ :=
  (gcConst (m + 1) + gcConst (m + 1) / (ε / 4) ^ 2) / 2 * w188B m ν ε C δ +
    m * δ * (w188G m ε ^ 2 * w188V m)

/-- The bound for (a). -/
def w188Hess (m : ℕ) (ν ε C δ : ℝ) : ℝ := √(w188H m ν ε C δ + δ) * (1 + w188V m) / 2

theorem w188A_nonneg (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ w188A m ε := by
  unfold w188A; positivity

theorem w188G_nonneg (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ w188G m ε := by
  unfold w188G
  have := cyPoissonConst_nonneg (m + 1)
  have := w188A_nonneg m hε
  positivity

theorem w188_zero (m : ℕ) (ν ε C : ℝ) :
    w188E m ε C 0 = 0 ∧ w188L m ε C 0 = 0 ∧ w188Γ m ν ε C 0 = 0 ∧ w188B m ν ε C 0 = 0 ∧
      w188H m ν ε C 0 = 0 ∧ w188Hess m ν ε C 0 = 0 := by
  have hE : w188E m ε C 0 = 0 := by simp [w188E]
  have hL : w188L m ε C 0 = 0 := by simp [w188L, hE]
  have hΓ : w188Γ m ν ε C 0 = 0 := by simp [w188Γ, hE]
  have hB : w188B m ν ε C 0 = 0 := by simp [w188B, hL, hΓ]
  have hH : w188H m ν ε C 0 = 0 := by simp [w188H, hB]
  exact ⟨hE, hL, hΓ, hB, hH, by simp [w188Hess, hH]⟩

theorem continuous_w188E (m : ℕ) (ε C : ℝ) : Continuous fun δ ↦ w188E m ε C δ := by
  unfold w188E; fun_prop

theorem continuous_w188L (m : ℕ) (ε C : ℝ) : Continuous fun δ ↦ w188L m ε C δ := by
  unfold w188L
  exact ((Real.continuous_sqrt.comp (continuous_w188E m ε C)).mul continuous_const).div_const _

theorem continuous_w188Γ (m : ℕ) (ν ε C : ℝ) : Continuous fun δ ↦ w188Γ m ν ε C δ := by
  have hs : Continuous fun δ : ℝ ↦ segConst m (-δ * 12 ^ 2) := by unfold segConst; fun_prop
  have hE := continuous_w188E m ε C
  unfold w188Γ
  fun_prop

theorem continuous_w188B (m : ℕ) (ν ε C : ℝ) : Continuous fun δ ↦ w188B m ν ε C δ := by
  have h1 := continuous_w188L m ε C
  have h2 := continuous_w188Γ m ν ε C
  unfold w188B
  fun_prop

theorem continuous_w188Hess (m : ℕ) (ν ε C : ℝ) : Continuous fun δ ↦ w188Hess m ν ε C δ := by
  have h1 := continuous_w188B m ν ε C
  have h2 : Continuous fun δ ↦ w188H m ν ε C δ := by unfold w188H; fun_prop
  unfold w188Hess
  fun_prop

section Steps

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [ConnectedSpace M] in
/-- Bishop–Gromov upper bound `|S| ≤ V(n, −1, 12)` for `S ⊆ B_12(p)` (`δ ≤ 1`). -/
theorem w188_vol12 (hμ : IsRiemannianVolume (m + 1) M μ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M) {S : Set M}
    (hS : S ⊆ eball p (ENNReal.ofReal 12)) : μ S < ⊤ ∧ μ.real S ≤ w188V m := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
      rw [hm1]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hV0 : 0 < w188V m := volModel_pos (by omega) (by norm_num) (by norm_num)
  have hB8 : μ (eball p (ENNReal.ofReal 12)) ≤ ENNReal.ofReal (w188V m) :=
    measure_eball_le_volModel_of_ricciGE_of_le (by omega) hRic1 hμ p (by norm_num)
      (Or.inl (by norm_num))
  exact ⟨((measure_mono hS).trans hB8).trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal hV0.le ((measure_mono hS).trans hB8)⟩

/-- **Step 1 on the wide annulus** `Ω = {ε/8 < d_p < 12}`. -/
theorem wide_step1 (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε C δ : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (hC0 : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ12 : (m : ℝ) * (m * δ) * 12 ^ 2 ≤ 1)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M)
    (hν1 : ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L)
    (hE : ∀ s, 0 < s → s ≤ 12 →
      |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ C * δ) :
    ∃ h : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 12) ∧
      (∀ y ∈ openAnnulus p (ε / 8) 12, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ)) ∧
      (∀ y ∈ openAnnulus p (ε / 8) 12, |h y| ≤ w188A m ε) ∧
      IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
        rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) (openAnnulus p (ε / 8) 12) μ ∧
      ∫ y in openAnnulus p (ε / 8) 12, ‖rgrad (E := 𝔼 (m + 1)) h y -
        rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ w188L m ε C δ ∧
      IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) (openAnnulus p (ε / 8) 12) μ ∧
      ∫ y in openAnnulus p (ε / 8) 12, |h y - distFn p y ^ 2| ∂μ ≤ w188Γ m ν ε C δ := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hn : 1 ≤ m + 1 := by omega
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRicκ : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hε8 : 0 < ε / 8 := by positivity
  have hκb' : (((m + 1 : ℕ) : ℝ) - 1) * (m * δ) * 12 ^ 2 ≤ 1 := by rw [hm1]; exact hκ12
  obtain ⟨g, h, hg, hgc, hgd, hgi, hgη, hh, hΔ, hH⟩ :=
    exists_annulus_poisson_dirichlet hμ p (a := ε / 8) (b := 12) hε8 (by linarith) hδ
  have hbd := annulus_poisson_bounds (n := m + 1) hn hμ hκ hRicκ p hε8 (by linarith) hκb' hg hgc
    hgd hh hΔ hH
  have hA0 : 0 ≤ 2 * (12 : ℝ) ^ (m + 1 + 2) / (ε / 8) ^ (m + 1) := by positivity
  have hhA : ∀ y ∈ openAnnulus p (ε / 8) 12, |h y| ≤ w188A m ε := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := hbd y hy
    unfold w188A
    rw [abs_le]; constructor
    · have : 0 ≤ (12 : ℝ) ^ 2 := sq_nonneg 12
      linarith
    · linarith
  have hgA : ∀ y ∈ openAnnulus p (ε / 8) 12, |g y| ≤ 12 ^ 2 + 1 := fun y hy ↦ by
    have h1 := abs_le.1 (hgd y hy.2.le)
    have h3 : distFn p y ^ 2 ≤ 12 ^ 2 := pow_le_pow_left₀ (distFn_nonneg p y) hy.2.le 2
    have h4 : 0 ≤ distFn p y ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hw : ∀ y ∈ openAnnulus p (ε / 8) 12, |h y - g y| ≤ w188A m ε + 12 ^ 2 + 1 :=
    fun y hy ↦ (abs_sub _ _).trans (add_le_add (hhA y hy) (hgA y hy)) |>.trans_eq (by ring)
  have hAp := w188A_nonneg m hε
  have hrad := exists_annulus_radial_test hμ hL (κ := -δ) (by linarith)
    (ricciGE_mul_neg_of_pinching hRic) hε8 (by linarith : ε / 8 < 12) hE
  have hen := annulus_energy_le (n := m + 1) hn hμ hκ hRicκ p hε8 (by linarith) hg hh hΔ hH
    (C₀ := w188A m ε + 12 ^ 2 + 1) (by positivity) hw hgi hgη hrad
  set Ω := openAnnulus p (ε / 8) 12 with hΩdef
  have hΩ8 : Ω ⊆ eball p (ENNReal.ofReal 12) := fun y hy ↦ mem_eball_ofReal_iff.2 hy.2
  have hμΩ : μ.real Ω ≤ w188V m := (w188_vol12 hμ hδ1 hRic p hΩ8).2
  have hB8real : μ.real (eball p (ENNReal.ofReal 12)) ≤ w188V m :=
    (w188_vol12 hμ hδ1 hRic p subset_rfl).2
  have hca := p188_volc hμ hε hε2 hδ1 hRic p hν1
  have hc0 : 0 < p188c m ν ε := by
    unfold p188c
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) hε8
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  have hEn : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ w188E m ε C δ := by
    refine hen.2.trans ?_
    unfold w188E
    rw [hm1]
    have hc1 : 0 ≤ 2 * (2 * 12 * √((m : ℝ) * (m * δ))) := by positivity
    have hA1 : 0 ≤ w188A m ε + 12 ^ 2 + 1 + 1 := by positivity
    have k1 := mul_le_mul_of_nonneg_left hμΩ hc1
    have k2 := mul_le_mul_of_nonneg_left (add_le_add_right k1 (4 * (C * δ))) hA1
    linarith
  have hE0 : 0 < w188E m ε C δ := by
    unfold w188E
    have hA1 : 0 ≤ w188A m ε + 12 ^ 2 + 1 + 1 := by positivity
    have : 0 ≤ (w188A m ε + 12 ^ 2 + 1 + 1) *
        (2 * (2 * 12 * √((m : ℝ) * (m * δ))) * w188V m + 4 * (C * δ)) := by
      have : 0 < w188V m := volModel_pos (by omega) (by norm_num) (by norm_num)
      exact mul_nonneg hA1 (by positivity)
    linarith
  obtain ⟨i1, b1, iD, hγ⟩ := annulus_L1_bound hμ hδ.le (ricciGE_mul_neg_of_pinching hRic) p
    hε8 (by linarith : ε / 8 < 12) hδ hE0 hg hgd hgi hgη hh hH hen.1 hEn
  have hL : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ w188L m ε C δ := by
    refine b1.trans ?_
    unfold w188L
    gcongr
  refine ⟨h, hh, hΔ, hhA, i1, hL, iD, ?_⟩
  have hs0 := segConst_pos m (-δ * 12 ^ 2)
  have hV0 : 0 < w188V m := volModel_pos (by omega) (by norm_num) (by norm_num)
  have hΩ0 : 0 ≤ μ.real Ω := measureReal_nonneg
  have k1 : segConst m (-δ * 12 ^ 2) * 12 * (2 * μ.real (eball p (ENNReal.ofReal 12))) ≤
      segConst m (-δ * 12 ^ 2) * 12 * (2 * w188V m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k2 : (√(w188E m ε C δ) + √δ) * (1 + μ.real Ω) / 2 ≤
      (√(w188E m ε C δ) + √δ) * (1 + w188V m) / 2 := by gcongr
  have k3 := mul_le_mul k1 k2 (by positivity) (by positivity)
  unfold w188Γ
  exact le_div_add_of_mul_sub_le hc0 hca (hγ.trans k3) (by positivity)
    (mul_le_mul_of_nonneg_left hμΩ hδ.le)

end Steps

section Cutoff

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The cutoff of the wide annulus: `φ = 1` on `{ε ≤ d_p ≤ 5/2}`, support in
`{ε/4 ≤ d_p ≤ 10}`, `|Δφ| ≤ C(n)(1 + 16/ε²)`. -/
theorem exists_wide_cutoff (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ * (5 / 2) ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (p : M) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y, ε ≤ distFn p y → distFn p y ≤ 5 / 2 → φ y = 1) ∧
      tsupport φ ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 10} ∧
      ∀ y, |rlap (𝔼 n) φ y| ≤ gcConst n + gcConst n / (ε / 4) ^ 2 := by
  have hε4 : 0 < ε / 4 := by positivity
  have hgc := gcConst_nonneg hn
  obtain ⟨φ₁, h1s, h1r, h1one, h1t, h1c, -, h1Δ⟩ :=
    exists_good_cutoff (μ := μ) hn hμ (by norm_num : (0 : ℝ) < 5 / 2) hκ hκ1 hRic p
  have hk2 : κ * (ε / 4) ^ 2 ≤ gcKappa n := by
    have : (ε / 4) ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ hε4.le (by linarith) 2
    nlinarith
  obtain ⟨φ₂, h2s, h2r, h2one, h2t, h2c, -, h2Δ⟩ :=
    exists_good_cutoff (μ := μ) hn hμ hε4 hκ hk2 hRic p
  have h2ε : (4 * (ε / 4)) = ε := by ring
  rw [h2ε] at h2t
  have h1t' : ∀ y, ¬ distFn p y < 10 → φ₁ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_eball_ofReal_iff.1 (by
      have := h1t h; rwa [show (4 : ℝ) * (5 / 2) = 10 by norm_num] at this))
  have h2t' : ∀ y, ¬ distFn p y < ε → φ₂ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_eball_ofReal_iff.1 (h2t h))
  have h1one' : ∀ y, distFn p y ≤ 5 / 2 → φ₁ y = 1 := fun y hy ↦
    h1one y ((mem_closedEBall_ofReal_iff (by norm_num)).2 hy)
  have h2one' : ∀ y, distFn p y ≤ ε / 4 → φ₂ y = 1 := fun y hy ↦
    h2one y ((mem_closedEBall_ofReal_iff hε4.le).2 hy)
  refine ⟨fun y ↦ φ₁ y - φ₂ y, h1s.sub h2s, h1c.sub h2c, fun y ↦ ?_, fun y hy1 hy2 ↦ ?_,
    ?_, fun y ↦ ?_⟩
  · have a1 := h1r y
    have a2 := h2r y
    refine ⟨?_, show φ₁ y - φ₂ y ≤ 1 by linarith [a1.2, a2.1]⟩
    show 0 ≤ φ₁ y - φ₂ y
    by_cases hy : distFn p y < ε
    · rw [h1one' y (by linarith)]; linarith [a2.2]
    · rw [h2t' y hy]; linarith [a1.1]
  · show φ₁ y - φ₂ y = 1
    rw [h1one' y hy2, h2t' y (not_lt.2 hy1)]; ring
  · refine closure_minimal (fun y hy ↦ ?_) ((isClosed_le continuous_const
      (continuous_distFn p)).inter (isClosed_le (continuous_distFn p) continuous_const))
    constructor
    · by_contra hlt
      exact hy (show φ₁ y - φ₂ y = 0 by
        rw [h1one' y (by linarith [not_le.1 hlt]), h2one' y (not_le.1 hlt).le]; ring)
    · by_contra hlt
      exact hy (show φ₁ y - φ₂ y = 0 by
        rw [h1t' y (by linarith [not_le.1 hlt]), h2t' y (by linarith [not_le.1 hlt])]; ring)
  · rw [rlap_sub_apply ((h1s y).of_le (by simp)) ((h2s y).of_le (by simp))]
    have a1 := h1Δ y
    have a2 := h2Δ y
    have a1' : gcConst n / (5 / 2) ^ 2 ≤ gcConst n :=
      div_le_self hgc (by norm_num)
    calc |rlap (𝔼 n) φ₁ y - rlap (𝔼 n) φ₂ y|
        ≤ |rlap (𝔼 n) φ₁ y| + |rlap (𝔼 n) φ₂ y| := abs_sub _ _
      _ ≤ _ := add_le_add (a1.trans a1') a2

end Cutoff

section Steps2

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **(γ′) on the wide annulus**: the gradient bound on `{ε/4 ≤ d_p ≤ 10}`. -/
theorem wide_grad {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ)
    (hκ1 : (m : ℝ) * δ ≤ 1)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 12))
    (hΔ : ∀ y ∈ openAnnulus p (ε / 8) 12, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ))
    (hhA : ∀ y ∈ openAnnulus p (ε / 8) 12, |h y| ≤ w188A m ε) :
    ∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 10 →
      ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ w188G m ε := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRicκ : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hε8 : 0 < ε / 8 := by positivity
  have hAp := w188A_nonneg m hε
  set A := w188A m ε + 2 * ((m + 1 : ℕ) : ℝ) with hAdef
  have hn2 : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hApos : 0 < A := by
    have : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hbdA : ∀ y ∈ openAnnulus p (ε / 8) 12, |h y| ≤ A := fun y hy ↦
    (hhA y hy).trans (by linarith)
  have hε82 : (ε / 8) ^ 2 ≤ 1 := by
    rw [sq]; nlinarith
  have hcA : 2 * ((m + 1 : ℕ) : ℝ) * (ε / 8) ^ 2 ≤ A := by nlinarith
  have hκs : (m : ℝ) * δ * (ε / 8) ^ 2 ≤ 1 := by nlinarith
  intro y h1 h2
  exact annulus_grad_bound (by omega) hκ hRicκ p hε8 hκs hApos hcA hh hΔ hbdA (by linarith)
    (by linarith)

/-- **(b) on subsets of `{ε/4 ≤ d_p ≤ 10}`**. -/
theorem wide_b_set (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε C δ : ℝ} (hε : 0 < ε)
    (p : M) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 12))
    (hGb : ∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 10 →
      ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ w188G m ε)
    (i1 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) (openAnnulus p (ε / 8) 12) μ)
    (hL : ∫ y in openAnnulus p (ε / 8) 12, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ w188L m ε C δ)
    (iD : IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) (openAnnulus p (ε / 8) 12) μ)
    (hΓ : ∫ y in openAnnulus p (ε / 8) 12, |h y - distFn p y ^ 2| ∂μ ≤ w188Γ m ν ε C δ) :
    ∀ S ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 10}, MeasurableSet S →
      IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y|) S μ ∧
      ∫ y in S, |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤ w188B m ν ε C δ := by
  intro S hS hSm
  have hSΩ : S ⊆ openAnnulus p (ε / 8) 12 := fun y hy ↦
    ⟨by linarith [(hS hy).1], by linarith [(hS hy).2]⟩
  obtain ⟨iS, bS⟩ := setIntegral_abs_norm_rgrad_sq_sub_le (n := m + 1) (by omega) hμ p hSm
    (hh.continuousOn.mono hSΩ) (G := w188G m ε) (R := 10) (fun y hy ↦ hGb y (hS hy).1 (hS hy).2)
    (fun y hy ↦ (hS hy).2) (i1.mono_set hSΩ) (iD.mono_set hSΩ)
  refine ⟨iS, bS.trans ?_⟩
  have j1 : ∫ y in S, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ ∫ y in openAnnulus p (ε / 8) 12,
      ‖rgrad (E := 𝔼 (m + 1)) h y - rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ :=
    setIntegral_mono_set i1 (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hSΩ)
  have j2 : ∫ y in S, |h y - distFn p y ^ 2| ∂μ ≤
      ∫ y in openAnnulus p (ε / 8) 12, |h y - distFn p y ^ 2| ∂μ :=
    setIntegral_mono_set iD (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hSΩ)
  have hG0 := w188G_nonneg m hε
  have j3 := mul_le_mul_of_nonneg_left (j1.trans hL) (by linarith : (0 : ℝ) ≤ w188G m ε + 2 * 10)
  unfold w188B
  linarith

/-- **(a) on the wide annulus `B_{5/2}(p) ∖ B_ε(p)`**. -/
theorem wide_a (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε C δ : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκg : (m : ℝ) * δ * (5 / 2) ^ 2 ≤ gcKappa (m + 1))
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 12))
    (hΔ : ∀ y ∈ openAnnulus p (ε / 8) 12, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ))
    (hGb : ∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 10 →
      ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ w188G m ε)
    (hbS : ∀ S ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 10}, MeasurableSet S →
      IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y|) S μ ∧
      ∫ y in S, |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤ w188B m ν ε C δ) :
    ∫⁻ y in annulus p ε (5 / 2), hessConeErrE (𝔼 (m + 1)) h y ∂μ ≤
      ENNReal.ofReal (w188Hess m ν ε C δ) := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hn : 1 ≤ m + 1 := by omega
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRicκ : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hε1 : ε ≤ 1 := by linarith
  have hgc := gcConst_nonneg hn
  set S₂ : Set M := {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 10} with hS₂
  have hS₂8 : S₂ ⊆ eball p (ENNReal.ofReal 12) := fun y hy ↦
    mem_eball_ofReal_iff.2 (by linarith [hy.2])
  have hS₂Ω : S₂ ⊆ openAnnulus p (ε / 8) 12 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hAm : MeasurableSet (annulus p ε (5 / 2)) := measurableSet_annulus p ε (5 / 2)
  have hAε : annulus p ε (5 / 2) ⊆ S₂ := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  obtain ⟨φ, hφ, hφc, hφ01, hφ1, hφt, hΔφ⟩ :=
    exists_wide_cutoff (μ := μ) hn hμ hκ hκg hRicκ p hε hε1
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  obtain ⟨iQ, bQ⟩ := setIntegral_hsNormSq_rhess_sub_le hμ hκ hRicκ (isOpen_openAnnulus p _ _)
    hh hΔ hφ hφc (hφt.trans hS₂Ω) hφ01 hΔφ hAm fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact hφ1 y h1 h2.le
  have bK := (hbS _ hφt hKm).2
  have hK8 : tsupport φ ⊆ eball p (ENNReal.ofReal 12) := hφt.trans hS₂8
  have hvK := w188_vol12 hμ hδ1 hRic p hK8
  have iK : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2) (tsupport φ) μ :=
    Integrable.mono' (integrableOn_const (C := w188G m ε ^ 2) hvK.1.ne)
      ((aestronglyMeasurable_norm_rgrad h).pow 2)
      ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hGb y (hφt hy).1 (hφt hy).2) 2))
  have bK2 : ∫ y in tsupport φ, ‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 ∂μ ≤
      w188G m ε ^ 2 * w188V m := by
    calc ∫ y in tsupport φ, ‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 ∂μ
        ≤ ∫ y in tsupport φ, w188G m ε ^ 2 ∂μ :=
          setIntegral_mono_on iK (integrableOn_const hvK.1.ne) hKm fun y hy ↦
            pow_le_pow_left₀ (norm_nonneg _) (hGb y (hφt hy).1 (hφt hy).2) 2
      _ = μ.real (tsupport φ) * w188G m ε ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ w188V m * w188G m ε ^ 2 := mul_le_mul_of_nonneg_right hvK.2 (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hCφ : 0 ≤ (gcConst (m + 1) + gcConst (m + 1) / (ε / 4) ^ 2) / 2 := by positivity
  have hQH : ∫ y in annulus p ε (5 / 2), hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y)) ∂μ ≤
      w188H m ν ε C δ := by
    refine bQ.trans ?_
    unfold w188H
    have k1 := mul_le_mul_of_nonneg_left bK hCφ
    have k2 := mul_le_mul_of_nonneg_left bK2 hκ
    linarith
  have hH0 : 0 ≤ w188H m ν ε C δ :=
    (integral_nonneg fun y ↦ hsNormSq_nonneg _).trans hQH
  have hvA := w188_vol12 hμ hδ1 hRic p (hAε.trans hS₂8)
  have hq2 : IntegrableOn (fun y ↦ √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))) ^ 2)
      (annulus p ε (5 / 2)) μ :=
    iQ.congr_fun (fun y _ ↦ (Real.sq_sqrt (hsNormSq_nonneg _)).symm) hAm
  have hq2b : ∫ y in annulus p ε (5 / 2), √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))) ^ 2 ∂μ ≤
      w188H m ν ε C δ + δ := by
    rw [setIntegral_congr_fun hAm fun y _ ↦ Real.sq_sqrt (hsNormSq_nonneg _)]
    linarith
  have hq1 := setIntegral_abs_le_of_sq hvA.1 hq2 (by linarith) hq2b
  have iq : IntegrableOn (fun y ↦ √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))))
      (annulus p ε (5 / 2)) μ :=
    integrableOn_of_sq hvA.1 (Real.continuous_sqrt.comp_aestronglyMeasurable
      iQ.aestronglyMeasurable) hq2
  unfold hessConeErrE
  rw [← ofReal_integral_eq_lintegral_ofReal iq (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [abs_of_nonneg (Real.sqrt_nonneg _)] at hq1
  refine hq1.trans ?_
  unfold w188Hess
  have := hvA.2
  gcongr

end Steps2

end RicciGeometry
