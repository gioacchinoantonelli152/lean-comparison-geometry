module

public import IntermediateCurvature.Analysis.Hessian

/-!
# The integrated four-field curvature identity (W2)

For vector fields `X Y Z W` of class `C²`:

`⟪R(X,Y)Z, W⟫ = div(⟪∇_Y Z, W⟫ X) - div(⟪∇_X Z, W⟫ Y) + Q(X,Y,Z,W)` (`inner_curvField_eq`),

with the explicit first-order integrand (`curvQ`)

`Q = -⟪∇_Y Z, W⟫ div X - ⟪∇_Y Z, ∇_X W⟫ + ⟪∇_X Z, W⟫ div Y + ⟪∇_X Z, ∇_Y W⟫ - ⟪∇_{[X,Y]} Z, W⟫`.

Integrating (divergence theorem) for `X` vanishing outside a compact set gives
**`integral_inner_curvField`**: `∫ ⟪R(X,Y)Z, W⟫ dμ = ∫ Q dμ`. The pointwise bound
`abs_curvQ_le` controls `Q` by products of two first derivatives and two undifferentiated
fields.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- The first-order integrand of the four-field curvature identity:
`Q = -⟪∇_Y Z, W⟫ div X - ⟪∇_Y Z, ∇_X W⟫ + ⟪∇_X Z, W⟫ div Y + ⟪∇_X Z, ∇_Y W⟫
  - ⟪∇_{[X,Y]} Z, W⟫`. -/
def curvQ (X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y) (z : M) : ℝ :=
  -⟪cov Z z (Y z), W z⟫ * rdiv X z - ⟪cov Z z (Y z), cov W z (X z)⟫ +
    ⟪cov Z z (X z), W z⟫ * rdiv Y z + ⟪cov Z z (X z), cov W z (Y z)⟫ -
    ⟪cov Z z (mlieBracket 𝓘(ℝ, E) X Y z), W z⟫

/-- `⟪∇_X(∇_Y Z), W⟫ = div(⟪∇_Y Z, W⟫ X) - ⟪∇_Y Z, W⟫ div X - ⟪∇_Y Z, ∇_X W⟫`. -/
lemma inner_cov_cov_eq {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y} {z : M}
    (hX : CMDiffAt 2 (T% X) z) (hY : CMDiffAt 2 (T% Y) z) (hZ : CMDiffAt 2 (T% Z) z)
    (hW : CMDiffAt 2 (T% W) z) :
    ⟪cov (fun y ↦ cov Z y (Y y)) z (X z), W z⟫ =
      rdiv ((fun y ↦ ⟪cov Z y (Y y), W y⟫) • X) z - ⟪cov Z z (Y z), W z⟫ * rdiv X z -
        ⟪cov Z z (Y z), cov W z (X z)⟫ := by
  have hYZ := (IsC2.cov hY hZ).mdifferentiableAt one_ne_zero
  have hg : MDiffAt (fun y ↦ ⟪cov Z y (Y y), W y⟫) z :=
    MDifferentiableAt.inner_bundle hYZ (IsC2.mdiff hW)
  rw [rdiv_smul (IsC2.mdiff hX) hg, mvfderiv_inner_eq_cov X hYZ (IsC2.mdiff hW)]
  ring

/-- **Pointwise four-field identity.** -/
theorem inner_curvField_eq {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y} {z : M}
    (hX : CMDiffAt 2 (T% X) z) (hY : CMDiffAt 2 (T% Y) z) (hZ : CMDiffAt 2 (T% Z) z)
    (hW : CMDiffAt 2 (T% W) z) :
    ⟪curvField M X Y Z z, W z⟫ =
      rdiv ((fun y ↦ ⟪cov Z y (Y y), W y⟫) • X) z -
        rdiv ((fun y ↦ ⟪cov Z y (X y), W y⟫) • Y) z + curvQ X Y Z W z := by
  have h1 := inner_cov_cov_eq hX hY hZ hW
  have h2 := inner_cov_cov_eq hY hX hZ hW
  simp only [curvField, inner_sub_left, curvQ]
  rw [h1, h2]
  ring

/-! ### Regularity and support -/

omit [FiniteDimensional ℝ E] in
lemma contMDiffAt_inner_two {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y} {z : M} {k : ℕ∞}
    (hA : CMDiffAt k (T% A) z) (hB : CMDiffAt k (T% B) z) :
    CMDiffAt k (fun y ↦ ⟪A y, B y⟫) z :=
  ContMDiffAt.inner_bundle (h := IsContMDiffRiemannianBundle.of_le (n := ∞)
    (by exact_mod_cast le_top)) hA hB

/-- `y ↦ ∇_{A y} B` is continuous at `z` for `A B` that are `C¹` at `z`. -/
lemma contMDiffAt_cov_zero {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y} {z : M}
    (hA : CMDiffAt 1 (T% A) z) (hB : CMDiffAt 1 (T% B) z) :
    CMDiffAt 0 (T% (fun y ↦ cov B y (A y))) z :=
  contMDiffAt_leviCivitaConnection (I := 𝓘(ℝ, E)) (k := 0) (by simpa using hA)
    (by simpa using hB)

lemma continuous_curvQ {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiff 2 (T% X)) (hY : CMDiff 2 (T% Y)) (hZ : CMDiff 2 (T% Z))
    (hW : CMDiff 2 (T% W)) (hdX : Continuous (rdiv X)) (hdY : Continuous (rdiv Y)) :
    Continuous (curvQ X Y Z W) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have c1 : ∀ {A B C : Π y : M, TangentSpace 𝓘(ℝ, E) y}, CMDiff 2 (T% A) → CMDiff 2 (T% B) →
      CMDiff 2 (T% C) → ContinuousAt (fun y ↦ ⟪cov B y (A y), C y⟫) z := fun hA hB hC ↦
    (contMDiffAt_inner_two (IsC2.cov (hA z) (hB z)) ((hC z).of_le (by norm_num))).continuousAt
  have c2 : ∀ {A B C D : Π y : M, TangentSpace 𝓘(ℝ, E) y}, CMDiff 2 (T% A) → CMDiff 2 (T% B) →
      CMDiff 2 (T% C) → CMDiff 2 (T% D) →
      ContinuousAt (fun y ↦ ⟪cov B y (A y), cov D y (C y)⟫) z := fun hA hB hC hD ↦
    (contMDiffAt_inner_two (IsC2.cov (hA z) (hB z)) (IsC2.cov (hC z) (hD z))).continuousAt
  have c3 : ContinuousAt (fun y ↦ ⟪cov Z y (mlieBracket 𝓘(ℝ, E) X Y y), W y⟫) z :=
    (contMDiffAt_inner_two (contMDiffAt_cov_zero (IsC2.bracket (hX z) (hY z))
      ((hZ z).of_le (by norm_num))) ((hW z).of_le (by norm_num))).continuousAt
  exact (((((c1 hY hZ hW).neg.mul hdX.continuousAt).sub (c2 hY hZ hX hW)).add
    ((c1 hX hZ hW).mul hdY.continuousAt)).add (c2 hX hZ hY hW)).sub c3

/-! ### The pointwise bound -/

/-- Triangle inequality for five terms. -/
lemma abs_five_le (p q r s t : ℝ) : |-p - q + r + s - t| ≤ |p| + |q| + |r| + |s| + |t| := by
  have h1 := le_abs_self p; have h2 := le_abs_self q; have h3 := le_abs_self r
  have h4 := le_abs_self s; have h5 := le_abs_self t
  have g1 := neg_abs_le p; have g2 := neg_abs_le q; have g3 := neg_abs_le r
  have g4 := neg_abs_le s; have g5 := neg_abs_le t
  rw [abs_le]
  constructor <;> linarith

/-- **Pointwise bound** for the first-order integrand:
`|Q| ≤ (dim + 1)(‖∇X‖‖Y‖ + ‖X‖‖∇Y‖)‖∇Z‖‖W‖ + 2‖X‖‖Y‖‖∇Z‖‖∇W‖`. -/
theorem abs_curvQ_le {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y} {z : M}
    (hX : MDiffAt (T% X) z) (hY : MDiffAt (T% Y) z) :
    |curvQ X Y Z W z| ≤
      (Module.finrank ℝ E + 1) * (‖cov X z‖ * ‖Y z‖ + ‖X z‖ * ‖cov Y z‖) * (‖cov Z z‖ * ‖W z‖)
        + 2 * (‖X z‖ * ‖Y z‖) * (‖cov Z z‖ * ‖cov W z‖) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set a := ‖cov X z‖; set b := ‖cov Y z‖; set c := ‖cov Z z‖; set d := ‖cov W z‖
  set x := ‖X z‖; set y := ‖Y z‖; set w := ‖W z‖
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hw : 0 ≤ w := by positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hdivX : |rdiv X z| ≤ N * a := abs_trace_le (cov X z)
  have hdivY : |rdiv Y z| ≤ N * b := abs_trace_le (cov Y z)
  have hop : ∀ (A : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z) v, ‖A v‖ ≤ ‖A‖ * ‖v‖ :=
    fun A v ↦ A.le_opNorm v
  have hbr : ‖mlieBracket 𝓘(ℝ, E) X Y z‖ ≤ b * x + a * y := by
    rw [← cov_sub_cov_eq_mlieBracket hX hY]
    exact (norm_sub_le _ _).trans (add_le_add (hop _ _) (hop _ _))
  have hip : ∀ u v : TangentSpace 𝓘(ℝ, E) z, |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm
  have t1 : |⟪cov Z z (Y z), W z⟫ * rdiv X z| ≤ (c * y * w) * (N * a) := by
    rw [abs_mul]
    exact mul_le_mul ((hip _ _).trans (mul_le_mul_of_nonneg_right (hop _ _) hw)) hdivX
      (abs_nonneg _) (by positivity)
  have t2 : |⟪cov Z z (Y z), cov W z (X z)⟫| ≤ (c * y) * (d * x) :=
    (hip _ _).trans (mul_le_mul (hop _ _) (hop _ _) (norm_nonneg _) (by positivity))
  have t3 : |⟪cov Z z (X z), W z⟫ * rdiv Y z| ≤ (c * x * w) * (N * b) := by
    rw [abs_mul]
    exact mul_le_mul ((hip _ _).trans (mul_le_mul_of_nonneg_right (hop _ _) hw)) hdivY
      (abs_nonneg _) (by positivity)
  have t4 : |⟪cov Z z (X z), cov W z (Y z)⟫| ≤ (c * x) * (d * y) :=
    (hip _ _).trans (mul_le_mul (hop _ _) (hop _ _) (norm_nonneg _) (by positivity))
  have t5 : |⟪cov Z z (mlieBracket 𝓘(ℝ, E) X Y z), W z⟫| ≤ c * (b * x + a * y) * w :=
    (hip _ _).trans (mul_le_mul_of_nonneg_right ((hop _ _).trans
      (mul_le_mul_of_nonneg_left hbr hc)) hw)
  have hQ : |curvQ X Y Z W z| ≤ (c * y * w) * (N * a) + (c * y) * (d * x) +
      (c * x * w) * (N * b) + (c * x) * (d * y) + c * (b * x + a * y) * w := by
    have key := abs_five_le
    have hform : curvQ X Y Z W z = -(⟪cov Z z (Y z), W z⟫ * rdiv X z) -
        ⟪cov Z z (Y z), cov W z (X z)⟫ + ⟪cov Z z (X z), W z⟫ * rdiv Y z +
        ⟪cov Z z (X z), cov W z (Y z)⟫ - ⟪cov Z z (mlieBracket 𝓘(ℝ, E) X Y z), W z⟫ := by
      simp only [curvQ]; ring
    rw [hform]
    exact (key _ _ _ _ _).trans (by linarith [t1, t2, t3, t4, t5])
  refine hQ.trans (le_of_eq ?_)
  ring

end General

/-! ### The integrated identity -/

section Integral

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The integrated four-field curvature identity (W2).** On a σ-compact Riemannian manifold
with Riemannian volume `μ`, for `C²` vector fields `X Y Z W` with `X` vanishing outside a
compact set, `∫ ⟪R(X,Y)Z, W⟫ dμ = ∫ Q(X,Y,Z,W) dμ`. -/
theorem integral_inner_curvField [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {X Y Z W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 2 (T% X))
    (hY : CMDiff 2 (T% Y)) (hZ : CMDiff 2 (T% Z)) (hW : CMDiff 2 (T% W)) {K : Set M}
    (hK : IsCompact K) (hXK : ∀ z ∉ K, X z = 0) :
    ∫ z, ⟪curvField M X Y Z z, W z⟫ ∂μ = ∫ z, curvQ X Y Z W z ∂μ := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set A : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
    (fun y ↦ ⟪CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Z y (Y y), W y⟫) • X
    with hA
  set B : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
    (fun y ↦ ⟪CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Z y (X y), W y⟫) • Y
    with hB
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by norm_num)
  have hY1 : CMDiff 1 (T% Y) := hY.of_le (by norm_num)
  have hAC : CMDiff 1 (T% A) := fun z ↦
    (contMDiffAt_inner_two (IsC2.cov (hY z) (hZ z)) ((hW z).of_le (by norm_num))).smul_section
      (hX1 z)
  have hBC : CMDiff 1 (T% B) := fun z ↦
    (contMDiffAt_inner_two (IsC2.cov (hX z) (hZ z)) ((hW z).of_le (by norm_num))).smul_section
      (hY1 z)
  have hAK : ∀ z ∉ K, A z = 0 := fun z hz ↦ by simp [hA, hXK z hz]
  have hBK : ∀ z ∉ K, B z = 0 := fun z hz ↦ by simp [hB, hXK z hz]
  have hdivA := integral_rdiv_eq_zero hμ hAC hK hAK
  have hdivB := integral_rdiv_eq_zero hμ hBC hK hBK
  have hiA : Integrable (rdiv A) μ :=
    (continuous_rdiv hAC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ rdiv_eq_zero_of_notMem hAC hK.isClosed hAK hz)
  have hiB : Integrable (rdiv B) μ :=
    (continuous_rdiv hBC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ rdiv_eq_zero_of_notMem hBC hK.isClosed hBK hz)
  have hpt : ∀ z, ⟪curvField M X Y Z z, W z⟫ = rdiv A z - rdiv B z + curvQ X Y Z W z :=
    fun z ↦ inner_curvField_eq (hX z) (hY z) (hZ z) (hW z)
  have hQK : ∀ z ∉ K, curvQ X Y Z W z = 0 := by
    intro z hz
    have h0 : ⟪curvField M X Y Z z, W z⟫ = 0 := by
      rw [curvField_eq_curvVec (hX z) (hY z) (hZ z), hXK z hz]
      have := curvVec_smul_left (x := z) (0 : ℝ) 0 (Y z) (Z z)
      rw [zero_smul, zero_smul] at this
      rw [this, inner_zero_left]
    have := hpt z
    rw [h0, rdiv_eq_zero_of_notMem hAC hK.isClosed hAK hz,
      rdiv_eq_zero_of_notMem hBC hK.isClosed hBK hz] at this
    linarith
  have hiQ : Integrable (curvQ X Y Z W) μ :=
    (continuous_curvQ hX hY hZ hW (continuous_rdiv hX1)
      (continuous_rdiv hY1)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK hQK)
  simp_rw [hpt]
  rw [integral_add (f := fun z ↦ rdiv A z - rdiv B z) (hiA.sub hiB) hiQ,
    integral_sub hiA hiB, hdivA, hdivB]
  ring

end Integral

end IntermediateCurvature
