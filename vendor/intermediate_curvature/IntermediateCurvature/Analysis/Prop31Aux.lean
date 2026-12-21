module

public import IntermediateCurvature.Analysis.Prop31Fields
public import IntermediateCurvature.Analysis.GramAlgebra

/-!
# Auxiliary results for Proposition 3.1

* `gram_field_identity`: the multilinear identity that turns the paper's mixed-trace
  formula (8), written with the inverse Gram matrix `P = G⁻¹`, into a sum of Ricci terms
  `Ric(X_a, Y_a)` and curvature terms `⟪R(X_c, V_d) θ_d, Y_c⟫` of the vector fields
  `X_a = s Σ_b P_ba θ_b`, `Y_a = s θ_a`, `V_d = s' Σ_b P_bd θ_b`;
* `sq_opNorm_le_hsNormSq`: `‖A‖² ≤ |A|²_HS`;
* `linearIndependent_of_det_gram_ne_zero`;
* `measure_eball_pos`, `measure_eball_lt_top`: the Riemannian volume of a ball is positive and
  finite.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function VectorField MeasureTheory Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature

/-! ### The multilinear identity -/

section Identity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

lemma sum4_perm (F : Fin k → Fin k → Fin k → Fin k → ℝ) :
    ∑ c, ∑ d, ∑ a, ∑ b, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F a b c d :=
  calc ∑ c, ∑ d, ∑ a, ∑ b, F a b c d = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

lemma gram_field_identity (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (ric : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (θ : Fin k → V) (P : Matrix (Fin k) (Fin k) ℝ) (s s' : ℝ) :
    2 * ∑ a, ric (∑ b, (s * P b a) • θ b) (s • θ a) -
        ∑ c, ∑ d, ⟪R (∑ a, (s * P a c) • θ a) (∑ b, (s' * P b d) • θ b) (θ d), s • θ c⟫ =
      s ^ 2 * (2 * ∑ a, ∑ b, P a b * ric (θ a) (θ b) -
        s' * ∑ a, ∑ b, ∑ c, ∑ d, P a c * P b d * ⟪R (θ a) (θ b) (θ d), θ c⟫) := by
  have hterm1 : ∀ a, ric (∑ b, (s * P b a) • θ b) (s • θ a) =
      ∑ b, s ^ 2 * (P b a * ric (θ b) (θ a)) := by
    intro a
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have h1 : ∑ a, ric (∑ b, (s * P b a) • θ b) (s • θ a) =
      s ^ 2 * ∑ a, ∑ b, P a b * ric (θ a) (θ b) :=
    calc ∑ a, ric (∑ b, (s * P b a) • θ b) (s • θ a)
        = ∑ a, ∑ b, s ^ 2 * (P b a * ric (θ b) (θ a)) := Finset.sum_congr rfl fun a _ ↦ hterm1 a
      _ = ∑ b, ∑ a, s ^ 2 * (P b a * ric (θ b) (θ a)) := Finset.sum_comm
      _ = s ^ 2 * ∑ a, ∑ b, P a b * ric (θ a) (θ b) := by simp only [Finset.mul_sum]
  have hterm2 : ∀ c d,
      ⟪R (∑ a, (s * P a c) • θ a) (∑ b, (s' * P b d) • θ b) (θ d), s • θ c⟫ =
        ∑ b, ∑ a, s ^ 2 * (s' * (P a c * P b d * ⟪R (θ a) (θ b) (θ d), θ c⟫)) := by
    intro c d
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      real_inner_smul_left, real_inner_smul_right, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have h2 : ∑ c, ∑ d, ⟪R (∑ a, (s * P a c) • θ a) (∑ b, (s' * P b d) • θ b) (θ d), s • θ c⟫ =
      s ^ 2 * (s' * ∑ a, ∑ b, ∑ c, ∑ d, P a c * P b d * ⟪R (θ a) (θ b) (θ d), θ c⟫) := by
    rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
        (hterm2 c d).trans Finset.sum_comm,
      sum4_perm (fun a b c d ↦ s ^ 2 * (s' * (P a c * P b d * ⟪R (θ a) (θ b) (θ d), θ c⟫)))]
    simp only [Finset.mul_sum]
  rw [h1, h2]
  ring

/-- A family whose Gram matrix is invertible is linearly independent. -/
lemma linearIndependent_of_det_gram_ne_zero (θ : Fin k → V) (h : (Matrix.gram ℝ θ).det ≠ 0) :
    LinearIndependent ℝ θ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmv : Matrix.mulVec (Matrix.gram ℝ θ) c = 0 := by
    ext a
    have : ⟪θ a, ∑ b, c b • θ b⟫ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at this
    simp only [real_inner_smul_right] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hmv)

end Identity

/-! ### Operator norm versus Hilbert–Schmidt norm -/

section HS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma opNorm_le_sqrt_hsNormSq (A : V →L[ℝ] V) : ‖A‖ ≤ √(hsNormSq A) := by
  set b := stdOrthonormalBasis ℝ V
  rw [hsNormSq_eq_sum A b]
  have hS : 0 ≤ ∑ i, ‖A (b i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv : A v = ∑ i, ⟪b i, v⟫ • A (b i) := by
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul]
  have h1 : ‖A v‖ ≤ ∑ i, |⟪b i, v⟫| * ‖A (b i)‖ := by
    rw [hv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : (∑ i, |⟪b i, v⟫| * ‖A (b i)‖) ^ 2 ≤
      (∑ i, |⟪b i, v⟫| ^ 2) * ∑ i, ‖A (b i)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, |⟪b i, v⟫| ^ 2 = ‖v‖ ^ 2 := by
    simp_rw [sq_abs]
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm v (b i), sq]
  have h0 : 0 ≤ ∑ i, |⟪b i, v⟫| * ‖A (b i)‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h4 : ‖A v‖ ^ 2 ≤ (√(∑ i, ‖A (b i)‖ ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS]
    calc ‖A v‖ ^ 2 ≤ (∑ i, |⟪b i, v⟫| * ‖A (b i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ = _ := by rw [h3, mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4

lemma sq_opNorm_le_hsNormSq (A : V →L[ℝ] V) : ‖A‖ ^ 2 ≤ hsNormSq A := by
  have h := opNorm_le_sqrt_hsNormSq A
  calc ‖A‖ ^ 2 ≤ (√(hsNormSq A)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = hsNormSq A := Real.sq_sqrt (hsNormSq_nonneg A)

end HS

/-! ### Positivity and finiteness of the volume of balls -/

section Volume

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The Riemannian volume of a nonempty open set is positive (here: of a ball). -/
theorem measure_eball_pos (hμ : IsRiemannianVolume n M μ) (x : M) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < μ (eball x (ENNReal.ofReal ρ)) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x with hφ
  set A : Set M := (chartAt (𝔼 n) x).source ∩ eball x (ENNReal.ofReal ρ) with hA
  have hAo : IsOpen A := (chartAt (𝔼 n) x).open_source.inter isOpen_eball
  have hAs : A ⊆ φ.source := by rw [extChartAt_source]; exact inter_subset_left
  have himg : φ '' A = (chartAt (𝔼 n) x) '' A := by
    rw [hφ, extChartAt_coe]; simp [Function.comp_def, image_image]
  have hUo : IsOpen (φ '' A) := by
    rw [himg]; exact (chartAt (𝔼 n) x).isOpen_image_of_subset_source hAo inter_subset_left
  have hxA : φ x ∈ φ '' A :=
    ⟨x, ⟨mem_chart_source _ x, mem_eball_self (ENNReal.ofReal_pos.2 hρ)⟩, rfl⟩
  -- the density is bounded below near `φ x`
  set g : (𝔼 n) → ℝ := fun y ↦ √(chartGram x y).det with hg
  have hgc : ContinuousAt g (φ x) :=
    ((contDiffOn_sqrt_det_chartGram (M := M) x).continuousOn.continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
  have hg0 : 0 < g (φ x) := Real.sqrt_pos.2 (det_chartGram_pos (mem_extChartAt_target x))
  have hev : ∀ᶠ y in 𝓝 (φ x), g (φ x) / 2 < g y :=
    hgc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hUo.mem_nhds hxA) hev)
  have hμA : μ A = ∫⁻ y in φ '' A, ENNReal.ofReal (g y) :=
    hμ x A hAo.measurableSet hAs
  have hpos : 0 < ∫⁻ y in φ '' A, ENNReal.ofReal (g y) := by
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (g (φ x) / 2) * MeasureTheory.volume (ball (φ x) δ) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne'
            (measure_ball_pos _ _ hδ).ne'
      _ = ∫⁻ _y in ball (φ x) δ, ENNReal.ofReal (g (φ x) / 2) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in ball (φ x) δ, ENNReal.ofReal (g y) :=
          setLIntegral_mono' measurableSet_ball fun y hy ↦
            ENNReal.ofReal_le_ofReal (hball hy).2.le
      _ ≤ ∫⁻ y in φ '' A, ENNReal.ofReal (g y) :=
          lintegral_mono_set fun y hy ↦ (hball hy).1
  rw [← hμA] at hpos
  exact hpos.trans_le (measure_mono inter_subset_right)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]

theorem measure_closedEBall_lt_top (hμ : IsRiemannianVolume n M μ) (x : M) (ρ : ℝ) :
    μ (closedEBall x (ENNReal.ofReal ρ)) < ⊤ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
    ENNReal.ofReal_ne_top).measure_lt_top

theorem measure_eball_lt_top (hμ : IsRiemannianVolume n M μ) (x : M) (ρ : ℝ) :
    μ (eball x (ENNReal.ofReal ρ)) < ⊤ :=
  (measure_mono eball_subset_closedEBall).trans_lt (measure_closedEBall_lt_top hμ x ρ)

end Volume

end IntermediateCurvature
