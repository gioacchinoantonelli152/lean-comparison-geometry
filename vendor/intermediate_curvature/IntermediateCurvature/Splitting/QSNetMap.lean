module

public import IntermediateCurvature.Metric.ProductApprox
public import IntermediateCurvature.Metric.GromovMidpoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The net map of the QS assembly (pure metric part)

Let `X` be a metric space with
approximate segments, `u : X → ℝᵏ`, `T : ℝᵏ → X → X` (the flows `T_w`), a finite family of
selected net points `z̃ j`, fibre points `a j` with `T_{v j} (a j) = z̃ j`, and a finite set `D` of
directions. `IsQSNet` collects the deterministic outcome of the good selection:

* the net covers `B̄_{Rn}(q)` at scale `r`; the selected points lie in `B̄_{Rl}(q)`, `Rn ≤ Rl`,
  where `u` is `L`-Lipschitz, and `u q = 0`;
* `u(z̃ j) ≈ v j`, `u(a i) ≈ 0`, `u(T_w a i) ≈ w` (error `e`), the flow speed is `≤ L`;
* the **off-diagonal** cosine-law instances `(z̃ j, a i, w)` (`j ≠ i`, `w ∈ D`) and
  `(a i, a j, v j)` (`i ≠ j`) hold up to `e₂`.

`IsQSNet.exists_map` builds `f(x) = (v j, a j)` for a selected point `z̃ j` within `r` of `x`, into
`ℝᵏ × Y₀`, `Y₀ = {a j}` with the induced metric, and proves: `GHClose` at radius `R`, the first
component is `u` up to `ε`, and `Y₀` has `ε`-midpoints on `B̄_{Rg}(a₀)`, with
`ε = qsNetErr L e e₂ W r = 10 (e + (L + 1) r + √(2 e₂ + 8 W e))`.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace IntermediateCurvature


/-- `|A - B| ≤ √E` from `|A² - B²| ≤ E`, for `A, B ≥ 0`. -/
theorem abs_sub_le_sqrt_of_abs_sq_sub_le {A B E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : |A ^ 2 - B ^ 2| ≤ E) : |A - B| ≤ √E := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc (A - B) ^ 2 = |A - B| * |A - B| := by rw [sq, abs_mul_abs_self]
    _ ≤ |A - B| * (A + B) :=
        mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    _ = |A ^ 2 - B ^ 2| := by
        rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ A + B)]
    _ ≤ E := h

/-- The error of the net map: `10 (e + (L + 1) r + √(2 e₂ + 8 W e))`. -/
def qsNetErr (L e e₂ W r : ℝ) : ℝ := 10 * (e + (L + 1) * r + √(2 * e₂ + 8 * W * e))

variable {X : Type*} [MetricSpace X] {k : ℕ} {ι : Type*}

/-- The deterministic outcome of the good selection (see the module docstring). -/
structure IsQSNet (u : X → EuclideanSpace ℝ (Fin k)) (T : (EuclideanSpace ℝ (Fin k)) → X → X) (q : X) (zt a : ι → X) (v : ι → EuclideanSpace ℝ (Fin k))
    (D : Set (EuclideanSpace ℝ (Fin k))) (r L e e₂ W Rl Rn R : ℝ) : Prop where
  cover : ∀ x ∈ closedBall q Rn, ∃ j, dist x (zt j) ≤ r
  Rn_le : Rn ≤ Rl
  lip : ∀ x ∈ closedBall q Rl, ∀ y ∈ closedBall q Rl, ‖u x - u y‖ ≤ L * dist x y
  zt_mem : ∀ j, zt j ∈ closedBall q Rl
  u_q : u q = 0
  zv : ∀ j, ‖u (zt j) - v j‖ ≤ e
  ua : ∀ i, ‖u (a i)‖ ≤ e
  Ta : ∀ i, T (v i) (a i) = zt i
  vD : ∀ i, v i ∈ D
  Dnet : ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ ≤ R → ∃ w' ∈ D, ‖w - w'‖ ≤ r
  DW : ∀ w ∈ D, ‖w‖ ≤ W
  speed : ∀ i, ∀ w ∈ D, dist (T w (a i)) (a i) ≤ L * ‖w‖
  flowu : ∀ i, ∀ w ∈ D, ‖u (T w (a i)) - w‖ ≤ e
  cl1 : ∀ j i, j ≠ i → ∀ w ∈ D, |dist (zt j) (T w (a i)) ^ 2 - dist (zt j) (a i) ^ 2 -
    2 * ⟪w, u (a i) - u (zt j)⟫ - ‖w‖ ^ 2| ≤ e₂
  cl2 : ∀ i j, i ≠ j → |dist (a i) (zt j) ^ 2 - dist (a i) (a j) ^ 2 -
    2 * ⟪v j, u (a j) - u (a i)⟫ - ‖v j‖ ^ 2| ≤ e₂

namespace IsQSNet

variable {u : X → EuclideanSpace ℝ (Fin k)} {T : (EuclideanSpace ℝ (Fin k)) → X → X} {q : X} {zt a : ι → X} {v : ι → EuclideanSpace ℝ (Fin k)} {D : Set (EuclideanSpace ℝ (Fin k))}
  {r L e e₂ W Rl Rn R : ℝ}

/-- The fibre part of the two-instance Pythagoras: `d(a i, z̃ j)² ≈ d(a i, a j)² + |v j|²`. -/
theorem pyth_fibre (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) {i j : ι} (hij : i ≠ j) :
    |dist (a i) (zt j) ^ 2 - (dist (a i) (a j) ^ 2 + ‖v j‖ ^ 2)| ≤ e₂ + 4 * W * e := by
  have h2 := h.cl2 i j hij
  have hv := h.DW _ (h.vD j)
  have he : 0 ≤ e := (norm_nonneg _).trans (h.ua i)
  have b : |⟪v j, u (a j) - u (a i)⟫| ≤ W * (2 * e) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv ((norm_sub_le _ _).trans
      (by linarith [h.ua i, h.ua j])) (norm_nonneg _) ((norm_nonneg _).trans hv))
  rw [abs_le] at h2 b ⊢
  constructor <;> nlinarith

/-- **Two-instance Pythagoras** (plan §1.3): for `j ≠ i`, `w ∈ D`,
`d(z̃ j, T_w a i)² ≈ d(a i, a j)² + |v j - w|²` up to `2 e₂ + 8 W e`. -/
theorem pyth (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) {i j : ι} (hji : j ≠ i) {w : EuclideanSpace ℝ (Fin k)}
    (hw : w ∈ D) :
    |dist (zt j) (T w (a i)) ^ 2 - (dist (a i) (a j) ^ 2 + ‖v j - w‖ ^ 2)| ≤
      2 * e₂ + 8 * W * e := by
  have h1 := h.cl1 j i hji w hw
  have hf := h.pyth_fibre (Ne.symm hji)
  have hv := h.DW _ (h.vD j)
  have hw' := h.DW w hw
  have he : 0 ≤ e := (norm_nonneg _).trans (h.ua i)
  have hW : 0 ≤ W := (norm_nonneg _).trans hw'
  have e1 : ‖v j - w‖ ^ 2 = ‖v j‖ ^ 2 - 2 * ⟪v j, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real _ _
  have i1 : ⟪w, u (a i) - (u (zt j) - v j)⟫ = ⟪w, u (a i) - u (zt j)⟫ + ⟪v j, w⟫ := by
    rw [inner_sub_right, inner_sub_right, inner_sub_right, real_inner_comm w (v j)]; ring
  have b : |⟪w, u (a i) - (u (zt j) - v j)⟫| ≤ W * (2 * e) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hw' ((norm_sub_le _ _).trans
      (by linarith [h.ua i, h.zv j])) (norm_nonneg _) hW)
  rw [dist_comm (zt j) (a i)] at h1
  rw [abs_le] at h1 hf b ⊢
  constructor <;> nlinarith

/-- Unsquared Pythagoras. -/
theorem abs_dist_sub_le (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) {i j : ι} (hji : j ≠ i)
    {w : EuclideanSpace ℝ (Fin k)} (hw : w ∈ D) :
    |dist (zt j) (T w (a i)) - √(dist (a i) (a j) ^ 2 + ‖v j - w‖ ^ 2)| ≤
      √(2 * e₂ + 8 * W * e) := by
  have h0 := (abs_nonneg _).trans (h.pyth hji hw)
  refine abs_sub_le_sqrt_of_abs_sq_sub_le dist_nonneg (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity)]
  exact h.pyth hji hw

theorem abs_dist_fibre_sub_le (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) {i j : ι}
    (hij : i ≠ j) :
    |dist (a i) (zt j) - √(dist (a i) (a j) ^ 2 + ‖v j‖ ^ 2)| ≤ √(e₂ + 4 * W * e) := by
  have h0 := (abs_nonneg _).trans (h.pyth_fibre hij)
  refine abs_sub_le_sqrt_of_abs_sq_sub_le dist_nonneg (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity)]
  exact h.pyth_fibre hij

end IsQSNet

/-! ### The net map -/

section Map

variable [Fintype ι] (zt : ι → X) (a : ι → X) (v : ι → EuclideanSpace ℝ (Fin k))

open Classical in
/-- A selected net point within `r` of `x` (or `j₀` if there is none). -/
def qsIdx (r : ℝ) (j₀ : ι) (x : X) : ι :=
  if h : ∃ j, dist x (zt j) ≤ r then h.choose else j₀

theorem dist_qsIdx_le {r : ℝ} (j₀ : ι) {x : X} (h : ∃ j, dist x (zt j) ≤ r) :
    dist x (zt (qsIdx zt r j₀ x)) ≤ r := by
  classical
  rw [qsIdx, dite_eq_left h]; exact h.choose_spec

open Classical in
/-- The fibre `Y₀ = {a j}`. -/
def qsFibre : Finset X := Finset.univ.image a

omit [MetricSpace X] in
theorem mem_qsFibre (i : ι) : a i ∈ qsFibre a := by
  classical
  simp [qsFibre]

omit [MetricSpace X] in
theorem exists_eq_of_mem_qsFibre {y : X} (hy : y ∈ qsFibre a) : ∃ i, a i = y := by
  classical
  simpa [qsFibre] using hy

/-- The net map `x ↦ (v j, a j)`. -/
def qsMap (r : ℝ) (j₀ : ι) (x : X) : WithLp 2 ((EuclideanSpace ℝ (Fin k)) × qsFibre a) :=
  WithLp.toLp 2 (v (qsIdx zt r j₀ x), ⟨a (qsIdx zt r j₀ x), mem_qsFibre a _⟩)

variable {zt a v}

theorem dist_toLp_fibre (w w' : EuclideanSpace ℝ (Fin k)) {y y' : X} (hy : y ∈ qsFibre a) (hy' : y' ∈ qsFibre a) :
    dist (WithLp.toLp 2 (w, (⟨y, hy⟩ : qsFibre a)))
      (WithLp.toLp 2 (w', (⟨y', hy'⟩ : qsFibre a))) = √(dist y y' ^ 2 + ‖w - w'‖ ^ 2) := by
  rw [dist_withLp_two]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Subtype.dist_eq, dist_eq_norm]
  rw [add_comm]

end Map

end IntermediateCurvature
