module

public import RicciGeometry.GromovHausdorff.LimitUnique
public import IntermediateCurvature.Metric.GeodesicLength
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isometries of `ℓ²` products and universe transfer

Bookkeeping isometries for Theorem 16.2:
* `isometryEquivEuclideanOne : ℝ¹ ≃ᵢ ℝ` (`EuclideanSpace ℝ (Fin 1)`);
* `isometryEquivWithLpZero : X ≃ᵢ ℝ⁰ × X` (`ℓ²`), `x ↦ (0, x)`;
* `isometryEquivWithLpPUnit : ℝ ≃ᵢ ℝ × {⋆}` (`ℓ²`);
* `exists_isometryEquiv_univ` — a separable metric space is isometric to one in any universe
  (Kuratowski embedding into `ℓ^∞`);
* `exists_isometryEquiv_withLp_real` — if `X ≃ᵢ ℝ¹ × W`, then `X ≃ᵢ ℝ × Y` for a space `Y`
  isometric to `W` and living in the universe of `X` (`Y` is the fibre over `0`).
-/

@[expose] public section

open Set Metric

noncomputable section

universe u v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `ℝ¹ ≃ᵢ ℝ`, `v ↦ v 0`. -/
def isometryEquivEuclideanOne : (𝔼 1) ≃ᵢ ℝ where
  toFun v := v 0
  invFun t := EuclideanSpace.single 0 t
  left_inv v := by
    ext i
    fin_cases i
    simp
  right_inv t := by simp
  isometry_toFun := Isometry.of_dist_eq fun v w ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]

/-- `x ↦ (0, x)` from `X` to the `ℓ²` product `ℝ⁰ × X`. -/
def isometryEquivWithLpZero (X : Type u) [PseudoMetricSpace X] : X ≃ᵢ WithLp 2 ((𝔼 0) × X) where
  toFun x := WithLp.toLp 2 (0, x)
  invFun p := p.snd
  left_inv x := rfl
  right_inv p := by
    have h : p.fst = 0 := Subsingleton.elim _ _
    change WithLp.toLp 2 (0, p.snd) = p
    rw [← h]
    rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ dist_toLp_same_fst _ _ _

@[simp] theorem isometryEquivWithLpZero_apply {X : Type u} [PseudoMetricSpace X] (x : X) :
    isometryEquivWithLpZero X x = WithLp.toLp 2 (0, x) := rfl

/-- `t ↦ (t, ⋆)` from `ℝ` to the `ℓ²` product `ℝ × {⋆}`. -/
def isometryEquivWithLpPUnit : ℝ ≃ᵢ WithLp 2 (ℝ × PUnit.{u + 1}) where
  toFun t := WithLp.toLp 2 (t, PUnit.unit)
  invFun p := p.fst
  left_inv t := rfl
  right_inv p := rfl
  isometry_toFun := Isometry.of_dist_eq fun s t ↦ by
    rw [WithLp.prod_dist_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- A separable metric space is isometric to a metric space in any universe. -/
theorem exists_isometryEquiv_univ (X : Type v) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ (X' : Type u) (_ : MetricSpace X'), Nonempty (X ≃ᵢ X') := by
  obtain ⟨κ, hκ⟩ := KuratowskiEmbedding.exists_isometric_embedding X
  exact ⟨ULift.{u} (range κ), inferInstance,
    ⟨hκ.isometryEquivOnRange.trans isometryEquivULift⟩⟩

/-- **The splitting factor in the universe of `X`.** If `X ≃ᵢ ℝ¹ × W` (`ℓ²`), then there is a
metric space `Y` in the universe of `X`, isometric to `W`, with `X ≃ᵢ ℝ × Y` (`ℓ²`). -/
theorem exists_isometryEquiv_withLp_real {X : Type v} [MetricSpace X] {W : Type w}
    [MetricSpace W] (e : X ≃ᵢ WithLp 2 ((𝔼 1) × W)) :
    ∃ (Y : Type v) (_ : MetricSpace Y), Nonempty (W ≃ᵢ Y) ∧ Nonempty (X ≃ᵢ WithLp 2 (ℝ × Y)) := by
  set ι : W → X := fun z ↦ e.symm (WithLp.toLp 2 (0, z)) with hι
  have hιi : Isometry ι := Isometry.of_dist_eq fun z z' ↦ by
    simp only [hι, e.symm.dist_eq]
    exact dist_toLp_same_fst _ _ _
  let eW : W ≃ᵢ range ι := hιi.isometryEquivOnRange
  exact ⟨range ι, inferInstance, ⟨eW⟩,
    ⟨e.trans (IsometryEquiv.withLpProdCongr 2 isometryEquivEuclideanOne eW)⟩⟩

end RicciGeometry
