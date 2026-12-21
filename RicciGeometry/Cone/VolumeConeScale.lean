module

public import RicciGeometry.GromovHausdorff.Pointed
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Scaling of the pointed Gromov–Hausdorff distance

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100): if all distances of `X'` and `Y'` are `c` times those of
`X` and `Y` (along surjections), then `d_pGH((X', x'), (Y', y')) = c · d_pGH((X, x), (Y, y))`.

* `pghEDist_le_of_scale` — the inequality `≤` (scaled couplings);
* `pghEDist_eq_of_scale` — equality.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal

universe u u' v v'

namespace RicciGeometry

variable {X : Type u} {X' : Type u'} {Y : Type v} {Y' : Type v'} [MetricSpace X] [MetricSpace X']
  [MetricSpace Y] [MetricSpace Y']

/-- **Scaling bound** for `d_pGH`: if `d(a, b) = c d(φ a, φ b)` on `X'` and
`d(a, b) = c d(ψ a, ψ b)` on `Y'` with `φ`, `ψ` surjective, then
`d_pGH((X', x'), (Y', y')) ≤ c d_pGH((X, φ x'), (Y, ψ y'))`. -/
theorem pghEDist_le_of_scale {c : ℝ} (hc : 0 < c) (φ : X' → X) (hφ : Function.Surjective φ)
    (hφd : ∀ a b, dist a b = c * dist (φ a) (φ b)) (ψ : Y' → Y) (hψ : Function.Surjective ψ)
    (hψd : ∀ a b, dist a b = c * dist (ψ a) (ψ b)) (x' : X') (y' : Y') :
    pghEDist X' Y' x' y' ≤ ENNReal.ofReal c * pghEDist X Y (φ x') (ψ y') := by
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hcT : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold pghEDist
  rw [ENNReal.mul_iInf_of_ne hc0 hcT]
  refine le_iInf fun κ ↦ ?_
  let m : PseudoMetricSpace (X ⊕ Y) := κ.metric
  let F : X' ⊕ Y' → X ⊕ Y := Sum.map φ ψ
  let m' : PseudoMetricSpace (X' ⊕ Y') :=
    { dist := fun u v ↦ c * dist (F u) (F v)
      dist_self := fun u ↦ by simp
      dist_comm := fun u v ↦ by rw [dist_comm]
      dist_triangle := fun u v w ↦ by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc.le }
  have hed : ∀ u v : X' ⊕ Y', (letI := m'; edist u v) = ENNReal.ofReal c * edist (F u) (F v) := by
    intro u v
    rw [@edist_dist _ m', edist_dist, ← ENNReal.ofReal_mul hc.le]
    rfl
  have hinl : ∀ a b : X, dist (Sum.inl a : X ⊕ Y) (Sum.inl b) = dist a b :=
    fun a b ↦ κ.isometry_inl.dist_eq a b
  have hinr : ∀ a b : Y, dist (Sum.inr a : X ⊕ Y) (Sum.inr b) = dist a b :=
    fun a b ↦ κ.isometry_inr.dist_eq a b
  let κ' : ReifenbergCheegerColding.GHCoupling X' Y' :=
    { metric := m'
      isometry_inl := by
        let _ := m'
        refine Isometry.of_dist_eq fun a b ↦ ?_
        show c * dist (F (Sum.inl a)) (F (Sum.inl b)) = dist a b
        simp only [F, Sum.map_inl]
        rw [hinl, hφd]
      isometry_inr := by
        let _ := m'
        refine Isometry.of_dist_eq fun a b ↦ ?_
        show c * dist (F (Sum.inr a)) (F (Sum.inr b)) = dist a b
        simp only [F, Sum.map_inr]
        rw [hinr, hψd] }
  refine (iInf_le _ κ').trans ?_
  have hH : κ'.hausdorffEDist ≤ ENNReal.ofReal c * κ.hausdorffEDist := by
    unfold ReifenbergCheegerColding.GHCoupling.hausdorffEDist
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hlt : Metric.hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) <
        r / ENNReal.ofReal c := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hcT), mul_comm]
      exact hr
    have key : ∀ t : ℝ≥0∞, t < r / ENNReal.ofReal c → ENNReal.ofReal c * t ≤ r := by
      intro t ht
      calc ENNReal.ofReal c * t ≤ ENNReal.ofReal c * (r / ENNReal.ofReal c) :=
            by gcongr
        _ = r := ENNReal.mul_div_cancel hc0 hcT
    let _ := m'
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
        (mem_range_self (φ a)) hlt
      obtain ⟨b', rfl⟩ := hψ b
      refine ⟨Sum.inr b', mem_range_self _, ?_⟩
      rw [hed]
      exact key _ hb
    · rintro _ ⟨b, rfl⟩
      have hlt' : Metric.hausdorffEDist (range (Sum.inr : Y → X ⊕ Y)) (range Sum.inl) <
          r / ENNReal.ofReal c := by rwa [Metric.hausdorffEDist_comm]
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
        (mem_range_self (ψ b)) hlt'
      obtain ⟨a', rfl⟩ := hφ a
      refine ⟨Sum.inl a', mem_range_self _, ?_⟩
      rw [hed]
      exact key _ ha
  have hB : (letI := m'; edist (Sum.inl x' : X' ⊕ Y') (Sum.inr y')) =
      ENNReal.ofReal c * edist (Sum.inl (φ x') : X ⊕ Y) (Sum.inr (ψ y')) := hed _ _
  refine max_le (hH.trans (by gcongr; exact le_max_left _ _)) ?_
  show (letI := m'; edist (Sum.inl x' : X' ⊕ Y') (Sum.inr y')) ≤ _
  rw [hB]
  gcongr
  exact le_max_right _ _

/-- **Scaling of `d_pGH`**: under the hypotheses of `pghEDist_le_of_scale`,
`d_pGH((X', x'), (Y', y')) = c d_pGH((X, φ x'), (Y, ψ y'))`. -/
theorem pghEDist_eq_of_scale {c : ℝ} (hc : 0 < c) (φ : X' → X) (hφ : Function.Surjective φ)
    (hφd : ∀ a b, dist a b = c * dist (φ a) (φ b)) (ψ : Y' → Y) (hψ : Function.Surjective ψ)
    (hψd : ∀ a b, dist a b = c * dist (ψ a) (ψ b)) (x' : X') (y' : Y') :
    pghEDist X' Y' x' y' = ENNReal.ofReal c * pghEDist X Y (φ x') (ψ y') := by
  refine le_antisymm (pghEDist_le_of_scale hc φ hφ hφd ψ hψ hψd x' y') ?_
  have hφi : Function.Injective φ := fun a b h ↦ by
    have := hφd a b; rw [h, dist_self, mul_zero] at this; exact dist_eq_zero.1 this
  have hψi : Function.Injective ψ := fun a b h ↦ by
    have := hψd a b; rw [h, dist_self, mul_zero] at this; exact dist_eq_zero.1 this
  let φ' := Function.surjInv hφ
  let ψ' := Function.surjInv hψ
  have hφ' : ∀ a, φ (φ' a) = a := Function.surjInv_eq hφ
  have hψ' : ∀ a, ψ (ψ' a) = a := Function.surjInv_eq hψ
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have h := pghEDist_le_of_scale hc' φ' (fun a ↦ ⟨φ a, hφi (hφ' (φ a))⟩)
    (fun a b ↦ by rw [hφd (φ' a) (φ' b), hφ', hφ', ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) ψ' (fun a ↦ ⟨ψ a, hψi (hψ' (ψ a))⟩)
    (fun a b ↦ by rw [hψd (ψ' a) (ψ' b), hψ', hψ', ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) (φ x') (ψ y')
  have e1 : φ' (φ x') = x' := hφi (hφ' _)
  have e2 : ψ' (ψ y') = y' := hψi (hψ' _)
  rw [e1, e2] at h
  calc ENNReal.ofReal c * pghEDist X Y (φ x') (ψ y')
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * pghEDist X' Y' x' y') := by gcongr
    _ = pghEDist X' Y' x' y' := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
        one_mul]

end RicciGeometry
