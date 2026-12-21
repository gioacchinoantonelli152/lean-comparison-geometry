module

public import RicciGeometry.Comparison.CutTimeContinuous
public import RicciGeometry.Comparison.BishopGromovAllK

/-!
# Metric extensions and the radial window of the cut locus (auxiliary)

Auxiliary file of `RicciGeometry.Comparison.CutWindowVolume` (Cheeger–Colding I, Lemma 2.16).

* `HasExtension p z η`: the point `z` can be extended away from `p` by `η`, in metric terms only:
  some `v` has `d(p, v) = d(p, z) + η` and `d(z, v) = η` (distances are extended distances);
* `noExtSet p a b η`: the points `z` with `a ≤ d(p, z) ≤ b` that cannot be extended by `η`;
* `hasExtension_iff_dist`, `mem_noExtSet_iff_dist`: the real-distance form in a metric space
  (`0 ≤ η`);
* `hasExtension_expMap_smul`: on a Riemannian manifold, the radial geodesic of a unit vector is
  minimizing up to the cut time, so `exp_p(t θ)` is extendable by `η` as soon as `t + η ≤ c(θ)`;
* `sn_mono_of_nonpos`: `sn κ` is monotone for `κ ≤ 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Defs

variable {α : Type*} [PseudoEMetricSpace α]

/-- **Metric extension.** `z` is extendable from `p` by `η` if some `v` satisfies
`d(p, v) = d(p, z) + η` and `d(z, v) = η` (extended distances). -/
def HasExtension (p z : α) (η : ℝ) : Prop :=
  ∃ v, edist p v = edist p z + ENNReal.ofReal η ∧ edist z v = ENNReal.ofReal η

/-- The points of the closed annulus `a ≤ d(p, ·) ≤ b` that are **not** extendable by `η`. -/
def noExtSet (p : α) (a b η : ℝ) : Set α :=
  {z | ENNReal.ofReal a ≤ edist p z ∧ edist p z ≤ ENNReal.ofReal b ∧ ¬ HasExtension p z η}

theorem mem_noExtSet {p z : α} {a b η : ℝ} :
    z ∈ noExtSet p a b η ↔
      ENNReal.ofReal a ≤ edist p z ∧ edist p z ≤ ENNReal.ofReal b ∧ ¬ HasExtension p z η :=
  Iff.rfl

end Defs

section Metric

variable {α : Type*} [MetricSpace α]

/-- In a metric space, extension in real-distance form (`0 ≤ η`). -/
theorem hasExtension_iff_dist {p z : α} {η : ℝ} (hη : 0 ≤ η) :
    HasExtension p z η ↔ ∃ v, dist p v = dist p z + η ∧ dist z v = η := by
  unfold HasExtension
  refine exists_congr fun v ↦ ?_
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg hη,
    ENNReal.ofReal_eq_ofReal_iff dist_nonneg (add_nonneg dist_nonneg hη),
    ENNReal.ofReal_eq_ofReal_iff dist_nonneg hη]

/-- In a metric space, the set `noExtSet` in real-distance form (`0 ≤ η`). -/
theorem mem_noExtSet_iff_dist {p z : α} {a b η : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η) :
    z ∈ noExtSet p a b η ↔
      a ≤ dist p z ∧ dist p z ≤ b ∧ ¬ ∃ v, dist p v = dist p z + η ∧ dist z v = η := by
  rw [mem_noExtSet, hasExtension_iff_dist hη, edist_dist,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg, ENNReal.ofReal_le_ofReal_iff hb]

end Metric

/-- `sn κ` is monotone for `κ ≤ 0` (its derivative `cs κ` is at least `1`). -/
theorem sn_mono_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : Monotone (sn κ) :=
  monotone_of_hasDerivAt_nonneg (f' := cs κ) (fun t ↦ hasDerivAt_sn κ t)
    (fun t ↦ zero_le_one.trans (one_le_cs hκ t))

section Manifold

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- Along a unit radial geodesic, `exp_p(t θ)` is at distance `t` from `p` as long as
`t ≤ c(θ)` (`0 ≤ t`). -/
theorem edist_expMap_smul_of_le_cutTime [CompleteSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t : ℝ} (ht : 0 ≤ t)
    (h : ENNReal.ofReal t ≤ cutTime p θ) :
    edist p (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1))) = ENNReal.ofReal t :=
  edist_expMap_smul_eq_of_mem_segDom hθ
    ((smul_mem_segDom_iff_ofReal_le_cutTime p θ ht).2 h) ⟨ht, le_rfl⟩

/-- **Extension along a minimizing radial geodesic.** If `θ` is a `g_p`-unit vector, `0 ≤ t`,
`0 ≤ η` and `t + η ≤ c(θ)`, then `exp_p(t θ)` is extendable from `p` by `η`
(by `exp_p((t + η) θ)`). -/
theorem hasExtension_expMap_smul [CompleteSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (h : ENNReal.ofReal (t + η) ≤ cutTime p θ) :
    HasExtension p (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1))) η := by
  have hT : ((t + η) • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p :=
    (smul_mem_segDom_iff_ofReal_le_cutTime p θ (add_nonneg ht hη)).2 h
  refine ⟨expMap (E := 𝔼 (m + 1)) p ((t + η) • θ : 𝔼 (m + 1)), ?_, ?_⟩
  · rw [edist_expMap_smul_eq_of_mem_segDom hθ hT ⟨add_nonneg ht hη, le_rfl⟩,
      edist_expMap_smul_eq_of_mem_segDom hθ hT ⟨ht, by linarith⟩, ENNReal.ofReal_add ht hη]
  · rw [edist_expMap_smul_of_mem_segDom hθ hT ⟨ht, by linarith⟩ ⟨add_nonneg ht hη, le_rfl⟩]
    congr 1
    rw [show t - (t + η) = -η by ring, abs_neg, abs_of_nonneg hη]

end Manifold

end RicciGeometry
