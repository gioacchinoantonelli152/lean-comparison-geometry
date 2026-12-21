module

public import RicciGeometry.GromovHausdorff.PointedBridge
public import ReifenbergCheegerColding.Frozen.GHEDist

/-!
# Converse of the GH approximation lemma

Unpointed counterpart of `pghEDist_le_of_glue`: an `ε`-approximation `f : X → Y` (distortion at
most `ε`, every point of `Y` within `ε` of `f(X)`) gives `d_GH(X, Y) ≤ (3/2) ε`.

* `ghEDist_le_of_isometry`: isometric embeddings into a common pseudometric space bound `ghEDist`
  by the Hausdorff distance of the images;
* `ghEDist_le_of_glue`: bound via Mathlib's approximate gluing `Metric.glueMetricApprox`;
* `ghEDist_le_of_approximation`: the converse, with the explicit constant `C = 3/2`.

Gigli–Violo, Theorem 4.14(2), states it with `C = 2`; here `ghEDist` is the repository's
(extended, no factor `1/2`) distance of `ReifenbergCheegerColding.ghEDist`.
-/

public section

open Set Metric
open scoped ENNReal NNReal

universe u v w

namespace RicciGeometry

open ReifenbergCheegerColding

/-- Isometric embeddings of `X` and `Y` into a common pseudometric space bound `ghEDist` by the
Hausdorff distance of the images. -/
theorem ghEDist_le_of_isometry {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X]
    [MetricSpace Y] [PseudoMetricSpace Z] {f : X → Z} {g : Y → Z} (hf : Isometry f)
    (hg : Isometry g) :
    ghEDist X Y ≤ Metric.hausdorffEDist (range f) (range g) := by
  let m : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
  have h : Isometry (Sum.elim f g) := PseudoMetricSpace.isometry_induced _
  let c : GHCoupling X Y :=
    ⟨m, Isometry.of_dist_eq fun a b => hf.dist_eq a b,
      Isometry.of_dist_eq fun a b => hg.dist_eq a b⟩
  have e1 : c.hausdorffEDist = Metric.hausdorffEDist (range f) (range g) := by
    simpa only [GHCoupling.hausdorffEDist, ← range_comp,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr] using
      (Metric.hausdorffEDist_image h
        (s := range (Sum.inl : X → X ⊕ Y))
        (t := range (Sum.inr : Y → X ⊕ Y))).symm
  exact (iInf_le (fun c : GHCoupling X Y => c.hausdorffEDist) c).trans_eq e1

/-- Bound on `ghEDist` from an approximate gluing (`Metric.glueMetricApprox`): `Φ p` and `Ψ p` are
put at distance `δ`; `η` controls the density of `Φ` and `Ψ`. -/
theorem ghEDist_le_of_glue {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X]
    [MetricSpace Y] [Nonempty Z] (Φ : Z → X) (Ψ : Z → Y) {δ η : ℝ} (hδ : 0 < δ)
    (H : ∀ p q, |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * δ)
    (hΦ : ∀ x, ∃ p, dist x (Φ p) ≤ η) (hΨ : ∀ y, ∃ p, dist y (Ψ p) ≤ η) :
    ghEDist X Y ≤ ENNReal.ofReal (η + δ) := by
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox Φ Ψ δ hδ H
  have hinl : Isometry (Sum.inl : X → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  have hinr : Isometry (Sum.inr : Y → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  have key : ∀ (x : X) (y : Y) (p : Z),
      dist (Sum.inl x : X ⊕ Y) (Sum.inr y) ≤ dist x (Φ p) + dist y (Ψ p) + δ := by
    intro x y p
    change (⨅ q, dist x (Φ q) + dist y (Ψ q)) + δ ≤ _
    have : (⨅ q, dist x (Φ q) + dist y (Ψ q)) ≤ dist x (Φ p) + dist y (Ψ p) :=
      ciInf_le ⟨0, forall_mem_range.2 fun _ => by positivity⟩ p
    linarith
  refine (ghEDist_le_of_isometry hinl hinr).trans ?_
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x, rfl⟩
    obtain ⟨p, hp⟩ := hΦ x
    refine ⟨Sum.inr (Ψ p), mem_range_self _, ?_⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have := key x (Ψ p) p
    rw [dist_self] at this
    linarith
  · rintro _ ⟨y, rfl⟩
    obtain ⟨p, hp⟩ := hΨ y
    refine ⟨Sum.inl (Φ p), mem_range_self _, ?_⟩
    rw [edist_comm, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have := key (Φ p) y p
    rw [dist_self] at this
    linarith

/-- **Converse of the GH approximation lemma.** If `f : X → Y` has distortion at most `ε`
(`|d(f x, f x') − d(x, x')| ≤ ε`) and `ε`-dense image (every `y ∈ Y` has `x` with `d(f x, y) ≤ ε`),
then `d_GH(X, Y) ≤ (3/2) ε` (unpointed, extended GH distance of `ghEDist`). -/
theorem ghEDist_le_of_approximation {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ x x' : X, |dist (f x) (f x') - dist x x'| ≤ ε)
    (hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ ε) :
    ghEDist X Y ≤ ENNReal.ofReal (3 / 2 * ε) := by
  -- first for an `ε' ≥ ε` with `ε' > 0`
  have key : ∀ ε' : ℝ, 0 < ε' → ε ≤ ε' → ghEDist X Y ≤ ENNReal.ofReal (3 / 2 * ε') := by
    intro ε' hε' hle
    by_cases hX : Nonempty X
    · have h := ghEDist_le_of_glue (Z := X) (id : X → X) f (δ := ε' / 2) (η := ε')
        (by positivity)
        (fun p q ↦ by
          have := hdist p q
          rw [abs_sub_comm] at this
          simp only [id_eq]
          linarith)
        (fun x ↦ ⟨x, by simpa using hε'.le⟩)
        (fun y ↦ by
          obtain ⟨x, hx⟩ := hdense y
          exact ⟨x, by rw [dist_comm]; linarith⟩)
      refine h.trans (le_of_eq ?_)
      congr 1
      ring
    · -- `X` empty forces `Y` empty
      have hY : IsEmpty Y := ⟨fun y ↦ by obtain ⟨x, -⟩ := hdense y; exact hX ⟨x⟩⟩
      have hX' : IsEmpty X := not_nonempty_iff.mp hX
      have hf : Isometry (fun _ : X ↦ (PUnit.unit : PUnit.{1})) :=
        Isometry.of_dist_eq fun x _ ↦ (IsEmpty.false x).elim
      have hg : Isometry (fun _ : Y ↦ (PUnit.unit : PUnit.{1})) :=
        Isometry.of_dist_eq fun y _ ↦ (IsEmpty.false y).elim
      have h := ghEDist_le_of_isometry hf hg
      rw [range_eq_empty, range_eq_empty, Metric.hausdorffEDist_self] at h
      exact h.trans zero_le
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine (key (ε + 2 / 3 * r) (by positivity) (by linarith)).trans ?_
  rw [show 3 / 2 * (ε + 2 / 3 * (r : ℝ)) = 3 / 2 * ε + r by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_coe_nnreal]

end RicciGeometry
