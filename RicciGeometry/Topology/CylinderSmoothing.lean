module

public import RicciGeometry.Topology.CylinderSmooth
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing a homotopy in one chart on the cylinder (CM-2)

* `exists_cyl_smoothing` -- for a continuous `Gt : ℝ × M → M` equal to `snd` for `t ≤ 0`, a closed
  set `K` inside the chart source at `q` and `δ > 0`, there is a smooth map `g : Cyl M → 𝔼 n` that is
  within `δ` of `chartAt q ∘ Gt` where `Gt ∈ K`, and equals `chartAt q ∘ snd` exactly for
  `t ≤ -1/4` over `K`.  The proof applies the convex partition-of-unity lemma
  `exists_contMDiffMap_forall_mem_convex_of_local` to a family of singletons, balls and `univ`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- **Smoothing in one chart on the cylinder (CM-2).**  A continuous homotopy `Gt : ℝ × M → M`
that is constant in time (equal to `snd`) for `t ≤ 0` can be approximated, where it lands in the
closed set `K` inside the chart source at `q`, to within `δ` in that chart by a smooth map `g` on
the cylinder `Cyl M`, with `g = chartAt q ∘ snd` exactly for `t ≤ -1/4` over `K`. -/
theorem exists_cyl_smoothing [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    (Gt : ℝ × M → M) (q : M) (K : Set M) (δ : ℝ) (hG : Continuous Gt)
    (hG0 : ∀ p : ℝ × M, p.1 ≤ 0 → Gt p = p.2) (hK : IsClosed K)
    (hKs : K ⊆ (chartAt (𝔼 n) q).source) (hδ : 0 < δ) :
    ∃ g : ℝ × M → 𝔼 n,
      ContMDiff 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 n) ∞ (fun p : Cyl M ↦ g p) ∧
      (∀ p, Gt p ∈ K → dist (g p) (chartAt (𝔼 n) q (Gt p)) < δ) ∧
      (∀ p : ℝ × M, p.1 ≤ -1 / 4 → p.2 ∈ K → g p = chartAt (𝔼 n) q p.2) := by
  classical
  set φ := chartAt (𝔼 n) q with hφ
  let t : Cyl M → Set (𝔼 n) := fun p ↦
    if Gt p ∈ K then (if p.1 ≤ -1 / 4 then {φ (Gt p)} else Metric.ball (φ (Gt p)) δ) else univ
  have ht : ∀ p, Convex ℝ (t p) := by
    intro p
    simp only [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_ball _ _
    · exact convex_univ
  have hGc : Continuous fun p : Cyl M ↦ Gt p := hG
  have hfst : Continuous fun p : Cyl M ↦ p.1 := continuous_fst
  have hsnd : Continuous fun p : Cyl M ↦ p.2 := continuous_snd
  have Hloc : ∀ x : Cyl M, ∃ U ∈ 𝓝 x, ∃ g : Cyl M → 𝔼 n,
      ContMDiffOn 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 n) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    by_cases hx : Gt x ∈ K
    · by_cases hx1 : x.1 < 0
      · -- before time `0`: `Gt = snd`
        have hx2 : x.2 ∈ φ.source := hKs (by rwa [← hG0 x hx1.le])
        refine ⟨{y : Cyl M | y.1 < 0 ∧ y.2 ∈ φ.source},
          (isOpen_lt hfst continuous_const |>.inter (φ.open_source.preimage hsnd)).mem_nhds
            ⟨hx1, hx2⟩, fun p ↦ φ p.2, (cyl_contMDiffOn_chart_snd q).mono fun y hy ↦ hy.2, ?_⟩
        rintro y ⟨hy1, hy2⟩
        have hy : Gt y = y.2 := hG0 y hy1.le
        simp only [t]
        split_ifs with h1 h2
        · simp [hy]
        · rw [hy]; exact Metric.mem_ball_self hδ
        · exact mem_univ _
      · -- after time `-1/4`: a constant
        have hx1' : -1 / 4 < x.1 := by linarith [not_lt.1 hx1]
        have hxs : Gt x ∈ φ.source := hKs hx
        have hcont : ContinuousOn (fun p : Cyl M ↦ φ (Gt p)) {p : Cyl M | Gt p ∈ φ.source} :=
          φ.continuousOn.comp hGc.continuousOn fun p hp ↦ hp
        have hopen : IsOpen ({y : Cyl M | -1 / 4 < y.1} ∩
            ({y : Cyl M | Gt y ∈ φ.source} ∩
              (fun p : Cyl M ↦ φ (Gt p)) ⁻¹' Metric.ball (φ (Gt x)) δ)) :=
          (isOpen_lt continuous_const hfst).inter
            (hcont.isOpen_inter_preimage (φ.open_source.preimage hGc) Metric.isOpen_ball)
        refine ⟨_, hopen.mem_nhds ⟨hx1', hxs, Metric.mem_ball_self hδ⟩,
          fun _ ↦ φ (Gt x), contMDiffOn_const, ?_⟩
        rintro y ⟨hy1, hy2, hy3⟩
        simp only [t]
        split_ifs with h1 h2
        · exact absurd h2 (not_le.2 hy1)
        · exact Metric.mem_ball'.2 hy3
        · exact mem_univ _
    · -- away from `K`: the constant `0`
      refine ⟨{y : Cyl M | Gt y ∈ Kᶜ}, (hK.isOpen_compl.preimage hGc).mem_nhds hx,
        fun _ ↦ 0, contMDiffOn_const, ?_⟩
      intro y hy
      have hy' : Gt y ∉ K := hy
      simp only [t, hy', ↓reduceIte]
      exact mem_univ _
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, 𝔼 (1 + n))) (n := (⊤ : ℕ∞)) (M := Cyl M) (t := t) ht Hloc
  refine ⟨fun p ↦ g p, g.contMDiff, ?_, ?_⟩
  · intro p hp
    have h := hg p
    simp only [t, hp, ↓reduceIte] at h
    split_ifs at h with h1
    · exact lt_of_eq_of_lt (dist_eq_zero.2 (mem_singleton_iff.1 h)) hδ
    · exact Metric.mem_ball.1 h
  · intro p hp1 hp2
    have h0 : Gt p = p.2 := hG0 p (by linarith)
    have h := hg p
    simp only [t, h0, hp2, hp1, ↓reduceIte] at h
    exact mem_singleton_iff.1 h

end RicciGeometry
