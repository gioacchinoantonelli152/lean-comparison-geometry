module

public import RicciGeometry.Topology.DegreeParity
public import RicciGeometry.Topology.DegreeFiber
public import RicciGeometry.Topology.SardManifold

/-!
# Mod-2 degree along a ball and the covering lemma

* `ncard_fiber_modEq_two_of_mem_ball` — if `u(frontier U)` misses the ball `B_ρ(y₀)`, two regular
  values in the ball have fibres of the same parity. Proof: perturb the segment `[a, b]` by a small
  `z` which is a regular value of `(t, x) ↦ u x - (a + t • (b - a))` (Sard on `ℝ × M`) and also
  keeps the end values within the local-constancy radii; the level set is a compact arc-manifold
  whose boundary consists of the two end fibres, hence has even cardinality.
* **`coveringLemmaInput`** — the covering lemma `CoveringLemmaInput`, proved.
-/

@[expose] public section

noncomputable section

universe w

namespace RicciGeometry

open Set Filter Function MeasureTheory Metric
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem ncard_fiber_modEq_two_of_mem_ball {U : Set M} {u : M → 𝔼 n} {y₀ a b : 𝔼 n} {ρ : ℝ}
    (hU : IsOpen U) (hc : IsCompact (closure U)) (hcont : ContinuousOn u (closure U))
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U)
    (hfr : Disjoint (u '' frontier U) (ball y₀ ρ)) (ha : a ∈ ball y₀ ρ) (hb : b ∈ ball y₀ ρ)
    (hra : IsRegularValueOn U u a) (hrb : IsRegularValueOn U u b) :
    Nat.ModEq 2 {x | x ∈ U ∧ u x = a}.ncard {x | x ∈ U ∧ u x = b}.ncard := by
  have hnotfr : ∀ w ∈ ball y₀ ρ, w ∉ u '' frontier U := fun w hw h =>
    Set.disjoint_left.1 hfr h hw
  obtain ⟨-, εa, hεa, hA⟩ := finite_fiber_and_eventually_ncard_eq hU hc hcont hu (hnotfr a ha) hra
  obtain ⟨-, εb, hεb, hB⟩ := finite_fiber_and_eventually_ncard_eq hU hc hcont hu (hnotfr b hb) hrb
  set v := b - a
  set r := ρ - max (dist a y₀) (dist b y₀)
  have hr : 0 < r := sub_pos.2 (max_lt ha hb)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : 𝔼 n, ‖w‖ < r → a + t • v + w ∈ ball y₀ ρ := by
    intro t ht w hw
    rw [mem_ball, dist_eq_norm]
    have hid : a + t • v + w - y₀ = (1 - t) • (a - y₀) + t • (b - y₀) + w := by
      simp only [v, sub_smul, smul_sub, one_smul]
      abel
    rw [hid]
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hna : ‖a - y₀‖ ≤ max (dist a y₀) (dist b y₀) := by
      rw [← dist_eq_norm]; exact le_max_left _ _
    have hnb : ‖b - y₀‖ ≤ max (dist a y₀) (dist b y₀) := by
      rw [← dist_eq_norm]; exact le_max_right _ _
    calc ‖(1 - t) • (a - y₀) + t • (b - y₀) + w‖
        ≤ ‖(1 - t) • (a - y₀)‖ + ‖t • (b - y₀)‖ + ‖w‖ := norm_add₃_le
      _ = (1 - t) * ‖a - y₀‖ + t * ‖b - y₀‖ + ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
      _ < (1 - t) * max (dist a y₀) (dist b y₀) + t * max (dist a y₀) (dist b y₀) + r := by
          have := mul_le_mul_of_nonneg_left hna h1t
          have := mul_le_mul_of_nonneg_left hnb ht.1
          linarith
      _ = ρ := by simp only [r]; ring
  -- a small regular value `z` of `F(t, x) = u x - (a + t • v)`
  set S := (fun p : ℝ × M => u p.2 - (a + p.1 • v)) ''
    {p | p.2 ∈ U ∧ ¬ Surjective (fun q : ℝ × 𝔼 n =>
      mderivE u p.2 q.2 - q.1 • v)}
  have hS : volume S = 0 := volume_image_critical_sub_eq_zero hU hc hu a v
  set δ := min r (min εa εb)
  have hδ : 0 < δ := lt_min hr (lt_min hεa hεb)
  obtain ⟨z, hzδ, hzS⟩ : ∃ z ∈ ball (0 : 𝔼 n) δ, z ∉ S := by
    by_contra h
    push Not at h
    have := measure_mono_null h hS
    exact (measure_ball_pos volume (0 : 𝔼 n) hδ).ne' this
  have hz : ‖z‖ < δ := by simpa using hzδ
  have hzr : ‖z‖ < r := lt_of_lt_of_le hz (min_le_left _ _)
  have hza : ‖z‖ < εa := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
  have hzb : ‖z‖ < εb := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
  -- the level set
  set L := levelSet u U a v z
  have hLeq : L = (Icc (0 : ℝ) 1 ×ˢ closure U) ∩
      (fun p : ℝ × M => u p.2 - (a + p.1 • v)) ⁻¹' {z} := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨ht, hx, he⟩
      exact ⟨⟨ht, subset_closure hx⟩, he⟩
    · rintro ⟨⟨ht, hx⟩, he⟩
      refine ⟨ht, ?_, he⟩
      by_contra hxU
      have hxfr : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩
      have hux : u x = a + t • v + z := by
        have : u x - (a + t • v) = z := he
        rw [← this]; abel
      exact hnotfr _ (hux ▸ hseg t ht z hzr) ⟨x, hxfr, rfl⟩
  have hcpt : IsCompact L := by
    rw [hLeq]
    have hcont' : ContinuousOn (fun p : ℝ × M => u p.2 - (a + p.1 • v))
        (Icc (0 : ℝ) 1 ×ˢ closure U) :=
      (hcont.comp continuous_snd.continuousOn
        fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closure U) => hp.2).sub
        (continuous_const.add (continuous_fst.smul continuous_const)).continuousOn
    exact (isCompact_Icc.prod hc).of_isClosed_subset
      (hcont'.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_closure)
        isClosed_singleton) inter_subset_left
  have hreg : ∀ p ∈ L, Surjective (fun q : ℝ × 𝔼 n =>
      mderivE u p.2 q.2 - q.1 • v) := by
    intro p hp
    by_contra hns
    exact hzS ⟨p, ⟨hp.2.1, hns⟩, hp.2.2⟩
  have hdistA : dist (a + z) a < εa := by simpa [dist_eq_norm] using hza
  have hdistB : dist (b + z) b < εb := by simpa [dist_eq_norm] using hzb
  have hbv : a + v + z = b + z := by simp [v]
  have hend : ∀ p ∈ L, (p.1 = 0 ∨ p.1 = 1) →
      Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u p.2) := by
    intro p hp hend
    have he : u p.2 = a + p.1 • v + z := by
      have : u p.2 - (a + p.1 • v) = z := hp.2.2
      rw [← this]; abel
    rcases hend with h | h
    · rw [h, zero_smul, add_zero] at he
      exact (hA (a + z) hdistA).1 p.2 hp.2.1 he
    · rw [h, one_smul, hbv] at he
      exact (hB (b + z) hdistB).1 p.2 hp.2.1 he
  have heven := even_ncard_ends_of_regular hU hu hcpt hreg hend
  rw [hbv, (hA (a + z) hdistA).2, (hB (b + z) hdistB).2] at heven
  obtain ⟨k, hk⟩ := heven
  unfold Nat.ModEq
  omega

/-- **The covering lemma** (`CoveringLemmaInput`, the theorem-shaped input), proved:
if `u(frontier U)` misses the ball `B_ρ(y₀)` and some regular value in the ball has an odd number
of preimages in `U`, then `B_ρ(y₀) ⊆ u(U)`. -/
theorem coveringLemmaInput : CoveringLemmaInput.{w} := by
  intro n M _ _ _ _ U u y₀ y ρ hU hc hcont hu hfr hy hr hodd y' hy'
  by_contra hno
  have hr' : IsRegularValueOn U u y' := fun x hx hxy => absurd ⟨x, hx, hxy⟩ hno
  have h := ncard_fiber_modEq_two_of_mem_ball hU hc hcont hu hfr hy hy' hr hr'
  have h0 : {x | x ∈ U ∧ u x = y'}.ncard = 0 := by
    have : {x | x ∈ U ∧ u x = y'} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hx hxy => hno ⟨x, hx, hxy⟩
    rw [this, ncard_empty]
  rw [h0] at h
  have hcard : Nat.card (fiberOn U u y) = {x | x ∈ U ∧ u x = y}.ncard := by
    unfold fiberOn
    exact Nat.card_coe_set_eq {x | x ∈ U ∧ u x = y}
  rw [hcard] at hodd
  obtain ⟨k, hk⟩ := hodd
  unfold Nat.ModEq at h
  omega

end RicciGeometry
