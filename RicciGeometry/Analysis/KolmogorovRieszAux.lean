module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Sequences

/-!
# Auxiliary lemmas for the Kolmogorov–Riesz theorem

* `exists_diag_subseq` : one reusable diagonal-subsequence helper. If a property `Q m f` of
  index maps is stable under passing to subsequences and every index map has a subsequence with
  `Q m`, then one strictly monotone `φ` satisfies `Q m` along its tails `k ↦ φ (k + m)` for all `m`.
* `exists_strictMono_uniformCauchy` : Arzelà–Ascoli for equibounded, equi-Lipschitz functions
  vanishing off a compact set: a subsequence that is uniformly Cauchy.
-/

@[expose] public section

noncomputable section

open Set Filter Function Metric
open scoped Topology BoundedContinuousFunction

namespace RicciGeometry

namespace KolmogorovRiesz

/-- **Diagonal subsequence helper.** Let `Q m f` be stable under subsequences (`hmono`) and let
every index map `ψ` has a strictly monotone `σ` with `Q m (ψ ∘ σ)` (`hstep`). Then there is a
single strictly monotone `φ` with `Q m (fun k ↦ φ (k + m))` for every `m`. -/
theorem exists_diag_subseq (Q : ℕ → (ℕ → ℕ) → Prop)
    (hmono : ∀ m f σ, Q m f → StrictMono σ → Q m (f ∘ σ))
    (hstep : ∀ m ψ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Q m (ψ ∘ σ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, Q m (fun k ↦ φ (k + m)) := by
  choose σ hσ hQ using hstep
  let Ψ : ℕ → ℕ → ℕ := fun k ↦ Nat.rec (σ 0 id) (fun k ψ ↦ ψ ∘ σ (k + 1) ψ) k
  have hΨ0 : Ψ 0 = σ 0 id := rfl
  have hΨs : ∀ k, Ψ (k + 1) = Ψ k ∘ σ (k + 1) (Ψ k) := fun k ↦ rfl
  have hΨm : ∀ k, StrictMono (Ψ k) := by
    intro k
    induction k with
    | zero => exact hσ 0 id
    | succ k ih => rw [hΨs]; exact ih.comp (hσ _ _)
  have hQΨ : ∀ m, Q m (Ψ m) := by
    intro m
    cases m with
    | zero => simpa [hΨ0] using hQ 0 id
    | succ k => rw [hΨs]; exact hQ (k + 1) (Ψ k)
  have htau : ∀ m k, ∃ τ : ℕ → ℕ, StrictMono τ ∧ Ψ (m + k) = Ψ m ∘ τ := by
    intro m k
    induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      obtain ⟨τ, hτ, he⟩ := ih
      refine ⟨τ ∘ σ (m + k + 1) (Ψ (m + k)), hτ.comp (hσ _ _), ?_⟩
      rw [← add_assoc, hΨs, he]
      rfl
  set φ : ℕ → ℕ := fun k ↦ Ψ k k with hφ
  have hφm : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 : k + 1 ≤ σ (k + 1) (Ψ k) (k + 1) := (hσ _ _).id_le _
    have h2 : Ψ (k + 1) (k + 1) = Ψ k (σ (k + 1) (Ψ k) (k + 1)) := by rw [hΨs]; rfl
    show Ψ k k < Ψ (k + 1) (k + 1)
    rw [h2]
    exact (hΨm k).lt_iff_lt.2 (lt_of_lt_of_le (Nat.lt_succ_self k) h1)
  refine ⟨φ, hφm, fun m ↦ ?_⟩
  have hg : ∀ k, ∃ g : ℕ, φ (k + m) = Ψ m g := by
    intro k
    obtain ⟨τ, -, he⟩ := htau m k
    refine ⟨τ (k + m), ?_⟩
    show Ψ (k + m) (k + m) = _
    rw [add_comm k m, he]
    rfl
  choose g hg using hg
  have hgm : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have : φ (k + m) < φ (k + 1 + m) := hφm (by omega)
    rw [hg, hg] at this
    exact (hΨm m).lt_iff_lt.1 this
  have : (fun k ↦ φ (k + m)) = Ψ m ∘ g := funext hg
  rw [this]
  exact hmono m _ _ (hQΨ m) hgm

/-- **Arzelà–Ascoli, subsequence form.** Functions `v k : X → ℝ` on a metric space that are
continuous, vanish off a compact `K`, are uniformly bounded by `B` and uniformly Lipschitz with
constant `L` have a uniformly Cauchy subsequence. -/
theorem exists_strictMono_uniformCauchy {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (v : ℕ → X → ℝ) (hcont : ∀ k, Continuous (v k))
    (hsupp : ∀ k x, x ∉ K → v k x = 0) {B L : ℝ} (hB : ∀ k x, |v k x| ≤ B)
    (hL : ∀ k x y, |v k x - v k y| ≤ L * dist x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ x,
      |v (φ k) x - v (φ l) x| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let F : ℕ → K →ᵇ ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ v k x, (hcont k).comp continuous_subtype_val⟩
  have hF : ∀ k x, F k x = v k x := fun k x ↦ rfl
  let A : Set (K →ᵇ ℝ) := range F
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A ?_ ?_
    · rintro f x ⟨k, rfl⟩
      exact abs_le.1 (hB k x)
    · refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r) ?_ _ ?_
      · have : Tendsto (fun r : ℝ ↦ L * r) (𝓝 0) (𝓝 (L * 0)) := tendsto_const_nhds.mul tendsto_id
        simpa using this
      · rintro x y ⟨_, ⟨k, rfl⟩⟩
        rw [Real.dist_eq, hF, hF]
        exact hL k x y
  obtain ⟨a, -, φ, hφ, hlim⟩ := hA.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  have := (Metric.tendsto_atTop.1 hlim) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun k hk l hl x ↦ ?_⟩
  by_cases hx : x ∈ K
  · have h1 := hN k hk
    have h2 := hN l hl
    have h3 : dist (F (φ k)) (F (φ l)) < ε := by
      calc dist (F (φ k)) (F (φ l)) ≤ dist (F (φ k)) a + dist a (F (φ l)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm a]; exact add_lt_add h1 h2
        _ = ε := by ring
    have h4 := BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := F (φ l)) ⟨x, hx⟩
    rw [Real.dist_eq, hF, hF] at h4
    exact h4.trans h3.le
  · rw [hsupp _ _ hx, hsupp _ _ hx]
    simpa using hε.le

end KolmogorovRiesz

end RicciGeometry
