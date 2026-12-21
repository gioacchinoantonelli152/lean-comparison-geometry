module

public import IntermediateCurvature.Metric.GHApprox
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Metrizable.Basic

/-!
# Pointed convergence and Gromov precompactness: first layer

* `PointedConverges z x` — pointed convergence `(Z_i, z_i) →* (X, x)`: there are `T_i → ∞`,
  `ε_i → 0` and, for large `i`, pointed `ε_i`-approximations `B̄_{T_i}(z_i) → B̄_{T_i}(x)`
  (`IsPointedApprox`, the strong convention of Definition 2.1).
* `PointedConverges.comp_strictMono` — subsequences converge to the same limit.
* `exists_subseq_tendsto_pi` — the diagonal Bolzano–Weierstrass step of the precompactness proof:
  countably many uniformly-in-`i` bounded real sequences converge along one common subsequence.
* `GromovPrecompactnessStatement` — the **exact statement** of Gromov's pointed precompactness of
  proper geodesic spaces with uniformly totally bounded balls, as a `Prop`-valued definition.
  It is **not assumed anywhere**.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v

namespace IntermediateCurvature

/-- **Def C.5.1** (pointed convergence, diagonal form): `(Z_i, z_i) →* (X, x)` iff there are radii
`T_i → ∞`, errors `ε_i → 0` and maps `f_i` which, for all large `i`, are pointed
`ε_i`-approximations `B̄_{T_i}(z_i) → B̄_{T_i}(x)`. -/
def PointedConverges {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)] (z : ∀ i, Z i)
    {X : Type v} [PseudoMetricSpace X] (x : X) : Prop :=
  ∃ (T ε : ℕ → ℝ) (f : ∀ i, Z i → X), Tendsto T atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, IsPointedApprox (f i) (z i) x (T i) (ε i)

/-- **Lemma C.5.2(b)**: a subsequence of a `→*`-convergent sequence converges to the same
limit. -/
theorem PointedConverges.comp_strictMono {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)]
    {z : ∀ i, Z i} {X : Type v} [PseudoMetricSpace X] {x : X} (h : PointedConverges z x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    PointedConverges (Z := fun j ↦ Z (φ j)) (fun j ↦ z (φ j)) x := by
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  exact ⟨fun j ↦ T (φ j), fun j ↦ ε (φ j), fun j ↦ f (φ j), hT.comp hφ.tendsto_atTop,
    hε.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually hf⟩

/-- **Diagonal Bolzano–Weierstrass**: if `d i s` is bounded by `B s` for every `i` (`s` ranging
over a countable type), then along a common subsequence every `d · s` converges. -/
theorem exists_subseq_tendsto_pi {S : Type*} [Countable S] (d : ℕ → S → ℝ) (B : S → ℝ)
    (hd : ∀ i s, |d i s| ≤ B s) :
    ∃ (φ : ℕ → ℕ) (L : S → ℝ), StrictMono φ ∧ ∀ s, Tendsto (fun j ↦ d (φ j) s) atTop (𝓝 (L s)) := by
  have hK : IsCompact (Set.pi univ fun s ↦ Icc (-B s) (B s)) :=
    isCompact_univ_pi fun s ↦ isCompact_Icc
  obtain ⟨L, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := d) fun i s _ ↦ abs_le.1 (hd i s)
  exact ⟨φ, L, hφ, fun s ↦ (continuous_apply s).continuousAt.tendsto.comp hlim⟩

/-- **E-GROMOV, exact statement** (pointed Gromov precompactness, blueprint `citation-repairs.md`
E-GROMOV): for pointed proper geodesic spaces `(Z_i, z_i)` (in a fixed universe `u`) such that
every ball `B̄_R(z_i)` (`R > 0`) is covered by at most `N(R, θ)` closed `θ`-balls (`θ > 0`), some
subsequence `→*`-converges (Def C.5.1) to a pointed proper geodesic space `(Y, y)` in universe `u`.

This is a `Prop`-valued **definition**, the target of the Gromov milestones; it is not an axiom
and is not used as a hypothesis of any unconditional result. -/
def GromovPrecompactnessStatement : Prop :=
  ∀ (Z : ℕ → Type u) [∀ i, MetricSpace (Z i)] (z : ∀ i, Z i) (N : ℝ → ℝ → ℕ),
    (∀ i, ProperSpace (Z i)) → (∀ i, IsGeodesicSpace (Z i)) →
    (∀ i (R θ : ℝ), 0 < R → 0 < θ → ∃ s : Finset (Z i), s.card ≤ N R θ ∧
      closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ) →
    ∃ (φ : ℕ → ℕ) (Y : Type u) (_ : MetricSpace Y) (y : Y), StrictMono φ ∧ ProperSpace Y ∧
      IsGeodesicSpace Y ∧ PointedConverges (Z := fun j ↦ Z (φ j)) (fun j ↦ z (φ j)) y

end IntermediateCurvature
