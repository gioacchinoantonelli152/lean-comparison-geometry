module

public import RicciGeometry.Comparison.Corollary1619Reach
public import RicciGeometry.Comparison.Corollary1619Scale

/-!
# Corollary 16.19 (uniform Reifenberg flatness at all scales)

Lecture notes, Corollary 16.19, p. 100: "Given `n ∈ ℕ` and `ε > 0`, there exists `δ = δ(ε, n)`
such that, if `Ric_{Mⁿ} ≥ −δ`, `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`, then
`d_pGH(B_r(x), B_r^{ℝⁿ}(0)) < ε r` for every `B_r(x) ⋐ B_{1/2}(p)`."

Readings: `M` complete Riemannian `n`-manifold with
Riemannian volume `μ` (as in Theorem 16.18; `μ` enters only through the proof), a single `δ` for
the Ricci and the GH bound; `d_pGH` is `pghEDist` of the open balls, pointed at the
centres (the unpointed `ghEDist` form is a corollary); `B_r(x) ⋐ B_{1/2}(p)` is
`closure (B_r(x)) ⊆ B_{1/2}(p)` with `r > 0`; relative error `ε r` at all scales.

Route: sub-ball lemma + the local volume lower bound at a fixed scale + Bishop–Gromov give
`Vol(B_ρ(x)) ≈ ω_n ρⁿ` for all small `ρ`; `theorem_16_18_gh_sixteenth` rescaled at
`(x, 16 r)` handles small `r`; the sub-ball lemma handles `r` bounded below, using the reach
lemma `d(p, x) + r ≤ 1/2 + 10 δ`.

* `corollary_16_19_core` — the statement for every `x`, `r` with `d(p, x) < 1/2` and
  `d(p, x) + r ≤ 1/2 + 10 δ`;
* **`corollary_16_19`** — Corollary 16.19 (pointed form);
* **`corollary_16_19_unpointed`** — the unpointed form;
* **`reifenberg_flat_of_almost_euclidean`** — the unit-scale flatness form:
  `ghEDist (B_r(z), B_r(0)) ≤ ε r` for `z ∈ B_{1/4}(p)`,
  `0 < r < 1/4`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Core of Corollary 16.19**: the conclusion for every `x` with `d(p, x) < 1/2` and every
`r > 0` with `d(p, x) + r ≤ 1/2 + 10 δ`. -/
theorem corollary_16_19_core (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 16 ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (x : M), edist p x ≠ ⊤ → (edist p x).toReal < 1 / 2 →
        ∀ (r : ℝ) (hr : 0 < r), (edist p x).toReal + r ≤ 1 / 2 + 10 * δ →
        pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) <
          ENNReal.ofReal (ε * r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1 / 32, by norm_num, by norm_num, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ μ _ _ p _ x _ _ r hr _
    rw [pghEDist_eball_dim_zero x hr]
    exact ENNReal.ofReal_pos.2 (mul_pos hε hr)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Λ₂, hΛ₂, η₂, hη₂, HA⟩ := exists_pghEDist_lt_of_volume_scaled.{u} (m + 1) hε
  obtain ⟨R₀, hR₀, s, hs, hs1, hsR, δ₀, hδ₀, ΛB, hΛB, HB⟩ := exists_volume_ratio_close.{u} m hη₂
  set δ : ℝ := min (min Λ₂ ΛB) (min (1 / 32) (min (s * δ₀ / 180) (ε * s / 11520))) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hΛ₂ hΛB) (lt_min (by norm_num) (lt_min (by positivity)
    (by positivity)))
  have hδΛ₂ : δ ≤ Λ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hδΛB : δ ≤ ΛB := (min_le_left _ _).trans (min_le_right _ _)
  have hδ32 : δ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ0 : δ ≤ s * δ₀ / 180 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε * s / 11520 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp x hx hxlt r hr hreach
  by_cases hrs : r ≤ s / 64
  · -- small scales: volume ratio at scale `16 r`, then T2′ rescaled
    have hsR0 : 0 < s * R₀ := mul_pos hs hR₀
    have hsub := pghEDist_subball_euclidean_le_of_manifold one_pos hδ hp hx hsR0
      (by linarith)
    have hz : pghEDist (EBall x (s * R₀)) (EBall (0 : 𝔼 (m + 1)) (s * R₀))
        (EBall.center x (mul_pos hs hR₀)) (EBall.center 0 (mul_pos hs hR₀)) <
        ENNReal.ofReal (s * δ₀) :=
      hsub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (by have := mul_pos hs hδ₀; linarith))
    have hvol := HB M μ hμ δ hδ.le hδΛB hRic x hz (16 * r) (by positivity) (by linarith)
    exact HA M μ hμ δ hδ.le hδΛ₂ hRic x r hr (by linarith) hvol
  · -- large scales: the sub-ball lemma
    push Not at hrs
    have hsub := pghEDist_subball_euclidean_le_of_manifold one_pos hδ hp hx hr (by linarith)
    refine hsub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    have : ε * s < 64 * (ε * r) := by nlinarith
    have := mul_pos hε hs
    have := mul_pos hε hr
    linarith

/-- **Corollary 16.19** (lecture notes, p. 100), pointed form. For every `n ∈ ℕ` and
`ε > 0` there is `δ > 0` such that for every complete Riemannian `n`-manifold `M` with Riemannian
volume `μ` and `Ric ≥ −δ`, and every `p ∈ M` with `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`:
for every `x ∈ M` and `r > 0` with `closure (B_r(x)) ⊆ B_{1/2}(p)`,
`d_pGH((B_r(x), x), (B_r^{ℝⁿ}(0), 0)) < ε r`. -/
theorem corollary_16_19 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (x : M) (r : ℝ) (hr : 0 < r),
          closure (eball x (ENNReal.ofReal r)) ⊆ eball p (ENNReal.ofReal (1 / 2)) →
          pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) <
            ENNReal.ofReal (ε * r) := by
  obtain ⟨δ, hδ, hδ16, H⟩ := corollary_16_19_core.{u} n hε
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp x r hr hsub
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pghEDist_eball_dim_zero x hr]
    exact ENNReal.ofReal_pos.2 (mul_pos hε hr)
  obtain ⟨hx, hxlt, hreach⟩ := edist_toReal_add_le_of_closure_subset hn hδ16 hp hr hsub
  exact H M μ hμ hRic p hp x hx hxlt r hr hreach

/-- **Corollary 16.19, unpointed form**: under the hypotheses of `corollary_16_19`,
`d_GH(B_r(x), B_r^{ℝⁿ}(0)) < ε r` (`ReifenbergCheegerColding.ghEDist` of the open balls). -/
theorem corollary_16_19_unpointed (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (x : M) (r : ℝ), 0 < r →
          closure (eball x (ENNReal.ofReal r)) ⊆ eball p (ENNReal.ofReal (1 / 2)) →
          ReifenbergCheegerColding.ghEDist (EBall x r) (EBall (0 : 𝔼 n) r) <
            ENNReal.ofReal (ε * r) := by
  obtain ⟨δ, hδ, H⟩ := corollary_16_19.{u} n hε
  refine ⟨δ, hδ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp x r hr hsub ↦ ?_⟩
  exact (ghEDist_le_pghEDist (EBall.center x hr) (EBall.center (0 : 𝔼 n) hr)).trans_lt
    (H M μ hμ hRic p hp x r hr hsub)

/-- **Reifenberg flatness of an almost Euclidean ball at unit scale** (derived from Corollary 16.19,
not printed): for every `n` and
`ε > 0` there is `δ > 0` such that for every complete Riemannian `n`-manifold `M` with Riemannian
volume `μ`, `Ric ≥ −δ`, and every `p` with `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`:
`d_GH(B_r(z), B_r^{ℝⁿ}(0)) ≤ ε r` for every `z ∈ B_{1/4}(p)` and `0 < r < 1/4`. -/
theorem reifenberg_flat_of_almost_euclidean (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ z : M, z ∈ eball p (ENNReal.ofReal (1 / 4)) → ∀ r : ℝ, 0 < r → r < 1 / 4 →
          ReifenbergCheegerColding.ghEDist (EBall z r) (EBall (0 : 𝔼 n) r) ≤
            ENNReal.ofReal (ε * r) := by
  obtain ⟨δ, hδ, H⟩ := corollary_16_19_unpointed.{u} n hε
  refine ⟨δ, hδ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp z hz r hr hr4 ↦ ?_⟩
  refine (H M μ hμ hRic p hp z r hr ?_).le
  -- the easy direction: `closure (B_r(z)) ⊆ B̄_r(z) ⊆ B_{1/2}(p)`
  refine (closure_minimal eball_subset_closedEBall isClosed_closedEBall).trans fun y hy ↦ ?_
  rw [mem_closedEBall] at hy
  rw [mem_eball'] at hz ⊢
  have hne : edist p z ≠ ⊤ := ne_top_of_lt hz
  have ha := (ENNReal.lt_ofReal_iff_toReal_lt hne).1 hz
  rw [edist_comm] at hy
  calc edist p y ≤ edist p z + edist z y := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (edist p z).toReal + ENNReal.ofReal r :=
        add_le_add (ENNReal.ofReal_toReal hne).ge hy
    _ = ENNReal.ofReal ((edist p z).toReal + r) :=
        (ENNReal.ofReal_add ENNReal.toReal_nonneg hr.le).symm
    _ < ENNReal.ofReal (1 / 2) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

end RicciGeometry
