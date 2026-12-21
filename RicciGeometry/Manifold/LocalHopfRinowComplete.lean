module

public import RicciGeometry.Manifold.LocalHopfRinowMetric
public import IntermediateCurvature.Metric.HopfRinow

/-!
# Local Hopf-Rinow-Cohn-Vossen: complete closed balls are compact

In a locally compact emetric
length space (`IntermediateCurvature.IsLengthSpace`), if the closed ball `B̄_r(p)` is complete
(`IsComplete`, with respect to the subspace uniformity), then it is compact. A Riemannian manifold
(no `[CompleteSpace M]`, no connectedness) is such a space.

* `isCompact_closedEBall_of_isComplete_of_isLengthSpace`: the metric statement;
* `isCompact_closedEBall_of_isComplete`: the Riemannian-manifold form.
-/

@[expose] public section

open Set Filter Topology Metric Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace RicciGeometry

section Aux

variable {X : Type*} [PseudoEMetricSpace X]

/-- A closed subset of a complete set is complete. -/
theorem isComplete_of_isClosed_of_subset {S T : Set X} (hS : IsClosed S) (hST : S ⊆ T)
    (hT : IsComplete T) : IsComplete S := by
  intro f hf hfS
  obtain ⟨x, -, hx⟩ := hT f hf (hfS.trans (principal_mono.2 hST))
  refine ⟨x, ?_, hx⟩
  rw [← hS.closure_eq, mem_closure_iff_clusterPt]
  have := hf.1
  exact NeBot.mono hf.1 (le_inf hx hfS)

end Aux

section Metric

variable {X : Type*} [EMetricSpace X]

/-- **Localized Hopf-Rinow-Cohn-Vossen (metric form).** In a locally compact emetric length space,
if the closed ball `B̄_r(p)` is complete, then it is compact. No completeness of `X` and no
connectedness.

Localizes IC `IsLengthSpace.isCompact_closedBall`
(`IntermediateCurvature/Metric/HopfRinow.lean:44`): the set `T` of radii `s ≤ r` with `B̄_s(p)`
compact is closed under suprema (the completeness of `B̄_R(p) ⊆ B̄_r(p)` replaces completeness of
`X`) and open in `(-∞, r]` (local compactness); the almost-midpoint input is
`exists_edist_eq_le_of_isLengthSpace`. -/
theorem isCompact_closedEBall_of_isComplete_of_isLengthSpace [LocallyCompactSpace X]
    (h : IsLengthSpace X) (p : X) {r : ℝ}
    (hc : IsComplete (closedEBall p (ENNReal.ofReal r))) :
    IsCompact (closedEBall p (ENNReal.ofReal r)) := by
  rcases lt_or_ge r 0 with hr | hr0
  · have : closedEBall p (ENNReal.ofReal r) = {p} := by
      ext y
      simp [ENNReal.ofReal_of_nonpos hr.le]
    rw [this]; exact isCompact_singleton
  set B : ℝ → Set X := fun s => closedEBall p (ENNReal.ofReal s) with hB
  have hBmono : ∀ {s s'}, s ≤ s' → B s ⊆ B s' := fun hss' =>
    closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal hss')
  have hBclosed : ∀ s, IsClosed (B s) := fun s => Metric.isClosed_closedEBall
  let T : Set ℝ := {s | s ≤ r ∧ IsCompact (B s)}
  have hmono : ∀ {s s'}, s ≤ s' → s' ∈ T → s ∈ T := fun hss' hs' =>
    ⟨hss'.trans hs'.1, IsCompact.of_isClosed_subset hs'.2 (hBclosed _) (hBmono hss')⟩
  -- some positive radius is compact
  obtain ⟨δ₀, hδ₀, hK₀⟩ := (isCompact_singleton (x := p)).exists_isCompact_cthickening
  have hB0 : B δ₀ ⊆ cthickening δ₀ {p} := fun z hz =>
    mem_cthickening_of_edist_le z p δ₀ {p} rfl (by simpa [B, edist_comm] using hz)
  have hδT : min δ₀ r ∈ T := by
    refine ⟨min_le_right _ _, ?_⟩
    exact IsCompact.of_isClosed_subset hK₀ (hBclosed _)
      ((hBmono (min_le_left _ _)).trans hB0)
  -- Step A: compactness passes to the supremum
  have stepA : ∀ R, 0 ≤ R → R ≤ r → (∀ s < R, s ∈ T) → R ∈ T := by
    intro R hR hRr hlt
    refine ⟨hRr, ?_⟩
    have hcR : IsComplete (B R) := isComplete_of_isClosed_of_subset (hBclosed R) (hBmono hRr) hc
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨?_, hcR⟩
    rw [EMetric.totallyBounded_iff]
    intro ε hε
    obtain ⟨e', he', heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    set e : ℝ := (e' : ℝ) with he
    have hepos : 0 < e := by
      have : (0 : ℝ≥0∞) < e' := he'
      exact_mod_cast this
    have heε' : ENNReal.ofReal e < ε := by
      rw [he, ENNReal.ofReal_coe_nnreal]; exact heε
    have hK : IsCompact (B (R - e / 2)) := (hlt _ (by linarith)).2
    obtain ⟨t, htf, ht⟩ := EMetric.totallyBounded_iff.1 hK.totallyBounded
      (ENNReal.ofReal (e / 4)) (ENNReal.ofReal_pos.2 (by positivity))
    refine ⟨insert p t, htf.insert p, fun z hz => ?_⟩
    have hzp : edist p z ≤ ENNReal.ofReal R := by rw [edist_comm]; exact hz
    simp only [mem_iUnion, mem_insert_iff, exists_prop]
    by_cases hz' : edist p z ≤ ENNReal.ofReal (R - e / 2)
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht (show z ∈ B (R - e / 2) by
        simpa [B, edist_comm] using hz'))
      refine ⟨y, Or.inr hy, ?_⟩
      have hle : ENNReal.ofReal (e / 4) ≤ ε :=
        (ENNReal.ofReal_le_ofReal (by linarith)).trans heε'.le
      exact Metric.eball_subset_eball hle hzy
    · push Not at hz'
      by_cases hRε : R - e / 2 < 0
      · refine ⟨p, Or.inl rfl, ?_⟩
        rw [Metric.mem_eball, edist_comm]
        calc edist p z ≤ ENNReal.ofReal R := hzp
          _ < ENNReal.ofReal e := (ENNReal.ofReal_lt_ofReal_iff hepos).2 (by linarith)
          _ < ε := heε'
      push Not at hRε
      obtain ⟨w, hpw, hwz⟩ := exists_edist_eq_le_of_isLengthSpace h
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzp) hRε hz'.le
        (ε := e / 4) (by positivity)
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (ht (show w ∈ B (R - e / 2) by
        simp [B, mem_closedEBall, edist_comm, hpw]))
      refine ⟨y, Or.inr hy, ?_⟩
      rw [Metric.mem_eball] at hwy ⊢
      have h1 : edist w z ≤ ENNReal.ofReal (3 * e / 4) := by
        refine hwz.trans ?_
        calc edist p z - ENNReal.ofReal (R - e / 2) + ENNReal.ofReal (e / 4)
            ≤ ENNReal.ofReal R - ENNReal.ofReal (R - e / 2) + ENNReal.ofReal (e / 4) := by
              gcongr
          _ = ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 4) := by
              rw [← ENNReal.ofReal_sub _ hRε]; ring_nf
          _ = ENNReal.ofReal (3 * e / 4) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      calc edist z y ≤ edist z w + edist w y := edist_triangle _ _ _
        _ < ENNReal.ofReal (3 * e / 4) + ENNReal.ofReal (e / 4) := by
            rw [edist_comm z w]
            exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1) h1 hwy
        _ = ENNReal.ofReal e := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
        _ < ε := heε'
  -- Step B: compactness propagates beyond a compact ball
  have stepB : ∀ R, 0 ≤ R → R ∈ T → R < r → ∃ δ > 0, R + δ ∈ T := by
    intro R hR hRT hRr
    obtain ⟨δ, hδ, hKδ⟩ := hRT.2.exists_isCompact_cthickening
    refine ⟨min (δ / 2) (r - R), lt_min (by positivity) (by linarith), ?_, ?_⟩
    · linarith [min_le_right (δ / 2) (r - R)]
    · refine IsCompact.of_isClosed_subset hKδ (hBclosed _) fun z hz => ?_
      have hzp : edist p z ≤ ENNReal.ofReal (R + min (δ / 2) (r - R)) := by
        rw [edist_comm]; exact hz
      by_cases hz' : edist p z ≤ ENNReal.ofReal R
      · exact self_subset_cthickening _ (by simpa [B, edist_comm] using hz')
      · push Not at hz'
        obtain ⟨w, hpw, hwz⟩ := exists_edist_eq_le_of_isLengthSpace h
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzp) hR hz'.le
          (ε := δ / 4) (by positivity)
        refine mem_cthickening_of_edist_le z w δ _
          (show w ∈ B R by simp [B, mem_closedEBall, edist_comm, hpw]) ?_
        rw [edist_comm]
        refine hwz.trans ?_
        have hm : min (δ / 2) (r - R) ≤ δ / 2 := min_le_left _ _
        calc edist p z - ENNReal.ofReal R + ENNReal.ofReal (δ / 4)
            ≤ ENNReal.ofReal (R + min (δ / 2) (r - R)) - ENNReal.ofReal R
                + ENNReal.ofReal (δ / 4) := by gcongr
          _ = ENNReal.ofReal (min (δ / 2) (r - R)) + ENNReal.ofReal (δ / 4) := by
              rw [← ENNReal.ofReal_sub _ hR]; ring_nf
          _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4) := by
              gcongr
          _ = ENNReal.ofReal (3 * δ / 4) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
          _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
  -- supremum argument
  have hbdd : BddAbove T := ⟨r, fun s hs => hs.1⟩
  have hne : T.Nonempty := ⟨_, hδT⟩
  set R := sSup T with hRdef
  have hR0 : 0 ≤ R := (le_min hδ₀.le hr0).trans (le_csSup hbdd hδT)
  have hRr : R ≤ r := csSup_le hne fun s hs => hs.1
  have hRT : R ∈ T := stepA R hR0 hRr fun s hs => by
    obtain ⟨s', hs'T, hss'⟩ := exists_lt_of_lt_csSup hne hs
    exact hmono hss'.le hs'T
  rcases hRr.lt_or_eq with hlt | heq
  · obtain ⟨δ, hδ, hRδ⟩ := stepB R hR0 hRT hlt
    have := le_csSup hbdd hRδ
    linarith
  · exact heq ▸ hRT.2

end Metric

section Riemannian

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]

/-- **Localized Hopf-Rinow-Cohn-Vossen for Riemannian manifolds.** If the closed ball
`B̄_r(p)` is complete, it is compact; no `[CompleteSpace M]` and no connectedness.

Localizes IC `IsLengthSpace.isCompact_closedBall`
(`IntermediateCurvature/Metric/HopfRinow.lean:44`) as used in
`isCompact_closedEBall` (`IntermediateCurvature/Metric/LengthSpaceRiemannian.lean:72`). The converse
(compact implies complete) is `IsCompact.isComplete`. -/
theorem isCompact_closedEBall_of_isComplete [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
    (p : M) {r : ℝ} (hc : IsComplete (closedEBall p (ENNReal.ofReal r))) :
    IsCompact (closedEBall p (ENNReal.ofReal r)) :=
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  isCompact_closedEBall_of_isComplete_of_isLengthSpace
    (isLengthSpace_of_isRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) p hc

end Riemannian

end RicciGeometry
