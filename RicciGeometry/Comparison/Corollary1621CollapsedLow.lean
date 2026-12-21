module

public import RicciGeometry.Comparison.Corollary1621CollapsedLowAux
public import RicciGeometry.Comparison.BishopGromovDimOne
public import RicciGeometry.Comparison.RigidityDimOneCut

/-!
# Corollary 16.21(b), `n = 1`: a collapsed limit of `1`-manifolds is a point

Route chosen: the polar formula for the volume
of balls in a complete connected `1`-manifold (`measure_eball_eq_dim_one`, truncated cut times,
as in `StratificationLowDim`), not `Splitting/RicciLimitLowDim.lean`.

* `ofReal_dist_le_measure_eball_one_of_connected`, `ofReal_dist_le_measure_eball_one`:
  for `0 < d(p, q) ≤ 1/2` one has `d(p, q) ≤ Vol(B_1(p))` (the ball `B_{d/2}(q)` has positive
  volume and is disjoint from `B_{d/2}(p)`, inside `B_{3d/2}(p)`; if `Vol(B_1(p)) < d` the cut time
  is `< d/2`, so `Vol(B_{3d/2}(p)) = Vol(B_{d/2}(p))`, a contradiction);
* `dimH_univ_le_zero_of_isCollapsedRicciLimit_one`: `X` has no point at distance `s ∈ (0, 1/4]`
  from the base point (the volumes would be `≥ 5s/8`), hence, `X` being geodesic, `X = {x}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanCCL (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section One

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Dimension one, connected**: `d(p, q) ≤ Vol(B_1(p))` for `0 < d(p, q) ≤ 1/2`. -/
theorem ofReal_dist_le_measure_eball_one_of_connected [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume 1 M μ) (p q : M) (hd0 : 0 < (edist p q).toReal)
    (hd : (edist p q).toReal ≤ 1 / 2) :
    ENNReal.ofReal (edist p q).toReal ≤ μ (eball p (ENNReal.ofReal 1)) := by
  set d : ℝ := (edist p q).toReal with hdd
  have hfin : edist p q ≠ ⊤ := edist_ne_top_of_connectedSpace p q
  have hedq : edist p q = ENNReal.ofReal d := (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  obtain ⟨θ₀, hθ₀⟩ := (NormedSpace.sphere_nonempty (E := 𝔼 1) (x := 0) (r := 1)).2 zero_le_one
  have hdim : Module.finrank ℝ (𝔼 (0 + 1)) = 1 := by simp
  have hconst : ∀ (θ : sphere (0 : 𝔼 1) 1) (t : ℝ),
      truncCutTime p (L θ) t = truncCutTime p (L θ₀) t := fun θ t ↦ by
    unfold truncCutTime
    rw [cutTime_eq_of_norm_eq_one_dimOne (m := 0) hdim p L (θ := θ₀) (θ' := θ)
      (by simpa using hθ₀) (by simp)]
  have hnn : ∀ t : ℝ, 0 ≤ truncCutTime p (L θ₀) t := fun t ↦ ENNReal.toReal_nonneg
  have key : ∀ t : ℝ, μ (eball p (ENNReal.ofReal t)) =
      ENNReal.ofReal (2 * truncCutTime p (L θ₀) t) := fun t ↦ by
    rw [measure_eball_eq_dim_one hμ hL]
    simp only [hconst _ t]
    rw [lintegral_const, toSphere_univ_eq, sphereArea_one,
      ← ENNReal.ofReal_mul (hnn t), mul_comm]
  by_contra hlt
  push_neg at hlt
  rw [key 1, ENNReal.ofReal_lt_ofReal_iff hd0] at hlt
  set c := truncCutTime p (L θ₀) 1 with hc
  have hmin : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → truncCutTime p (L θ₀) r = min c r := fun hr hr1 ↦
    truncCutTime_eq_min_dim_one p (L θ₀) hr hr1
  have hA : μ (eball p (ENNReal.ofReal (d / 2))) = ENNReal.ofReal (2 * c) := by
    rw [key, hmin (by positivity) (by linarith), min_eq_left (by linarith)]
  have hB : μ (eball p (ENNReal.ofReal (3 * d / 2))) = ENNReal.ofReal (2 * c) := by
    rw [key, hmin (by positivity) (by linarith), min_eq_left (by linarith)]
  have hdisj : Disjoint (eball p (ENNReal.ofReal (d / 2))) (eball q (ENNReal.ofReal (d / 2))) := by
    refine Set.disjoint_left.2 fun z hz1 hz2 ↦ ?_
    rw [mem_eball'] at hz1 hz2
    have h1 : edist p q ≤ edist p z + edist q z := by
      calc edist p q ≤ edist p z + edist z q := edist_triangle _ _ _
        _ = edist p z + edist q z := by rw [edist_comm z q]
    have h2 : edist p z + edist q z < ENNReal.ofReal (d / 2) + ENNReal.ofReal (d / 2) :=
      ENNReal.add_lt_add hz1 hz2
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← hedq] at h2
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  have hsub : eball q (ENNReal.ofReal (d / 2)) ⊆ eball p (ENNReal.ofReal (3 * d / 2)) := by
    intro z hz
    rw [mem_eball'] at hz ⊢
    calc edist p z ≤ edist p q + edist q z := edist_triangle _ _ _
      _ < ENNReal.ofReal d + ENNReal.ofReal (d / 2) := by
          rw [hedq]; exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hz
      _ = ENNReal.ofReal (3 * d / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hsub2 : eball p (ENNReal.ofReal (d / 2)) ∪ eball q (ENNReal.ofReal (d / 2)) ⊆
      eball p (ENNReal.ofReal (3 * d / 2)) :=
    union_subset (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))) hsub
  have hle := measure_mono (μ := μ) hsub2
  rw [measure_union hdisj isOpen_eball.measurableSet, hA, hB] at hle
  have hne : ENNReal.ofReal (2 * c) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h0 : μ (eball q (ENNReal.ofReal (d / 2))) ≤ 0 :=
    ENNReal.le_of_add_le_add_left hne (by simpa using hle)
  exact absurd (nonpos_iff_eq_zero.1 h0) (measure_eball_pos hμ q (by positivity)).ne'

/-- **Dimension one**: `d(p, q) ≤ Vol(B_1(p))` for `q` at finite distance with
`0 < d(p, q) ≤ 1/2` (`M` not necessarily connected). -/
theorem ofReal_dist_le_measure_eball_one {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ)
    (p q : M) (hfin : edist p q ≠ ⊤) (hd0 : 0 < (edist p q).toReal)
    (hd : (edist p q).toReal ≤ 1 / 2) :
    ENNReal.ofReal (edist p q).toReal ≤ μ (eball p (ENNReal.ofReal 1)) := by
  have hq : q ∈ componentOpens (𝔼 1) p := mem_connectedComponent_of_edist_ne_top
    (I := 𝓘(ℝ, 𝔼 1)) hfin
  have h := ofReal_dist_le_measure_eball_one_of_connected
    (M := componentOpens (𝔼 1) p) (isRiemannianVolume_comap (componentOpens (𝔼 1) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ ⟨q, hq⟩ hd0 hd
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 1)] at h

end One

section Limit

variable {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- **Corollary 16.21(b) for `n = 1`**: a collapsed Ricci limit of `1`-manifolds is a point, so
`dim_H X = 0`. -/
theorem dimH_univ_le_zero_of_isCollapsedRicciLimit_one
    (h : IsCollapsedRicciLimit.{u, w} 1 X x) : dimH (univ : Set X) ≤ 0 := by
  have hgeo : IsGeodesicSpace X := h.toIsRicciLimit.isGeodesicSpace
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  have nopt : ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ x' : X, dist x x' ≠ s := by
    intro s hs hs4 x' hx'
    obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hcl⟩ := hconv
    obtain ⟨i₀, hi₀⟩ := hcl (s / 8) (by positivity) 1 one_pos
    have hev : ∀ᶠ i in atTop,
        (notesVolume 1 (M i) (eball (p i) (ENNReal.ofReal 1))).toReal < 5 * s / 8 :=
      hv.eventually (gt_mem_nhds (by positivity))
    obtain ⟨i, hi, hlt⟩ := ((eventually_ge_atTop i₀).and hev).exists
    obtain ⟨h1, -, h3⟩ := hi₀ i hi
    have hmem : Ψ x' ∈ Ψ '' closedBall x 1 :=
      ⟨x', mem_closedBall.2 (by rw [dist_comm, hx']; linarith), rfl⟩
    have hz := h3 hmem
    obtain ⟨_, ⟨a, -, rfl⟩, hza⟩ := mem_thickening_iff.1
      (cthickening_subset_thickening' (by positivity) (by linarith : s / 8 < 2 * (s / 8)) _ hz)
    set b := PointedComponent.base 1 (p i) with hb
    have hΨx : dist (Ψ x) (Ψ x') = s := by rw [hΨ.dist_eq, hx']
    have hd : dist b a = dist (Ψi i b) (Ψi i a) := ((hΨi i).dist_eq b a).symm
    have t := dist_triangle4 (Ψ x) (Ψi i b) (Ψi i a) (Ψ x')
    have t' := dist_triangle4 (Ψi i b) (Ψ x) (Ψ x') (Ψi i a)
    have c1 := dist_comm (Ψ x) (Ψi i b)
    have c2 := dist_comm (Ψi i a) (Ψ x')
    have hlow : 5 * s / 8 ≤ dist b a := by
      rw [hd]; linarith
    have hup : dist b a ≤ 1 / 2 := by
      rw [hd]; linarith
    have hdpc : dist b a = (edist (p i) (pcVal a)).toReal := by
      rw [dist_pc, hb, pcVal_base]
    have hfin : edist (p i) (pcVal a) ≠ ⊤ := by
      have := edist_pc_ne_top b a
      rwa [hb, pcVal_base] at this
    have hA := ofReal_dist_le_measure_eball_one
      (isRiemannianVolume_notesVolume (n := 1) (M := M i)) (p i) (pcVal a) hfin
      (by rw [← hdpc]; linarith) (by rw [← hdpc]; exact hup)
    rw [← hdpc] at hA
    have hB := ENNReal.toReal_mono (measure_eball_ne_top_all
      (isRiemannianVolume_notesVolume (n := 1) (M := M i)) (p i) 1) hA
    rw [ENNReal.toReal_ofReal dist_nonneg] at hB
    linarith
  have hsub : (univ : Set X).Subsingleton := by
    have hx : ∀ y : X, y = x := by
      intro y
      by_contra hy
      have hr : 0 < dist x y := dist_pos.2 (Ne.symm hy)
      obtain ⟨γ, hγ0, -, hγ⟩ := hgeo x y
      set s := min (dist x y) (1 / 4) with hs
      have hs0 : 0 < s := lt_min hr (by norm_num)
      have hsr : s ≤ dist x y := min_le_left _ _
      have := hγ 0 ⟨le_rfl, hr.le⟩ s ⟨hs0.le, hsr⟩
      rw [hγ0] at this
      refine nopt s hs0 (min_le_right _ _) (γ s) ?_
      rw [this, zero_sub, abs_neg, abs_of_pos hs0]
    exact fun a _ b _ ↦ (hx a).trans (hx b).symm
  exact (dimH_subsingleton hsub).le

end Limit

end RicciGeometry
