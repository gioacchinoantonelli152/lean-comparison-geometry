module

public import RicciGeometry.Comparison.QuantStratumDim
public import RicciGeometry.GromovHausdorff.PointedConverse
public import RicciGeometry.GromovHausdorff.FlatLimit
public import RicciGeometry.Cone.ConeFlat

/-!
# Almost flat balls give flat tangent cones

* `exists_map_of_pghEDist_lt_flat` — a small `pghEDist` between `B_s(y)` and a model ball
  `B_s((0, z)) ⊆ ℝ^{k+1} × Z` gives a map `F : ℝ^{k+1} → X` with `F 0 = y` and distortion `≤ 8δ`;
* `IsNCRicciLimit.exists_tangentCone_isometry_of_almost_flat` — if for every `m` there are `s ∈ (0,1]`,
  `Z`, `z` with `pghEDist < s/(m+1)`, then some tangent cone at `y` receives an isometric copy of
  `ℝ^{k+1}` through its base point (with Theorem 18.6 when the scales tend to `0`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal NNReal Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem exists_map_of_pghEDist_lt_flat {X : Type w} [MetricSpace X] (hX : IsGeodesicSpace X)
    {y : X} {k : ℕ} {Z : Type w} [MetricSpace Z] {z : Z} {s S δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hS0 : 0 ≤ S) (hSs : S < s)
    (h : pghEDist (EBall y s) (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z)) s)
      (EBall.center y hs) (EBall.center _ hs) < ENNReal.ofReal δ) :
    ∃ F : (𝔼 (k + 1)) → X, F 0 = y ∧
      ∀ u v : 𝔼 (k + 1), ‖u‖ ≤ S → ‖v‖ ≤ S → |dist (F u) (F v) - dist u v| ≤ 8 * δ := by
  rw [← pghEDist_comm] at h
  obtain ⟨f, hf⟩ := exists_isPointedApprox_of_pghEDist_lt hX.hasApproxSegments hs hδ hS0 hSs h
  have hmem : ∀ u : 𝔼 (k + 1), ‖u‖ ≤ S →
      (WithLp.toLp 2 (u, z) : WithLp 2 ((𝔼 (k + 1)) × Z)) ∈
        closedBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z) : WithLp 2 ((𝔼 (k + 1)) × Z)) S :=
    fun u hu ↦ by
      rw [mem_closedBall, dist_toLp_same_snd, dist_zero_right]; exact hu
  refine ⟨fun u ↦ f (WithLp.toLp 2 (u, z)), hf.map_base, fun u v hu hv ↦ ?_⟩
  have := hf.distortion _ (hmem u hu) _ (hmem v hv)
  rwa [dist_toLp_same_snd] at this

theorem tendsto_one_div_add_two_nat {mm : ℕ → ℕ} (hmm : Tendsto mm atTop atTop) :
    Tendsto (fun j ↦ 1 / ((mm j : ℝ) + 2)) atTop (𝓝 0) := by
  have hq : Tendsto (fun j ↦ 1 / ((mm j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hmm
  exact squeeze_zero (fun j ↦ by positivity)
    (fun j ↦ one_div_le_one_div_of_le (by positivity) (by linarith)) hq

/-- **J1, core.** If for every `m` there are `s ∈ (0, 1]`, a metric space `Z` and `z ∈ Z` with
`d_pGH((B_s(y), y), (B_s((0, z)), (0, z))) < s / (m + 1)` (`ℝ^{k+1} × Z`), then some tangent cone
of the noncollapsed Ricci limit `X` at `y` receives an isometric copy of `ℝ^{k+1}` through its base
point. -/
theorem IsNCRicciLimit.exists_tangentCone_isometry_of_almost_flat {n : ℕ} (hn : 1 ≤ n)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x)
    {y : X} {k : ℕ}
    (hall : ∀ m : ℕ, ∃ (s : ℝ) (hs : 0 < s), s ≤ 1 ∧ ∃ (Z : Type w) (_ : MetricSpace Z) (z : Z),
      pghEDist (EBall y s) (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z)) s)
        (EBall.center y hs) (EBall.center _ hs) < ENNReal.ofReal (1 / ((m : ℝ) + 1) * s)) :
    ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C), IsTangentCone X y C o ∧
      ∃ g : (𝔼 (k + 1)) → C, Isometry g ∧ g 0 = o := by
  have hmain : ∀ m : ℕ, ∃ (s : ℝ) (F : (𝔼 (k + 1)) → X), 0 < s ∧ s ≤ 1 ∧ F 0 = y ∧
      ∀ u v : 𝔼 (k + 1), ‖u‖ ≤ s * (1 - 1 / ((m : ℝ) + 2)) → ‖v‖ ≤ s * (1 - 1 / ((m : ℝ) + 2)) →
        |dist (F u) (F v) - dist u v| ≤ 8 * (1 / ((m : ℝ) + 1) * s) := by
    intro m
    obtain ⟨s, hs, hs1, Z, _, z, hlt⟩ := hall m
    have hδ : 0 < 1 / ((m : ℝ) + 1) * s := by positivity
    have h2 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    obtain ⟨F, hF0, hF⟩ := exists_map_of_pghEDist_lt_flat h.isGeodesicSpace hs hδ
      (S := s * (1 - 1 / ((m : ℝ) + 2))) (mul_nonneg hs.le (by linarith)) (by nlinarith) hlt
    exact ⟨s, F, hs, hs1, hF0, hF⟩
  choose s F hs hs1 hF0 hF using hmain
  by_cases hA : ∀ ε > 0, ∃ᶠ m in atTop, s m < ε
  · -- the scales tend to `0` along a subsequence
    obtain ⟨μ, hμ, hμs⟩ := Filter.extraction_forall_of_frequently
      (P := fun (i : ℕ) (m : ℕ) ↦ s m < 1 / ((i : ℝ) + 1)) (fun i ↦ hA _ (by positivity))
    have hs'0 : Tendsto (fun i ↦ s (μ i)) atTop (𝓝 0) :=
      squeeze_zero (fun i ↦ (hs _).le) (fun i ↦ (hμs i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨C, _, _, o, -, φ, hφ, hconv⟩ := h.exists_blowup_subseq hn y (s := fun i ↦ s (μ i))
      (fun i ↦ hs _) (fun i ↦ hs1 _)
    have hT : IsTangentCone X y C o := ⟨fun i ↦ s (μ i), fun i ↦ hs _, hs'0, φ, hφ, hconv⟩
    set mm : ℕ → ℕ := fun j ↦ μ (φ j) with hmmdef
    have hmm : Tendsto mm atTop atTop := hμ.tendsto_atTop.comp hφ.tendsto_atTop
    have hq : Tendsto (fun j ↦ 1 / ((mm j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hmm
    have hq2 := tendsto_one_div_add_two_nat hmm
    let ι : ∀ j, (𝔼 (k + 1)) → Rescaled (s (mm j)) X := fun j u ↦
      toRescaled (s (mm j)) (F (mm j) (s (mm j) • u))
    have hRnn : ∀ j, 0 ≤ 1 - 1 / ((mm j : ℝ) + 2) := fun j ↦ by
      have : (1 : ℝ) / ((mm j : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (mm j)]
      linarith
    have hR : Tendsto (fun j ↦ 1 - 1 / ((mm j : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq2
    have hη : Tendsto (fun j ↦ 8 * (1 / ((mm j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hq.const_mul 8
    have hι : ∀ j, DistortionLE (ι j) (closedBall 0 (1 - 1 / ((mm j : ℝ) + 2)))
        (8 * (1 / ((mm j : ℝ) + 1))) := by
      intro j u hu v hv
      have hσ := hs (mm j)
      have hu' : ‖s (mm j) • u‖ ≤ s (mm j) * (1 - 1 / ((mm j : ℝ) + 2)) := by
        rw [norm_smul, Real.norm_of_nonneg hσ.le]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) hσ.le
      have hv' : ‖s (mm j) • v‖ ≤ s (mm j) * (1 - 1 / ((mm j : ℝ) + 2)) := by
        rw [norm_smul, Real.norm_of_nonneg hσ.le]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) hσ.le
      have key := hF (mm j) _ _ hu' hv'
      have hd : dist (s (mm j) • u) (s (mm j) • v) = s (mm j) * dist u v := by
        rw [dist_smul₀, Real.norm_of_nonneg hσ.le]
      rw [hd] at key
      show |dist (toRescaled (s (mm j)) (F (mm j) (s (mm j) • u)))
        (toRescaled (s (mm j)) (F (mm j) (s (mm j) • v))) - dist u v| ≤ _
      rw [dist_toRescaled hσ]
      have e1 : (s (mm j))⁻¹ * dist (F (mm j) (s (mm j) • u)) (F (mm j) (s (mm j) • v)) - dist u v
          = (s (mm j))⁻¹ * (dist (F (mm j) (s (mm j) • u)) (F (mm j) (s (mm j) • v)) -
            s (mm j) * dist u v) := by
        field_simp
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hσ)]
      calc (s (mm j))⁻¹ * |dist (F (mm j) (s (mm j) • u)) (F (mm j) (s (mm j) • v)) -
            s (mm j) * dist u v|
          ≤ (s (mm j))⁻¹ * (8 * (1 / ((mm j : ℝ) + 1) * s (mm j))) := by gcongr
        _ = 8 * (1 / ((mm j : ℝ) + 1)) := by field_simp
    have h0 : Tendsto (fun j ↦ dist (ι j 0) (toRescaled (s (mm j)) y)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun j ↦ by simp [ι, hF0]
    obtain ⟨g, hg0, hg⟩ := exists_isIsometryOn_closedBall_of_pointedGHCloseConverges
      (m := k + 1) (r := 1) hconv.pointedGHCloseConverges ι zero_le_one
      (Eventually.of_forall hRnn) (Eventually.of_forall hι) hη hR h0
    obtain ⟨Zc, _, -, ψ, hψ⟩ := h.isMetricCone hT
    have hf' : IsIsometryOn (fun v ↦ ψ (g v)) (closedBall 0 1) := fun a ha b hb ↦ by
      rw [ψ.dist_eq]; exact hg a ha b hb
    obtain ⟨G, hG, hGf⟩ := MetricCone.exists_isometry_extend_of_isIsometryOn_tip hf'
      (by simp only [hg0]; exact hψ)
    refine ⟨C, inferInstance, inferInstance, o, hT, fun v ↦ ψ.symm (G v),
      Isometry.of_dist_eq fun a b ↦ by rw [ψ.symm.dist_eq, hG.dist_eq], ?_⟩
    show ψ.symm (G 0) = o
    rw [hGf 0 (by simp)]
    simp only [hg0]
    exact ψ.symm_apply_apply o
  · -- the scales stay bounded below: an exact flat disk in `X` at `y`
    push Not at hA
    obtain ⟨ε, hε, hev⟩ := hA
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hεs : ∀ m ≥ N, ε ≤ s m := fun m hm ↦ hN m hm
    have hq : Tendsto (fun j ↦ 1 / (((N + j : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun j ↦ Nat.le_add_left j N) tendsto_id)
    have hηB : Tendsto (fun j ↦ 8 * (1 / (((N + j : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hq.const_mul 8
    have hιB : ∀ j, DistortionLE (fun u ↦ F (N + j) u) (closedBall 0 (ε / 2))
        (8 * (1 / (((N + j : ℕ) : ℝ) + 1))) := by
      intro j u hu v hv
      have hσ := hs (N + j)
      have hεσ := hεs (N + j) (by omega)
      have h3 : (1 : ℝ) / (((N + j : ℕ) : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) (N + j)]
      have hb : ε / 2 ≤ s (N + j) * (1 - 1 / (((N + j : ℕ) : ℝ) + 2)) := by nlinarith
      have key := hF (N + j) u v ((mem_closedBall_zero_iff.1 hu).trans hb)
        ((mem_closedBall_zero_iff.1 hv).trans hb)
      refine key.trans ?_
      have : (0 : ℝ) < 1 / (((N + j : ℕ) : ℝ) + 1) := by positivity
      have := hs1 (N + j)
      nlinarith
    have hconst : PointedGHCloseConverges (X := fun _ : ℕ ↦ X) (fun _ ↦ y) y :=
      ⟨fun j ↦ (j : ℝ), fun _ ↦ 0, fun _ ↦ id, tendsto_natCast_atTop_atTop, tendsto_const_nhds,
        Eventually.of_forall fun j ↦ ⟨by simp, fun a _ b _ ↦ by simp,
          fun w hw ↦ ⟨w, by simpa using hw, by simp⟩⟩⟩
    have h0B : Tendsto (fun j ↦ dist (F (N + j) 0) y) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun j ↦ by simp [hF0]
    obtain ⟨g0, hg00, hg0⟩ := exists_isIsometryOn_closedBall_of_pointedGHCloseConverges
      (A := fun _ : ℕ ↦ X) (m := k + 1) (R := fun _ ↦ ε / 2) (η := fun j ↦
        8 * (1 / (((N + j : ℕ) : ℝ) + 1))) (r := ε / 2) hconst (fun j u ↦ F (N + j) u)
      (by positivity) (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hιB)
      hηB tendsto_const_nhds h0B
    -- blow up the exact flat disk
    set t : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with htdef
    have ht : ∀ j, 0 < t j := fun j ↦ by simp only [htdef]; positivity
    have ht1 : ∀ j, t j ≤ 1 := fun j ↦ by
      simp only [htdef]
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨C, _, _, o, -, φ, hφ, hconv⟩ := h.exists_blowup_subseq hn y (s := t) ht ht1
    have hT : IsTangentCone X y C o :=
      ⟨t, ht, tendsto_one_div_add_atTop_nhds_zero_nat, φ, hφ, hconv⟩
    let ι : ∀ j, (𝔼 (k + 1)) → Rescaled (t (φ j)) X := fun j u ↦
      toRescaled (t (φ j)) (g0 (t (φ j) • u))
    have hRC : Tendsto (fun j ↦ ε / 2 * ((φ j : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hε)
        (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    have hι : ∀ j, DistortionLE (ι j) (closedBall 0 (ε / 2 * ((φ j : ℝ) + 1))) 0 := by
      intro j u hu v hv
      have hσ := ht (φ j)
      have hb : ∀ w : 𝔼 (k + 1), w ∈ closedBall (0 : 𝔼 (k + 1)) (ε / 2 * ((φ j : ℝ) + 1)) →
          t (φ j) • w ∈ closedBall (0 : 𝔼 (k + 1)) (ε / 2) := fun w hw ↦ by
        rw [mem_closedBall_zero_iff] at hw ⊢
        rw [norm_smul, Real.norm_of_nonneg hσ.le]
        calc t (φ j) * ‖w‖ ≤ t (φ j) * (ε / 2 * ((φ j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hw hσ.le
          _ = ε / 2 := by simp only [htdef]; field_simp
      have : dist (ι j u) (ι j v) = dist u v := by
        simp only [ι]
        rw [dist_toRescaled hσ, hg0 _ (hb u hu) _ (hb v hv), dist_smul₀,
          Real.norm_of_nonneg hσ.le, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
      rw [this, sub_self, abs_zero]
    have h0 : Tendsto (fun j ↦ dist (ι j 0) (toRescaled (t (φ j)) y)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun j ↦ by simp [ι, hg00]
    obtain ⟨g, hg0', hg⟩ := exists_isometry_of_pointedGHCloseConverges
      hconv.pointedGHCloseConverges (m := k + 1) (R := fun j ↦ ε / 2 * ((φ j : ℝ) + 1))
      (η := fun _ ↦ 0) ι (Eventually.of_forall fun j ↦ by positivity)
      (Eventually.of_forall hι) tendsto_const_nhds hRC h0
    exact ⟨C, inferInstance, inferInstance, o, hT, g, hg, hg0'⟩

end RicciGeometry
