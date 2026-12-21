module

public import RicciGeometry.Measure.IsodiametricTransferCore

/-!
# Isodiametric transfer lemma

**`exists_measure_le_isodiametric_of_flat`.** For `n ≥ 1` and `η > 0` there is `δ > 0` such that on
every metric space with a Borel measure `ν`, if `ν (B_r(z)) ≤ (1 + δ) ω_n rⁿ` for `z ∈ B_{3d}(e)`,
`r ≤ 3d`, and `d_pGH((B_{3d}(e), e), (B_{3d}(0), 0)) < δ d`, then every `E ⊆ B̄_d(e)` of diameter
`≤ d` has `ν E ≤ (1 + η) ω_n (d/2)ⁿ`.

Note the bound is in terms of `d`, not of `diam E`: the errors (net size, `δ`, cover slack) are
additive at scale `d`. The application takes `d := diam E`.

The proof fixes a finite `h`-net `N` of `B̄_2(0) ⊂ ℝⁿ`, for each subfamily `Q ⊆ N` a finite cover
of `U_Q = ⋃_{w∈Q} B̄_h(w)` by balls (`exists_finite_ball_cover`), the least radius `ρ` of all these
finitely many covers, and then `δ ≪ ρ`; the Euclidean isodiametric inequality bounds `Lⁿ(U_Q)`.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric IntermediateCurvature
open scoped ENNReal Topology

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem exists_pos_le_finset (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x ∈ S, ρ ≤ x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, le_rfl, by simp⟩
  · refine ⟨min 1 (S.inf' hne id), lt_min one_pos ((Finset.lt_inf'_iff hne).2 hS),
      min_le_left _ _, fun x hx ↦ (min_le_right _ _).trans (Finset.inf'_le id hx)⟩

/-- **Isodiametric transfer.** See the module docstring. -/
theorem exists_measure_le_isodiametric_of_flat (n : ℕ) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (ν : Measure X) (e : X) (d : ℝ) (hd : 0 < d),
      (∀ z, dist e z < 3 * d → ∀ r ∈ Ioc (0 : ℝ) (3 * d),
        ν (ball z r) ≤ ENNReal.ofReal ((1 + δ) * unitBallVolume n * r ^ n)) →
      pghEDist (EBall e (3 * d)) (EBall (0 : 𝔼 n) (3 * d))
        (EBall.center e (show (0 : ℝ) < 3 * d by linarith))
        (EBall.center 0 (show (0 : ℝ) < 3 * d by linarith)) < ENNReal.ofReal (δ * d) →
      ∀ E ⊆ closedBall e d, ediam E ≤ ENNReal.ofReal d →
        ν E ≤ ENNReal.ofReal ((1 + η) * unitBallVolume n * (d / 2) ^ n) := by
  have hn0 : 0 < n := hn
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  set lam : ℝ := min 1 (η / 5) with hlam
  have hlam0 : 0 < lam := lt_min one_pos (by positivity)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlam5 : 5 * lam ≤ η := by have := min_le_right 1 (η / 5); linarith
  set B : ℝ := unitBallVolume n / 2 ^ n with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨a, ha0, ha1, ha⟩ := exists_pos_one_add_pow_lt n (show 1 < 1 + lam by linarith)
  set h : ℝ := min (a / 5) (1 / 8) with hh
  have hh0 : 0 < h := lt_min (by positivity) (by norm_num)
  have hh8 : h ≤ 1 / 8 := min_le_right _ _
  have hh5 : (1 + 5 * h) ^ n ≤ 1 + lam := by
    have : 1 + 5 * h ≤ 1 + a := by have := min_le_left (a / 5) (1 / 8); linarith
    exact (pow_le_pow_left₀ (by linarith) this n).trans ha.le
  obtain ⟨t, -, htfin, htcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : 𝔼 n) 2) hh0
  set N : Finset (𝔼 n) := htfin.toFinset with hNdef
  have hN : ∀ y ∈ closedBall (0 : 𝔼 n) 2, ∃ w ∈ N, dist y w ≤ h := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (htcov hy)
    exact ⟨w, htfin.mem_toFinset.2 hw, (mem_ball.1 hyw).le⟩
  choose T hT using fun Q : Finset (𝔼 n) ↦
    exists_finite_ball_cover n hn0 (isCompact_netUnion n h Q) (show 0 < lam * B by positivity)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_pos_le_finset
    (N.powerset.biUnion fun Q ↦ (T Q).image Prod.snd) (by
      intro x hx
      obtain ⟨Q, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact ((hT Q).1 p hp).2.1)
  obtain ⟨a2, ha20, -, ha2⟩ := exists_pos_one_add_pow_lt (n + 1) (show 1 < 1 + lam by linarith)
  set δ : ℝ := min (a2 * ρ / 16) (h / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδh : 8 * δ ≤ h := by have := min_le_right (a2 * ρ / 16) (h / 8); linarith
  have hδa : 16 * δ / ρ ≤ a2 := by
    rw [div_le_iff₀ hρ0]
    have := min_le_left (a2 * ρ / 16) (h / 8)
    linarith
  have hAA : (1 + δ) * (1 + 16 * δ / ρ) ^ n ≤ 1 + lam := by
    have h1 : δ ≤ 16 * δ / ρ := by
      rw [le_div_iff₀ hρ0]; nlinarith
    have h2 : (1 + 16 * δ / ρ) ^ n * (1 + δ) ≤ (1 + 16 * δ / ρ) ^ n * (1 + 16 * δ / ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (1 + 16 * δ / ρ) ^ (n + 1) ≤ (1 + a2) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [pow_succ] at h3
    nlinarith
  refine ⟨δ, hδ0, ?_⟩
  intro X _ _ _ ν e d hd hν hflat E hE hdiam
  obtain ⟨f, hf⟩ := exists_isPointedApprox_of_pghEDist_lt hasApproxSegments_of_normedSpace
    (R := 3 * d) (S := 2 * d) (δ := δ * d) (by linarith) (by positivity) (by linarith)
    (by linarith) hflat
  set g : X → 𝔼 n := fun x ↦ d⁻¹ • f x with hg
  have hg0 : g e = 0 := by simp [g, hf.map_base]
  have hdinv : ‖d⁻¹‖ = d⁻¹ := Real.norm_of_nonneg (by positivity)
  have hdist : ∀ x ∈ closedBall e (2 * d), ∀ x' ∈ closedBall e (2 * d),
      |d * dist (g x) (g x') - dist x x'| ≤ d * (8 * δ) := by
    intro x hx x' hx'
    have h1 := hf.distortion x hx x' hx'
    have h2 : d * dist (g x) (g x') = dist (f x) (f x') := by
      simp only [g, dist_smul₀, hdinv]
      field_simp
    rw [h2]
    calc _ ≤ 8 * (δ * d) := h1
      _ = _ := by ring
  have hdense : ∀ c ∈ closedBall (0 : 𝔼 n) 2, ∃ z ∈ closedBall e (2 * d),
      dist (g z) c ≤ 8 * δ := by
    intro c hc
    have hy : d • c ∈ closedBall (0 : 𝔼 n) (2 * d) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
      have := mem_closedBall_zero_iff.1 hc
      nlinarith
    obtain ⟨x, hx, hxy⟩ := hf.dense _ hy
    refine ⟨x, hx, ?_⟩
    have hc' : c = d⁻¹ • (d • c) := by rw [inv_smul_smul₀ hd.ne']
    calc dist (g x) c = dist (d⁻¹ • f x) (d⁻¹ • (d • c)) := by rw [← hc']
      _ = d⁻¹ * dist (f x) (d • c) := by rw [dist_smul₀, hdinv]
      _ ≤ d⁻¹ * (8 * (δ * d)) := by gcongr
      _ = 8 * δ := by field_simp
  obtain ⟨Q, hQN, hνE, hdiamQ⟩ := exists_net_measure_le ν e (θ := 8 * δ) (h := h) (δ := δ) hd
    (by linarith) (by positivity) hh8 g hg0 hdist hdense hν N hN T
    (fun Q _ ↦ ⟨(hT Q).1, (hT Q).2.1⟩) hE
  set σ : ℝ := ∑ p ∈ T Q, unitBallVolume n * p.2 ^ n with hσ
  have hradii : ∀ p ∈ T Q, ρ ≤ p.2 := fun p hp ↦
    hρ _ (Finset.mem_biUnion.2 ⟨Q, Finset.mem_powerset.2 hQN, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩)
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun p hp ↦ by
    have := ((hT Q).1 p hp).2.1; positivity
  -- step 1
  have hstep1 : ν E ≤ ENNReal.ofReal ((1 + δ) * (1 + 16 * δ / ρ) ^ n * d ^ n * σ) := by
    refine hνE.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p hp ↦ by
      have := ((hT Q).1 p hp).2.1; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hσ, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp0 := ((hT Q).1 p hp).2.1
    have hρp := hradii p hp
    have h1 : p.2 + 2 * (8 * δ) ≤ p.2 * (1 + 16 * δ / ρ) := by
      have : 16 * δ ≤ p.2 * (16 * δ / ρ) := by
        rw [mul_div_assoc', le_div_iff₀ hρ0]; nlinarith
      linarith
    have h2 : (p.2 + 2 * (8 * δ)) ^ n ≤ (p.2 * (1 + 16 * δ / ρ)) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    calc (1 + δ) * unitBallVolume n * (d * (p.2 + 2 * (8 * δ))) ^ n
        = (1 + δ) * unitBallVolume n * d ^ n * (p.2 + 2 * (8 * δ)) ^ n := by rw [mul_pow]; ring
      _ ≤ (1 + δ) * unitBallVolume n * d ^ n * (p.2 * (1 + 16 * δ / ρ)) ^ n := by gcongr
      _ = _ := by rw [mul_pow]; ring
  -- step 2
  have hstep2 : σ ≤ B * (1 + 2 * lam) := by
    have hdQ : ediam (netUnion n h Q) ≤ ENNReal.ofReal (1 + 5 * h) :=
      (hdiamQ hdiam).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have h1 : ENNReal.ofReal σ ≤ volume (netUnion n h Q) + ENNReal.ofReal (lam * B) := (hT Q).2.2
    have h2 : volume (netUnion n h Q) ≤
        ENNReal.ofReal (unitBallVolume n) * (ediam (netUnion n h Q) / 2) ^ n :=
      volume_le_unitBallVolume_mul_ediam_div_two_pow hn0 _
    have h3 : (ediam (netUnion n h Q) / 2) ^ n ≤ (ENNReal.ofReal (1 + 5 * h) / 2) ^ n := by
      gcongr
    have h4 : ENNReal.ofReal (1 + 5 * h) / 2 = ENNReal.ofReal ((1 + 5 * h) / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    have h5 : ENNReal.ofReal σ ≤
        ENNReal.ofReal (unitBallVolume n * ((1 + 5 * h) / 2) ^ n + lam * B) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hω.le, ENNReal.ofReal_pow (by positivity), ← h4]
      exact h1.trans (add_le_add (h2.trans (by gcongr)) le_rfl)
    have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
    have h7 : unitBallVolume n * ((1 + 5 * h) / 2) ^ n = B * (1 + 5 * h) ^ n := by
      rw [hB, div_pow]; ring
    rw [h7] at h6
    nlinarith
  refine hstep1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd0 : 0 < d ^ n := by positivity
  have e1 : (1 + δ) * (1 + 16 * δ / ρ) ^ n * d ^ n * σ ≤ (1 + lam) * d ^ n * (B * (1 + 2 * lam)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hAA hd0.le) hstep2 hσ0 (by positivity)
  have e2 : unitBallVolume n * (d / 2) ^ n = B * d ^ n := by rw [hB, div_pow]; ring
  have e3 : (1 + lam) * (1 + 2 * lam) ≤ 1 + η := by nlinarith
  have hp : 0 < B * d ^ n := by positivity
  calc _ ≤ (1 + lam) * d ^ n * (B * (1 + 2 * lam)) := e1
    _ = (B * d ^ n) * ((1 + lam) * (1 + 2 * lam)) := by ring
    _ ≤ (B * d ^ n) * (1 + η) := by gcongr
    _ = (1 + η) * (unitBallVolume n * (d / 2) ^ n) := by rw [e2]; ring
    _ = (1 + η) * unitBallVolume n * (d / 2) ^ n := by ring

end RicciGeometry
