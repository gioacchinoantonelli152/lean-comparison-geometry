module

public import RicciGeometry.Comparison.VolumeConvergenceLowerScaled
public import RicciGeometry.Comparison.VolumeConvergenceLowerVitali
public import RicciGeometry.Comparison.VolumeConvergenceUpper
public import RicciGeometry.Cone.PointedBalls

/-!
# Theorem 16.18, first part: the lower half, CONDITIONAL on the covering lemma

Lecture notes, Theorem 16.18 (Colding 1997), first part, p. 100: "Given `n ∈ ℕ` and `ε > 0`, there
are `Λ = Λ(ε, n)` and `δ = δ(ε, n)` such that, if `Ric_{Mⁿ} ≥ −Λ`,
`d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`, then `|Vol(B_{1/2}(p)) − V(n, 0, 1/2)| < ε`."

This file proves the **lower inequality** `V(n, 0, 1/2) − Vol(B_{1/2}(p)) < ε` and the two-sided
statement, under exactly the printed hypotheses (readings:
`M` complete, not necessarily connected; `Vol` the Riemannian volume `μ`; `Ric ≥ −Λ` is
`RicciGE n M (-Λ)`; `∃ Λ > 0, ∃ δ > 0`; `d_pGH` is `pghEDist` of the open balls with
their centres; `V(n, 0, r) = ω_n rⁿ = unitBallVolume n * r ^ n`), **plus the explicit
theorem-shaped hypothesis `CoveringLemmaInput`** (the mod-2 covering lemma of
`RicciGeometry/Topology/CoveringInput.lean`): the results here are CONDITIONAL. The unconditional
forms are obtained by applying `RicciGeometry.coveringLemmaInput`
(`RicciGeometry/Comparison/VolumeConvergenceLowerFinal.lean`).

Route (step 5 of the proof route): fill `B_{1/2}(0) ⊂ ℝⁿ` up to volume `ε/2` by finitely
many strictly separated balls `B̄_{ρ_i}(c_i)` (`exists_finite_disjoint_balls`), transfer the centres
by a pointed `8δ`-approximation `ℝⁿ ⊇ B̄_{1/2}(0) → M` (`exists_isPointedApprox_of_pghEDist_lt`,
through the component of `p`), so that the balls `B_{ρ_i}(x_i)` are disjoint and contained in
`B_{1/2}(p)`, apply the local lower bound at scale `4ρ_i` (sub-ball lemma and
`exists_local_volume_lower_scaled`) and sum.

* `exists_pos_le_of_fintype` — a positive lower bound for finitely many positive reals;
* **`theorem_16_18_vol_lower_of_covering`** (CONDITIONAL);
* **`theorem_16_18_vol_of_covering`** (CONDITIONAL) — the two-sided statement, with
  `theorem_16_18_vol_upper`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A positive lower bound for finitely many positive reals. -/
theorem exists_pos_le_of_fintype {ι : Type*} [Finite ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ g : ℝ, 0 < g ∧ ∀ i, g ≤ a i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min a
    exact ⟨a i₀, ha i₀, hi₀⟩

/-- **Theorem 16.18, first part — the lower half, `n = m + 1`** (CONDITIONAL on
`CoveringLemmaInput`). -/
theorem theorem_16_18_vol_lower_succ_of_covering (hcov : CoveringLemmaInput.{u}) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ → RicciGE (m + 1) M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 (m + 1)) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        unitBallVolume (m + 1) * (1 / 2) ^ (m + 1) - (μ (eball p (ENNReal.ofReal (1 / 2)))).toReal
          < ε := by
  classical
  set ω' := unitBallVolume (m + 1) * (1 / 2) ^ (m + 1) with hω'
  have hω : 0 < unitBallVolume ((m : ℝ) + 1) := unitBallVolume_pos (by positivity)
  have hω'0 : 0 < ω' := by positivity
  set θv := min 1 (ε / (4 * ω')) with hθv
  have hθv0 : 0 < θv := lt_min one_pos (by positivity)
  have hθv1 : θv ≤ 1 := min_le_left _ _
  have hθvω : θv * ω' ≤ ε / 4 := by
    have h := min_le_right 1 (ε / (4 * ω'))
    rw [← hθv, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨R₀, hR₀, δ₀, hδ₀, Λ₀, hΛ₀, HL⟩ := exists_local_volume_lower_scaled.{u} m hθv0 hθv1
  set ρmax := min (1 / 4) (1 / (16 * R₀)) with hρmax
  have hρmax0 : 0 < ρmax := lt_min (by norm_num) (by positivity)
  obtain ⟨k, c, ρ, hρ, hsep, hsum⟩ := exists_finite_disjoint_balls m (half_pos hε) hρmax0
  -- the uniform gap
  obtain ⟨g1, hg1, hg1i⟩ := exists_pos_le_of_fintype ρ fun i ↦ (hρ i).1
  obtain ⟨g2, hg2, hg2i⟩ := exists_pos_le_of_fintype (fun i ↦ 1 / 2 - ‖c i‖ - ρ i)
    fun i ↦ by have := (hρ i).2.2; linarith
  obtain ⟨g3, hg3, hg3i⟩ := exists_pos_le_of_fintype
    (fun ij : Fin k × Fin k ↦ if ij.1 = ij.2 then 1 else dist (c ij.1) (c ij.2) - ρ ij.1 - ρ ij.2)
    fun ij ↦ by
      by_cases h : ij.1 = ij.2
      · simp [h]
      · simp only [h, ite_false]; have := hsep ij.1 ij.2 h; linarith
  set g := min g1 (min g2 g3) with hg
  have hg0 : 0 < g := lt_min hg1 (lt_min hg2 hg3)
  have hgρ : ∀ i, g ≤ ρ i := fun i ↦ (min_le_left _ _).trans (hg1i i)
  have hgc : ∀ i, ‖c i‖ + ρ i + g ≤ 1 / 2 := fun i ↦ by
    have := (min_le_right g1 (min g2 g3)).trans ((min_le_left g2 g3).trans (hg2i i))
    linarith
  have hgij : ∀ i j, i ≠ j → ρ i + ρ j + g ≤ dist (c i) (c j) := fun i j hij ↦ by
    have h := (min_le_right g1 (min g2 g3)).trans ((min_le_right g2 g3).trans (hg3i (i, j)))
    simp only [hij, ite_false] at h
    linarith
  set δ := min (g / 20) (g * δ₀ / 30) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδg : δ ≤ g / 20 := min_le_left _ _
  have hδδ₀ : δ ≤ g * δ₀ / 30 := min_le_right _ _
  refine ⟨Λ₀, hΛ₀, δ, hδ0, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p hpgh
  -- curvature in model form
  have hn1 : 1 ≤ m + 1 := by omega
  obtain ⟨hk0, hkabs⟩ := model_curv_bounds hn1 hΛ₀.le
  have hRic' := ricciGE_model_of_neg hn1 hRic
  set κ := -Λ₀ / (((m + 1 : ℕ) : ℝ) - 1) with hκ
  have hκΛ : -Λ₀ ≤ κ := by linarith [neg_abs_le κ]
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  have hRicm : RicciGE (m + 1) M (m * κ) := by rw [← hcast]; exact hRic'
  -- the pointed approximation into the component of `p`
  have h2 : pghEDist (EBall (0 : 𝔼 (m + 1)) 1) (EBall (PointedComponent.base (m + 1) p) 1)
      (EBall.center 0 one_pos) (EBall.center _ one_pos) < ENNReal.ofReal δ := by
    rw [pghEDist_comm]
    exact lt_of_eq_of_lt (pghEDist_congr (eballIsometryEquiv (n := m + 1) p 1)
      (IsometryEquiv.refl _) (EBall.center p one_pos) (EBall.center 0 one_pos)) hpgh
  obtain ⟨f, hf⟩ := exists_isPointedApprox_of_pghEDist_lt
    (isGeodesicSpace_pointedComponent p).hasApproxSegments one_pos hδ0 (S := 1 / 2)
    (by norm_num) (by norm_num) h2
  set x : Fin k → M := fun i ↦ pcVal (f (c i)) with hx
  have hcB : ∀ i, c i ∈ closedBall (0 : 𝔼 (m + 1)) (1 / 2) := fun i ↦ by
    rw [mem_closedBall, dist_zero_right]; have := hgc i; linarith [(hρ i).1]
  have h0B : (0 : 𝔼 (m + 1)) ∈ closedBall (0 : 𝔼 (m + 1)) (1 / 2) :=
    mem_closedBall_self (by norm_num)
  have hpx : ∀ i, (edist p (x i)).toReal ≤ ‖c i‖ + 8 * δ := by
    intro i
    have h := hf.distortion 0 h0B (c i) (hcB i)
    rw [hf.map_base, dist_zero_left] at h
    have e : dist (PointedComponent.base (m + 1) p) (f (c i)) = (edist p (x i)).toReal := rfl
    rw [e] at h
    linarith [(abs_le.1 h).2]
  have hpxfin : ∀ i, edist p (x i) ≠ ⊤ := fun i ↦
    edist_pc_ne_top (PointedComponent.base (m + 1) p) (f (c i))
  have hxx : ∀ i j, i ≠ j → ρ i + ρ j < (edist (x i) (x j)).toReal := by
    intro i j hij
    have h := hf.distortion (c i) (hcB i) (c j) (hcB j)
    have e : dist (f (c i)) (f (c j)) = (edist (x i) (x j)).toReal := rfl
    rw [e] at h
    have := hgij i j hij
    linarith [(abs_le.1 h).1]
  -- the balls
  set B : Fin k → Set M := fun i ↦ eball (x i) (ENNReal.ofReal (ρ i)) with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦ isOpen_eball.measurableSet
  have hBd : Pairwise (Disjoint on B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    have h1 : edist (x i) (x j) < ENNReal.ofReal (ρ i + ρ j) := by
      calc edist (x i) (x j) ≤ edist (x i) z + edist z (x j) := edist_triangle _ _ _
        _ < ENNReal.ofReal (ρ i) + ENNReal.ofReal (ρ j) := by
            rw [edist_comm (x i) z]
            exact ENNReal.add_lt_add (mem_eball.1 hzi) (mem_eball.1 hzj)
        _ = ENNReal.ofReal (ρ i + ρ j) := (ENNReal.ofReal_add (hρ i).1.le (hρ j).1.le).symm
    have h2 := ENNReal.toReal_lt_of_lt_ofReal h1
    linarith [hxx i j hij]
  have hBsub : ∀ i, B i ⊆ eball p (ENNReal.ofReal (1 / 2)) := by
    intro i z hz
    rw [mem_eball, edist_comm]
    calc edist p z ≤ edist p (x i) + edist (x i) z := edist_triangle _ _ _
      _ < ENNReal.ofReal (‖c i‖ + 8 * δ) + ENNReal.ofReal (ρ i) := by
          refine ENNReal.add_lt_add_of_le_of_lt (hpxfin i) ?_ ?_
          · rw [← ENNReal.ofReal_toReal (hpxfin i)]
            exact ENNReal.ofReal_le_ofReal (hpx i)
          · rw [edist_comm]; exact hz
      _ = ENNReal.ofReal (‖c i‖ + 8 * δ + ρ i) :=
          (ENNReal.ofReal_add (by positivity) (hρ i).1.le).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by linarith [hgc i])
  -- the local lower bound on each ball
  have hloc : ∀ i, ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * ρ i ^ (m + 1))) ≤
      μ (B i) := by
    intro i
    have hs : 0 < 4 * ρ i := by linarith [(hρ i).1]
    have hs1 : 4 * ρ i ≤ 1 := by linarith [(hρ i).2.1, min_le_left (1 / 4 : ℝ) (1 / (16 * R₀))]
    have hsR : 4 * ρ i * R₀ ≤ 1 / 4 := by
      have h := (hρ i).2.1.trans (min_le_right (1 / 4 : ℝ) (1 / (16 * R₀)))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have hsub := pghEDist_subball_euclidean_le_of_manifold one_pos hδ0 hpgh (hpxfin i)
      (mul_pos hs hR₀) (by linarith [hpx i, hgc i, (hρ i).1])
    have hpg : pghEDist (EBall (x i) (4 * ρ i * R₀)) (EBall (0 : 𝔼 (m + 1)) (4 * ρ i * R₀))
        (EBall.center (x i) (mul_pos hs hR₀)) (EBall.center 0 (mul_pos hs hR₀)) <
        ENNReal.ofReal (4 * ρ i * δ₀) := by
      refine hsub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
      have := hgρ i
      have : g * δ₀ ≤ ρ i * δ₀ := mul_le_mul_of_nonneg_right this hδ₀.le
      linarith
    have h := HL M μ hcov hμ κ hκΛ hk0 hRicm (x i) (4 * ρ i) hs hs1 hpg
    have e : 4 * ρ i / 4 = ρ i := by ring
    rwa [e] at h
  -- summation
  have hfin : μ (eball p (ENNReal.ofReal (1 / 2))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_of_ricciGE hn1 hRic' hμ p (by norm_num : (0 : ℝ) < 1 / 2)
        (Or.inl hk0))
  have hU : ∑ i, μ (B i) ≤ μ (eball p (ENNReal.ofReal (1 / 2))) := by
    rw [← measure_biUnion_finset (s := Finset.univ) (fun i _ j _ hij ↦ hBd hij)
      (fun i _ ↦ hBm i)]
    exact measure_mono (iUnion₂_subset fun i _ ↦ hBsub i)
  have hθ1 : 0 ≤ 1 - θv := by linarith
  have hsumE : ENNReal.ofReal (∑ i, (1 - θv) * (unitBallVolume (m + 1) * ρ i ^ (m + 1))) ≤
      μ (eball p (ENNReal.ofReal (1 / 2))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by have := (hρ i).1; positivity]
    exact (Finset.sum_le_sum fun i _ ↦ hloc i).trans hU
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hsumE
  rw [← Finset.mul_sum] at hreal
  have hsum' : ω' - ε / 2 < ∑ i, unitBallVolume (m + 1) * ρ i ^ (m + 1) := hsum
  have : (1 - θv) * (ω' - ε / 2) ≤ (1 - θv) * ∑ i, unitBallVolume (m + 1) * ρ i ^ (m + 1) :=
    mul_le_mul_of_nonneg_left hsum'.le hθ1
  have e : (1 - θv) * (ω' - ε / 2) = ω' - ε / 2 - θv * ω' + θv * (ε / 2) := by ring
  have h3 : 0 ≤ θv * (ε / 2) := by positivity
  linarith

/-- **Theorem 16.18, first part — the lower half** (lecture notes, p. 100; CONDITIONAL on
`CoveringLemmaInput`). For every `n ∈ ℕ` and `ε > 0` there are `Λ > 0` and `δ > 0` such that for
every complete Riemannian `n`-manifold `M` with Riemannian volume `μ` and `Ric ≥ −Λ`, and every
`p ∈ M` with `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`,
`V(n, 0, 1/2) − Vol(B_{1/2}(p)) < ε`, where `V(n, 0, r) = ω_n rⁿ`. -/
theorem theorem_16_18_vol_lower_of_covering (hcov : CoveringLemmaInput.{u}) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        unitBallVolume n * (1 / 2) ^ n - (μ (eball p (ENNReal.ofReal (1 / 2)))).toReal < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ μ hμ _ p _
    rw [measure_eball_eq_one_of_dim_zero hμ p (by norm_num)]
    simpa using hε
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Λ, hΛ, δ, hδ, H⟩ := theorem_16_18_vol_lower_succ_of_covering hcov m hε
  refine ⟨Λ, hΛ, δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp
  rw [Nat.cast_succ]
  exact H M μ hμ hRic p hp

/-- **Theorem 16.18, first part** (lecture notes, p. 100; CONDITIONAL on `CoveringLemmaInput`):
`|Vol(B_{1/2}(p)) − V(n, 0, 1/2)| < ε` under the printed hypotheses (readings as in
`theorem_16_18_vol_upper`). -/
theorem theorem_16_18_vol_of_covering (hcov : CoveringLemmaInput.{u}) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        |(μ (eball p (ENNReal.ofReal (1 / 2)))).toReal - unitBallVolume n * (1 / 2) ^ n| < ε := by
  obtain ⟨Λ₁, hΛ₁, δ₁, hδ₁, H₁⟩ := theorem_16_18_vol_upper.{u} n hε
  obtain ⟨Λ₂, hΛ₂, δ₂, hδ₂, H₂⟩ := theorem_16_18_vol_lower_of_covering.{u} hcov n hε
  refine ⟨min Λ₁ Λ₂, lt_min hΛ₁ hΛ₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp
  have hR₁ : RicciGE n M (-Λ₁) := ricciGE_of_le hRic (neg_le_neg (min_le_left _ _))
  have hR₂ : RicciGE n M (-Λ₂) := ricciGE_of_le hRic (neg_le_neg (min_le_right _ _))
  have hp₁ := hp.trans_le (ENNReal.ofReal_le_ofReal (min_le_left δ₁ δ₂))
  have hp₂ := hp.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ₁ δ₂))
  have h1 := H₁ M μ hμ hR₁ p hp₁
  have h2 := H₂ M μ hμ hR₂ p hp₂
  rw [abs_sub_lt_iff]
  exact ⟨h1, h2⟩

end RicciGeometry
