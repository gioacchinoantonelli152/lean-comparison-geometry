module

public import RicciGeometry.Comparison.VolumeConvergenceModel
public import RicciGeometry.Cone.AnnulusSup
public import RicciGeometry.Analysis.MeanValue
public import RicciGeometry.GromovHausdorff.Pointed

/-!
# Theorem 16.18, first part: the upper half (Bishop–Gromov)

Lecture notes, Theorem 16.18 (Colding 1997), first part, p. 100: "Given `n ∈ ℕ` and `ε > 0`, there
are `Λ = Λ(ε, n)` and `δ = δ(ε, n)` such that, if `Ric_{Mⁿ} ≥ −Λ`,
`d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`, then `|Vol(B_{1/2}(p)) − V(n, 0, 1/2)| < ε`."

This file proves the **upper inequality** `Vol(B_{1/2}(p)) − V(n, 0, 1/2) < ε` under exactly the
printed hypotheses (the GH hypothesis is not used: it is the Bishop–Gromov half). It is a
labelled supporting result for the printed theorem, whose lower inequality (Colding's volume
convergence) is not proved here.

Readings: `M` complete (standing assumption
p. 95), not necessarily connected; `Vol` the Riemannian volume `μ` (`IsRiemannianVolume`); `Ric ≥ −Λ` is `RicciGE n M (-Λ)` (**no `(n − 1)` factor**); `∃ Λ > 0, ∃ δ > 0` after
`∀ n ∀ ε`; `d_pGH` is `pghEDist` of the open balls with their centres;
`V(n, 0, r) = ω_n rⁿ = unitBallVolume n * r ^ n` for every `n` (`= volModel n 0 r` for `n ≥ 1`,
`volModel_zero_curv_eq`); volumes as `toReal` (finite by Bishop–Gromov).

* `ricciGE_of_le`, `ricciGE_model_of_neg` — `Ric ≥ −Λ` gives `Ric ≥ (n − 1)k` with
  `k = −Λ/(n − 1)` (`k = 0` for `n = 1`);
* `measure_eball_eq_one_of_dim_zero` — in dimension `0`, `Vol(B_r(p)) = 1` for `r > 0`;
* **`theorem_16_18_vol_upper`** — the upper half of Theorem 16.18, first part, every `n`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Curvature

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Monotonicity of the Ricci lower bound. -/
theorem ricciGE_of_le {κ κ' : ℝ} (h : RicciGE n M κ) (hle : κ' ≤ κ) : RicciGE n M κ' :=
  fun x e v ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (h x e v)

/-- `Ric ≥ −Λ` is `Ric ≥ (n − 1)k` with `k = −Λ/(n − 1)` (for `n = 1`, `k = 0` and `Ric = 0`). -/
theorem ricciGE_model_of_neg (hn : 1 ≤ n) {Λ : ℝ} (h : RicciGE n M (-Λ)) :
    RicciGE n M (((n : ℝ) - 1) * (-Λ / ((n : ℝ) - 1))) := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    simpa using (ricciGE_zero_of_dim_one (M := M))
  · have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    have e : ((n : ℝ) - 1) * (-Λ / ((n : ℝ) - 1)) = -Λ := by field_simp
    rwa [e]

/-- The model curvature `k = −Λ/(n − 1)` is nonpositive and `|k| ≤ Λ` for `Λ ≥ 0`, `n ≥ 1`. -/
theorem model_curv_bounds {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    -Λ / ((n : ℝ) - 1) ≤ 0 ∧ |-Λ / ((n : ℝ) - 1)| ≤ Λ := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    simp [hΛ]
  · have h2' : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith), ?_⟩
    rw [abs_div, abs_neg, abs_of_nonneg hΛ, abs_of_pos (by linarith)]
    exact div_le_self hΛ h2'

end Curvature

section DimZero

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 0) M] [IsManifold 𝓘(ℝ, 𝔼 0) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 0) ∞ (𝔼 0) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 0) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Dimension `0`**: `B_r(p) = {p}` and the Riemannian volume of a point is `1` (`ω_0 = 1`). -/
theorem measure_eball_eq_one_of_dim_zero {μ : Measure M} (hμ : IsRiemannianVolume 0 M μ) (p : M)
    {r : ℝ} (hr : 0 < r) : μ (eball p (ENNReal.ofReal r)) = 1 := by
  have hball : eball p (ENNReal.ofReal r) = {p} := by
    ext y
    constructor
    · intro hy
      exact (eq_of_edist_ne_top_of_dim_zero (ne_top_of_lt (mem_eball'.1 hy))).symm
    · rintro rfl
      exact mem_eball_self (ENNReal.ofReal_pos.2 hr)
  rw [hball, hμ p {p} (measurableSet_singleton p)
    (singleton_subset_iff.2 (mem_extChartAt_source p)), image_singleton]
  have hdet : ∀ y : 𝔼 0, (chartGram (n := 0) p y).det = 1 := fun y ↦ Matrix.det_isEmpty
  simp only [hdet, Real.sqrt_one, ENNReal.ofReal_one, lintegral_const,
    Measure.restrict_apply_univ, one_mul]
  have hz : ∀ z w : 𝔼 0, z = w := fun z w ↦ by ext i; exact i.elim0
  have hpt : ({extChartAt 𝓘(ℝ, 𝔼 0) p p} : Set (𝔼 0)) = univ := by
    ext z
    simp [hz z (extChartAt 𝓘(ℝ, 𝔼 0) p p)]
  have h := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
    (s := (univ : Set (Fin 0 → ℝ))) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [hpt, h, volume_pi, Measure.pi_univ]
  simp

end DimZero

/-- **Theorem 16.18, first part — the upper half** (lecture notes, p. 100; supporting result, the
Bishop–Gromov half). For every `n ∈ ℕ` and `ε > 0` there are `Λ > 0` and `δ > 0` such that for
every complete Riemannian `n`-manifold `M` with Riemannian volume `μ` and `Ric ≥ −Λ`, and every
`p ∈ M` with `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`,
`Vol(B_{1/2}(p)) − V(n, 0, 1/2) < ε`, where `V(n, 0, r) = ω_n rⁿ`. -/
theorem theorem_16_18_vol_upper (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        (μ (eball p (ENNReal.ofReal (1 / 2)))).toReal - unitBallVolume n * (1 / 2) ^ n < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ μ hμ _ p _
    rw [measure_eball_eq_one_of_dim_zero hμ p (by norm_num)]
    simpa using hε
  obtain ⟨η, hη, hV⟩ := exists_volModel_lt_add n (r := 1 / 2) (by norm_num) hε
  refine ⟨η / 2, by positivity, 1, one_pos, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic p _
  obtain ⟨hk0, hk⟩ := model_curv_bounds hn (Λ := η / 2) (by positivity)
  have hRic' := ricciGE_model_of_neg hn hRic
  have hB := measure_eball_le_volModel_of_ricciGE_of_le hn hRic' hμ p
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (Or.inl hk0)
  have hreal : (μ (eball p (ENNReal.ofReal (1 / 2)))).toReal ≤
      volModel n (-(η / 2) / ((n : ℝ) - 1)) (1 / 2) :=
    ENNReal.toReal_le_of_le_ofReal (volModel_pos hn hk0 (by norm_num)).le hB
  have h := hV _ (hk.trans_lt (by linarith))
  rw [volModel_zero_curv_eq hn] at h
  linarith

end RicciGeometry
