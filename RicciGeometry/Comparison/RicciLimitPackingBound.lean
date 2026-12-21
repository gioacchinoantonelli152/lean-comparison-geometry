module

public import RicciGeometry.Comparison.CollapsedRicciLimit
public import RicciGeometry.Comparison.ExtensionCountVolume
public import RicciGeometry.Comparison.LimitVolumeBoundsBall
public import RicciGeometry.Comparison.LimitVolumeBoundsPacking

/-!
# Volume packing in Ricci limits without noncollapsing

Renormalized measures: for `p ∈ M` with `Ric ≥ −1` and `R > 0`, the measure
`V⁻¹ · Hⁿ` on `PointedComponent n p`, `V = Vol(B_{R+2}(p))`, has total mass `1` on `B_{R+2}(p)` and
`≥ c tⁿ` on every `B_t(b)`, `b ∈ B̄_{R+1}(p)`, `t ≤ 1`, with `c = c(n, R)` (relative Bishop-Gromov,
`ballVolume_ge_of_bg`). These are the hypotheses of `card_le_of_separated_limit` (with `U = 1`),
which yields `IsRicciLimit.card_mul_pow_le`: an `ε`-separated finite subset of `B̄_R(x)` has at
most `K ε⁻ⁿ` points, with the exponent `n` (volume packing).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanRLPB (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]

/-- The constant of the renormalized lower ball bound. -/
def packConst (n : ℕ) (R : ℝ) : ℝ := volModel n 0 1 / volModel n (-1) ((R + 1) + (R + 1 + 1))

theorem packConst_pos {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) : 0 < packConst n R :=
  div_pos (volModel_pos hn (le_refl (0 : ℝ)) one_pos)
    (volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) (by linarith))

/-- **Renormalized ball bounds on the component.** With `V = Vol(B_{R+2}(p))` and the measure
`V⁻¹ Hⁿ`: the ball `B_{R+2}(base)` has mass `≤ 1`, and `B_t(b)`, `b ∈ B̄_{R+1}(base)`, `0 < t ≤ 1`
has mass `≥ c t^n`, `c = packConst n R`. -/
theorem renormalized_ball_bounds (hn : 1 ≤ n) (hRic : RicciGE n M (-1)) (p : M)
    [MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)] {R : ℝ}
    (hR : 0 < R) :
    ((ENNReal.ofReal ((notesVolume n M (eball p (ENNReal.ofReal (R + 1 + 1)))).toReal)⁻¹) •
        (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)))
        (ball (PointedComponent.base n p) (R + 1 + 1)) ≤ ENNReal.ofReal 1 ∧
    ∀ b ∈ closedBall (PointedComponent.base n p) (R + 1), ∀ t : ℝ, 0 < t → t ≤ 1 →
      ENNReal.ofReal (packConst n R * t ^ n) ≤
        ((ENNReal.ofReal ((notesVolume n M (eball p (ENNReal.ofReal (R + 1 + 1)))).toReal)⁻¹) •
          (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p))) (ball b t) := by
  set V : ℝ := (notesVolume n M (eball p (ENNReal.ofReal (R + 1 + 1)))).toReal with hV
  have hR2 : 0 < R + 1 + 1 := by linarith
  have hfin : notesVolume n M (eball p (ENNReal.ofReal (R + 1 + 1))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_of_ricciGE_of_le hn (ricciGE_model_of_neg hn hRic)
        notesVolume_isRiemannianVolume p hR2.le (Or.inl (lvbK_nonpos hn)))
  have hVpos : 0 < V := ENNReal.toReal_pos
    (measure_eball_pos notesVolume_isRiemannianVolume p hR2).ne' hfin
  constructor
  · rw [smul_apply, smul_eq_mul, hausdorffNotes_ball_eq, pcVal_base,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.2 hVpos.le),
      ← hV, inv_mul_cancel₀ hVpos.ne']
  · intro b hb t ht ht1
    have hbd : dist (PointedComponent.base n p) b ≤ R + 1 := by
      rw [dist_comm]; exact mem_closedBall.1 hb
    have hfinb : notesVolume n M (eball (pcVal b) (ENNReal.ofReal t)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (measure_eball_le_volModel_of_ricciGE_of_le hn (ricciGE_model_of_neg hn hRic)
          notesVolume_isRiemannianVolume (pcVal b) ht.le (Or.inl (lvbK_nonpos hn)))
    have hfine : edist (pcVal b) p ≠ ⊤ := by
      rw [edist_comm]; simpa using edist_pc_ne_top (PointedComponent.base n p) b
    have hD : (edist (pcVal b) p).toReal + (R + 1 + 1) ≤ (R + 1) + (R + 1 + 1) := by
      have e : (edist (pcVal b) p).toReal = dist b (PointedComponent.base n p) := by
        have := dist_pc b (PointedComponent.base n p)
        rw [pcVal_base] at this
        exact this.symm
      rw [e, dist_comm]
      linarith
    have hge := ballVolume_ge_of_bg hn hRic (notesVolume_isRiemannianVolume (M := M)) hR2 hfine hD
      ht (D := (R + 1) + (R + 1 + 1)) (by linarith)
    rw [smul_apply, smul_eq_mul, hausdorffNotes_ball_eq,
      ← ENNReal.ofReal_toReal hfinb, ← ENNReal.ofReal_mul (inv_nonneg.2 hVpos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : packConst n R * t ^ n * V ≤
        (notesVolume n M (eball (pcVal b) (ENNReal.ofReal t))).toReal := by
      have := hge
      simp only [ballVolume, packConst] at this ⊢
      rw [← hV] at this
      calc _ = volModel n 0 1 * t ^ n / volModel n (-1) ((R + 1) + (R + 1 + 1)) * V := by ring
        _ ≤ _ := this
    rw [le_inv_mul_iff₀ hVpos]
    linarith

end Component

section Limit

variable {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- **Volume packing in a Ricci limit** (no noncollapsing): for `n ≥ 1` and `R > 0` there is `K`
such that every `ε`-separated finite subset of `B̄_R(x)`, `0 < ε ≤ 4`, satisfies
`#F · εⁿ ≤ K`. -/
theorem IsRicciLimit.card_mul_pow_le (hn : 1 ≤ n) (h : IsRicciLimit.{u, w} n X x) {R : ℝ}
    (hR : 0 < R) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 4 → ∀ F : Finset X, ↑F ⊆ closedBall x R →
      (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y') → (F.card : ℝ) * ε ^ n ≤ K := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hconv⟩ := h
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  let _ : ∀ i, MeasurableSpace (PointedComponent n (p i)) := fun _ ↦ borel _
  have : ∀ i, BorelSpace (PointedComponent n (p i)) := fun _ ↦ ⟨rfl⟩
  have hc0 := packConst_pos hn hR
  refine ⟨4 ^ n / packConst n R, fun ε hε hε4 F hF hsep ↦ ?_⟩
  have key := card_le_of_separated_limit (a := fun i ↦ PointedComponent.base n (p i)) hΨi hΨ
    hclause (fun i ↦ (ENNReal.ofReal
      ((notesVolume n (M i) (eball (p i) (ENNReal.ofReal (R + 1 + 1)))).toReal)⁻¹) •
        (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))))
    (n := n) (R := R) (c := packConst n R) (U := 1) hR zero_le_one
    (fun i ↦ (renormalized_ball_bounds hn (hRic i) (p i) hR).1)
    (fun i ↦ (renormalized_ball_bounds hn (hRic i) (p i) hR).2) hε hε4 F hF hsep
  rw [le_div_iff₀ hc0]
  have e : (F.card : ℝ) * ε ^ n * packConst n R =
      ((F.card : ℝ) * (packConst n R * (ε / 4) ^ n)) * 4 ^ n := by
    rw [div_pow]; field_simp
  rw [e]
  have h4 : (0 : ℝ) ≤ 4 ^ n := by positivity
  nlinarith

end Limit

end RicciGeometry
