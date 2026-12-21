module

public import RicciGeometry.Comparison.Corollary1621Statement
public import RicciGeometry.Comparison.BishopGromovFull
public import RicciGeometry.Comparison.VolumeConvergenceUpper
public import RicciGeometry.Comparison.VolumeConvergenceModel
public import RicciGeometry.Cone.VolumePinching

/-!
# Ball volumes of the pointed component under `Ric ≥ −1`

For a complete Riemannian `n`-manifold `M`, `n ≥ 1`, with `Ric ≥ −1` and `p ∈ M`, the notes' `Hⁿ`
of the pointed component `PointedComponent n p` satisfies, with the model curvature
`lvbK n = −1/(n−1)` (`Ric ≥ (n−1)·lvbK n`):

* `hausdorffNotes_ball_eq` — `Hⁿ(B_s(a)) = Vol(B_s(pcVal a))` (balls of the component are balls of `M`);
* `hausdorffNotes_ball_le` — Bishop–Gromov: `Hⁿ(B_s(a)) ≤ V(n, lvbK n, s)`;
* `hausdorffNotes_ball_ge` — relative Bishop–Gromov and the noncollapsing bound `Vol(B₁(p)) ≥ v`:
  `v V(s)/V(R+2) ≤ Hⁿ(B_s(a))` for `0 < s ≤ R+2`, `d(base, a) ≤ R`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The model curvature `−1/(n−1)` (`= 0` for `n = 1`) with `Ric ≥ −1 ⇒ Ric ≥ (n−1)·lvbK n`. -/
def lvbK (n : ℕ) : ℝ := -1 / ((n : ℝ) - 1)

theorem lvbK_nonpos {n : ℕ} (hn : 1 ≤ n) : lvbK n ≤ 0 :=
  (model_curv_bounds hn (Λ := 1) zero_le_one).1

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- Balls of the pointed component are balls of `M`. -/
theorem pcVal_image_ball (p : M) (a : PointedComponent n p) (s : ℝ) :
    pcVal '' ball a s = eball (pcVal a) (ENNReal.ofReal s) := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [mem_eball']
    exact (ENNReal.lt_ofReal_iff_toReal_lt (edist_pc_ne_top a b)).2
      (by rw [← dist_pc, dist_comm]; exact mem_ball.1 hb)
  · intro hy
    have h := mem_eball'.1 hy
    have hne : edist (pcVal a) y ≠ ⊤ := ne_top_of_lt (h.trans ENNReal.ofReal_lt_top)
    have hap : edist p (pcVal a) ≠ ⊤ := by
      simpa using edist_pc_ne_top (PointedComponent.base n p) a
    have hp : edist p y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hap, hne⟩) (edist_triangle _ _ _)
    refine ⟨toPC (n := n) hp, ?_, pcVal_toPC hp⟩
    rw [mem_ball, dist_comm, dist_pc, pcVal_toPC]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hne).1 h

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `Hⁿ` of a ball of the component is the Riemannian volume of the ball of `M`. -/
theorem hausdorffNotes_ball_eq (p : M) [MeasurableSpace (PointedComponent n p)]
    [BorelSpace (PointedComponent n p)] (a : PointedComponent n p) (s : ℝ) :
    (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)) (ball a s) =
      notesVolume n M (eball (pcVal a) (ENNReal.ofReal s)) := by
  rw [hausdorffMeasureNotes_pointedComponent_apply, pcVal_image_ball]

variable [CompleteSpace M]

/-- **Bishop–Gromov upper bound on the component.** -/
theorem hausdorffNotes_ball_le (hn : 1 ≤ n) (hRic : RicciGE n M (-1)) (p : M)
    [MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)]
    (a : PointedComponent n p) {s : ℝ} (hs : 0 ≤ s) :
    (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)) (ball a s) ≤
      ENNReal.ofReal (volModel n (lvbK n) s) := by
  rw [hausdorffNotes_ball_eq]
  exact measure_eball_le_volModel_of_ricciGE_of_le hn (ricciGE_model_of_neg hn hRic)
    notesVolume_isRiemannianVolume (pcVal a) hs (Or.inl (lvbK_nonpos hn))

/-- **Relative Bishop–Gromov with the noncollapsing bound.** If `v ≤ Vol(B₁(p))`,
`d(base, a) ≤ R` and `0 < s ≤ R + 2`, then `v V(s)/V(R+2) ≤ Hⁿ(B_s(a))`. -/
theorem hausdorffNotes_ball_ge (hn : 1 ≤ n) (hRic : RicciGE n M (-1)) (p : M)
    [MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)] {v : ℝ}
    (hv : v ≤ (notesVolume n M (eball p (ENNReal.ofReal 1))).toReal)
    (a : PointedComponent n p) {R s : ℝ} (hR : dist (PointedComponent.base n p) a ≤ R)
    (hs : 0 < s) (hsR : s ≤ R + 2) :
    v * volModel n (lvbK n) s / volModel n (lvbK n) (R + 2) ≤
      ((hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)) (ball a s)).toReal := by
  have hk := lvbK_nonpos hn
  have hRic' := ricciGE_model_of_neg hn hRic
  have hR0 : 0 ≤ R := dist_nonneg.trans hR
  have hρ : 0 < R + 2 := by linarith
  have hVs := volModel_pos hn hk hs
  have hVρ := volModel_pos hn hk hρ
  rw [hausdorffNotes_ball_eq]
  have hanti := ballVolume_div_volModel_antitone hn hk hRic' (notesVolume_isRiemannianVolume (M := M))
    (pcVal a) hs hsR
  -- `B₁(p) ⊆ B_{R+2}(pcVal a)`
  have hsub : eball p (ENNReal.ofReal 1) ⊆ eball (pcVal a) (ENNReal.ofReal (R + 2)) := by
    intro y hy
    rw [mem_eball'] at hy ⊢
    have hd : edist (pcVal a) p ≤ ENNReal.ofReal R := by
      rw [edist_comm]
      have := edist_pc (PointedComponent.base n p) a
      rw [pcVal_base] at this
      rw [← this, edist_dist]
      exact ENNReal.ofReal_le_ofReal hR
    calc edist (pcVal a) y ≤ edist (pcVal a) p + edist p y := edist_triangle _ _ _
      _ < ENNReal.ofReal R + ENNReal.ofReal 1 :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hd hy
      _ ≤ ENNReal.ofReal (R + 2) := by
          rw [← ENNReal.ofReal_add hR0 zero_le_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfin : notesVolume n M (eball (pcVal a) (ENNReal.ofReal (R + 2))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_of_ricciGE_of_le hn hRic' notesVolume_isRiemannianVolume
        (pcVal a) hρ.le (Or.inl hk))
  have hvB : v ≤ ballVolume (notesVolume n M) (pcVal a) (R + 2) :=
    hv.trans (ENNReal.toReal_mono hfin (measure_mono hsub))
  have h1 : v / volModel n (lvbK n) (R + 2) ≤
      ballVolume (notesVolume n M) (pcVal a) s / volModel n (lvbK n) s :=
    (div_le_div_of_nonneg_right hvB hVρ.le).trans hanti
  have h2 : v * volModel n (lvbK n) s / volModel n (lvbK n) (R + 2) ≤
      ballVolume (notesVolume n M) (pcVal a) s := by
    rw [mul_div_right_comm]
    rw [le_div_iff₀ hVs] at h1
    exact h1
  exact h2

end Component

end RicciGeometry
