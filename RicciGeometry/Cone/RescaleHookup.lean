module

public import RicciGeometry.Cone.RescaleManifold
public import RicciGeometry.Measure.Prop65
public import RicciGeometry.GromovHausdorff.ConvergenceGluing

/-!
# Hookup of `IntermediateCurvature.Rescale` with pointed components

Single-manifold lemmas showing that
the tangent cone of a noncollapsed Ricci limit is again a noncollapsed Ricci limit, through the
manifolds `M' = Rescale s⁻¹ M`.

* `ricciGE_rescale_inv_neg_one` — `Ric ≥ −1` passes to `Rescale s⁻¹ M` for `0 < s ≤ 1`;
* `notesVolume_rescale` — `notesVolume n (Rescale c M) = cⁿ · notesVolume n M` (transported),
  without connectedness (Hausdorff measure under a scaling of the metric);
* `ballVolume_notesVolume_rescale` — the unit ball of `Rescale s⁻¹ M` has volume `s⁻ⁿ |B_s(x)|`;
* `notesVolume_rescale_ball_ge` — the uniform lower bound `v' = V(n,0,1) v / V(n,−1,D)` for the
  notes volume of the unit ball of `Rescale s⁻¹ M` at `x`, from `|B_1(p)| ≥ v` (relative
  Bishop–Gromov);
* `rescaleComponentEquiv` — `PointedComponent n (toRescale s⁻¹ (pcVal q)) ≃ᵢ
  Rescaled s (PointedComponent n p)`, sending the base point to `toRescaled s q`;
* `PointedGHCloseConverges.of_rescaleComponent`, `PointedGHConverges.of_rescaleComponent` —
  transfer of pointed convergence along these isometries (sequence form).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanRH (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Volume

variable {n : ℕ} {M : Type u} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The Hausdorff measure of a rescaled extended metric space. -/
theorem hausdorffMeasure_rescale {c : ℝ} [Fact (0 < c)] (A : Set (Rescale c M)) :
    μH[(n : ℝ)] A = ENNReal.ofReal c ^ n * μH[(n : ℝ)] (toRescale c ⁻¹' A) := by
  have hc : 0 < c := Fact.out
  have hf : LipschitzWith c.toNNReal (toRescale c : M → Rescale c M) :=
    fun x y ↦ by
      rw [edist_toRescale]; exact le_of_eq rfl
  have hg : LipschitzWith c⁻¹.toNNReal (ofRescale : Rescale c M → M) :=
    fun x y ↦ by
      have : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
      change edist (ofRescale x) (ofRescale y) ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c *
        edist (ofRescale x) (ofRescale y))
      rw [← mul_assoc, this, one_mul]
  have himg : toRescale c '' (toRescale c ⁻¹' A) = A :=
    (toRescale_bijective (c := c) (M := M)).2.image_preimage A
  have hpre : ofRescale '' A = toRescale c ⁻¹' A := by
    ext x
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact hy, fun hx ↦ ⟨toRescale c x, hx, rfl⟩⟩
  have h1 := hf.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n) (toRescale c ⁻¹' A)
  have h2 := hg.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n) A
  rw [himg] at h1
  rw [hpre] at h2
  simp only [ENNReal.rpow_natCast] at h1 h2
  have hK : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c := rfl
  have hK' : ((c⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c⁻¹ := rfl
  rw [hK] at h1
  rw [hK'] at h2
  refine le_antisymm h1 ?_
  have hone : ENNReal.ofReal c ^ n * ENNReal.ofReal c⁻¹ ^ n = 1 := by
    rw [← mul_pow, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
      one_pow]
  calc ENNReal.ofReal c ^ n * μH[(n : ℝ)] (toRescale c ⁻¹' A)
      ≤ ENNReal.ofReal c ^ n * (ENNReal.ofReal c⁻¹ ^ n * μH[(n : ℝ)] A) := by gcongr
    _ = μH[(n : ℝ)] A := by rw [← mul_assoc, hone, one_mul]

end Volume

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Curvature**: `Ric ≥ −1` on `M` gives `Ric ≥ −1` on `Rescale s⁻¹ M` for `0 < s ≤ 1`
(`Ric ≥ −s²` by `ricciGE_rescale_iff`, then monotonicity). -/
theorem ricciGE_rescale_inv_neg_one {s : ℝ} (hs1 : s ≤ 1) [Fact (0 < s⁻¹)]
    (h : RicciGE n M (-1)) : RicciGE n (Rescale s⁻¹ M) (-1) := by
  have hs : 0 < s := inv_pos.1 Fact.out
  have h2 := (ricciGE_rescale_iff (n := n) (M := M) (c := s⁻¹) (-1)).2 h
  have hle : (-1 : ℝ) ≤ -1 / s⁻¹ ^ 2 := by
    rw [inv_pow, div_inv_eq_mul]
    nlinarith [sq_nonneg s, mul_pos hs hs]
  exact fun x e v ↦ (mul_le_mul_of_nonneg_right hle (by positivity)).trans (h2 x e v)

variable [MeasurableSpace M] [BorelSpace M]

/-- **Scaling of the notes' volume**: `Hⁿ_{c d} = cⁿ Hⁿ_d`, i.e. `notesVolume n (Rescale c M)` is the
transported measure `rescaleMeasure n c (notesVolume n M)`. No connectedness is needed (this is
the identification that `eq_notesVolume_of_isRiemannianVolume` gives on connected `M`). -/
theorem notesVolume_rescale {c : ℝ} [Fact (0 < c)] :
    notesVolume n (Rescale c M) = rescaleMeasure n c (notesVolume n M) := by
  ext A hA
  rw [rescaleMeasure_apply _ hA, notesVolume_eq_euclideanHausdorffMeasure,
    notesVolume_eq_euclideanHausdorffMeasure, Measure.euclideanHausdorffMeasure_def,
    Measure.euclideanHausdorffMeasure_def]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [hausdorffMeasure_rescale, ENNReal.ofReal_pow (Fact.out : 0 < c).le, mul_left_comm]

/-- The unit ball of `Rescale s⁻¹ M` has notes volume `s⁻ⁿ |B_s(x)|`. -/
theorem ballVolume_notesVolume_rescale {s : ℝ} (hs : 0 < s) [Fact (0 < s⁻¹)] (x : M) :
    ballVolume (notesVolume n (Rescale s⁻¹ M)) (toRescale s⁻¹ x) 1 =
      (s⁻¹) ^ n * ballVolume (notesVolume n M) x s := by
  rw [notesVolume_rescale, rescale_ballVolume hs, mul_one]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Noncollapsing of the rescaled unit ball** (relative Bishop–Gromov). If `Ric ≥ −1`,
`|B_1(p)| ≥ v` and `d(x, p) + 1 ≤ D`, then for `0 < s ≤ 1` the unit ball of `Rescale s⁻¹ M` at `x`
has notes volume at least `V(n, 0, 1) v / V(n, −1, D)`. -/
theorem notesVolume_rescale_ball_ge (hn : 1 ≤ n) (hRic : RicciGE n M (-1)) {p x : M} {v D s : ℝ}
    (hv : v ≤ (notesVolume n M (eball p (ENNReal.ofReal 1))).toReal) (hfin : edist x p ≠ ⊤)
    (hD : (edist x p).toReal + 1 ≤ D) (hs : 0 < s) (hs1 : s ≤ 1) [Fact (0 < s⁻¹)] :
    volModel n 0 1 * v / volModel n (-1) D ≤
      (notesVolume n (Rescale s⁻¹ M) (eball (toRescale s⁻¹ x) (ENNReal.ofReal 1))).toReal := by
  have hsD : s ≤ D := by
    have : 0 ≤ (edist x p).toReal := ENNReal.toReal_nonneg
    linarith
  have h := noncollapsed_of_bg hn (ricciGE_normalize hn hRic) isRiemannianVolume_notesVolume
    (p := p) (x := x) hv hfin hD hs hsD
  have h2 := ballVolume_notesVolume_rescale (n := n) (M := M) hs x
  rw [ballVolume] at h2
  rw [h2, inv_pow, ← div_eq_inv_mul]
  exact h

/-- The constant `V(n, 0, 1) v / V(n, −1, D)` of `notesVolume_rescale_ball_ge` is positive. -/
theorem noncollapse_const_pos (hn : 1 ≤ n) {v D : ℝ} (hv : 0 < v) (hD : 0 < D) :
    0 < volModel n 0 1 * v / volModel n (-1) D :=
  div_pos (mul_pos (volModel_pos hn (le_refl (0 : ℝ)) one_pos) hv)
    (volModel_pos hn (by norm_num) hD)

end Single

/-! ### The component of the rescaled manifold -/

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

theorem edist_ne_top_of_toRescale {c : ℝ} [Fact (0 < c)] {x y : M}
    (h : edist (toRescale c x) (toRescale c y) ≠ ⊤) : edist x y ≠ ⊤ := fun h' ↦ by
  rw [edist_toRescale, h', ENNReal.mul_top ofReal_ne_zero] at h
  exact h rfl

/-- **Component isometry** (N2 (d)). For `q` in the component of `p` and `s > 0`, the pointed
component of `(M, s⁻² g)` at `q` is isometric to `(PointedComponent n p, s⁻¹ d)`, and the base point
corresponds to `q` (`rescaleComponentEquiv_base`). -/
def rescaleComponentEquiv {p : M} (q : PointedComponent n p) {s : ℝ} (hs : 0 < s)
    [Fact (0 < s⁻¹)] :
    PointedComponent n (toRescale s⁻¹ (pcVal q)) ≃ᵢ Rescaled s (PointedComponent n p) where
  toFun a := toRescaled s (toPC (n := n) (p := p) (x := ofRescale (pcVal a)) (by
    have h1 : edist (pcVal q) (ofRescale (pcVal a)) ≠ ⊤ :=
      edist_ne_top_of_toRescale (c := s⁻¹) (by
        simpa using edist_pc_ne_top (PointedComponent.base n (toRescale s⁻¹ (pcVal q))) a)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨edist_pc_ne_top (PointedComponent.base n p) q, h1⟩) (edist_triangle _ _ _)))
  invFun b := toPC (n := n) (p := toRescale s⁻¹ (pcVal q)) (x := rsVal b)
    (edist_rsVal_ne_top (toRescaled s q) b)
  left_inv a := rfl
  right_inv b := rfl
  isometry_toFun := Isometry.of_dist_eq fun a a' ↦ by
    rw [dist_rsVal hs, dist_pc]
    rfl

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem rescaleComponentEquiv_base {p : M} (q : PointedComponent n p) {s : ℝ} (hs : 0 < s)
    [Fact (0 < s⁻¹)] :
    rescaleComponentEquiv q hs (PointedComponent.base n (toRescale s⁻¹ (pcVal q))) =
      toRescaled s q := rfl

end Component

/-! ### Transfer of pointed convergence -/

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)]
  {p : ∀ i, M i} {q : ∀ i, PointedComponent n (p i)} {s : ℕ → ℝ} [hF : ∀ i, Fact (0 < (s i)⁻¹)]

omit [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)] in
/-- **Weak convergence along the component isometries.** If
`(Rescaled (s i) (PointedComponent n (p i)), q i) → (Y, b)` weakly, then the pointed components of
`Rescale (s i)⁻¹ (M i)` at `toRescale (s i)⁻¹ (pcVal (q i))` converge weakly to `(Y, b)`. -/
theorem pointedGHCloseConverges_of_rescaleComponent (hs : ∀ i, 0 < s i) {Y : Type v}
    [MetricSpace Y] {b : Y}
    (h : PointedGHCloseConverges (X := fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
      (fun i ↦ toRescaled (s i) (q i)) b) :
    PointedGHCloseConverges
      (X := fun i ↦ PointedComponent n (toRescale (s i)⁻¹ (pcVal (q i))))
      (fun i ↦ PointedComponent.base n (toRescale (s i)⁻¹ (pcVal (q i)))) b := by
  have := h.of_scale one_pos (fun i ↦ rescaleComponentEquiv (q i) (hs i))
    (fun i ↦ (rescaleComponentEquiv (q i) (hs i)).surjective)
    (fun i x y ↦ by rw [one_mul]; exact ((rescaleComponentEquiv (q i) (hs i)).dist_eq x y).symm)
    id Function.surjective_id (fun x y ↦ by simp)
    (fun i ↦ PointedComponent.base n (toRescale (s i)⁻¹ (pcVal (q i)))) (fun i ↦ rfl)
  simpa using this

omit [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)] in
/-- Strong (Definition 9.6) version of `pointedGHCloseConverges_of_rescaleComponent`. -/
theorem pointedGHConverges_of_rescaleComponent [∀ i, CompleteSpace (M i)] (hs : ∀ i, 0 < s i)
    {Y : Type v} [MetricSpace Y] [ProperSpace Y] {b : Y}
    (h : PointedGHCloseConverges (X := fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
      (fun i ↦ toRescaled (s i) (q i)) b) :
    PointedGHConverges
      (X := fun i ↦ PointedComponent n (toRescale (s i)⁻¹ (pcVal (q i))))
      (fun i ↦ PointedComponent.base n (toRescale (s i)⁻¹ (pcVal (q i)))) b :=
  (pointedGHCloseConverges_of_rescaleComponent hs h).pointedGHConverges

/-- The instance package of `IsNCRicciLimit` holds on `Rescale (s i)⁻¹ (M i)`. -/
example [∀ i, CompleteSpace (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] (i : ℕ)
    (_hn : n = n) :
    Nonempty (ChartedSpace (𝔼 n) (Rescale (s i)⁻¹ (M i))) ∧
    Nonempty (IsManifold 𝓘(ℝ, 𝔼 n) ∞ (Rescale (s i)⁻¹ (M i))) ∧
    Nonempty (RiemannianBundle (fun x : Rescale (s i)⁻¹ (M i) ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)) ∧
    Nonempty (IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : Rescale (s i)⁻¹ (M i) ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)) ∧
    Nonempty (IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (Rescale (s i)⁻¹ (M i))) ∧
    Nonempty (CompleteSpace (Rescale (s i)⁻¹ (M i))) ∧
    Nonempty (MeasurableSpace (Rescale (s i)⁻¹ (M i))) ∧
    Nonempty (BorelSpace (Rescale (s i)⁻¹ (M i))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end Sequence

end RicciGeometry
