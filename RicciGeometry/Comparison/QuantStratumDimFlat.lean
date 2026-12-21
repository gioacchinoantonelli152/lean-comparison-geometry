module

public import RicciGeometry.Comparison.StratificationDefs
public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.GromovHausdorff.FlatLimit
public import RicciGeometry.GromovHausdorff.SegmentLp
public import RicciGeometry.GromovHausdorff.LimitProduct

/-!
# The flat step of the Federer dimension reduction

"Flat in `C'`".

Let `C ≃ᵢ ℝʲ × W` be a metric cone with tip `o` (`e o = (0, w₀)`) and `y ∈ C` with `(e y).2 ≠ w₀`.
* `exists_ray`: the cone ray through `y` is a unit speed geodesic `γ : [0, ∞) → C`, `γ 0 = o`,
  `γ t = y`;
* `exists_flat_embedding`: its `W`-component has constant speed `c > 0`, which gives an
  isometric embedding `F` of a ball of radius `c t` of `ℝʲ × ℝ` into `C` with `F 0 = y`;
* `exists_isometry_of_flat_blowup`: every blow-up of `C` at `y` along radii `s_j → 0` receives an
  isometric copy of `ℝ^{j+1}` through its base point.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal NNReal Topology

universe w

namespace RicciGeometry

open IntermediateCurvature MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The cone ray through a point `y ≠ o` of a metric cone with tip `o`. -/
theorem exists_ray {C Z : Type w} [MetricSpace C] [MetricSpace Z] (ψ : C ≃ᵢ MetricCone Z) {o y : C}
    (hψ : ψ o = MetricCone.tip) (hyo : y ≠ o) :
    ∃ (t : ℝ) (γ : ℝ → C), 0 < t ∧ γ 0 = o ∧ γ t = y ∧
      ∀ a ≥ 0, ∀ b ≥ 0, dist (γ a) (γ b) = |a - b| := by
  have hne : ψ y ≠ MetricCone.tip := fun h ↦ hyo (ψ.injective (h.trans hψ.symm))
  rcases MetricCone.eq_tip_or_exists_mk (ψ y) with h | ⟨t, z, hz⟩
  · exact absurd h hne
  have ht : 0 < t := by
    rcases eq_or_ne t 0 with h0 | h0
    · exact absurd (by rw [hz, h0, MetricCone.mk_zero]) hne
    · exact pos_iff_ne_zero.2 h0
  refine ⟨t, fun a ↦ ψ.symm (MetricCone.mk a.toNNReal z), by exact_mod_cast ht, ?_, ?_, ?_⟩
  · simp only [Real.toNNReal_zero, MetricCone.mk_zero]
    exact (ψ.symm_apply_eq.2 hψ.symm)
  · simp only [Real.toNNReal_coe]
    rw [← hz]
    exact ψ.symm_apply_apply y
  · intro a ha b hb
    rw [ψ.symm.dist_eq, MetricCone.dist_mk_mk_same, Real.coe_toNNReal _ ha,
      Real.coe_toNNReal _ hb]

/-- **The flat slab** (E2 applied to the cone ray). -/
theorem exists_flat_embedding {C : Type w} [MetricSpace C] {o : C} {j : ℕ} {W : Type w}
    [MetricSpace W] (e : C ≃ᵢ WithLp 2 ((𝔼 j) × W)) {w₀ : W}
    (he : e o = WithLp.toLp 2 (0, w₀)) {Z : Type w} [MetricSpace Z] (ψ : C ≃ᵢ MetricCone Z)
    (hψ : ψ o = MetricCone.tip) {y : C} (hy : (e y).snd ≠ w₀) :
    ∃ (R : ℝ) (F : WithLp 2 ((𝔼 j) × ℝ) → C), 0 < R ∧ F 0 = y ∧
      ∀ p q, dist p 0 ≤ R → dist q 0 ≤ R → dist (F p) (F q) = dist p q := by
  have hyo : y ≠ o := fun h ↦ hy (by rw [h, he]; rfl)
  obtain ⟨t, γ, ht, hγ0, hγt, hγd⟩ := exists_ray ψ hψ hyo
  have hseg : ∀ s ∈ Icc (0 : ℝ) (2 * t), ∀ u ∈ Icc (0 : ℝ) (2 * t),
      dist (e (γ s)) (e (γ u)) = |s - u| := fun s hs u hu ↦ by
    rw [e.dist_eq, hγd _ hs.1 _ hu.1]
  obtain ⟨c, hc0, hc1, hcd⟩ := exists_const_speed_of_isSegment
    (γ := fun a ↦ e (γ a)) (a := 0) (b := 2 * t) hseg (by linarith)
  have hcpos : 0 < c := by
    refine hc0.lt_of_ne fun h0 ↦ hy ?_
    have := (hcd 0 ⟨le_rfl, by linarith⟩ t ⟨ht.le, by linarith⟩).1
    rw [← h0, zero_mul, dist_eq_zero, hγ0, hγt, he] at this
    exact this.symm
  set a₀ : 𝔼 j := (e y).fst with ha₀
  let F : WithLp 2 ((𝔼 j) × ℝ) → C := fun p ↦
    e.symm (WithLp.toLp 2 (a₀ + p.fst, (e (γ (t + p.snd / c))).snd))
  have hsnd : ∀ p : WithLp 2 ((𝔼 j) × ℝ), dist p 0 ≤ c * t → t + p.snd / c ∈ Icc (0 : ℝ) (2 * t) := by
    intro p hp
    have h2 : dist p.snd 0 ≤ dist p 0 := by
      have := withLp_dist_sq p 0
      have h3 : dist p.snd (0 : WithLp 2 ((𝔼 j) × ℝ)).snd ^ 2 ≤ dist p 0 ^ 2 := by
        rw [this]; nlinarith [sq_nonneg (dist p.fst (0 : WithLp 2 ((𝔼 j) × ℝ)).fst)]
      exact le_of_sq_le_sq (by simpa using h3) dist_nonneg
    rw [Real.dist_eq, sub_zero] at h2
    have h4 : |p.snd| ≤ c * t := by simpa [sub_zero] using h2.trans hp
    have h5 := abs_le.1 h4
    constructor
    · have : -t ≤ p.snd / c := by rw [le_div_iff₀ hcpos]; linarith
      linarith
    · have : p.snd / c ≤ t := by rw [div_le_iff₀ hcpos]; linarith
      linarith
  refine ⟨c * t, F, mul_pos hcpos ht, ?_, fun p q hp hq ↦ ?_⟩
  · simp only [F]
    have : (e (γ (t + (0 : WithLp 2 ((𝔼 j) × ℝ)).snd / c))) = e y := by
      simp [hγt]
    rw [this]
    exact e.symm_apply_eq.2 (WithLp.ofLp_injective 2 (Prod.ext (by simp [ha₀]) rfl))
  · simp only [F]
    rw [e.symm.dist_eq]
    have h1 : dist (WithLp.toLp 2 (a₀ + p.fst, (e (γ (t + p.snd / c))).snd) :
        WithLp 2 ((𝔼 j) × W)).fst (WithLp.toLp 2 (a₀ + q.fst, (e (γ (t + q.snd / c))).snd) :
        WithLp 2 ((𝔼 j) × W)).fst = dist p.fst q.fst := dist_add_left _ _ _
    have h2 : dist (WithLp.toLp 2 (a₀ + p.fst, (e (γ (t + p.snd / c))).snd) :
        WithLp 2 ((𝔼 j) × W)).snd (WithLp.toLp 2 (a₀ + q.fst, (e (γ (t + q.snd / c))).snd) :
        WithLp 2 ((𝔼 j) × W)).snd = dist p.snd q.snd := by
      show dist (e (γ (t + p.snd / c))).snd (e (γ (t + q.snd / c))).snd = dist p.snd q.snd
      rw [(hcd _ (hsnd p hp) _ (hsnd q hq)).1, Real.dist_eq,
        add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hcpos]
      field_simp
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [withLp_dist_sq, withLp_dist_sq, h1, h2]

/-- **E1 applied to the flat slab**: every blow-up `(C, s_j⁻¹ d, y) → (C', o')` of the cone `C` at
a point `y` off the spine receives an isometric copy of `ℝ^{j+1}` through `o'`. -/
theorem exists_isometry_of_flat_blowup {C : Type w} [MetricSpace C] [ProperSpace C] {o : C}
    {j : ℕ} {W : Type w} [MetricSpace W] (e : C ≃ᵢ WithLp 2 ((𝔼 j) × W)) {w₀ : W}
    (he : e o = WithLp.toLp 2 (0, w₀)) {Z : Type w} [MetricSpace Z] (ψ : C ≃ᵢ MetricCone Z)
    (hψ : ψ o = MetricCone.tip) {y : C} (hy : (e y).snd ≠ w₀) {C' : Type w} [MetricSpace C']
    [ProperSpace C'] {o' : C'} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0))
    (hconv : PointedGHConverges (fun i ↦ toRescaled (s i) y) o') :
    ∃ g : (𝔼 (j + 1)) → C', Isometry g ∧ g 0 = o' := by
  obtain ⟨R, F, hR, hF0, hFd⟩ := exists_flat_embedding e he ψ hψ hy
  let Φ : (𝔼 (j + 1)) ≃ᵢ WithLp 2 ((𝔼 j) × ℝ) := (euclideanAddIsometryEquiv j 1).trans
    (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) isometryEquivEuclideanOne)
  let ι : ∀ i, (𝔼 (j + 1)) → Rescaled (s i) C := fun i z ↦
    toRescaled (s i) (F (Φ (s i • z) - Φ 0))
  have hnorm : ∀ i (z : 𝔼 (j + 1)), dist (Φ (s i • z) - Φ 0) 0 = s i * ‖z‖ := fun i z ↦ by
    rw [dist_zero_right, ← dist_eq_norm, Φ.dist_eq, dist_eq_norm, sub_zero, norm_smul,
      Real.norm_of_nonneg (hs i).le]
  have hinv : Tendsto (fun i ↦ (s i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hs⟩)
  have hRt : Tendsto (fun i ↦ R / s i) atTop atTop := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop hR
  have hι : ∀ i, DistortionLE (ι i) (closedBall 0 (R / s i)) 0 := by
    intro i z hz z' hz'
    have hz1 : dist (Φ (s i • z) - Φ 0) 0 ≤ R := by
      rw [hnorm]
      have := mem_closedBall_zero_iff.1 hz
      calc s i * ‖z‖ ≤ s i * (R / s i) := mul_le_mul_of_nonneg_left this (hs i).le
        _ = R := by have hsi := (hs i).ne'; field_simp
    have hz2 : dist (Φ (s i • z') - Φ 0) 0 ≤ R := by
      rw [hnorm]
      have := mem_closedBall_zero_iff.1 hz'
      calc s i * ‖z'‖ ≤ s i * (R / s i) := mul_le_mul_of_nonneg_left this (hs i).le
        _ = R := by have hsi := (hs i).ne'; field_simp
    have : dist (ι i z) (ι i z') = dist z z' := by
      simp only [ι]
      rw [dist_toRescaled (hs i), hFd _ _ hz1 hz2, dist_sub_right, Φ.dist_eq, dist_eq_norm,
        dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hs i).le, ← mul_assoc,
        inv_mul_cancel₀ (hs i).ne', one_mul]
    rw [this, sub_self, abs_zero]
  obtain ⟨g, hg0, hg⟩ := exists_isometry_of_pointedGHCloseConverges hconv.pointedGHCloseConverges
    (R := fun i ↦ R / s i) (η := fun _ ↦ 0) ι
    (Eventually.of_forall fun i ↦ (div_pos hR (hs i)).le) (Eventually.of_forall hι)
    tendsto_const_nhds hRt (tendsto_const_nhds.congr fun i ↦ by
      simp only [ι, smul_zero, sub_self, hF0, dist_self])
  exact ⟨g, hg, hg0⟩

end RicciGeometry
