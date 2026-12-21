module

public import RicciGeometry.Comparison.ModelBall

/-!
# Volume of the model ball (Bishop–Gromov rigidity)

* `measure_eball_eq_volModel_of_isModelBall` — `IsModelBall κ R p L` gives
  `μ(B_R(p)) = v(m + 1, κ, R)` (polar formula with `polarDensity = sn^m`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- In a model ball the polar density is `sn_κ^m` (for `sn_κ > 0` on `(0, R)`). -/
theorem polarDensity_eq_sn_pow_of_isModelBall [CompleteSpace M] [ConnectedSpace M] {κ R : ℝ}
    (hL : IsOrthonormalCoord p L) (hM : IsModelBall κ R p L)
    (hsn : ∀ t ∈ Ioo 0 R, 0 < sn κ t) {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo 0 R) : polarDensity p L θ t = sn κ t ^ m := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hθ' : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  obtain ⟨f, hf⟩ := exists_orthonormal_frame' (E := 𝔼 (m + 1)) finrank_euclideanSpace_fin p hθ'
  set w : Fin m → 𝔼 (m + 1) := fun i ↦ f i.succ with hwdef
  have hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
      if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.mp f.orthonormal i.succ j.succ
    simpa [Fin.succ_inj] using this
  have hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (w i) = 0 := by
    intro i
    have := orthonormal_iff_ite.mp f.orthonormal 0 i.succ
    rw [hf] at this
    simpa [(Fin.succ_ne_zero i).symm] using this
  rw [polarDensity_eq_jacobiDensity hL (rfl : m + 1 = m + 1) hθ hw hwθ ht.1]
  have hmem : t • θ ∈ ball (0 : 𝔼 (m + 1)) R := by
    rw [mem_ball_zero_iff, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have htθ : t • θ ≠ 0 := smul_ne_zero ht0 (norm_pos_iff.mp (by rw [hθ]; exact one_pos))
  have hn : ‖t • θ‖ = t := by rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
  have hentry : ∀ i j, jacobiGramUnitEntry (E := 𝔼 (m + 1)) p (L θ) (w i) (w j) t =
      modelPolarInner κ (t • θ) (L.symm (w i)) (L.symm (w j)) := by
    intro i j
    have key : ∀ u : 𝔼 (m + 1), u = L (t • θ) →
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p u)) _
          (dExp (E := 𝔼 (m + 1)) p u (L (L.symm (w i))))
          (dExp (E := 𝔼 (m + 1)) p u (L (L.symm (w j)))) =
            modelPolarInner κ (t • θ) (L.symm (w i)) (L.symm (w j)) := by
      rintro u rfl
      exact hM.metric _ hmem _ _
    have h := key (t • L θ) (map_smul L t θ).symm
    rwa [L.apply_symm_apply, L.apply_symm_apply] at h
  have horth : ∀ i, ⟪L.symm (w i), θ⟫ = 0 := by
    intro i
    have h1 := hL θ (L.symm (w i))
    rw [L.apply_symm_apply] at h1
    rw [real_inner_comm]
    exact h1.symm.trans (hwθ i)
  have hmp : ∀ i j, modelPolarInner κ (t • θ) (L.symm (w i)) (L.symm (w j)) =
      (sn κ t / t) ^ 2 * (if i = j then 1 else 0) := by
    intro i j
    have h1 := hL (L.symm (w i)) (L.symm (w j))
    rw [L.apply_symm_apply, L.apply_symm_apply] at h1
    have h2 : ⟪L.symm (w i), L.symm (w j)⟫ = if i = j then 1 else 0 := by
      rw [← h1]; exact hw i j
    simp only [modelPolarInner, htθ, ↓reduceIte]
    rw [hn, real_inner_smul_right, real_inner_smul_right, horth i, horth j, h2]
    ring
  have hG : jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t =
      (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    rw [jacobiGram_eq_smul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h3 : jacobiGramUnit (E := 𝔼 (m + 1)) p (L θ) w t i j =
        (sn κ t / t) ^ 2 * (if i = j then 1 else 0) := by
      show jacobiGramUnitEntry (E := 𝔼 (m + 1)) p (L θ) (w i) (w j) t = _
      rw [hentry, hmp]
    rw [h3, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp; field_simp
    · simp [hij]
  rw [jacobiDensity, hG, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    show (sn κ t ^ 2) ^ m = (sn κ t ^ m) ^ 2 by ring]
  exact Real.sqrt_sq (pow_nonneg (hsn t ht).le _)

/-- **Volume of the model ball.** If `(B_R(p), g)` is a model ball for `κ` (`IsModelBall`) with
`R ≤ π / √κ` when `κ > 0`, then `μ(B_R(p)) = v(m + 1, κ, R)`. -/
theorem measure_eball_eq_volModel_of_isModelBall [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ)
    {κ R : ℝ} (hL : IsOrthonormalCoord p L) (hR : 0 ≤ R) (hκ : κ ≤ 0 ∨ R ≤ π / √κ)
    (hM : IsModelBall κ R p L) :
    μ (eball p (ENNReal.ofReal R)) = ENNReal.ofReal (volModel (m + 1) κ R) := by
  have hsn : ∀ t ∈ Ioo 0 R, 0 < sn κ t := by
    intro t ht
    by_cases hκ0 : κ ≤ 0
    · exact sn_pos_of_nonpos hκ0 ht.1
    · rcases hκ with h | h
      · exact absurd h hκ0
      · exact sn_pos_of_lt (not_le.mp hκ0) ht.1 (ht.2.trans_le h)
  have hsn0 : ∀ t ∈ Ioo 0 R, 0 ≤ sn κ t ^ m := fun t ht ↦ pow_nonneg (hsn t ht).le _
  have hθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ‖(θ : 𝔼 (m + 1))‖ = 1 := fun θ ↦ by simp
  have htrunc : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, truncCutTime p (L θ) R = R := fun θ ↦ by
    rw [truncCutTime, min_eq_right (hM.cutTime_ge θ (hθ θ)), ENNReal.toReal_ofReal hR]
  rw [measure_eball_eq_polar' hμ hL R]
  calc ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        ENNReal.ofReal (polarDensity p L θ t)) ∂(volume : Measure (𝔼 (m + 1))).toSphere
      = ∫⁻ _θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 R, ENNReal.ofReal (sn κ t ^ m))
          ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        refine lintegral_congr fun θ ↦ ?_
        rw [htrunc θ]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [polarDensity_eq_sn_pow_of_isModelBall hL hM hsn (hθ θ) ht]
    _ = ENNReal.ofReal (volModel (m + 1) κ R) := by
        rw [lintegral_const, toSphere_univ_eq,
          lintegral_Ioo_ofReal_eq (f := fun t ↦ sn κ t ^ m) ((continuous_sn κ).pow m) hR hsn0,
          volModel, Nat.add_sub_cancel,
          ENNReal.ofReal_mul (sphereArea_pos (Nat.add_one_pos m)).le, mul_comm]

end RicciGeometry
