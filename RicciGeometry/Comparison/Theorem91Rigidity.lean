module

public import RicciGeometry.Comparison.Theorem91RigidityAux
public import RicciGeometry.Comparison.HessianComparisonUpper

/-!
# Theorem 9.1, rigidity clause

Lecture notes, Theorem 9.1 (Hessian comparison), p. 50: "If equality holds above on some
`B_R(p) ∖ {p} ⊂ U_p ∩ B_{T_k}(p) ∖ {p}`, then `(B_R(p), g) ≃ (B_R(o), dr² + sn_k²(r) g_{S^{n-1}})`."

* `hessian_rigidity`: if `B_R(p) ∖ {p} ⊂ U_p ∩ B_{T_k}(p)` and
  `∇²r = (cs_k/sn_k)(r)(g − dr ⊗ dr)` (as quadratic forms) on `B_R(p) ∖ {p}`, then for every
  orthonormal coordinate system `L` at `p`, `IsModelBall k R p L`.
  No curvature hypothesis is needed: the Hessian equality along the Jacobi fields gives `G′ = 2 (cs/sn) G`
  directly, hence `G = sn²`.
* `hessian_rigidity_of_sect_ge`, `hessian_rigidity_of_sect_le`: the same under the hypotheses of
  the two comparison statements (`hessianComparison_le`, `hessianComparison_ge`), which are not used.

Reading of "`≃`": `IsModelBall`: `exp_p ∘ L` is a Riemannian isometry from the model
ball onto `B_R(p)` with no cut points before `R`. Hypothesis `[ConnectedSpace M]` as in the
comparison statements. The equality is read as an equality of quadratic forms
(`⟨∇²r v, v⟩ = (cs_k/sn_k)(|v|² − ⟨∇r, v⟩²)`), like the comparison statements.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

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

/-- **Theorem 9.1, rigidity clause.** Let `(Mⁿ, g)`, `n = m + 1`, be complete and connected,
`k ∈ ℝ`, `p ∈ M`, `r = d(p, ·)`, `R ∈ ℝ`. Assume `B_R(p) ∖ {p} ⊂ U_p ∩ B_{T_k}(p)` and that
`∇²r = (cs_k/sn_k)(r)(g − dr ⊗ dr)` as quadratic forms on `B_R(p) ∖ {p}`. Then
`(B_R(p), g) ≃ (B_R(o), dr² + sn_k²(r) g_{S^{n-1}})`, i.e. `IsModelBall k R p L` for every
orthonormal coordinate system `L` at `p`. -/
theorem hessian_rigidity [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (hB : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
        (k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)))
    (hEq : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) =
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) :
    IsModelBall k R p L := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hcut : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal R ≤ cutTime p (L θ) := fun θ hθ ↦
    le_cutTime_of_ball_subset (fun x hx hxp ↦ (hB x hx hxp).1) ((hL.tnorm θ).trans hθ)
  refine isModelBall_of_cutTime_of_jacobiGram hL hcut ?_
  intro θ hθ w hw hwθ t ht
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have ht0 : 0 < t := ht.1
  have hmem : (t • L θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
    rw [smul_mem_segInt_iff ht0]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans ht.2)).mpr ht.2) (hcut θ hθ)
  -- ray data at every time `s ∈ (0, R)`
  have hray : ∀ s ∈ Ioo 0 R, ∀ b : 𝔼 (m + 1),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) b = 0 →
      deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p (L θ) b b) s =
        2 * (cs k s / sn k s) * jacobiGramEntry (E := 𝔼 (m + 1)) p (L θ) b b s := by
    intro s hs b hb
    have hs0 : 0 < s := hs.1
    have hsm : (s • L θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
      rw [smul_mem_segInt_iff hs0]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hs.2)).mpr hs.2) (hcut θ hθ)
    obtain ⟨hU, hne, hgr, hperp⟩ := ray_data hu hs0 hsm (τ := s) ⟨hs0, le_rfl⟩
    have hed : edist p (expMap (E := 𝔼 (m + 1)) p (s • L θ : 𝔼 (m + 1))) = ENNReal.ofReal s := by
      rw [segInt_subset_segDom hsm, tnorm_unit_smul p hu hs0.le]
    have hdist : distFn p (expMap (E := 𝔼 (m + 1)) p (s • L θ : 𝔼 (m + 1))) = s := by
      rw [distFn, hed, ENNReal.toReal_ofReal hs0.le]
    have hlt : edist p (expMap (E := 𝔼 (m + 1)) p (s • L θ : 𝔼 (m + 1))) <
        ENNReal.ofReal R := by
      rw [hed]; exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hs.2)).mpr hs.2
    have h1 := hEq _ hlt hne (jacobiVec (E := 𝔼 (m + 1)) p (L θ) b s)
    rw [hdist] at h1
    exact deriv_gram_eq_of_hess_eq hu hs0 hsm hb rfl rfl h1.symm
  -- positivity of `sn_k` on `(0, R)`
  have hsn : ∀ s ∈ Ioo 0 R, 0 < sn k s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hsm : (s • L θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
      rw [smul_mem_segInt_iff hs0]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hs.2)).mpr hs.2) (hcut θ hθ)
    obtain ⟨hU, hne, -, -⟩ := ray_data hu hs0 hsm (τ := s) ⟨hs0, le_rfl⟩
    have hed : edist p (expMap (E := 𝔼 (m + 1)) p (s • L θ : 𝔼 (m + 1))) = ENNReal.ofReal s := by
      rw [segInt_subset_segDom hsm, tnorm_unit_smul p hu hs0.le]
    have hlt : edist p (expMap (E := 𝔼 (m + 1)) p (s • L θ : 𝔼 (m + 1))) <
        ENNReal.ofReal R := by
      rw [hed]; exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hs.2)).mpr hs.2
    exact sn_pos_of_edist_lt hed (hB _ hlt hne).2 s ⟨hs0, le_rfl⟩
  -- the Gram matrix equation `G′ = 2 (cs/sn) G` by polarization
  have hG' : ∀ s ∈ Ioo 0 R, ∀ i j, jacobiGramDeriv (E := 𝔼 (m + 1)) p (L θ) w s i j =
      2 * (cs k s / sn k s) * jacobiGram (E := 𝔼 (m + 1)) p (L θ) w s i j := by
    intro s hs i j
    have hsum : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (w i + (1 : ℝ) • w j) = 0 := by
      rw [one_smul]
      exact (@inner_add_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ _ (L θ) (w i) (w j)).trans
        (by rw [hwθ i, hwθ j, add_zero])
    have h0 := hray s hs _ hsum
    have h1 := hray s hs (w i) (hwθ i)
    have h2 := hray s hs (w j) (hwθ j)
    rw [deriv_jacobiGramEntry_expand, jacobiGramEntry_expand] at h0
    simp only [jacobiGramDeriv, jacobiGram, Matrix.of_apply]
    nlinarith [h0, h1, h2]
  by_cases hR : 0 < R
  · exact jacobiGram_eq_of_gramDeriv_eq hw hR (fun s _ ↦ by rw [geodesicDomain_eq_univ]; trivial)
      hsn hG' t ht
  · exact absurd (ht0.trans ht.2) hR

/-- **Theorem 9.1, rigidity clause, first statement** (`sect_⊥(∇r ∧ X) ≥ k` on `U_p`, so that
`∇²r ≤ (cs_k/sn_k)(g − dr ⊗ dr)` by `hessianComparison_le`): equality on `B_R(p) ∖ {p} ⊂ U_p ∩ B_{T_k}(p)`
gives `(B_R(p), g) ≃ (B_R(o), dr² + sn_k²(r) g_{S^{n-1}})`. The curvature hypothesis is the print's
and is not needed in the proof (see `hessian_rigidity`). -/
theorem hessian_rigidity_of_sect_ge [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (_hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          k ≤ sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X)
    (hB : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
        (k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)))
    (hEq : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) =
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) :
    IsModelBall k R p L :=
  hessian_rigidity p hB hEq hL

/-- **Theorem 9.1, rigidity clause, "respectively" statement** (`sect_⊥(∇r ∧ X) ≤ k` on `U_p`, so
that `∇²r ≥ (cs_k/sn_k)(g − dr ⊗ dr)` by `hessianComparison_ge`): equality on
`B_R(p) ∖ {p} ⊂ U_p ∩ B_{T_k}(p)` gives the model ball. -/
theorem hessian_rigidity_of_sect_le [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (_hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X ≤ k)
    (hB : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
        (k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)))
    (hEq : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) =
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) :
    IsModelBall k R p L :=
  hessian_rigidity p hB hEq hL

end RicciGeometry
