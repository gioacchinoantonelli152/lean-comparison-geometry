module

public import RicciGeometry.Comparison.RigidityPolar

/-!
# Bishop–Gromov rigidity in dimension one: the two cut times agree

Lecture notes, proof of Theorem 8.5, equality clauses (pp. 47--49), case `n = 1`.

In a complete connected Riemannian `1`-manifold the cut times of the two unit directions at `p`
coincide (`ℝ` or a circle).  The proof is the argument of `isOpen_segInt`
(`Comparison/CutTimeContinuous.lean`) for the minimizers `U_j = σ_j f` of the points
`exp_p((c + 1/(j+1)) f)`: a limit `σ* f` is `c f` (excluded by local injectivity of `exp_p`) or
`-c f ∈ seg°(p)` (excluded by uniqueness of minimizing geodesics to points of `U_p`).

* `cutTime_neg_le_cutTime_dimOne`: `c(-f) ≤ c(f)` for `f ≠ 0` (all in dimension one);
* `cutTime_eq_of_norm_eq_one_dimOne`: `c(Lθ) = c(Lθ')` for unit `θ, θ' ∈ 𝔼 1`;
* `isModelBall_of_polarPerimeter_div_const_dimOne`: a positive constant polar ratio on `(a, b)`
  gives a model ball of radius `b` (the dimension-one core, replacing
  `isModelBall_of_polarPerimeter_div_const`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Cut

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- In dimension one `D exp_p` is injective at every vector `ρ f`, `f ≠ 0` (Gauss lemma: the
radial vector is mapped to a vector of the same length). -/
theorem injective_dExp_smul_dimOne [CompleteSpace M]
    (hdim : Module.finrank ℝ (𝔼 (m + 1)) = 1) (p : M) {f : 𝔼 (m + 1)} (hf : f ≠ 0) (ρ : ℝ) :
    Injective (dExp (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1))) := by
  intro x y hxy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' f hf).1 hdim (x - y)
  have hN : 0 < @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ f :=
    lt_of_le_of_ne (tnorm_nonneg p f) (Ne.symm ((tnorm_eq_zero p).not.mpr hf))
  have hne : dExp (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1)) f ≠ 0 := by
    intro h0
    have h := norm_dExp_smul_self (E := 𝔼 (m + 1)) (p := p) (v := f) (t := ρ)
      (mem_geodesicDomain_univ p f ρ)
    rw [h0, norm_zero] at h
    exact hN.ne h
  have h0 : dExp (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1)) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h3 : c • dExp (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1)) f = 0 :=
    (map_smul (dExp (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1))) c f).symm.trans
      ((congrArg (dExp (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1))) hc).trans h0)
  rcases smul_eq_zero.1 h3 with hc0 | h1
  · exact sub_eq_zero.1 (hc.symm.trans ((congrArg (· • f) hc0).trans (zero_smul ℝ f)))
  · exact absurd h1 hne

/-- **Dimension one: `c(-f) ≤ c(f)`** for `f ≠ 0` (hence, applied to `-f`, `c(f) = c(-f)`). -/
theorem cutTime_neg_le_cutTime_dimOne [CompleteSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ (𝔼 (m + 1)) = 1) (p : M) {f : 𝔼 (m + 1)} (hf : f ≠ 0) :
    cutTime p (-f) ≤ cutTime p f := by
  by_contra hlt
  push Not at hlt
  have hcfin : cutTime p f ≠ ⊤ := hlt.ne_top
  set ρ : ℝ := (cutTime p f).toReal with hρdef
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hcρ : cutTime p f = ENNReal.ofReal ρ := (ENNReal.ofReal_toReal hcfin).symm
  have hρseg : (ρ • f : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p :=
    (smul_mem_segDom_iff_ofReal_le_cutTime p f hρ0).2 hcρ.ge
  have hN : 0 < @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ f :=
    lt_of_le_of_ne (tnorm_nonneg p f) (Ne.symm ((tnorm_eq_zero p).not.mpr hf))
  set s : ℕ → ℝ := fun n ↦ ρ + 1 / ((n : ℝ) + 1) with hs
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hs0 : ∀ n, 0 ≤ s n := fun n ↦ by have := hpos n; simp only [hs]; linarith
  have hs1 : ∀ n, s n ≤ ρ + 1 := fun n ↦ by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hs]; linarith
  have hsnot : ∀ n, (s n • f : 𝔼 (m + 1)) ∉ segDom (𝔼 (m + 1)) p := fun n h ↦ by
    have := (smul_mem_segDom_iff_ofReal_le_cutTime p f (hs0 n)).mp h
    rw [hcρ] at this
    have h1 := (ENNReal.ofReal_le_ofReal_iff hρ0).1 this
    have h2 := hpos n
    simp only [hs] at h1
    linarith
  -- minimizing preimages
  have hex : ∀ n, ∃ v ∈ segDom (𝔼 (m + 1)) p,
      expMap (E := 𝔼 (m + 1)) p v = expMap (E := 𝔼 (m + 1)) p (s n • f : 𝔼 (m + 1)) :=
    fun n ↦ exists_mem_segDom_expMap_eq p _
  choose U hUseg hUexp using hex
  have hσ : ∀ n, ∃ σ : ℝ, U n = σ • f := fun n ↦
    ((finrank_eq_one_iff_of_ne_zero' f hf).1 hdim (U n)).imp fun σ h ↦ h.symm
  choose σ hσU using hσ
  have hσb : ∀ n, |σ n| ≤ ρ + 1 := by
    intro n
    have h1 : edist p (expMap (E := 𝔼 (m + 1)) p (U n)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (U n)) := hUseg n
    have h2 := edist_expMap_le (E := 𝔼 (m + 1)) p (s n • f : 𝔼 (m + 1))
    rw [← hUexp n, h1, ENNReal.ofReal_le_ofReal_iff (tnorm_nonneg p _), tnorm_smul,
      abs_of_nonneg (hs0 n), hσU n, tnorm_smul] at h2
    have h3 : |σ n| ≤ s n := le_of_mul_le_mul_right h2 hN
    exact h3.trans (hs1 n)
  obtain ⟨σs, -, φ, hφ, hσlim⟩ := isCompact_Icc.tendsto_subseq
    (x := σ) (s := Icc (-(ρ + 1)) (ρ + 1)) fun n ↦ abs_le.1 (hσb n)
  have hinv : Tendsto (fun k ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ.tendsto_atTop
  have hsφ : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 ρ) := by
    have := (tendsto_const_nhds (x := ρ)).add hinv
    rwa [add_zero] at this
  have hexp_cont := continuous_expMap_fiber (E := 𝔼 (m + 1)) p
  have hUlim : Tendsto (fun k ↦ (U (φ k) : 𝔼 (m + 1))) atTop (𝓝 (σs • f : 𝔼 (m + 1))) := by
    have := hσlim.smul_const f
    refine this.congr fun k ↦ ?_
    exact (hσU (φ k)).symm
  have hslim : Tendsto (fun k ↦ (s (φ k) • f : 𝔼 (m + 1))) atTop (𝓝 (ρ • f : 𝔼 (m + 1))) :=
    hsφ.smul_const f
  have h1 : Tendsto (fun k ↦ expMap (E := 𝔼 (m + 1)) p (U (φ k))) atTop
      (𝓝 (expMap (E := 𝔼 (m + 1)) p (σs • f : 𝔼 (m + 1)))) :=
    (hexp_cont.tendsto _).comp hUlim
  have h2 : Tendsto (fun k ↦ expMap (E := 𝔼 (m + 1)) p (U (φ k))) atTop
      (𝓝 (expMap (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1)))) := by
    have := (hexp_cont.tendsto (ρ • f : 𝔼 (m + 1))).comp hslim
    refine this.congr fun k ↦ ?_
    simp only [Function.comp, hUexp (φ k)]
  have hexpeq : expMap (E := 𝔼 (m + 1)) p (σs • f : 𝔼 (m + 1)) =
      expMap (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1)) := tendsto_nhds_unique h1 h2
  have husseg : (σs • f : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p :=
    (isClosed_segDom p).mem_of_tendsto hUlim (Eventually.of_forall fun k ↦ hUseg (φ k))
  -- `|σs| = ρ`
  have habs : |σs| = ρ := by
    have e1 : edist p (expMap (E := 𝔼 (m + 1)) p (σs • f : 𝔼 (m + 1))) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (σs • f : 𝔼 (m + 1))) := husseg
    have e2 : edist p (expMap (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1))) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (ρ • f : 𝔼 (m + 1))) := hρseg
    rw [hexpeq, e2] at e1
    have e3 := (ENNReal.ofReal_eq_ofReal_iff (tnorm_nonneg p _) (tnorm_nonneg p _)).1 e1.symm
    rw [tnorm_smul, tnorm_smul, abs_of_nonneg hρ0] at e3
    exact mul_right_cancel₀ hN.ne' e3
  by_cases hσρ : σs = ρ
  · -- local injectivity at `ρ f`
    have hinj := injective_dExp_smul_dimOne hdim p hf ρ
    obtain ⟨V, -, -, -, hV⟩ := exists_expMap_localInverse hinj
    have hU' : Tendsto (fun k ↦ (U (φ k) : 𝔼 (m + 1))) atTop (𝓝 (ρ • f : 𝔼 (m + 1))) := by
      rw [← hσρ]; exact hUlim
    obtain ⟨k, hk1, hk2⟩ := ((hU'.eventually hV).and (hslim.eventually hV)).exists
    have heq : U (φ k) = s (φ k) • f := by
      rw [← hk1, ← hk2, hUexp (φ k)]
    exact hsnot (φ k) (heq ▸ hUseg (φ k))
  · have hσneg : σs = -ρ := by
      rcases abs_eq hρ0 |>.1 habs with h | h
      · exact absurd h hσρ
      · exact h
    have hρpos : 0 < ρ := by
      refine lt_of_le_of_ne hρ0 fun h0 ↦ hσρ ?_
      rw [hσneg, ← h0, neg_zero]
    have hnegseg : (ρ • (-f) : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p :=
      (smul_mem_segInt_iff hρpos).2 (hcρ ▸ hlt)
    have hexp2 : expMap (E := 𝔼 (m + 1)) p (ρ • f : 𝔼 (m + 1)) =
        expMap (E := 𝔼 (m + 1)) p (ρ • (-f) : 𝔼 (m + 1)) := by
      rw [← hexpeq, hσneg, smul_neg, neg_smul]
    have hEq := eq_of_mem_segInt_of_mem_segDom hnegseg hρseg hexp2
    rw [smul_neg] at hEq
    have h2 : (2 * ρ) • f = 0 := by
      rw [two_mul, add_smul]
      nth_rewrite 2 [hEq]
      exact add_neg_cancel _
    rcases smul_eq_zero.1 h2 with h | h
    · linarith
    · exact hf h

/-- Dimension one: `c(f) = c(-f)` for `f ≠ 0`. -/
theorem cutTime_neg_eq_dimOne [CompleteSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ (𝔼 (m + 1)) = 1) (p : M) {f : 𝔼 (m + 1)} (hf : f ≠ 0) :
    cutTime p (-f) = cutTime p f :=
  le_antisymm (cutTime_neg_le_cutTime_dimOne hdim p hf) (by
    simpa using cutTime_neg_le_cutTime_dimOne hdim p (neg_ne_zero.2 hf))

/-- Dimension one: the cut times of any two unit directions agree. -/
theorem cutTime_eq_of_norm_eq_one_dimOne [CompleteSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ (𝔼 (m + 1)) = 1) (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)))
    {θ θ' : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    cutTime p (L θ') = cutTime p (L θ) := by
  have hθ0 : θ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hθ; exact zero_ne_one hθ
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' θ hθ0).1 hdim θ'
  have hcn : |c| = 1 := by
    have := congrArg norm hc
    rw [norm_smul, hθ, hθ', mul_one, Real.norm_eq_abs] at this
    exact this
  have hLθ : L θ ≠ 0 := fun h ↦ hθ0 (L.injective (by rw [h, map_zero]))
  rcases abs_eq zero_le_one |>.1 hcn with h | h
  · rw [h, one_smul] at hc
    rw [← hc]
  · rw [h, neg_one_smul] at hc
    rw [← hc, map_neg]
    exact cutTime_neg_eq_dimOne hdim p hLθ

/-- **Dimension-one core.** A positive constant polar ratio on `(a, b)`, `0 ≤ a < b`, forces a
model ball of radius `b`, for every orthonormal coordinate system (`m = 0`).  In dimension one
the two cut times agree (`cutTime_eq_of_norm_eq_one_dimOne`), so a constant polar ratio `≠ 0`
means that both cut times are `≥ b`; ray rigidity is vacuous (empty Jacobi frames). -/
theorem isModelBall_of_polarPerimeter_div_const_dimOne [CompleteSpace M] [ConnectedSpace M]
    (hm : m = 0) {κ : ℝ} {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) {a b : ℝ} {Q : ℝ≥0∞} (_ha : 0 ≤ a) (hab : a < b)
    (hQ : Q ≠ 0)
    (hconst : ∀ t ∈ Ioo a b, polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ b p L' := by
  intro L' hL'
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = 1 := by rw [finrank_euclideanSpace_fin, hm]
  have hcutS : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal b ≤ cutTime p (L θ) := by
    intro θ hθ
    by_contra hlt
    push Not at hlt
    have hcfin : cutTime p (L θ) ≠ ⊤ := hlt.ne_top
    set c0 : ℝ := (cutTime p (L θ)).toReal with hc0
    have hc0b : c0 < b := ENNReal.toReal_lt_of_lt_ofReal hlt
    set t : ℝ := max ((a + b) / 2) c0 with ht
    have htm : t ∈ Ioo a b :=
      ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) hc0b⟩
    have hle : ∀ θ' : sphere (0 : 𝔼 (m + 1)) 1, cutTime p (L θ') ≤ ENNReal.ofReal t := by
      intro θ'
      rw [cutTime_eq_of_norm_eq_one_dimOne hdim p L hθ (norm_sphere_eq_one θ')]
      calc cutTime p (L θ) = ENNReal.ofReal c0 := (ENNReal.ofReal_toReal hcfin).symm
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have h0 : polarPerimeter p L t = 0 := by
      unfold polarPerimeter
      have hz : ∀ θ' : sphere (0 : 𝔼 (m + 1)) 1,
          {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)}.indicator
            (fun θ ↦ ENNReal.ofReal (polarDensity p L θ t)) θ' = 0 := fun θ' ↦
        indicator_of_notMem (by rintro ⟨-, h⟩; exact absurd h (not_lt.2 (hle θ'))) _
      simp only [hz, lintegral_zero]
    have h := hconst t htm
    rw [h0, ENNReal.zero_div] at h
    exact hQ h.symm
  refine isModelBall_of_cutTime_of_jacobiGram hL' (fun θ hθ ↦ ?_)
    (fun θ hθ w hw hwθ t ht ↦ by ext i j; exact absurd i.isLt (by omega))
  have hn : ‖L.symm (L' θ)‖ = 1 := by
    have h1 := hL.tnorm (L.symm (L' θ))
    rw [L.apply_symm_apply, hL'.tnorm θ, hθ] at h1
    exact h1.symm
  have h := hcutS _ hn
  simpa using h

end Cut

end RicciGeometry
