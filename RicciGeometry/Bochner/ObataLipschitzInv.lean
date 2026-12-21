module

public import RicciGeometry.Bochner.ObataLipschitzInvAux

/-!
# Obata rigidity, Step 3b: `F⁻¹` is `1`-Lipschitz for the angle metric

`obataF_angle_ge`: `d(x, y) ≤ ∠(F x, F y) / √k`. Together with `obataF_angle_le` this gives
`ObataFData.edist_eq_angle`: `d(x, y) = ∠(F x, F y) / √k`.

Proof. Take the great-circle arc `c(t) = cos(√k t) a + sin(√k t)/√k · w` from `a = F x` to
`b = F y`, `ℓ = ∠(a, b)/√k`, and lift it to `g : ℝ → M` with `F ∘ g = c` (`F` is a closed
embedding onto the sphere). On an open interval avoiding the times where `c ∈ {N, S}`
(finitely many: `c` is injective on `[0, ℓ]`) one has `g = β = exp_p ∘ L ∘ Ψ⁻¹ ∘ c`, which is smooth
with unit Riemannian speed (`ObataFData.beta_data`), so `d(g s', g t') ≤ t' - s'` on compact
subintervals (`riemannianEDist_le_pathELength`). Continuity of `g` gives the closed intervals, and
`le_of_finite_cuts` glues the pieces.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Arc

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  [CompactSpace M]
  {k : ℝ} {p q : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {V : M → 𝔼 (m + 1)}

/-- **`F⁻¹` is `1`-Lipschitz for the angle metric.** `d(x, y) ≤ ∠(F x, F y)/√k`. -/
theorem obataF_angle_ge (h : ObataFData k p q L V) (x y : M) :
    edist x y ≤
      ENNReal.ofReal (InnerProductGeometry.angle (obataF k q V x) (obataF k q V y) / √k) := by
  have hs : 0 < √k := Real.sqrt_pos.2 h.pos
  set a := obataF k q V x with ha
  set b := obataF k q V y with hb
  obtain ⟨w, hw1, haw, harc⟩ := exists_greatArc_eq h.pos (h.norm_F x) (h.norm_F y)
    (exists_unit_inner_eq_zero (N := m + 1 + 1) (by omega) a)
  set ℓ : ℝ := InnerProductGeometry.angle a b / √k with hℓ
  have hℓ0 : 0 ≤ ℓ := div_nonneg (InnerProductGeometry.angle_nonneg _ _) hs.le
  have hℓπ : ℓ ≤ π / √k :=
    div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi _ _) hs.le
  set c : ℝ → 𝔼 (m + 1 + 1) := greatArc k a w with hcdef
  have hcn : ∀ t, ‖c t‖ = 1 / √k := fun t ↦ norm_greatArc h.pos (h.norm_F x) hw1 haw t
  have hcsm : ContDiff ℝ ∞ c := by
    show ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos (√k * t) • a + (Real.sin (√k * t) / √k) • w)
    fun_prop
  have hcder : ∀ t, deriv c t = (-(√k * Real.sin (√k * t))) • a + Real.cos (√k * t) • w :=
    fun t ↦ (hasDerivAt_greatArc h.pos a w t).deriv
  have hcunit : ∀ t, ‖deriv c t‖ = 1 := fun t ↦ by
    rw [hcder]
    exact norm_deriv_greatArc h.pos (h.norm_F x) hw1 haw t
  -- lift the arc to `M`
  have hmem : ∀ t, c t ∈ range (obataF k q V) := fun t ↦ by
    rw [h.range_eq]
    exact mem_sphere_zero_iff_norm.2 (hcn t)
  choose g hg using hmem
  have hgc : Continuous g := by
    rw [h.isClosedEmbedding.toIsEmbedding.continuous_iff]
    have : obataF k q V ∘ g = c := funext hg
    rw [this]
    exact hcsm.continuous
  have hc0 : c 0 = a := by simp [hcdef, greatArc]
  have hg0 : g 0 = x := h.injective ((hg 0).trans hc0)
  have hgℓ : g ℓ = y := h.injective ((hg ℓ).trans harc)
  -- the finitely many bad times
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) ℓ ∧
    (c t = (1 / √k) • sphereE0 (m + 1) ∨ c t = sphereSouth m k)} with hTdef
  have hinj : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ t ∈ Icc (0 : ℝ) ℓ, c s = c t → s = t := by
    intro s hs' t ht heq
    have h1 : InnerProductGeometry.angle a (c s) = √k * s :=
      angle_greatArc h.pos (h.norm_F x) hw1 haw hs'.1 (hs'.2.trans hℓπ)
    have h2 : InnerProductGeometry.angle a (c t) = √k * t :=
      angle_greatArc h.pos (h.norm_F x) hw1 haw ht.1 (ht.2.trans hℓπ)
    have : √k * s = √k * t := by rw [← h1, ← h2, heq]
    exact mul_left_cancel₀ hs.ne' this
  have hTfin : T.Finite := by
    have h1 : {t | t ∈ Icc (0 : ℝ) ℓ ∧ c t = (1 / √k) • sphereE0 (m + 1)}.Subsingleton :=
      fun s hs' t ht ↦ hinj s hs'.1 t ht.1 (hs'.2.trans ht.2.symm)
    have h2 : {t | t ∈ Icc (0 : ℝ) ℓ ∧ c t = sphereSouth m k}.Subsingleton :=
      fun s hs' t ht ↦ hinj s hs'.1 t ht.1 (hs'.2.trans ht.2.symm)
    refine (h1.finite.union h2.finite).subset ?_
    rintro t ⟨ht, hpq | hpq⟩
    · exact Or.inl ⟨ht, hpq⟩
    · exact Or.inr ⟨ht, hpq⟩
  have hρ : ∀ s t u : ℝ, distFn (g s) (g u) ≤ distFn (g s) (g t) + distFn (g t) (g u) :=
    fun s t u ↦ by
      have e : ∀ a b : M, edist a b ≠ ⊤ := fun a b ↦ by
        rw [h.edist_eq]
        exact ENNReal.ofReal_ne_top
      simp only [distFn]
      exact ENNReal.toReal_le_add (edist_triangle _ _ _) (e _ _) (e _ _)
  have h0 : ∀ s : ℝ, distFn (g s) (g s) ≤ 0 := fun s ↦ (distFn_self _).le
  have hpiece : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ ℓ → Ioo s t ∩ T = ∅ →
      distFn (g s) (g t) ≤ t - s := by
    intro s t hs0 hst htℓ hI
    have hgood : ∀ τ ∈ Ioo s t,
        c τ ≠ (1 / √k) • sphereE0 (m + 1) ∧ c τ ≠ sphereSouth m k := by
      intro τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) ℓ := ⟨hs0.trans hτ.1.le, hτ.2.le.trans htℓ⟩
      exact ⟨fun hc ↦ (eq_empty_iff_forall_notMem.1 hI) τ ⟨hτ, hτI, Or.inl hc⟩,
        fun hc ↦ (eq_empty_iff_forall_notMem.1 hI) τ ⟨hτ, hτI, Or.inr hc⟩⟩
    set β : ℝ → M := fun t ↦
      expMap (E := 𝔼 (m + 1)) p (L (polarSphereInv (m + 1) k (c t))) with hβ
    have hgβ : ∀ τ ∈ Ioo s t, g τ = β τ := by
      intro τ hτ
      apply h.injective
      rw [hg τ]
      have hv : polarSphereInv (m + 1) k (c τ) ∈ ball (0 : 𝔼 (m + 1)) (π / √k) :=
        mem_ball_zero_iff.2 (norm_polarSphereInv_lt h.pos (hcn τ))
      show c τ = obataF k q V (expMap (E := 𝔼 (m + 1)) p (L (polarSphereInv (m + 1) k (c τ))))
      rw [h.obataF_expMap hv]
      exact (polarSphere_polarSphereInv h.pos (hcn τ) (hgood τ hτ).2).symm
    have core : ∀ s' t' : ℝ, s < s' → s' ≤ t' → t' < t →
        edist (g s') (g t') ≤ ENNReal.ofReal (t' - s') := by
      intro s' t' hss' hst' htt'
      have hmem' : ∀ τ ∈ Icc s' t', τ ∈ Ioo s t := fun τ hτ ↦
        ⟨hss'.trans_le hτ.1, hτ.2.trans_lt htt'⟩
      have hbd : ∀ τ ∈ Icc s' t',
          ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) ∞ β τ ∧
            @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (β τ)) _
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) β τ 1) = ‖deriv c τ‖ := fun τ hτ ↦
        h.beta_data hcsm hcn (hgood τ (hmem' τ hτ)).1 (hgood τ (hmem' τ hτ)).2
      have hβm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) 1 β (Icc s' t') := fun τ hτ ↦
        (((hbd τ hτ).1).of_le (by exact_mod_cast le_top)).contMDiffWithinAt
      have h1 := riemannianEDist_le_pathELength (I := 𝓘(ℝ, 𝔼 (m + 1))) hβm
        (hgβ s' (hmem' s' ⟨le_rfl, hst'⟩)).symm (hgβ t' (hmem' t' ⟨hst', le_rfl⟩)).symm hst'
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 (m + 1)))]
      refine h1.trans ?_
      rw [pathELength_eq_lintegral_mfderiv_Icc]
      have h2 : ∀ τ ∈ Icc s' t',
          ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) β τ 1‖ₑ = 1 := by
        intro τ hτ
        have h3 := (hbd τ hτ).2
        rw [hcunit] at h3
        rw [← ofReal_norm, h3, ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Icc h2]
      simp
    have hedist : edist (g s) (g t) ≤ ENNReal.ofReal (t - s) := by
      have hT : Tendsto (fun δ : ℝ ↦ edist (g (s + δ)) (g (t - δ))) (𝓝[>] 0)
          (𝓝 (edist (g s) (g t))) := by
        have hc : Continuous fun δ : ℝ ↦ edist (g (s + δ)) (g (t - δ)) :=
          continuous_edist.comp ((hgc.comp (continuous_const.add continuous_id)).prodMk
            (hgc.comp (continuous_const.sub continuous_id)))
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have hR : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (t - s - 2 * δ)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (t - s))) := by
        have hc : Continuous fun δ : ℝ ↦ ENNReal.ofReal (t - s - 2 * δ) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      refine le_of_tendsto_of_tendsto hT hR ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (t - s) / 2 by linarith)] with δ hδ
      have h4 := core (s + δ) (t - δ) (by linarith [hδ.1]) (by linarith [hδ.2])
        (by linarith [hδ.1])
      refine h4.trans (le_of_eq ?_)
      congr 1
      ring
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hedist
  have hmain := le_of_finite_cuts (ρ := fun s t ↦ distFn (g s) (g t)) hρ h0 hTfin (u := 0)
    (w := ℓ) hpiece 0 ℓ le_rfl hℓ0 le_rfl
  simp only [hg0, hgℓ, sub_zero] at hmain
  calc edist x y = ENNReal.ofReal (distFn x y) := h.edist_eq x y
    _ ≤ ENNReal.ofReal ℓ := ENNReal.ofReal_le_ofReal hmain

/-- **`F` is an isometry for the angle metric:** `d(x, y) = ∠(F x, F y)/√k`. -/
theorem ObataFData.edist_eq_angle (h : ObataFData k p q L V) (x y : M) :
    edist x y =
      ENNReal.ofReal (InnerProductGeometry.angle (obataF k q V x) (obataF k q V y) / √k) :=
  le_antisymm (obataF_angle_ge h x y) (obataF_angle_le h x y)

end Arc

end RicciGeometry
