module

public import RicciGeometry.Soul.ExpPreimageOpen
public import RicciGeometry.Soul.ClosestPoint
public import RicciGeometry.Soul.PropagationAux

/-!
# Auxiliary lemmas for the inward cone

Lecture notes, Lemma 13.7, items 8-10 (pp. 74-77).

* `exists_decrease_nhds` -- uniform first variation: if `exp_y w₀ = p` is minimizing with
  `D exp_y(w₀)` injective, and `⟨D exp_y(w₀)[w₀], v⟩ < 0`, then `d(y, exp_p(t v')) < d(y, p)` for all
  `0 < t < t₀` and all `v'` in a neighbourhood of `v`. (The function `(t, v') ↦ ‖V(exp_p(t v'))‖²`
  for a local inverse `V` of `exp_y` is `C^∞` with negative `t`-derivative at `(0, v)`, by Gauss'
  lemma.)
* `not_mem_relCone_of_neg_mem` -- if `v` and `-v` both lie in `D_p`, then `p ∈ ri C`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Uniform first variation.** -/
theorem exists_decrease_nhds {y p : M} {w₀ : 𝔼 n} (hinj : Injective (dExp (E := 𝔼 n) y w₀))
    (hp : expMap (E := 𝔼 n) y w₀ = p)
    (hnorm : edist y p = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w₀))
    {R v : 𝔼 n} (hR : (dExp (E := 𝔼 n) y w₀ w₀ : 𝔼 n) = R)
    (hRv : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ R v < 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Nv ∈ 𝓝 v, ∀ v' ∈ Nv, ∀ t ∈ Ioo (0 : ℝ) t₀,
      edist y (expMap (E := 𝔼 n) p (t • v' : 𝔼 n)) < edist y p := by
  subst hp
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse_nhds (n := n) (q := y) hinj
  set p : M := expMap (E := 𝔼 n) y w₀ with hpdef
  obtain ⟨Y₀, hY₀sub, hY₀o, hpY₀⟩ := _root_.eventually_nhds_iff.1 (hVs.and hVr)
  obtain ⟨B, hB⟩ := exists_innerBilin (n := n) y
  have hBn : ∀ a : 𝔼 n, B a a = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ a ^ 2 := fun a ↦ by
    rw [hB]; exact @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ a
  -- the two-parameter family of points
  set E1 : ℝ × (𝔼 n) → M := fun z ↦ expMap (E := 𝔼 n) p (z.1 • z.2 : 𝔼 n) with hE1def
  have hE1 : ∀ z, ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ E1 z := fun z ↦
    (contMDiffAt_expMap_fiber (mem_expDomain_of_completeSpace (E := 𝔼 n) p (z.1 • z.2 : 𝔼 n))).comp
      z ((contDiff_fst.smul contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × (𝔼 n) ↦ z.1 • z.2).contMDiff.contMDiffAt)
  have hE1c : Continuous E1 :=
    (continuous_expMap_fiber (E := 𝔼 n) p).comp (continuous_fst.smul continuous_snd)
  have hE10 : ∀ v' : 𝔼 n, E1 ((0 : ℝ), v') = p := fun v' ↦ by
    simp only [hE1def, zero_smul]; exact expMap_zero p
  set Θ : ℝ × (𝔼 n) → (𝔼 n) := fun z ↦ V (E1 z) with hΘdef
  have hΘ : ∀ z, E1 z ∈ Y₀ → ContDiffAt ℝ ∞ Θ z := fun z hz ↦
    contMDiffAt_iff_contDiffAt.1 (((hY₀sub _ hz).1).comp z (hE1 z))
  set F : ℝ × (𝔼 n) → ℝ := fun z ↦ B (Θ z) (Θ z) with hFdef
  have hF : ∀ z, E1 z ∈ Y₀ → ContDiffAt ℝ ∞ F z := fun z hz ↦
    (B.contDiff.contDiffAt.comp z (hΘ z hz)).clm_apply (hΘ z hz)
  set z₀ : ℝ × (𝔼 n) := ((0 : ℝ), v) with hz₀
  have hz₀Y : E1 z₀ ∈ Y₀ := by rw [hz₀, hE10]; exact hpY₀
  have hΘ0 : Θ z₀ = w₀ := by simp only [hΘdef, hz₀, hE10]; exact hVv
  -- the derivative of `F` in the direction `(1, 0)` at `z₀`
  have hline : HasDerivAt (fun t : ℝ ↦ ((t, v) : ℝ × 𝔼 n)) ((1 : ℝ), (0 : 𝔼 n)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) v)
  have hGc : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Θ (t, v)) 0 :=
    ContDiffAt.comp (g := Θ) (f := fun t : ℝ ↦ ((t, v) : ℝ × (𝔼 n))) (0 : ℝ) (hΘ z₀ hz₀Y)
      (contDiffAt_id.prodMk contDiffAt_const)
  set a : 𝔼 n := deriv (fun t : ℝ ↦ Θ (t, v)) 0 with hadef
  have hGd : HasDerivAt (fun t : ℝ ↦ Θ (t, v)) a 0 :=
    (hGc.differentiableAt (by simp)).hasDerivAt
  -- `D exp_y(w₀) a = v`
  have hcurve : ∀ᶠ t in 𝓝 (0 : ℝ), E1 (t, v) ∈ Y₀ :=
    (hE1c.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_mem
      (by simpa [hz₀] using hY₀o.mem_nhds hz₀Y)
  have hexp1 := hasMFDerivAt_expMap_comp (E := 𝔼 n) (p := y) (c := fun t : ℝ ↦ Θ (t, v)) (c' := a)
    (u := w₀) (τ := 0) (mem_expDomain_of_completeSpace (E := 𝔼 n) y w₀)
    (by simpa [hz₀] using hΘ0) hGd
  have hexp2 := hasMFDerivAt_expMap_comp (E := 𝔼 n) (p := p) (c := fun t : ℝ ↦ t • v) (c' := v)
    (u := (0 : 𝔼 n)) (τ := 0) (mem_expDomain_of_completeSpace (E := 𝔼 n) p 0)
    (by simp) (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hexp1' := hexp1.congr_of_eventuallyEq (f₁ := fun t : ℝ ↦ expMap (E := 𝔼 n) p (t • v : 𝔼 n))
    (hcurve.mono fun t ht ↦ ((hY₀sub _ ht).2).symm)
  have hav : dExp (E := 𝔼 n) y w₀ a = v := by
    have h1 := hexp1'.mfderiv.symm.trans hexp2.mfderiv
    have h2 : (1 : ℝ) • (dExp (E := 𝔼 n) y w₀ a : 𝔼 n) = (1 : ℝ) • (dExp (E := 𝔼 n) p 0 v : 𝔼 n) :=
      DFunLike.congr_fun h1 (1 : ℝ)
    rwa [one_smul, one_smul, dExp_zero_apply] at h2
  have hgauss := inner_dExp_gauss (mem_expDomain_of_completeSpace (E := 𝔼 n) y w₀) a
  rw [hav, hR] at hgauss
  -- `D_t F (z₀) < 0`
  have hFd0 : fderiv ℝ F z₀ ((1 : ℝ), (0 : 𝔼 n)) = 2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w₀ a := by
    have h1 := ((hF z₀ hz₀Y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ ↦ B (Θ (t, v)) (Θ (t, v))) (B a (Θ z₀) + B (Θ z₀) a) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ B (Θ (t, v))) (B a) 0 :=
        B.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGd
      exact hc.clm_apply hGd
    have h3 := h1.unique h2
    rw [hΘ0] at h3
    have h4 : B a w₀ = B w₀ a := by rw [hB, hB]; exact real_inner_comm _ _
    rw [hz₀] at h3
    rw [h3, h4, hB]; ring
  have hneg0 : fderiv ℝ F z₀ ((1 : ℝ), (0 : 𝔼 n)) < 0 := by
    rw [hFd0]
    have : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w₀ a =
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) y w₀)) _ R v := by
      rw [← hgauss]
    rw [this]; linarith
  -- continuity of the partial derivative
  have hcontD : ContinuousAt (fun z : ℝ × 𝔼 n ↦ fderiv ℝ F z ((1 : ℝ), (0 : 𝔼 n))) z₀ :=
    (((hF z₀ hz₀Y).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  have hev : ∀ᶠ z in 𝓝 z₀, E1 z ∈ Y₀ ∧ fderiv ℝ F z ((1 : ℝ), (0 : 𝔼 n)) < 0 :=
    (hE1c.continuousAt.eventually_mem (hY₀o.mem_nhds hz₀Y)).and
      (hcontD.eventually (gt_mem_nhds hneg0))
  obtain ⟨S, hS, Nv, hNv, hSN⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨ε, hε, Nv, hNv, fun v' hv' t₁ ht₁ ↦ ?_⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) t₁, (t, v') ∈ S ×ˢ Nv := fun t ht ↦
    ⟨hεS (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, ht₁.2]),
      hv'⟩
  have hder : ∀ t ∈ Icc (0 : ℝ) t₁, HasDerivAt (fun s : ℝ ↦ F (s, v'))
      (fderiv ℝ F (t, v') ((1 : ℝ), (0 : 𝔼 n))) t := fun t ht ↦ by
    have h1 := hSN (hin t ht)
    have hl : HasDerivAt (fun s : ℝ ↦ ((s, v') : ℝ × 𝔼 n)) ((1 : ℝ), (0 : 𝔼 n)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t v')
    exact ((hF (t, v') h1.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
  have hanti : StrictAntiOn (fun s : ℝ ↦ F (s, v')) (Icc (0 : ℝ) t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁) (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact (hSN (hin t ⟨ht.1.le, ht.2.le⟩)).2
  have hlt : F (t₁, v') < F (0, v') :=
    hanti ⟨le_rfl, ht₁.1.le⟩ ⟨ht₁.1.le, le_rfl⟩ ht₁.1
  have hmem : E1 (t₁, v') ∈ Y₀ := (hSN (hin t₁ ⟨ht₁.1.le, le_rfl⟩)).1
  have hF0 : F (0, v') = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w₀ ^ 2 := by
    simp only [hFdef, hΘdef, hE10]
    rw [hVv, hBn]
  have hFt : F (t₁, v') = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (V (E1 (t₁, v'))) ^ 2 := by
    simp only [hFdef, hΘdef]; rw [hBn]
  rw [hF0, hFt] at hlt
  have hlt' : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (V (E1 (t₁, v'))) <
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w₀ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  have hd : edist y (E1 (t₁, v')) ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (V (E1 (t₁, v')))) := by
    have := edist_expMap_le (E := 𝔼 n) y (V (E1 (t₁, v')))
    rwa [(hY₀sub _ hmem).2] at this
  rw [hnorm]
  exact lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hlt')).2 hlt')

variable {C : Set M}

/-- **`v` and `-v` cannot both lie in `D_p` for `p ∈ bd C`.** -/
theorem not_mem_relCone_of_neg_mem (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) {v : 𝔼 n}
    (h₁ : v ∈ relCone (n := n) C p) (h₂ : -v ∈ relCone (n := n) C p) : False := by
  obtain ⟨-, t₁, ht₁, hv₁⟩ := h₁
  obtain ⟨-, t₂, ht₂, hv₂⟩ := h₂
  set T : ℝ := min t₁ t₂ with hT
  have hTpos : 0 < T := lt_min ht₁ ht₂
  have hTt₁ : T / t₁ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hTpos ht₁, (div_le_one ht₁).2 (min_le_left _ _)⟩
  have hTt₂ : T / t₂ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hTpos ht₂, (div_le_one ht₂).2 (min_le_right _ _)⟩
  have hvT : expMap (E := 𝔼 n) p (T • v : 𝔼 n) ∈ relInt (n := n) C := by
    have := expMap_smul_mem_relInt_of_mem hne htc hcpt hp.1 (v := (t₁ • v : 𝔼 n)) hv₁ hTt₁
    rwa [smul_smul, div_mul_cancel₀ _ ht₁.ne'] at this
  have hvT' : expMap (E := 𝔼 n) p (T • (-v) : 𝔼 n) ∈ relInt (n := n) C := by
    have := expMap_smul_mem_relInt_of_mem hne htc hcpt hp.1 (v := (t₂ • (-v) : 𝔼 n)) hv₂ hTt₂
    rwa [smul_smul, div_mul_cancel₀ _ ht₂.ne'] at this
  set ξ : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨p, v⟩ with hξ
  set fl := geodesicFlow ξ (-T) with hfl
  have hflow : ∀ τ : ℝ, geodesic fl.1 (fl.2 : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) τ =
      geodesic p (v : TangentSpace 𝓘(ℝ, 𝔼 n) p) (-T + τ) := fun τ ↦ by
    have h := congrArg (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ q.1)
      (geodesicFlow_add (n := n) ξ (-T) τ)
    exact h
  have hb₁ : fl.1 ∈ relInt (n := n) C := by
    have h := hvT'
    rw [smul_neg, ← neg_smul, expMap_smul_eq] at h
    exact h
  have hb₁C : fl.1 ∈ C := relInt_subset (n := n) C hb₁
  have h1 : geodesic fl.1 (((2 * T : ℝ) • (fl.2 : 𝔼 n) : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) 1 ∈ C := by
    have hg : geodesic fl.1 (((2 * T : ℝ) • (fl.2 : 𝔼 n) : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) 1 =
        geodesic fl.1 (fl.2 : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) (2 * T * 1) :=
      geodesic_smul (E := 𝔼 n) (mem_geodesicDomain_univ _ _ _)
    rw [hg, mul_one, hflow]
    have h3 : -T + 2 * T = T := by ring
    rw [h3, ← expMap_smul_eq]
    exact relInt_subset (n := n) C hvT
  rcases geodesic_relInt_dichotomy hne htc hcpt hb₁C h1 with hd | hd
  · have h4 := hd (1 / 2) ⟨by norm_num, by norm_num⟩
    have hg : geodesic fl.1 (((2 * T : ℝ) • (fl.2 : 𝔼 n) : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) (1 / 2) =
        geodesic fl.1 (fl.2 : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) (2 * T * (1 / 2)) :=
      geodesic_smul (E := 𝔼 n) (mem_geodesicDomain_univ _ _ _)
    rw [hg, hflow] at h4
    have h2 : -T + 2 * T * (1 / 2) = 0 := by ring
    have hg0 : geodesic p (v : TangentSpace 𝓘(ℝ, 𝔼 n) p) 0 = p := geodesic_zero p _
    rw [h2, hg0] at h4
    exact hp.2 h4
  · have h4 := (hd 0 ⟨le_rfl, zero_le_one⟩).2
    have hg0 : geodesic fl.1 (((2 * T : ℝ) • (fl.2 : 𝔼 n) : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) 0 =
        fl.1 := geodesic_zero _ _
    rw [hg0] at h4
    exact h4 hb₁

end RicciGeometry
