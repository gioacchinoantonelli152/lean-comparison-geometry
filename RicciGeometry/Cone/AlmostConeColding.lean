module

public import RicciGeometry.Cone.AlmostConeUniform

/-!
# Colding's estimate (37), uniform version

The proof of `colding_37_connected` (`RicciGeometry/Cone/Colding.lean`) rerun under the uniform
hypotheses of `RicciGeometry/Cone/AlmostConeUniform.lean`: `Ric ≥ −(n − 1)δ′` with
`0 ≤ δ′ ≤ δ`, and `|B_8(p)|/V(n, −δ′, 8) − |B_16(p)|/V(n, −δ′, 16) < δ`.

* `colding_37_uniform_connected` — connected `M`, `n = m + 1`;
* `colding_37_uniform` — every `n`, `M` complete (not necessarily connected).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanColdingU (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- **(37) on a connected manifold, uniform version** (`n = m + 1`). -/
theorem colding_37_uniform_connected (m : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ δ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ')) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel (m + 1) (-δ') 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ') 16 < δ →
        ∀ x ∈ annulus p ε 1, ∃ y : M,
          |(edist p x).toReal + (edist x y).toReal - (edist p y).toReal| +
            |(edist x y).toReal - (1 - (edist p x).toReal)| < τ := by
  -- parameters
  set ε₀ : ℝ := min ε (1 / 4) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀4 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  set ε₁ : ℝ := ε₀ / 4 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁2 : ε₁ < 1 / 2 := by linarith
  set η : ℝ := min (τ / 16) (1 / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hητ : η ≤ τ / 16 := min_le_left _ _
  set r : ℝ := min η ε₁ with hrdef
  have hr : 0 < r := lt_min hη hε₁
  have hrη : r ≤ η := min_le_left _ _
  have hrε : r ≤ ε₁ := min_le_right _ _
  set θ : ℝ := min (ε₁ ^ 2) (min (η / 16) ((τ / 16) ^ 2)) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθε : θ ≤ ε₁ ^ 2 := min_le_left _ _
  have hθη : θ < η / 8 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have hθτ : θ ≤ (τ / 16) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := min 1 (τ * ε₁ / 4) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκτ : κ / (4 * ε₁) ≤ τ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : κ ≤ τ * ε₁ / 4 := min_le_right _ _
    linarith
  set T₀ : ℝ := 1 / (16 * ε₁ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set c₀ : ℝ := ν * volModel (m + 1) (-1) r / volModel (m + 1) (-1) 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) hr
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  obtain ⟨C, hC0, h35⟩ := eq_thirtyfive_uniform.{u} m
  have hG0 := p188G_nonneg m hε₁
  set Cd : ℝ := p188G m ε₁ + 2 * (3 / 2) with hCd
  have hCd0 : 0 < Cd := by rw [hCd]; linarith
  obtain ⟨τ', hτ', h189⟩ :=
    lemma_18_9_of_ricciGE_pointwise.{u} (m + 1) hν hε₁ hε₁2 (div_pos hθ0 hCd0)
  obtain ⟨-, -, hΓ0, hB0, -, -⟩ := p188_zero m ν ε₁ C
  have t1 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188B m ν ε₁ C δ < κ * c₀ / T₀ :=
    ((continuous_p188B m ν ε₁ C).tendsto' 0 0 hB0).eventually (gt_mem_nhds (by positivity))
  have t2 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188Γ m ν ε₁ C δ < Cd * τ' :=
    ((continuous_p188Γ m ν ε₁ C).tendsto' 0 0 hΓ0).eventually
      (gt_mem_nhds (mul_pos hCd0 hτ'))
  have t3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 :=
    (continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds one_pos)
  have hgk0 : 0 < gcKappa (m + 1) := by unfold gcKappa; positivity
  have t4 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * δ < gcKappa (m + 1) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds hgk0)
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1 (t1.and (t2.and (t3.and t4)))
  refine ⟨r' / 2, by positivity,
    fun δ hδ hδr δ' hδ'0 hδ'δ M _ _ _ _ _ _ _ _ _ _ μ hμ hRic' p hν1 h2u x hx ↦ ?_⟩
  have hRic := ricciGE_uniform_mono hRic' hδ'δ
  have hd : dist δ 0 < r' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith
  obtain ⟨kB, kΓ, kδ, kκ⟩ := hball hd
  -- the conical function (proof of Proposition 18.8)
  have h2 := pinching_twelve_uniform hδ hδ'0 hRic' hμ p h2u
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨h, hh, hΔ, hhA, i1, hL1, iD, hΓ⟩ := conical_step1 hμ hν hε₁ hε₁2 hC0 hδ kδ.le kκ.le
    hRic p hν1 hL fun s hs hsb ↦ h35 δ' δ hδ'0 hδ'δ kδ.le M μ hμ hRic' p L hL h2 s hs (by linarith)
  have hGb := conical_grad hε₁ hε₁2 hδ kκ.le hRic p hh hΔ hhA
  have hbS := conical_b_set hμ hε₁ p hh hGb i1 hL1 iD hΓ
  -- (d) with threshold `θ`
  have hdh : ∀ y ∈ annulus p ε₁ 1, |h y - distFn p y ^ 2| ≤ θ := by
    have hA'U : annulus p (3 * ε₁ / 4) (3 / 2) ⊆ openAnnulus p (ε₁ / 4) 4 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    have hUΩ : openAnnulus p (ε₁ / 4) 4 ⊆ openAnnulus p (ε₁ / 8) 8 := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprem := conical_pointwise_premise (n := m + 1) (isOpen_openAnnulus p (ε₁ / 4) 4)
      hA'U ((hh.mono hUΩ).of_le (by simp)) hG0 (fun y hy ↦ hGb y hy.1.le hy.2.le) p
      (R := 3 / 2) (fun y hy ↦ (mem_annulus_iff_distFn.1 hy).2.le) hCd0
    have hA' : annulus p (3 * ε₁ / 4) (3 / 2) ⊆ openAnnulus p (ε₁ / 8) 8 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    have hγA : ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ ≤
        ENNReal.ofReal (p188Γ m ν ε₁ C δ) := by
      calc ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
          ≤ ∫⁻ y in openAnnulus p (ε₁ / 8) 8, ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ :=
            lintegral_mono_set hA'
        _ = ENNReal.ofReal (∫ y in openAnnulus p (ε₁ / 8) 8, |h y - distFn p y ^ 2| ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hΓ
    have hint : ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2),
        ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| ∂μ ≤ ENNReal.ofReal τ' := by
      have e : ∀ y, ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| =
          ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal |h y - distFn p y ^ 2| := fun y ↦ by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le), abs_div, abs_of_pos hCd0,
          div_eq_inv_mul]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal Cd⁻¹ * ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2),
            ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
          ≤ ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal (p188Γ m ν ε₁ C δ) := by gcongr
        _ = ENNReal.ofReal (Cd⁻¹ * p188Γ m ν ε₁ C δ) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le)).symm
        _ ≤ ENNReal.ofReal τ' := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_le_iff₀ hCd0]; exact kΓ.le
    intro y hy
    have key := h189 δ hδ kδ.le M μ hμ hRic p hν1
      (fun y ↦ (h y - distFn p y ^ 2) / Cd) hprem hint y hy
    simp only [abs_div, abs_of_pos hCd0] at key
    rwa [div_le_div_iff_of_pos_right hCd0] at key
  obtain ⟨w, hw, hwc, hwU⟩ := colding_cutoff (n := m + 1) hε₁ hh hΔ
  have hAU : annulus p ε₁ 1 ⊆ openAnnulus p (ε₁ / 2) 2 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  have hdw : ∀ y ∈ annulus p ε₁ 1, |w y - distFn p y ^ 2| ≤ θ := fun y hy ↦ by
    rw [(hwU y (hAU hy)).1]; exact hdh y hy
  have hKU : trajRegion p ε₁ η ⊆ openAnnulus p (ε₁ / 2) 2 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hKm : MeasurableSet (trajRegion p ε₁ η) := (isClosed_trajRegion p ε₁ η).measurableSet
  obtain ⟨iK, bK⟩ := hbS _ (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hKm
  have hBK : ∫⁻ y in trajRegion p ε₁ η,
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w y‖ ^ 2 - 4 * w y| ∂μ ≤
        ENNReal.ofReal (p188B m ν ε₁ C δ) := by
    calc ∫⁻ y in trajRegion p ε₁ η,
          ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w y‖ ^ 2 - 4 * w y| ∂μ = ∫⁻ y in trajRegion p ε₁ η,
          ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ :=
          setLIntegral_congr_fun hKm fun y hy ↦ by
            rw [(hwU y (hKU hy)).2.1, (hwU y (hKU hy)).1]
      _ = ENNReal.ofReal (∫ y in trajRegion p ε₁ η,
            |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal iK (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal bK
  have hB0' : 0 ≤ p188B m ν ε₁ C δ := (integral_nonneg fun _ ↦ abs_nonneg _).trans bK
  -- the volume of `B_r(x)`
  have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
    have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
      rw [hm1, mul_neg_one]
      exact neg_le_neg (mul_le_of_le_one_right (Nat.cast_nonneg m) kδ.le)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hνB : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)) :=
    (ENNReal.ofReal_le_ofReal hν1).trans ENNReal.ofReal_toReal_le
  have hxp : edist p x < ENNReal.ofReal 1 := mem_eball'.1 hx.1
  have hSμ := ofReal_le_measure_eball_of_mem (by omega) hRic1 hμ hxp hνB hr (by linarith)
  have hTB : T₀ * p188B m ν ε₁ C δ < κ * c₀ := by
    rw [mul_comm]; exact (lt_div_iff₀ hT₀0).1 kB
  have hxd := mem_annulus_iff_distFn.1 hx
  exact colding_flow_point hμ hw hwc (fun y hy ↦ (hwU y hy).2.2) (by positivity) hε₁ hη hη4
    hητ hrη hrε hθε hθη hθτ hκ0 hκ1 hκτ hdw hBK hB0' (by linarith) hxd.2 hSμ hTB

/-- **Colding's estimate (37), uniform version**: as `colding_37`, under
`Ric ≥ −(n − 1)δ′`, `δ′ ∈ [0, δ]`, and `|B_8(p)|/V(n, −δ′, 8) − |B_16(p)|/V(n, −δ′, 16) < δ`. -/
theorem colding_37_uniform (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ δ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ')) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel n (-δ') 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ') 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∃ y : M,
          |(edist p x).toReal + (edist x y).toReal - (edist p y).toReal| +
            |(edist x y).toReal - (1 - (edist p x).toReal)| < τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus is empty
    refine ⟨1, one_pos, fun δ _ _ δ' _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ x hx ↦ ?_⟩
    exfalso
    have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
    have := eq_of_edist_ne_top_of_dim_zero hx1
    subst this
    exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ₀, hδ₀, hmain⟩ := colding_37_uniform_connected.{u} m hν hε hτ
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ δ' hδ'0 hδ'δ M _ _ _ _ _ _ _ _ _ μ hμ hRic p h2u hν1 x hx ↦ ?_⟩
  set U := componentOpens (𝔼 (m + 1)) p with hUdef
  set pU : U := ⟨p, mem_componentOpens _ p⟩ with hpU
  have hball : ∀ r : ℝ, μ.comap Subtype.val (eball pU (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := fun r ↦
    comap_eball_component (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) μ p _
  have hxU : x ∈ (U : Set M) :=
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_lt (mem_eball'.1 hx.1))
  obtain ⟨y, hy⟩ := hmain δ hδ hδδ₀ δ' hδ'0 hδ'δ U (μ.comap Subtype.val)
    (isRiemannianVolume_comap U hμ) (ricciGE_restrict U hRic) pU
    (by rw [hball]; exact hν1) (by simp only [hball]; exact h2u) ⟨x, hxU⟩ hx
  exact ⟨y, hy⟩

end RicciGeometry
