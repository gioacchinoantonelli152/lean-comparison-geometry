module

public import RicciGeometry.Topology.DegreeLevel

/-!
# Arc parametrization of the level set at the end times

`exists_param_boundary`: at a point `(t₀, x₀)` of `levelSet u U a v z` with `t₀ ∈ {0, 1}` and
`Du(x₀)` onto, the level set is, near `(t₀, x₀)`, the graph `t ↦ (t, u⁻¹(a + t • v + z))` over
`t ∈ [0, 1]` near `t₀` (inverse function theorem for `u` in the chart at `x₀`); reparametrized by
`θ ∈ [0, 1)` with `t = t₀ + σ ε θ`, `σ = 1 - 2 t₀`.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function Module
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem endSign_facts {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (1 - 2 * t₀) * (1 - 2 * t₀) = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) (1/2), t₀ + (1 - 2 * t₀) * s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) (1/2), t₀ + (1 - 2 * t₀) * s ∈ Ioo (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - 2 * t₀) * (t - t₀)) := by
  rcases ht₀ with rfl | rfl
  · refine ⟨by norm_num, fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · linarith [ht.1]
  · refine ⟨by norm_num, fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · nlinarith [ht.2]

theorem exists_param_boundary {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {a v z : 𝔼 n} {t₀ : ℝ} {x₀ : M}
    (hp : (t₀, x₀) ∈ levelSet u U a v z) (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hreg : Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x₀)) :
    ∃ γ₀ : ℝ → ℝ × M, IsLevelParam (levelSet u U a v z) (Ico 0 1) γ₀ ∧ γ₀ 0 = (t₀, x₀) ∧
      ∀ θ ∈ Ico (0 : ℝ) 1, θ ≠ 0 → (γ₀ θ).1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hσσ, hσIcc, hσIoo, hσpos⟩ := endSign_facts ht₀
  set σ := 1 - 2 * t₀
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀
  have hx₀s : x₀ ∈ φ.source := mem_extChartAt_source x₀
  set g := inChart u x₀
  set D := chartDomain n U x₀
  have hDo : IsOpen D := isOpen_chartDomain hU x₀
  have hg : ContDiffOn ℝ ∞ g D := contDiffOn_inChart hu x₀
  have hφx₀ : φ x₀ ∈ D := mem_chartDomain hx₀s hp.2.1
  have hgu : ∀ x ∈ φ.source, g (φ x) = u x := fun x hx => inChart_apply hx
  have hsurj : Surjective (fderiv ℝ g (φ x₀)) := (surjective_mfderiv_iff hU hu hx₀s hp.2.1).1 hreg
  have hbij : Bijective (fderiv ℝ g (φ x₀)) :=
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let Lq : (𝔼 n) ≃L[ℝ] 𝔼 n :=
    (LinearEquiv.ofBijective (fderiv ℝ g (φ x₀) : (𝔼 n) →ₗ[ℝ] 𝔼 n) hbij).toContinuousLinearEquiv
  have hcd : ContDiffAt ℝ ∞ g (φ x₀) := hg.contDiffAt (hDo.mem_nhds hφx₀)
  have hL : HasFDerivAt g (Lq : (𝔼 n) →L[ℝ] 𝔼 n) (φ x₀) := by
    have := (hcd.differentiableAt (by simp)).hasFDerivAt
    convert this using 1
    ext v
    rfl
  let P := hcd.toOpenPartialHomeomorph g hL (by simp)
  have hPs : φ x₀ ∈ P.source := hcd.mem_toOpenPartialHomeomorph_source hL _
  have hPg : ∀ w, P w = g w := fun _ => rfl
  let cf : ℝ → 𝔼 n := fun t => a + t • v + z
  have hcf : Continuous cf := (continuous_const.add (continuous_id.smul continuous_const)).add
    continuous_const
  have hcf0 : cf t₀ = P (φ x₀) := by
    rw [hPg, hgu x₀ hx₀s]
    have h : u x₀ - (a + t₀ • v) = z := hp.2.2
    show a + t₀ • v + z = u x₀
    rw [← h]
    abel
  have hcf0t : cf t₀ ∈ P.target := hcf0 ▸ P.map_source hPs
  have hnhds : {t : ℝ | cf t ∈ P.target ∧ P.symm (cf t) ∈ D} ∈ 𝓝 t₀ := by
    change cf ⁻¹' P.target ∩ (fun t => P.symm (cf t)) ⁻¹' D ∈ 𝓝 t₀
    refine inter_mem (hcf.continuousAt.preimage_mem_nhds (P.open_target.mem_nhds hcf0t)) ?_
    have hcont : ContinuousAt (fun t => P.symm (cf t)) t₀ :=
      (P.continuousAt_symm hcf0t).comp hcf.continuousAt
    refine hcont.preimage_mem_nhds (hDo.mem_nhds ?_)
    rw [hcf0, P.left_inv hPs]
    exact hφx₀
  obtain ⟨ε₁, hε₁, hε₁s⟩ := Metric.mem_nhds_iff.1 hnhds
  set ε := min ε₁ (1/2)
  have hε : 0 < ε := lt_min hε₁ (by norm_num)
  have hεh : ε ≤ 1/2 := min_le_right _ _
  set tf : ℝ → ℝ := fun θ => t₀ + σ * (ε * θ)
  have hgood : ∀ θ ∈ Icc (-1 : ℝ) 1 ∩ Ioo (-1) 1, cf (tf θ) ∈ P.target ∧ P.symm (cf (tf θ)) ∈ D := by
    intro θ hθ
    refine hε₁s ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have hσabs : |σ| = 1 := by
      rcases ht₀ with h | h <;> (simp only [σ, h]; norm_num)
    simp only [tf, add_sub_cancel_left, abs_mul, hσabs, one_mul, abs_of_pos hε]
    have : |θ| < 1 := abs_lt.2 hθ.2
    calc ε * |θ| < ε * 1 := mul_lt_mul_of_pos_left this hε
      _ ≤ ε₁ := by rw [mul_one]; exact min_le_left _ _
  have hdom : ∀ θ ∈ Ico (0 : ℝ) 1, θ ∈ Icc (-1 : ℝ) 1 ∩ Ioo (-1) 1 := fun θ hθ =>
    ⟨⟨by linarith [hθ.1], hθ.2.le⟩, ⟨by linarith [hθ.1], hθ.2⟩⟩
  have hsrange : ∀ θ ∈ Ico (0 : ℝ) 1, ε * θ ∈ Icc (0 : ℝ) (1/2) := fun θ hθ =>
    ⟨mul_nonneg hε.le hθ.1, by nlinarith [hθ.1, hθ.2, hεh, hε]⟩
  set w : ℝ → 𝔼 n := fun θ => P.symm (cf (tf θ))
  set γ₀ : ℝ → ℝ × M := fun θ => (tf θ, φ.symm (w θ))
  have htfc : Continuous tf := continuous_const.add (continuous_const.mul
    (continuous_const.mul continuous_id))
  have hwc : ContinuousOn w (Ico 0 1) :=
    P.continuousOn_symm.comp (hcf.comp htfc).continuousOn fun θ hθ => (hgood θ (hdom θ hθ)).1
  have hγc : ContinuousOn γ₀ (Ico 0 1) :=
    htfc.continuousOn.prodMk ((continuousOn_extChartAt_symm x₀).comp hwc
      fun θ hθ => (hgood θ (hdom θ hθ)).2.1)
  have hmaps : MapsTo γ₀ (Ico 0 1) (levelSet u U a v z) := by
    intro θ hθ
    have hgd := hgood θ (hdom θ hθ)
    refine ⟨hσIcc _ (hsrange θ hθ), hgd.2.2, ?_⟩
    have h1 : u (φ.symm (w θ)) = cf (tf θ) := by
      have : g (w θ) = cf (tf θ) := by rw [← hPg]; exact P.right_inv hgd.1
      exact this
    change u (φ.symm (w θ)) - (a + tf θ • v) = z
    rw [h1]
    simp only [cf]
    abel
  refine ⟨γ₀, ⟨hγc, ?_, hmaps, ?_⟩, ?_, ?_⟩
  · intro θ₁ _ θ₂ _ he
    have h := congrArg Prod.fst he
    simp only [γ₀, tf] at h
    have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσσ; norm_num at hσσ
    have := mul_left_cancel₀ hσ0 (add_left_cancel h)
    exact mul_left_cancel₀ hε.ne' this
  · intro V hV
    let Θf : ℝ → ℝ := fun t => σ * (t - t₀) / ε
    have hΘc : Continuous Θf :=
      (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
    let ψ : ℝ × M → ℝ × 𝔼 n := fun p => (Θf p.1, φ p.2)
    have hψc : ContinuousOn ψ (univ ×ˢ φ.source) :=
      (hΘc.comp continuous_fst).continuousOn.prodMk
        ((continuousOn_extChartAt x₀).comp continuous_snd.continuousOn fun p hp => hp.2)
    refine ⟨(univ ×ˢ φ.source) ∩ ψ ⁻¹' ((V ∩ Ioo (-1) 1) ×ˢ P.source),
      hψc.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_source x₀))
        ((hV.inter isOpen_Ioo).prod P.open_source), ?_⟩
    have hΘtf : ∀ θ, Θf (tf θ) = θ := fun θ => by
      simp only [Θf, tf]
      field_simp
      linear_combination θ * ε * hσσ
    ext ⟨t, x⟩
    constructor
    · rintro ⟨θ, ⟨hθV, hθ⟩, he⟩
      have hL := hmaps hθ
      rw [he] at hL
      refine ⟨hL, ?_⟩
      have hgd := hgood θ (hdom θ hθ)
      have hxe : x = φ.symm (w θ) := (congrArg Prod.snd he).symm
      have hte : t = tf θ := (congrArg Prod.fst he).symm
      have hxs : x ∈ φ.source := hxe ▸ φ.map_target hgd.2.1
      refine ⟨⟨mem_univ _, hxs⟩, ?_, ?_⟩
      · change Θf t ∈ V ∩ Ioo (-1) 1
        rw [hte, hΘtf]
        exact ⟨hθV, (hdom θ hθ).2⟩
      · change φ x ∈ P.source
        rw [hxe, φ.right_inv hgd.2.1]
        exact P.map_target hgd.1
    · rintro ⟨hL, ⟨-, hxs⟩, hΘ, hPx⟩
      change Θf t ∈ V ∩ Ioo (-1) 1 at hΘ
      change φ x ∈ P.source at hPx
      set θ := Θf t
      have hθ0 : 0 ≤ θ := div_nonneg (hσpos t hL.1) hε.le
      have hθI : θ ∈ Ico (0 : ℝ) 1 := ⟨hθ0, hΘ.2.2⟩
      have htf : tf θ = t := by
        simp only [tf, θ, Θf]
        field_simp
        linear_combination (t - t₀) * hσσ
      refine ⟨θ, ⟨hΘ.1, hθI⟩, ?_⟩
      have hcfx : cf t = P (φ x) := by
        rw [hPg, hgu x hxs]
        have h : u x - (a + t • v) = z := hL.2.2
        show a + t • v + z = u x
        rw [← h]
        abel
      simp only [γ₀, w, htf, hcfx, P.left_inv hPx, φ.left_inv hxs]
  · simp only [γ₀, tf, w, mul_zero, add_zero, hcf0, P.left_inv hPs, φ.left_inv hx₀s]
  · intro θ hθ hθ0
    exact hσIoo _ ⟨mul_pos hε (lt_of_le_of_ne hθ.1 (Ne.symm hθ0)),
      by nlinarith [hθ.1, hθ.2, hεh, hε]⟩

end RicciGeometry
