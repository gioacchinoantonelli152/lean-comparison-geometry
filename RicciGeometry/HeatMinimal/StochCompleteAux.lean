module

public import RicciGeometry.HeatConstruct.MaxPrinciple

/-!
# Stochastic completeness: Yau's maximum-point argument

`hm_yau_bound` is the abstract
maximum-point step. Let `m ≥ 0` be smooth on `W × (0,∞)` (`W` open) with `∂_t m = Δ m`, let `ψ ≥ 0`
be continuous with upper `C²` barriers `β` (`β ≥ ψ` near `x`, `β x = ψ x`, `Δβ(x) ≤ C₀ + η` for
every `η > 0`), and let `K_R = {ψ ≤ R} ⊆ W` be compact. If `1 - m(·, τ) ≤ δ` on `K_R`, then
`1 - m(x,t) ≤ (ψ x + C₀ t)/R + δ(1 + t)` on `K_R × [τ, T]`.

Proof: `v = 1 - m - (ψ + C₀ t)/R - δ(1+t)` attains its maximum over the compact `K_R × [τ,T]` at
some `(x₀,t₀)`. If the maximum were positive then `t₀ ≠ τ` (there `v ≤ -δτ < 0`) and `ψ x₀ ≠ R`
(there `v ≤ -m - δ < 0`). So `x₀` is a spatial local maximum inside the open `{ψ < R}`, and
`m(·,t₀) + β/R` has a local minimum at `x₀`: `Δm(x₀,t₀) ≥ -(C₀+η)/R`. In time, the one-sided
maximum gives `∂_t m(x₀,t₀) ≤ -C₀/R - δ`. With `η = δR/2` the heat equation is contradicted.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The `x`-slice at a fixed positive time of a function smooth on `W × (0,∞)` is `C²` at points
of the open set `W`. -/
theorem hm_slice_contMDiffAt {m : M → ℝ → ℝ} {W : Set M} (hW : IsOpen W)
    (hsm : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ m q.1 q.2) (W ×ˢ Ioi 0))
    {x : M} (hx : x ∈ W) {t : ℝ} (ht : 0 < t) :
    ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ m z t) x := by
  have h1 : ContMDiffAt (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ m q.1 q.2) (x, t) :=
    hsm.contMDiffAt ((hW.prod isOpen_Ioi).mem_nhds ⟨hx, ht⟩)
  have h2 : ContMDiffAt 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) ∞ (fun z : M ↦ (z, t)) x :=
    contMDiffAt_id.prodMk contMDiffAt_const
  refine (h1.comp x h2).of_le ?_
  simp

/-- **Yau's maximum-point bound** (abstract form). -/
theorem hm_yau_bound {m : M → ℝ → ℝ} {ψ : M → ℝ} {W : Set M} {C₀ R δ τ T : ℝ}
    (hW : IsOpen W) (hψc : Continuous ψ) (hψ0 : 0 ≤ ψ) (hK : IsCompact {x | ψ x ≤ R})
    (hKW : {x | ψ x ≤ R} ⊆ W) (hR : 0 < R) (hδ : 0 < δ) (hτ : 0 < τ) (hC₀ : 0 ≤ C₀)
    (hsm : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ m q.1 q.2) (W ×ˢ Ioi 0))
    (hheat : ∀ x ∈ W, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ m x s) (rlap (𝔼 n) (fun z ↦ m z t) x) t)
    (hnn : ∀ x ∈ W, ∀ t, 0 < t → 0 ≤ m x t)
    (hbar : ∀ x η, 0 < η → ∃ β : M → ℝ, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 β x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ β y) ∧ β x = ψ x ∧ rlap (𝔼 n) β x ≤ C₀ + η)
    (hinit : ∀ x, ψ x ≤ R → 1 - m x τ ≤ δ) :
    ∀ x, ψ x ≤ R → ∀ t ∈ Icc τ T, 1 - m x t ≤ (ψ x + C₀ * t) / R + δ * (1 + t) := by
  set v : M × ℝ → ℝ := fun q ↦ 1 - m q.1 q.2 - (ψ q.1 + C₀ * q.2) / R - δ * (1 + q.2) with hv
  set S : Set (M × ℝ) := {x | ψ x ≤ R} ×ˢ Icc τ T with hS
  intro x₁ hx₁ t₁ ht₁
  by_contra hneg
  have hv1 : 0 < v (x₁, t₁) := by simp only [hv]; linarith
  have hSc : IsCompact S := hK.prod isCompact_Icc
  have hSW : S ⊆ W ×ˢ Ioi 0 := fun q hq ↦ ⟨hKW hq.1, lt_of_lt_of_le hτ hq.2.1⟩
  have hvc : ContinuousOn v S := by
    have hmc : ContinuousOn (fun q : M × ℝ ↦ m q.1 q.2) S := hsm.continuousOn.mono hSW
    have hψq : Continuous fun q : M × ℝ ↦ ψ q.1 := hψc.comp continuous_fst
    exact ((continuousOn_const.sub hmc).sub ((hψq.add (continuous_const.mul
      continuous_snd)).div_const R).continuousOn).sub
      (continuous_const.mul (continuous_const.add continuous_snd)).continuousOn
  obtain ⟨⟨x₀, t₀⟩, hq₀, hmax⟩ := hSc.exists_isMaxOn ⟨(x₁, t₁), hx₁, ht₁⟩ hvc
  have hpos : 0 < v (x₀, t₀) := lt_of_lt_of_le hv1 (hmax ⟨hx₁, ht₁⟩)
  obtain ⟨hx₀R, ht₀τ, ht₀T⟩ := hq₀
  simp only [mem_ofPred_eq] at hx₀R
  have hx₀W : x₀ ∈ W := hKW hx₀R
  have ht₀ : 0 < t₀ := lt_of_lt_of_le hτ ht₀τ
  have hm₀ : 0 ≤ m x₀ t₀ := hnn x₀ hx₀W t₀ ht₀
  -- the initial time is excluded
  have hτlt : τ < t₀ := by
    refine lt_of_le_of_ne ht₀τ fun h ↦ ?_
    subst h
    have h1 := hinit x₀ hx₀R
    have h2 : 0 ≤ (ψ x₀ + C₀ * τ) / R := div_nonneg (add_nonneg (hψ0 x₀) (mul_nonneg hC₀ hτ.le)) hR.le
    have : v (x₀, τ) ≤ -(δ * τ) := by simp only [hv]; nlinarith
    nlinarith
  -- the boundary `ψ = R` is excluded
  have hψlt : ψ x₀ < R := by
    refine lt_of_le_of_ne hx₀R fun h ↦ ?_
    have h2 : (ψ x₀ + C₀ * t₀) / R = 1 + C₀ * t₀ / R := by rw [h, add_div, div_self hR.ne']
    have h3 : 0 ≤ C₀ * t₀ / R := div_nonneg (mul_nonneg hC₀ ht₀.le) hR.le
    have : v (x₀, t₀) ≤ -δ := by
      simp only [hv]; rw [h2]; nlinarith
    linarith
  -- spatial step: the Laplacian bound from the barrier
  set η : ℝ := δ * R / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨β, hβs, hβle, hβx, hβΔ⟩ := hbar x₀ η hη0
  have hms : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ m z t₀) x₀ := hm_slice_contMDiffAt hW hsm hx₀W ht₀
  have hβs' : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ R⁻¹ * β z) x₀ := contMDiffAt_const.mul hβs
  have hmin : IsLocalMin ((fun z ↦ m z t₀) + fun z ↦ R⁻¹ * β z) x₀ := by
    have hopen : {z | ψ z < R} ∈ 𝓝 x₀ := (isOpen_lt hψc continuous_const).mem_nhds hψlt
    filter_upwards [hopen, hβle] with z hz hzβ
    have hle := hmax (show (z, t₀) ∈ S from ⟨le_of_lt hz, ht₀τ, ht₀T⟩)
    simp only [hv, mem_ofPred_eq] at hle
    have e1 : (ψ z + C₀ * t₀) / R = R⁻¹ * ψ z + C₀ * t₀ / R := by field_simp
    have e2 : (ψ x₀ + C₀ * t₀) / R = R⁻¹ * ψ x₀ + C₀ * t₀ / R := by field_simp
    rw [e1, e2] at hle
    have hRi : 0 < R⁻¹ := inv_pos.2 hR
    simp only [Pi.add_apply, hβx]
    nlinarith [mul_le_mul_of_nonneg_left hzβ hRi.le]
  have hlap := heatMax_rlap_nonneg_of_isLocalMin (hms.add hβs') hmin
  rw [rlap_add_apply hms hβs', rlap_const_mul_apply R⁻¹ hβs] at hlap
  have hlap' : -(R⁻¹ * (C₀ + η)) ≤ rlap (𝔼 n) (fun z ↦ m z t₀) x₀ := by
    have := mul_le_mul_of_nonneg_left hβΔ (inv_pos.2 hR).le
    linarith
  -- time step
  have hd := hheat x₀ hx₀W t₀ ht₀
  set L := rlap (𝔼 n) (fun z ↦ m z t₀) x₀ with hL
  have hg : HasDerivAt (fun s ↦ 1 - m x₀ s - (ψ x₀ + C₀ * s) / R - δ * (1 + s))
      (0 - L - (0 + C₀ * 1) / R - δ * (0 + 1)) t₀ :=
    (((hasDerivAt_const t₀ (1 : ℝ)).sub hd).sub
      (((hasDerivAt_const t₀ (ψ x₀)).add ((hasDerivAt_id t₀).const_mul C₀)).div_const R)).sub
      (((hasDerivAt_const t₀ (1 : ℝ)).add (hasDerivAt_id t₀)).const_mul δ)
  have htime := nonneg_of_hasDerivAt_of_isMaxOn_Ioc hτlt hg fun s hs ↦
    hmax (show (x₀, s) ∈ S from ⟨hx₀R, hs.1.le, hs.2.trans ht₀T⟩)
  -- contradiction
  have e3 : R⁻¹ * (C₀ + η) = C₀ / R + δ / 2 := by rw [hη]; field_simp
  have e4 : (0 + C₀ * 1) / R = C₀ / R := by ring
  rw [e3] at hlap'
  rw [e4] at htime
  linarith

end RicciGeometry
