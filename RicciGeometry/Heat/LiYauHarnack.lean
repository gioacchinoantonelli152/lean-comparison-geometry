module

public import RicciGeometry.Heat.LiYau
public import RicciGeometry.Heat.SpaceTimeChain
public import RicciGeometry.Manifold.LocalHopfRinow

/-!
# Theorem 11.6 (2): the parabolic Harnack inequality

For `M` complete and connected with `Ric ≥ 0`, `u > 0` a space-time smooth solution of the heat
equation, `0 < s < t`: `u(s, x) ≤ u(t, y) (t/s)^(n/2) exp(d(x, y)² / (4 (t - s)))`.

Proof: integrate `li_yau` along `τ ↦ (exp_x(τ v), s + τ (t - s))`, `v` from a minimizing geodesic
(`exists_expMap_eq_edist_of_isCompact`), against the antiderivative
`g(τ) = -τ d² / (4 (t - s)) - (n/2) log (s + τ (t - s))`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [hRB : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Parabolic Harnack inequality** (Theorem 11.6 (2)). -/
theorem li_yau_harnack [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : M) :
    u s x ≤ u t y * (t / s) ^ ((n : ℝ) / 2) *
      Real.exp ((edist x y).toReal ^ 2 / (4 * (t - s))) := by
  have hxy : edist x y ≠ ⊤ := edist_ne_top_of_connectedSpace x y
  have hK : IsCompact (closedEBall y (edist x y)) := by
    rw [← ENNReal.ofReal_toReal hxy]
    exact isCompact_closedEBall_of_completeSpace (n := n) y _
  obtain ⟨v, -, hvy, hvd, -⟩ := exists_expMap_eq_edist_of_isCompact (E := 𝔼 n) hxy hK
  set d : ℝ := (edist x y).toReal with hd
  have hdv : d = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v := by
    rw [hd, hvd]; exact ENNReal.toReal_ofReal (@norm_nonneg (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v)
  set c : ℝ := t - s with hc
  have hc0 : 0 < c := sub_pos.mpr hst
  set f : ℝ → M → ℝ := fun τ z ↦ Real.log (u τ z) with hfdef
  have hf := contMDiffOn_log_spaceTime hu hpos
  set σ : ℝ → ℝ := fun τ ↦ s + τ * c with hσdef
  have hσ : ∀ τ, HasDerivAt σ c τ := fun τ ↦ by
    exact (((hasDerivAt_id τ).mul_const c).const_add s).congr_deriv (one_mul c)
  have hσpos : ∀ τ, 0 ≤ τ → 0 < σ τ := fun τ hτ ↦ by
    simp only [hσdef]; positivity
  set γ : ℝ → M := fun τ ↦ expMap (E := 𝔼 n) x (τ • v : 𝔼 n) with hγdef
  set ℓ : ℝ → ℝ := fun τ ↦ f (σ τ) (γ τ) with hℓ
  set g : ℝ → ℝ := fun τ ↦ -(τ * (d ^ 2 / (4 * c))) - (n : ℝ) / 2 * Real.log (σ τ) with hgdef
  have hg : ∀ τ, 0 ≤ τ → HasDerivAt g (-(d ^ 2 / (4 * c)) - (n : ℝ) / 2 * (c / σ τ)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * (d ^ 2 / (4 * c))) (d ^ 2 / (4 * c)) τ := by
      simpa using (hasDerivAt_id τ).mul_const (d ^ 2 / (4 * c))
    have h2 := ((hσ τ).log (hσpos τ hτ).ne').const_mul ((n : ℝ) / 2)
    exact h1.neg.sub h2
  have hℓd : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∃ D : ℝ, HasDerivAt ℓ D τ ∧
      -(d ^ 2 / (4 * c)) - (n : ℝ) / 2 * (c / σ τ) ≤ D := by
    intro τ hτ0 hτ1
    have hdom : τ ∈ geodesicDomain x v := by
      rw [geodesicDomain_eq_univ]; trivial
    have h := hasDerivAt_spaceTime_comp_geodesic hf (hσ τ) (hσpos τ hτ0) hdom
    refine ⟨_, h, ?_⟩
    set B := deriv (fun s' ↦ f s' (γ τ)) (σ τ) with hBdef
    set a := ‖rgrad (E := 𝔼 n) (f (σ τ)) (γ τ)‖ with hadef
    have hLY := li_yau hRic hu hpos hheat (hσpos τ hτ0) (γ τ)
    have hnorm : ‖dExp x (τ • v) v‖ = d := by
      rw [hdv]; exact norm_dExp_smul_self hdom
    have hinner : -(a * d) ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ τ)) _
        (rgrad (E := 𝔼 n) (f (σ τ)) (γ τ)) (dExp x (τ • v) v) := by
      have := abs_real_inner_le_norm (rgrad (E := 𝔼 n) (f (σ τ)) (γ τ)) (dExp x (τ • v) v)
      rw [hnorm] at this
      exact neg_le_of_abs_le this
    have hBge : a ^ 2 - n / (2 * σ τ) ≤ B := by linarith [hLY]
    have hq : c * a ^ 2 - a * d + d ^ 2 / (4 * c) = (c * a - d / 2) ^ 2 / c := by
      field_simp; ring
    have hq0 : 0 ≤ (c * a - d / 2) ^ 2 / c := by positivity
    have hσ0 := hσpos τ hτ0
    have hcB : c * (a ^ 2 - n / (2 * σ τ)) ≤ c * B := mul_le_mul_of_nonneg_left hBge hc0.le
    have e : (n : ℝ) / 2 * (c / σ τ) = c * (n / (2 * σ τ)) := by field_simp
    rw [e]
    nlinarith [hq, hq0, hcB, hinner]
  have hmono : MonotoneOn (fun τ ↦ ℓ τ - g τ) (Icc 0 1) := by
    have hD : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ D : ℝ, HasDerivAt (fun τ ↦ ℓ τ - g τ) D τ ∧ 0 ≤ D := by
      intro τ hτ
      obtain ⟨D, hD1, hD2⟩ := hℓd τ hτ.1 hτ.2
      exact ⟨_, hD1.sub (hg τ hτ.1), by linarith⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨D, hD1, -⟩ := hD τ hτ
      exact hD1.continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      obtain ⟨D, hD1, -⟩ := hD τ (Ioo_subset_Icc_self hτ)
      exact hD1.differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      obtain ⟨D, hD1, hD2⟩ := hD τ (Ioo_subset_Icc_self hτ)
      rw [hD1.deriv]; exact hD2
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hγ0 : γ 0 = x := expMap_zero_smul x v
  have hγ1 : γ 1 = y := by simpa [hγdef] using hvy
  have hσ0 : σ 0 = s := by simp [hσdef]
  have hσ1 : σ 1 = t := by simp [hσdef, hc]
  simp only [hℓ, hgdef, hσ0, hσ1, hγ0, hγ1, hfdef] at h01
  have hlogle : Real.log (u s x) ≤ Real.log (u t y * (t / s) ^ ((n : ℝ) / 2) *
      Real.exp (d ^ 2 / (4 * c))) := by
    have ht0 : 0 < t := hs.trans hst
    have hup := hpos t y ht0
    have hts : 0 < t / s := div_pos ht0 hs
    have hpw : 0 < (t / s) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hts _
    have hex : 0 < Real.exp (d ^ 2 / (4 * c)) := Real.exp_pos _
    rw [Real.log_mul (mul_pos hup hpw).ne' hex.ne', Real.log_mul hup.ne' hpw.ne',
      Real.log_rpow hts, Real.log_exp, Real.log_div ht0.ne' hs.ne']
    simp only [zero_mul, neg_zero, zero_sub] at h01
    nlinarith [h01]
  have ht0 : 0 < t := hs.trans hst
  exact (Real.log_le_log_iff (hpos s x hs) (mul_pos (mul_pos (hpos t y ht0)
    (Real.rpow_pos_of_pos (div_pos ht0 hs) _)) (Real.exp_pos _))).mp hlogle

end RicciGeometry
