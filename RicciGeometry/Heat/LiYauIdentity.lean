module

public import RicciGeometry.Heat.SpaceTimeLap
public import IntermediateCurvature.Analysis.ChengYauPoisson
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.PDE.Poisson4
public import IntermediateCurvature.PDE.Sobolev
public import IntermediateCurvature.Splitting.Polarization

/-!
# The log identity and the Li-Yau differential inequality at a point

For `u > 0` space-time smooth with `∂ₜu = Δu` and `f = log u`:

* `li_yau_log_identity`: `∂ₜf = Δf + |∇f|²` (pointwise);
* `contMDiffOn_log_spaceTime`: `log ∘ u` is again space-time smooth;
* `li_yau_diff_ineq`: for `Ric ≥ 0`, `0 < n`, `ε < t`, `α` arbitrary, `s = t - ε`,
  `F(τ, z) = (τ - ε)(|∇f|²(τ, z) - α ∂ₜf(τ, z))`: the function `τ ↦ F(τ, x)` has a time derivative `Fₜ` at `t`
  and
  `-2 ⟨∇f, ∇F⟩ + (2 s / n) (|∇f|² - ∂ₜf)² - F / s ≤ ΔF - Fₜ`  (at `(t, x)`, `F(t, ·)` in space).
  This is exactly the hypothesis `hdiff` of `li_yau_max_point_algebra`.
* `contMDiffAt_liYauF`: `z ↦ F(t, z)` is `C²` at `x` (needed by the maximum-point argument).

Derivation: `∂ₜ|∇f|² = 2⟨∇f, ∇ḟ⟩`, `∂ₜḟ = Δḟ + 2⟨∇f, ∇ḟ⟩` (log identity),
`ΔF = s(Δ|∇f|² - αΔḟ)`, and Bochner `Δ|∇f|² ≥ (2/n)(Δf)² + 2⟨∇f, ∇Δf⟩` with
`∇Δf = ∇ḟ - ∇|∇f|²`, `Δf = ḟ - |∇f|²`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `log ∘ u` of a positive space-time smooth function is space-time smooth. -/
theorem contMDiffOn_log_spaceTime {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry fun t x ↦ Real.log (u t x))
      (Ioi 0 ×ˢ univ) := by
  intro p hp
  have h := (Real.contDiffAt_log.mpr (hpos p.1 p.2 hp.1).ne').contMDiffAt.comp_contMDiffWithinAt
    p (hu p hp)
  exact h

/-- **Log identity.** `∂ₜ log u = Δ log u + |∇ log u|²` for `u > 0` with `∂ₜu = Δu`. -/
theorem li_yau_log_identity {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {t : ℝ} (ht : 0 < t) (x : M) :
    deriv (fun s ↦ Real.log (u s x)) t =
      rlap (𝔼 n) (fun y ↦ Real.log (u t y)) x +
        ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 := by
  have h1 : HasDerivAt (fun s ↦ Real.log (u s x)) (rlap (𝔼 n) (u t) x / u t x) t :=
    (hheat t x ht).log (hpos t x ht).ne'
  have hv : CMDiffAt 2 (u t) x :=
    ((contMDiff_spaceSlice hu ht) x).of_le (by norm_num)
  rw [h1.deriv, rlap_log_of_rlap_eq hv (hpos t x ht) rfl]
  have : cyQ n (u t) x = ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 := by
    unfold cyQ
    exact real_inner_self_eq_norm_sq _
  rw [this]
  ring

/-- Additivity of `Δ` for a difference of `C²` functions (local helper). -/
theorem ly_rlap_sub {f g : M → ℝ} {x : M} (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) :
    rlap (𝔼 n) (fun z ↦ f z - g z) x = rlap (𝔼 n) f x - rlap (𝔼 n) g x := by
  have e : (fun z ↦ f z - g z) = f + fun z ↦ (-1) * g z := funext fun z ↦ by
    simp only [Pi.add_apply]; ring
  have hg' : CMDiffAt 2 (fun z ↦ (-1) * g z) x := contMDiffAt_const.mul hg
  rw [e, rlap_add_apply hf hg', rlap_const_mul_apply (-1) hg]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `∇` of a difference at a point of differentiability (local helper). -/
theorem ly_rgrad_sub {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) :
    rgrad (E := 𝔼 n) (fun z ↦ f z - g z) x = rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) g x :=
  rgrad_sub hf hg

/-- The Li-Yau auxiliary function `z ↦ (t - ε)(|∇f|² - α ∂ₜf)(t, z)`, `f = log u`, is `C²` at every `x`. -/
theorem contMDiffAt_liYauF {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x) {ε α t : ℝ} (ht : 0 < t) (x : M) :
    CMDiffAt 2 (fun z ↦ (t - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) z‖ ^ 2 -
      α * deriv (fun s ↦ Real.log (u s z)) t)) x := by
  have hf := contMDiffOn_log_spaceTime hu hpos
  have hft : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun y ↦ Real.log (u t y)) := contMDiff_spaceSlice hf ht
  have hD : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun y ↦ deriv (fun s ↦ Real.log (u s y)) t) :=
    contMDiff_spaceSlice (contMDiffOn_timeDeriv hf) ht
  have hf3 : CMDiffAt 3 (fun y ↦ Real.log (u t y)) x := (hft x).of_le (by norm_num)
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf3
  have hQ := contMDiffAt_inner_two hgf hgf
  have hQ' : CMDiffAt 2 (fun z ↦ ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) z‖ ^ 2) x := by
    refine hQ.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    exact (real_inner_self_eq_norm_sq _).symm
  exact contMDiffAt_const.mul (hQ'.sub (contMDiffAt_const.mul ((hD x).of_le (by norm_num))))

/-- **Li-Yau differential inequality at a point**.  `f = log u`, `s = t - ε`,
`F(τ, z) = (τ - ε)(|∇f|² - α ∂ₜf)`.  Then `τ ↦ F(τ, x)` has a derivative `Fₜ` at `t` and
`-2 ⟨∇f, ∇F⟩ + (2 s / n)(|∇f|² - ∂ₜf)² - F / s ≤ ΔF - Fₜ` at `(t, x)` (`F(t, ·)` in space). -/
theorem li_yau_diff_ineq (hn : 0 < n) (hRic : RicciGE n M 0) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {ε α t : ℝ} (ht : 0 < t) (hεt : ε < t) (x : M) :
    ∃ Ft : ℝ, HasDerivAt (fun τ ↦ (τ - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u τ y)) x‖ ^ 2 -
        α * deriv (fun s ↦ Real.log (u s x)) τ)) Ft t ∧
      -2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _
          (rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x)
          (rgrad (E := 𝔼 n) (fun z ↦ (t - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) z‖ ^ 2 -
            α * deriv (fun s ↦ Real.log (u s z)) t)) x) +
        2 * (t - ε) / n * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
          deriv (fun s ↦ Real.log (u s x)) t) ^ 2 -
        (t - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
          α * deriv (fun s ↦ Real.log (u s x)) t) / (t - ε) ≤
      rlap (𝔼 n) (fun z ↦ (t - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) z‖ ^ 2 -
        α * deriv (fun s ↦ Real.log (u s z)) t)) x - Ft := by
  have hf := contMDiffOn_log_spaceTime hu hpos
  have hid : ∀ τ, 0 < τ → ∀ y, deriv (fun s ↦ Real.log (u s y)) τ =
      rlap (𝔼 n) (fun z ↦ Real.log (u τ z)) y +
        ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u τ z)) y‖ ^ 2 :=
    fun τ hτ y ↦ li_yau_log_identity hu hpos hheat hτ y
  obtain ⟨f, hfe⟩ : ∃ f : ℝ → M → ℝ, ∀ τ y, Real.log (u τ y) = f τ y :=
    ⟨fun τ y ↦ Real.log (u τ y), fun _ _ ↦ rfl⟩
  simp only [hfe] at hf hid ⊢
  have hfu : (uncurry fun τ y ↦ f τ y) = uncurry f := rfl
  -- time derivatives
  have hY := hasDerivAt_norm_sq_rgrad hf ht x
  have hLap := hasDerivAt_rlap hf ht x
  have hZ : HasDerivAt (fun τ ↦ deriv (fun s ↦ f s x) τ)
      (rlap (𝔼 n) (fun y ↦ deriv (fun s ↦ f s y) t) x +
        2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) (f t) x)
          (rgrad (E := 𝔼 n) (fun y ↦ deriv (fun s ↦ f s y) t) x)) t := by
    refine (hLap.add hY).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact hid τ hτ x
  have hF := ((hasDerivAt_id t).sub_const ε).mul (hY.sub (hZ.const_mul α))
  refine ⟨_, hF, ?_⟩
  -- spatial calculus
  set D : M → ℝ := fun y ↦ deriv (fun s ↦ f s y) t with hDdef
  have hft : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (f t) := contMDiff_spaceSlice hf ht
  have hDs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ D := contMDiff_spaceSlice (contMDiffOn_timeDeriv hf) ht
  have hf3 : CMDiffAt 3 (f t) x := (hft x).of_le (by norm_num)
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf3
  set yf : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) (f t) z, rgrad (E := 𝔼 n) (f t) z⟫ with hyfdef
  have hyf : CMDiffAt 2 yf x := contMDiffAt_inner_two hgf hgf
  have hyn : ∀ z, ‖rgrad (E := 𝔼 n) (f t) z‖ ^ 2 = yf z := fun z ↦
    (real_inner_self_eq_norm_sq _).symm
  have hD2 : CMDiffAt 2 D x := (hDs x).of_le (by norm_num)
  have hαD : CMDiffAt 2 (fun z ↦ α * D z) x := contMDiffAt_const.mul hD2
  have hyD : CMDiffAt 2 (fun z ↦ yf z - α * D z) x := hyf.sub hαD
  have hFfun : (fun z ↦ (t - ε) * (‖rgrad (E := 𝔼 n) (f t) z‖ ^ 2 -
      α * deriv (fun s ↦ f s z) t)) = fun z ↦ (t - ε) * (yf z - α * D z) := by
    funext z; rw [hyn z]
  rw [hFfun]
  rw [rlap_const_mul_apply (t - ε) hyD, ly_rlap_sub hyf hαD, rlap_const_mul_apply α hD2,
    rgrad_const_mul, ly_rgrad_sub (hyf.mdifferentiableAt two_ne_zero)
      (hαD.mdifferentiableAt two_ne_zero), rgrad_const_mul α D x]
  -- Bochner
  have hb := rlap_inner_rgrad_self_ge hn hRic hf3
  have hwfun : rlap (𝔼 n) (f t) = fun z ↦ D z - yf z := by
    funext z
    have h1 := hid t ht z
    have h2 := hyn z
    show rlap (𝔼 n) (f t) z = deriv (fun s ↦ f s z) t - yf z
    linarith
  have hgw : rgrad (E := 𝔼 n) (rlap (𝔼 n) (f t)) x =
      rgrad (E := 𝔼 n) D x - rgrad (E := 𝔼 n) yf x := by
    rw [hwfun]
    exact ly_rgrad_sub (hD2.mdifferentiableAt two_ne_zero) (hyf.mdifferentiableAt two_ne_zero)
  have hwx : rlap (𝔼 n) (f t) x = D x - yf x := by rw [hwfun]
  rw [hgw, hwx, inner_sub_right] at hb
  have hyx : ‖rgrad (E := 𝔼 n) (f t) x‖ ^ 2 = yf x := hyn x
  rw [hyn x] at hb ⊢
  simp only [inner_smul_right, inner_sub_right]
  have hs : t - ε ≠ 0 := (sub_pos.mpr hεt).ne'
  have hs0 : 0 ≤ t - ε := (sub_pos.mpr hεt).le
  have hdiv : (t - ε) * (yf x - α * deriv (fun s ↦ f s x) t) / (t - ε) =
      yf x - α * deriv (fun s ↦ f s x) t := mul_div_cancel_left₀ _ hs
  have key : (t - ε) * (2 / n * (D x - yf x) ^ 2 + 2 * (⟪rgrad (E := 𝔼 n) (f t) x, rgrad (E := 𝔼 n) D x⟫ -
      ⟪rgrad (E := 𝔼 n) (f t) x, rgrad (E := 𝔼 n) yf x⟫)) ≤ (t - ε) * rlap (𝔼 n) yf x :=
    mul_le_mul_of_nonneg_left (by linarith [hb]) hs0
  have e : 2 * (t - ε) / n * (yf x - deriv (fun s ↦ f s x) t) ^ 2 =
      (t - ε) * (2 / n * (D x - yf x) ^ 2) := by
    show 2 * (t - ε) / n * (yf x - D x) ^ 2 = _
    ring
  simp only [Pi.sub_apply, id, hyx]
  rw [hdiv, e]
  show _ ≤ _
  nlinarith [key]

end RicciGeometry
