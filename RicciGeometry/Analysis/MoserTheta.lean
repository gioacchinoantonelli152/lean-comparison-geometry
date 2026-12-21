module

public import RicciGeometry.Analysis.MoserIteration
public import RicciGeometry.Analysis.MoserIterLemma
public import Mathlib.Analysis.Convex.Integral

/-!
# Theorem 15.14 for every `θ > 0`, normalized radius (smooth positive functions)

Setting of `le_moser_sup`: `M` modelled on `𝔼 n`, `n ≥ 1`, complete and connected, `Ric ≥ (n−1)k`,
`k ≤ 0`, `B = B_r(p)` with `k r² ≥ −1`, `F` of class `C²`, `F > 0`, `ΔF ≥ −λF` on `B`
(`0 ≤ λ`, `λ r² ≤ 1`).

* `le_moser_theta_local` (lecture notes, Theorem 15.14, Step 5, p. 93, pointwise at the centre and
  normalized radius): for every `θ > 0`,
  `F(p) ≤ moserThetaConst n θ · (|B|⁻¹ ∫_B F^θ)^{1/θ}`.

For `θ ≥ 2` it is `le_moser_sup` plus Jensen. For `0 < θ < 2` it is `le_moser_sup`,
`∫ F² ≤ (sup F)^{2−θ} ∫ F^θ`, Young's inequality and `iter_lemma`, applied to
`f(s) = sup_{B_s(p)} F`; `F` is bounded on `B` since closed balls are compact.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The constant of `le_moser_theta_local`. -/
def moserThetaConst (n : ℕ) (θ : ℝ) : ℝ :=
  if θ < 2 then
    iterConst (sobNu n / (θ / 2)) * (youngC (θ / 2) * moserB n ^ (1 / (θ / 2))) *
      2 ^ (sobNu n / (θ / 2))
  else moserB n * 4 ^ sobNu n

/-- Jensen: `|s|⁻¹ ∫_s f² ≤ (|s|⁻¹ ∫_s f^θ)^{2/θ}` for `θ ≥ 2`. -/
theorem avg_sq_le_avg_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs0 : μ s ≠ 0) (hsT : μ s ≠ ⊤) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {θ : ℝ} (hθ : 2 ≤ θ)
    (hi2 : IntegrableOn (fun x ↦ f x ^ (2 : ℝ)) s μ)
    (hiθ : IntegrableOn (fun x ↦ f x ^ θ) s μ) :
    (∫ x in s, f x ^ (2 : ℝ) ∂μ) / μ.real s ≤ ((∫ x in s, f x ^ θ ∂μ) / μ.real s) ^ (2 / θ) := by
  have hθ0 : 0 < θ := by linarith
  have hcomp : (fun x ↦ (f x ^ (2 : ℝ)) ^ (θ / 2)) = fun x ↦ f x ^ θ := by
    funext x; rw [← Real.rpow_mul (hf0 x)]; congr 1; ring
  have hj := (convexOn_rpow (p := θ / 2) (by linarith)).map_set_average_le
    (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by linarith))) isClosed_Ici hs0 hsT
    (Filter.Eventually.of_forall fun x ↦ (Set.mem_Ici.2 (Real.rpow_nonneg (hf0 x) _))) hi2
    (hiθ.congr (Filter.Eventually.of_forall fun x ↦ (congrFun hcomp x).symm))
  rw [setAverage_eq, setAverage_eq] at hj
  simp only [smul_eq_mul, hcomp] at hj
  have h0 : 0 ≤ (μ.real s)⁻¹ * ∫ x in s, f x ^ (2 : ℝ) ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg (fun x ↦ Real.rpow_nonneg (hf0 x) _))
  have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hj (by positivity : (0 : ℝ) ≤ 2 / θ)
  rw [← Real.rpow_mul h0, show θ / 2 * (2 / θ) = 1 by field_simp, Real.rpow_one] at this
  simpa [div_eq_inv_mul] using this

section Theta

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 15.14, `θ ≥ 2`**, at the centre of a normalized ball. -/
theorem le_moser_theta_of_two_le (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F) (hFpos : ∀ x, 0 < F x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamr : lam * r ^ 2 ≤ 1) {θ : ℝ} (hθ : 2 ≤ θ)
    (hsub : ∀ y ∈ eball p (ENNReal.ofReal r), -(lam * F y) ≤ rlap (𝔼 n) F y) :
    F p ≤ moserB n * 4 ^ sobNu n *
      ((∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ) /
        μ.real (eball p (ENNReal.ofReal r))) ^ (1 / θ) := by
  have hθ0 : 0 < θ := by linarith
  have hV0 : 0 < μ.real (eball p (ENNReal.ofReal r)) :=
    ENNReal.toReal_pos (measure_eball_pos hμ p hr).ne' (measure_eball_lt_top_of_connected hμ p r)
  have hle := le_moser_sup hn hk hRic hμ hr hkr hF hFpos hlam hlamr (ρ := r / 4) (σ := r / 2)
    (by positivity) (by linarith) (by linarith)
    (fun y hy ↦ hsub y (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy))
    (y := p) (by rw [mem_eball, edist_self]; exact ENNReal.ofReal_pos.2 (by positivity))
  have e : r / (r / 2 - r / 4) = 4 := by field_simp; norm_num
  rw [e] at hle
  have hFc : Continuous F := hF.continuous
  have hi2 := integrableOn_eball_of_continuous hμ
    (hFc.rpow_const (fun x ↦ Or.inl (hFpos x).ne') : Continuous fun x ↦ F x ^ (2 : ℝ)) p r
  have hiθ := integrableOn_eball_of_continuous hμ
    (hFc.rpow_const (fun x ↦ Or.inl (hFpos x).ne') : Continuous fun x ↦ F x ^ θ) p r
  have hmono : ∫ x in eball p (ENNReal.ofReal (r / 2)), F x ^ (2 : ℝ) ∂μ ≤
      ∫ x in eball p (ENNReal.ofReal r), F x ^ (2 : ℝ) ∂μ :=
    setIntegral_mono_set hi2 (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.zero_apply]; exact Real.rpow_nonneg (hFpos x).le _)
      (Filter.Eventually.of_forall (eball_subset_eball
        (ENNReal.ofReal_le_ofReal (by linarith))))
  have hjen := avg_sq_le_avg_rpow (μ := μ) (s := eball p (ENNReal.ofReal r))
    (measure_eball_pos hμ p hr).ne' (measure_eball_lt_top_of_connected hμ p r)
    (fun x ↦ (hFpos x).le) hθ hi2 hiθ
  have hnn : 0 ≤ (∫ x in eball p (ENNReal.ofReal (r / 2)), F x ^ (2 : ℝ) ∂μ) /
      μ.real (eball p (ENNReal.ofReal r)) :=
    div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hFpos x).le _) hV0.le
  have h1 : ((∫ x in eball p (ENNReal.ofReal (r / 2)), F x ^ (2 : ℝ) ∂μ) /
      μ.real (eball p (ENNReal.ofReal r))) ^ (1 / 2 : ℝ) ≤
      (((∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ) /
        μ.real (eball p (ENNReal.ofReal r))) ^ (2 / θ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hnn ((div_le_div_of_nonneg_right hmono hV0.le).trans hjen) (by norm_num)
  have hW0 : 0 ≤ (∫ x in eball p (ENNReal.ofReal r), F x ^ θ ∂μ) /
      μ.real (eball p (ENNReal.ofReal r)) :=
    div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hFpos x).le _) hV0.le
  rw [← Real.rpow_mul hW0, show 2 / θ * (1 / 2) = 1 / θ by field_simp] at h1
  have hB := moserB_nonneg n
  have h4 : 0 ≤ moserB n * (4 : ℝ) ^ sobNu n := by positivity
  calc F p ≤ _ := hle
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h4

end Theta

end RicciGeometry
