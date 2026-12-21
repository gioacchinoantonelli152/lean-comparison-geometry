module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import RicciGeometry.Analysis.SobolevDensity

/-!
# From the `L¹` to the `L^p` Sobolev inequality (Exercise 15.5)

If `(∫ |f|^{n/(n-1)})^{(n-1)/n} ≤ A ∫ |∇f| + B ∫ |f|` for all `f ∈ C_c^∞(M)`, then for `1 < p < n`
and `f ∈ C_c^∞(M)`
`‖f‖_{L^{np/(n-p)}} ≤ A · p(n-1)/(n-p) · ‖∇f‖_{L^p} + B ‖f‖_{L^p}`.
Proof: apply the `L¹` inequality (extended to Lipschitz functions by `sobolev_density`) to
`g = |f|^γ`, `γ = p(n-1)/(n-p) > 1`, and use Hölder's inequality with exponents `p/(p-1)` and `p`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- Chain rule for `|f|^γ`, `γ > 1`: `‖∇ |f|^γ‖ = γ |f|^{γ-1} ‖∇f‖`. -/
theorem norm_rgrad_abs_rpow {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ}
    (hγ : 1 < γ) (x : M) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ |f z| ^ γ) x‖ =
      γ * |f x| ^ (γ - 1) * ‖rgrad (E := 𝔼 n) f x‖ := by
  have hd : MDiffAt f x := (hf.of_le (by simp)).mdifferentiableAt one_ne_zero
  have hh := hasDerivAt_abs_rpow (f x) hγ
  refine (congrArg norm (rgrad_comp (E := 𝔼 n) (h := fun t : ℝ ↦ |t| ^ γ) (g := f)
    hh.differentiableAt hd)).trans ?_
  rw [norm_smul, hh.deriv, Real.norm_eq_abs]
  congr 1
  by_cases ha : f x = 0
  · simp [ha, Real.zero_rpow (by linarith : γ - 1 ≠ 0)]
  · rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < γ),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one (abs_ne_zero.2 ha)]
    ring

/-- Hölder for nonnegative continuous compactly supported functions. -/
theorem integral_mul_le_of_continuous_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ]
    {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) (hus : HasCompactSupport u)
    (hvs : HasCompactSupport v) (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) {P Q : ℝ}
    (h : P.HolderConjugate Q) :
    ∫ x, u x * v x ∂μ ≤ (∫ x, u x ^ P ∂μ) ^ (1 / P) * (∫ x, v x ^ Q ∂μ) ^ (1 / Q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg h (Eventually.of_forall hu0) (Eventually.of_forall hv0)
    (hu.memLp_of_hasCompactSupport hus) (hv.memLp_of_hasCompactSupport hvs)

/-- **Exercise 15.5.** The `L¹` Sobolev inequality implies the `L^p` one, `1 < p < n`. -/
theorem sobolev_p_of_sobolev_one [ConnectedSpace M] (hn : 2 ≤ n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
        A * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ + B * ∫ x, |f x| ∂μ)
    {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) (hfs : HasCompactSupport f) :
    (∫ x, |f x| ^ (n * p / (n - p)) ∂μ) ^ ((n - p) / (n * p)) ≤
      A * (p * (n - 1) / (n - p)) * (∫ x, ‖rgrad (E := 𝔼 n) f x‖ ^ p ∂μ) ^ (1 / p) +
        B * (∫ x, |f x| ^ p ∂μ) ^ (1 / p) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hp0 : 0 < p := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set γ : ℝ := p * (n - 1) / (n - p) with hγ
  have hγ1' : γ - 1 = n * (p - 1) / (n - p) := by rw [hγ]; field_simp; ring
  have hγ1 : 1 < γ := by
    have : 0 < (n : ℝ) * (p - 1) / (n - p) := div_pos (mul_pos (by linarith) hp1) hnp
    linarith
  set s : ℝ := n * p / (n - p) with hsdef
  have hs0 : 0 < s := div_pos (mul_pos (by linarith) hp0) hnp
  have hs1 : γ * ((n : ℝ) / (n - 1)) = s := by rw [hγ, hsdef]; field_simp
  have hs2 : (γ - 1) * (p / (p - 1)) = s := by rw [hγ1', hsdef]; field_simp
  have hexp : ((n : ℝ) - p) / (n * p) = 1 / s := by rw [hsdef]; field_simp
  have hexp2 : ((n : ℝ) - 1) / n = (p - 1) / p + 1 / s := by rw [hsdef]; field_simp; ring
  -- `g = |f|^γ` is `C¹` with compact support, hence Lipschitz
  have hgC1 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 1 (fun x ↦ |f x| ^ γ) := by
    have h1' : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ γ) := by
      simpa [Real.norm_eq_abs] using (contDiff_norm_rpow (E := ℝ) hγ1)
    exact h1'.contMDiff.comp (hf.of_le (by simp))
  have hgs : HasCompactSupport fun x ↦ |f x| ^ γ :=
    hfs.comp_left (g := fun t : ℝ ↦ |t| ^ γ) (by simp [Real.zero_rpow (by linarith : γ ≠ 0)])
  obtain ⟨b, hb⟩ := hf.continuous.bounded_above_of_compact_support hfs
  obtain ⟨L, hL0, hL⟩ := exists_bound_norm_rgrad hf hfs
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb (Classical.arbitrary M))
  have hC0 : 0 ≤ γ * b ^ (γ - 1) * L := by positivity
  have hLip : LipschitzWith (γ * b ^ (γ - 1) * L).toNNReal (fun x ↦ |f x| ^ γ) :=
    lipschitzWith_of_norm_rgrad_le (E := 𝔼 n) hgC1 fun y ↦ by
      rw [norm_rgrad_abs_rpow hf hγ1 y, Real.coe_toNNReal _ hC0]
      have hy : |f y| ^ (γ - 1) ≤ b ^ (γ - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (by simpa using hb y) (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hy (by linarith)) (hL y) (norm_nonneg _)
        (by positivity)
  have hmain : (∫ x, |(|f x| ^ γ)| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
      A * ∫ x, ‖rgrad (E := 𝔼 n) (fun z ↦ |f z| ^ γ) x‖ ∂μ + B * ∫ x, |(|f x| ^ γ)| ∂μ :=
    sobolev_density hμ (div_pos (by linarith) hn1) (div_nonneg hn1.le (by linarith)) h1 hLip hgs
  have e1 : ∀ x, |(|f x| ^ γ)| ^ ((n : ℝ) / ((n : ℝ) - 1)) = |f x| ^ s := fun x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), hs1]
  have e2 : ∀ x, ‖rgrad (E := 𝔼 n) (fun z ↦ |f z| ^ γ) x‖ =
      γ * (|f x| ^ (γ - 1) * ‖rgrad (E := 𝔼 n) f x‖) := fun x ↦ by
    rw [norm_rgrad_abs_rpow hf hγ1 x]; ring
  have e3 : ∀ x, |(|f x| ^ γ)| = |f x| ^ (γ - 1) * |f x| := fun x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases ha : f x = 0
    · simp [ha, Real.zero_rpow (by linarith : γ ≠ 0)]
    · rw [← Real.rpow_add_one (abs_ne_zero.2 ha), sub_add_cancel]
  rw [integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2),
    integral_congr_ae (Eventually.of_forall e3), integral_const_mul] at hmain
  -- Hölder
  have hconj : (p / (p - 1)).HolderConjugate p :=
    ((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl).symm
  have hu : Continuous fun x ↦ |f x| ^ (γ - 1) :=
    (hf.continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)
  have hus : HasCompactSupport fun x ↦ |f x| ^ (γ - 1) :=
    hfs.comp_left (g := fun t : ℝ ↦ |t| ^ (γ - 1)) (by simp [Real.zero_rpow (by linarith : γ - 1 ≠ 0)])
  have hu0 : ∀ x, 0 ≤ |f x| ^ (γ - 1) := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI : ∫ x, (|f x| ^ (γ - 1)) ^ (p / (p - 1)) ∂μ = ∫ x, |f x| ^ s ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    show (|f x| ^ (γ - 1)) ^ (p / (p - 1)) = |f x| ^ s
    rw [← Real.rpow_mul (abs_nonneg _), hs2]
  have hc : 1 / (p / (p - 1)) = (p - 1) / p := one_div_div _ _
  set I : ℝ := ∫ x, |f x| ^ s ∂μ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hG : Continuous fun x ↦ ‖rgrad (E := 𝔼 n) f x‖ := continuous_norm_rgrad hf
  have hGs : HasCompactSupport fun x ↦ ‖rgrad (E := 𝔼 n) f x‖ :=
    HasCompactSupport.intro hfs fun x hx ↦ by
      rw [PDE.rgrad_eq_zero_of_notMem_tsupport hx, norm_zero]
  have H1 := integral_mul_le_of_continuous_of_hasCompactSupport (μ := μ) hu hG hus hGs hu0
    (fun x ↦ norm_nonneg _) hconj
  have H2 := integral_mul_le_of_continuous_of_hasCompactSupport (μ := μ) hu hf.continuous.abs hus
    hfs.abs hu0 (fun x ↦ abs_nonneg _) hconj
  rw [hI, hc] at H1 H2
  have hGn : 0 ≤ (∫ x, ‖rgrad (E := 𝔼 n) f x‖ ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hFn : 0 ≤ (∫ x, |f x| ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hγ0 : 0 ≤ γ := by linarith
  have key : I ^ (((n : ℝ) - 1) / n) ≤ I ^ ((p - 1) / p) *
      (A * γ * (∫ x, ‖rgrad (E := 𝔼 n) f x‖ ^ p ∂μ) ^ (1 / p) +
        B * (∫ x, |f x| ^ p ∂μ) ^ (1 / p)) := by
    refine hmain.trans ?_
    calc _ ≤ A * (γ * (I ^ ((p - 1) / p) * (∫ x, ‖rgrad (E := 𝔼 n) f x‖ ^ p ∂μ) ^ (1 / p))) +
          B * (I ^ ((p - 1) / p) * (∫ x, |f x| ^ p ∂μ) ^ (1 / p)) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H1 hγ0) hA)
            (mul_le_mul_of_nonneg_left H2 hB)
      _ = _ := by ring
  rw [hexp]
  rcases hI0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
    positivity
  · rw [hexp2, Real.rpow_add hpos] at key
    exact le_of_mul_le_mul_left key (Real.rpow_pos_of_pos hpos _)

end RicciGeometry
