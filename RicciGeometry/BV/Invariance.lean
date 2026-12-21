module

public import RicciGeometry.BV.TVCongr
public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.Analysis.ChengYauEstimate

/-!
# Invariances of `|Df|(A)` and `P(E, A)`

* `tvOpen_congr_ae`: `|Df|(A)` depends on `f` only up to `μ`-a.e. equality on `A`;
* `tvOpen_affine`, `tvOpen_const_add`, `tvOpen_const_smul`: `|D(a f + c)|(A) = |a| |Df|(A)` (`a ≠ 0`), `|D(c + f)|(A) =
  |Df|(A)`, `|D(c f)|(A) = |c| |Df|(A)`;
* `perimeterIn_congr_ae`, `perimeterIn_compl`, `perimeterIn_inter_self`: `P(E, A)` depends on `E` up to null sets of
  `A`, `P(Eᶜ, A) = P(E, A)`, `P(E, A) = P(E ∩ A, A)`.

All are elementary consequences of the definition (the approximants `a u + c`, `a⁻¹ (v - c)`); no hypothesis on
the measure or on `M` beyond the structure needed to define `rgrad` is used.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] {μ : Measure M} {A : Set M}

/-- Admissibility of an approximation depends on `f` only up to `μ`-a.e. equality on `A`. -/
theorem isLipApprox_congr_ae {f g : M → ℝ} (h : ∀ᵐ x ∂μ.restrict A, f x = g x) {u : ℕ → M → ℝ} :
    IsLipApprox μ f A u ↔ IsLipApprox μ g A u := by
  have key : ∀ {f g : M → ℝ}, (∀ᵐ x ∂μ.restrict A, f x = g x) → IsLipApprox μ f A u →
      IsLipApprox μ g A u := fun {f g} h hu ↦ by
    refine ⟨hu.1, fun K hKA hK ↦ ?_⟩
    refine (hu.2 K hKA hK).congr fun k ↦ ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKA h] with x hx
    rw [hx]
  exact ⟨key h, key (h.mono fun x hx ↦ hx.symm)⟩

/-- **`|Df|(A)` depends on `f` only up to a.e. equality on `A`.** -/
theorem tvOpen_congr_ae {f g : M → ℝ} (h : ∀ᵐ x ∂μ.restrict A, f x = g x) :
    tvOpen n μ f A = tvOpen n μ g A := by
  unfold tvOpen
  refine iInf_congr fun u ↦ ?_
  simp only [isLipApprox_congr_ae h]

omit [MeasurableSpace M] in
/-- The gradient of `u + c` equals the gradient of `u` at every point. -/
theorem rgrad_add_const_all (c : ℝ) (u : M → ℝ) (y : M) :
    rgrad (E := 𝔼 n) (fun z ↦ u z + c) y = rgrad (E := 𝔼 n) u y := by
  by_cases hu : MDiffAt u y
  · exact rgrad_add_const c hu
  · have hg : ¬ MDiffAt (fun z ↦ u z + c) y := fun h ↦ hu (by
      have h2 := h.sub (mdifferentiableAt_const (c := c))
      have e : ((fun z ↦ u z + c) - fun _ : M ↦ c) = u := by funext z; simp
      rwa [e] at h2)
    rw [rgrad, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg, rgrad, mvfderiv,
      mfderiv_zero_of_not_mdifferentiableAt hu]
    simp

omit [MeasurableSpace M] in
/-- A constant multiple of a function locally Lipschitz on `A` is locally Lipschitz on `A`. -/
theorem locallyLipschitzOn_const_mul' (a : ℝ) {u : M → ℝ} (hu : LocallyLipschitzOn A u) :
    LocallyLipschitzOn A (fun x ↦ a * u x) := fun x hx ↦ by
  obtain ⟨K, t, ht, h⟩ := hu hx
  exact ⟨‖a‖₊ * K, t, ht, (lipschitzWith_smul a).comp_lipschitzOnWith h⟩

/-- One direction of the affine invariance: `|D(a f + c)|(A) ≤ |a| |Df|(A)` for `a ≠ 0`. -/
theorem tvOpen_affine_le {a : ℝ} (ha : a ≠ 0) (c : ℝ) (f : M → ℝ) :
    tvOpen n μ (fun x ↦ a * f x + c) A ≤ ENNReal.ofReal |a| * tvOpen n μ f A := by
  have hw0 : ENNReal.ofReal |a| ≠ 0 := by simpa using ha
  have hwt : ENNReal.ofReal |a| ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff hw0 hwt]
  refine le_iInf₂ fun u hu ↦ ?_
  rw [ENNReal.div_le_iff hw0 hwt]
  have hv : IsLipApprox μ (fun x ↦ a * f x + c) A (fun k x ↦ a * u k x + c) := by
    refine ⟨fun k ↦ ?_, fun K hKA hK ↦ ?_⟩
    · exact (locallyLipschitzOn_const_mul' a (hu.1 k)).add ((LocallyLipschitz.const c).locallyLipschitzOn)
    · have e : ∀ k, ∫⁻ x in K, ‖a * u k x + c - (a * f x + c)‖ₑ ∂μ =
          ENNReal.ofReal |a| * ∫⁻ x in K, ‖u k x - f x‖ₑ ∂μ := fun k ↦ by
        rw [← lintegral_const_mul' _ _ hwt]
        congr 1; funext x
        rw [show a * u k x + c - (a * f x + c) = a * (u k x - f x) by ring, enorm_mul,
          Real.enorm_eq_ofReal_abs]
      simp_rw [e]
      simpa using ENNReal.Tendsto.const_mul (hu.2 K hKA hK) (Or.inr hwt)
  have hE : ∀ k, ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ a * u k z + c) x‖ ∂μ =
      ENNReal.ofReal |a| * ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ := fun k ↦ by
    rw [← lintegral_const_mul' _ _ hwt]
    congr 1; funext x
    rw [rgrad_add_const_all, rgrad_const_mul, norm_smul, Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg _)]
  have h1 : tvOpen n μ (fun x ↦ a * f x + c) A ≤
      liminf (fun k ↦ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ a * u k z + c) x‖ ∂μ)
        atTop := by
    unfold tvOpen; exact iInf₂_le _ hv
  refine h1.trans (le_of_eq ?_)
  simp_rw [hE]
  rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hw0 hwt, mul_comm]

/-- **Affine invariance**: `|D(a f + c)|(A) = |a| |Df|(A)` for `a ≠ 0`. -/
theorem tvOpen_affine {a : ℝ} (ha : a ≠ 0) (c : ℝ) (f : M → ℝ) :
    tvOpen n μ (fun x ↦ a * f x + c) A = ENNReal.ofReal |a| * tvOpen n μ f A := by
  refine le_antisymm (tvOpen_affine_le ha c f) ?_
  have h2 := tvOpen_affine_le (n := n) (μ := μ) (A := A) (inv_ne_zero ha) (-c / a)
    (fun x ↦ a * f x + c)
  have hf : (fun x ↦ a⁻¹ * (a * f x + c) + (-c / a)) = f := by
    funext x; field_simp; ring
  rw [hf] at h2
  calc ENNReal.ofReal |a| * tvOpen n μ f A
      ≤ ENNReal.ofReal |a| * (ENNReal.ofReal |a⁻¹| * tvOpen n μ (fun x ↦ a * f x + c) A) :=
        mul_le_mul_right h2 _
    _ = tvOpen n μ (fun x ↦ a * f x + c) A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ ha]
        simp

/-- `|D(c + f)|(A) = |Df|(A)`. -/
theorem tvOpen_const_add (c : ℝ) (f : M → ℝ) :
    tvOpen n μ (fun x ↦ c + f x) A = tvOpen n μ f A := by
  have := tvOpen_affine (n := n) (μ := μ) (A := A) one_ne_zero c f
  simpa [add_comm] using this

/-- `|D(c f)|(A) = |c| |Df|(A)` (all `c`, including `c = 0`). -/
theorem tvOpen_const_smul (c : ℝ) (f : M → ℝ) :
    tvOpen n μ (c • f) A = ENNReal.ofReal |c| * tvOpen n μ f A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul]
    refine le_antisymm ?_ bot_le
    have hv : IsLipApprox μ (0 : M → ℝ) A (fun _ ↦ 0) :=
      ⟨fun _ ↦ (LocallyLipschitz.const 0).locallyLipschitzOn, fun K _ _ ↦ by simp⟩
    refine (iInf₂_le (f := fun (u : ℕ → M → ℝ) (_ : IsLipApprox μ (0 : M → ℝ) A u) ↦
      liminf (fun k ↦ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop)
      (fun _ ↦ 0) hv).trans (le_of_eq ?_)
    have h0 : ∀ x, rgrad (E := 𝔼 n) (0 : M → ℝ) x = 0 := fun x ↦ by
      have h1 := rgrad_const_mul (n := n) 0 (0 : M → ℝ) x
      simp only [zero_mul, zero_smul] at h1
      exact h1
    simp [h0]
  · have := tvOpen_affine (n := n) (μ := μ) (A := A) hc 0 f
    simpa [Pi.smul_def] using this

/-- `P(Eᶜ, A) = P(E, A)`. -/
theorem perimeterIn_compl (E : Set M) : perimeterIn n μ Eᶜ A = perimeterIn n μ E A := by
  have h := tvOpen_affine (n := n) (μ := μ) (A := A) (neg_ne_zero.2 one_ne_zero : (-1 : ℝ) ≠ 0) 1
    (E.indicator (1 : M → ℝ))
  unfold perimeterIn
  rw [← one_mul (tvOpen n μ (E.indicator (1 : M → ℝ)) A)]
  convert h using 2
  · funext x
    by_cases hx : x ∈ E <;> simp [hx]
  · simp

/-- `P(E, A)` depends on `E` only up to `μ`-null sets of `A`. -/
theorem perimeterIn_congr_ae {E E' : Set M} (h : E =ᵐ[μ.restrict A] E') :
    perimeterIn n μ E A = perimeterIn n μ E' A :=
  tvOpen_congr_ae (indicator_ae_eq_of_ae_eq_set h)

variable [BorelSpace M] in
/-- `P(E, A) = P(E ∩ A, A)`. -/
theorem perimeterIn_inter_self (E : Set M) : perimeterIn n μ (E ∩ A) A = perimeterIn n μ E A :=
  tvOpen_congr_of_eqOn n fun x hx ↦ by
    by_cases hxE : x ∈ E <;> simp [hxE, hx]

end RicciGeometry
