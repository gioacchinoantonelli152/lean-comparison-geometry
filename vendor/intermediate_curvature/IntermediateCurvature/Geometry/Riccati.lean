module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Chebyshev
public import IntermediateCurvature.Geometry.ModelSpace

/-!
# Riccati / Jacobi comparison

Pure real analysis, independent of manifolds. Let `A : ℝ → Matrix ι ι ℝ` solve the matrix Jacobi
equation `A'' + R A = 0` on `[0, T)` with `A 0 = 0`, `A' 0 = 1`, `R t` symmetric, and suppose the
trace (Ricci) lower bound `tr R(t) ≥ m κ` (`m = card ι`) and `det A > 0` on `(0, T)`. Then

* `sn κ > 0` on `(0, T)` (in particular `T ≤ π/√κ` when `κ > 0` and `m ≥ 1`):
  `sn_pos_of_jacobi`;
* `t ↦ det A(t) / sn_κ(t)^m` is nonincreasing on `(0, T)`: `antitoneOn_det_div_sn_pow`;
* `det A(t) ≤ sn_κ(t)^m` on `(0, T)`: `det_le_sn_pow`.

In the geometric application `A` is the matrix of Jacobi fields along a unit-speed radial geodesic
in a parallel orthonormal frame of `γ'^⊥` (`m = n - 1`), `R t = (⟨R(e_i, γ')γ', e_j⟩)`, so that
`tr R = Ric(γ', γ')`, and `det A` is the volume density in polar coordinates.

Derivatives of matrix-valued functions are expressed entrywise
(`∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t`), so no norm on matrices is needed.

## Proof
`θ = det A` satisfies Jacobi's formula `θ' = θ · u`, `u = tr U`, `U = A' A⁻¹` (`hasDerivAt_det`,
`sum_det_updateCol_eq`). The Wronskian `A'ᵀ A - Aᵀ A'` is constant (`R` symmetric), hence zero,
so `U` is symmetric; `U' = -R - U²` gives the Riccati inequality `u' + u²/m + m κ ≤ 0`
(`tr U² ≥ (tr U)²/m`). The scalar part (`riccati_comparison`) puts `h = θ^{1/m}`, which satisfies
`h'' + κ h ≤ 0`, and applies the Sturm argument to `F = h' sn_κ - h sn_κ'`: `F' = (h'' + κh) sn_κ ≤ 0`
where `sn_κ ≥ 0`, `F → 0` at `0⁺` (because `t u(t) → m`), so `F ≤ 0`, i.e. `(h / sn_κ)' ≤ 0`.
-/

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Topology

namespace IntermediateCurvature

/-! ### Scalar Riccati comparison -/

/-- **Scalar Riccati comparison** (trace form of BG1). Let `θ > 0` on `(0, T)` with
`θ' = θ u`, `u' + u²/m + m κ ≤ 0`, `θ(0⁺) = 0` and `t u(t) → m` as `t → 0⁺`. Then `sn κ > 0` on
`(0, T)` and `θ / sn_κ^m` is nonincreasing on `(0, T)`. -/
theorem riccati_comparison {m : ℕ} (hm : 0 < m) {κ T : ℝ} {θ u u' : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioo 0 T, HasDerivAt θ (θ t * u t) t)
    (hu : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hric : ∀ t ∈ Ioo 0 T, u' t + u t ^ 2 / m + m * κ ≤ 0)
    (hpos : ∀ t ∈ Ioo 0 T, 0 < θ t)
    (hθ0 : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hu0 : Tendsto (fun t ↦ t * u t) (𝓝[>] 0) (𝓝 m)) :
    (∀ t ∈ Ioo 0 T, 0 < sn κ t) ∧ AntitoneOn (fun t ↦ θ t / sn κ t ^ m) (Ioo 0 T) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℝ := (m : ℝ)⁻¹ with hp_def
  have hp : 0 < p := inv_pos.2 hm'
  set h : ℝ → ℝ := fun t ↦ θ t ^ p with h_def
  have hhpos : ∀ t ∈ Ioo 0 T, 0 < h t := fun t ht ↦ Real.rpow_pos_of_pos (hpos t ht) _
  have hh : ∀ t ∈ Ioo 0 T, HasDerivAt h (h t * u t / m) t := by
    intro t ht
    have hθt := hpos t ht
    refine ((hθ t ht).rpow_const (Or.inl hθt.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hθt.ne']
    simp only [h_def, hp_def]
    field_simp
  set h2 : ℝ → ℝ := fun t ↦ h t * u t / m * u t / m + h t * u' t / m with h2_def
  have hh1 : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ h s * u s / m) (h2 t) t := by
    intro t ht
    refine (((hh t ht).mul (hu t ht)).div_const (m : ℝ)).congr_deriv ?_
    simp only [h2_def]; ring
  set F : ℝ → ℝ := fun t ↦ h t * u t / m * sn κ t - h t * cs κ t with F_def
  have hF : ∀ t ∈ Ioo 0 T, HasDerivAt F ((h2 t + κ * h t) * sn κ t) t := by
    intro t ht
    refine (((hh1 t ht).mul (hasDerivAt_sn κ t)).sub ((hh t ht).mul (hasDerivAt_cs κ t))).congr_deriv
      ?_
    ring
  have hF' : ∀ t ∈ Ioo 0 T, h2 t + κ * h t ≤ 0 := by
    intro t ht
    have : h2 t + κ * h t = h t / m * (u' t + u t ^ 2 / m + m * κ) := by
      simp only [h2_def]; field_simp; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hhpos t ht).le hm'.le) (hric t ht)
  -- `F → 0` at `0⁺`
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hh0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hθ0
      rwa [Real.zero_rpow hp.ne'] at this
    have hsn : Tendsto (fun t ↦ sn κ t / t) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have hcs : Tendsto (cs κ) (𝓝[>] 0) (𝓝 1) := by
      have := ((continuous_cs κ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [cs_zero] at this
    have hbr : Tendsto (fun t ↦ t * u t * (sn κ t / t) / m - cs κ t) (𝓝[>] 0) (𝓝 0) := by
      have := ((hu0.mul hsn).div_const (m : ℝ)).sub hcs
      rwa [mul_one, div_self hm'.ne', sub_self] at this
    have := hh0.mul hbr
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [F_def]
    field_simp
  -- Step A: `F ≤ 0` on `(0, τ)` whenever `sn ≥ 0` there.
  have stepA : ∀ τ ≤ T, (∀ t ∈ Ioo 0 τ, 0 ≤ sn κ t) → ∀ t ∈ Ioo 0 τ, F t ≤ 0 := by
    intro τ hτ hsn t ht
    have hsub : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτ
    have hanti : AntitoneOn F (Ioo 0 τ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ (h2 s + κ * h s) * sn κ s)
        (convex_Ioo 0 τ)
        (fun s hs ↦ (hF s (hsub hs)).continuousAt.continuousWithinAt) (fun s hs ↦ ?_)
        (fun s hs ↦ ?_)
      · rw [interior_Ioo] at hs; exact (hF s (hsub hs)).hasDerivWithinAt
      · rw [interior_Ioo] at hs
        exact mul_nonpos_of_nonpos_of_nonneg (hF' s (hsub hs)) (hsn s hs)
    refine ge_of_tendsto hFlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  -- Step B: `sn κ > 0` on `(0, T)`.
  have hsnpos : ∀ t ∈ Ioo 0 T, 0 < sn κ t := by
    intro t ht
    rcases le_or_gt κ 0 with hκ | hκ
    · exact sn_pos_of_nonpos hκ ht.1
    refine sn_pos_of_lt hκ ht.1 ?_
    by_contra hle
    push Not at hle
    have hsq : 0 < √κ := Real.sqrt_pos.2 hκ
    set t₁ := Real.pi / √κ with ht₁
    have ht₁pos : 0 < t₁ := div_pos Real.pi_pos hsq
    have ht₁T : t₁ ∈ Ioo 0 T := ⟨ht₁pos, hle.trans_lt ht.2⟩
    have hA := stepA t₁ ht₁T.2.le (fun s hs ↦ sn_nonneg_of_le hκ hs.1.le hs.2.le)
    have hFt₁ : F t₁ ≤ 0 := by
      refine le_of_tendsto ((hF t₁ ht₁T).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio t₁))) ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁pos] with s hs
      exact hA s hs
    have : F t₁ = h t₁ := by
      have h1 : sn κ t₁ = 0 := sn_pi_div_sqrt hκ
      have h2 : cs κ t₁ = -1 := cs_pi_div_sqrt hκ
      simp only [F_def, h1, h2]; ring
    linarith [hhpos t₁ ht₁T]
  refine ⟨hsnpos, ?_⟩
  -- Step C: `h / sn` is antitone, hence so is `θ / sn^m = (h / sn)^m`.
  have hFT := stepA T le_rfl fun t ht ↦ (hsnpos t ht).le
  have hq : AntitoneOn (fun t ↦ h t / sn κ t) (Ioo 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ F t / sn κ t ^ 2) (convex_Ioo 0 T)
      (fun s hs ↦ ((hh s hs).div (hasDerivAt_sn κ s) (hsnpos s hs).ne').continuousAt
        |>.continuousWithinAt) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ioo] at hs
      exact ((hh s hs).div (hasDerivAt_sn κ s) (hsnpos s hs).ne').hasDerivWithinAt
    · rw [interior_Ioo] at hs
      exact div_nonpos_of_nonpos_of_nonneg (hFT s hs) (sq_nonneg _)
  have heq : ∀ t ∈ Ioo 0 T, θ t / sn κ t ^ m = (h t / sn κ t) ^ m := by
    intro t ht
    rw [div_pow]
    congr 1
    exact (Real.rpow_inv_natCast_pow (hpos t ht).le hm.ne').symm
  intro a ha b hb hab
  simp only
  rw [heq a ha, heq b hb]
  exact pow_le_pow_left₀ (div_nonneg (hhpos b hb).le (hsnpos b hb).le) (hq ha hb hab) m

/-- Absolute form of the scalar comparison: under the hypotheses of `riccati_comparison` and
`θ(t)/t^m → 1` at `0⁺`, `θ ≤ sn_κ^m` on `(0, T)`. -/
theorem le_sn_pow_of_riccati {m : ℕ} (hm : 0 < m) {κ T : ℝ} {θ u u' : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioo 0 T, HasDerivAt θ (θ t * u t) t)
    (hu : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hric : ∀ t ∈ Ioo 0 T, u' t + u t ^ 2 / m + m * κ ≤ 0)
    (hpos : ∀ t ∈ Ioo 0 T, 0 < θ t)
    (hθ0 : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hu0 : Tendsto (fun t ↦ t * u t) (𝓝[>] 0) (𝓝 m))
    (hθt : Tendsto (fun t ↦ θ t / t ^ m) (𝓝[>] 0) (𝓝 1)) :
    ∀ t ∈ Ioo 0 T, θ t ≤ sn κ t ^ m := by
  obtain ⟨hsn, hanti⟩ := riccati_comparison hm hθ hu hric hpos hθ0 hu0
  have hψ : Tendsto (fun t ↦ θ t / sn κ t ^ m) (𝓝[>] 0) (𝓝 1) := by
    have hsn' : Tendsto (fun t ↦ sn κ t / t) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have := hθt.div (hsn'.pow m) (by simp)
    rw [one_pow, div_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show θ t / t ^ m / (sn κ t / t) ^ m = θ t / sn κ t ^ m
    rw [div_pow]
    have : t ^ m ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp
  intro t ht
  have h1 : θ t / sn κ t ^ m ≤ 1 := by
    refine ge_of_tendsto hψ ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  rwa [div_le_one (pow_pos (hsn t ht) m)] at h1

/-! ### Matrix calculus (entrywise) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma hasDerivAt_matrix_mul {A B : ℝ → Matrix ι ι ℝ} {DA DB : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (DA i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (DB i j) t) (i j : ι) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((DA * B t + A t * DB) i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ ((hA i k).mul (hB k j)).congr_deriv (by ring)

omit [DecidableEq ι] in
lemma hasDerivAt_matrix_trace {A : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ (A s).trace) D.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ ↦ hA i i

/-- Derivative of the determinant (multilinearity in the columns). -/
lemma hasDerivAt_det {A : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ (A s).det) (∑ j, ((A t).updateCol j (fun i ↦ D i j)).det) t := by
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm]
  refine HasDerivAt.fun_sum fun σ _ ↦ ?_
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s ↦ A s (σ i) i)
    (f' := fun i ↦ D (σ i) i) (fun i _ ↦ hA (σ i) i)
  refine (hp.const_mul _).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [smul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Matrix.updateCol_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]

lemma sum_det_updateCol_eq (M D : Matrix ι ι ℝ) (h : IsUnit M.det) :
    ∑ j, (M.updateCol j (fun i ↦ D i j)).det = M.det * (M⁻¹ * D).trace := by
  calc ∑ j, (M.updateCol j (fun i ↦ D i j)).det
      = ∑ j, cramer M (fun i ↦ D i j) j := by simp only [cramer_apply]
    _ = ∑ j, (M.det • M⁻¹ *ᵥ fun i ↦ D i j) j := by
        simp_rw [det_smul_inv_mulVec_eq_cramer _ _ h]
    _ = _ := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Jacobi's formula** `(det A)' = det A · tr (A⁻¹ A')` at an invertible `A t`. -/
lemma hasDerivAt_det_of_isUnit {A : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) (h : IsUnit (A t).det) :
    HasDerivAt (fun s ↦ (A s).det) ((A t).det * ((A t)⁻¹ * D).trace) t :=
  (hasDerivAt_det hA).congr_deriv (sum_det_updateCol_eq _ _ h)

/-- Derivative of the inverse matrix: `(A⁻¹)' = -A⁻¹ A' A⁻¹` at an invertible `A t`. -/
lemma hasDerivAt_matrix_inv {A : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) (h : (A t).det ≠ 0) (i j : ι) :
    HasDerivAt (fun s ↦ (A s)⁻¹ i j) ((-((A t)⁻¹ * D * (A t)⁻¹)) i j) t := by
  -- entries of the adjugate are differentiable
  have hadj : ∀ a b, ∃ d, HasDerivAt (fun s ↦ (A s).adjugate a b) d t := by
    intro a b
    have hd := hasDerivAt_det (A := fun s ↦ (A s).updateRow b (Pi.single a 1))
      (D := D.updateRow b 0) (t := t) fun i' j' ↦ by
        by_cases hi : i' = b
        · subst hi
          simpa [Matrix.updateRow_apply] using hasDerivAt_const t ((Pi.single a 1 : ι → ℝ) j')
        · simpa [Matrix.updateRow_apply, hi] using hA i' j'
    exact ⟨_, hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ Matrix.adjugate_apply _ _ _)⟩
  choose Dadj hDadj using hadj
  have hinv : ∀ a b, ∃ d, HasDerivAt (fun s ↦ (A s)⁻¹ a b) d t := by
    intro a b
    have hd := ((hasDerivAt_det hA).inv h).mul (hDadj a b)
    exact ⟨_, hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv])⟩
  choose E₀ hE₀ using hinv
  set E : Matrix ι ι ℝ := Matrix.of E₀ with hE_def
  have hE : ∀ a b, HasDerivAt (fun s ↦ (A s)⁻¹ a b) (E a b) t := hE₀
  -- `A * A⁻¹ = 1` near `t`, so the derivative of the product vanishes
  have hev : ∀ᶠ s in 𝓝 t, (A s).det ≠ 0 := (hasDerivAt_det hA).continuousAt.eventually_ne h
  have hprod : D * (A t)⁻¹ + A t * E = 0 := by
    ext a b
    have h1 := hasDerivAt_matrix_mul hA hE a b
    have h2 : HasDerivAt (fun s ↦ (A s * (A s)⁻¹) a b) 0 t := by
      refine (hasDerivAt_const t ((1 : Matrix ι ι ℝ) a b)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hs)]
    simpa using h1.unique h2
  have hu : IsUnit (A t).det := isUnit_iff_ne_zero.2 h
  have hEeq : E = -((A t)⁻¹ * D * (A t)⁻¹) := by
    calc E = (A t)⁻¹ * (A t * E) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = (A t)⁻¹ * (-(D * (A t)⁻¹)) := by rw [eq_neg_of_add_eq_zero_right hprod]
      _ = _ := by rw [Matrix.mul_neg, Matrix.mul_assoc]
  rw [← hEeq]
  exact hE i j

/-! ### The matrix Jacobi equation -/

section Jacobi

variable {A A' R : ℝ → Matrix ι ι ℝ} {T : ℝ}

/-- The Wronskian `A'ᵀ A - Aᵀ A'` of a solution of `A'' + R A = 0` with `R` symmetric and
`A 0 = 0` vanishes. -/
lemma jacobi_wronskian
    (hA : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA' : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A' s i j) (-(R t * A t) i j) t)
    (hA0 : A 0 = 0) (hRsymm : ∀ t ∈ Ico 0 T, (R t)ᵀ = R t) :
    ∀ t ∈ Ico 0 T, (A' t)ᵀ * A t = (A t)ᵀ * A' t := by
  have hW : ∀ s ∈ Ico 0 T, ∀ i j,
      HasDerivAt (fun x ↦ ((A' x)ᵀ * A x - (A x)ᵀ * A' x) i j) 0 s := by
    intro s hs i j
    have h1 := hasDerivAt_matrix_mul (A := fun x ↦ (A' x)ᵀ) (DA := (-(R s * A s))ᵀ) (B := A)
      (DB := A' s) (fun a b ↦ hA' s hs b a) (hA s hs) i j
    have h2 := hasDerivAt_matrix_mul (A := fun x ↦ (A x)ᵀ) (DA := (A' s)ᵀ) (B := A')
      (DB := -(R s * A s)) (fun a b ↦ hA s hs b a) (hA' s hs) i j
    refine (h1.sub h2).congr_deriv ?_
    rw [← Matrix.sub_apply]
    have : (-(R s * A s))ᵀ * A s + (A' s)ᵀ * A' s - ((A' s)ᵀ * A' s + (A s)ᵀ * -(R s * A s))
        = 0 := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hRsymm s hs]
      noncomm_ring
    rw [this, Matrix.zero_apply]
  intro t ht
  rw [← sub_eq_zero]
  ext i j
  have hc := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun x ↦ ((A' x)ᵀ * A x - (A x)ᵀ * A' x) i j)
    (fun x hx ↦ (hW x ⟨hx.1, hx.2.trans_lt ht.2⟩ i j).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hW x ⟨hx.1, hx.2.trans ht.2⟩ i j).hasDerivWithinAt) t ⟨ht.1, le_rfl⟩
  rw [hc]
  simp [hA0]

/-- `U = A' A⁻¹` is symmetric. -/
lemma jacobi_symm {t : ℝ} (hW : (A' t)ᵀ * A t = (A t)ᵀ * A' t) (hu : IsUnit (A t).det) :
    (A' t * (A t)⁻¹)ᵀ = A' t * (A t)⁻¹ := by
  have huT : IsUnit (A t)ᵀ.det := by rwa [Matrix.det_transpose]
  calc (A' t * (A t)⁻¹)ᵀ = ((A t)ᵀ)⁻¹ * (A' t)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    _ = ((A t)ᵀ)⁻¹ * ((A' t)ᵀ * A t) * (A t)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = ((A t)ᵀ)⁻¹ * ((A t)ᵀ * A' t) * (A t)⁻¹ := by rw [hW]
    _ = A' t * (A t)⁻¹ := by
        rw [← Matrix.mul_assoc ((A t)ᵀ)⁻¹, Matrix.nonsing_inv_mul _ huT, Matrix.one_mul]

omit [DecidableEq ι] in
/-- `(tr U)² ≤ m · tr (U²)` for a symmetric `U`. -/
lemma trace_sq_le_card_mul_trace_mul_self (U : Matrix ι ι ℝ) (hU : Uᵀ = U) :
    U.trace ^ 2 ≤ Fintype.card ι * (U * U).trace := by
  have hsym : ∀ i k, U k i = U i k := fun i k ↦ by
    have := congrFun (congrFun hU i) k
    simpa [Matrix.transpose_apply] using this
  have hUU : (U * U).trace = ∑ i, ∑ k, U i k ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsym i k, sq]
  have h1 : ∑ i, U i i ^ 2 ≤ ∑ i, ∑ k, U i k ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun k ↦ U i k ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ U i i)
  rw [Finset.card_univ] at h2
  rw [hUU]
  calc U.trace ^ 2 = (∑ i, U i i) ^ 2 := rfl
    _ ≤ Fintype.card ι * ∑ i, U i i ^ 2 := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- The scalar data `θ = det A`, `u = tr (A' A⁻¹)` of a Jacobi matrix satisfy the hypotheses of
`riccati_comparison` (packaged). -/
lemma jacobi_riccati_data [Nonempty ι] {κ : ℝ} (hT : 0 < T)
    (hA : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA' : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A' s i j) (-(R t * A t) i j) t)
    (hA0 : A 0 = 0) (hA'0 : A' 0 = 1) (hRsymm : ∀ t ∈ Ico 0 T, (R t)ᵀ = R t)
    (hR : ∀ t ∈ Ioo 0 T, (Fintype.card ι : ℝ) * κ ≤ (R t).trace)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (A t).det) :
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (A s).det)
        ((A t).det * (A' t * (A t)⁻¹).trace) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (A' s * (A s)⁻¹).trace)
        (-(R t).trace - (A' t * (A t)⁻¹ * (A' t * (A t)⁻¹)).trace) t) ∧
    (∀ t ∈ Ioo 0 T, -(R t).trace - (A' t * (A t)⁻¹ * (A' t * (A t)⁻¹)).trace +
        (A' t * (A t)⁻¹).trace ^ 2 / (Fintype.card ι : ℕ) + (Fintype.card ι : ℕ) * κ ≤ 0) ∧
    Tendsto (fun s ↦ (A s).det) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s ↦ s * (A' s * (A s)⁻¹).trace) (𝓝[>] 0) (𝓝 (Fintype.card ι : ℕ)) ∧
    Tendsto (fun s ↦ (A s).det / s ^ Fintype.card ι) (𝓝[>] 0) (𝓝 1) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hIco : ∀ {t}, t ∈ Ioo 0 T → t ∈ Ico 0 T := fun ht ↦ Ioo_subset_Ico_self ht
  have hunit : ∀ t ∈ Ioo 0 T, IsUnit (A t).det := fun t ht ↦ isUnit_iff_ne_zero.2 (hdet t ht).ne'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_⟩
  · refine (hasDerivAt_det_of_isUnit (hA t (hIco ht)) (hunit t ht)).congr_deriv ?_
    rw [Matrix.trace_mul_comm]
  · have hinv := hasDerivAt_matrix_inv (hA t (hIco ht)) (hdet t ht).ne'
    refine (hasDerivAt_matrix_trace (hasDerivAt_matrix_mul (DA := -(R t * A t))
      (DB := -((A t)⁻¹ * A' t * (A t)⁻¹)) (hA' t (hIco ht)) hinv)).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hunit t ht), Matrix.mul_one,
      Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_neg, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  · have hsym := jacobi_symm (jacobi_wronskian hA hA' hA0 hRsymm t (hIco ht)) (hunit t ht)
    have h1 := trace_sq_le_card_mul_trace_mul_self _ hsym
    have h2 := hR t ht
    have h3 : (A' t * (A t)⁻¹).trace ^ 2 / (Fintype.card ι : ℕ) ≤
        (A' t * (A t)⁻¹ * (A' t * (A t)⁻¹)).trace := by
      rw [div_le_iff₀ hcard]; linarith
    linarith
  · have hc := (hasDerivAt_det (hA 0 ⟨le_rfl, hT⟩)).continuousAt
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hA0, Matrix.det_zero] at this
  · -- `s⁻¹ • A s → 1` and `A' s → 1`
    have hslope : Tendsto (fun s ↦ s⁻¹ • A s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hA'0]
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      have := (hA 0 ⟨le_rfl, hT⟩ i j).tendsto_slope.mono_left
        (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx ↦ ne_of_gt hx))
      refine this.congr' (Eventually.of_forall fun s ↦ ?_)
      simp [slope_def_field, hA0, div_eq_inv_mul]
    have hA'lim : Tendsto A' (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hA'0]
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      exact ((hA' 0 ⟨le_rfl, hT⟩ i j).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hinvc : ContinuousAt (fun M : Matrix ι ι ℝ ↦ M⁻¹) 1 := by
      refine continuousAt_matrix_inv _ ?_
      rw [Matrix.det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    have hlim := (continuous_id.matrix_trace.tendsto _).comp
      (hA'lim.mul ((hinvc.tendsto.comp hslope)))
    simp only [inv_one, Matrix.mul_one, id, Matrix.trace_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have hinv : (s⁻¹ • A s)⁻¹ = s • (A s)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
        Matrix.mul_nonsing_inv _ (hunit s hs)]
    simp only [Function.comp, hinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  · have hslope : Tendsto (fun s ↦ s⁻¹ • A s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hA'0]
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      have := (hA 0 ⟨le_rfl, hT⟩ i j).tendsto_slope.mono_left
        (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx ↦ ne_of_gt hx))
      refine this.congr' (Eventually.of_forall fun s ↦ ?_)
      simp [slope_def_field, hA0, div_eq_inv_mul]
    have hlim := (continuous_id.matrix_det.tendsto _).comp hslope
    simp only [id, Matrix.det_one] at hlim
    refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
    simp only [Function.comp, Matrix.det_smul, inv_pow, div_eq_inv_mul]

/-- **BG1 (Riccati/Jacobi comparison), positivity part.** If the Jacobi matrix has positive
determinant on `(0, T)` and `m = card ι ≥ 1`, then `sn κ > 0` on `(0, T)`; for `κ > 0` this
forces `T ≤ π / √κ`. -/
theorem sn_pos_of_jacobi [Nonempty ι] {κ : ℝ}
    (hA : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA' : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A' s i j) (-(R t * A t) i j) t)
    (hA0 : A 0 = 0) (hA'0 : A' 0 = 1) (hRsymm : ∀ t ∈ Ico 0 T, (R t)ᵀ = R t)
    (hR : ∀ t ∈ Ioo 0 T, (Fintype.card ι : ℝ) * κ ≤ (R t).trace)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (A t).det) :
    ∀ t ∈ Ioo 0 T, 0 < sn κ t := by
  rcases le_or_gt T 0 with hT | hT
  · intro t ht; exact absurd (ht.1.trans ht.2) hT.not_gt
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := jacobi_riccati_data hT hA hA' hA0 hA'0 hRsymm hR hdet
  exact (riccati_comparison Fintype.card_pos h1 h2 h3 hdet h4 h5).1

/-- **BG1 (Riccati/Jacobi comparison).** Let `A : ℝ → Matrix ι ι ℝ` solve `A'' + R A = 0` on
`[0, T)` (entrywise derivatives `A'`, `-(R A)`), with `A 0 = 0`, `A' 0 = 1`, `R t` symmetric,
`tr R(t) ≥ m κ` (`m = card ι`) and `det A > 0` on `(0, T)`. Then
`t ↦ det A(t) / sn_κ(t)^m` is nonincreasing on `(0, T)`. -/
theorem antitoneOn_det_div_sn_pow {κ : ℝ}
    (hA : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA' : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A' s i j) (-(R t * A t) i j) t)
    (hA0 : A 0 = 0) (hA'0 : A' 0 = 1) (hRsymm : ∀ t ∈ Ico 0 T, (R t)ᵀ = R t)
    (hR : ∀ t ∈ Ioo 0 T, (Fintype.card ι : ℝ) * κ ≤ (R t).trace)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (A t).det) :
    AntitoneOn (fun t ↦ (A t).det / sn κ t ^ Fintype.card ι) (Ioo 0 T) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro a _ b _ _
    simp [Matrix.det_isEmpty, Fintype.card_eq_zero]
  rcases le_or_gt T 0 with hT | hT
  · intro a ha; exact absurd (ha.1.trans ha.2) hT.not_gt
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := jacobi_riccati_data hT hA hA' hA0 hA'0 hRsymm hR hdet
  exact (riccati_comparison Fintype.card_pos h1 h2 h3 hdet h4 h5).2

/-- **BG1, absolute form (Bishop).** Under the hypotheses of `antitoneOn_det_div_sn_pow`,
`det A(t) ≤ sn_κ(t)^m` on `(0, T)`. -/
theorem det_le_sn_pow {κ : ℝ}
    (hA : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA' : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A' s i j) (-(R t * A t) i j) t)
    (hA0 : A 0 = 0) (hA'0 : A' 0 = 1) (hRsymm : ∀ t ∈ Ico 0 T, (R t)ᵀ = R t)
    (hR : ∀ t ∈ Ioo 0 T, (Fintype.card ι : ℝ) * κ ≤ (R t).trace)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (A t).det) :
    ∀ t ∈ Ioo 0 T, (A t).det ≤ sn κ t ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro t _
    simp [Matrix.det_isEmpty, Fintype.card_eq_zero]
  rcases le_or_gt T 0 with hT | hT
  · intro t ht; exact absurd (ht.1.trans ht.2) hT.not_gt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := jacobi_riccati_data hT hA hA' hA0 hA'0 hRsymm hR hdet
  exact le_sn_pow_of_riccati Fintype.card_pos h1 h2 h3 hdet h4 h5 h6

/-- **BG1, ratio form.** For `0 < s ≤ t < T`: `det A(t) / det A(s) ≤ (sn_κ(t) / sn_κ(s))^m`. -/
theorem det_div_det_le {κ : ℝ}
    (hA : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA' : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s ↦ A' s i j) (-(R t * A t) i j) t)
    (hA0 : A 0 = 0) (hA'0 : A' 0 = 1) (hRsymm : ∀ t ∈ Ico 0 T, (R t)ᵀ = R t)
    (hR : ∀ t ∈ Ioo 0 T, (Fintype.card ι : ℝ) * κ ≤ (R t).trace)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (A t).det) {s t : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T)
    (hst : s ≤ t) :
    (A t).det / (A s).det ≤ (sn κ t / sn κ s) ^ Fintype.card ι := by
  have hanti := antitoneOn_det_div_sn_pow hA hA' hA0 hA'0 hRsymm hR hdet hs ht hst
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Matrix.det_isEmpty, Fintype.card_eq_zero]
  have hsn := sn_pos_of_jacobi hA hA' hA0 hA'0 hRsymm hR hdet
  have hss := pow_pos (hsn s hs) (Fintype.card ι)
  have hst' := pow_pos (hsn t ht) (Fintype.card ι)
  simp only at hanti
  rw [div_pow, div_le_div_iff₀ (hdet s hs) hss]
  rw [div_le_div_iff₀ hst' hss] at hanti
  linarith

end Jacobi

end IntermediateCurvature
