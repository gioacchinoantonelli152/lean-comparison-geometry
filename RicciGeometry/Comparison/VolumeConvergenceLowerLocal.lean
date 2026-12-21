module

public import RicciGeometry.Comparison.VolumeConvergenceLowerGood
public import RicciGeometry.Comparison.VolumeConvergenceLowerCover
public import RicciGeometry.Comparison.VolumeConvergenceSubBall
public import RicciGeometry.Comparison.VolumeConvergenceUpper
public import RicciGeometry.Splitting.SpacesToMapsUnconditional
public import RicciGeometry.Splitting.RicciLimit

/-!
# The local volume lower bound, CONDITIONAL on the covering lemma

Proof route, steps 2–4, at unit scale and for a
connected manifold. For `n = m + 1` and `θ > 0` there are `R₀, δ₀, Λ₀ > 0` such that for every
complete connected Riemannian `n`-manifold `M` with Riemannian volume `μ` and
`Ric ≥ (n − 1)k`, `−Λ₀ ≤ k ≤ 0`, and every `x₀` with
`d_pGH((B_{R₀}(x₀), x₀), (B_{R₀}^{ℝⁿ}(0), 0)) < δ₀`, **assuming `CoveringLemmaInput`**,

  `(1 − θ) ω_n 4^{−n} ≤ Vol(B_{1/4}(x₀))`.

Route: the sub-ball lemma and Theorem 16.17 (`splitting_map_of_splitting_space`, `k = n`,
`Z = {⋆}`) give an `(n, η)`-splitting map `u` on `B_1(x₀)`; `exists_goodPoint` gives a good point
`x*` near `x₀`; `unitBallVolume_mul_le_of_goodPoint` (covering lemma and area inequality) gives
`ω_n (c t)ⁿ ≤ (1 + η)ⁿ Vol(B_t(x*))`, `t = 1/4 − ρ₀`.

* `contMDiffOn_toLp` — a map into `ℝⁿ` is smooth if its components are;
* `punitProdIsometry` — `ℝⁿ ≅ {⋆} × ℝⁿ` (`ℓ²` product);
* **`exists_local_volume_lower_connected`** (CONDITIONAL);
* **`exists_local_volume_lower`** (CONDITIONAL) — the same without connectedness (applied to the
  connected component of `x₀`, `OpenSubset.componentOpens`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A map into `ℝᵏ` is smooth on `s` if its components are. -/
theorem contMDiffOn_toLp {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
    {s : Set M} {v : Fin k → M → ℝ}
    (h : ∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (v i) s) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) ∞ (fun y ↦ WithLp.toLp 2 (fun i ↦ v i y)) s := by
  have h1 : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, Fin k → ℝ) ∞ (fun y i ↦ v i y) s :=
    contMDiffOn_pi_module_iff.2 h
  exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.contMDiff).comp_contMDiffOn h1

/-- `ℝⁿ` is isometric to the `ℓ²` product `{⋆} × ℝⁿ`. -/
def punitProdIsometry (n : ℕ) : (𝔼 n) ≃ᵢ WithLp 2 (PUnit.{1} × 𝔼 n) where
  toFun v := WithLp.toLp 2 (PUnit.unit, v)
  invFun w := w.snd
  left_inv _ := rfl
  right_inv w := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (Subsingleton.elim _ _) rfl
  isometry_toFun := Isometry.of_dist_eq fun v w ↦ by
    rw [WithLp.prod_dist_eq_of_L2]
    simp [Real.sqrt_sq dist_nonneg]

/-- The constant of the good point is close to `1`. -/
theorem cc_bound {N κ θ ζ H ηs : ℝ} (hN0 : 0 ≤ N) (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (hθ0 : 0 < θ)
    (hθsmall : θ * (2 + 4 * N) ≤ κ / 3) (hNζ : N * ζ = κ / 3) (hNH : N * H = κ / 3)
    (hηs1 : ηs ≤ 1) :
    1 - κ ≤ (1 - 2 * θ) * (√(1 - N * ζ) - N * H) - 2 * N * (1 + ηs) * θ := by
  have hsqrtζ : 1 - κ / 3 ≤ √(1 - N * ζ) := by
    rw [hNζ]
    have h0 : 0 ≤ 1 - κ / 3 := by linarith
    have h1 : 1 - κ / 3 ≤ 1 := by linarith
    calc 1 - κ / 3 = √(1 - κ / 3) * √(1 - κ / 3) := (Real.mul_self_sqrt h0).symm
      _ ≤ √(1 - κ / 3) * 1 := by
          gcongr; rw [Real.sqrt_le_one]; exact h1
      _ = √(1 - κ / 3) := mul_one _
  have hsqrt1 : √(1 - N * ζ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hX1 : √(1 - N * ζ) - N * H ≤ 1 := by rw [hNH]; linarith
  have h1 : (1 - 2 * θ) * (√(1 - N * ζ) - N * H) ≥ (√(1 - N * ζ) - N * H) - 2 * θ := by
    have := mul_le_mul_of_nonneg_left hX1 hθ0.le
    have e : (1 - 2 * θ) * (√(1 - N * ζ) - N * H) =
        (√(1 - N * ζ) - N * H) - 2 * (θ * (√(1 - N * ζ) - N * H)) := by ring
    linarith
  have hNθ : 0 ≤ N * θ := mul_nonneg hN0 hθ0.le
  have h2 : 2 * N * (1 + ηs) * θ ≤ 4 * (N * θ) := by
    have h12 : 1 + ηs ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * (N * θ))
    have e : 2 * N * (1 + ηs) * θ = 2 * (N * θ) * (1 + ηs) := by ring
    linarith
  have e3 : θ * (2 + 4 * N) = 2 * θ + 4 * (N * θ) := by ring
  rw [hNH] at h1 ⊢
  linarith

/-- The final arithmetic of the local lower bound. -/
theorem lower_arith {w0 θv κ cc t ηs : ℝ} {n : ℕ} (hw0 : 0 < w0) (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3)
    (hθv : ((3 * n : ℕ) : ℝ) * κ = θv) (hcc : 1 - κ ≤ cc) (hcc0 : 0 < cc) (ht' : (1 - κ) / 4 ≤ t)
    (hηs0 : 0 < ηs) (hηsκ : ηs ≤ κ) {X : ℝ≥0∞}
    (hmain : ENNReal.ofReal (w0 * (cc * t) ^ n) ≤ ENNReal.ofReal ((1 + ηs) ^ n) * X) :
    ENNReal.ofReal ((1 - θv) * (w0 * (1 / 4) ^ n)) ≤ X := by
  have hpow : 0 < (1 + ηs) ^ n := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht'
  have hreal : (1 - θv) * (w0 * (1 / 4) ^ n) ≤ w0 * (cc * t) ^ n / (1 + ηs) ^ n := by
    have hq : (1 - κ) ^ 3 / 4 ≤ cc * t / (1 + ηs) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : (1 - κ) * ((1 - κ) / 4) ≤ cc * t := by
        have : 0 ≤ 1 - κ := by linarith
        exact mul_le_mul hcc ht' (by positivity) hcc0.le
      have h2 : (1 - κ) * (1 + ηs) ≤ 1 := by
        have e : (1 - κ) * (1 + ηs) = 1 + ηs - κ - κ * ηs := by ring
        have := mul_nonneg hκ0.le hηs0.le
        linarith
      have e : (1 - κ) ^ 3 / 4 * (1 + ηs) = (1 - κ) ^ 2 / 4 * ((1 - κ) * (1 + ηs)) := by ring
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 - κ) ^ 2 / 4)
      have e2 : (1 - κ) * ((1 - κ) / 4) = (1 - κ) ^ 2 / 4 := by ring
      linarith
    have hbern : 1 - θv ≤ ((1 - κ) ^ 3) ^ n := by
      rw [← pow_mul]
      have h := one_add_mul_le_pow (a := -κ) (by linarith) (3 * n)
      have e : ((3 * n : ℕ) : ℝ) * -κ = -θv := by rw [← hθv]; ring
      rw [e] at h
      have e2 : (1 + -κ) = 1 - κ := by ring
      rw [e2] at h
      linarith
    have hq0 : 0 ≤ (1 - κ) ^ 3 / 4 := by
      have : 0 ≤ 1 - κ := by linarith
      positivity
    rw [le_div_iff₀ hpow]
    calc (1 - θv) * (w0 * (1 / 4) ^ n) * (1 + ηs) ^ n
        ≤ ((1 - κ) ^ 3) ^ n * (w0 * (1 / 4) ^ n) * (1 + ηs) ^ n := by gcongr
      _ = w0 * ((1 - κ) ^ 3 / 4) ^ n * (1 + ηs) ^ n := by simp only [div_pow, one_pow]; ring
      _ ≤ w0 * (cc * t / (1 + ηs)) ^ n * (1 + ηs) ^ n := by gcongr
      _ = w0 * (cc * t) ^ n := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ hpow.ne']
  calc ENNReal.ofReal ((1 - θv) * (w0 * (1 / 4) ^ n))
      ≤ ENNReal.ofReal (w0 * (cc * t) ^ n / (1 + ηs) ^ n) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (w0 * (cc * t) ^ n) / ENNReal.ofReal ((1 + ηs) ^ n) :=
        ENNReal.ofReal_div_of_pos hpow
    _ ≤ X := by
        rw [ENNReal.div_le_iff (by simpa using hpow) ENNReal.ofReal_ne_top]
        exact hmain.trans_eq (mul_comm _ _)

variable {m : ℕ}

section Splitting

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The integral Gram defect of an `(n, η)`-splitting map on `B_1(x₀)`. -/
theorem lintegral_gramDefect_le_of_isSplittingMap {μ : Measure M} {x₀ : M}
    {u' : Fin (m + 1) → M → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hu' : IsSplittingMap (m + 1) μ (m + 1) η 1 x₀ u') :
    ∫⁻ y in eball x₀ (ENNReal.ofReal 1),
        ENNReal.ofReal (gramDefect (fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y)) y) ∂μ ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * η) * μ (eball x₀ (ENNReal.ofReal 1)) := by
  set U := eball x₀ (ENNReal.ofReal 1) with hU
  have e1 : ∀ y, ENNReal.ofReal (gramDefect (fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y)) y) =
      ∑ i, ∑ j, ENNReal.ofReal |⟪rgrad (E := 𝔼 (m + 1)) (u' i) y,
        rgrad (E := 𝔼 (m + 1)) (u' j) y⟫ - if i = j then 1 else 0| := by
    intro y
    rw [gramDefect, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_sum_of_nonneg fun j _ ↦ abs_nonneg _
  simp_rw [e1]
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      ∫⁻ y in U, ∑ j, ENNReal.ofReal |⟪rgrad (E := 𝔼 (m + 1)) (u' i) y,
        rgrad (E := 𝔼 (m + 1)) (u' j) y⟫ - if i = j then 1 else 0| ∂μ ≤
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) * μ U := by
    intro i _
    have h := lintegral_finset_sum_le_ofReal_mul (ν := μ.restrict U) Finset.univ
      (fun j _ ↦ aemeasurable_ofReal_restrict_eball (hu'.continuousOn_gram i j))
      (c := fun _ ↦ η) (fun _ _ ↦ hη) (fun j _ ↦ hu'.lintegral_gram_le i j)
    refine h.trans (le_of_eq ?_)
    simp [hU]
  have h := lintegral_finset_sum_le_ofReal_mul (ν := μ.restrict U) Finset.univ
    (fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      aemeasurable_ofReal_restrict_eball (hu'.continuousOn_gram i j))
    (c := fun _ ↦ ((m + 1 : ℕ) : ℝ) * η) (fun _ _ ↦ by positivity) hi
  refine h.trans (le_of_eq ?_)
  congr 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The integral squared Hessian of an `(n, η)`-splitting map on `B_1(x₀)`. -/
theorem lintegral_hessSqSum_le_of_isSplittingMap {μ : Measure M} {x₀ : M}
    {u' : Fin (m + 1) → M → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hu' : IsSplittingMap (m + 1) μ (m + 1) η 1 x₀ u') :
    ∫⁻ y in eball x₀ (ENNReal.ofReal 1),
        ENNReal.ofReal (hessSqSum (fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y)) y) ∂μ ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * η) * μ (eball x₀ (ENNReal.ofReal 1)) := by
  set U := eball x₀ (ENNReal.ofReal 1) with hU
  have e1 : ∀ y, ENNReal.ofReal (hessSqSum (fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y)) y) =
      ∑ i, ENNReal.ofReal (hsNormSq (rhess (𝔼 (m + 1)) (u' i) y)) := fun y ↦
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hsNormSq_nonneg _
  simp_rw [e1]
  have h := lintegral_finset_sum_le_ofReal_mul (ν := μ.restrict U) Finset.univ
    (fun i _ ↦ aemeasurable_ofReal_restrict_eball (hu'.continuousOn_hess i))
    (c := fun _ ↦ η) (fun _ _ ↦ hη)
    (fun i _ ↦ by
      refine le_trans (le_of_eq ?_) (hu'.lintegral_hess_le i)
      simp [hU])
  refine h.trans ?_
  gcongr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hNN : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hNN hη
  push_cast at this ⊢
  linarith

end Splitting

/-- **The covering step of the local lower bound** (CONDITIONAL on `CoveringLemmaInput`): a good
point `x*` of an `(n, η)`-splitting map on `B_1(x₀)`, `d(x₀, x*) < ρ₀ ≤ κ/4`, with separation
constant `c ≥ 1 − κ`, gives `(1 − θ) ω_n 4^{−n} ≤ Vol(B_{1/4}(x₀))` for `θ = 3nκ`. -/
theorem local_lower_of_goodPoint {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} (hcov : CoveringLemmaInput.{u})
    (hμ : IsRiemannianVolume (m + 1) M μ) {x₀ xs : M} {u' : Fin (m + 1) → M → ℝ}
    {ηs κ θv ρ₀ ζ cc : ℝ} (hu' : IsSplittingMap (m + 1) μ (m + 1) ηs 1 x₀ u') (hηs0 : 0 < ηs)
    (hηsκ : ηs ≤ κ) (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (e3 : ((3 * (m + 1) : ℕ) : ℝ) * κ = θv)
    (hρ₀0 : 0 < ρ₀) (hρ₀κ : ρ₀ ≤ κ / 4) (hxs : xs ∈ eball x₀ (ENNReal.ofReal ρ₀)) (hζ0 : 0 < ζ)
    (hnζ : ((m + 1 : ℕ) : ℝ) * ζ < 1)
    (hgd : gramDefect (fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y)) xs ≤ ζ) (hcc : 1 - κ ≤ cc)
    (hsep : ∀ y ∈ closedEBall xs (ENNReal.ofReal (1 / 4)), (edist xs y).toReal * cc ≤
      ‖(WithLp.toLp 2 (fun i ↦ u' i y) : 𝔼 (m + 1)) - WithLp.toLp 2 (fun i ↦ u' i xs)‖) :
    ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * (1 / 4) ^ (m + 1))) ≤
      μ (eball x₀ (ENNReal.ofReal (1 / 4))) := by
  set u : M → 𝔼 (m + 1) := fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y) with hudef
  set U := eball x₀ (ENNReal.ofReal 1) with hU
  set t := 1 / 4 - ρ₀ with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have hcc0 : 0 < cc := by linarith
  have hL0 : (0 : ℝ) ≤ 1 + ηs := by linarith
  have hBT : eball xs (ENNReal.ofReal (1 / 2)) ⊆ U := fun z hz ↦
    mem_eball_of_mem_eball_of_toReal hxs (toReal_edist_lt_of_mem_eball hz).le (by linarith)
  have hsmooth : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ u
      (eball xs (ENNReal.ofReal (1 / 2))) :=
    contMDiffOn_toLp fun i ↦ (hu'.smooth i).mono hBT
  have hxsB : xs ∈ eball xs (ENNReal.ofReal (1 / 2)) := mem_eball_self (by norm_num)
  have hdiff : MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) u xs :=
    ((hsmooth xs hxsB).contMDiffAt (isOpen_eball.mem_nhds hxsB)).mdifferentiableAt (by simp)
  have hreg := surjective_mfderiv_of_gram_defect hdiff hζ0.le hnζ
    (fun i j ↦ (abs_gram_le_gramDefect u xs i j).trans hgd)
  have hsep' : ∀ y ∈ closedEBall xs (ENNReal.ofReal t),
      cc * (edist xs y).toReal ≤ ‖u y - u xs‖ := by
    intro y hy
    rw [mul_comm]
    exact hsep y (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)) hy)
  have htU : eball xs (ENNReal.ofReal t) ⊆ U := fun z hz ↦
    hBT (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hz)
  have hcov' := unitBallVolume_mul_le_of_goodPoint hcov (n := m + 1) (by omega) hμ
    (u := u) (x := xs) (t := t) (T := 1 / 2) (c := cc) (L := 1 + ηs) ht0 (by linarith) hcc0 hL0
    hsmooth hreg hsep' (fun y hy i ↦ hu'.norm_rgrad_le i (htU hy))
  have hsub4 : eball xs (ENNReal.ofReal t) ⊆ eball x₀ (ENNReal.ofReal (1 / 4)) := fun z hz ↦
    mem_eball_of_mem_eball_of_toReal hxs (toReal_edist_lt_of_mem_eball hz).le (by linarith)
  have hmain : ENNReal.ofReal (unitBallVolume (m + 1) * (cc * t) ^ (m + 1)) ≤
      ENNReal.ofReal ((1 + ηs) ^ (m + 1)) * μ (eball x₀ (ENNReal.ofReal (1 / 4))) := by
    have h0 := hcov'.trans (mul_le_mul_of_nonneg_left (measure_mono hsub4) bot_le)
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hc] at h0
    exact h0
  have hω : 0 < unitBallVolume ((m : ℝ) + 1) := unitBallVolume_pos (by positivity)
  exact lower_arith hω hκ0 hκ3 e3 hcc hcc0
    (by rw [ht]; linarith) hηs0 hηsκ hmain

/-- **The local volume lower bound, connected case** (CONDITIONAL on `CoveringLemmaInput`). -/
theorem exists_local_volume_lower_connected (m : ℕ) {θv : ℝ} (hθv : 0 < θv) (hθv1 : θv ≤ 1) :
    ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Λ₀ : ℝ, 0 < Λ₀ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] [ConnectedSpace M] (μ : Measure M),
        CoveringLemmaInput.{u} → IsRiemannianVolume (m + 1) M μ →
        ∀ k : ℝ, -Λ₀ ≤ k → k ≤ 0 → RicciGE (m + 1) M (m * k) →
        ∀ x₀ : M, pghEDist (EBall x₀ R₀) (EBall (0 : 𝔼 (m + 1)) R₀) (EBall.center x₀ hR₀)
            (EBall.center 0 hR₀) < ENNReal.ofReal δ₀ →
        ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * (1 / 4) ^ (m + 1))) ≤
          μ (eball x₀ (ENNReal.ofReal (1 / 4))) := by
  classical
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hN0 : 0 < N := by linarith
  have hNm : N - 1 = m := by rw [hN]; push_cast; ring
  set κ := θv / (3 * N) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ3 : κ ≤ 1 / 3 := by
    rw [hκ, div_le_iff₀ (by positivity)]; linarith
  -- `θ = 2^{-j}` small
  obtain ⟨j0, hj0⟩ := exists_pow_lt_of_lt_one (show 0 < κ / (3 * (2 + 4 * N)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set j := j0 + 2 with hjdef
  set θ : ℝ := (1 / 2) ^ j with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθj0 : θ ≤ (1 / 2) ^ j0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hθsmall : θ * (2 + 4 * N) ≤ κ / 3 := by
    have h := (lt_of_le_of_lt hθj0 hj0).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set ζ := κ / (3 * N) with hζdef
  have hζ0 : 0 < ζ := by positivity
  have hNζ : N * ζ = κ / 3 := by rw [hζdef]; field_simp
  set H := κ / (3 * N) with hHdef
  have hH0 : 0 < H := by positivity
  have hNH : N * H = κ / 3 := by rw [hHdef]; field_simp
  set D := doublingConst (m + 1) (-1) (1 / 2) with hD
  have hD0 : 0 < D := doublingConst_pos _ _ _
  set Dc := D ^ (j + 2) with hDc
  have hDc0 : 0 < Dc := by positivity
  set S := segConst m (-1) with hS
  have hS0 : 0 < S := segConst_pos _ _
  set M2 : ℝ := ((m + 2 : ℕ) : ℝ) with hM2
  have hM20 : 0 < M2 := by rw [hM2]; positivity
  set a0 := H / (4 * S * M2 * Dc ^ 2) with ha0
  have ha00 : 0 < a0 := by positivity
  set lam := a0 ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hsqrt : √lam = a0 := Real.sqrt_sq ha00.le
  -- `ρ₀ = 2^{-kρ}` small
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (show 0 < κ / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set kρ := k0 + 2 with hkρ
  set ρ₀ : ℝ := (1 / 2) ^ kρ with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρ₀κ : ρ₀ ≤ κ / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hk0.le
  have hρ₀4 : ρ₀ ≤ 1 / 4 := by
    calc ρ₀ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  set Dρ := D ^ kρ with hDρ
  have hDρ0 : 0 < Dρ := by positivity
  set Cm := maximalConst (m + 1) (-1 * (3 / 8) ^ 2) with hCm
  have hCm0 : 0 < Cm := maximalConst_pos _ _
  set K := (2 * Cm / ζ + Cm / lam + 1 / ζ) * Dρ with hK
  have hK0 : 0 < K := by positivity
  set ηs := min κ (1 / (2 * K * N ^ 2 + 1)) with hηs
  have hηs0 : 0 < ηs := lt_min hκ0 (by positivity)
  have hηsκ : ηs ≤ κ := min_le_left _ _
  have hηsK : K * (N ^ 2 * ηs) < 1 := by
    have h1 : ηs ≤ 1 / (2 * K * N ^ 2 + 1) := min_le_right _ _
    have h2 : K * N ^ 2 * ηs ≤ K * N ^ 2 * (1 / (2 * K * N ^ 2 + 1)) := by gcongr
    have h3 : K * N ^ 2 * (1 / (2 * K * N ^ 2 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      have := mul_nonneg hK0.le (sq_nonneg N)
      linarith
    calc K * (N ^ 2 * ηs) = K * N ^ 2 * ηs := by ring
      _ ≤ _ := h2
      _ < 1 := h3
  obtain ⟨δ17, hδ17, H17⟩ := splitting_map_of_splitting_space.{u, 0} (m + 1) hηs0
  set δm := min δ17 1 with hδm
  have hδm0 : 0 < δm := lt_min hδ17 one_pos
  set δ₀ := δm / 100 with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  refine ⟨δ₀⁻¹, inv_pos.2 hδ₀0, δ₀, hδ₀0, δm, hδm0, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hcov hμ k hk hk0 hRic x₀ hpgh
  -- curvature
  have hkδ : -δ17 ≤ k := le_trans (neg_le_neg (min_le_left _ _)) hk
  have hk1 : -1 ≤ k := le_trans (neg_le_neg (min_le_right _ _)) hk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hRic17 : RicciGE (m + 1) M (-(((m + 1 : ℕ) : ℝ) - 1) * δ17) := by
    refine ricciGE_of_le hRic ?_
    rw [← hN, hNm]
    have := mul_le_mul_of_nonneg_left hkδ hm0
    linarith
  have hRic17' : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ17)) := by
    rwa [neg_mul] at hRic17
  have hRic1 : RicciGE (m + 1) M (m * (-1)) := ricciGE_of_le hRic
    (mul_le_mul_of_nonneg_left hk1 hm0)
  -- closeness at radius `δ17⁻¹`, then to the model `{⋆} × ℝⁿ`
  have hsub := pghEDist_subball_euclidean_le_of_manifold (inv_pos.2 hδ₀0) hδ₀0 hpgh
    (x := x₀) (by simp) (inv_pos.2 hδ17) (by
      rw [edist_self, ENNReal.toReal_zero, zero_add]
      have h1 : δ17⁻¹ ≤ δm⁻¹ := inv_anti₀ hδm0 (min_le_left _ _)
      have h2 : δ₀⁻¹ = 100 * δm⁻¹ := by rw [hδ₀, inv_div, div_eq_mul_inv]
      have h3 : 1 ≤ δm⁻¹ := one_le_inv₀ hδm0 |>.2 (min_le_right _ _)
      have h4 : 2 * δ₀ ≤ 1 := by rw [hδ₀]; linarith [min_le_right δ17 1]
      linarith)
  have hclose0 : pghEDist (EBall x₀ δ17⁻¹) (EBall (0 : 𝔼 (m + 1)) δ17⁻¹)
      (EBall.center x₀ (inv_pos.2 hδ17)) (EBall.center 0 (inv_pos.2 hδ17)) <
        ENNReal.ofReal δ17 := by
    refine hsub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ17).2 ?_)
    rw [hδ₀]; linarith [min_le_left δ17 1]
  set e := EBall.isometryEquivOf (punitProdIsometry (m + 1)) (y := (0 : 𝔼 (m + 1))) rfl δ17⁻¹
  have hclose : pghEDist (EBall x₀ δ17⁻¹)
      (EBall (WithLp.toLp 2 ((PUnit.unit : PUnit.{1}), (0 : 𝔼 (m + 1)))) δ17⁻¹)
      (EBall.center x₀ (inv_pos.2 hδ17)) (EBall.center _ (inv_pos.2 hδ17)) <
        ENNReal.ofReal δ17 := by
    have := pghEDist_congr (IsometryEquiv.refl (EBall x₀ δ17⁻¹)) e
      (EBall.center x₀ (inv_pos.2 hδ17)) (EBall.center 0 (inv_pos.2 hδ17))
    exact lt_of_eq_of_lt this hclose0
  obtain ⟨u', hu'⟩ := H17 M μ hμ hRic17' (m + 1) x₀ PUnit.{1} inferInstance
    isLengthSpace_punit.{0} PUnit.unit hclose
  set u : M → 𝔼 (m + 1) := fun y ↦ WithLp.toLp 2 (fun i ↦ u' i y) with hudef
  set U := eball x₀ (ENNReal.ofReal 1) with hU
  -- integral bounds
  have hgI := lintegral_gramDefect_le_of_isSplittingMap hηs0.le hu'
  have hHI := lintegral_hessSqSum_le_of_isSplittingMap hηs0.le hu'
  rw [← hudef] at hgI hHI
  -- the doubling from `ρ₀` to `1`
  have hdoub : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → μ (eball x₀ (ENNReal.ofReal (2 * ρ))) ≤
      ENNReal.ofReal D * μ (eball x₀ (ENNReal.ofReal ρ)) := fun ρ hρ hρR ↦
    measure_eball_two_mul_le (by omega : 1 ≤ m + 1) (by norm_num : (-1 : ℝ) ≤ 0)
      (ricciGE_cast_neg_one hRic1) hμ x₀ hρ hρR
  have h2k : (2 : ℝ) ^ kρ * ρ₀ = 1 := by rw [hρ₀, ← mul_pow]; norm_num
  have hρvol : μ U ≤ ENNReal.ofReal Dρ * μ (eball x₀ (ENNReal.ofReal ρ₀)) := by
    have h := measure_eball_two_pow_mul_le μ x₀ hD0.le hdoub hρ₀0 kρ (by rw [h2k]; norm_num)
    rwa [h2k] at h
  -- the good point
  have hL0 : (0 : ℝ) ≤ 1 + ηs := by linarith
  have hsmall : (2 * maximalConst (m + 1) (-1 * (3 / 8) ^ 2) / ζ +
      maximalConst (m + 1) (-1 * (3 / 8) ^ 2) / lam + 1 / ζ) * (N ^ 2 * ηs) * Dρ < 1 := by
    have e : (2 * maximalConst (m + 1) (-1 * (3 / 8) ^ 2) / ζ +
        maximalConst (m + 1) (-1 * (3 / 8) ^ 2) / lam + 1 / ζ) * (N ^ 2 * ηs) * Dρ =
        K * (N ^ 2 * ηs) := by
      rw [hK, hCm]; ring
    rw [e]; exact hηsK
  obtain ⟨xs, hxs, hgd, hsep⟩ := exists_goodPoint hμ hRic1 (u := u) (fun i ↦ hu'.smooth i) hL0
    (fun y hy i ↦ hu'.norm_rgrad_le i hy) (η := N ^ 2 * ηs) (ζ := ζ) (lam := lam) (H := H)
    (ρ₀ := ρ₀) (Dρ := Dρ) (j := j) (by omega) (by positivity) hζ0 (by rw [hNζ]; linarith)
    hlam0 hρ₀0 hρ₀4 hDρ0 hρvol hgI hHI
    (by
      rw [hsqrt, ← hM2, ← hS, ← hD, ← hDc]
      have : 4 * S * (M2 * a0 / 2) * Dc ^ 2 = H / 2 := by rw [ha0]; field_simp
      rw [this]; linarith)
    hsmall
  -- the covering step
  have hcc : 1 - κ ≤ (1 - 2 * (1 / 2) ^ j) * (√(1 - N * ζ) - N * H) -
      2 * N * (1 + ηs) * (1 / 2) ^ j := by
    rw [← hθdef]
    exact cc_bound hN0.le hκ0 hκ3 hθ0 hθsmall hNζ hNH (by linarith)
  have e3 : ((3 * (m + 1) : ℕ) : ℝ) * κ = θv := by
    have e4 : ((3 * (m + 1) : ℕ) : ℝ) = 3 * N := by rw [hN]; push_cast; ring
    rw [e4, hκ]; field_simp
  exact local_lower_of_goodPoint hcov hμ hu' hηs0 hηsκ hκ0 hκ3 e3 hρ₀0 hρ₀κ hxs hζ0
    (by rw [hNζ]; linarith) hgd hcc hsep

/-- Euclidean space is locally connected (instance-search shortcut). -/
local instance instLocallyConnectedSpaceEuclideanLL (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

open OpenSubset in
/-- **The local volume lower bound** (CONDITIONAL on `CoveringLemmaInput`), `M` not necessarily
connected: the connected version applied to the component of `x₀`. -/
theorem exists_local_volume_lower (m : ℕ) {θv : ℝ} (hθv : 0 < θv) (hθv1 : θv ≤ 1) :
    ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Λ₀ : ℝ, 0 < Λ₀ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        CoveringLemmaInput.{u} → IsRiemannianVolume (m + 1) M μ →
        ∀ k : ℝ, -Λ₀ ≤ k → k ≤ 0 → RicciGE (m + 1) M (m * k) →
        ∀ x₀ : M, pghEDist (EBall x₀ R₀) (EBall (0 : 𝔼 (m + 1)) R₀) (EBall.center x₀ hR₀)
            (EBall.center 0 hR₀) < ENNReal.ofReal δ₀ →
        ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * (1 / 4) ^ (m + 1))) ≤
          μ (eball x₀ (ENNReal.ofReal (1 / 4))) := by
  obtain ⟨R₀, hR₀, δ₀, hδ₀, Λ₀, hΛ₀, H⟩ := exists_local_volume_lower_connected.{u} m hθv hθv1
  refine ⟨R₀, hR₀, δ₀, hδ₀, Λ₀, hΛ₀, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hcov hμ k hk hk0 hRic x₀ hpgh
  let x₀' : componentOpens (𝔼 (m + 1)) x₀ := ⟨x₀, mem_componentOpens _ x₀⟩
  have hpgh' : pghEDist (EBall x₀' R₀) (EBall (0 : 𝔼 (m + 1)) R₀) (EBall.center x₀' hR₀)
      (EBall.center 0 hR₀) < ENNReal.ofReal δ₀ := by
    have e := pghEDist_congr (componentEBallIsometry (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) x₀ R₀)
      (IsometryEquiv.refl _) (EBall.center x₀' hR₀) (EBall.center (0 : 𝔼 (m + 1)) hR₀)
    exact lt_of_eq_of_lt e.symm hpgh
  have h := H (componentOpens (𝔼 (m + 1)) x₀) (μ.comap Subtype.val) hcov (isRiemannianVolume_comap _ hμ) k hk hk0
    (ricciGE_restrict _ hRic) x₀' hpgh'
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 (m + 1))] at h

end RicciGeometry
