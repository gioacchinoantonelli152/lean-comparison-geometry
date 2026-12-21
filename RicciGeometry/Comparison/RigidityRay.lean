module

public import RicciGeometry.Comparison.RigidityRiccati
public import RicciGeometry.Comparison.HessianComparisonRiccati

/-!
# Ray rigidity: equality in the Riccati comparison along a ray (Bishop–Gromov rigidity, R1)

Lecture notes, proof of Theorem 8.5, equality in (i) (pp. 47–48) and Remark 8.2 (p. 44–45).

* `jacobiGram_eq_of_density_ratio_const`: along a unit-speed radial geodesic `γ(t) = exp_p(tθ)`
  without conjugate points on `(0, T)` and with `Ric(γ′, γ′) ≥ m κ`, if the polar density ratio
  `√det G / sn_κ^m` is constant on `(a, T)`, `0 ≤ a < T`, then the Gram matrix of the Jacobi fields
  is `G = sn_κ² · 1` on all of `(0, T)`.

Route: `riccati_rigidity_scalar` (backward propagation) gives `u = m cs / sn` on `(0, T)`; then
the Riccati expression is `≥ 0` (`Ric ≥ m κ`), `jacobiGramDeriv_eq_of_riccati_eq` gives
`G′ = (2 cs / sn) G`, so `G / sn²` is constant, and `G / t² = Ĝ → 1` identifies the constant.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

/-- **Ray rigidity** (equality case of the Riccati comparison along a ray): a constant ratio
`√det G / sn_κ^m` on `(a, T)` forces `G = sn_κ² · 1` on `(0, T)`. -/
theorem jacobiGram_eq_of_density_ratio_const {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank ℝ E = m + 1) {p : M} {θ : E} {w : Fin m → E}
    (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    {κ a T : ℝ} (ha : 0 ≤ a) (haT : a < T) (hT : ∀ t ∈ Ioo 0 T, t ∈ geodesicDomain p θ)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (jacobiGram (E := E) p θ w t).det)
    (hRic : ∀ t ∈ Ioo 0 T, (m : ℝ) * κ ≤
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t))
    (hconst : ∀ s ∈ Ioo a T, ∀ t ∈ Ioo a T,
      jacobiDensity (E := E) p θ w s / sn κ s ^ m = jacobiDensity (E := E) p θ w t / sn κ t ^ m) :
    ∀ t ∈ Ioo 0 T, jacobiGram (E := E) p θ w t = (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hsn, -, -⟩ := jacobiDensity_comparison hm hdim hθ hw hwθ hT hdet hRic
  have hθ' : ∀ t ∈ Ioo 0 T, HasDerivAt (jacobiDensity (E := E) p θ w)
      (jacobiDensity (E := E) p θ w t * jacobiMeanCurv (E := E) p θ w t) t := fun t ht ↦
    hasDerivAt_jacobiDensity (hT t ht) (hdet t ht)
  have hu : ∀ t ∈ Ioo 0 T, HasDerivAt (jacobiMeanCurv (E := E) p θ w)
      (jacobiMeanCurvDeriv (E := E) p θ w t) t := fun t ht ↦
    hasDerivAt_jacobiMeanCurv (hT t ht) (hdet t ht).ne'
  have hric : ∀ t ∈ Ioo 0 T, jacobiMeanCurvDeriv (E := E) p θ w t +
      jacobiMeanCurv (E := E) p θ w t ^ 2 / m + m * κ ≤ 0 := fun t ht ↦ by
    have h := jacobiMeanCurv_riccati hm hdim hθ hwθ (hT t ht) ht.1.ne' (hdet t ht).ne'
    linarith [hRic t ht]
  have hpos : ∀ t ∈ Ioo 0 T, 0 < jacobiDensity (E := E) p θ w t := fun t ht ↦
    Real.sqrt_pos.mpr (hdet t ht)
  have hueq := riccati_rigidity_scalar hm hθ' hu hric hpos (tendsto_jacobiDensity hm)
    (tendsto_mul_jacobiMeanCurv hw) ha haT hconst
  -- the Gram matrix satisfies `G' = 2 (cs / sn) G`
  have hG' : ∀ t ∈ Ioo 0 T, ∀ i j, jacobiGramDeriv (E := E) p θ w t i j =
      2 * (cs κ t / sn κ t) * jacobiGram (E := E) p θ w t i j := by
    intro t ht i j
    have hsnt := (hsn t ht).ne'
    have hev : jacobiMeanCurv (E := E) p θ w =ᶠ[𝓝 t] fun s ↦ m * (cs κ s / sn κ s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hueq s hs, mul_div_assoc]
    have hd1 : HasDerivAt (jacobiMeanCurv (E := E) p θ w) (m * (-(cs κ t / sn κ t) ^ 2 - κ)) t :=
      ((hasDerivAt_cs_div_sn κ t hsnt).const_mul (m : ℝ)).congr_of_eventuallyEq hev
    have hud := (hu t ht).unique hd1
    have hut : jacobiMeanCurv (E := E) p θ w t = m * (cs κ t / sn κ t) := by
      rw [hueq t ht, mul_div_assoc]
    have hE : 0 ≤ jacobiMeanCurvDeriv (E := E) p θ w t +
        jacobiMeanCurv (E := E) p θ w t ^ 2 / m +
        (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
          (radialVel (E := E) p θ t) := by
      rw [hud, hut]
      have : ((m : ℝ) * (cs κ t / sn κ t)) ^ 2 / m = m * (cs κ t / sn κ t) ^ 2 := by
        field_simp
      rw [this]
      linarith [hRic t ht]
    have hder := jacobiGramDeriv_eq_of_riccati_eq hm hdim hθ hwθ (hT t ht) ht.1.ne'
      (hdet t ht).ne' hE
    rw [hder, hut]
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp
  -- `G / sn²` is constant on `(0, T)`
  have hconstG : ∀ i j, ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T,
      jacobiGram (E := E) p θ w s i j / sn κ s ^ 2 =
        jacobiGram (E := E) p θ w t i j / sn κ t ^ 2 := by
    intro i j
    have hd : ∀ t ∈ Ioo 0 T, HasDerivAt
        (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) 0 t := by
      intro t ht
      have h1 := (hasDerivAt_jacobiGram (w := w) (hT t ht) i j).div
        ((hasDerivAt_sn κ t).pow 2) (pow_ne_zero 2 (hsn t ht).ne')
      refine h1.congr_deriv ?_
      have := hG' t ht i j
      have hsnt := (hsn t ht).ne'
      rw [this]
      simp only [Nat.cast_ofNat, Pi.pow_apply, Nat.reduceSub, pow_one]
      field_simp
      ring
    intro s hs t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd t ht).deriv) hs ht
  -- the constant is `δ_ij`
  intro t ht
  ext i j
  have hlim : Tendsto (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) (𝓝[>] 0)
      (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
    have hc : Tendsto (fun s ↦ jacobiGramUnit (E := E) p θ w s i j) (𝓝[>] 0)
        (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
      have h0 := (continuousAt_pi.mp (continuousAt_pi.mp
        (continuousAt_jacobiGramUnit (E := E) (p := p) (θ := θ) (w := w)) i) j).tendsto
      rw [jacobiGramUnit_zero hw] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hsn' : Tendsto (fun s ↦ sn κ s / s) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have := hc.div (hsn'.pow 2) (by simp)
    rw [one_pow, div_one] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T from ha.trans_lt haT)] with s hs
    have hsn0 : sn κ s ≠ 0 := (hsn s hs).ne'
    have hs0 : s ≠ 0 := hs.1.ne'
    simp only [Pi.div_apply, jacobiGram_eq_smul, Matrix.smul_apply, smul_eq_mul, div_pow]
    field_simp
  have hevc : (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) =ᶠ[𝓝[>] 0]
      fun _ ↦ jacobiGram (E := E) p θ w t i j / sn κ t ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T from ha.trans_lt haT)] with s hs
    exact hconstG i j s hs t ht
  have hconstlim := (tendsto_const_nhds.congr' hevc.symm : Tendsto
    (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) (𝓝[>] 0)
    (𝓝 (jacobiGram (E := E) p θ w t i j / sn κ t ^ 2)))
  have hval := tendsto_nhds_unique hconstlim hlim
  have hsnt := (hsn t ht).ne'
  rw [Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_iff (pow_ne_zero 2 hsnt)] at hval
  rw [hval]
  ring

end RicciGeometry
