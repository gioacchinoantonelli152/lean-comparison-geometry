module

public import IntermediateCurvature.Splitting.Lemma41Const
public import IntermediateCurvature.Metric.GeodesicLength
public import IntermediateCurvature.Foundations.RiemannianVolume
public import IntermediateCurvature.Conditional.Inputs

/-!
# Lemma 4.1 (finite segment ⇒ one more splitting direction), unconditional

**`lemma41Input : Conditional.Lemma41Input.{u} L41 δs41`**, in every universe, with explicit
universe-free constants.

Proof chain at scale `s` (`K = CP22 n`, `A = ε⁻¹`, `θ = ε/7`, `R = qsRad n (k+1) K A θ`,
`α = qsAlpha n (k+1) K A θ`, `r = R s / 2`):
1. the volume measure: `borel M` and `exists_isRiemannianVolume_aux`;
2. `exists_splitFrame_of_segment` at scale `r` with `ℓ = L s`, `δ = δ_s s`, `κ = δ_s/s²`,
   `ϑ = coreEps n (k+1) η / 121`: an `IsSplitFrame (k+1) (coreEps) (L/(4R)) r q …`;
3. `exists_splitting_map_of_splitFrame` with `η = α²/C`, `C = (k+1)² + 4(k+1)/R²`: harmonic
   `u` on `B_{4r} ⊇ B_{Rs}` with `|∇u| ≤ K` on `B_{Rs}` and the `L²` bound `SplittingBound`;
4. `u - u(q)` and the pointwise AM–GM bound `splitDefect1 ≤ splitExcess/(2λ) + λC/2`
   (`λ = α/C`) give the `L¹` defect bound `≤ α μ(B_{Rs})`;
5. `exists_product_approx_of_splitting`: `GHClose` at radius `ε⁻¹ s` with error `ε s/7`
   into `ℝ^{k+1} × Y`, `Y` proper geodesic;
6. `GHClose.exists_isPointedApprox` (target geodesic: `isGeodesicSpace_withLp_of_isGeodesicSpace`)
   gives the pointed `εs`-approximation of Definition 2.1; `Y` is a length space.

Constants (functions of `n, k, ε` only, through `qsRad`, `qsAlpha`, `coreEps`, `coreL`; explicit up
to the universe-free choices `cyB`, `geoRad`, `geoTau`; no universe parameter):
`δs41 = min(1/2, α, 4 coreEps/R², ϑR/200, 1/(1600 n R²), (W/(2400R²))²/n, W/27)`,
`L41 = ε⁻¹ + 1 + 10⁶R/ϑ + 4R coreL + 38400 R² n/W`, `W = 20 n R ϑ^{n+1}/2^{n+2}`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### The `L¹` defect of the normalised splitting map -/

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
/-- From the `L²` bound `SplittingBound`-type estimate on `B_{2r}(q)` with `η = α²/C`,
`C = m² + m s²/r²`, the normalised map `u - u(q)` has `L¹` defect `≤ α μ(B_{2r})` at scale `s`. -/
theorem lintegral_splitDefect1_le {m : ℕ} {u : Fin m → M → ℝ} {q : M} {r s α C η : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hC : 0 < C) (hη : η = α ^ 2 / C)
    (hCdef : C = (m : ℝ) ^ 2 + m * s ^ 2 / r ^ 2)
    (hsm : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball q (ENNReal.ofReal (2 * r))))
    (hbound : ∫⁻ y in eball q (ENNReal.ofReal (2 * r)),
        ENNReal.ofReal (splitExcess (n := n) u r y) ∂μ ≤
      ENNReal.ofReal η * μ (eball q (ENNReal.ofReal (2 * r)))) :
    ∫⁻ y in eball q (ENNReal.ofReal (2 * r)),
        ENNReal.ofReal (splitDefect1 (n := n) (fun a y ↦ u a y + -u a q) s y) ∂μ ≤
      ENNReal.ofReal α * μ (eball q (ENNReal.ofReal (2 * r))) := by
  set B := eball q (ENNReal.ofReal (2 * r)) with hB
  have hsmB : ∀ a, ∀ y ∈ B, CMDiffAt ∞ (u a) y := fun a y hy ↦
    (hsm a).contMDiffAt (isOpen_eball.mem_nhds hy)
  have hD1 : ∀ y ∈ B, splitDefect1 (n := n) (fun a y ↦ u a y + -u a q) s y =
      splitDefect1 (n := n) u s y := by
    intro y hy
    have e1 : ∀ a, rgrad (E := 𝔼 n) (fun y ↦ u a y + -u a q) y = rgrad (E := 𝔼 n) (u a) y :=
      fun a ↦ rgrad_add_const _ ((hsmB a y hy).mdifferentiableAt (by simp))
    have e2 : ∀ a, rhess (𝔼 n) (fun y ↦ u a y + -u a q) y = rhess (𝔼 n) (u a) y :=
      fun a ↦ rhess_add_const_l41 _ ((hsmB a y hy).of_le (by simp))
    simp only [splitDefect1, gramField_apply, e1, e2]
  set l := α / C with hl
  have hl0 : 0 < l := by positivity
  have hpt : ∀ y ∈ B, ENNReal.ofReal (splitDefect1 (n := n) (fun a y ↦ u a y + -u a q) s y) ≤
      ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (splitExcess (n := n) u r y) +
        ENNReal.ofReal (l * C / 2) := by
    intro y hy
    have hE0 : 0 ≤ splitExcess (n := n) u r y := by
      unfold splitExcess
      have := defectSq_nonneg (gramField (E := 𝔼 n) u y)
      have : 0 ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
        Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _
      positivity
    have h := splitDefect1_le_splitExcess (n := n) u hr hl0 y (t := s)
    rw [← hD1 y hy, ← hCdef] at h
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (2 * l) by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (show (0 : ℝ) ≤ 1 / (2 * l) by positivity) hE0)
        (show (0 : ℝ) ≤ l * C / 2 by positivity)]
    refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
    ring
  calc ∫⁻ y in B, ENNReal.ofReal (splitDefect1 (n := n) (fun a y ↦ u a y + -u a q) s y) ∂μ
      ≤ ∫⁻ y in B, (ENNReal.ofReal (1 / (2 * l)) *
          ENNReal.ofReal (splitExcess (n := n) u r y) + ENNReal.ofReal (l * C / 2)) ∂μ :=
        setLIntegral_mono' isOpen_eball.measurableSet hpt
    _ = ENNReal.ofReal (1 / (2 * l)) *
          ∫⁻ y in B, ENNReal.ofReal (splitExcess (n := n) u r y) ∂μ +
            ENNReal.ofReal (l * C / 2) * μ B := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ ≤ ENNReal.ofReal (1 / (2 * l)) * (ENNReal.ofReal η * μ B) +
          ENNReal.ofReal (l * C / 2) * μ B :=
        by gcongr
    _ = ENNReal.ofReal α * μ B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (2 * l) by positivity),
          ← add_mul, ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / (2 * l) * η by rw [hη]; positivity)
            (show (0 : ℝ) ≤ l * C / 2 by positivity)]
        congr 2
        rw [hl, hη]
        field_simp
        ring

/-! ### The frame of Lemma 4.1 -/

/-- **Step 2** (F1a at scale `r = Rs/2`): the hypotheses of Lemma 4.1 give an `IsSplitFrame` with
error `coreEps n (k+1) η` and far scale `L s/(8r)`. -/
theorem l41_frame (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ} {Z : Type*}
    [PseudoMetricSpace Z] {z₀ : Z} {γ : ℝ → Z} {q : M} {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hRic : RicciGE n M (-(δs41 n k ε / s ^ 2)))
    {f : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hf : GHClose f (toMetricOf q) (WithLp.toLp 2 (0, z₀)) (L41 n k ε * s) (δs41 n k ε * s))
    (hγ0 : γ 0 = z₀) (hγ : ∀ a ∈ Icc (-(L41 n k ε * s)) (L41 n k ε * s),
      ∀ b ∈ Icc (-(L41 n k ε * s)) (L41 n k ε * s), dist (γ a) (γ b) = |a - b|) :
    ∃ (q₁ q₂ : Fin (k + 1) → M) (p₁ p₂ : Fin (k + 1) → Fin (k + 1) → M),
      IsSplitFrame (k + 1) (coreEps n (k + 1) (l41Eta n k ε))
        (L41 n k ε * s / (8 * (l41R n k ε * s / 2))) (l41R n k ε * s / 2) q q₁ q₂ p₁ p₂ := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hR : 0 < l41R n k ε := l41R_pos hε
  have hϑ : 0 < l41Theta n k ε := l41Theta_pos hε
  have hϑ1 : l41Theta n k ε ≤ 1 := l41Theta_le_one n k ε
  have hW : 0 < l41W n k ε := l41W_pos hn1 hε
  have hδs : 0 < δs41 n k ε := δs41_pos hn1 hε
  have hcϑ : 121 * l41Theta n k ε = coreEps n (k + 1) (l41Eta n k ε) := by
    unfold l41Theta; ring
  have hW0 : 2 ^ (n + 2) * l41W n k ε = 20 * n * l41R n k ε * l41Theta n k ε ^ (n + 1) := by
    unfold l41W; field_simp
  obtain ⟨-, -, hδϑ, hδn, hδW1, hδW2⟩ := δs41_le n k ε
  obtain ⟨hL1, -, hL3, hL0⟩ := le_L41 (k := k) hn1 hε
  rw [← hcϑ]
  generalize l41R n k ε = R at *
  generalize l41Theta n k ε = ϑ at *
  generalize l41W n k ε = W at *
  generalize δs41 n k ε = δs at *
  generalize L41 n k ε = L at *
  have hκr : ((n : ℝ) - 1) * (δs / s ^ 2) * (80 * (R * s / 2)) ^ 2 ≤ 1 := by
    have e : ((n : ℝ) - 1) * (δs / s ^ 2) * (80 * (R * s / 2)) ^ 2 =
        ((n : ℝ) - 1) * δs * (1600 * R ^ 2) := by
      field_simp; ring
    rw [e]
    have h1 : δs * (1600 * n * R ^ 2) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδn; exact hδn
    nlinarith [mul_nonneg hδs.le (sq_nonneg R)]
  have hsmall := l41_small_arith hn hR hL0 hW hδs.le hs
    (by rw [div_le_iff₀ hW] at hL3; linarith)
    (by rw [le_div_iff₀ hn0] at hδW1; linarith) (by linarith) hW0 (ϑ := ϑ)
  exact exists_splitFrame_of_segment (μ := μ) hn hμ (k := k) (q := q)
    (ℓ := L * s) (δ := δs * s) (κ := δs / s ^ 2) (r := R * s / 2) (ϑ := ϑ) (by positivity) hϑ
    hϑ1 (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hδϑ hs.le])
    (by
      have h1 : 10 ^ 6 * R ≤ ϑ * L := by rw [div_le_iff₀ hϑ] at hL1; linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hs.le])
    (by positivity) hκr hsmall hRic hf hγ0 hγ

/-! ### Lemma 4.1 -/

/-- **Steps 3–6**: a split frame at scale `r = Rs/2` with error `coreEps n (k+1) η` and far scale
`L s/(8r)` makes `B_s(q)` a `(k+1, ε)`-split ball. -/
theorem l41_isSplitBall_of_frame {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hn : 2 ≤ n)
    (hμ : IsRiemannianVolume n M μ) {k : ℕ} (hkn : k < n) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hRic : RicciGE n M (-(δs41 n k ε / s ^ 2))) {q : M} {q₁ q₂ : Fin (k + 1) → M}
    {p₁ p₂ : Fin (k + 1) → Fin (k + 1) → M}
    (hF : IsSplitFrame (k + 1) (coreEps n (k + 1) (l41Eta n k ε))
      (L41 n k ε * s / (8 * (l41R n k ε * s / 2))) (l41R n k ε * s / 2) q q₁ q₂ p₁ p₂) :
    IsSplitBall (k + 1) ε s q := by
  have hn1 : 1 ≤ n := by omega
  have hR : 0 < l41R n k ε := l41R_pos hε
  have hα : 0 < l41Alpha n k ε := l41Alpha_pos hε
  have hC : 0 < l41C n k ε := l41C_pos hε
  have hη : 0 < l41Eta n k ε := l41Eta_pos hε
  have hδs : 0 < δs41 n k ε := δs41_pos hn1 hε
  obtain ⟨hδα, hδc, -, -, -, -⟩ := δs41_le n k ε
  obtain ⟨-, hL2, -, -⟩ := le_L41 (k := k) hn1 hε
  have hr : 0 < l41R n k ε * s / 2 := by positivity
  have h2r : 2 * (l41R n k ε * s / 2) = l41R n k ε * s := by ring
  -- P0a: the splitting map
  have hRic' : RicciGE n M (-(δs41 n k ε * l41R n k ε ^ 2 / 4 / (l41R n k ε * s / 2) ^ 2)) := by
    have e : δs41 n k ε * l41R n k ε ^ 2 / 4 / (l41R n k ε * s / 2) ^ 2 = δs41 n k ε / s ^ 2 := by
      field_simp; ring
    rw [e]; exact hRic
  obtain ⟨u, hsm, hharm, hgrad, hbound, -⟩ := exists_splitting_map_of_splitFrame (μ := μ) hn1 hμ
    (k := k + 1) (by omega) (by omega) hη (ε := δs41 n k ε * l41R n k ε ^ 2 / 4)
    (Ψ := coreEps n (k + 1) (l41Eta n k ε)) (L := L41 n k ε * s / (8 * (l41R n k ε * s / 2)))
    hr (by positivity) (by rw [le_div_iff₀ (by positivity)] at hδc; linarith)
    (coreEps_pos hη).le le_rfl
    (by
      have e : L41 n k ε * s / (8 * (l41R n k ε * s / 2)) = L41 n k ε / (4 * l41R n k ε) := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]; linarith)
    hRic' hF
  -- the `L¹` defect of `u - u(q)`
  have hdef := lintegral_splitDefect1_le (μ := μ) (q := q) (s := s) hr hα hC rfl
    (by rw [show (l41C n k ε) = ((k : ℝ) + 1) ^ 2 + 4 * ((k : ℝ) + 1) / l41R n k ε ^ 2 from rfl]
        push_cast; field_simp; ring)
    (fun a ↦ (hsm a).mono (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)))) hbound
  rw [h2r] at hdef
  -- QS
  have hRicQS : RicciGE n M (-(l41Alpha n k ε / s ^ 2)) :=
    ricciGE_mono_l41 hRic (neg_le_neg (div_le_div_of_nonneg_right hδα (by positivity)))
  have hB4 : eball q (ENNReal.ofReal (l41R n k ε * s)) ⊆
      eball q (ENNReal.ofReal (4 * (l41R n k ε * s / 2))) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  rw [h2r] at hgrad
  obtain ⟨Y, instY, hYp, hYg, y, g, hg, -⟩ := exists_product_approx_of_splitting (μ := μ) hn hμ
    (k := k + 1) (K := CP22 n) (A := ε⁻¹) (θ := ε / 7) (t := s) (CP22_pos n) (inv_pos.2 hε)
    (by positivity) hs hRicQS (u := fun a y ↦ u a y + -u a q)
    (fun a ↦ ((hsm a).mono hB4).add contMDiffOn_const)
    (fun a y hy ↦ by
      rw [rlap_add_const_of_contMDiffAt _
        (((hsm a).contMDiffAt (isOpen_eball.mem_nhds (hB4 hy))).of_le (by simp))]
      exact hharm a y (hB4 hy))
    (fun a y hy ↦ by
      rw [rgrad_add_const _ (((hsm a).contMDiffAt (isOpen_eball.mem_nhds (hB4 hy))).mdifferentiableAt
        (by simp))]
      exact hgrad a y hy)
    (fun a ↦ by simp) hdef
  -- restriction to the pointed approximation of Definition 2.1
  obtain ⟨g', hg', -⟩ := GHClose.exists_isPointedApprox
    (isGeodesicSpace_withLp_of_isGeodesicSpace hYg) hg (R := ε⁻¹ * s) (by positivity) le_rfl
  unfold IsSplitBall IsSplit
  exact ⟨Y, instY, hYp, isLengthSpace_of_isGeodesicSpace hYg, y, g',
    hg'.mono (le_of_eq (by ring))⟩

/-- **Lemma 4.1** (finite segment ⇒ one more splitting direction), unconditional, in every
universe, with the explicit universe-free constants `L41`, `δs41`. -/
theorem lemma41Input : Conditional.Lemma41Input.{u} L41 δs41 := by
  intro n k hn hkn ε hε hε1
  have hn1 : 1 ≤ n := by omega
  refine ⟨lt_L41 hn1 hε, δs41_pos hn1 hε, δs41_lt_one n k ε, ?_⟩
  intro M _ _ _ _ _ _ _ _ q s hs hRic Z _ _ _ z₀ ⟨f, hf⟩ ⟨γ, hγ0, hγ⟩
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume_aux (n := n) (M := M)
  obtain ⟨q₁, q₂, p₁, p₂, hF⟩ := l41_frame (μ := μ) hn hμ hε hs hRic hf hγ0 hγ
  exact l41_isSplitBall_of_frame hn hμ hkn hε hs hRic hF

end IntermediateCurvature
