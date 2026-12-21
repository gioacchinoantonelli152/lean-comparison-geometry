module

public import RicciGeometry.Cone.Lemma1810Core
public import RicciGeometry.Cone.Prop188WideBounds
public import RicciGeometry.Cone.Colding

/-!
# Lemma 18.10

Lecture notes, Lemma 18.10 (p. 126; proof pp. 128–130): "Let `(Mⁿ, g)` be a complete Riemannian
manifold satisfying (#0), (#1), (#2′) for `δ, ν > 0`. Let `ε > 0` and `x, z₁, z₂ ∈ B_1(p) ∖ B_ε(p)`
with `|d(p, z₂) − (d(p, z₁) + d(z₁, z₂))| < δ`. Then
`|(d²(x,z₁) − d²(x,p) − d²(z₁,p))/(2 d(z₁,p) d(x,p)) − (d²(x,z₂) − d²(x,p) − d²(z₂,p))/(2 d(z₂,p) d(x,p))|
≤ Ψ(δ | n, ν, ε)`."

Readings: `Ψ(δ | n, ν, ε)` as `∀ τ > 0, ∃ δ₀ > 0, ∀ δ ∈ (0, δ₀]`;
the same `δ` in the alignment hypothesis and in (#0)–(#2′) (printed); `d(·,·)` as
`(edist · ·).toReal`; `M` complete (stated), not necessarily connected (the points lie in the
component of `p`); (#0) `RicciGE n M (−(n − 1)δ)`, (#1) `ν ≤ |B_1(p)|`, (#2′) as in `prop_18_8`.

Route: the segment `σ` from `z̃₁` to `z̃₂` of the notes is replaced by a flow
line of the gradient of the conical function of Proposition 18.8 rerun on a wide annulus
(`wide_conical_bounds_connected`); inward exits of segments are handled through a closed set of
degenerate times; see `RicciGeometry/Cone/Lemma1810Data.lean`.

* `lemma_18_10_connected` — the connected case, `n = m + 1`;
* **`lemma_18_10`** — Lemma 18.10.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean1810 (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Step

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Lemma 18.10 for one manifold**, from the conical function of the wide Proposition 18.8 and
its sup bound. -/
theorem lemma_1810_step (hμ : IsRiemannianVolume (m + 1) M μ) {δ ν : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) {p : M}
    (hν : 0 < ν) (hν1 : ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal)
    {ε' τ ηc η ρ θ κ IH IB : ℝ} (hε'0 : 0 < ε') (hε'4 : ε' ≤ 1 / 4)
    (hcone : ConeAlgebraBound ε' τ ηc) (hη : 0 < η) (hηε : η ≤ ε' / 32) (hηc' : 32 * η ≤ ηc)
    (hδη : δ ≤ η) (hρ : 0 < ρ) (hρε : ρ ≤ ε' / 8) (hθ : 0 < θ) (hθρ : θ ≤ ρ ^ 2)
    (hθη : θ < η / 8) (hθεη : θ ≤ ε' * η) (hθc : θ ≤ ηc) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hκc : 5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ≤ ηc) (hIB : 0 ≤ IB)
    (k1 : 1 / (16 * ρ ^ 2) * (segConst m (-δ * 1 ^ 2) * 1 * (2 * volModel (m + 1) (-1) 1) * IH) <
      κ * (ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2) / 3 *
        (ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2))
    (k2 : 1 / (16 * ρ ^ 2) * IB <
      κ * (ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2) / 3)
    {h : M → ℝ} (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ρ / 8) 12))
    (hΔ : ∀ y ∈ openAnnulus p (ρ / 8) 12, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ))
    (hHess : ∫⁻ y in annulus p ρ (5 / 2), hessConeErrE (𝔼 (m + 1)) h y ∂μ ≤ ENNReal.ofReal IH)
    (hbS : ∫⁻ y in trajRegion p ρ η,
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤ ENNReal.ofReal IB)
    (hdh : ∀ y ∈ annulus p ρ 1, |h y - distFn p y ^ 2| ≤ θ) :
    ∀ x ∈ annulus p ε' 1, ∀ z₁ ∈ annulus p ε' 1, ∀ z₂ ∈ annulus p ε' 1,
      |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
      |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
          (2 * (edist z₁ p).toReal * (edist x p).toReal) -
        ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
          (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  -- the cutoff `w` and its flow
  have h8 : openAnnulus p (ρ / 8) 8 ⊆ openAnnulus p (ρ / 8) 12 := fun y hy ↦
    ⟨hy.1, by linarith [hy.2]⟩
  obtain ⟨w, hw, hwc, hwU⟩ := colding_cutoff (n := m + 1) hρ (hh.mono h8)
    (fun y hy ↦ hΔ y (h8 hy))
  obtain ⟨Φ, hΦ⟩ := exists_isGradFlow (n := m + 1) hw hwc
  have h2 : openAnnulus p ρ 2 ⊆ openAnnulus p (ρ / 8) 12 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hHess' : ∫⁻ z in openAnnulus p ρ 2, hessConeErrE (𝔼 (m + 1)) h z ∂μ ≤
      ENNReal.ofReal IH := by
    refine (lintegral_mono_set fun y hy ↦ ?_).trans hHess
    exact mem_annulus_iff_distFn.2 ⟨hy.1.le, by linarith [hy.2]⟩
  have hKU : trajRegion p ρ η ⊆ openAnnulus p (ρ / 2) 2 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hKm : MeasurableSet (trajRegion p ρ η) := (isClosed_trajRegion p ρ η).measurableSet
  have hE2 : ∫⁻ z in trajRegion p ρ η,
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 4 * w z| ∂μ ≤
        ENNReal.ofReal IB := by
    calc ∫⁻ z in trajRegion p ρ η,
          ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 4 * w z| ∂μ =
          ∫⁻ z in trajRegion p ρ η,
            ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h z‖ ^ 2 - 4 * h z| ∂μ :=
          setLIntegral_congr_fun hKm fun y hy ↦ by
            rw [(hwU y (hKU hy)).2.1, (hwU y (hKU hy)).1]
      _ ≤ _ := hbS
  -- volumes
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
      rw [hm1]
      have := mul_le_of_le_one_right (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hδ1
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hνB : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)) :=
    (ENNReal.ofReal_le_ofReal hν1).trans ENNReal.ofReal_toReal_le
  have hballμ : ∀ z : M, (edist p z).toReal < 1 →
      ENNReal.ofReal (ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2) ≤
        μ (eball z (ENNReal.ofReal (η / 2))) := fun z hz ↦
    ofReal_le_measure_eball_of_mem (by omega) hRic1 hμ
      (IntermediateCurvature.mem_eball_ofReal_iff.2 hz |> mem_eball'.1) hνB (by positivity)
      (by linarith)
  have hV : μ (eball p (ENNReal.ofReal 1)) ≤ ENNReal.ofReal (volModel (m + 1) (-1) 1) :=
    measure_eball_le_volModel_of_ricciGE_of_le (by omega) hRic1 hμ p zero_le_one
      (Or.inl (by norm_num))
  have hV₁ : 0 < volModel (m + 1) (-1) 1 := volModel_pos (by omega) (by norm_num) (by norm_num)
  have hc₀ : 0 < ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2 := by
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := η / 2)
      (by positivity)
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  exact lemma_1810_of_data hμ hδ.le (ricciGE_mul_neg_of_pinching hRic) hε'0 hε'4 hcone hη hηε
    hηc' hδη hρ hρε hθ hθρ hθη hθεη hθc hκ hκ1 hκc hc₀ hballμ hV hV₁.le hIB k1 k2 hw hΦ
    (hh.mono h2) (fun z hz ↦ hΔ z (h2 hz)) (by positivity) hwU hdh hHess' hE2


end Step

/-- **Lemma 18.10 on a connected manifold** (`n = m + 1`). -/
theorem lemma_18_10_connected (m : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel (m + 1) (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ) 16 < δ →
        ∀ x ∈ annulus p ε 1, ∀ z₁ ∈ annulus p ε 1, ∀ z₂ ∈ annulus p ε 1,
          |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
          |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
              (2 * (edist z₁ p).toReal * (edist x p).toReal) -
            ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
              (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  -- parameters
  set ε' : ℝ := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨ηc₀, hηc₀, hcone₀⟩ := cone_algebra hε'0 (by linarith) hτ
  set ηc : ℝ := min ηc₀ 1 with hηcdef
  have hηc : 0 < ηc := lt_min hηc₀ one_pos
  have hηc1 : ηc ≤ 1 := min_le_right _ _
  have hcone : ConeAlgebraBound ε' τ ηc := hcone₀.mono (min_le_left _ _)
  set η : ℝ := min (ε' / 32) (ηc / 32) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε' / 32 := min_le_left _ _
  have hηc' : 32 * η ≤ ηc := by have := min_le_right (ε' / 32) (ηc / 32); linarith
  set ρ : ℝ := min (ε' / 8) (ηc / 64) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρε : ρ ≤ ε' / 8 := min_le_left _ _
  have hρc : ρ ≤ ηc / 64 := min_le_right _ _
  have hρ2 : ρ < 1 / 2 := by linarith
  set θ : ℝ := min (ρ ^ 2) (min (η / 16) (min (ε' * η) ((ηc / 64) ^ 2))) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hθρ : θ ≤ ρ ^ 2 := min_le_left _ _
  have hθη : θ < η / 8 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have hθεη : θ ≤ ε' * η := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθc2 : θ ≤ (ηc / 64) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ : ℝ := (ηc / 64) ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκdef]; nlinarith
  have hsqθ : √θ ≤ ηc / 64 := by
    calc √θ ≤ √((ηc / 64) ^ 2) := Real.sqrt_le_sqrt hθc2
      _ = ηc / 64 := Real.sqrt_sq (by positivity)
  have hsqκ : √κ ≤ ηc / 64 := by rw [hκdef, Real.sqrt_sq (by positivity)]
  have hθc : θ ≤ ηc := hθc2.trans (by nlinarith)
  have hκc : 5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ≤ ηc := by
    have h1 : κ ≤ ηc / 64 := by rw [hκdef]; nlinarith
    have h2 : θ ≤ ηc / 64 := hθc2.trans (by nlinarith)
    linarith
  set c₀ : ℝ := ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := η / 2)
      (by positivity)
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  set V₁ : ℝ := volModel (m + 1) (-1) 1 with hV₁def
  have hV₁ : 0 < V₁ := volModel_pos (by omega) (by norm_num) (by norm_num)
  set T₀ : ℝ := 1 / (16 * ρ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  obtain ⟨C, -, hB⟩ := wide_conical_bounds_connected.{u} m hν hρ hρ2
  have hG0 := w188G_nonneg m hρ
  set Cd : ℝ := w188G m ρ + 2 * (3 / 2) with hCd
  have hCd0 : 0 < Cd := by rw [hCd]; linarith
  obtain ⟨τ', hτ', h189⟩ := lemma_18_9_pointwise.{u} (m + 1) hν hρ hρ2 (div_pos hθ hCd0)
  obtain ⟨-, -, hΓ0, hB0, -, hH0⟩ := w188_zero m ν ρ C
  have hsc : Continuous fun δ : ℝ ↦ segConst m (-δ * 1 ^ 2) := by unfold segConst; fun_prop
  have t1 : ∀ᶠ δ in 𝓝 (0 : ℝ), T₀ * (segConst m (-δ * 1 ^ 2) * 1 * (2 * V₁) *
      w188Hess m ν ρ C δ) < κ * c₀ / 3 * c₀ := by
    have hc : Continuous fun δ : ℝ ↦ T₀ * (segConst m (-δ * 1 ^ 2) * 1 * (2 * V₁) *
        w188Hess m ν ρ C δ) := by
      have := continuous_w188Hess m ν ρ C
      fun_prop
    exact (hc.tendsto' 0 0 (by simp [hH0])).eventually (gt_mem_nhds (by positivity))
  have t2 : ∀ᶠ δ in 𝓝 (0 : ℝ), T₀ * w188B m ν ρ C δ < κ * c₀ / 3 :=
    ((continuous_const.mul (continuous_w188B m ν ρ C)).tendsto' 0 0 (by simp [hB0])).eventually
      (gt_mem_nhds (by positivity))
  have t3 : ∀ᶠ δ in 𝓝 (0 : ℝ), w188Γ m ν ρ C δ < Cd * τ' :=
    ((continuous_w188Γ m ν ρ C).tendsto' 0 0 hΓ0).eventually (gt_mem_nhds (mul_pos hCd0 hτ'))
  have t4 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < η :=
    (continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds hη)
  have hgk0 : 0 < gcKappa (m + 1) := by unfold gcKappa; positivity
  have t5 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * δ * (5 / 2) ^ 2 < gcKappa (m + 1) :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ (m : ℝ) * δ * (5 / 2) ^ 2).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds hgk0)
  have t6 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * (m * δ) * 12 ^ 2 < 1 :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ (m : ℝ) * (m * δ) * 12 ^ 2).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds one_pos)
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1
    (t1.and (t2.and (t3.and (t4.and (t5.and t6)))))
  refine ⟨r' / 2, by positivity,
    fun δ hδ hδr M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2' ↦ ?_⟩
  have hd : dist δ 0 < r' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hball hd
  have hδ1 : δ ≤ 1 := by linarith
  -- the conical function on the wide annulus
  obtain ⟨h, hh, hΔ, hGb, hHess, hbS, hγA⟩ :=
    hB δ hδ hδ1 k5.le k6.le M μ hμ hRic p hν1 h2'
  -- (d) via Lemma 18.9 with threshold `θ`
  have hdh : ∀ y ∈ annulus p ρ 1, |h y - distFn p y ^ 2| ≤ θ := by
    have hA'U : annulus p (3 * ρ / 4) (3 / 2) ⊆ openAnnulus p (ρ / 4) 4 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    have hUΩ : openAnnulus p (ρ / 4) 4 ⊆ openAnnulus p (ρ / 8) 12 := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprem := conical_pointwise_premise (n := m + 1) (isOpen_openAnnulus p (ρ / 4) 4)
      hA'U ((hh.mono hUΩ).of_le (by simp)) hG0
      (fun y hy ↦ hGb y hy.1.le (by linarith [hy.2])) p (R := 3 / 2)
      (fun y hy ↦ (mem_annulus_iff_distFn.1 hy).2.le) hCd0
    have hint : ∫⁻ y in annulus p (3 * ρ / 4) (3 / 2),
        ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| ∂μ ≤ ENNReal.ofReal τ' := by
      have e : ∀ y, ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| =
          ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal |h y - distFn p y ^ 2| := fun y ↦ by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le), abs_div, abs_of_pos hCd0,
          div_eq_inv_mul]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal Cd⁻¹ * ∫⁻ y in annulus p (3 * ρ / 4) (3 / 2),
            ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
          ≤ ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal (w188Γ m ν ρ C δ) := by gcongr
        _ = ENNReal.ofReal (Cd⁻¹ * w188Γ m ν ρ C δ) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le)).symm
        _ ≤ ENNReal.ofReal τ' := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_le_iff₀ hCd0]; exact k3.le
    intro y hy
    have key := h189 δ hδ hδ1 M μ hμ hRic p hν1 h2'
      (fun y ↦ (h y - distFn p y ^ 2) / Cd) hprem hint y hy
    simp only [abs_div, abs_of_pos hCd0] at key
    rwa [div_le_div_iff_of_pos_right hCd0] at key
  have hKm : MeasurableSet (trajRegion p ρ η) := (isClosed_trajRegion p ρ η).measurableSet
  have hbS' := hbS _ (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hKm
  intro x hx z₁ hz₁ z₂ hz₂ hal
  have hsub : annulus p ε 1 ⊆ annulus p ε' 1 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact mem_annulus_iff_distFn.2 ⟨by linarith, h2⟩
  exact lemma_1810_step hμ hδ hδ1 hRic hν hν1 hε'0 hε'4 hcone hη hηε hηc' k4.le hρ hρε hθ hθρ
    hθη hθεη hθc hκ hκ1 hκc (w188B_nonneg m (C := C) hν hρ hδ.le) k1 k2 hh hΔ hHess hbS' hdh
    x (hsub hx) z₁ (hsub hz₁) z₂ (hsub hz₂) hal

/-- **Lemma 18.10** (lecture notes, p. 126). For every `n`, `ν > 0`, `ε > 0` and `τ > 0` there is
`δ₀ > 0` such that for every `δ ∈ (0, δ₀]`, every complete Riemannian `n`-manifold `M` with
Riemannian volume `μ`, `Ric ≥ −(n − 1)δ` (#0), every `p` with (#2′) and `|B_1(p)| ≥ ν` (#1), and
all `x, z₁, z₂ ∈ B_1(p) ∖ B_ε(p)` with `|d(p, z₂) − (d(p, z₁) + d(z₁, z₂))| < δ`:
`|(d²(x,z₁) − d²(x,p) − d²(z₁,p))/(2 d(z₁,p) d(x,p)) −
  (d²(x,z₂) − d²(x,p) − d²(z₂,p))/(2 d(z₂,p) d(x,p))| ≤ τ`. -/
theorem lemma_18_10 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∀ z₁ ∈ annulus p ε 1, ∀ z₂ ∈ annulus p ε 1,
          |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
          |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
              (2 * (edist z₁ p).toReal * (edist x p).toReal) -
            ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
              (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus is empty
    refine ⟨1, one_pos, fun δ _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ x hx ↦ ?_⟩
    exfalso
    have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
    have := eq_of_edist_ne_top_of_dim_zero hx1
    subst this
    exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ₀, hδ₀, hmain⟩ := lemma_18_10_connected.{u} m hν hε hτ
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ M _ _ _ _ _ _ _ _ _ μ hμ hRic p h2' hν1 x hx z₁ hz₁ z₂ hz₂
    hal ↦ ?_⟩
  set U := componentOpens (𝔼 (m + 1)) p with hUdef
  set pU : U := ⟨p, mem_componentOpens _ p⟩ with hpU
  have hball : ∀ r : ℝ, μ.comap Subtype.val (eball pU (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := fun r ↦
    comap_eball_component (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) μ p _
  have hmem : ∀ y ∈ annulus p ε 1, y ∈ (U : Set M) := fun y hy ↦
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_lt (mem_eball'.1 hy.1))
  exact hmain δ hδ hδδ₀ U (μ.comap Subtype.val) (isRiemannianVolume_comap U hμ)
    (ricciGE_restrict U hRic) pU (by rw [hball]; exact hν1) (by simp only [hball]; exact h2')
    ⟨x, hmem x hx⟩ hx ⟨z₁, hmem z₁ hz₁⟩ hz₁ ⟨z₂, hmem z₂ hz₂⟩ hz₂ hal

end RicciGeometry
