module

public import RicciGeometry.Cone.Lemma1810Select

/-!
# The cosine law along one good flow line (supporting Lemma 18.10)

Lecture notes, proof of Lemma 18.10 (pp. 128–130). For a base point `q ∈ B_1(p) ∖ B_ρ(p)` and a
flow line `u_s = Φ_s y` of `∇w` that stays in `trajRegion p ρ η`, along which the stopped error
integrals are at most `κ` and `d_q` is differentiable at almost every time, the quantity
`G(s) = (d(q, u_s)² − h(q) − w(u_s)) e^{−2s}` changes by at most `5κ + 2η_S`.

The inward exits are handled through the closed set of times
`S = {s : d(q, p) + d(p, u_s) − 2ρ ≤ d(q, u_s)}`: off `S` every segment from `q` to `u_s` avoids
`B̄_ρ(p)` (and stays in `B_2(p)`), on `S` the triangle `q, p, u_s` is almost degenerate and
`G(s) ≈ 2 d(p, q) √(w y)` directly (`abs_degenerate_le`).

* `abs_degenerate_le` — the algebra on `S`;
* `segment_mem_openAnnulus` — segments off `S` lie in `{ρ < d_p < 2}`;
* **`cone_cosLaw_point`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The algebra on the degenerate set: if `a + t − 2ρ ≤ ℓ ≤ a + t`, `|H − a²| ≤ θ`,
`|W − t²| ≤ θ` and `|W E² − Y| ≤ κ`, then `|(ℓ² − H − W) E − 2a√Y| ≤ 8ρ + 2θ + 2√θ + 2√κ`. -/
theorem abs_degenerate_le {ℓ a t H W E Y ρ θ κ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht1 : t ≤ 1)
    (hρ : 0 ≤ ρ) (ht : 2 * ρ ≤ t) (hℓ1 : a + t - 2 * ρ ≤ ℓ) (hℓ2 : ℓ ≤ a + t)
    (hH : |H - a ^ 2| ≤ θ) (hW : |W - t ^ 2| ≤ θ) (hE : 0 < E) (hE1 : E ≤ 1) (hW0 : 0 ≤ W)
    (hY : 0 ≤ Y) (hWY : |W * E ^ 2 - Y| ≤ κ) :
    |(ℓ ^ 2 - H - W) * E - 2 * a * √Y| ≤ 8 * ρ + 2 * θ + 2 * √θ + 2 * √κ := by
  have ht0 : 0 ≤ t := by linarith
  have k1 : |ℓ ^ 2 - a ^ 2 - t ^ 2 - 2 * a * t| ≤ 8 * ρ := by
    have hA : 0 ≤ a + t - 2 * ρ := by linarith
    have h1 : (a + t - 2 * ρ) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hA hℓ1 2
    have h2 : ℓ ^ 2 ≤ (a + t) ^ 2 := pow_le_pow_left₀ (hA.trans hℓ1) hℓ2 2
    rw [abs_le]; constructor <;> nlinarith
  have k2 : |(ℓ ^ 2 - H - W) - 2 * a * t| ≤ 8 * ρ + 2 * θ := by
    have e : (ℓ ^ 2 - H - W) - 2 * a * t =
        (ℓ ^ 2 - a ^ 2 - t ^ 2 - 2 * a * t) - (H - a ^ 2) - (W - t ^ 2) := by ring
    rw [e]
    have := abs_sub (ℓ ^ 2 - a ^ 2 - t ^ 2 - 2 * a * t - (H - a ^ 2)) (W - t ^ 2)
    have := abs_sub (ℓ ^ 2 - a ^ 2 - t ^ 2 - 2 * a * t) (H - a ^ 2)
    linarith
  have k3 : |(ℓ ^ 2 - H - W) * E - 2 * a * t * E| ≤ 8 * ρ + 2 * θ := by
    rw [← sub_mul, abs_mul, abs_of_pos hE]
    exact (mul_le_of_le_one_right (abs_nonneg _) hE1).trans k2
  have k4 : |t * E - √Y| ≤ √θ + √κ := by
    have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hW
    have e1 : t * E = √(t ^ 2 * E ^ 2) := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg ht0 hE.le)]
    have s1 := abs_sqrt_sub_sqrt_le (mul_nonneg (sq_nonneg t) (sq_nonneg E))
      (mul_nonneg hW0 (sq_nonneg E))
    have s2 := abs_sqrt_sub_sqrt_le (mul_nonneg hW0 (sq_nonneg E)) hY
    have b1 : √|t ^ 2 * E ^ 2 - W * E ^ 2| ≤ √θ := by
      refine Real.sqrt_le_sqrt ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg E), abs_sub_comm]
      have : E ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_right (abs_nonneg _) this).trans hW
    have b2 : √|W * E ^ 2 - Y| ≤ √κ := Real.sqrt_le_sqrt hWY
    rw [e1]
    calc |√(t ^ 2 * E ^ 2) - √Y|
        ≤ |√(t ^ 2 * E ^ 2) - √(W * E ^ 2)| + |√(W * E ^ 2) - √Y| := abs_sub_le _ _ _
      _ ≤ √θ + √κ := add_le_add (s1.trans b1) (s2.trans b2)
  have k5 : |2 * a * t * E - 2 * a * √Y| ≤ 2 * (√θ + √κ) := by
    have e : 2 * a * t * E - 2 * a * √Y = (2 * a) * (t * E - √Y) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have : 2 * a ≤ 2 := by linarith
    exact mul_le_mul this k4 (abs_nonneg _) (by norm_num)
  calc |(ℓ ^ 2 - H - W) * E - 2 * a * √Y|
      ≤ |(ℓ ^ 2 - H - W) * E - 2 * a * t * E| + |2 * a * t * E - 2 * a * √Y| :=
        abs_sub_le _ _ _
    _ ≤ 8 * ρ + 2 * θ + 2 * (√θ + √κ) := add_le_add k3 k5
    _ = _ := by ring

section Segment

variable {M : Type*} [EMetricSpace M] [ConnectedSpace M]

/-- A unit segment from `q` to `u` with `d(q,u) < d(q,p) + d(p,u) − 2ρ` and `d(p,q), d(p,u) < 1`
stays in `{ρ < d_p < 2}`. -/
theorem segment_mem_openAnnulus {p q u : M} {γ : ℝ → M} (hγ : IsUnitSegment q u γ) {ρ : ℝ}
    (hS : (edist q u).toReal < (edist q p).toReal + (edist p u).toReal - 2 * ρ)
    (hq : (edist p q).toReal < 1) (hu : (edist p u).toReal < 1) {t : ℝ}
    (ht : t ∈ Icc 0 (edist q u).toReal) : γ t ∈ openAnnulus p ρ 2 := by
  obtain ⟨h0, hD, hiso⟩ := hγ
  set D := (edist q u).toReal with hDdef
  have hqt : (edist q (γ t)).toReal = t := by
    have := hiso 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
    rw [this, ENNReal.toReal_ofReal ht.1]
  have htu : (edist (γ t) u).toReal = D - t := by
    have := hiso t ht D ⟨ht.1.trans ht.2, le_rfl⟩
    rw [hD, abs_of_nonpos (by linarith [ht.2])] at this
    rw [this, ENNReal.toReal_ofReal (by linarith [ht.2]), neg_sub]
  have t1 := toReal_edist_triangle q (γ t) p
  have t2 := toReal_edist_triangle p (γ t) u
  have t3 := toReal_edist_triangle p q (γ t)
  have t4 := toReal_edist_triangle p u (γ t)
  have t5 := toReal_edist_triangle q p u
  rw [edist_comm (γ t) p] at t1
  rw [edist_comm u (γ t)] at t4
  rw [hqt] at t1 t3
  rw [htu] at t2 t4
  rw [edist_comm q p] at t1 t5 hS
  constructor
  · show ρ < (edist p (γ t)).toReal
    by_contra hle; push Not at hle
    linarith
  · show (edist p (γ t)).toReal < 2
    linarith

end Segment

section Point

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  {w : M → ℝ} {Φ : ℝ → M → M}

/-- **The cosine law along one good flow line.** -/
theorem cone_cosLaw_point (hw : CMDiff ∞ w) (hΦ : IsGradFlow (n := n) w Φ) {h : M → ℝ}
    {p q y : M} {ρ η θ κ T : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hθ : 0 ≤ θ) (hθρ : θ ≤ ρ ^ 2)
    (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p ρ 2))
    (hwh : ∀ z ∈ trajRegion p ρ η, w z = h z ∧
      rgrad (E := 𝔼 n) w z = rgrad (E := 𝔼 n) h z)
    (hdw : ∀ z ∈ trajRegion p ρ η, |w z - distFn p z ^ 2| ≤ θ)
    (hq : |h q - distFn p q ^ 2| ≤ θ) (hq1 : distFn p q < 1)
    (hreg : ∀ s ∈ Icc 0 T, Φ s y ∈ trajRegion p ρ η)
    (hdiff : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDiffAt (distFn q) (Φ s y))
    (hF : ∫⁻ s in Icc 0 T, segmentIntegral
      ((openAnnulus p ρ 2).indicator (hessConeErrE (𝔼 n) h)) q (Φ s y) ≤ ENNReal.ofReal κ)
    (hE2 : ∫⁻ s in Icc 0 T,
      ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)| ≤ ENNReal.ofReal κ) :
    |((edist q (Φ T y)).toReal ^ 2 - h q - w (Φ T y)) * Real.exp (-2 * T) -
        ((edist q y).toReal ^ 2 - h q - w y)| ≤
      5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) := by
  have hc : Continuous fun s ↦ Φ s y := (hΦ.contMDiff_curve y).continuous
  have hdp : ∀ z : M, Continuous (distFn z) := fun z ↦ (lipschitzWith_distFn z).continuous
  have hW0 : ∀ z ∈ trajRegion p ρ η, 0 ≤ w z := fun z hz ↦ by
    have h1 := abs_le.1 (hdw z hz)
    have h2 : (2 * ρ) ^ 2 ≤ distFn p z ^ 2 := pow_le_pow_left₀ (by linarith) hz.1 2
    nlinarith
  have hy : y ∈ trajRegion p ρ η := by
    have := hreg 0 ⟨le_rfl, hT⟩; rwa [hΦ.zero] at this
  have hu1 : ∀ s ∈ Icc 0 T, distFn p (Φ s y) < 1 := fun s hs ↦ by
    have := (hreg s hs).2; linarith
  -- the bound `D = 2`
  have hD : ∀ s ∈ Icc 0 T, (edist q (Φ s y)).toReal ≤ 2 := fun s hs ↦ by
    have t := toReal_edist_triangle q p (Φ s y)
    rw [edist_comm q p] at t
    have h1 : (edist p (Φ s y)).toReal < 1 := hu1 s hs
    have h2 : (edist p q).toReal < 1 := hq1
    linarith
  -- the degenerate set of times
  set S : Set ℝ := {s | distFn q p + distFn p (Φ s y) - 2 * ρ ≤ distFn q (Φ s y)} with hSdef
  have hSc : IsClosed S :=
    isClosed_le ((continuous_const.add ((hdp p).comp hc)).sub continuous_const) ((hdp q).comp hc)
  have hSU : ∀ s ∈ Icc 0 T, s ∉ S → ∀ γ : ℝ → M, IsUnitSegment q (Φ s y) γ →
      ∀ t ∈ Icc 0 (edist q (Φ s y)).toReal, γ t ∈ openAnnulus p ρ 2 := by
    intro s hs hsS γ hγ t ht
    have hlt : distFn q (Φ s y) < distFn q p + distFn p (Φ s y) - 2 * ρ := not_le.1 hsS
    exact segment_mem_openAnnulus hγ hlt hq1 (hu1 s hs) ht
  -- the weight law
  have hweight : ∀ s ∈ Icc 0 T, |w (Φ s y) * Real.exp (-2 * s) ^ 2 - w y| ≤ κ := by
    intro s hs
    have h1 := abs_flow_weight_sub_le hΦ hw y hs.1
    have h2 : ∫⁻ r in Icc 0 s,
        ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ r y)‖ ^ 2 - 4 * w (Φ r y)| ≤ ENNReal.ofReal κ :=
      (lintegral_mono_set (Icc_subset_Icc le_rfl hs.2)).trans hE2
    have e : Real.exp (-2 * s) ^ 2 = Real.exp (-4 * s) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [e]
    exact (ENNReal.ofReal_le_ofReal_iff hκ).1 (h1.trans h2)
  set ηS : ℝ := 8 * ρ + 2 * θ + 2 * √θ + 2 * √κ with hηS
  have hSV : ∀ s ∈ S ∩ Icc 0 T, |((edist q (Φ s y)).toReal ^ 2 - h q - w (Φ s y)) *
      Real.exp (-2 * s) - 2 * distFn p q * √(w y)| ≤ ηS := by
    rintro s ⟨hsS, hs⟩
    have hsS' : distFn q p + distFn p (Φ s y) - 2 * ρ ≤ distFn q (Φ s y) := hsS
    have t := toReal_edist_triangle q p (Φ s y)
    have hqp : distFn q p = distFn p q := by simp only [distFn]; rw [edist_comm]
    rw [hqp] at hsS'
    rw [edist_comm q p] at t
    have hreg' := hreg s hs
    exact abs_degenerate_le (distFn_nonneg p q) hq1.le (by linarith [hreg'.2])
      hρ.le hreg'.1 hsS' t hq (hdw _ hreg') (Real.exp_pos _)
      (Real.exp_le_one_iff.2 (by linarith [hs.1])) (hW0 _ hreg') (hW0 y hy) (hweight s hs)
  have key := cone_cosLaw_flow hw hΦ (isOpen_openAnnulus p ρ 2) hh q y hT
    (fun s hs ↦ hwh _ (hreg s hs)) hD hdiff hSc hSU hSV
  -- the integral bound
  have hE2m : Measurable fun s ↦
      ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)| :=
    (ENNReal.continuous_ofReal.comp ((continuous_conicalErr_of_contMDiff hw).comp hc)).measurable
  have hint : ∫⁻ s in Icc 0 T, (2 * (ENNReal.ofReal 2 *
        segmentIntegral ((openAnnulus p ρ 2).indicator (hessConeErrE (𝔼 n) h)) q (Φ s y)) +
      ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)|) ≤
        ENNReal.ofReal (5 * κ) := by
    rw [lintegral_add_right _ hE2m]
    simp_rw [← mul_assoc]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    calc 2 * ENNReal.ofReal 2 * (∫⁻ s in Icc 0 T, segmentIntegral
            ((openAnnulus p ρ 2).indicator (hessConeErrE (𝔼 n) h)) q (Φ s y)) +
          ∫⁻ s in Icc 0 T,
            ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)|
        ≤ 2 * ENNReal.ofReal 2 * ENNReal.ofReal κ + ENNReal.ofReal κ := by gcongr
      _ = ENNReal.ofReal (5 * κ) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hκ]
          congr 1; ring
  have hηS0 : 0 ≤ ηS := by positivity
  have hfin := key.trans (add_le_add hint le_rfl)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  linarith

end Point

end RicciGeometry
