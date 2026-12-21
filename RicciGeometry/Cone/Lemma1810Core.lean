module

public import RicciGeometry.Cone.Lemma1810Data

/-!
# Lemma 18.10 from the analytic data (the main argument)

See `RicciGeometry/Cone/Lemma1810Data.lean` for the route. `lemma_1810_of_data` is stated on a
connected complete manifold `M^{m+1}` with the data of the conical function as hypotheses and
explicit numerical conditions on the parameters; the `Ψ`-form is assembled in
`RicciGeometry/Cone/Lemma1810.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Distances as real numbers: symmetry. -/
theorem dd_comm (a b : M) : (edist a b).toReal = (edist b a).toReal := by rw [edist_comm]

/-- **The small case of Lemma 18.10** (real-number form): if `t₂ − t₁ < 4η`, the alignment forces
`A = d(z₁, z₂)` to be small, and the closing algebra applies with the trivial data. -/
theorem cone_small_real {ε τ ηc η δ a t₁ t₂ D₁ D₂ A : ℝ} (hε : 0 < ε)
    (hcone : ConeAlgebraBound ε τ ηc) (hη : 0 < η) (hη1 : η ≤ 1 / 64) (hηc : 32 * η ≤ ηc)
    (hδη : δ ≤ η) (hx : ε ≤ a) (hx1 : a ≤ 1) (hz₁ : ε ≤ t₁) (hz₁1 : t₁ ≤ 1) (hz₂ : ε ≤ t₂)
    (hz₂1 : t₂ ≤ 1) (hA0 : 0 ≤ A) (hD₁0 : 0 ≤ D₁) (hD₁ : D₁ ≤ 2) (hD₂0 : 0 ≤ D₂)
    (hD₂ : D₂ ≤ 2) (tr1 : D₁ ≤ D₂ + A) (tr2 : D₂ ≤ D₁ + A) (hal : |t₂ - t₁ - A| ≤ δ)
    (hsmall : t₂ - t₁ < 4 * η) :
    |(D₁ ^ 2 - a ^ 2 - t₁ ^ 2) / (2 * t₁ * a) - (D₂ ^ 2 - a ^ 2 - t₂ ^ 2) / (2 * t₂ * a)| ≤
      τ := by
  have hal' := abs_le.1 hal
  have hA5 : A ≤ 5 * η := by linarith
  have htt : |t₂ - t₁| ≤ 4 * η := abs_le.2 ⟨by linarith, by linarith⟩
  have hsq : |t₂ ^ 2 - t₁ ^ 2| ≤ 8 * η := by
    have := abs_sq_sub_sq_le (x := t₂) (y := t₁) (B := 1) (abs_le.2 ⟨by linarith, hz₂1⟩)
      (abs_le.2 ⟨by linarith, hz₁1⟩)
    linarith
  have hDD : |D₂ ^ 2 - D₁ ^ 2| ≤ 4 * A := by
    have := abs_sq_sub_sq_le (x := D₂) (y := D₁) (B := 2) (abs_le.2 ⟨by linarith, hD₂⟩)
      (abs_le.2 ⟨by linarith, hD₁⟩)
    have h2 : |D₂ - D₁| ≤ A := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hA2 : A ^ 2 ≤ η := by
    have := pow_le_pow_left₀ hA0 hA5 2
    linarith [mul_le_mul_of_nonneg_left hη1 hη.le]
  have hz : ∀ u : ℝ, |u - u| ≤ ηc := fun u ↦ by rw [sub_self, abs_zero]; linarith
  have r9 : |t₂ ^ 2 * 1 ^ 2 - t₁ ^ 2| ≤ ηc := by rw [one_pow, mul_one]; linarith
  have r10 : |(0 ^ 2 - t₂ ^ 2 - t₂ ^ 2) * 1 - (A ^ 2 - t₂ ^ 2 - t₁ ^ 2)| ≤ ηc := by
    have e : (0 ^ 2 - t₂ ^ 2 - t₂ ^ 2) * 1 - (A ^ 2 - t₂ ^ 2 - t₁ ^ 2) =
        -(t₂ ^ 2 - t₁ ^ 2) - A ^ 2 := by ring
    rw [e]
    have := abs_sub (-(t₂ ^ 2 - t₁ ^ 2)) (A ^ 2)
    rw [abs_neg, abs_of_nonneg (sq_nonneg A)] at this
    linarith
  have r11 : |(D₂ ^ 2 - a ^ 2 - t₂ ^ 2) * 1 - (D₁ ^ 2 - a ^ 2 - t₁ ^ 2)| ≤ ηc := by
    have e : (D₂ ^ 2 - a ^ 2 - t₂ ^ 2) * 1 - (D₁ ^ 2 - a ^ 2 - t₁ ^ 2) =
        (D₂ ^ 2 - D₁ ^ 2) - (t₂ ^ 2 - t₁ ^ 2) := by ring
    rw [e]
    have := abs_sub (D₂ ^ 2 - D₁ ^ 2) (t₂ ^ 2 - t₁ ^ 2)
    linarith
  have r12 : |D₂ - D₂| ≤ 0 + ηc := by rw [zero_add]; exact hz D₂
  have r13 : |t₂ - t₁ - A| ≤ ηc := hal.trans (by linarith)
  exact hcone a t₁ t₂ D₁ D₂ A a t₂ (a ^ 2) (t₂ ^ 2) (t₁ ^ 2) t₁ 1 D₁ A D₂ 0 hx hx1 hz₁ hz₁1 hz₂
    hz₂1 hD₁0 hD₁ hD₂0 hD₂ hA0 (by linarith) one_pos le_rfl (by linarith) (by linarith) hD₁0
    (by linarith) hA0 (by linarith) hD₂0 (by linarith) le_rfl (by norm_num) (hz a) (hz t₂)
    (hz t₁) (hz D₁) (hz A) (hz _) (hz _) (hz _) r9 r10 r11 r12 r13

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The small case of Lemma 18.10**. -/
theorem lemma_1810_small {ε τ ηc η δ : ℝ} (hε : 0 < ε) (hcone : ConeAlgebraBound ε τ ηc)
    (hη : 0 < η) (hη1 : η ≤ 1 / 64) (hηc : 32 * η ≤ ηc) (hδη : δ ≤ η) {x p z₁ z₂ : M}
    (hx : ε ≤ (edist x p).toReal) (hx1 : (edist x p).toReal ≤ 1)
    (hz₁ : ε ≤ (edist z₁ p).toReal) (hz₁1 : (edist z₁ p).toReal ≤ 1)
    (hz₂ : ε ≤ (edist z₂ p).toReal) (hz₂1 : (edist z₂ p).toReal ≤ 1)
    (hal : |(edist z₂ p).toReal - (edist z₁ p).toReal - (edist z₁ z₂).toReal| ≤ δ)
    (hsmall : (edist z₂ p).toReal - (edist z₁ p).toReal < 4 * η) :
    |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
        (2 * (edist z₁ p).toReal * (edist x p).toReal) -
      ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
        (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  have tr1 := toReal_edist_triangle x z₂ z₁
  have tr2 := toReal_edist_triangle x z₁ z₂
  rw [edist_comm z₂ z₁] at tr1
  have tr3 := toReal_edist_triangle x p z₁
  have tr4 := toReal_edist_triangle x p z₂
  rw [edist_comm p z₁] at tr3
  rw [edist_comm p z₂] at tr4
  exact cone_small_real hε hcone hη hη1 hηc hδη hx hx1 hz₁ hz₁1 hz₂ hz₂1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (by linarith) ENNReal.toReal_nonneg (by linarith) tr1 tr2 hal hsmall

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `|d(a,b) − d(c,d)| ≤ d(a,c) + d(b,d)`. -/
theorem abs_dd_sub_le (a b c d : M) :
    |(edist a b).toReal - (edist c d).toReal| ≤ (edist a c).toReal + (edist b d).toReal := by
  have t1 := toReal_edist_triangle a c b
  have t2 := toReal_edist_triangle c d b
  have t3 := toReal_edist_triangle c a d
  have t4 := toReal_edist_triangle a b d
  rw [dd_comm c a] at t3
  rw [dd_comm d b] at t2
  rw [abs_le]; constructor <;> linarith

omit [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem toReal_edist_lt_of_mem_eball {c q : M} {r : ℝ} (h : q ∈ eball c (ENNReal.ofReal r)) :
    (edist c q).toReal < r := by
  rw [dd_comm]; exact ENNReal.toReal_lt_of_lt_ofReal (mem_eball.1 h)

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem mem_eball_one_of_lt {p q : M} (h : (edist p q).toReal < 1) :
    q ∈ eball p (ENNReal.ofReal 1) :=
  IntermediateCurvature.mem_eball_ofReal_iff.2 h

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The application of the closing algebra (`ConeAlgebraBound`) to the points of the argument. -/
theorem lemma_1810_apply {p x z₁ z₂ q₁ q₂ y u : M} {ε τ ηc η δ H₁ H₂ Y E : ℝ}
    (hcone : ConeAlgebraBound ε τ ηc) (hη : 0 < η) (hηc : 32 * η ≤ ηc) (hδη : δ ≤ η)
    (hxε : ε ≤ distFn p x) (hx1 : distFn p x < 1) (hz₁ε : ε ≤ distFn p z₁)
    (hz₁1 : distFn p z₁ < 1) (hz₂ε : ε ≤ distFn p z₂) (hz₂1 : distFn p z₂ < 1)
    (hal' : |(edist z₂ p).toReal - (edist z₁ p).toReal - (edist z₁ z₂).toReal| ≤ δ)
    (hxq₁ : (edist x q₁).toReal ≤ 5 * η / 2) (hz₂q₂ : (edist z₂ q₂).toReal ≤ 5 * η / 2)
    (hyz : (edist z₁ y).toReal < η / 2) (hq₁p : (edist p q₁).toReal < 1)
    (hq₂p : (edist p q₂).toReal < 1) (hy1 : (edist p y).toReal < 1)
    (hu1 : (edist p u).toReal ≤ 1) (hE : 0 < E) (hE1 : E ≤ 1)
    (hH₁ : |H₁ - distFn p q₁ ^ 2| ≤ ηc) (hH₂ : |H₂ - distFn p q₂ ^ 2| ≤ ηc)
    (hY : |Y - distFn p y ^ 2| ≤ ηc)
    (hw : |(edist p q₂).toReal ^ 2 * E ^ 2 - Y| ≤ ηc)
    (cl₂ : |((edist q₂ u).toReal ^ 2 - H₂ - (edist p q₂).toReal ^ 2) * E -
      ((edist q₂ y).toReal ^ 2 - H₂ - Y)| ≤ ηc)
    (cl₁ : |((edist q₁ u).toReal ^ 2 - H₁ - (edist p q₂).toReal ^ 2) * E -
      ((edist q₁ y).toReal ^ 2 - H₁ - Y)| ≤ ηc) :
    |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
        (2 * (edist z₁ p).toReal * (edist x p).toReal) -
      ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
        (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  have ex : distFn p x = (edist x p).toReal := dd_comm p x
  have ez₁ : distFn p z₁ = (edist z₁ p).toReal := dd_comm p z₁
  have ez₂ : distFn p z₂ = (edist z₂ p).toReal := dd_comm p z₂
  have e₂ : distFn p z₂ = (edist p z₂).toReal := rfl
  have tq₁ := toReal_edist_triangle q₁ p y
  have tq₂ := toReal_edist_triangle q₂ p y
  have tu₁ := toReal_edist_triangle q₁ p u
  have tu₂ := toReal_edist_triangle q₂ p u
  rw [dd_comm q₁ p] at tq₁ tu₁
  rw [dd_comm q₂ p] at tq₂ tu₂
  have tD₁ := toReal_edist_triangle x p z₁
  have tD₂ := toReal_edist_triangle x p z₂
  have tA := toReal_edist_triangle z₁ p z₂
  rw [dd_comm p z₁] at tD₁
  rw [dd_comm p z₂] at tD₂
  have i1 := abs_dd_sub_le x p q₁ p
  have i2 := abs_dd_sub_le z₂ p q₂ p
  have i3 := abs_dd_sub_le z₁ p y p
  have i4 := abs_dd_sub_le x z₁ q₁ y
  have i5 := abs_dd_sub_le z₁ z₂ y q₂
  have i6 := abs_dd_sub_le q₁ u x z₂
  have tuz := toReal_edist_triangle u q₂ z₂
  rw [edist_self, ENNReal.toReal_zero, add_zero] at i1 i2 i3
  rw [dd_comm q₁ p] at i1
  rw [dd_comm q₂ p] at i2
  rw [dd_comm y p] at i3
  rw [dd_comm q₁ x] at i6
  rw [dd_comm u q₂, dd_comm q₂ z₂] at tuz
  rw [dd_comm y q₂] at i5
  have p1 : ε ≤ (edist x p).toReal := by linarith only [hxε, ex]
  have p2 : (edist x p).toReal ≤ 1 := by linarith only [hx1, ex]
  have p3 : ε ≤ (edist z₁ p).toReal := by linarith only [hz₁ε, ez₁]
  have p4 : (edist z₁ p).toReal ≤ 1 := by linarith only [hz₁1, ez₁]
  have p5 : ε ≤ (edist z₂ p).toReal := by linarith only [hz₂ε, ez₂]
  have p6 : (edist z₂ p).toReal ≤ 1 := by linarith only [hz₂1, ez₂]
  have p7 : (edist x z₁).toReal ≤ 2 := by linarith only [tD₁, p2, p4]
  have p8 : (edist x z₂).toReal ≤ 2 := by linarith only [tD₂, p2, p6]
  have p9 : (edist z₁ z₂).toReal ≤ 2 := by linarith only [tA, p4, hz₂1, e₂]
  have p10 : (edist q₁ y).toReal ≤ 3 := by linarith only [tq₁, hq₁p, hy1]
  have p11 : (edist q₂ y).toReal ≤ 3 := by linarith only [tq₂, hq₂p, hy1]
  have p12 : (edist q₁ u).toReal ≤ 3 := by linarith only [tu₁, hq₁p, hu1]
  have p13 : (edist q₂ u).toReal ≤ 3 := by linarith only [tu₂, hq₂p, hu1]
  have s1 : |(edist x p).toReal - (edist p q₁).toReal| ≤ ηc :=
    i1.trans (by linarith only [hxq₁, hηc, hη])
  have s2 : |(edist z₂ p).toReal - (edist p q₂).toReal| ≤ ηc :=
    i2.trans (by linarith only [hz₂q₂, hηc, hη])
  have s3 : |(edist z₁ p).toReal - (edist p y).toReal| ≤ ηc :=
    i3.trans (by linarith only [hyz, hηc, hη])
  have s4 : |(edist x z₁).toReal - (edist q₁ y).toReal| ≤ ηc :=
    i4.trans (by linarith only [hxq₁, hyz, hηc, hη])
  have s5 : |(edist z₁ z₂).toReal - (edist q₂ y).toReal| ≤ ηc :=
    i5.trans (by linarith only [hz₂q₂, hyz, hηc, hη])
  have s6 : |(edist q₁ u).toReal - (edist x z₂).toReal| ≤ (edist q₂ u).toReal + ηc :=
    i6.trans (by linarith only [hxq₁, hz₂q₂, tuz, hηc, hη])
  have s7 : |(edist z₂ p).toReal - (edist z₁ p).toReal - (edist z₁ z₂).toReal| ≤ ηc :=
    hal'.trans (by linarith only [hδη, hηc, hη])
  exact hcone (edist x p).toReal (edist z₁ p).toReal (edist z₂ p).toReal (edist x z₁).toReal
    (edist x z₂).toReal (edist z₁ z₂).toReal (edist p q₁).toReal (edist p q₂).toReal H₁ H₂ Y
    (edist p y).toReal E (edist q₁ y).toReal (edist q₂ y).toReal
    (edist q₁ u).toReal (edist q₂ u).toReal p1 p2 p3 p4 p5 p6 ENNReal.toReal_nonneg p7
    ENNReal.toReal_nonneg p8 ENNReal.toReal_nonneg p9 hE hE1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg p10 ENNReal.toReal_nonneg p11
    ENNReal.toReal_nonneg p12 ENNReal.toReal_nonneg p13 s1 s2 s3 s4 s5 hH₁ hH₂ hY hw cl₂ cl₁ s6 s7

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The flow step of Lemma 18.10**: the flow line from `y` reaches the level `d(p, q₂)²`, and
the cosine laws with base points `q₁`, `q₂` and the weight law hold along it. -/
theorem lemma_1810_flow {h w : M → ℝ} {Φ : ℝ → M → M} (hw : CMDiff ∞ w)
    (hΦ : IsGradFlow (n := m + 1) w Φ) {p z₁ z₂ q₁ q₂ y : M} {ε η ρ θ κ : ℝ}
    (hη : 0 < η) (hηε : η ≤ ε / 32) (hρ : 0 < ρ) (hρε : ρ ≤ ε / 8) (hθ : 0 < θ)
    (hθρ : θ ≤ ρ ^ 2) (hθη : θ < η / 8) (hθεη : θ ≤ ε * η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p ρ 2))
    (hwh : ∀ z ∈ openAnnulus p (ρ / 2) 2, w z = h z ∧
      rgrad (E := 𝔼 (m + 1)) w z = rgrad (E := 𝔼 (m + 1)) h z)
    (hdh : ∀ z ∈ annulus p ρ 1, |h z - distFn p z ^ 2| ≤ θ)
    (hz₁ε : ε ≤ distFn p z₁) (hsm' : 4 * η ≤ (edist p z₂).toReal - (edist p z₁).toReal)
    (hz₂1 : distFn p z₂ < 1)
    (hlam1 : (edist p z₂).toReal - 5 * η / 2 ≤ (edist p q₂).toReal)
    (hlam2 : (edist p q₂).toReal ≤ (edist p z₂).toReal - 3 * η / 2)
    (hq₁A : (edist p q₁).toReal < 1 ∧ ε / 2 ≤ (edist p q₁).toReal)
    (hq₂A : (edist p q₂).toReal < 1 ∧ ε / 2 ≤ (edist p q₂).toReal)
    (hy1 : (edist p y).toReal < 1 - 3 * η) (hyε : ε / 2 ≤ (edist p y).toReal)
    (hyz : (edist z₁ y).toReal < η / 2)
    (hGood : ∀ T ∈ Icc 0 (1 / (16 * ρ ^ 2)), (∀ s ∈ Icc 0 T, Φ s y ∈ trajRegion p ρ η) →
      ∫⁻ s in Icc 0 T, ENNReal.ofReal
        |‖rgrad (E := 𝔼 (m + 1)) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)| ≤ ENNReal.ofReal κ ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q₁) (Φ s y)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q₂) (Φ s y)) ∧
      ∫⁻ s in Icc 0 T, segmentIntegral ((openAnnulus p ρ 2).indicator
        (hessConeErrE (𝔼 (m + 1)) h)) q₁ (Φ s y) ≤ ENNReal.ofReal κ ∧
      ∫⁻ s in Icc 0 T, segmentIntegral ((openAnnulus p ρ 2).indicator
        (hessConeErrE (𝔼 (m + 1)) h)) q₂ (Φ s y) ≤ ENNReal.ofReal κ) :
    ∃ T, 0 ≤ T ∧ Φ T y ∈ trajRegion p ρ η ∧ w (Φ T y) = (edist p q₂).toReal ^ 2 ∧
      |((edist q₁ (Φ T y)).toReal ^ 2 - h q₁ - (edist p q₂).toReal ^ 2) * Real.exp (-2 * T) -
        ((edist q₁ y).toReal ^ 2 - h q₁ - w y)| ≤
          5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ∧
      |((edist q₂ (Φ T y)).toReal ^ 2 - h q₂ - (edist p q₂).toReal ^ 2) * Real.exp (-2 * T) -
        ((edist q₂ y).toReal ^ 2 - h q₂ - w y)| ≤
          5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ∧
      |(edist p q₂).toReal ^ 2 * Real.exp (-2 * T) ^ 2 - w y| ≤ κ := by
  set K := trajRegion p ρ η with hKdef
  have hKU : K ⊆ openAnnulus p (ρ / 2) 2 := fun z hz ↦
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hKA : K ⊆ annulus p ρ 1 := fun z hz ↦
    mem_annulus_iff_distFn.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hdw : ∀ z ∈ annulus p ρ 1, |w z - distFn p z ^ 2| ≤ θ := fun z hz ↦ by
    have hz' : z ∈ openAnnulus p (ρ / 2) 2 := by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hz
      exact ⟨by linarith, by linarith⟩
    rw [(hwh z hz').1]; exact hdh z hz
  have hyA : y ∈ annulus p ρ 1 := mem_annulus_iff_distFn.2 ⟨by
    change ρ ≤ (edist p y).toReal; linarith, by change (edist p y).toReal < 1; linarith⟩
  have hwy := abs_le.1 (hdw y hyA)
  set lam := (edist p q₂).toReal with hlam
  have ty1 := toReal_edist_triangle p z₁ y
  have e₁ : distFn p z₁ = (edist p z₁).toReal := rfl
  have hwyL : w y ≤ lam ^ 2 := by
    have hdy : distFn p y = (edist p y).toReal := rfl
    have h1 : (edist p y).toReal ≤ (edist p z₁).toReal + η / 2 := by linarith
    have h2 : (edist p z₁).toReal + 3 * η / 2 ≤ lam := by linarith
    have h3 : 0 ≤ (edist p y).toReal := ENNReal.toReal_nonneg
    have h4 : (edist p y).toReal ^ 2 ≤ ((edist p z₁).toReal + η / 2) ^ 2 :=
      pow_le_pow_left₀ h3 h1 2
    have h5 : ((edist p z₁).toReal + 3 * η / 2) ^ 2 ≤ lam ^ 2 :=
      pow_le_pow_left₀ (by linarith) h2 2
    have h6 : ε ≤ (edist p z₁).toReal := hz₁ε
    have h7 : ((edist p z₁).toReal + 3 * η / 2) ^ 2 - ((edist p z₁).toReal + η / 2) ^ 2 =
        2 * ((edist p z₁).toReal * η) + 2 * η ^ 2 := by ring
    have h8 : ε * η ≤ (edist p z₁).toReal * η := mul_le_mul_of_nonneg_right h6 hη.le
    have h9 := sq_nonneg η
    rw [hdy] at hwy
    linarith [hwy.2]
  have hL1 : lam ^ 2 ≤ (1 - η) ^ 2 := by
    have h2 : lam ≤ 1 - η := by
      have : distFn p z₂ = (edist p z₂).toReal := rfl
      linarith
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  obtain ⟨T, hTI, hreg, hTw⟩ := flow_reaches_level_le hΦ hw (p := p) (x := y) hρ hη
    (by linarith) hθρ hθη hκ.le hκ1 hdw (by change 3 * ρ ≤ (edist p y).toReal; linarith)
    (by change (edist p y).toReal < 1; linarith) hwyL hL1
    fun T' hT' hreg' ↦ (hGood T' hT' hreg').1
  obtain ⟨hE2y, hd₁, hd₂, hF₁, hF₂⟩ := hGood T hTI hreg
  have hwhK : ∀ z ∈ K, w z = h z ∧
      rgrad (E := 𝔼 (m + 1)) w z = rgrad (E := 𝔼 (m + 1)) h z := fun z hz ↦ hwh z (hKU hz)
  have hdwK : ∀ z ∈ K, |w z - distFn p z ^ 2| ≤ θ := fun z hz ↦ hdw z (hKA hz)
  have hqann : ∀ q : M, (edist p q).toReal < 1 ∧ ε / 2 ≤ (edist p q).toReal →
      q ∈ annulus p ρ 1 := fun q hq ↦
    mem_annulus_iff_distFn.2 ⟨by change ρ ≤ (edist p q).toReal; linarith, hq.1⟩
  have cl₁ := cone_cosLaw_point hw hΦ hρ hη hθ.le hθρ hκ.le hTI.1 hh hwhK hdwK
    (hdh q₁ (hqann q₁ hq₁A)) hq₁A.1 hreg hd₁ hF₁ hE2y
  have cl₂ := cone_cosLaw_point hw hΦ hρ hη hθ.le hθρ hκ.le hTI.1 hh hwhK hdwK
    (hdh q₂ (hqann q₂ hq₂A)) hq₂A.1 hreg hd₂ hF₂ hE2y
  have hweight : |w (Φ T y) * Real.exp (-4 * T) - w y| ≤ κ :=
    (ENNReal.ofReal_le_ofReal_iff hκ.le).1
      ((abs_flow_weight_sub_le hΦ hw y hTI.1).trans hE2y)
  rw [hTw] at cl₁ cl₂ hweight
  have hE4 : Real.exp (-4 * T) = Real.exp (-2 * T) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hE4] at hweight
  exact ⟨T, hTI.1, hreg T ⟨hTI.1, le_rfl⟩, hTw, cl₁, cl₂, hweight⟩

/-- **Lemma 18.10 from the analytic data** (connected `M`, `n = m + 1`). -/
theorem lemma_1810_of_data (hμ : IsRiemannianVolume (m + 1) M μ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hRic : RicciGE (m + 1) M (m * (-δ))) {p : M}
    {ε τ ηc η ρ θ κ c₀ V₁ IH IB c : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hcone : ConeAlgebraBound ε τ ηc) (hη : 0 < η) (hηε : η ≤ ε / 32) (hηc : 32 * η ≤ ηc)
    (hδη : δ ≤ η) (hρ : 0 < ρ) (hρε : ρ ≤ ε / 8) (hθ : 0 < θ) (hθρ : θ ≤ ρ ^ 2)
    (hθη : θ < η / 8) (hθεη : θ ≤ ε * η) (hθc : θ ≤ ηc) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hκc : 5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ≤ ηc)
    (hc₀ : 0 < c₀) (hball : ∀ z : M, (edist p z).toReal < 1 →
      ENNReal.ofReal c₀ ≤ μ (eball z (ENNReal.ofReal (η / 2))))
    (hV : μ (eball p (ENNReal.ofReal 1)) ≤ ENNReal.ofReal V₁) (hV₁ : 0 ≤ V₁)
    (hIB : 0 ≤ IB)
    (hsel1 : 1 / (16 * ρ ^ 2) * (segConst m (-δ * 1 ^ 2) * 1 * (2 * V₁) * IH) <
      κ * c₀ / 3 * c₀)
    (hsel2 : 1 / (16 * ρ ^ 2) * IB < κ * c₀ / 3)
    {h w : M → ℝ} {Φ : ℝ → M → M} (hw : CMDiff ∞ w) (hΦ : IsGradFlow (n := m + 1) w Φ)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p ρ 2))
    (hlaph : ∀ z ∈ openAnnulus p ρ 2, rlap (𝔼 (m + 1)) h z = c) (hc : 0 ≤ c)
    (hwh : ∀ z ∈ openAnnulus p (ρ / 2) 2, w z = h z ∧
      rgrad (E := 𝔼 (m + 1)) w z = rgrad (E := 𝔼 (m + 1)) h z ∧ rlap (𝔼 (m + 1)) w z = c)
    (hdh : ∀ z ∈ annulus p ρ 1, |h z - distFn p z ^ 2| ≤ θ)
    (hHess : ∫⁻ z in openAnnulus p ρ 2, hessConeErrE (𝔼 (m + 1)) h z ∂μ ≤ ENNReal.ofReal IH)
    (hE2 : ∫⁻ z in trajRegion p ρ η,
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 4 * w z| ∂μ ≤ ENNReal.ofReal IB) :
    ∀ x ∈ annulus p ε 1, ∀ z₁ ∈ annulus p ε 1, ∀ z₂ ∈ annulus p ε 1,
      |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
      |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
          (2 * (edist z₁ p).toReal * (edist x p).toReal) -
        ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
          (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  intro x hx z₁ hz₁ z₂ hz₂ hal
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨hxε, hx1⟩ := mem_annulus_iff_distFn.1 hx
  obtain ⟨hz₁ε, hz₁1⟩ := mem_annulus_iff_distFn.1 hz₁
  obtain ⟨hz₂ε, hz₂1⟩ := mem_annulus_iff_distFn.1 hz₂
  have ex : distFn p x = (edist x p).toReal := dd_comm p x
  have ez₁ : distFn p z₁ = (edist z₁ p).toReal := dd_comm p z₁
  have ez₂ : distFn p z₂ = (edist z₂ p).toReal := dd_comm p z₂
  have hal' : |(edist z₂ p).toReal - (edist z₁ p).toReal - (edist z₁ z₂).toReal| ≤ δ := by
    rw [← ez₁, ← ez₂, sub_sub]; exact hal.le
  have hη64 : η ≤ 1 / 64 := by linarith
  by_cases hsmall : (edist z₂ p).toReal - (edist z₁ p).toReal < 4 * η
  · exact lemma_1810_small hε hcone hη hη64 hηc hδη (by rw [← ex]; exact hxε)
      (by rw [← ex]; exact hx1.le) (by rw [← ez₁]; exact hz₁ε) (by rw [← ez₁]; exact hz₁1.le)
      (by rw [← ez₂]; exact hz₂ε) (by rw [← ez₂]; exact hz₂1.le) hal' hsmall
  push Not at hsmall
  -- the shifted points `x̂`, `ẑ₂` and the balls
  set r : ℝ := η / 2 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨xh, hxh1, hxh2⟩ := exists_point_on_segment (n := m + 1) p x (s := 2 * η)
    (by positivity) (by change 2 * η ≤ distFn p x; linarith)
  obtain ⟨zh, hzh1, hzh2⟩ := exists_point_on_segment (n := m + 1) p z₂ (s := 2 * η)
    (by positivity) (by change 2 * η ≤ distFn p z₂; linarith)
  set A₁ := eball xh (ENNReal.ofReal r) with hA₁
  set A₂ := eball z₁ (ENNReal.ofReal r) with hA₂
  set A₃ := eball zh (ENNReal.ofReal r) with hA₃
  have hA₁m : MeasurableSet A₁ := isOpen_eball.measurableSet
  have hA₂m : MeasurableSet A₂ := isOpen_eball.measurableSet
  have hA₃m : MeasurableSet A₃ := isOpen_eball.measurableSet
  have hxp : distFn p x = (edist p x).toReal := rfl
  have hA₁p : ∀ q ∈ A₁, (edist p q).toReal < 1 ∧ ε / 2 ≤ (edist p q).toReal := fun q hq ↦ by
    have h1 := toReal_edist_lt_of_mem_eball hq
    have t1 := toReal_edist_triangle p xh q
    have t2 := toReal_edist_triangle p q xh
    rw [dd_comm q xh] at t2
    constructor <;> linarith
  have hA₃p : ∀ q ∈ A₃, (edist p q).toReal < 1 ∧ ε / 2 ≤ (edist p q).toReal := fun q hq ↦ by
    have h1 := toReal_edist_lt_of_mem_eball hq
    have t1 := toReal_edist_triangle p zh q
    have t2 := toReal_edist_triangle p q zh
    rw [dd_comm q zh] at t2
    have : distFn p z₂ = (edist p z₂).toReal := rfl
    constructor <;> linarith
  have hA₂p : ∀ q ∈ A₂, (edist p q).toReal < 1 - 3 * η ∧ ε / 2 ≤ (edist p q).toReal := by
    intro q hq
    have h1 := toReal_edist_lt_of_mem_eball hq
    have t1 := toReal_edist_triangle p z₁ q
    have t2 := toReal_edist_triangle p q z₁
    rw [dd_comm q z₁] at t2
    have e1 : distFn p z₁ = (edist p z₁).toReal := rfl
    have e2 : distFn p z₂ = (edist p z₂).toReal := rfl
    rw [← ez₁, ← ez₂] at hsmall
    constructor <;> linarith
  -- the region of the flow lines
  set K := trajRegion p ρ η with hKdef
  have hKc : IsClosed K := isClosed_trajRegion p ρ η
  have hKU : K ⊆ openAnnulus p (ρ / 2) 2 := fun z hz ↦
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hKA : K ⊆ annulus p ρ 1 := fun z hz ↦
    mem_annulus_iff_distFn.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hK1 : K ⊆ eball p (ENNReal.ofReal 1) := fun z hz ↦
    IntermediateCurvature.mem_eball_ofReal_iff.2 (by linarith [hz.2])
  have hlapw : ∀ z ∈ openAnnulus p (ρ / 2) 2, rlap (𝔼 (m + 1)) w z = c := fun z hz ↦
    (hwh z hz).2.2
  have hdw : ∀ z ∈ annulus p ρ 1, |w z - distFn p z ^ 2| ≤ θ := fun z hz ↦ by
    have hz' : z ∈ openAnnulus p (ρ / 2) 2 := by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hz
      exact ⟨by linarith, by linarith⟩
    rw [(hwh z hz').1]; exact hdh z hz
  -- the restricted Hessian error and the segment functional
  set U := openAnnulus p ρ 2 with hUdef
  have hUo : IsOpen U := isOpen_openAnnulus p ρ 2
  set f : M → ℝ≥0∞ := U.indicator (hessConeErrE (𝔼 (m + 1)) h) with hfdef
  have hf : LowerSemicontinuous f :=
    lowerSemicontinuous_indicator_of_continuousOn hUo (continuousOn_hessConeErrE hUo hh hlaph)
  have hKcpt : ∀ (z : M) (R : ℝ≥0∞), R ≠ ⊤ → IsCompact (closedEBall z R) := fun z _ hR ↦
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) z hR
  set F : M × M → ℝ≥0∞ := fun z ↦ segmentIntegral f z.1 z.2 with hFdef
  have hFm : Measurable F := by
    have e : F = fun z ↦ segPartInf f 0 1 z.1 z.2 :=
      funext fun z ↦ segmentIntegral_eq_segPartInf f _ _
    rw [e]
    exact (lowerSemicontinuous_segPartInf hKcpt hf le_rfl le_rfl).measurable
  set Bseg : ℝ := segConst m (-δ * 1 ^ 2) * 1 * (2 * V₁) * IH with hBseg
  have hsc := segConst_pos m (-δ * 1 ^ 2)
  have hFB : ∀ A' : Set M, MeasurableSet A' → A' ⊆ eball p (ENNReal.ofReal 1) →
      ∀ A : Set M, MeasurableSet A → A ⊆ K →
        ∫⁻ z in A' ×ˢ A, F z ∂(μ.prod μ) ≤ ENNReal.ofReal Bseg := by
    intro A' hA'm hA'p A hAm hAK
    have hseg := segment_inequality_all hμ (κ := -δ) (by linarith) hRic hf p one_pos hA'm hAm
      hA'p (hAK.trans hK1)
    have hI : ∫⁻ y in eball p (ENNReal.ofReal (2 * 1)), f y ∂μ ≤ ENNReal.ofReal IH := by
      calc ∫⁻ y in eball p (ENNReal.ofReal (2 * 1)), f y ∂μ ≤ ∫⁻ y, f y ∂μ :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ z in U, hessConeErrE (𝔼 (m + 1)) h z ∂μ := lintegral_indicator hUo.measurableSet _
        _ ≤ _ := hHess
    have hμA : μ A' + μ A ≤ ENNReal.ofReal (2 * V₁) := by
      rw [two_mul, ENNReal.ofReal_add hV₁ hV₁]
      exact add_le_add ((measure_mono hA'p).trans hV) ((measure_mono (hAK.trans hK1)).trans hV)
    refine hseg.trans ?_
    calc ENNReal.ofReal (segConst m (-δ * 1 ^ 2) * 1) * (μ A' + μ A) *
          ∫⁻ y in eball p (ENNReal.ofReal (2 * 1)), f y ∂μ
        ≤ ENNReal.ofReal (segConst m (-δ * 1 ^ 2) * 1) * ENNReal.ofReal (2 * V₁) *
            ENNReal.ofReal IH := by gcongr
      _ = ENNReal.ofReal Bseg := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- the stopped integrands and the choice of the good triple
  set T₀ : ℝ := 1 / (16 * ρ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set E := flowStaySet Φ K T₀ with hEdef
  have hEc : IsClosed E := isClosed_flowStaySet hΦ hKc T₀
  set G : M → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 4 * w z| with hGdef
  have hGm : Measurable G :=
    (ENNReal.continuous_ofReal.comp (continuous_conicalErr_of_contMDiff hw)).measurable
  set R : M → M → ℝ≥0∞ := fun q y ↦
    ∫⁻ s in Icc 0 T₀, E.indicator (fun z ↦ F (q, Φ z.2 z.1)) (y, s) with hRdef
  set RE : M → ℝ≥0∞ := fun y ↦
    ∫⁻ s in Icc 0 T₀, E.indicator (fun z ↦ G (Φ z.2 z.1)) (y, s) with hREdef
  have hΦc : Continuous fun z : M × ℝ ↦ Φ z.2 z.1 :=
    hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hRm : ∀ q, Measurable (R q) := fun q ↦
    ((hFm.comp (measurable_const.prodMk hΦc.measurable)).indicator
      hEc.measurableSet).lintegral_prod_right'
  have hUw := isOpen_openAnnulus p (ρ / 2) 2
  have hP : ∀ q, ∀ᵐ y ∂μ.restrict A₂, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T₀)),
      (y, s) ∈ E → MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q) (Φ s y) := fun q ↦
    ae_mdifferentiableAt_stay (n := m + 1) (T₀ := T₀) hμ hΦ hw hUw hc hlapw hKc hKU hA₂m q
  have hpair : ∀ A' : Set M, MeasurableSet A' → A' ⊆ eball p (ENNReal.ofReal 1) →
      ∫⁻ q in A', ∫⁻ y in A₂, R q y ∂μ ∂μ ≤ ENNReal.ofReal (T₀ * Bseg) := by
    intro A' hA'm hA'p
    rw [ENNReal.ofReal_mul hT₀0.le]
    exact lintegral_stay_pair_le hμ hΦ hw hUw hc hlapw hKc hKU hA₂m hFm
      (hFB A' hA'm hA'p)
  have hRE : ∫⁻ y in A₂, RE y ∂μ ≤ ENNReal.ofReal (T₀ * IB) := by
    rw [ENNReal.ofReal_mul hT₀0.le]
    exact (lintegral_stay_le (T₀ := T₀) hμ hΦ hw hUw hc hlapw hKc hKU hA₂m hGm).trans
      (by gcongr)
  have hxh1' : (edist p xh).toReal < 1 := by rw [hxh1]; linarith
  have hzh1' : (edist p zh).toReal < 1 := by
    rw [hzh1]; have : distFn p z₂ = (edist p z₂).toReal := rfl; linarith
  have hz₁1' : (edist p z₁).toReal < 1 := hz₁1
  obtain ⟨q₁, hq₁, q₂, hq₂, y, hy, hP₁, hP₂, hR₁y, hR₂y, hGy⟩ := exists_good_triple hA₁m hA₂m
    hA₃m hc₀ hκ (hball xh hxh1') (hball z₁ hz₁1') (hball zh hzh1') hRm hP
    (hpair A₁ hA₁m fun q hq ↦ mem_eball_one_of_lt (hA₁p q hq).1)
    (hpair A₃ hA₃m fun q hq ↦ mem_eball_one_of_lt (hA₃p q hq).1) hRE hsel1 hsel2
    (by positivity)
  obtain ⟨hy1, hyε⟩ := hA₂p y hy
  have hyz : (edist z₁ y).toReal < r := toReal_edist_lt_of_mem_eball hy
  have hq₁x : (edist xh q₁).toReal < r := toReal_edist_lt_of_mem_eball hq₁
  have hq₂z : (edist zh q₂).toReal < r := toReal_edist_lt_of_mem_eball hq₂
  have tl1 := toReal_edist_triangle p zh q₂
  have tl2 := toReal_edist_triangle p q₂ zh
  rw [dd_comm q₂ zh] at tl2
  rw [hzh1] at tl1 tl2
  have hxq₁ : (edist x q₁).toReal ≤ 5 * η / 2 := by
    have := toReal_edist_triangle x xh q₁
    rw [dd_comm x xh, hxh2] at this; linarith
  have hz₂q₂ : (edist z₂ q₂).toReal ≤ 5 * η / 2 := by
    have := toReal_edist_triangle z₂ zh q₂
    rw [dd_comm z₂ zh, hzh2] at this; linarith
  have hq₁A := hA₁p q₁ hq₁
  have hq₂A := hA₃p q₂ hq₂
  have hGood : ∀ T ∈ Icc 0 T₀, (∀ s ∈ Icc 0 T, Φ s y ∈ K) →
      ∫⁻ s in Icc 0 T, G (Φ s y) ≤ ENNReal.ofReal κ ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q₁) (Φ s y)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q₂) (Φ s y)) ∧
      ∫⁻ s in Icc 0 T, F (q₁, Φ s y) ≤ ENNReal.ofReal κ ∧
      ∫⁻ s in Icc 0 T, F (q₂, Φ s y) ≤ ENNReal.ofReal κ := by
    intro T hTI hreg
    have hdiff : ∀ q, (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T₀)),
        (y, s) ∈ E → MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q) (Φ s y)) →
        ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) (distFn q) (Φ s y) := by
      intro q hq
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hTI.2) hq,
        ae_restrict_mem measurableSet_Icc] with s hs hsI
      exact hs (mem_flowStaySet_of_le hreg hsI)
    exact ⟨(lintegral_le_stay hTI.2 hreg G).trans hGy, hdiff q₁ hP₁, hdiff q₂ hP₂,
      (lintegral_le_stay hTI.2 hreg (fun z ↦ F (q₁, z))).trans hR₁y,
      (lintegral_le_stay hTI.2 hreg (fun z ↦ F (q₂, z))).trans hR₂y⟩
  have hsm' : 4 * η ≤ (edist p z₂).toReal - (edist p z₁).toReal := by
    rw [dd_comm p z₂, dd_comm p z₁]; exact hsmall
  have hlam1 : (edist p z₂).toReal - 5 * η / 2 ≤ (edist p q₂).toReal := by linarith
  have hlam2 : (edist p q₂).toReal ≤ (edist p z₂).toReal - 3 * η / 2 := by linarith
  obtain ⟨T, hT0, huK, hTw, cl₁, cl₂, hweight⟩ := lemma_1810_flow hw hΦ hη hηε hρ hρε hθ
    hθρ hθη hθεη hκ hκ1 hh (fun z hz ↦ ⟨(hwh z hz).1, (hwh z hz).2.1⟩) hdh hz₁ε hsm'
    hz₂1 hlam1 hlam2 hq₁A hq₂A hy1 hyε hyz hGood
  have hu1 : (edist p (Φ T y)).toReal ≤ 1 := by
    have := huK.2; change (edist p (Φ T y)).toReal ≤ 1 - η / 2 at this; linarith
  have hqann : ∀ q : M, (edist p q).toReal < 1 ∧ ε / 2 ≤ (edist p q).toReal →
      q ∈ annulus p ρ 1 := fun q hq ↦
    mem_annulus_iff_distFn.2 ⟨by change ρ ≤ (edist p q).toReal; linarith, hq.1⟩
  have hyA : y ∈ annulus p ρ 1 := hqann y ⟨by linarith, hyε⟩
  have hηS : 5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ≤ ηc := hκc
  have hκc' : κ ≤ ηc := by
    have := Real.sqrt_nonneg θ; have := Real.sqrt_nonneg κ; linarith
  exact lemma_1810_apply hcone hη hηc hδη hxε hx1 hz₁ε hz₁1 hz₂ε hz₂1 hal' hxq₁ hz₂q₂ hyz
    hq₁A.1 hq₂A.1 (by linarith) hu1 (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
    ((hdh q₁ (hqann q₁ hq₁A)).trans hθc) ((hdh q₂ (hqann q₂ hq₂A)).trans hθc)
    ((hdw y hyA).trans hθc) (hweight.trans hκc') (cl₂.trans hηS) (cl₁.trans hηS)

end RicciGeometry
