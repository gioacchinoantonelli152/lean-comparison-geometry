module

public import RicciGeometry.Comparison.LimitVolumeBoundsUpper
public import RicciGeometry.Comparison.Corollary1621Comap
public import RicciGeometry.Comparison.Corollary1621Content
public import RicciGeometry.Reifenberg.LimitChart
public import RicciGeometry.Measure.IsodiametricTransfer

/-!
# `ν_X ≤ Hⁿ` on the regular set

Let `μ` on a realization space `Z` of the convergence (Definition 9.6) satisfy the open-set
inequality of a vague limit of the push-forwards of `Hⁿ` on the pointed components along a
subsequence. Then `ν_X := μ.comap Ψ` satisfies `ν_X(A) ≤ Hⁿ(A)` for every set `A` of points with a
Euclidean tangent cone (`comap_le_hausdorffMeasureNotes_of_regular`).

Proof (isodiametric transfer): fix `η`, take `δ` from `exists_measure_le_isodiametric_of_flat`;
`ν_X(B_r(z)) ≤ (1 + δ) ω_n rⁿ` for small `r` (`limit_ball_upper_small`); split `A` into the
increasing pieces `A_k` on which the limit is `δ/3`-flat at all centres and scales below `1/(k+1)`
(`flat_limit_nbhd_of_euclidean_tangent_cone`); a set `E ⊆ A_k` of small diameter `d₀` has
`ν_X(E) ≤ (1 + η) ω_n (d₀/2)ⁿ` (`d ↓ d₀`), hence `ν_X(A_k) ≤ (1 + η) Hⁿ(A_k)`
(`measure_le_ofReal_mul_hausdorffMeasureNotes_of_small`); continuity from below for arbitrary sets
(`Monotone.measure_iUnion`) and `η → 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i} [∀ i, MeasurableSpace (PointedComponent n (p i))]
  [∀ i, BorelSpace (PointedComponent n (p i))]
  {X : Type v} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
  {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- Upper ball bound for `ν_X = μ.comap Ψ` (from `limit_ball_upper_small`). -/
theorem comap_ball_upper_small (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z}
    (hopen : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : X, ∀ r ∈ Ioc 0 r₀,
      μ.comap Ψ (ball z r) ≤ ENNReal.ofReal ((1 + η) * unitBallVolume n * r ^ n) := by
  obtain ⟨r₀, hr₀, h⟩ := limit_ball_upper_small hn hRic hΨi hclause hms hopen hη
  exact ⟨r₀, hr₀, fun z r hr ↦ (comap_ball_le_of_isometry hΨ μ z r).trans (h z r hr)⟩

/-- The `η`-version: `ν_X(A) ≤ (1 + η) Hⁿ(A)` on the regular set. -/
theorem comap_le_one_add_mul_hausdorffMeasureNotes (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z}
    (hopen : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    {A : Set X} (hA : A ⊆ {x' : X | IsTangentCone X x' (𝔼 n) 0}) {η : ℝ} (hη : 0 < η) :
    μ.comap Ψ A ≤ ENNReal.ofReal (1 + η) * (hausdorffMeasureNotes (n : ℝ) : Measure X) A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ, hδ, hiso⟩ := exists_measure_le_isodiametric_of_flat.{v} n hn hη
  obtain ⟨r₀, hr₀, hball⟩ := comap_ball_upper_small hn hRic hΨi hΨ hclause hms hopen hδ
  set ε : ℝ := δ / 6 with hεdef
  have hε : 0 < ε := by positivity
  set B : ℕ → Set X := fun k ↦ {y ∈ A | ∀ (z : X) (t : ℝ) (ht : 0 < t),
    dist y z + t < 1 / ((k : ℝ) + 1) →
      pghEDist (EBall z t) (EBall (0 : 𝔼 n) t) (EBall.center z ht) (EBall.center 0 ht) <
        ENNReal.ofReal (2 * ε * t)} with hB
  have hBmem : ∀ k y, y ∈ B k ↔ y ∈ A ∧ ∀ (z : X) (t : ℝ) (ht : 0 < t),
      dist y z + t < 1 / ((k : ℝ) + 1) →
        pghEDist (EBall z t) (EBall (0 : 𝔼 n) t) (EBall.center z ht) (EBall.center 0 ht) <
          ENNReal.ofReal (2 * ε * t) := fun _ _ ↦ Iff.rfl
  have hmono : Monotone B := fun k k' hkk' y hy ↦ (hBmem k' y).2
    ⟨((hBmem k y).1 hy).1, fun z t ht hzt ↦ ((hBmem k y).1 hy).2 z t ht
      (lt_of_lt_of_le hzt (Nat.one_div_le_one_div hkk'))⟩
  have hcover : A ⊆ ⋃ k, B k := by
    intro y hy
    obtain ⟨ρ, hρ, hflat⟩ := flat_limit_nbhd_of_euclidean_tangent_cone hn hRic p hconv y (hA hy)
      (IsometryEquiv.refl (𝔼 n)) hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ρ / 2)
    exact mem_iUnion.2 ⟨k, (hBmem k y).2 ⟨hy, fun z t ht hzt ↦ hflat z t ht (hzt.trans hk)⟩⟩
  have hpiece : ∀ k, μ.comap Ψ (B k) ≤
      ENNReal.ofReal (1 + η) * (hausdorffMeasureNotes (n : ℝ) : Measure X) (B k) := by
    intro k
    set r₁ : ℝ := min (r₀ / 3) (1 / (3 * ((k : ℝ) + 1))) with hr₁
    have hr₁0 : 0 < r₁ := lt_min (by positivity) (by positivity)
    refine measure_le_ofReal_mul_hausdorffMeasureNotes_of_small (μ.comap Ψ) hn0 (by linarith)
      hr₁0 fun E hE hEd ↦ ?_
    rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    have hfin : ediam E ≠ ⊤ := ne_top_of_lt hEd
    set d₀ : ℝ := (ediam E).toReal with hd₀def
    have hd₀ : 0 ≤ d₀ := ENNReal.toReal_nonneg
    have hdE : ediam E = ENNReal.ofReal d₀ := (ENNReal.ofReal_toReal hfin).symm
    have hd₀r : d₀ < r₁ := by
      rw [hdE] at hEd
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd₀).1 hEd
    have hbd : ∀ d : ℝ, d₀ < d → d < r₁ →
        μ.comap Ψ E ≤ ENNReal.ofReal ((1 + η) * unitBallVolume n * (d / 2) ^ n) := by
      intro d hd1 hd2
      have hd : 0 < d := lt_of_le_of_lt hd₀ hd1
      have h3r₀ : 3 * d ≤ r₀ := by linarith [min_le_left (r₀ / 3) (1 / (3 * ((k : ℝ) + 1)))]
      have h3k : 3 * d < 1 / ((k : ℝ) + 1) := by
        have := hd2.trans_le (min_le_right (r₀ / 3) (1 / (3 * ((k : ℝ) + 1))))
        have e3 : 1 / (3 * ((k : ℝ) + 1)) * 3 = 1 / ((k : ℝ) + 1) := by field_simp
        linarith
      refine hiso (μ.comap Ψ) e d hd ?_ ?_ E ?_ ?_
      · intro z _ r hr
        exact hball z r ⟨hr.1, hr.2.trans h3r₀⟩
      · have h := ((hBmem k e).1 (hE he)).2 e (3 * d) (by positivity) (by rw [dist_self, zero_add]; exact h3k)
        have h2 : 2 * ε * (3 * d) = δ * d := by rw [hεdef]; ring
        rw [h2] at h
        exact h
      · intro w hw
        rw [mem_closedBall]
        have h := edist_le_ediam_of_mem hw he
        rw [hdE, edist_dist] at h
        exact ((ENNReal.ofReal_le_ofReal_iff hd₀).1 h).trans hd1.le
      · rw [hdE]
        exact ENNReal.ofReal_le_ofReal hd1.le
    have hcont : Tendsto (fun d : ℝ ↦ ENNReal.ofReal ((1 + η) * unitBallVolume n * (d / 2) ^ n))
        (𝓝[>] d₀) (𝓝 (ENNReal.ofReal ((1 + η) * unitBallVolume n * (d₀ / 2) ^ n))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto d₀)
    have hev : ∀ᶠ d in 𝓝[>] d₀,
        μ.comap Ψ E ≤ ENNReal.ofReal ((1 + η) * unitBallVolume n * (d / 2) ^ n) := by
      filter_upwards [Ioo_mem_nhdsGT hd₀r] with d hd
      exact hbd d hd.1 hd.2
    refine (ge_of_tendsto hcont hev).trans (le_of_eq ?_)
    rw [hdE, ENNReal.ofReal_rpow_of_nonneg hd₀ hn0.le, ← ENNReal.ofReal_mul
      (mul_nonneg (by linarith) (hausdorffNormalization_pos hn0.le).le)]
    congr 1
    unfold hausdorffNormalization
    rw [div_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  calc μ.comap Ψ A ≤ μ.comap Ψ (⋃ k, B k) := measure_mono hcover
    _ = ⨆ k, μ.comap Ψ (B k) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (1 + η) * (hausdorffMeasureNotes (n : ℝ) : Measure X) A :=
        iSup_le fun k ↦ (hpiece k).trans (mul_le_mul' le_rfl (measure_mono fun y hy ↦ ((hBmem k y).1 hy).1))

/-- **Design step 4.** `ν_X := μ.comap Ψ ≤ Hⁿ` on the set of points with a Euclidean tangent cone,
for every `μ` with the open-set inequality of a vague limit. -/
theorem comap_le_hausdorffMeasureNotes_of_regular (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z}
    (hopen : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    {A : Set X} (hA : A ⊆ {x' : X | IsTangentCone X x' (𝔼 n) 0}) :
    μ.comap Ψ A ≤ (hausdorffMeasureNotes (n : ℝ) : Measure X) A := by
  set H := (hausdorffMeasureNotes (n : ℝ) : Measure X) A
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η) * H) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (1 + 0) * H)) :=
    ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds
      ((ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0))
      (Or.inl (by simp))
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦
    comap_le_one_add_mul_hausdorffMeasureNotes hn hRic hconv hΨi hΨ hclause hms hopen hA hη)
  simpa using h

end Main

end RicciGeometry
