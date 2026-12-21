module

public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.Cone.BlowupApprox
public import RicciGeometry.Comparison.LimitMeasureBG
public import RicciGeometry.Comparison.LimitConstantDensityPinchingLinks

/-!
# Tangent cones at good points are metric cones

`IsGoodPoint.isConeLimitData_rescaled`: for `ν = μ.comap Ψ` the limit measure of the pointed
components of a noncollapsed Ricci limit, a good point `x'` and a tangent cone `(C, o)` at `x'`,
every rescaled unit ball `(C, R⁻¹ d, z)` satisfies `IsConeLimitData`. The Bishop–Gromov pinching at
`8 s_j, 16 s_j` is *not* obtained by compactness but from the constant density at good points,
through the links with the manifold volumes at points `q_j` of `M_{ms (k j)}` approximating the
blow-up centre `z` (`exists_blowup_approx`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter TopologicalSpace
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
  {Z : Type w} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **E1b.** At a good point `x'` of the limit measure `ν = μ.comap Ψ`, every rescaled unit ball of
every tangent cone satisfies `IsConeLimitData`. (`IsGeodesicSpace X` of the planning notes is not
needed.) -/
theorem IsGoodPoint.isConeLimitData_rescaled (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ)
    {x' : X} (hx' : IsGoodPoint n (μ.comap Ψ) x')
    {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsGeodesicSpace C)
    (hT : IsTangentCone X x' C o) (z : C) {R : ℝ} (hR : 0 < R) :
    IsConeLimitData (toRescaled R z) := by
  obtain ⟨r, hr, hr0, φ, hφ, hconv⟩ := hT
  have hBG := (isBGMeasure_limit hn hRic hv0 hv hΨi hΨ hclause hms hconc hL).2.1
  have hε : ∀ j, 0 < r (φ j) ^ (n + 2) := fun j ↦ pow_pos (hr _) _
  have hrφ : Tendsto (fun j ↦ r (φ j)) atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
  have hrφ' : Tendsto (fun j ↦ r (φ j)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hrφ, Eventually.of_forall fun j ↦ hr _⟩
  -- the A6 links at the radii `8 s_j`, `16 s_j`
  let Q : ℕ → X → ∀ k : ℕ, PointedComponent n (p (ms k)) → Prop := fun j y k b ↦
    ∀ a : ℝ, (a = 8 ∨ a = 16) →
      ((μ.comap Ψ) (ball y (a * (R * r (φ j)) - 2 * r (φ j) ^ (n + 2)))).toReal -
          r (φ j) ^ (n + 2) ≤
        (notesVolume n (M (ms k)) (eball (pcVal b) (ENNReal.ofReal (a * (R * r (φ j)))))).toReal ∧
      (notesVolume n (M (ms k)) (eball (pcVal b) (ENNReal.ofReal (a * (R * r (φ j)))))).toReal ≤
        ((μ.comap Ψ) (closedBall y (a * (R * r (φ j)) + 2 * r (φ j) ^ (n + 2)))).toReal +
          r (φ j) ^ (n + 2)
  have hQ : ∀ (j : ℕ) (y : X), ∀ᶠ k in atTop, ∀ b : PointedComponent n (p (ms k)),
      dist (Ψi (ms k) b) (Ψ y) ≤ r (φ j) ^ (n + 2) → Q j y k b := by
    intro j y
    have h8 := limit_links_hausdorffNotes hn hRic hΨi hΨ hclause hms hconc hL y
      (8 * (R * r (φ j))) (hε j)
    have h16 := limit_links_hausdorffNotes hn hRic hΨi hΨ hclause hms hconc hL y
      (16 * (R * r (φ j))) (hε j)
    filter_upwards [h8, h16] with k hk8 hk16 b hb a ha
    rcases ha with rfl | rfl
    · exact hk8 b hb
    · exact hk16 b hb
  obtain ⟨k, z', q, hk, hz', hq, hconvq⟩ :=
    exists_blowup_approx hΨi hΨ hclause hms hC hr hconv z hR hε Q hQ
  -- pinching
  have hP : ∀ a : ℝ, (a = 8 ∨ a = 16) →
      Tendsto (fun j ↦ bgRatio n (notesVolume n (M (ms (k j)))) (pcVal (q j))
        (a * (R * r (φ j)))) atTop (𝓝 (limitDensity n (μ.comap Ψ) x').toReal) := by
    intro a ha
    have ha0 : 0 < a := by rcases ha with rfl | rfl <;> norm_num
    have e : ∀ j, a * R * r (φ j) = a * (R * r (φ j)) := fun j ↦ mul_assoc _ _ _
    have hε1 : Tendsto (fun j ↦ r (φ j) ^ (n + 2) / r (φ j)) atTop (𝓝 0) := by
      have := hrφ.pow (n + 1)
      rw [zero_pow (Nat.succ_ne_zero n)] at this
      refine this.congr fun j ↦ ?_
      rw [pow_succ _ (n + 1)]
      exact (mul_div_cancel_right₀ _ (hr _).ne').symm
    have hεn : Tendsto (fun j ↦ r (φ j) ^ (n + 2) / r (φ j) ^ n) atTop (𝓝 0) := by
      have := hrφ.pow 2
      rw [zero_pow two_ne_zero] at this
      refine this.congr fun j ↦ ?_
      rw [pow_add]
      exact (mul_div_cancel_left₀ _ (pow_pos (hr _) n).ne').symm
    have := tendsto_ballVolume_div_of_links hBG hn hx' hrφ' (D := dist o z + 1) (z := z') hz'
      (ε := fun j ↦ r (φ j) ^ (n + 2)) (Eventually.of_forall hε) hε1 hεn (a := a * R)
      (mul_pos ha0 hR) (V := fun j ↦ ballVolume (notesVolume n (M (ms (k j)))) (pcVal (q j))
        (a * (R * r (φ j))))
      (Eventually.of_forall fun j ↦ by
        simp only [e]; exact ((hq j).2 a ha).1)
      (Eventually.of_forall fun j ↦ by
        simp only [e]; exact ((hq j).2 a ha).2)
    simp only [e] at this
    exact this
  have hpinch : Tendsto (fun j ↦ bgRatio n (notesVolume n (M (ms (k j)))) (pcVal (q j))
        (8 * (R * r (φ j))) - bgRatio n (notesVolume n (M (ms (k j)))) (pcVal (q j))
        (16 * (R * r (φ j)))) atTop (𝓝 0) := by
    have := (hP 8 (Or.inl rfl)).sub (hP 16 (Or.inr rfl))
    rwa [sub_self] at this
  -- noncollapsing at the moving base points
  have hRic' : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1)) := fun i ↦ ricciGE_normalize hn (hRic i)
  set D : ℝ := dist x x' + 2 with hD
  have hD1 : 1 ≤ D := by linarith [dist_nonneg (x := x) (y := x')]
  have hν : 0 < volModel n 0 1 * v / volModel n (-1) D := by
    have := volModel_pos hn (le_refl (0 : ℝ)) one_pos
    have := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) (by linarith : (0 : ℝ) < D)
    positivity
  have hs : ∀ j, 0 < R * r (φ j) := fun j ↦ mul_pos hR (hr _)
  have hs0 : Tendsto (fun j ↦ R * r (φ j)) atTop (𝓝 0) := by simpa using hrφ.const_mul R
  obtain ⟨i₀, hi₀⟩ := hclause (1 / 4) (by norm_num) 1 one_pos
  have hεt : Tendsto (fun j ↦ r (φ j) ^ (n + 2)) atTop (𝓝 0) := by
    simpa using hrφ.pow (n + 2)
  have hDt : Tendsto (fun j ↦ (dist o z + 1) * r (φ j)) atTop (𝓝 0) := by
    simpa using hrφ.const_mul (dist o z + 1)
  have hnc : ∀ᶠ j in atTop, volModel n 0 1 * v / volModel n (-1) D ≤
      ballVolume (notesVolume n (M (ms (k j)))) (pcVal (q j)) (R * r (φ j)) /
        (R * r (φ j)) ^ n := by
    filter_upwards [(hms.tendsto_atTop.comp hk).eventually_ge_atTop i₀,
      hεt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hDt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)), hz',
      hs0.eventually (ge_mem_nhds one_pos)] with j hj1 hj2 hj3 hj4 hj5
    have hb := (hi₀ (ms (k j)) hj1).1
    have h1 := (hq j).1
    have h2 : dist (Ψ x') (Ψ (z' j)) = dist x' (z' j) := hΨ.dist_eq _ _
    have h3 : dist (Ψ x') (Ψ x) = dist x' x := hΨ.dist_eq _ _
    have h4 : dist (q j) (PointedComponent.base n (p (ms (k j)))) =
        dist (Ψi (ms (k j)) (q j)) (Ψi (ms (k j)) (PointedComponent.base n (p (ms (k j))))) :=
      ((hΨi _).dist_eq _ _).symm
    have t1 := dist_triangle (Ψi (ms (k j)) (q j)) (Ψ (z' j))
      (Ψi (ms (k j)) (PointedComponent.base n (p (ms (k j)))))
    have t2 := dist_triangle (Ψ (z' j)) (Ψ x')
      (Ψi (ms (k j)) (PointedComponent.base n (p (ms (k j)))))
    have t3 := dist_triangle (Ψ x') (Ψ x)
      (Ψi (ms (k j)) (PointedComponent.base n (p (ms (k j)))))
    rw [dist_comm (Ψ (z' j)) (Ψ x')] at t2
    rw [dist_comm (Ψi _ _) (Ψ x)] at hb
    have hd : dist (q j) (PointedComponent.base n (p (ms (k j)))) + 1 ≤ D := by
      rw [hD, dist_comm x x']
      linarith [dist_comm (Ψ (z' j)) (Ψ x'), dist_comm (Ψ x) (Ψi (ms (k j))
        (PointedComponent.base n (p (ms (k j)))))]
    have hfin : edist (pcVal (q j)) (p (ms (k j))) ≠ ⊤ :=
      edist_pc_ne_top (q j) (PointedComponent.base n (p (ms (k j))))
    rw [dist_pc, pcVal_base] at hd
    exact noncollapsed_of_bg hn (hRic' _) notesVolume_isRiemannianVolume (hv _) hfin hd (hs j)
      (by linarith [one_pos.le.trans hD1])
  have hYg : IsGeodesicSpace (Rescaled R C) := isGeodesicSpace_rescaled hC
  exact isConeLimitData_of_pointedGHCloseConverges hYg hconvq
    (h1810_rescaled (M := fun j ↦ M (ms (k j))) (μ := fun j ↦ notesVolume n (M (ms (k j))))
      (p := fun j ↦ p (ms (k j))) (q := q) (s := fun j ↦ R * r (φ j)) hn hν
      (fun _ ↦ notesVolume_isRiemannianVolume) (fun j ↦ hRic' _) hs hs0 hnc hpinch)
    (h37_rescaled (M := fun j ↦ M (ms (k j))) (μ := fun j ↦ notesVolume n (M (ms (k j))))
      (p := fun j ↦ p (ms (k j))) (q := q) (s := fun j ↦ R * r (φ j)) hn hν
      (fun _ ↦ notesVolume_isRiemannianVolume) (fun j ↦ hRic' _) hs hs0 hnc hpinch)

end Main

end RicciGeometry
