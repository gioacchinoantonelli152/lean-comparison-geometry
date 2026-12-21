module

public import IntermediateCurvature.Splitting.Frame
public import IntermediateCurvature.Metric.ProductApprox

/-!
# Split frames from a GH approximation to `ℝᵏ` (split-and-prop44 §4.6, E1)

**`exists_splitFrame_of_ghClose_euclid`**: if `f : B̄_T(p) → B̄_T(0) ⊂ ℝᵏ` is a pointed
`δ`-closeness map (`GHClose f p 0 T δ`) and `320 r + 112 δ ≤ T`, then `p` carries a split frame
`IsSplitFrame k (eucFrameErr r T δ) (T/(4r)) r p …` whose half differences are within
`eucFrameErr r T δ · r` of the normalised coordinates `f_a(y) - f_a(p)` on `B̄_{40r}(p)`.

Proof: `GHClose.exists_isPointedApprox` (`ℝᵏ` is geodesic, `isGeodesicSpace_normedSpace`) gives a
pointed `7δ`-approximation `g` with `|g - f| ≤ 2δ`; composed with `v ↦ (v, ())` it is a pointed
approximation into `ℝᵏ × Unit` (`isPointedApprox_toLp_unit`), to which the far-pair lemma
`exists_far_pair_of_isPointedApprox` applies (`Lam = T/4`, `ρ = 40r`) for the coordinate directions
`e_a` and the diagonal directions `(e_a + e_b)/√2`; the polarization relation is `abs_polar_le`.

Deviation from the plan (§4.6 E1): the hypotheses `320 r ≤ T`, `16 δ ≤ T` are replaced by the
single `320 r + 112 δ ≤ T`, and `eucFrameErr r T δ = 3 (2 ((40r + 7δ)²/(T/4) + 14δ) + 24δ)/r`
(the `7δ` comes from the GHClose ⇒ pointed-approximation conversion).
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A real normed space is a geodesic space (straight segments). -/
theorem isGeodesicSpace_normedSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsGeodesicSpace V := by
  intro x y
  by_cases h : dist x y = 0
  · refine ⟨fun _ ↦ x, rfl, (dist_eq_zero.1 h), fun s hs t ht ↦ ?_⟩
    rw [h] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]
  · refine ⟨fun t ↦ AffineMap.lineMap x y (t / dist x y), by simp, by simp [div_self h],
      fun s _ t _ ↦ ?_⟩
    rw [dist_lineMap_lineMap, Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg dist_nonneg,
      div_mul_cancel₀ _ h]

/-- `dist (v, ()) y = dist v y.1` in `ℝᵏ × Unit` (`ℓ²`). -/
theorem dist_toLp_unit {V : Type*} [PseudoMetricSpace V] (v : V) (y : WithLp 2 (V × Unit)) :
    dist (WithLp.toLp 2 (v, ())) y = dist v y.fst := by
  rw [dist_withLp_two]
  simp [Real.sqrt_sq dist_nonneg]

/-- A pointed approximation into `V` is one into `V × Unit`. -/
theorem isPointedApprox_toLp_unit {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    {g : X → V} {a : X} {v₀ : V} {T ε : ℝ} (hg : IsPointedApprox g a v₀ T ε) :
    IsPointedApprox (fun x ↦ WithLp.toLp 2 (g x, ())) a (WithLp.toLp 2 (v₀, ())) T ε where
  mapsTo x hx := by
    rw [mem_closedBall, dist_comm, dist_toLp_unit, WithLp.toLp_fst, dist_comm]
    exact hg.mapsTo hx
  map_base := by rw [hg.map_base]
  distortion x hx x' hx' := by
    rw [dist_toLp_unit, WithLp.toLp_fst]
    exact hg.distortion x hx x' hx'
  dense y hy := by
    rw [mem_closedBall, dist_comm, dist_toLp_unit, dist_comm] at hy
    obtain ⟨x, hx, hxy⟩ := hg.dense y.fst hy
    exact ⟨x, hx, by rw [dist_toLp_unit]; exact hxy⟩

/-- The error of the euclidean split frame. -/
def eucFrameErr (r T δ : ℝ) : ℝ := 3 * (2 * ((40 * r + 7 * δ) ^ 2 / (T / 4) + 14 * δ) + 24 * δ) / r

theorem eucFrameErr_nonneg {r T δ : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    0 ≤ eucFrameErr r T δ := by
  unfold eucFrameErr; positivity

/-- A coordinate of a euclidean vector is bounded by its norm. -/
theorem abs_apply_le_norm {k : ℕ} (w : 𝔼 k) (a : Fin k) : |w a| ≤ ‖w‖ := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single a (1 : ℝ)) w
  simpa [EuclideanSpace.inner_single_left] using h

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

/-- **E1**: a split frame from a GH approximation to `ℝᵏ`. -/
theorem exists_splitFrame_of_ghClose_euclid {k : ℕ} {p : M} {T δ r : ℝ} (hr : 0 < r)
    (hrT : 320 * r + 112 * δ ≤ T) (hδ : 0 ≤ δ)
    {f : MetricOf M → 𝔼 k} (hf : GHClose f (toMetricOf p) 0 T δ) :
    ∃ (q₁ q₂ : Fin k → M) (p₁ p₂ : Fin k → Fin k → M),
      IsSplitFrame k (eucFrameErr r T δ) (T / (4 * r)) r p q₁ q₂ p₁ p₂ ∧
      ∀ a, ∀ y ∈ closedEBall p (ENNReal.ofReal (40 * r)),
        |halfDiffFn (q₁ a) (q₂ a) p y - (f (toMetricOf y) a - f (toMetricOf p) a)| ≤
          eucFrameErr r T δ * r := by
  have hT : 0 < T := by linarith
  obtain ⟨g, hg, hgf⟩ := hf.exists_isPointedApprox isGeodesicSpace_normedSpace hT.le le_rfl
  have hG := isPointedApprox_toLp_unit hg
  set Lam := T / 4 with hLam
  set E := (40 * r + 7 * δ) ^ 2 / Lam + 2 * (7 * δ) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hΨ : eucFrameErr r T δ * r = 3 * (2 * E + 24 * δ) := by
    rw [eucFrameErr, div_mul_cancel₀ _ hr.ne', hE, hLam]; ring
  -- far pairs for every unit direction
  have hP' : ∀ v : 𝔼 k, ∃ q₁ q₂ : M, ‖v‖ = 1 →
      (Lam / 2 ≤ (edist p q₁).toReal ∧ Lam / 2 ≤ (edist p q₂).toReal ∧
      ∀ y ∈ closedEBall p (ENNReal.ofReal (40 * r)),
        |excessFn q₁ q₂ y| ≤ 2 * E + 21 * δ ∧ |halfDiffFn q₁ q₂ p y - ⟪v, g (toMetricOf y)⟫| ≤
          2 * E) := fun v ↦ by
    by_cases hv : ‖v‖ = 1
    · obtain ⟨q₁, q₂, hq₁, hq₂, hq₁₂, hy⟩ := exists_far_pair_of_isPointedApprox (ρ := 40 * r) hG
        (by positivity : 0 < Lam) (by linarith) (by linarith) (by linarith) (by linarith) hv
      refine ⟨ofMetricOf q₁, ofMetricOf q₂, fun _ ↦ ⟨hq₁, hq₂, fun y hy40 ↦ ?_⟩⟩
      have hyb : toMetricOf y ∈ closedBall (toMetricOf p) (40 * r) :=
        (mem_closedEBall_iff_toMetricOf (by positivity)).1 hy40
      have hxb : toMetricOf p ∈ closedBall (toMetricOf p) (40 * r) :=
        mem_closedBall_self (by positivity)
      obtain ⟨h1y, h2y⟩ := hy _ hyb
      obtain ⟨h1x, h2x⟩ := hy _ hxb
      have hPx : g (toMetricOf p) = 0 := hg.map_base
      simp only [WithLp.toLp_fst] at h1y h2y h1x h2x
      rw [hPx, inner_zero_right, sub_zero] at h1x
      rw [hPx, inner_zero_right, add_zero] at h2x
      have hd : (40 * r + 7 * δ) ^ 2 / Lam + 2 * (7 * δ) = E := rfl
      rw [hd] at h1y h2y h1x h2x
      constructor
      · unfold excessFn
        change |dist q₁ (toMetricOf y) + dist q₂ (toMetricOf y) - dist q₁ q₂| ≤ _
        rw [abs_le] at h1y h2y hq₁₂ ⊢
        constructor <;> linarith
      · unfold halfDiffFn
        change |(dist q₂ (toMetricOf y) - dist q₁ (toMetricOf y)) / 2 -
          (dist q₂ (toMetricOf p) - dist q₁ (toMetricOf p)) / 2 - ⟪v, g (toMetricOf y)⟫| ≤ _
        rw [abs_le] at h1y h2y h1x h2x ⊢
        constructor <;> linarith
    · exact ⟨p, p, fun h ↦ absurd h hv⟩
  choose Q₁ Q₂ hQ using hP'
  set e : Fin k → 𝔼 k := fun a ↦ EuclideanSpace.single a 1 with he
  set d : Fin k → Fin k → 𝔼 k := fun a b ↦ (√2)⁻¹ • (e a + e b) with hd
  have he1 : ∀ a, ‖e a‖ = 1 := fun a ↦ by simp [he]
  have hd1 : ∀ a b, a < b → ‖d a b‖ = 1 := fun a b hab ↦ norm_diag_single hab.ne
  have hcoord : ∀ a y, ⟪e a, g y⟫ = g y a := fun a y ↦ by
    simp [he, EuclideanSpace.inner_single_left]
  have hdiag : ∀ a b y, ⟪d a b, g y⟫ = (g y a + g y b) / √2 := fun a b y ↦ by
    rw [hd, real_inner_smul_left, inner_add_left, hcoord, hcoord]
    ring
  have hfar : T / (4 * r) * r / 2 = Lam / 2 := by
    rw [hLam]; field_simp
  refine ⟨fun a ↦ Q₁ (e a), fun a ↦ Q₂ (e a), fun a b ↦ Q₁ (d a b), fun a b ↦ Q₂ (d a b),
    ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a y hy ↦ ?_, fun a b hab y hy ↦ ?_,
      fun a b hab y hy ↦ ?_⟩, fun a y hy ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := hQ (e a) (he1 a)
    rw [hfar]; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hQ (d a b) (hd1 a b hab)
    rw [hfar]; exact ⟨h1, h2⟩
  · have h := ((hQ (e a) (he1 a)).2.2 y hy).1
    have := le_abs_self (excessFn (Q₁ (e a)) (Q₂ (e a)) y)
    rw [hΨ]; linarith
  · have h := ((hQ (d a b) (hd1 a b hab)).2.2 y hy).1
    have := le_abs_self (excessFn (Q₁ (d a b)) (Q₂ (d a b)) y)
    rw [hΨ]; linarith
  · have hA := ((hQ (e a) (he1 a)).2.2 y hy).2
    have hB := ((hQ (e b) (he1 b)).2.2 y hy).2
    have hC := ((hQ (d a b) (hd1 a b hab)).2.2 y hy).2
    rw [hcoord] at hA hB
    rw [hdiag] at hC
    have := abs_polar_le hA hB hC
    rw [hΨ]; linarith
  · have hA := ((hQ (e a) (he1 a)).2.2 y hy).2
    rw [hcoord] at hA
    have hyT : toMetricOf y ∈ closedBall (toMetricOf p) T :=
      closedBall_subset_closedBall (by linarith)
        ((mem_closedEBall_iff_toMetricOf (by positivity)).1 hy)
    have h1 : |g (toMetricOf y) a - f (toMetricOf y) a| ≤ 2 * δ := by
      have := abs_apply_le_norm (g (toMetricOf y) - f (toMetricOf y)) a
      rw [← dist_eq_norm] at this
      simpa using this.trans (hgf _ hyT)
    have h2 : |f (toMetricOf p) a| ≤ δ := by
      have := abs_apply_le_norm (f (toMetricOf p)) a
      rw [← dist_zero_right] at this
      exact this.trans hf.dist_base
    rw [hΨ]
    have := abs_sub_le (halfDiffFn (Q₁ (e a)) (Q₂ (e a)) p y) (g (toMetricOf y) a)
      (f (toMetricOf y) a - f (toMetricOf p) a)
    have h3 : |g (toMetricOf y) a - (f (toMetricOf y) a - f (toMetricOf p) a)| ≤ 3 * δ := by
      have := abs_add_le (g (toMetricOf y) a - f (toMetricOf y) a) (f (toMetricOf p) a)
      rw [show g (toMetricOf y) a - f (toMetricOf y) a + f (toMetricOf p) a =
        g (toMetricOf y) a - (f (toMetricOf y) a - f (toMetricOf p) a) by ring] at this
      linarith
    linarith

end IntermediateCurvature
