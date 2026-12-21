module

public import RicciGeometry.Comparison.LimitVolumeBoundsUpper
public import RicciGeometry.Comparison.LimitVolumeBoundsScaled
public import RicciGeometry.Comparison.LimitVolumeBoundsRealize
public import RicciGeometry.Cone.PointedBalls

/-!
# Volume lower bound at points close to a flat point of the limit

* `eballPcEquiv` — the ball of the pointed component around `a` is isometric to the ball of `M`
  around `pcVal a`;
* `exists_ball_volume_lower_near` — if the limit space is `ε₁`-flat at `x'` at all small scales
  (`hflat`, the conclusion of `flat_limit_of_euclidean_tangent_cone`), then there are `q, ε₀ > 0` and
  `i₀` such that for `i ≥ i₀` and every `a` of the `i`-th component with `d(Ψi i a, Ψ x') ≤ ε₀`:
  `(ω_n − η₁) rⁿ ≤ Vol(B_r(pcVal a))` for `0 < r ≤ q`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Equiv

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- The ball of the pointed component around `a` is isometric to the ball of `M` around `pcVal a`. -/
def eballPcEquiv {p : M} (a : PointedComponent n p) (r : ℝ) :
    EBall a r ≃ᵢ EBall (pcVal a) r where
  toFun b := ⟨pcVal b.1, mem_eball'.2 (by rw [← edist_pc]; exact mem_eball'.1 b.2)⟩
  invFun y := ⟨toPC (n := n) (p := p) (x := y.1) (by
      have h := mem_eball'.1 y.2
      have hne : edist (pcVal a) y.1 ≠ ⊤ := ne_top_of_lt (h.trans ENNReal.ofReal_lt_top)
      have hap : edist p (pcVal a) ≠ ⊤ := by
        simpa using edist_pc_ne_top (PointedComponent.base n p) a
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hap, hne⟩) (edist_triangle _ _ _)),
    mem_eball'.2 (by
      have h := mem_eball'.1 y.2
      rw [edist_pc, pcVal_toPC]; exact h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ ↦ rfl

end Equiv

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i}
  {X : Type v} [MetricSpace X] [ProperSpace X] {x : X} {Z : Type w} [MetricSpace Z]
  {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **Volume lower bound near a flat point.** -/
theorem exists_ball_volume_lower_near (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (hXs : HasApproxSegments X) (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {x' : X}
    (hflat : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ (t : ℝ) (ht : 0 < t), t < ρ₁ / 2 →
      pghEDist (EBall x' t) (EBall (0 : 𝔼 n) t) (EBall.center x' ht) (EBall.center 0 ht) <
        ENNReal.ofReal (2 * ε₁ * t))
    {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ q : ℝ, 0 < q ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ a : PointedComponent n (p i),
      dist (Ψi i a) (Ψ x') ≤ ε₀ → ∀ r : ℝ, 0 < r → r ≤ q →
        (unitBallVolume n - η₁) * r ^ n ≤ ballVolume (notesVolume n (M i)) (pcVal a) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R₀, hR₀, s, hs, δ₀, hδ₀, Λ₁, hΛ₁, Hs⟩ := exists_scaled_volume_close.{u} m hη₁
  obtain ⟨ρ₁, hρ₁, hf⟩ := hflat (δ₀ / (8 * R₀)) (by positivity)
  set l : ℝ := min Λ₁ (ρ₁ / (4 * (s * R₀))) with hl
  have hl0 : 0 < l := lt_min hΛ₁ (by positivity)
  have hlΛ : l ≤ Λ₁ := min_le_left _ _
  have hlρ : l * (s * R₀) ≤ ρ₁ / 4 := by
    have : l ≤ ρ₁ / (4 * (s * R₀)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set t : ℝ := l * (s * R₀) with ht
  have ht0 : 0 < t := by positivity
  set ε₀ : ℝ := min (l * (s * δ₀) / 2000) (t / 64) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hflat' := hf t ht0 (by linarith)
  have hX : HasApproxSegments X := hXs
  set R : ℝ := t + 8 * ε₀ + dist x' x + 2 * ε₀ with hRdef
  have hR0 : 0 < R := by positivity
  obtain ⟨i₀, hi₀⟩ := hclause ε₀ hε₀0 R hR0
  refine ⟨l * (s / 4), by positivity, ε₀, hε₀0, i₀, fun i hi a hax r hr hrq ↦ ?_⟩
  obtain ⟨hb, h2, h3⟩ := hi₀ i hi
  have hA : HasApproxSegments (PointedComponent (m + 1) (p i)) :=
    (isGeodesicSpace_pointedComponent (p i)).hasApproxSegments
  have hcl := pghEDist_eball_le_of_realization (hΨi i) hΨ hA hX hε₀0 hb h2 h3 hax ht0
    (by linarith [min_le_right (l * (s * δ₀) / 2000) (t / 64)]) le_rfl
  -- transport to the ball of `M`
  have heq := pghEDist_congr (eballPcEquiv a t)
    (IsometryEquiv.refl (EBall x' t)) (EBall.center a ht0) (EBall.center x' ht0)
  have hcM : pghEDist (EBall (pcVal a) t) (EBall x' t) (EBall.center (pcVal a) ht0)
      (EBall.center x' ht0) ≤ ENNReal.ofReal (640 * ε₀) := by
    refine le_trans (le_of_eq ?_) hcl
    exact heq
  have htri := pghEDist_triangle (EBall.center (pcVal a) ht0) (EBall.center x' ht0)
    (EBall.center (0 : 𝔼 (m + 1)) ht0)
  have hsum : pghEDist (EBall (pcVal a) t) (EBall (0 : 𝔼 (m + 1)) t) (EBall.center (pcVal a) ht0)
      (EBall.center 0 ht0) < ENNReal.ofReal (l * (s * δ₀)) := by
    refine htri.trans_lt ?_
    have h2e : ENNReal.ofReal (2 * (δ₀ / (8 * R₀)) * t) = ENNReal.ofReal (l * (s * δ₀) / 4) := by
      congr 1; rw [ht]; field_simp; ring
    rw [h2e] at hflat'
    refine lt_of_le_of_lt (add_le_add hcM le_rfl) (lt_of_lt_of_le
      (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hflat') ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ε₀ ≤ l * (s * δ₀) / 2000 := min_le_left _ _
    linarith [mul_pos hl0 (mul_pos hs hδ₀)]
  have hvol := Hs (M i) (notesVolume (m + 1) (M i)) notesVolume_isRiemannianVolume (hRic i) l hl0
    hlΛ (pcVal a) hsum r hr hrq
  have hu := (abs_le.1 hvol).1
  have hrn : 0 < r ^ (m + 1) := by positivity
  have : unitBallVolume ((m + 1 : ℕ) : ℝ) - η₁ ≤ r⁻¹ ^ (m + 1) * ballVolume (notesVolume (m + 1) (M i))
      (pcVal a) r := by linarith
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hrn] at this
  exact this

end Main

end RicciGeometry
