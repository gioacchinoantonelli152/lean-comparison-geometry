module

public import RicciGeometry.Soul.DistBdConcaveAux
public import RicciGeometry.Soul.ToponogovHinge
public import RicciGeometry.Soul.Submanifold
public import RicciGeometry.Manifold.HopfRinowNotes

/-!
# Abstract one-point concavity of `d(·, bd C)` (Lemma 13.7, pp. 76-77)

Lecture notes, Lecture 13, Lemma 13.7 ("following Urs Lang").

For `x₀, x₁ ∈ ri C` joined by a minimizing geodesic `c` and `p ∈ bd C` closest to `q = c(s)`:
Toponogov (Stewart form and angle form) gives `d(p, q) ≥ |p̄ q̄|` and `γ̄ ≤ γ`; the planar lemma
`planeCmp_trapezoid` with the exit parameters `ω_i` of `exists_omega_pair` gives
`ρ_C(q) ≥ (1 - s) ρ_C(x₀) + s ρ_C(x₁)`.

* `concave_plane_main` -- the inner-product-space core (no manifold);
* `distBd_concave_core` -- the manifold statement. The structural facts of Lemma 13.7
  (items 8 and 9, openness of `exp_p⁻¹(ri C)` in `E_p`, `bd C` closed) are explicit
  hypotheses; the case `γ̄ = 0` is handled by Stewart alone, `γ = π` by item 9.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric InnerProductGeometry Real
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Plane

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The planar core: `u₀, u₁ ∈ E ∩ G \ {0}`, `G` open in `E`, `e` positive on `G \ {0}`;
`(a - b)² < c²`, the angle inequality `2 ⟨u₀, u₁⟩ ≤ a² + b² - c²` and Stewart's inequality
`(1 - s) a² + s b² - s (1 - s) c² ≤ d²` (`a = |u₀|`, `b = |u₁|`); `ρ_i ≤ |u_i - w|` on
`closure G \ G`. Then `(1 - s) ρ₀ + s ρ₁ ≤ d`. -/
theorem concave_plane_main (E : Submodule ℝ W) (G : Set W) (e : W)
    (hpos : ∀ w ∈ G, w ≠ 0 → 0 < inner ℝ e w)
    (hopen : IsOpen {w : E | (w : W) ∈ G})
    {u₀ u₁ : W} (hu₀E : u₀ ∈ E) (hu₁E : u₁ ∈ E) (hu₀G : u₀ ∈ G) (hu₁G : u₁ ∈ G)
    (h0 : u₀ ≠ 0) (h1 : u₁ ≠ 0) {c d ρ₀ ρ₁ s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hd0 : 0 ≤ d) (hcab : (‖u₀‖ - ‖u₁‖) ^ 2 < c ^ 2)
    (hang : 2 * inner ℝ u₀ u₁ ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 - c ^ 2)
    (hstew : (1 - s) * ‖u₀‖ ^ 2 + s * ‖u₁‖ ^ 2 - s * (1 - s) * c ^ 2 ≤ d ^ 2)
    (hcl₀ : ∀ w ∈ closure G, w ∉ G → ρ₀ ≤ ‖u₀ - w‖)
    (hcl₁ : ∀ w ∈ closure G, w ∉ G → ρ₁ ≤ ‖u₁ - w‖) :
    (1 - s) * ρ₀ + s * ρ₁ ≤ d := by
  have hA : 0 < ‖u₀‖ := norm_pos_iff.2 h0
  have hB : 0 < ‖u₁‖ := norm_pos_iff.2 h1
  have hp₀ := hpos u₀ hu₀G h0
  have hp₁ := hpos u₁ hu₁G h1
  have hγπ := angle_lt_pi_of_inward hp₀ hp₁
  have hcosγ : Real.cos (angle u₀ u₁) = inner ℝ u₀ u₁ / (‖u₀‖ * ‖u₁‖) := cos_angle u₀ u₁
  set a := ‖u₀‖ with ha
  set b := ‖u₁‖ with hb
  have hab2 : 0 < 2 * a * b := by positivity
  have hab : 0 < a * b := mul_pos hA hB
  set κ : ℝ := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) with hκ
  have hle : inner ℝ u₀ u₁ / (a * b) ≤ κ := by
    rw [hκ, div_le_div_iff₀ hab hab2]
    nlinarith [mul_le_mul_of_nonneg_right hang hab.le]
  have hcosgt : -1 < Real.cos (angle u₀ u₁) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg u₀ u₁) le_rfl hγπ
    rwa [Real.cos_pi] at this
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one hab2]; nlinarith [hcab]
  have hκ2 : -1 < κ := lt_of_lt_of_le (hcosγ ▸ hcosgt) hle
  have hgb0 : 0 < Real.arccos κ := Real.arccos_pos.2 hκ1
  have hgbπ : Real.arccos κ < π := Real.arccos_lt_pi.2 hκ2
  have hcosgb : Real.cos (Real.arccos κ) = κ := Real.cos_arccos hκ2.le hκ1.le
  have hgbγ : Real.arccos κ ≤ angle u₀ u₁ := Real.arccos_le_arccos hle
  have hγ0 : 0 < angle u₀ u₁ := lt_of_lt_of_le hgb0 hgbγ
  obtain ⟨f₁, f₂, -, -, h11, h22, h12, hu₀eq, -⟩ :=
    exists_frame ⊤ (Submodule.mem_top) (Submodule.mem_top) h0 h1 hγ0 hγπ
  set gb := Real.arccos κ with hgb
  set x₁ : W := b • planeDir f₁ f₂ gb with hx₁
  have hn₁ : ‖x₁‖ = b := by
    rw [hx₁, norm_smul, norm_planeDir h11 h22 h12, mul_one, Real.norm_of_nonneg hB.le]
  have hx₁ne : x₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn₁; linarith
  have hin : inner ℝ u₀ x₁ = a * b * κ := by
    rw [hu₀eq]
    simp only [hx₁, planeDir, real_inner_smul_left, real_inner_smul_right, inner_add_right, h11,
      h12, hcosgb]
    ring
  have hangle : angle u₀ x₁ = gb := by
    show Real.arccos (inner ℝ u₀ x₁ / (‖u₀‖ * ‖x₁‖)) = _
    rw [hin, hn₁, ← ha]
    congr 1
    field_simp
  have hcol : ¬ Collinear ℝ {u₀, (0 : W), x₁} := by
    rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    have hang' : EuclideanGeometry.angle u₀ (0 : W) x₁ = angle u₀ x₁ := by
      simp [EuclideanGeometry.angle]
    rw [hang', hangle]
    push Not
    exact ⟨h0, hx₁ne, hgb0.ne', hgbπ.ne⟩
  set q : W := (1 - s) • u₀ + s • x₁ with hq
  have hc₀ := angle_comb_pos_lt_pi h0 hx₁ne (hangle ▸ hgb0) (hangle ▸ hgbπ) hs0
  have hc₁ := angle_comb_pos_lt_pi hx₁ne h0 (by rw [angle_comm, hangle]; exact hgb0)
    (by rw [angle_comm, hangle]; exact hgbπ) (l := 1 - s) (by linarith)
  have hq' : (1 - (1 - s)) • x₁ + (1 - s) • u₀ = q := by rw [hq]; module
  rw [hq'] at hc₁
  set θ₀ : ℝ := angle (u₀ - 0) (0 - q) with hθ₀
  set θ₁ : ℝ := angle (x₁ - 0) (0 - q) with hθ₁
  have hθ₀' : θ₀ = π - angle u₀ q := by rw [hθ₀, sub_zero, zero_sub, angle_neg_right]
  have hθ₁' : θ₁ = π - angle x₁ q := by rw [hθ₁, sub_zero, zero_sub, angle_neg_right]
  obtain ⟨ω₀, ω₁, hω₀, hω₀θ, hω₁, hω₁θ, hsum, hρ₀, hρ₁⟩ :=
    exists_omega_pair E G e hpos hopen hu₀E hu₁E hu₀G hu₁G h0 h1 hγ0
      (θ₀ := θ₀) (θ₁ := θ₁) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (by rw [hθ₀']; linarith [hc₀.2])
      (by rw [hθ₀']; linarith [hc₀.1]) (by rw [hθ₁']; linarith [hc₁.2])
      (by rw [hθ₁']; linarith [hc₁.1]) hcl₀ hcl₁
  have htrap : (1 - s) * planeCmpS ‖u₀ - 0‖ θ₀ ω₀ + s * planeCmpS ‖x₁ - 0‖ θ₁ ω₁ ≤ ‖q - 0‖ :=
    planeCmp_trapezoid (p := (0 : W)) (x₀ := u₀) (x₁ := x₁) (q := q) hs0 hs1 hq hcol
      hω₀ hω₀θ hω₁ hω₁θ (by rw [sub_zero, sub_zero, hangle]; linarith)
  simp only [sub_zero, hn₁] at htrap
  have hq2 : ‖q‖ ^ 2 = (1 - s) * a ^ 2 + s * b ^ 2 - s * (1 - s) * c ^ 2 := by
    rw [hq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hin, hn₁, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s), Real.norm_of_nonneg hs0.le, hκ]
    field_simp
    ring
  have hqd : ‖q‖ ≤ d := by
    refine (sq_le_sq₀ (norm_nonneg _) hd0).1 ?_
    rw [hq2]; exact hstew
  have hs1' : 0 ≤ 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hρ₀ hs1', mul_le_mul_of_nonneg_left hρ₁ hs0.le]

end Plane

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Abstract one-point concavity of `ρ_C = d(·, bd C)`** (Lemma 13.7, pp. 76-77). `Ep p` stands
for `E_p`; the structural hypotheses are those of Lemma 13.7: `bd C` closed,
`D_p ⊆ E_p`, openness of `exp_p⁻¹(ri C)` in `E_p` for `p ∈ bd C`, and the inward
functional of item 9, `⟨e, w⟩ > 0` for `w ∈ D_p`. For `x₀, x₁ = c(1) ∈ ri C` joined by the
minimizing geodesic `c = geodesic x₀ v` and `s ∈ [0, 1]`:
`ρ_C(c(s)) ≥ (1 - s) ρ_C(x₀) + s ρ_C(x₁)`. -/
theorem distBd_concave_core (hK : NonnegSectionalCurvature n M) {C : Set M}
    (hCc : IsCompact C) (hBcl : IsClosed (relBd (n := n) C)) (hBne : (relBd (n := n) C).Nonempty)
    (Ep : M → Submodule ℝ (𝔼 n))
    (hopen : ∀ p ∈ relBd (n := n) C,
      IsOpen {w : Ep p | expMap (E := 𝔼 n) p (w : 𝔼 n) ∈ relInt (n := n) C})
    (hcone : ∀ p ∈ relBd (n := n) C, ∀ (w : 𝔼 n) (t : ℝ), w ≠ 0 → 0 < t →
      expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C → w ∈ Ep p)
    (hinward : ∀ p ∈ relBd (n := n) C, ∃ e : 𝔼 n, ∀ w : 𝔼 n, w ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C) →
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e w)
    {x₀ : M} (v : TangentSpace 𝓘(ℝ, 𝔼 n) x₀) (hx₀ : x₀ ∈ relInt (n := n) C)
    (hx₁ : geodesic x₀ v 1 ∈ relInt (n := n) C)
    (hmin : edist x₀ (geodesic x₀ v 1) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * (Metric.infEDist x₀ (relBd (n := n) C)).toReal +
      s * (Metric.infEDist (geodesic x₀ v 1) (relBd (n := n) C)).toReal ≤
      (Metric.infEDist (geodesic x₀ v s) (relBd (n := n) C)).toReal := by
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, geodesic_zero]; simp
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1]; simp
  set B := relBd (n := n) C with hB
  set N := relInt (n := n) C with hN
  set x₁ := geodesic x₀ v 1 with hx₁def
  set q := geodesic x₀ v s with hqdef
  have hBcpt : IsCompact B := hCc.of_isClosed_subset hBcl (relBd_subset C)
  obtain ⟨p, hpB, hpq⟩ := hBcpt.exists_infEDist_eq_edist hBne q
  have hHR : ∀ x : M, ∃ u : TangentSpace 𝓘(ℝ, 𝔼 n) p, expMap (E := 𝔼 n) p u = x ∧
      edist p x = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u) := fun x ↦ by
    obtain ⟨u, h1, h2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) p x
    exact ⟨u, h1, h2⟩
  obtain ⟨u₀, hu₀e, hu₀d⟩ := hHR x₀
  obtain ⟨u₁, hu₁e, hu₁d⟩ := hHR x₁
  have hpne : ∀ x, x ∈ N → p ≠ x := fun x hx h ↦ hpB.2 (h ▸ hx)
  have hune : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, 𝔼 n) p), x ∈ N → expMap (E := 𝔼 n) p u = x → u ≠ 0 := by
    rintro x u hx rfl rfl
    exact hpne _ hx (expMap_zero p).symm
  have hu₀0 := hune x₀ u₀ hx₀ hu₀e
  have hu₁0 := hune x₁ u₁ hx₁ hu₁e
  -- the distance from `x` to `bd C` is at most `‖u‖`
  have hρle : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, 𝔼 n) p), edist p x = ENNReal.ofReal
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u) →
      (Metric.infEDist x B).toReal ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u := by
    intro x u hu
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
    rw [← hu, edist_comm]
    exact Metric.infEDist_le_edist_of_mem hpB
  -- the closure condition
  have hcl : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, 𝔼 n) p), expMap (E := 𝔼 n) p u = x →
      edist p x = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u) →
      ∀ w ∈ closure {w : TangentSpace 𝓘(ℝ, 𝔼 n) p | expMap (E := 𝔼 n) p w ∈ N},
        w ∉ {w : TangentSpace 𝓘(ℝ, 𝔼 n) p | expMap (E := 𝔼 n) p w ∈ N} →
        (Metric.infEDist x B).toReal ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u - w) := by
    intro x u hux hu w hw hwG
    have hz : expMap (E := 𝔼 n) p w ∈ closure N :=
      map_mem_closure (continuous_expMap_fiber (E := 𝔼 n) p) hw (fun _ h ↦ h)
    have hzC : expMap (E := 𝔼 n) p w ∈ C :=
      closure_minimal (relInt_subset C) hCc.isClosed hz
    have hzB : expMap (E := 𝔼 n) p w ∈ B := ⟨hzC, hwG⟩
    have hh0 := toponogov_hinge hK p w u (hux ▸ hu)
    rw [hux, edist_comm] at hh0
    have hh : edist x (expMap (E := 𝔼 n) p w) ≤
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (w - u)) := hh0
    have h2 : (Metric.infEDist x B).toReal ≤ (edist x (expMap (E := 𝔼 n) p w)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)
        (Metric.infEDist_le_edist_of_mem hzB)
    have h3 := ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hh
    rw [norm_sub_rev] at h3
    exact h2.trans h3
  have hnorm0 : (edist p x₀).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ := by
    rw [hu₀d, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hnorm1 : (edist p x₁).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁ := by
    rw [hu₁d, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hcv : (edist x₀ x₁).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v := by
    rw [hmin, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hstew := toponogov_point_on_side hK p x₀ v (s := s) hs
  rw [hnorm0, hnorm1] at hstew
  have hang := toponogov_angle_inner hK p u₀ u₁ (hu₀e ▸ hu₀d) (hu₁e ▸ hu₁d)
  rw [hu₀e, hu₁e, hcv] at hang
  have hone : ∀ (w : TangentSpace 𝓘(ℝ, 𝔼 n) p), expMap (E := 𝔼 n) p w ∈ N →
      expMap (E := 𝔼 n) p ((1 : ℝ) • (w : 𝔼 n) : 𝔼 n) ∈ N := fun w hw ↦
    (congrArg (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v ∈ N) (one_smul ℝ (w : 𝔼 n))).mpr hw
  have hρq : (Metric.infEDist q B).toReal = (edist p q).toReal := by rw [hpq, edist_comm]
  rw [hρq]
  by_cases hcase : (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ - @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁) ^ 2 <
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v) ^ 2
  · obtain ⟨e, he⟩ := hinward p hpB
    have hpos : ∀ w ∈ {w : TangentSpace 𝓘(ℝ, 𝔼 n) p | expMap (E := 𝔼 n) p w ∈ N}, w ≠ 0 →
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e w :=
      fun w hw hw0 ↦ he w hw0 ⟨1, one_pos, hone w hw⟩
    exact concave_plane_main (W := TangentSpace 𝓘(ℝ, 𝔼 n) p) (Ep p)
      {w | expMap (E := 𝔼 n) p w ∈ N} e hpos (hopen p hpB)
      (hcone p hpB u₀ 1 hu₀0 one_pos (hone u₀ (by rw [hu₀e]; exact hx₀)))
      (hcone p hpB u₁ 1 hu₁0 one_pos (hone u₁ (by rw [hu₁e]; exact hx₁)))
      (show expMap (E := 𝔼 n) p u₀ ∈ N by rw [hu₀e]; exact hx₀)
      (show expMap (E := 𝔼 n) p u₁ ∈ N by rw [hu₁e]; exact hx₁) hu₀0 hu₁0 h0 h1
      ENNReal.toReal_nonneg hcase hang hstew
      (hcl x₀ u₀ hu₀e hu₀d) (hcl x₁ u₁ hu₁e hu₁d)
  · push Not at hcase
    set a := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀
    set b := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁
    set c := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ v
    have hsq : ((1 - s) * a + s * b) ^ 2 ≤ (edist p q).toReal ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - s)) (sub_nonneg.2 hcase)]
    have hd := (sq_le_sq₀ (add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
      (mul_nonneg h0.le (norm_nonneg _))) ENNReal.toReal_nonneg).1 hsq
    have h4 := hρle x₀ u₀ hu₀d
    have h5 := hρle x₁ u₁ hu₁d
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_le_mul_of_nonneg_left h5 h0.le]

end Manifold

end RicciGeometry
