module

public import RicciGeometry.Cone.AnnulusSup

/-!
# Lemma 18.9 with the pointwise gradient premise

Lecture notes, Lemma 18.9, p. 124 (proof p. 125). The reading
"`|∇f| ≤ 1` on `A′`" as `IsLocallyOneLipschitzOn f A′` (used by `lemma_18_9`,
`lemma_18_9_of_ricciGE`) strictly strengthens the premise. Here it is replaced by the weaker
**centre-to-point** condition

  `|f z − f y| ≤ d(y, z)` whenever `z ∈ B_ρ(y) ⊆ A′`,

which is implied by `|∇f| ≤ 1` on `A′` for a `C¹` function on a complete manifold (a minimizing
geodesic from `y` to `z ∈ B_ρ(y)` stays in `B_ρ(y)`), and which is exactly what the proof uses.

* `lemma_18_9_of_ricciGE_pointwise`: (#0) for some `δ ∈ (0, 1]`, (#1), completeness;
* `lemma_18_9_pointwise` (**Lemma 18.9**): the same, carrying the context hypothesis (#2′);
* `IsLocallyOneLipschitzOn.pointwise`: the Lipschitz reading implies the pointwise premise, so
  `lemma_18_9` and `lemma_18_9_of_ricciGE` are consequences of the versions here.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The Lipschitz reading `IsLocallyOneLipschitzOn f A` implies the pointwise (centre-to-point)
premise of `lemma_18_9_pointwise`. -/
theorem IsLocallyOneLipschitzOn.pointwise {M : Type u} [EMetricSpace M] {f : M → ℝ} {A : Set M}
    (hf : IsLocallyOneLipschitzOn f A) :
    ∀ (y : M) (r : ℝ), eball y (ENNReal.ofReal r) ⊆ A →
      ∀ z ∈ eball y (ENNReal.ofReal r), |f z - f y| ≤ (edist y z).toReal := by
  intro y r hA z hz
  have hy : y ∈ eball y (ENNReal.ofReal r) :=
    mem_eball_self (pos_of_gt (mem_eball'.1 hz))
  have hL := hf y r hA hz hy
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, edist_comm z y] at hL
  have hfin : edist y z ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hz)
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hL
  exact hL

/-- **Lemma 18.9 (stronger form: (#2′) not needed), pointwise premise.** For `n`, `ν > 0`,
`0 < ε < 1/2` and `τ > 0` there is `τ' > 0` such that for every `δ ∈ (0, 1]`, every complete
Riemannian `n`-manifold with `Ric ≥ −(n − 1)δ` and `|B_1(p)| ≥ ν`, and every `f` with
`|f z − f y| ≤ d(y, z)` whenever `z ∈ B_ρ(y) ⊆ A′ = B_{3/2}(p) ∖ B_{3ε/4}(p)` and
`∫_{A′} |f| ≤ τ'`, one has `|f| ≤ τ` on `B_1(p) ∖ B_ε(p)`. -/
theorem lemma_18_9_of_ricciGE_pointwise (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hτ : 0 < τ) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ f : M → ℝ, (∀ (y : M) (r : ℝ),
            eball y (ENNReal.ofReal r) ⊆ annulus p (3 * ε / 4) (3 / 2) →
            ∀ z ∈ eball y (ENNReal.ofReal r), |f z - f y| ≤ (edist y z).toReal) →
          ∫⁻ x in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |f x| ∂μ ≤ ENNReal.ofReal τ' →
          ∀ x ∈ annulus p ε 1, |f x| ≤ τ := by
  set ρ : ℝ := min (τ / 2) (ε / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρτ : ρ ≤ τ / 2 := min_le_left _ _
  have hρε : ρ ≤ ε / 4 := min_le_right _ _
  set c : ℝ := ν * volModel n (-1) ρ / volModel n (-1) 2 with hcdef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus `B_1(p) ∖ B_ε(p)` is empty.
    refine ⟨1, one_pos, fun δ _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ f _ _ x hx ↦ ?_⟩
    exfalso
    have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
    have := eq_of_edist_ne_top_of_dim_zero hx1
    subst this
    exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
  have hV2 : 0 < volModel n (-1) 2 := volModel_pos hn (by norm_num) (by norm_num)
  have hVρ : 0 < volModel n (-1) ρ := volModel_pos hn (by norm_num) hρ
  have hc : 0 < c := by positivity
  refine ⟨τ * c / 4, by positivity,
    fun δ hδ hδ1 M _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 f hf hint x hx ↦ ?_⟩
  by_contra hfx'
  have hfx : τ < |f x| := not_le.1 hfx'
  have hpx : edist p x < ENNReal.ofReal 1 := mem_eball'.1 hx.1
  have hpx' : ¬ edist p x < ENNReal.ofReal ε := fun h ↦ hx.2 (mem_eball'.2 h)
  have hfin : edist p x ≠ ⊤ := ne_top_of_lt hpx
  set d := (edist p x).toReal with hd
  have hd1 : d < 1 := ENNReal.toReal_lt_of_lt_ofReal hpx
  have hdε : ε ≤ d := by
    rw [hd, ← ENNReal.ofReal_le_iff_le_toReal hfin]; exact not_lt.1 hpx'
  -- the ball `B_ρ(x)` lies in the large annulus
  have hball : eball x (ENNReal.ofReal ρ) ⊆ annulus p (3 * ε / 4) (3 / 2) := by
    intro y hy
    have hxy : edist x y < ENNReal.ofReal ρ := mem_eball'.1 hy
    have hxyfin : edist x y ≠ ⊤ := ne_top_of_lt hxy
    have hxy' : (edist x y).toReal < ρ := ENNReal.toReal_lt_of_lt_ofReal hxy
    have hpy : edist p y ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hxyfin⟩)
      (edist_triangle p x y)
    have t1 : (edist p y).toReal ≤ d + (edist x y).toReal := by
      rw [hd, ← ENNReal.toReal_add hfin hxyfin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hxyfin⟩) (edist_triangle p x y)
    have t2 : d ≤ (edist p y).toReal + (edist x y).toReal := by
      rw [hd, ← ENNReal.toReal_add hpy hxyfin]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hpy, hxyfin⟩) ?_
      calc edist p x ≤ edist p y + edist y x := edist_triangle _ _ _
        _ = edist p y + edist x y := by rw [edist_comm y x]
    refine ⟨mem_eball'.2 ?_, fun h ↦ ?_⟩
    · rw [← ENNReal.ofReal_toReal hpy]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
    · have h' := mem_eball'.1 h
      rw [← ENNReal.ofReal_toReal hpy, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h'
      linarith
  -- `|f| > τ/2` on `B_ρ(x)`
  have hlow : ∀ y ∈ eball x (ENNReal.ofReal ρ), ENNReal.ofReal (τ / 2) ≤ ENNReal.ofReal |f y| := by
    intro y hy
    have hL := hf x ρ hball y hy
    have hxy : edist x y < ENNReal.ofReal ρ := mem_eball'.1 hy
    have hxy' : (edist x y).toReal < ρ := ENNReal.toReal_lt_of_lt_ofReal hxy
    have hfxy : |f x - f y| < ρ := by rw [abs_sub_comm]; linarith
    apply ENNReal.ofReal_le_ofReal
    have := abs_sub_abs_le_abs_sub (f x) (f y)
    linarith
  -- volume lower bound
  have hRic' : RicciGE n M (((n : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have h1 : ((n : ℝ) - 1) * (-1) ≤ -(((n : ℝ) - 1) * δ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hνB : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)) :=
    (ENNReal.ofReal_le_ofReal hν1).trans ENNReal.ofReal_toReal_le
  have hvol := ofReal_le_measure_eball_of_mem hn hRic' hμ hpx hνB hρ
    (by linarith [hρε])
  -- integrate
  have hmeas : MeasurableSet (eball x (ENNReal.ofReal ρ)) := isOpen_eball.measurableSet
  have key : ENNReal.ofReal (τ / 2) * ENNReal.ofReal c ≤
      ∫⁻ y in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |f y| ∂μ := by
    calc ENNReal.ofReal (τ / 2) * ENNReal.ofReal c
        ≤ ENNReal.ofReal (τ / 2) * μ (eball x (ENNReal.ofReal ρ)) := by gcongr
      _ = ∫⁻ _ in eball x (ENNReal.ofReal ρ), ENNReal.ofReal (τ / 2) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in eball x (ENNReal.ofReal ρ), ENNReal.ofReal |f y| ∂μ :=
          lintegral_mono_ae ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall hlow))
      _ ≤ _ := lintegral_mono_set hball
  have := key.trans hint
  rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  nlinarith

/-- **Lemma 18.9** (lecture notes, p. 124), pointwise premise, in the context of Proposition 18.8:
the hypotheses (#0), (#1), (#2′) at `δ ∈ (0, 1]`, `M` complete, `0 < ε < 1/2`, and
`|f z − f y| ≤ d(y, z)` whenever `z ∈ B_ρ(y) ⊆ A′ = B_{3/2}(p) ∖ B_{3ε/4}(p)`. The threshold `τ'`
depends only on `n, ν, ε, τ`. ((#2′) is not used; see `lemma_18_9_of_ricciGE_pointwise`.) -/
theorem lemma_18_9_pointwise (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hτ : 0 < τ) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∀ f : M → ℝ, (∀ (y : M) (r : ℝ),
            eball y (ENNReal.ofReal r) ⊆ annulus p (3 * ε / 4) (3 / 2) →
            ∀ z ∈ eball y (ENNReal.ofReal r), |f z - f y| ≤ (edist y z).toReal) →
          ∫⁻ x in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |f x| ∂μ ≤ ENNReal.ofReal τ' →
          ∀ x ∈ annulus p ε 1, |f x| ≤ τ := by
  obtain ⟨τ', hτ', h⟩ := lemma_18_9_of_ricciGE_pointwise.{u} n hν hε hε2 hτ
  exact ⟨τ', hτ', fun δ hδ hδ1 M _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 _ f hf hint ↦
    h δ hδ hδ1 M μ hμ hRic p hν1 f hf hint⟩

/-- `lemma_18_9` follows from `lemma_18_9_pointwise` (the Lipschitz premise implies the
pointwise one). -/
theorem lemma_18_9_of_pointwise (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hτ : 0 < τ) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∀ f : M → ℝ, IsLocallyOneLipschitzOn f (annulus p (3 * ε / 4) (3 / 2)) →
          ∫⁻ x in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |f x| ∂μ ≤ ENNReal.ofReal τ' →
          ∀ x ∈ annulus p ε 1, |f x| ≤ τ := by
  obtain ⟨τ', hτ', h⟩ := lemma_18_9_pointwise.{u} n hν hε hε2 hτ
  exact ⟨τ', hτ', fun δ hδ hδ1 M _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2 f hf hint ↦
    h δ hδ hδ1 M μ hμ hRic p hν1 h2 f hf.pointwise hint⟩

end RicciGeometry
