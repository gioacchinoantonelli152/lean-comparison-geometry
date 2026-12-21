module

public import RicciGeometry.Comparison.BishopGromovFull
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete

/-!
# Lemma 18.9: an `L¹` bound on an annulus gives a sup bound on a smaller annulus

Lecture notes, Lemma 18.9, p. 124 (proof p. 125), inside the proof of Proposition 18.8 (standing
assumptions there: `(Mⁿ, g)` complete (p. 95), `Ric ≥ −(n − 1)δ` (#0), `|B_1(p)| ≥ ν` (#1),
(#2′), `0 < ε < 1/2` fixed (p. 122)):

"Suppose that `|∇f| ≤ 1` on `B_{3/2}(p) ∖ B_{3ε/4}(p)`, `∫_{B_{3/2}(p) ∖ B_{3ε/4}(p)} |f| ≤ Ψ`.
Then `|f| ≤ Ψ` on `B_1(p) ∖ B_ε(p)`."

Readings:
* the two `Ψ`'s: for every `τ > 0` there is `τ' > 0`, depending only on `n, ν, ε, τ`, such that
  `∫ |f| ≤ τ'` implies `sup |f| ≤ τ` (uniformly in `δ ∈ (0, 1]`);
* `B_r(p) ∖ B_s(p)` is `annulus p s r = eball p r \ eball p s` (open minus open balls);
* "`|∇f| ≤ 1` on `A′`" for the non-smooth `f` to which the lemma is applied: `f` is `1`-Lipschitz on
  every open ball contained in `A′` (`IsLocallyOneLipschitzOn`); for a `C¹` function this is
  `|∇f| ≤ 1` on the interior of `A′`, and it is exactly what the proof uses;
* `∫` is the lower Lebesgue integral `∫⁻ ofReal |f|` (no integrability junk), `Vol` the Riemannian
  volume, `(#1)` as `ν ≤ (μ (B_1(p))).toReal` (finite on a complete manifold).

Two versions: `lemma_18_9_of_ricciGE` uses only (#0) for some `δ ∈ (0, 1]`, (#1) and completeness
(the hypothesis (#2′) of the context is not used by the proof); `lemma_18_9` is the faithful
version carrying the context hypothesis (#2′) at the same `δ` as an extra (unused) premise.
For `n = 0` the conclusion is vacuous: a point at finite distance from `p` in a `0`-manifold is
`p` itself (`eq_of_edist_ne_top_of_dim_zero`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean189 (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- The annulus `B_r(p) ∖ B_s(p)` (open balls). -/
def annulus {M : Type u} [EMetricSpace M] (p : M) (s r : ℝ) : Set M :=
  eball p (ENNReal.ofReal r) \ eball p (ENNReal.ofReal s)

/-- Reading of "`|∇f| ≤ 1` on `A`" for non-smooth `f`: `f` is `1`-Lipschitz on every open ball
contained in `A`. -/
def IsLocallyOneLipschitzOn {M : Type u} [EMetricSpace M] (f : M → ℝ) (A : Set M) : Prop :=
  ∀ (y : M) (r : ℝ), eball y (ENNReal.ofReal r) ⊆ A →
    LipschitzOnWith 1 f (eball y (ENNReal.ofReal r))

/-- In a complete Riemannian `0`-manifold, points at finite distance coincide. -/
theorem eq_of_edist_ne_top_of_dim_zero {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 0) M]
    [IsManifold 𝓘(ℝ, 𝔼 0) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 0) ∞ (𝔼 0) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 0) M] [CompleteSpace M] {x y : M} (h : edist x y ≠ ⊤) :
    x = y := by
  have hy : y ∈ componentOpens (𝔼 0) x := mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 0)) h
  obtain ⟨v, -, hd, -⟩ := exists_expMap_eq_edist (E := 𝔼 0)
    (⟨x, mem_componentOpens _ x⟩ : componentOpens (𝔼 0) x) ⟨y, hy⟩
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  rw [(tnorm_eq_zero (E := 𝔼 0) _).2 rfl, ENNReal.ofReal_zero] at hd
  exact congrArg Subtype.val (edist_eq_zero.1 hd)

section Ball

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Volume lower bound for small balls centered in `B_1(p)`: under `Ric ≥ −(n − 1)`, `n ≥ 1`,
`μ(B_ρ(x)) ≥ ν V(n,−1,ρ)/V(n,−1,2)` for `0 < ρ ≤ 2`, `d(p, x) < 1`, `ν ≤ μ(B_1(p))`. -/
theorem ofReal_le_measure_eball_of_mem [CompleteSpace M] (hn : 1 ≤ n)
    (hRic : RicciGE n M (((n : ℝ) - 1) * (-1))) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p x : M} (hx : edist p x < ENNReal.ofReal 1) {ν : ℝ}
    (hν : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ENNReal.ofReal (ν * volModel n (-1) ρ / volModel n (-1) 2) ≤
      μ (eball x (ENNReal.ofReal ρ)) := by
  have hV2 : 0 < volModel n (-1) 2 := volModel_pos hn (by norm_num) (by norm_num)
  have hVρ : 0 < volModel n (-1) ρ := volModel_pos hn (by norm_num) hρ
  have hanti := antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic hμ x
    ⟨hρ, Or.inl (by norm_num)⟩ ⟨(by norm_num : (0 : ℝ) < 2), Or.inl (by norm_num)⟩ hρ2
  simp only at hanti
  have hsub : eball p (ENNReal.ofReal 1) ⊆ eball x (ENNReal.ofReal 2) := by
    intro y hy
    rw [mem_eball] at hy ⊢
    calc edist y x ≤ edist y p + edist p x := edist_triangle _ _ _
      _ < ENNReal.ofReal 1 + ENNReal.ofReal 1 := ENNReal.add_lt_add hy hx
      _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h1 : ENNReal.ofReal ν ≤ μ (eball x (ENNReal.ofReal 2)) := hν.trans (measure_mono hsub)
  have h2 : μ (eball x (ENNReal.ofReal 2)) / ENNReal.ofReal (volModel n (-1) 2) *
      ENNReal.ofReal (volModel n (-1) ρ) ≤ μ (eball x (ENNReal.ofReal ρ)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hVρ).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hanti
  refine le_trans ?_ h2
  rw [mul_comm ν, mul_div_assoc, ENNReal.ofReal_mul hVρ.le, mul_comm,
    ENNReal.ofReal_div_of_pos hV2]
  gcongr

end Ball

/-- **Lemma 18.9 (stronger form: (#2′) not needed).** For `n`, `ν > 0`, `0 < ε < 1/2` and `τ > 0`
there is `τ' > 0` such that for every `δ ∈ (0, 1]`, every complete Riemannian `n`-manifold with
`Ric ≥ −(n − 1)δ` and `|B_1(p)| ≥ ν`, and every `f` with `|∇f| ≤ 1` on
`A′ = B_{3/2}(p) ∖ B_{3ε/4}(p)` (Lipschitz reading) and `∫_{A′} |f| ≤ τ'`, one has `|f| ≤ τ` on
`B_1(p) ∖ B_ε(p)`. -/
theorem lemma_18_9_of_ricciGE (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hτ : 0 < τ) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ f : M → ℝ, IsLocallyOneLipschitzOn f (annulus p (3 * ε / 4) (3 / 2)) →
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
    have hL := hf x ρ hball (mem_eball_self (ENNReal.ofReal_pos.2 hρ)) hy
    rw [ENNReal.coe_one, one_mul, edist_dist] at hL
    have hxy : edist x y < ENNReal.ofReal ρ := mem_eball'.1 hy
    have hfxy : dist (f x) (f y) < ρ := by
      have := hL.trans_lt hxy
      rwa [ENNReal.ofReal_lt_ofReal_iff hρ] at this
    rw [Real.dist_eq] at hfxy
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

/-- **Lemma 18.9** (lecture notes, p. 124), in the context of Proposition 18.8: the hypotheses
(#0), (#1), (#2′) at `δ ∈ (0, 1]`, `M` complete, `0 < ε < 1/2`. The threshold `τ'` depends only
on `n, ν, ε, τ`. ((#2′) is not used; see `lemma_18_9_of_ricciGE`.) -/
theorem lemma_18_9 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε2 : ε < 1 / 2)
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
  obtain ⟨τ', hτ', h⟩ := lemma_18_9_of_ricciGE.{u} n hν hε hε2 hτ
  exact ⟨τ', hτ', fun δ hδ hδ1 M _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 _ f hf hint ↦
    h δ hδ hδ1 M μ hμ hRic p hν1 f hf hint⟩

end RicciGeometry
