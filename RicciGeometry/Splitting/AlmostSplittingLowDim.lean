module

public import RicciGeometry.GromovHausdorff.PointedBridge
public import IntermediateCurvature.Paper.Split
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.Statement.RicciGE

/-!
# Theorem 16.1 for `n ≤ 1` and connected `M` (intermediate version)

The low-dimensional cases of the almost splitting theorem, in the shape of
`RicciGeometry.almost_splitting_of_two_le_of_connected` (`n ≥ 2`). The curvature hypothesis is
not used.

* `n = 0`: by Hopf–Rinow (`IntermediateCurvature.exists_expMap_eq_edist`) every point of a
  complete connected `0`-manifold is `exp_p 0 = p`, so `d(p, q⁺) = 0` and the hypothesis
  `δ⁻¹ ≤ d(p, q⁺)` fails.
* `n = 1`: fix a unit vector `u ∈ T_pM` and `γ(s) = exp_p(s u)`. By Hopf–Rinow every point is
  `γ(c)` with `|c| = d(p, γ(c))`, and `d(γ s, γ t) ≤ |s - t|` (radial segments). The points
  `q⁺`, `q⁻` lie on opposite sides of `p` (otherwise the excess is at least `2 min d(p, q±)`), and
  then `s ↦ γ(s)` is a `δ`-distortion surjection of `(-1, 1)` onto `B₁(p)`. Hence `B₁(p)` is
  `δ/2`-close to the ball `B₁((⋆, 0))` of `{⋆} × ℝ` (gluing `pghEDist_le_of_glue`).

**Intermediate:** this version assumes `ConnectedSpace M`, which the lecture notes do not.
-/

@[expose] public section

open Metric Bundle Set
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature

/-- In `ℝ¹` every vector is a multiple of a nonzero one. -/
lemma exists_eq_smul_of_ne_zero_fin_one {u : 𝔼 1} (hu : u ≠ 0) (w : 𝔼 1) :
    ∃ c : ℝ, w = c • u := by
  have hu0 : u 0 ≠ 0 := fun h => hu (by ext i; fin_cases i; simpa using h)
  refine ⟨w 0 / u 0, ?_⟩
  ext i; fin_cases i; simp [div_mul_cancel₀ _ hu0]

/-- In the ℓ² product `{⋆} × ℝ`, the distance is the distance of the second coordinates. -/
lemma dist_withLp_punit_prod (w w' : WithLp 2 (PUnit.{u + 1} × ℝ)) :
    dist w w' = |w.snd - w'.snd| := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

section DimOne

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [CompleteSpace M]

/-- In dimension one, every point of a complete connected manifold lies on the geodesic
`s ↦ exp_p(s u)` of a unit vector `u ∈ T_pM`, at parameter `c` with `|c| = d(p, x)`. -/
lemma exists_eq_expMap_smul_dim_one [ConnectedSpace M] (p : M) {u : 𝔼 1}
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 1) p) _ u = 1) (x : M) :
    ∃ c : ℝ, expMap (E := 𝔼 1) p (c • u : 𝔼 1) = x ∧ (edist p x).toReal = |c| := by
  obtain ⟨w, hw, hd, -⟩ := exists_expMap_eq_edist (E := 𝔼 1) p x
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [(tnorm_eq_zero (E := 𝔼 1) p).2 rfl] at hu
    exact zero_ne_one hu
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_ne_zero_fin_one hu0 w
  refine ⟨c, hw, ?_⟩
  rw [hd, ENNReal.toReal_ofReal (tnorm_nonneg (E := 𝔼 1) p _), tnorm_smul, hu, mul_one]

/-- The geodesic `s ↦ exp_p(s u)` of a unit vector is `1`-Lipschitz. -/
lemma edist_expMap_smul_toReal_le (p : M) {u : 𝔼 1}
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 1) p) _ u = 1) (s t : ℝ) :
    (edist (expMap (E := 𝔼 1) p (s • u : 𝔼 1)) (expMap (E := 𝔼 1) p (t • u : 𝔼 1))).toReal ≤
      |s - t| := by
  wlog h : s ≤ t generalizing s t
  · rw [edist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge h)
  have hdom : ∀ r : ℝ, r ∈ geodesicDomain (E := 𝔼 1) p u := fun r => by
    rw [geodesicDomain_eq_univ]; trivial
  have h1 := riemannianEDist_expMap_smul_le (E := 𝔼 1) (p := p) (v := u) h (hdom s) (hdom t)
  rw [← IsRiemannianManifold.out, hu, one_mul] at h1
  rw [abs_of_nonpos (by linarith), neg_sub]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h1

end DimOne

/-- **Theorem 16.1, intermediate version (`n ≤ 1`, `M` connected).** For `n = 0` the hypotheses
are never satisfied; for `n = 1` the unit ball is `δ/2`-close to the unit ball of `{⋆} × ℝ`. -/
theorem almost_splitting_of_le_one_of_connected (n : ℕ) (hn : n ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M],
        IntermediateCurvature.RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p qp qm : M,
          δ⁻¹ ≤ min (edist p qp).toReal (edist p qm).toReal →
          (edist p qp).toReal + (edist p qm).toReal - (edist qp qm).toReal ≤ δ →
          ∃ (X : Type u) (_ : MetricSpace X), ProperSpace X ∧ ∃ x : X,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (x, (0 : ℝ))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  set δ : ℝ := min ε (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · -- `n = 0`: `d(p, q⁺) = 0`
    intro M _ _ _ _ _ _ _ _ _ p qp qm hpq _
    exfalso
    obtain ⟨v, -, hd, -⟩ := exists_expMap_eq_edist (E := 𝔼 0) p qp
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    rw [(tnorm_eq_zero (E := 𝔼 0) p).2 rfl, ENNReal.ofReal_zero] at hd
    have h1 := hpq.trans (min_le_left _ _)
    rw [hd, ENNReal.toReal_zero] at h1
    exact absurd h1 (not_le.2 (inv_pos.2 hδ))
  · intro M _ _ _ _ _ _ _ _ _ p qp qm hpq hE
    have h2δ : 2 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).2 (by linarith)
    have hfin : ∀ x y : M, edist x y ≠ ⊤ := edist_ne_top_of_connectedSpace
    have tri : ∀ x y z : M, (edist x z).toReal ≤ (edist x y).toReal + (edist y z).toReal :=
      fun x y z => dist_triangle (toMetricOf x) (toMetricOf y) (toMetricOf z)
    set a := (edist p qp).toReal with hadef
    set b := (edist p qm).toReal with hbdef
    have ha : 2 ≤ a := h2δ.trans (hpq.trans (min_le_left _ _))
    have hb : 2 ≤ b := h2δ.trans (hpq.trans (min_le_right _ _))
    -- the unit vector pointing to `q⁺`
    obtain ⟨v, hv, hvd, -⟩ := exists_expMap_eq_edist (E := 𝔼 1) p qp
    have hva : @norm (TangentSpace 𝓘(ℝ, 𝔼 1) p) _ v = a := by
      rw [hadef, hvd, ENNReal.toReal_ofReal (tnorm_nonneg (E := 𝔼 1) p _)]
    set u : 𝔼 1 := a⁻¹ • v with hudef
    have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 1) p) _ u = 1 := by
      rw [hudef, tnorm_smul, hva, abs_of_pos (inv_pos.2 (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    set γ : ℝ → M := fun s => expMap (E := 𝔼 1) p (s • u : 𝔼 1) with hγdef
    have hL : ∀ s t, (edist (γ s) (γ t)).toReal ≤ |s - t| :=
      edist_expMap_smul_toReal_le p hu
    have hγa : γ a = qp := by
      simp only [hγdef, hudef, smul_smul, mul_inv_cancel₀ (show a ≠ 0 by linarith), one_smul]
      exact hv
    have hγ0 : γ 0 = p := by
      simp only [hγdef, zero_smul]
      exact expMap_zero p
    obtain ⟨c, hc, hcb⟩ := exists_eq_expMap_smul_dim_one p hu qm
    have hγc : γ c = qm := hc
    rw [← hbdef] at hcb
    -- `q⁻` lies on the other side of `p`
    have hcneg : c < 0 := by
      by_contra hc0
      replace hc0 := not_lt.1 hc0
      rw [abs_of_nonneg hc0] at hcb
      have h1 := hL a c
      rw [hγa, hγc, ← hcb] at h1
      rcases abs_cases (a - b) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
    have hcb' : c = -b := by rw [hcb, abs_of_neg hcneg]; ring
    -- the distortion of `γ` on `(-1, 1)`
    have hdist : ∀ s t, |s| < 1 → |t| < 1 →
        abs ((edist (γ s) (γ t)).toReal - |s - t|) ≤ δ := by
      intro s t hs ht
      wlog hst : s ≤ t generalizing s t
      · rw [edist_comm, abs_sub_comm s t]
        exact this t s ht hs (le_of_not_ge hst)
      obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
      obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
      have hst' : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
      have h1 := hL s t
      rw [hst'] at h1 ⊢
      have h2 := hL a t
      rw [hγa, abs_of_nonneg (by linarith)] at h2
      have h3 := hL s c
      rw [hγc, hcb', abs_of_nonneg (by linarith)] at h3
      have h4 := tri qp (γ t) qm
      have h5 := tri (γ t) (γ s) qm
      rw [edist_comm (γ t) (γ s)] at h5
      exact abs_le.2 ⟨by linarith, by linarith⟩
    -- gluing `B₁(p)` with the unit ball of `{⋆} × ℝ` along `s ↦ (γ s, (⋆, s))`, `|s| < 1`
    have hγmem : ∀ s : ℝ, |s| < 1 → γ s ∈ eball p (ENNReal.ofReal 1) := fun s hs => by
      have h1 := hL 0 s
      rw [hγ0, zero_sub, abs_neg] at h1
      rw [mem_eball, edist_comm]
      exact (ENNReal.lt_ofReal_iff_toReal_lt (hfin _ _)).2 (by linarith)
    let Z := {s : ℝ // |s| < 1}
    have : Nonempty Z := ⟨⟨0, by simp⟩⟩
    let o : WithLp 2 (PUnit.{u + 1} × ℝ) := WithLp.toLp 2 (PUnit.unit, 0)
    have hΨmem : ∀ s : ℝ, |s| < 1 →
        WithLp.toLp 2 ((PUnit.unit : PUnit.{u + 1}), s) ∈ eball o (ENNReal.ofReal 1) :=
      fun s hs => by
        rw [mem_eball_ofReal_iff, dist_withLp_punit_prod]
        simpa [o] using hs
    let Φ : Z → EBall p 1 := fun s => ⟨γ s.1, hγmem s.1 s.2⟩
    let Ψ : Z → EBall o 1 := fun s => ⟨_, hΨmem s.1 s.2⟩
    have hΦd : ∀ s t : Z, dist (Φ s) (Φ t) = (edist (γ s.1) (γ t.1)).toReal := fun _ _ => rfl
    have hΨd : ∀ s t : Z, dist (Ψ s) (Ψ t) = |s.1 - t.1| := fun s t => by
      rw [EBall.dist_eq, dist_withLp_punit_prod]
      simp [Ψ]
    have key := pghEDist_le_of_glue Φ Ψ (δ := δ / 2) (η := 0) (half_pos hδ)
      (fun s t => by
        rw [hΦd, hΨd]
        linarith [hdist s.1 t.1 s.2 t.2])
      (fun y => by
        have hy : edist y.1 p < ENNReal.ofReal 1 := y.2
        rw [edist_comm] at hy
        obtain ⟨c', hc', hcd⟩ := exists_eq_expMap_smul_dim_one p hu y.1
        have hc'1 : |c'| < 1 := hcd ▸ (ENNReal.lt_ofReal_iff_toReal_lt (hfin _ _)).1 hy
        refine ⟨⟨c', hc'1⟩, ?_⟩
        show (edist y.1 (γ c')).toReal ≤ 0
        rw [show γ c' = y.1 from hc', edist_self, ENNReal.toReal_zero])
      (fun y => by
        have hy : dist o y.1 < 1 := mem_eball_ofReal_iff.1 y.2
        rw [dist_withLp_punit_prod] at hy
        have h0 : (WithLp.toLp 2 ((PUnit.unit : PUnit.{u + 1}), (0 : ℝ))).snd = 0 := rfl
        rw [h0, zero_sub, abs_neg] at hy
        refine ⟨⟨(y.1).snd, hy⟩, ?_⟩
        rw [EBall.dist_eq, dist_withLp_punit_prod]
        simp [Ψ])
      (x₀ := EBall.center p one_pos) (y₀ := EBall.center o one_pos) (⟨0, by simp⟩ : Z)
      (by
        show (edist p (γ 0)).toReal + dist (EBall.center o one_pos) (Ψ ⟨0, by simp⟩) ≤ 0
        rw [hγ0, edist_self, ENNReal.toReal_zero, EBall.dist_eq, dist_withLp_punit_prod]
        simp [Ψ, o, EBall.center])
    exact ⟨PUnit, inferInstance, inferInstance, PUnit.unit,
      key.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end RicciGeometry
