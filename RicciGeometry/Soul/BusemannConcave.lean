module

public import RicciGeometry.Soul.Defs
public import RicciGeometry.Soul.AsymptoticRay
public import RicciGeometry.Comparison.RadialBarrierCurve

/-!
# Lemma 13.4: the Busemann function of a ray is concave when `K ≥ 0`

Lecture notes, Lecture 13, p. 71.
For `y, w` and `η > 0`, take the asymptotic ray `σ` from `y` (Step 1), `R ≥ max 1 (|w|²/η)`, and
apply `exists_reverse` to `σ` with `s = R + 1`, `t₀ = R`. This gives a base point `q` with
`b_γ(q) ≤ b_γ(y) − R` and a unit `θ` with `exp_q(R θ) = y`. The local-radius barrier at `q`
bounds `b_γ ≤ b_γ(y) − R + ρ` near `y` along the geodesic with `ρ″(0) ≤ |w|²/R ≤ η`, and
`isConcaveAlongGeodesics_of_support` (Lemma 13.2 along geodesics) concludes.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Complete
variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- The Busemann function of a ray is 1-Lipschitz, in the form `b a ≤ b b + d(a, b)`. -/
theorem busemann_le_add_edist {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) (a b : M) :
    busemann γ a ≤ busemann γ b + (edist a b).toReal := by
  have hγ' : IsRay (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicRay_iff.1 hγ
  have h := (lipschitzWith_busemann hγ').dist_le_mul (toMetricOf a) (toMetricOf b)
  have h2 : |busemann γ a - busemann γ b| ≤ (edist a b).toReal := by
    rw [NNReal.coe_one, one_mul, dist_toMetricOf, Real.dist_eq] at h
    exact h
  linarith [(abs_le.1 h2).2]

/-- The Busemann function of a ray is continuous. -/
theorem continuous_busemann_geodesicRay {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) :
    Continuous (busemann γ) := by
  have hγ' : IsRay (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicRay_iff.1 hγ
  exact (lipschitzWith_busemann hγ').continuous

omit [ConnectedSpace M] in
/-- A ray from `y` is the radial geodesic `t ↦ exp_y(t ν)` with a unit `ν`. -/
theorem exists_unit_of_geodesicRay {σ : ℝ≥0 → M} (hσ : IsGeodesicRay (n := n) σ) {y : M}
    (hy : σ 0 = y) :
    ∃ ν : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ ν = 1 ∧
      ∀ t : ℝ≥0, expMap (E := 𝔼 n) y ((t : ℝ) • ν : 𝔼 n) = σ t := by
  subst hy
  exact exists_unit_expMap_of_edist_ray (n := n) hσ.edist_eq

/-- **Lemma 13.4** (p. 71): if `K ≥ 0`, the Busemann function of a ray is concave. -/
theorem isConcaveAlongGeodesics_busemann (hK : NonnegSectionalCurvature n M)
    {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) :
    IsConcaveAlongGeodesics (n := n) (busemann γ) := by
  rcases n with _ | m
  · exfalso
    obtain ⟨⟨v, hv, -⟩, -⟩ := hγ
    have hv0 : v = (0 : TangentSpace 𝓘(ℝ, 𝔼 0) (γ 0)) := Subsingleton.elim (α := 𝔼 0) v 0
    rw [hv0] at hv
    simp at hv
  refine isConcaveAlongGeodesics_of_support (continuous_busemann_geodesicRay hγ) ?_
  intro y w η hη
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  set N : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) _ w with hN
  set R : ℝ := max 1 (N ^ 2 / η) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRη : N ^ 2 / R ≤ η := by
    rw [div_le_iff₀ hR0]
    have : N ^ 2 / η ≤ R := le_max_right _ _
    rw [div_le_iff₀ hη] at this
    linarith
  obtain ⟨σ, hσ, hσ0, hσb⟩ := exists_isGeodesicRay_busemann_sub hγ y
  obtain ⟨ν, hν, hνσ⟩ := exists_unit_of_geodesicRay hσ hσ0
  set T : ℝ≥0 := (R + 1).toNNReal with hT
  have hTR : (T : ℝ) = R + 1 := Real.coe_toNNReal _ (by linarith)
  have hseg : ((T : ℝ) • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) y := by
    show edist y (expMap (E := 𝔼 (m + 1)) y ((T : ℝ) • ν : 𝔼 (m + 1))) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) _ ((T : ℝ) • ν : 𝔼 (m + 1)))
    refine Eq.trans ?_ (congrArg ENNReal.ofReal (tnorm_unit_smul y hν T.2)).symm
    refine (congrArg (edist y) (hνσ T)).trans ?_
    rw [edist_comm, ← hσ0]
    exact hσ.2 T
  obtain ⟨q, θ, hθ, hxq, hsegq, hqσ, hinj⟩ :=
    exists_reverse hdim hν hseg (s := (T : ℝ)) (t₀ := R) ⟨hR0, by rw [hTR]; linarith⟩
  have hbq : busemann γ q ≤ busemann γ y - R := by
    have h1 := busemann_le_add_edist hγ q (σ T)
    rw [← hνσ T, hqσ, ENNReal.toReal_ofReal (by rw [hTR]; linarith), hνσ T, hσb T, hTR] at h1
    linarith
  obtain ⟨V, hLI, hbar⟩ := exists_localRadius_barrier hK hθ hR0 hsegq hinj
  clear_value T R N
  subst hxq
  obtain ⟨ε, hε, hcd, hu0, -, hu2, hed⟩ := hbar w
  refine ⟨ε, hε, fun s ↦ busemann γ (expMap (E := 𝔼 (m + 1)) q (R • θ : 𝔼 (m + 1))) - R +
    localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (R • θ : 𝔼 (m + 1)))
      (s • w : 𝔼 (m + 1))), ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.add hcd
  · intro s hs
    have hg : geodesic (expMap (E := 𝔼 (m + 1)) q (R • θ : 𝔼 (m + 1))) w s =
        expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (R • θ : 𝔼 (m + 1)))
          (s • w : 𝔼 (m + 1)) :=
      (expMap_smul (mem_geodesicDomain_of_complete _ _ _)).symm
    rw [hg]
    have h1 := busemann_le_add_edist hγ
      (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (R • θ : 𝔼 (m + 1)))
        (s • w : 𝔼 (m + 1))) q
    rw [edist_comm] at h1
    have h2 : (edist q (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
        (R • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1)))).toReal ≤
        localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
          (R • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1))) :=
      ENNReal.toReal_le_of_le_ofReal (tnorm_nonneg q _) (hed s hs)
    beta_reduce
    linarith
  · refine Eq.trans ?_ (congrArg (fun r : ℝ ↦ busemann γ (expMap (E := 𝔼 (m + 1)) q
      (R • θ : 𝔼 (m + 1))) - R + r) hu0).symm
    ring
  · have e : deriv (fun s : ℝ ↦ busemann γ (expMap (E := 𝔼 (m + 1)) q (R • θ : 𝔼 (m + 1))) - R +
        localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
          (R • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1)))) =
        deriv (fun s : ℝ ↦ localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
          (R • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1)))) :=
      deriv_const_add' _
    rw [e]
    refine hu2.trans (le_trans ?_ hRη)
    rw [hN]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hR0.le

end Complete

end RicciGeometry
