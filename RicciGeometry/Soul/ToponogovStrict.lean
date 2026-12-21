module

public import RicciGeometry.Soul.SectCompact
public import RicciGeometry.Soul.ToponogovStrictSupport
public import RicciGeometry.Soul.ToponogovStrictAnalysis
public import RicciGeometry.Soul.ToponogovHinge
public import RicciGeometry.Soul.DistSqConcave

/-!
# Toponogov for `sec > 0`: the strict hinge

With `sec > 0` and `u₁` minimizing, `d(exp_p u₀, exp_p u₁) < |u₀ − u₁|` for linearly independent
`u₀, u₁`.  Route: `s ↦ d(x₁, exp_p(s w))² − s²` is concave (Remark 13.5, `K ≥ 0`); the Riccati
comparison with `k = c > 0` (uniform along the compact segment, `SectCompact.lean`) gives an upper
support with strictly improved tangent line near `0`; a concave function below it is strictly below
its tangent line (`concaveOn_lt_of_strict_support`).

* `toponogov_hinge_strict`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem sq_inner_lt_one_of_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x - ⟪y, x⟫ • y ≠ 0) : ⟪y, x⟫ ^ 2 < 1 := by
  have h1 : 0 < ‖x - ⟪y, x⟫ • y‖ ^ 2 := pow_pos (norm_pos_iff.2 h) 2
  have h2 : ‖x - ⟪y, x⟫ • y‖ ^ 2 = 1 - ⟪y, x⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hx, mul_pow, hy, ← real_inner_comm]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  linarith

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Toponogov for `sec > 0`, strict hinge**: with `u₁` minimizing and `u₀, u₁`
linearly independent, `d(exp_p u₀, exp_p u₁) < |u₀ − u₁|`. -/
theorem toponogov_hinge_strict (hK : PosSectionalCurvature n M) (p : M)
    (u₀ u₁ : TangentSpace 𝓘(ℝ, 𝔼 n) p)
    (hu₁ : edist p (expMap (E := 𝔼 n) p u₁) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁))
    (hind : LinearIndependent ℝ ![u₀, u₁]) :
    edist (expMap (E := 𝔼 n) p u₀) (expMap (E := 𝔼 n) p u₁) <
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u₀ - u₁)) := by
  have hK0 := nonneg_of_posSect hK
  rcases n with _ | m
  · exact ((hind.ne_zero 0) (Subsingleton.elim (α := 𝔼 0) _ _)).elim
  have h0 : u₀ ≠ 0 := by simpa using hind.ne_zero 0
  have h1 : u₁ ≠ 0 := by simpa using hind.ne_zero 1
  set a : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u₀ with ha
  set b : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u₁ with hb
  have hapos : 0 < a := norm_pos_iff.2 h0
  have hbpos : 0 < b := norm_pos_iff.2 h1
  set w : 𝔼 (m + 1) := a⁻¹ • u₀ with hw
  set ν : 𝔼 (m + 1) := b⁻¹ • u₁ with hν
  have hwn : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w = 1 := by
    have h := tnorm_smul (E := 𝔼 (m + 1)) p a⁻¹ (u₀ : 𝔼 (m + 1))
    refine h.trans ?_
    rw [abs_inv, abs_of_pos hapos, ← ha, inv_mul_cancel₀ hapos.ne']
  have hνn : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν = 1 := by
    have h := tnorm_smul (E := 𝔼 (m + 1)) p b⁻¹ (u₁ : 𝔼 (m + 1))
    refine h.trans ?_
    rw [abs_inv, abs_of_pos hbpos, ← hb, inv_mul_cancel₀ hbpos.ne']
  have haw : (a • w : 𝔼 (m + 1)) = u₀ :=
    (smul_smul a a⁻¹ (u₀ : 𝔼 (m + 1))).trans
      ((congrArg (· • (u₀ : 𝔼 (m + 1))) (mul_inv_cancel₀ hapos.ne')).trans (one_smul ℝ _))
  have hbν : (b • ν : 𝔼 (m + 1)) = u₁ :=
    (smul_smul b b⁻¹ (u₁ : 𝔼 (m + 1))).trans
      ((congrArg (· • (u₁ : 𝔼 (m + 1))) (mul_inv_cancel₀ hbpos.ne')).trans (one_smul ℝ _))
  have hseg : (b • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    show edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (b • ν : 𝔼 (m + 1)))
    rw [hbν]
    exact hu₁
  have hdom : ∀ (v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) (t : ℝ), t ∈ geodesicDomain p v :=
    fun v t ↦ mem_geodesicDomain_of_complete (E := 𝔼 (m + 1)) p v t
  have hc₁ : (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) ^ 2 < 1 := by
    refine sq_inner_lt_one_of_unit (V := TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) hwn hνn ?_
    intro h
    set c₁ : ℝ := @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w with hc₁def
    have e : a⁻¹ • (id (α := 𝔼 (m + 1)) u₀) + (-(c₁ * b⁻¹)) • (id (α := 𝔼 (m + 1)) u₁) =
        w - c₁ • ν := by
      have hw' : w = a⁻¹ • (id (α := 𝔼 (m + 1)) u₀) := rfl
      have hν' : ν = b⁻¹ • (id (α := 𝔼 (m + 1)) u₁) := rfl
      rw [hw', hν']
      module
    have h1 := (LinearIndependent.pair_iff.1 hind) a⁻¹ (-(c₁ * b⁻¹)) (e.trans h)
    exact (inv_ne_zero hapos.ne') h1.1
  set Sg : Set M := (fun s : ℝ ↦ expMap (E := 𝔼 (m + 1)) p (s • ν : 𝔼 (m + 1))) '' Icc 0 b with hSg
  have hSc : IsCompact Sg :=
    isCompact_Icc.image ((continuous_expMap_fiber (E := 𝔼 (m + 1)) p).comp
      (continuous_id.smul continuous_const))
  have hSseg : ∀ s ∈ Icc (0 : ℝ) b, expMap (E := 𝔼 (m + 1)) p (s • ν : 𝔼 (m + 1)) ∈ Sg :=
    fun s hs ↦ ⟨s, hs, rfl⟩
  obtain ⟨c, hc, hcS⟩ := exists_posSect_curv_bound hK hSc
  set c' : ℝ := min c ((π / (2 * b)) ^ 2) with hc'
  have hc'pos : 0 < c' := lt_min hc (by have := Real.pi_pos; positivity)
  have hcS' : ∀ y ∈ Sg, ∀ J P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪J, P⟫ = 0 →
      c' * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫ := by
    intro y hy J P hJP
    have h := hcS y hy J P hJP
    have h2 : 0 ≤ ⟪J, J⟫ * ⟪P, P⟫ := mul_nonneg real_inner_self_nonneg real_inner_self_nonneg
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left c ((π / (2 * b)) ^ 2)) h2]
  have hcb : √c' * b ≤ π / 2 := by
    have h1 : √c' ≤ π / (2 * b) := by
      calc √c' ≤ √((π / (2 * b)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = π / (2 * b) := Real.sqrt_sq (by have := Real.pi_pos; positivity)
    calc √c' * b ≤ π / (2 * b) * b := mul_le_mul_of_nonneg_right h1 hbpos.le
      _ = π / 2 := by field_simp
  obtain ⟨ε, hε, g, hg, hle, h0', ε', η, hε', hη, hstrict⟩ :=
    exists_hinge_support_strict hc'pos hcS' p hνn hbpos hseg hSseg hcb w hwn hc₁
  have hφ := concaveOn_edist_sq_sub_sq hK0 (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) p hwn
  have hgeo : ∀ s : ℝ, geodesic p w s = expMap (E := 𝔼 (m + 1)) p (s • w : 𝔼 (m + 1)) :=
    fun s ↦ (expMap_smul (hdom w s)).symm
  have hle' : ∀ s ∈ Ioo (-ε) ε,
      (fun s : ℝ ↦ (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
        (geodesic p w s)).toReal ^ 2 - s ^ 2) s ≤ g s := by
    intro s hs
    beta_reduce
    rw [hgeo s]
    exact hle s hs
  have h0'' : (fun s : ℝ ↦ (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
        (geodesic p w s)).toReal ^ 2 - s ^ 2) 0 = g 0 := by
    beta_reduce
    rw [geodesic_zero]
    rw [← h0']
    ring
  have hsup := concaveOn_lt_of_strict_support hφ hε hε' hη hg hle' h0'' hstrict hapos
  beta_reduce at hsup
  rw [hgeo, haw, geodesic_zero] at hsup
  have hx1 : expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)) = expMap (E := 𝔼 (m + 1)) p u₁ := by
    rw [hbν]
  have hin : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u₀ u₁ =
      a * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w := by
    have key : ∀ w' ν' : 𝔼 (m + 1),
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (a • w' : 𝔼 (m + 1))
        (b • ν' : 𝔼 (m + 1)) =
        a * (b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w' ν') := by
      intro w' ν'
      exact (@real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ w' (b • ν' : 𝔼 (m + 1)) a).trans
        (congrArg (a * ·)
          (@real_inner_smul_right (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ w' ν' b))
    have e1 := key w ν
    rw [haw, hbν] at e1
    rw [e1, real_inner_comm]
    ring
  have hnsq : (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (u₀ - u₁)) ^ 2 =
      a ^ 2 - 2 * (a * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) + b ^ 2 := by
    rw [← hin]
    exact norm_sub_sq_real u₀ u₁
  have hfin : edist (expMap (E := 𝔼 (m + 1)) p u₀) (expMap (E := 𝔼 (m + 1)) p u₁) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal a + ENNReal.ofReal b)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) ?_
    calc _ ≤ edist (expMap (E := 𝔼 (m + 1)) p u₀) p + edist p (expMap (E := 𝔼 (m + 1)) p u₁) :=
          edist_triangle _ _ _
      _ ≤ _ := by
        rw [edist_comm (expMap (E := 𝔼 (m + 1)) p u₀) p]
        exact add_le_add (edist_expMap_le_ofReal (E := 𝔼 (m + 1)) p _) hu₁.le
  rw [hx1] at hsup
  rw [ENNReal.lt_ofReal_iff_toReal_lt hfin]
  have hN : 0 ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (u₀ - u₁) := norm_nonneg _
  set D : ℝ := (edist (expMap (E := 𝔼 (m + 1)) p u₀) (expMap (E := 𝔼 (m + 1)) p u₁)).toReal
    with hD
  have hDsq : D ^ 2 < (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (u₀ - u₁)) ^ 2 := by
    rw [hnsq, hD, edist_comm]
    have hd1 : (edist (expMap (E := 𝔼 (m + 1)) p u₁) p).toReal = b := by
      rw [edist_comm, hu₁, ENNReal.toReal_ofReal hbpos.le]
    rw [hd1] at hsup
    nlinarith [hsup]
  exact lt_of_pow_lt_pow_left₀ 2 hN hDsq


end Main

end RicciGeometry
