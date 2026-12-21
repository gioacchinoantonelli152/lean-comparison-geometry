module

public import RicciGeometry.Soul.Defs
public import RicciGeometry.Comparison.RadialBarrierCurve

/-!
# Remark 13.5: `d(p, c(s))² − s²` is concave along unit-speed geodesics when `K ≥ 0`

Lecture notes, Lecture 13, p. 72 (last sentence). At `y = c(t₀) ≠ p`, a Calabi point `q` at distance `δ` from `p` on a minimizing segment from
`y` to `p` gives the upper support `(δ + ρ)² − t²` with `ρ` the local radius around `q`, and
second derivative `≤ 2δ/(d − δ) ≤ η`; at `y = p` the support is affine. Lemma 13.2
(`concaveOn_of_forall_upper_support`) concludes.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Second derivative of the support `(δ + u)² − (t₀ + τ)²` at `0`, for a `C²` function `u` with
`u 0 = r`, `u′ 0 = a`, `u″ 0 ≤ (1 − a²)/r` and `2δ ≤ η r`. -/
theorem deriv_deriv_sq_support_le {u : ℝ → ℝ} {ε δ r t₀ η a : ℝ} (hε : 0 < ε)
    (hcd : ContDiffOn ℝ 2 u (Ioo (-ε) ε)) (hu0 : u 0 = r) (hu1 : deriv u 0 = a)
    (hu2 : deriv (deriv u) 0 ≤ (1 - a ^ 2) / r) (hδ : 0 < δ) (hr : 0 < r) (hη : 0 < η)
    (hδr : 2 * δ ≤ η * r) :
    deriv (deriv (fun τ : ℝ ↦ (δ + u τ) ^ 2 - (t₀ + τ) ^ 2)) 0 ≤ η := by
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hat : ∀ τ ∈ Ioo (-ε) ε, ContDiffAt ℝ 2 u τ := fun τ hτ ↦
    hcd.contDiffAt (Ioo_mem_nhds hτ.1 hτ.2)
  have hu1d : HasDerivAt u (deriv u 0) 0 :=
    ((hat 0 ⟨by linarith, hε⟩).differentiableAt (by norm_num)).hasDerivAt
  have hd1 : ContDiffOn ℝ 1 (deriv u) (Ioo (-ε) ε) :=
    hcd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  have hu' : DifferentiableAt ℝ (deriv u) 0 :=
    (hd1.differentiableOn (by norm_num)).differentiableAt hmem
  have e : (fun τ : ℝ ↦ (δ + u τ) ^ 2 - (t₀ + τ) ^ 2) =
      fun τ ↦ (δ + u τ) * (δ + u τ) - (t₀ + τ) * (t₀ + τ) := by
    funext y; ring
  rw [e]
  have hev : deriv (fun τ : ℝ ↦ (δ + u τ) * (δ + u τ) - (t₀ + τ) * (t₀ + τ)) =ᶠ[𝓝 0]
      fun τ ↦ 2 * (δ + u τ) * deriv u τ - 2 * (t₀ + τ) := by
    filter_upwards [hmem] with τ hτ
    have h1 : HasDerivAt u (deriv u τ) τ :=
      ((hat τ hτ).differentiableAt (by norm_num)).hasDerivAt
    have h2 := ((h1.const_add δ).mul (h1.const_add δ)).sub
      (((hasDerivAt_id' τ).const_add t₀).mul ((hasDerivAt_id' τ).const_add t₀))
    have h3 : deriv (fun τ : ℝ ↦ (δ + u τ) * (δ + u τ) - (t₀ + τ) * (t₀ + τ)) τ =
        deriv u τ * (δ + u τ) + (δ + u τ) * deriv u τ - (1 * (t₀ + τ) + (t₀ + τ) * 1) := h2.deriv
    rw [h3]
    ring
  rw [hev.deriv_eq]
  have hA := (hu1d.const_add δ).const_mul 2
  have hB := hA.mul hu'.hasDerivAt
  have hC := hB.sub (((hasDerivAt_id' (0 : ℝ)).const_add t₀).const_mul 2)
  have hval : deriv (fun τ : ℝ ↦ 2 * (δ + u τ) * deriv u τ - 2 * (t₀ + τ)) 0 =
      2 * deriv u 0 * deriv u 0 + 2 * (δ + u 0) * deriv (deriv u) 0 - 2 * 1 := hC.deriv
  rw [hval, hu0, hu1]
  have hB : deriv (deriv u) 0 ≤ (1 - a ^ 2) / r := hu2
  have h3 : (δ + r) * deriv (deriv u) 0 ≤ (δ + r) * ((1 - a ^ 2) / r) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have key : 2 * a ^ 2 + 2 * ((δ + r) * ((1 - a ^ 2) / r)) - 2 = 2 * (1 - a ^ 2) * (δ / r) := by
    field_simp
    ring
  have h4 : 2 * (1 - a ^ 2) * (δ / r) ≤ 2 * (δ / r) := by
    have : 0 ≤ δ / r := div_nonneg hδ.le hr.le
    nlinarith [sq_nonneg a]
  have h5 : 2 * (δ / r) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    linarith
  nlinarith [h3, key, h4, h5]

section Complete

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- Unit-speed reparametrization of a geodesic at `t₀`. -/
theorem exists_unit_reparam {x : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hv : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v = 1) (t₀ : ℝ) :
    ∃ (y : M) (w : 𝔼 n), y = geodesic x v t₀ ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w = 1 ∧
      ∀ τ : ℝ, geodesic x v (t₀ + τ) = expMap (E := 𝔼 n) y (τ • w : 𝔼 n) := by
  have hdom : ∀ τ : ℝ, τ ∈ geodesicDomain x v := mem_geodesicDomain_of_complete (E := 𝔼 n) x v
  refine ⟨(geodesicFlow (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).1,
    (geodesicFlow (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2, ?_, ?_, fun τ ↦ ?_⟩
  · exact (expMap_smul (hdom t₀)).symm.trans (by
      exact (expMap_smul (hdom t₀)))
  · exact (tnorm_geodesicFlow (E := 𝔼 n) x v t₀).trans hv
  · have h := geodesic_geodesicFlow (q := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))
      (hdom t₀) (hdom (t₀ + τ)) (τ := τ)
    rw [← h]
    exact (expMap_smul (mem_geodesicDomain_of_complete (E := 𝔼 n) _ _ τ)).symm

end Complete

section Support

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]

/-- Upper support of `τ ↦ d(p, exp_y(τ w))² − (t₀ + τ)²` at `τ = 0` for a unit `w`. -/
theorem exists_distSq_support
    (hK : ∀ (y : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y), 0 ≤ sect y v w) (p y : M)
    {w : 𝔼 (m + 1)} (hw : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) _ w = 1) (t₀ η : ℝ)
    (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ioo (-ε) ε) ∧
      (∀ τ ∈ Ioo (-ε) ε,
        (edist p (expMap (E := 𝔼 (m + 1)) y (τ • w : 𝔼 (m + 1)))).toReal ^ 2 - (t₀ + τ) ^ 2 ≤
          g τ) ∧
      (edist p y).toReal ^ 2 - t₀ ^ 2 = g 0 ∧ deriv (deriv g) 0 ≤ η := by
  by_cases hyp : y = p
  · -- the affine support at `y = p`
    subst hyp
    refine ⟨1, one_pos, fun τ ↦ -t₀ ^ 2 - 2 * t₀ * τ, ?_, ?_, ?_, ?_⟩
    · exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
    · intro τ _
      have h1 := edist_expMap_le_ofReal (E := 𝔼 (m + 1)) y (τ • w : 𝔼 (m + 1))
      rw [tnorm_smul, hw, mul_one] at h1
      have h2 := ENNReal.toReal_le_of_le_ofReal (abs_nonneg τ) h1
      have h3 : (edist y (expMap (E := 𝔼 (m + 1)) y (τ • w : 𝔼 (m + 1)))).toReal ^ 2 ≤ τ ^ 2 := by
        rw [← sq_abs τ]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
      nlinarith [h3]
    · simp
    · have e : deriv (fun τ : ℝ ↦ -t₀ ^ 2 - 2 * t₀ * τ) = fun _ ↦ -(2 * t₀) := by
        funext τ
        have h := ((hasDerivAt_id' τ).const_mul (2 * t₀)).const_sub (-t₀ ^ 2)
        simp
      rw [e]
      simp [hη.le]
  · -- the Calabi point at distance `δ` from `p` on a segment from `y` to `p`
    have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
    obtain ⟨v', hvseg, hvexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) y p
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) _ v' := ⟨_, rfl⟩
    have hdyp : edist y p = ENNReal.ofReal s := by rw [← hvexp, hsdef]; exact hvseg
    have hs : 0 < s := by
      refine lt_of_le_of_ne (hsdef ▸ tnorm_nonneg y v') (fun h0 ↦ ?_)
      rw [← h0, ENNReal.ofReal_zero] at hdyp
      exact hyp (edist_eq_zero.mp hdyp)
    have hdist : (edist p y).toReal = s := by
      rw [edist_comm, hdyp, ENNReal.toReal_ofReal hs.le]
    obtain ⟨ν, hνdef⟩ : ∃ ν : 𝔼 (m + 1), ν = s⁻¹ • v' := ⟨_, rfl⟩
    have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) _ ν = 1 := by
      rw [hνdef, tnorm_smul, abs_inv, abs_of_pos hs, ← hsdef, inv_mul_cancel₀ hs.ne']
    have hsν : (s • ν : 𝔼 (m + 1)) = v' := by
      rw [hνdef, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hsseg : (s • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) y := by rw [hsν]; exact hvseg
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s * min (1 / 2) (η / 4) := ⟨_, rfl⟩
    have hmin : 0 < min (1 / 2 : ℝ) (η / 4) := lt_min (by norm_num) (by linarith)
    have hδ0 : 0 < δ := by rw [hδdef]; exact mul_pos hs hmin
    have hδ1 : δ ≤ s / 2 := by
      rw [hδdef]
      nlinarith [min_le_left (1 / 2 : ℝ) (η / 4)]
    have hδ2 : δ ≤ s * (η / 4) := by
      rw [hδdef]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
    have ht₀ : s - δ ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
    obtain ⟨q, θ, hθ, hxq, hsegq, hqp, hinj⟩ := exists_reverse hdim hν hsseg ht₀
    have hpq : edist p q = ENNReal.ofReal δ := by
      rw [edist_comm, ← hvexp, ← hsν, hqp]; congr 1; ring
    obtain ⟨V, hLI, hbar⟩ := exists_localRadius_barrier hK hθ ht₀.1 hsegq hinj
    subst hxq
    obtain ⟨ε, hε, hcd, hu0, hu1, hu2, hed⟩ := hbar w
    rw [hw, one_pow] at hu2
    refine ⟨ε, hε, fun τ ↦ (δ + localRadius q V (expMap (E := 𝔼 (m + 1))
      (expMap (E := 𝔼 (m + 1)) q ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1)))) ^ 2 -
      (t₀ + τ) ^ 2, ?_, ?_, ?_, ?_⟩
    · exact ((contDiffOn_const.add hcd).pow 2).sub ((contDiffOn_const.add contDiffOn_id).pow 2)
    · intro τ hτ
      have hu : (edist p (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
          ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1)))).toReal ≤
          δ + localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
            ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1))) := by
        have hnn : 0 ≤ localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
            ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1))) := tnorm_nonneg q _
        have h1 : edist p (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
            ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1))) ≤
            ENNReal.ofReal (δ + localRadius q V (expMap (E := 𝔼 (m + 1))
              (expMap (E := 𝔼 (m + 1)) q ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1)))) := by
          rw [ENNReal.ofReal_add hδ0.le hnn]
          calc _ ≤ edist p q + edist q (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
                ((s - δ) • θ : 𝔼 (m + 1))) (τ • w : 𝔼 (m + 1))) := edist_triangle _ _ _
            _ ≤ _ := by rw [hpq]; exact add_le_add le_rfl (hed τ hτ)
        exact ENNReal.toReal_le_of_le_ofReal (by linarith) h1
      have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2
      beta_reduce
      linarith
    · beta_reduce
      rw [hdist]
      have : localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q
          ((s - δ) • θ : 𝔼 (m + 1))) ((0 : ℝ) • w : 𝔼 (m + 1))) = s - δ := hu0
      rw [this]
      ring
    · refine deriv_deriv_sq_support_le (δ := δ) (r := s - δ) (η := η) hε hcd hu0 hu1 hu2 hδ0
        (by linarith) hη ?_
      nlinarith

end Support

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Remark 13.5** (p. 72, last sentence): if `K ≥ 0`, then along every unit-speed geodesic
`c`, `s ↦ d(p, c(s))² − s²` is concave on `ℝ`. -/
theorem concaveOn_edist_sq_sub_sq (hK : NonnegSectionalCurvature n M) (p x : M)
    {v : TangentSpace 𝓘(ℝ, 𝔼 n) x} (hv : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v = 1) :
    ConcaveOn ℝ univ (fun s : ℝ ↦ (edist p (geodesic x v s)).toReal ^ 2 - s ^ 2) := by
  rcases n with _ | m
  · exfalso
    have hv0 : v = (0 : TangentSpace 𝓘(ℝ, 𝔼 0) x) := Subsingleton.elim (α := 𝔼 0) v 0
    rw [hv0] at hv
    simp at hv
  have hdom : ∀ τ : ℝ, τ ∈ geodesicDomain x v := mem_geodesicDomain_of_complete (E := 𝔼 (m + 1)) x v
  have hcg : Continuous (geodesic x v) := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    exact ((isGeodesicOn_geodesic (E := 𝔼 (m + 1)) x v).hasMFDerivAt (s := geodesicDomain x v)
      (t := t) (hdom t)).continuousAt
  have hcd : Continuous fun a : M ↦ (edist p a).toReal :=
    (continuous_const (y := toMetricOf p)).dist (continuous_id (X := MetricOf M))
  have hcont : Continuous fun s : ℝ ↦ (edist p (geodesic x v s)).toReal ^ 2 - s ^ 2 :=
    ((hcd.comp hcg).pow 2).sub (continuous_id.pow 2)
  refine concaveOn_of_forall_upper_support ordConnected_univ hcont.continuousOn ?_
  intro t₀ _ η hη
  obtain ⟨y, w, hy, hw, hgeo⟩ := exists_unit_reparam hv t₀
  obtain ⟨ε, hε, g, hg2, hgle, hg0, hgd⟩ := exists_distSq_support hK p y hw t₀ η hη
  have hgeo' : ∀ t : ℝ, geodesic x v t = expMap (E := 𝔼 (m + 1)) y ((t - t₀) • w : 𝔼 (m + 1)) := by
    intro t
    have := hgeo (t - t₀)
    rwa [add_sub_cancel] at this
  refine ⟨ε, hε, fun _ _ ↦ trivial, fun t ↦ g (t - t₀), ?_, ?_, ?_, ?_⟩
  · refine hg2.comp (contDiffOn_id.sub contDiffOn_const) fun s hs ↦ ?_
    show -ε < s - t₀ ∧ s - t₀ < ε
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro t ht
    have h := hgle (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hgeo' t]
    rwa [add_sub_cancel] at h
  · beta_reduce
    rw [sub_self, ← hy]
    exact hg0
  · have e1 : deriv (fun s ↦ g (s - t₀)) = fun s ↦ deriv g (s - t₀) :=
      funext fun s ↦ deriv_comp_sub_const g t₀ s
    rw [e1, deriv_comp_sub_const (deriv g) t₀ t₀]
    simpa using hgd

end Main

end RicciGeometry
