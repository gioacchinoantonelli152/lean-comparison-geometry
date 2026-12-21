module

public import RicciGeometry.Soul.ToponogovStrictAux
public import RicciGeometry.Soul.ToponogovStrictAnalysis
public import RicciGeometry.Soul.ToponogovHinge

/-!
# Support of the hinge function with a strictly improved tangent line

With `sect ≥ c > 0` on the segment
`[p, exp_p(bν)]`, `√c b ≤ π/2`, and `w` a unit vector not parallel to `ν`, the function
`s ↦ d(x₁, exp_p(s w))² − s²` has an upper support `g` at `0` with `g'(0) = −2b⟨ν, w⟩` and
`g(s) ≤ g(0) + g'(0) s − η s²` for small `s > 0`.

* `exists_t0` -- a time `t₀ < b` with `b (cs_c / sn_c)(t₀) < 1`;
* `hinge_support_core`, `exists_hinge_support_strict`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

theorem exists_t0 {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hcb : √c * b ≤ π / 2) :
    ∃ t₀ ∈ Ioo 0 b, t₀ < π / √c ∧ b * (cs c t₀ / sn c t₀) < 1 := by
  set r : ℝ := √c with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 hc
  have hx : 0 < r * b := mul_pos hrpos hb
  have hf : 0 < Real.sin (r * b) - r * b * Real.cos (r * b) := by
    rcases hcb.lt_or_eq with h | h
    · have hcos : 0 < Real.cos (r * b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      have := Real.lt_tan hx h
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at this
      linarith
    · rw [h, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  set f : ℝ → ℝ := fun t ↦ Real.sin (r * t) - r * b * Real.cos (r * t) with hfdef
  have hfc : Continuous f := by fun_prop
  have hev : ∀ᶠ t in 𝓝[<] b, 0 < f t :=
    (hfc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < f b from hf))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t₀, ht₀f, ht₀I⟩ := (hev.and (Ioo_mem_nhdsLT hb)).exists
  have hπ : t₀ < π / r := by
    rw [lt_div_iff₀ hrpos]; nlinarith [ht₀I.2, Real.pi_pos]
  have hsn : 0 < sn c t₀ := sn_pos_of_lt hc ht₀I.1 hπ
  refine ⟨t₀, ht₀I, hπ, ?_⟩
  rw [mul_div_assoc', div_lt_one hsn, sn_of_pos hc, cs_of_pos hc]
  simp only
  rw [lt_div_iff₀ hrpos]
  simp only [hfdef] at ht₀f
  nlinarith [ht₀f]

theorem hinge_support_core [CompleteSpace M] {S : Set M} {c : ℝ}
    (hcS : ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫)
    {p q : M} {θ ν w : 𝔼 (m + 1)} {b t₀ : ℝ} (hb : 0 < b) (ht₀ : 0 < t₀) (ht₀b : t₀ < b)
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ = 1)
    (hxq : expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)) = p)
    (hsegq : (t₀ • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) q)
    (hqd : edist q (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) = ENNReal.ofReal (b - t₀))
    (hinj : Injective (dExp q (t₀ • θ : 𝔼 (m + 1))))
    (hrv : (radialVel (E := 𝔼 (m + 1)) q θ t₀ : 𝔼 (m + 1)) = -ν)
    (hray : ∀ τ ∈ Ioc 0 t₀, expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)) ∈ S)
    (hπ : t₀ < π / √c) (hbt : b * (cs c t₀ / sn c t₀) < 1)
    (hdb : (edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))).toReal = b)
    (hw : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w = 1)
    (hlt : (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) ^ 2 < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : ℝ → ℝ,
      HasDerivAt g (-2 * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) 0 ∧
      (∀ s ∈ Ioo (-ε) ε,
        (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
          (expMap (E := 𝔼 (m + 1)) p (s • w : 𝔼 (m + 1)))).toReal ^ 2 - s ^ 2 ≤ g s) ∧
      (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) p).toReal ^ 2 = g 0 ∧
      ∃ ε' η : ℝ, 0 < ε' ∧ 0 < η ∧ ∀ s ∈ Ioo (0 : ℝ) ε',
        g s ≤ g 0 + (-2 * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) * s - η * s ^ 2 := by
  subst hxq
  obtain ⟨V, hLI, hbar⟩ := exists_localRadius_barrier_pos hcS hθ ht₀ hsegq hinj hray (Or.inr hπ)
  obtain ⟨ε, hε, hcd, hu0, hu1, hu2, hed⟩ := hbar w
  set x := expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)) with hx
  set u : ℝ → ℝ := fun s ↦ localRadius q V (expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1)))
    with hu
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hud : HasDerivAt u (deriv u 0) 0 :=
    ((hcd.contDiffAt hmem).differentiableAt (by norm_num)).hasDerivAt
  have hinner : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _
      (radialVel (E := 𝔼 (m + 1)) q θ t₀) w =
      -@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν w := by
    rw [hrv]
    exact inner_neg_left _ _
  have hu0' : u 0 = t₀ := hu0
  have hdu : deriv u 0 = -@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν w :=
    hu1.trans hinner
  refine ⟨ε, hε, fun s ↦ ((b - t₀) + u s) ^ 2 - s ^ 2, ?_, ?_, ?_, ?_⟩
  · have h := (((hud.const_add (b - t₀)).pow 2).sub ((hasDerivAt_id' (0 : ℝ)).pow 2))
    refine h.congr_deriv ?_
    rw [hdu, hu0']
    simp
  · intro s hs
    have hnn : 0 ≤ u s := tnorm_nonneg q _
    have h1 : edist (expMap (E := 𝔼 (m + 1)) x (b • ν : 𝔼 (m + 1)))
        (expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1))) ≤
        ENNReal.ofReal ((b - t₀) + u s) := by
      rw [ENNReal.ofReal_add (by linarith) hnn]
      calc _ ≤ edist (expMap (E := 𝔼 (m + 1)) x (b • ν : 𝔼 (m + 1))) q +
            edist q (expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1))) := edist_triangle _ _ _
        _ ≤ _ := by
          rw [edist_comm, hqd]
          exact add_le_add le_rfl (hed s hs)
    have h2 := ENNReal.toReal_le_of_le_ofReal (by have := hnn; linarith) h1
    have h3 := pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
    beta_reduce
    linarith
  · beta_reduce
    rw [edist_comm, hdb]
    have : u 0 = t₀ := hu0'
    rw [this]
    ring
  · have hnn : ∀ s, 0 ≤ u s := fun s ↦ tnorm_nonneg q _
    set c₁ : ℝ := @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν w with hc₁
    have hu2' : deriv (deriv u) 0 ≤
        cs c t₀ / sn c t₀ * (1 - c₁ ^ 2) := by
      have h := hu2
      rw [hinner, hw, one_pow, neg_sq] at h
      simpa [hc₁] using h
    have hK : b * (cs c t₀ / sn c t₀ * (1 - c₁ ^ 2)) + (deriv u 0) ^ 2 < 1 := by
      rw [hdu, neg_sq]
      nlinarith [mul_pos (sub_pos.2 hbt) (sub_pos.2 hlt)]
    obtain ⟨ε', η, hε', hη, hg⟩ := exists_strict_g_bound hε hcd hnn hb (β := b - t₀)
      (by linarith) (by rw [hu0']; ring) hK hu2'
    refine ⟨ε', η, hε', hη, fun s hs ↦ ?_⟩
    have h := hg s hs
    beta_reduce
    rw [hdu] at h
    have h0 : (b - t₀ + u 0) ^ 2 - (0 : ℝ) ^ 2 = b ^ 2 := by rw [hu0']; ring
    rw [h0]
    linarith

theorem exists_hinge_support_strict [CompleteSpace M] {S : Set M} {c : ℝ} (hc : 0 < c)
    (hcS : ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫)
    (p : M) {ν : 𝔼 (m + 1)} (hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν = 1) {b : ℝ}
    (hb : 0 < b) (hseg : (b • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p)
    (hSseg : ∀ s ∈ Icc (0 : ℝ) b, expMap (E := 𝔼 (m + 1)) p (s • ν : 𝔼 (m + 1)) ∈ S)
    (hcb : √c * b ≤ π / 2) (w : 𝔼 (m + 1))
    (hw : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w = 1)
    (hlt : (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) ^ 2 < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : ℝ → ℝ,
      HasDerivAt g (-2 * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) 0 ∧
      (∀ s ∈ Ioo (-ε) ε,
        (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
          (expMap (E := 𝔼 (m + 1)) p (s • w : 𝔼 (m + 1)))).toReal ^ 2 - s ^ 2 ≤ g s) ∧
      (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) p).toReal ^ 2 = g 0 ∧
      ∃ ε' η : ℝ, 0 < ε' ∧ 0 < η ∧ ∀ s ∈ Ioo (0 : ℝ) ε',
        g s ≤ g 0 + (-2 * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) * s - η * s ^ 2 := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨t₀, ht₀, ht₀π, hbt⟩ := exists_t0 hc hb hcb
  have hdb : (edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))).toReal = b := by
    have h : edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) = ENNReal.ofReal b := by
      have h0 : edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) =
          ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (b • ν : 𝔼 (m + 1))) := hseg
      rw [h0, tnorm_smul, hν, mul_one, abs_of_pos hb]
    rw [h, ENNReal.toReal_ofReal hb.le]
  obtain ⟨hθ, hxq, hsegq, hqd⟩ := reverse_facts (E := 𝔼 (m + 1)) hν hseg ht₀
  have hinj := injective_dExp_reverse hdim hν hseg ht₀
  have hrv := radialVel_reverse p ν t₀
  set q : M := (geodesicFlow (⟨p, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 (m + 1)) M) t₀).1 with hq
  set θ : 𝔼 (m + 1) := -(geodesicFlow (⟨p, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 (m + 1)) M) t₀).2 with hθdef
  have hrev : ∀ τ, geodesic q θ τ = geodesic p ν (t₀ - τ) := fun τ ↦
    geodesic_reverse (⟨p, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 (m + 1)) M) t₀ τ
  have hray : ∀ τ ∈ Ioc 0 t₀, expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)) ∈ S := by
    intro τ hτ
    rw [expMap_smul_eq, hrev]
    have h1 : geodesic p ν (t₀ - τ) = expMap (E := 𝔼 (m + 1)) p ((t₀ - τ) • ν : 𝔼 (m + 1)) :=
      (expMap_smul (mem_geodesicDomain_of_complete (E := 𝔼 (m + 1)) p ν _)).symm
    rw [h1]
    exact hSseg _ ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩
  exact hinge_support_core hcS hb ht₀.1 ht₀.2 hθ hxq hsegq hqd hinj hrv hray ht₀π hbt hdb hw hlt


end RicciGeometry
