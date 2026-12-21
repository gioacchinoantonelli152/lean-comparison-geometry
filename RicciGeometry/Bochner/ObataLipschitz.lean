module

public import RicciGeometry.Bochner.ObataLipschitzPiece

/-!
# Obata rigidity, Step 3b: `F` is `1`-Lipschitz

`obataF_angle_le`: `∠(F x, F y) / √k ≤ d(x, y)` for `F = Ψ ∘ V` (`F q = S`).

Proof. Take a minimizing unit-speed geodesic `γ` from `x` to `y` (Hopf–Rinow), `D = d(x, y)`. It is
injective on `[0, D]`, so it meets `p` and `q` at most once each. On every open interval of `[0, D]`
avoiding these times `F ∘ γ` has unit speed (`ObataFData.exists_hasDerivAt_F`), is continuous on the
closed interval (`ObataFData.continuous`) and stays on the sphere of radius `1/√k`, so the
sphere-curve lemma gives `∠(F γ(a), F γ(b)) / √k ≤ b - a`; the pieces are glued by the triangle
inequality for angles (`le_of_finite_cuts`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Lipschitz

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {k : ℝ} {p q : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {V : M → 𝔼 (m + 1)}

/-- **`F` is `1`-Lipschitz for the angle metric.** `∠(F x, F y)/√k ≤ d(x, y)`. -/
theorem obataF_angle_le (h : ObataFData k p q L V) (x y : M) :
    ENNReal.ofReal (InnerProductGeometry.angle (obataF k q V x) (obataF k q V y) / √k) ≤
      edist x y := by
  have hs : 0 < √k := Real.sqrt_pos.2 h.pos
  have hR : 0 < 1 / √k := one_div_pos.2 hs
  have hFne : ∀ z, obataF k q V z ≠ 0 := by
    intro z hz
    have := h.norm_F z
    rw [hz, norm_zero] at this
    exact hR.ne this
  by_cases hxy : x = y
  · subst hxy
    rw [InnerProductGeometry.angle_self (hFne x)]
    simp
  obtain ⟨v, hvy, hvd, hmin⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 (m + 1)) x y
  set D := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v with hDdef
  have hD : 0 < D := by
    rcases (tnorm_nonneg x v).lt_or_eq with hlt | h0
    · exact hlt
    · exfalso
      apply hxy
      have hD0 : D = 0 := by rw [hDdef]; exact h0.symm
      rw [hD0, ENNReal.ofReal_zero] at hvd
      exact edist_eq_zero.1 hvd
  set u : 𝔼 (m + 1) := D⁻¹ • v with hudef
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ u = 1 := by
    rw [hudef, tnorm_smul, abs_of_pos (inv_pos.2 hD), ← hDdef]
    exact inv_mul_cancel₀ hD.ne'
  set γ : ℝ → M := fun t ↦ expMap (E := 𝔼 (m + 1)) x (t • u : 𝔼 (m + 1)) with hγdef
  have hγ0 : γ 0 = x := expMap_zero_smul x u
  have hγD : γ D = y := by
    rw [hγdef]
    show expMap (E := 𝔼 (m + 1)) x (D • D⁻¹ • v : 𝔼 (m + 1)) = y
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul, hvy]
  have hγmin : ∀ t ∈ Icc (0 : ℝ) D, edist x (γ t) = ENNReal.ofReal t := by
    intro t ht
    have e : t • u = (t * D⁻¹) • v := by rw [hudef, smul_smul]
    have hle : t * D⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hD]; exact ht.2
    have h1 := hmin (t * D⁻¹) ⟨mul_nonneg ht.1 (inv_nonneg.2 hD.le), hle⟩
    show edist x (expMap (E := 𝔼 (m + 1)) x (t • u : 𝔼 (m + 1))) = _
    rw [e, h1]
    congr 1
    field_simp
  have hinj : ∀ s ∈ Icc (0 : ℝ) D, ∀ t ∈ Icc (0 : ℝ) D, γ s = γ t → s = t := by
    have key : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) D → t ∈ Icc (0 : ℝ) D → s ≤ t → γ s = γ t → s = t := by
      intro s t hs ht hst heq
      have h1 : edist x (γ t) ≤ edist x (γ s) + edist (γ s) (γ t) := edist_triangle _ _ _
      rw [hγmin t ht, hγmin s hs, heq, edist_self, add_zero] at h1
      have := (ENNReal.ofReal_le_ofReal_iff hs.1).1 h1
      linarith
    intro s hs t ht heq
    rcases le_total s t with hst | hts
    · exact key s t hs ht hst heq
    · exact (key t s ht hs hts heq.symm).symm
  have hγc : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hasMFDerivAt_expMap_smul (p := x) (u := u)
      (mem_geodesicDomain_of_complete x u t)).continuousAt
  set c : ℝ → 𝔼 (m + 1 + 1) := fun t ↦ obataF k q V (γ t) with hcdef
  have hcc : Continuous c := h.continuous.comp hγc
  set ρ : ℝ → ℝ → ℝ := fun a b ↦ (1 / √k) * InnerProductGeometry.angle (c a) (c b) with hρdef
  have hρ : ∀ a b d : ℝ, ρ a d ≤ ρ a b + ρ b d := by
    intro a b d
    have := InnerProductGeometry.angle_le_angle_add_angle (c a) (c b) (c d)
    simp only [hρdef]
    nlinarith
  have h0 : ∀ a : ℝ, ρ a a ≤ 0 := by
    intro a
    simp only [hρdef]
    rw [InnerProductGeometry.angle_self (hFne _)]
    simp
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) D ∧ (γ t = p ∨ γ t = q)} with hTdef
  have hTfin : T.Finite := by
    have h1 : {t | t ∈ Icc (0 : ℝ) D ∧ γ t = p}.Subsingleton := fun s hs t ht ↦
      hinj s hs.1 t ht.1 (hs.2.trans ht.2.symm)
    have h2 : {t | t ∈ Icc (0 : ℝ) D ∧ γ t = q}.Subsingleton := fun s hs t ht ↦
      hinj s hs.1 t ht.1 (hs.2.trans ht.2.symm)
    refine (h1.finite.union h2.finite).subset ?_
    rintro t ⟨ht, hpq | hpq⟩
    · exact Or.inl ⟨ht, hpq⟩
    · exact Or.inr ⟨ht, hpq⟩
  have hpiece : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ D → Ioo a b ∩ T = ∅ → ρ a b ≤ b - a := by
    intro a b ha hab hb hI
    have hder : ∀ t ∈ Ioo a b, HasDerivAt c (deriv c t) t ∧ ‖deriv c t‖ ≤ 1 := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) D := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
      have hnt : t ∉ T := fun hT ↦ (Set.eq_empty_iff_forall_notMem.1 hI) t ⟨ht, hT⟩
      have hp : expMap (E := 𝔼 (m + 1)) x (t • u : 𝔼 (m + 1)) ≠ p :=
        fun e ↦ hnt ⟨htI, Or.inl e⟩
      have hq : expMap (E := 𝔼 (m + 1)) x (t • u : 𝔼 (m + 1)) ≠ q :=
        fun e ↦ hnt ⟨htI, Or.inr e⟩
      obtain ⟨Dv, hDv, hnorm⟩ := h.exists_hasDerivAt_F (a := x) (u := u) (t₀ := t) hp hq
      have hDv' : HasDerivAt c Dv t := hDv
      rw [hDv'.deriv]
      exact ⟨hDv', by rw [hnorm, hu]⟩
    have := sphere_curve_angle_le (R := 1 / √k) (a := a) (b := b) (c := c) (c' := fun t ↦ deriv c t)
      hR hab.le hcc.continuousOn (fun t _ ↦ h.norm_F _) (fun t ht ↦ (hder t ht).1)
      (fun t ht ↦ (hder t ht).2)
    exact this
  have hmain := le_of_finite_cuts hρ h0 hTfin (u := 0) (w := D) hpiece 0 D le_rfl hD.le le_rfl
  have e0 : c 0 = obataF k q V x := by simp only [hcdef, hγ0]
  have eD : c D = obataF k q V y := by simp only [hcdef, hγD]
  simp only [hρdef, e0, eD, sub_zero] at hmain
  rw [hvd]
  refine ENNReal.ofReal_le_ofReal ?_
  calc InnerProductGeometry.angle (obataF k q V x) (obataF k q V y) / √k
      = 1 / √k * InnerProductGeometry.angle (obataF k q V x) (obataF k q V y) := by ring
    _ ≤ D := hmain

end Lipschitz

end RicciGeometry
