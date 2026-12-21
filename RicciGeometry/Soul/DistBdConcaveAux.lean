module

public import RicciGeometry.Analysis.ComparisonPlane

/-!
# Planar bookkeeping for the concavity of `d(·, bd C)` (Lemma 13.7, pp. 76-77)

Everything here lives in an arbitrary real inner product space `W` (later `W = T_pM`); there is no
manifold in this file.

* `exists_planeCmpS_ge` -- `s(φ) = ℓ sin φ / sin (θ - φ)` is unbounded on `[0, θ)`;
* `planeDir`, `exists_frame` -- the orthonormal pair `f₁, f₂` of `span (u₀, u₁)` with
  `u₀ = |u₀| f₁`, `u₁ = |u₁| (cos γ f₁ + sin γ f₂)`;
* `exists_omega_of_path` -- the first exit parameter `ω` of a continuous path from an open set `G`
  of a subspace `E`, or the first parameter with `ρ ≤ s`;
* `exists_omega_pair` -- the two paths `v₀(φ), v₁(φ)` of p. 77 and the angle bound
  `ω₀ + γ + ω₁ ≤ π` (from an inward functional `e` positive on `G \ {0}`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductGeometry Real

namespace RicciGeometry

/-! ### Unboundedness of `s(φ)` -/

theorem exists_planeCmpS_ge {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ0 : 0 < θ) (hθ : θ < π) (R : ℝ) :
    ∃ φ, 0 ≤ φ ∧ φ < θ ∧ R ≤ planeCmpS ℓ θ φ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  have hIoo : Ioo 0 θ ∈ 𝓝[<] θ := Ioo_mem_nhdsLT hθ0
  have h1 : Tendsto (fun φ : ℝ ↦ Real.sin (θ - φ)) (𝓝[<] θ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun φ : ℝ ↦ Real.sin (θ - φ) := by fun_prop
      have := hc.tendsto θ
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with φ hφ
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.2]) (by linarith [hφ.1])
  have h2 : Tendsto (fun φ : ℝ ↦ (Real.sin (θ - φ))⁻¹) (𝓝[<] θ) atTop :=
    tendsto_inv_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun φ : ℝ ↦ ℓ * Real.sin φ) (𝓝[<] θ) (𝓝 (ℓ * Real.sin θ)) :=
    ((by fun_prop : Continuous fun φ : ℝ ↦ ℓ * Real.sin φ).tendsto θ).mono_left nhdsWithin_le_nhds
  have h4 := h3.pos_mul_atTop (mul_pos hℓ hsin) h2
  obtain ⟨φ, hφ1, hφ2⟩ := (h4.eventually_ge_atTop R |>.and hIoo).exists
  refine ⟨φ, hφ2.1.le, hφ2.2, ?_⟩
  simpa [planeCmpS, div_eq_mul_inv] using hφ1

lemma planeCmpR_zero {ℓ θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π) : planeCmpR ℓ θ 0 = ℓ := by
  have h := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ).ne'
  simp only [planeCmpR, sub_zero]
  field_simp

/-! ### Orthonormal frames -/

section Frame

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The unit vector `cos α f₁ + sin α f₂`. -/
def planeDir (f₁ f₂ : W) (α : ℝ) : W := Real.cos α • f₁ + Real.sin α • f₂

lemma inner_planeDir {f₁ f₂ : W} (h11 : inner ℝ f₁ f₁ = 1) (h22 : inner ℝ f₂ f₂ = 1)
    (h12 : inner ℝ f₁ f₂ = 0) (α β : ℝ) :
    inner ℝ (planeDir f₁ f₂ α) (planeDir f₁ f₂ β) = Real.cos (α - β) := by
  have h21 : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm]; exact h12
  simp only [planeDir, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h11, h22, h12, h21, Real.cos_sub]
  ring

lemma norm_sub_planeDir_sq {f₁ f₂ : W} (h11 : inner ℝ f₁ f₁ = 1) (h22 : inner ℝ f₂ f₂ = 1)
    (h12 : inner ℝ f₁ f₂ = 0) (ℓ r α β : ℝ) :
    ‖ℓ • planeDir f₁ f₂ α - r • planeDir f₁ f₂ β‖ ^ 2 =
      ℓ ^ 2 + r ^ 2 - 2 * ℓ * r * Real.cos (α - β) := by
  have hαα := inner_planeDir h11 h22 h12 α α
  have hββ := inner_planeDir h11 h22 h12 β β
  have hαβ := inner_planeDir h11 h22 h12 α β
  have hβα := inner_planeDir h11 h22 h12 β α
  rw [show β - α = -(α - β) by ring, Real.cos_neg] at hβα
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hαα,
    hββ, hαβ, hβα, sub_self, Real.cos_zero]
  ring

lemma norm_planeDir {f₁ f₂ : W} (h11 : inner ℝ f₁ f₁ = 1) (h22 : inner ℝ f₂ f₂ = 1)
    (h12 : inner ℝ f₁ f₂ = 0) (α : ℝ) : ‖planeDir f₁ f₂ α‖ = 1 := by
  have h := inner_planeDir h11 h22 h12 α α
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (planeDir f₁ f₂ α)
  nlinarith

/-- The orthonormal frame of `span (u₀, u₁)` adapted to the angle `γ = ∠(u₀, u₁) ∈ (0, π)`. -/
theorem exists_frame (E : Submodule ℝ W) {u₀ u₁ : W} (hu₀E : u₀ ∈ E) (hu₁E : u₁ ∈ E)
    (h0 : u₀ ≠ 0) (h1 : u₁ ≠ 0) (hγ0 : 0 < angle u₀ u₁) (hγπ : angle u₀ u₁ < π) :
    ∃ f₁ f₂ : W, f₁ ∈ E ∧ f₂ ∈ E ∧ inner ℝ f₁ f₁ = 1 ∧ inner ℝ f₂ f₂ = 1 ∧ inner ℝ f₁ f₂ = 0 ∧
      u₀ = ‖u₀‖ • f₁ ∧ u₁ = ‖u₁‖ • planeDir f₁ f₂ (angle u₀ u₁) := by
  set γ := angle u₀ u₁ with hγ
  have hA : 0 < ‖u₀‖ := norm_pos_iff.2 h0
  have hB : 0 < ‖u₁‖ := norm_pos_iff.2 h1
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hc : Real.cos γ * (‖u₀‖ * ‖u₁‖) = inner ℝ u₀ u₁ := cos_angle_mul_norm_mul_norm u₀ u₁
  set c := Real.cos γ with hcdef
  have hsc : Real.sin γ ^ 2 = 1 - c ^ 2 := by
    have := Real.sin_sq_add_cos_sq γ
    rw [← hcdef] at this; linarith
  set f₁ : W := ‖u₀‖⁻¹ • u₀ with hf₁
  set g : W := ‖u₁‖⁻¹ • u₁ - c • f₁ with hg
  set f₂ : W := (Real.sin γ)⁻¹ • g with hf₂
  have e11 : inner ℝ f₁ f₁ = 1 := by
    rw [hf₁, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have k1 : inner ℝ f₁ u₁ = c * ‖u₁‖ := by
    rw [hf₁, real_inner_smul_left, ← hc]
    field_simp
  have k1' : inner ℝ u₁ f₁ = c * ‖u₁‖ := by rw [real_inner_comm]; exact k1
  have n1 : inner ℝ u₁ u₁ = ‖u₁‖ ^ 2 := real_inner_self_eq_norm_sq u₁
  have egg : inner ℝ g g = 1 - c ^ 2 := by
    simp only [hg, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      n1, e11, k1, k1']
    field_simp
    ring
  have e12 : inner ℝ f₁ f₂ = 0 := by
    simp only [hf₂, hg, inner_sub_right, real_inner_smul_right, k1, e11]
    field_simp
    ring
  have e22 : inner ℝ f₂ f₂ = 1 := by
    rw [hf₂, real_inner_smul_left, real_inner_smul_right, egg, ← hsc]
    field_simp
  have hu₁eq : u₁ = ‖u₁‖ • planeDir f₁ f₂ γ := by
    have : planeDir f₁ f₂ γ = c • f₁ + g := by
      simp only [planeDir, hf₂, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      rfl
    rw [this, hg]
    simp only [add_sub_cancel, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  refine ⟨f₁, f₂, E.smul_mem _ hu₀E, E.smul_mem _ ?_, e11, e22, e12, ?_, hu₁eq⟩
  · exact E.sub_mem (E.smul_mem _ hu₁E) (E.smul_mem _ (E.smul_mem _ hu₀E))
  · rw [hf₁, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]

end Frame

/-! ### First exit parameter along a path -/

section Path

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Along a continuous path `v : [0, θ) → E` starting in the set `G`, open in the subspace `E`,
with `s φ = |u - v φ|` unbounded above: there is `ω ∈ [0, θ)` with `v φ ∈ G` for `φ < ω` and
`ρ ≤ s ω`, provided `ρ ≤ |u - w|` for every `w ∈ closure G \ G`. -/
theorem exists_omega_of_path (E : Submodule ℝ W) (G : Set W)
    (hopen : IsOpen {w : E | (w : W) ∈ G}) (v : ℝ → W) (s : ℝ → ℝ) (u : W) {θ ρ : ℝ}
    (hv : ContinuousOn v (Ico 0 θ)) (hs : ContinuousOn s (Ico 0 θ))
    (hvE : ∀ φ ∈ Ico 0 θ, v φ ∈ E) (hv0 : v 0 ∈ G)
    (hnorm : ∀ φ ∈ Ico 0 θ, ‖u - v φ‖ = s φ) (hlarge : ∃ φ ∈ Ico 0 θ, ρ ≤ s φ)
    (hcl : ∀ w ∈ closure G, w ∉ G → ρ ≤ ‖u - w‖) :
    ∃ ω ∈ Ico 0 θ, (∀ φ ∈ Ico 0 ω, v φ ∈ G) ∧ ρ ≤ s ω := by
  set A : Set ℝ := {φ | φ ∈ Ico 0 θ ∧ (v φ ∉ G ∨ ρ ≤ s φ)} with hA
  obtain ⟨φ₁, hφ₁, hρ₁⟩ := hlarge
  have hAne : A.Nonempty := ⟨φ₁, hφ₁, Or.inr hρ₁⟩
  have hAbdd : BddBelow A := ⟨0, fun φ hφ ↦ hφ.1.1⟩
  set ω := sInf A with hω
  have hω0 : 0 ≤ ω := le_csInf hAne (fun φ hφ ↦ hφ.1.1)
  have hωle : ∀ φ ∈ A, ω ≤ φ := fun φ hφ ↦ csInf_le hAbdd hφ
  have hωθ : ω < θ := lt_of_le_of_lt (hωle φ₁ ⟨hφ₁, Or.inr hρ₁⟩) hφ₁.2
  have hωI : ω ∈ Ico 0 θ := ⟨hω0, hωθ⟩
  have hbefore : ∀ φ ∈ Ico 0 ω, v φ ∈ G := by
    intro φ hφ
    by_contra hnot
    have hmem : φ ∈ A := ⟨⟨hφ.1, hφ.2.trans hωθ⟩, Or.inl hnot⟩
    exact absurd (hωle φ hmem) (not_le.2 hφ.2)
  have hωA : ω ∈ A := by
    by_contra hnot
    have hG : v ω ∈ G ∧ s ω < ρ := by
      by_contra h
      apply hnot
      refine ⟨hωI, ?_⟩
      by_cases h1 : v ω ∈ G
      · exact Or.inr (by by_contra h2; exact h ⟨h1, not_le.1 h2⟩)
      · exact Or.inl h1
    let g : Ico 0 θ → E := fun x ↦ ⟨v x, hvE x x.2⟩
    have hgc : Continuous g :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hv) _
    have hsc : Continuous (fun x : Ico 0 θ ↦ s x) := continuousOn_iff_continuous_domRestrict.1 hs
    have hO : IsOpen {x : Ico 0 θ | (g x : W) ∈ G ∧ s x < ρ} :=
      (hopen.preimage hgc).inter (isOpen_lt hsc continuous_const)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO ⟨ω, hωI⟩ hG
    obtain ⟨a, haA, ha⟩ := exists_lt_of_csInf_lt hAne (show sInf A < ω + ε by linarith)
    have hd : dist (⟨a, haA.1⟩ : Ico 0 θ) ⟨ω, hωI⟩ < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [hωle a haA]
    have hmem := hball hd
    rcases haA.2 with h | h
    · exact h hmem.1
    · exact absurd hmem.2 (not_lt.2 h)
  refine ⟨ω, hωI, hbefore, ?_⟩
  rcases hωA.2 with h | h
  · have hωpos : 0 < ω := by
      rcases hω0.lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply h; rw [← h']; exact hv0
    have hcw : ContinuousWithinAt v (Ico 0 ω) ω :=
      (hv ω hωI).mono (Ico_subset_Ico_right hωθ.le)
    have hmemcl : ω ∈ closure (Ico 0 ω) := by
      rw [closure_Ico hωpos.ne]; exact ⟨hω0, le_rfl⟩
    have hvcl : v ω ∈ closure (v '' Ico 0 ω) := hcw.mem_closure_image hmemcl
    have hsub : v '' Ico 0 ω ⊆ G := by
      rintro _ ⟨φ, hφ, rfl⟩; exact hbefore φ hφ
    have := hcl _ (closure_mono hsub hvcl) h
    rwa [hnorm ω hωI] at this
  · exact h

end Path

/-! ### The two paths of p. 77 and the angle bound -/

section Pair

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

lemma continuous_planeDir (f₁ f₂ : W) : Continuous (planeDir f₁ f₂) := by
  unfold planeDir; fun_prop

/-- Let `u₀, u₁ ∈ E ∩ G` with `0 < ∠(u₀, u₁)`, `G` open in the subspace `E`, and `e` positive on
`G \ {0}`. Then the first exit parameters `ω_i` of the paths `v₀(φ) = r₀(φ)(cos φ f₁ - sin φ f₂)`,
`v₁(φ) = r₁(φ)(cos (γ + φ) f₁ + sin (γ + φ) f₂)` satisfy `ω₀ + γ + ω₁ ≤ π`; here `|u_i - v_i(φ)| =
s_i(φ)` (law of cosines) and `ρ_i ≤ s_i(ω_i)`. -/
theorem exists_omega_pair (E : Submodule ℝ W) (G : Set W) (e : W)
    (hpos : ∀ w ∈ G, w ≠ 0 → 0 < inner ℝ e w)
    (hopen : IsOpen {w : E | (w : W) ∈ G})
    {u₀ u₁ : W} (hu₀E : u₀ ∈ E) (hu₁E : u₁ ∈ E) (hu₀G : u₀ ∈ G) (hu₁G : u₁ ∈ G)
    (h0 : u₀ ≠ 0) (h1 : u₁ ≠ 0) (hγ : 0 < angle u₀ u₁)
    {θ₀ θ₁ ρ₀ ρ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) (hθ₁ : 0 < θ₁) (hθ₁π : θ₁ < π)
    (hcl₀ : ∀ w ∈ closure G, w ∉ G → ρ₀ ≤ ‖u₀ - w‖)
    (hcl₁ : ∀ w ∈ closure G, w ∉ G → ρ₁ ≤ ‖u₁ - w‖) :
    ∃ ω₀ ω₁ : ℝ, 0 ≤ ω₀ ∧ ω₀ < θ₀ ∧ 0 ≤ ω₁ ∧ ω₁ < θ₁ ∧ ω₀ + angle u₀ u₁ + ω₁ ≤ π ∧
      ρ₀ ≤ planeCmpS ‖u₀‖ θ₀ ω₀ ∧ ρ₁ ≤ planeCmpS ‖u₁‖ θ₁ ω₁ := by
  set γ := angle u₀ u₁ with hγdef
  have hA : 0 < ‖u₀‖ := norm_pos_iff.2 h0
  have hB : 0 < ‖u₁‖ := norm_pos_iff.2 h1
  have hγπ : γ < π := by
    refine lt_of_le_of_ne (angle_le_pi _ _) fun h ↦ ?_
    obtain ⟨-, r, hr, hu⟩ := angle_eq_pi_iff.1 h
    have h3 := hpos u₀ hu₀G h0
    have h2 := hpos u₁ hu₁G h1
    rw [hu, real_inner_smul_right] at h2
    nlinarith
  obtain ⟨f₁, f₂, hf₁E, hf₂E, h11, h22, h12, hu₀eq, hu₁eq⟩ :=
    exists_frame E hu₀E hu₁E h0 h1 hγ hγπ
  have hwv := norm_planeDir h11 h22 h12
  have hpdE : ∀ α, planeDir f₁ f₂ α ∈ E := fun α ↦
    E.add_mem (E.smul_mem _ hf₁E) (E.smul_mem _ hf₂E)
  have hpd0 : planeDir f₁ f₂ 0 = f₁ := by simp [planeDir]
  have hu₀eq' : u₀ = ‖u₀‖ • planeDir f₁ f₂ 0 := by rw [hpd0]; exact hu₀eq
  set v₀ : ℝ → W := fun φ ↦ planeCmpR ‖u₀‖ θ₀ φ • planeDir f₁ f₂ (-φ) with hv₀
  set v₁ : ℝ → W := fun φ ↦ planeCmpR ‖u₁‖ θ₁ φ • planeDir f₁ f₂ (γ + φ) with hv₁
  have hv₀0 : v₀ 0 = u₀ := by
    simp only [hv₀, planeCmpR_zero hθ₀ hθ₀π, neg_zero]; exact hu₀eq'.symm
  have hv₁0 : v₁ 0 = u₁ := by
    simp only [hv₁, planeCmpR_zero hθ₁ hθ₁π, add_zero]; exact hu₁eq.symm
  have hn₀ : ∀ φ ∈ Ico 0 θ₀, ‖u₀ - v₀ φ‖ = planeCmpS ‖u₀‖ θ₀ φ := by
    intro φ hφ
    have e1 : u₀ - v₀ φ = ‖u₀‖ • planeDir f₁ f₂ 0 - planeCmpR ‖u₀‖ θ₀ φ • planeDir f₁ f₂ (-φ) := by
      simp only [hv₀]; rw [← hu₀eq']
    have e2 := norm_sub_planeDir_sq h11 h22 h12 ‖u₀‖ (planeCmpR ‖u₀‖ θ₀ φ) 0 (-φ)
    rw [← e1, zero_sub, neg_neg] at e2
    have e3 := planeCmpS_sq (ℓ := ‖u₀‖) hθ₀π hφ.1 hφ.2
    exact (sq_eq_sq₀ (norm_nonneg _) (planeCmpS_nonneg hA.le hθ₀π hφ.1 hφ.2)).1 (e2.trans e3.symm)
  have hn₁ : ∀ φ ∈ Ico 0 θ₁, ‖u₁ - v₁ φ‖ = planeCmpS ‖u₁‖ θ₁ φ := by
    intro φ hφ
    have e1 : u₁ - v₁ φ =
        ‖u₁‖ • planeDir f₁ f₂ γ - planeCmpR ‖u₁‖ θ₁ φ • planeDir f₁ f₂ (γ + φ) := by
      simp only [hv₁]; rw [← hu₁eq]
    have e2 := norm_sub_planeDir_sq h11 h22 h12 ‖u₁‖ (planeCmpR ‖u₁‖ θ₁ φ) γ (γ + φ)
    rw [← e1, show γ - (γ + φ) = -φ by ring, Real.cos_neg] at e2
    have e3 := planeCmpS_sq (ℓ := ‖u₁‖) hθ₁π hφ.1 hφ.2
    exact (sq_eq_sq₀ (norm_nonneg _) (planeCmpS_nonneg hB.le hθ₁π hφ.1 hφ.2)).1 (e2.trans e3.symm)
  have hc₀ : ContinuousOn v₀ (Ico 0 θ₀) :=
    ((continuousOn_planeCmpR ‖u₀‖ hθ₀π).smul
      ((continuous_planeDir f₁ f₂).comp continuous_neg).continuousOn)
  have hc₁ : ContinuousOn v₁ (Ico 0 θ₁) :=
    ((continuousOn_planeCmpR ‖u₁‖ hθ₁π).smul
      ((continuous_planeDir f₁ f₂).comp (continuous_const.add continuous_id)).continuousOn)
  obtain ⟨ω₀, hω₀I, hb₀, hρ₀⟩ := exists_omega_of_path E G hopen v₀
    (planeCmpS ‖u₀‖ θ₀) u₀ hc₀ (continuousOn_planeCmpS _ hθ₀π)
    (fun φ _ ↦ E.smul_mem _ (hpdE _)) (hv₀0 ▸ hu₀G) hn₀
    (by obtain ⟨φ, h1, h2, h3⟩ := exists_planeCmpS_ge hA hθ₀ hθ₀π ρ₀; exact ⟨φ, ⟨h1, h2⟩, h3⟩)
    hcl₀
  obtain ⟨ω₁, hω₁I, hb₁, hρ₁⟩ := exists_omega_of_path E G hopen v₁
    (planeCmpS ‖u₁‖ θ₁) u₁ hc₁ (continuousOn_planeCmpS _ hθ₁π)
    (fun φ _ ↦ E.smul_mem _ (hpdE _)) (hv₁0 ▸ hu₁G) hn₁
    (by obtain ⟨φ, h1, h2, h3⟩ := exists_planeCmpS_ge hB hθ₁ hθ₁π ρ₁; exact ⟨φ, ⟨h1, h2⟩, h3⟩)
    hcl₁
  refine ⟨ω₀, ω₁, hω₀I.1, hω₀I.2, hω₁I.1, hω₁I.2, ?_, hρ₀, hρ₁⟩
  by_contra hlt
  push Not at hlt
  have hTpos : π - γ < ω₀ + ω₁ := by linarith
  have hπγ : 0 < π - γ := by linarith
  have hT : 0 < ω₀ + ω₁ := by linarith
  set κ := (π - γ) / (ω₀ + ω₁) with hκ
  have hκ0 : 0 < κ := div_pos hπγ hT
  have hκ1 : κ < 1 := (div_lt_one hT).2 hTpos
  have hsum : κ * ω₀ + κ * ω₁ = π - γ := by rw [hκ]; field_simp
  have hG₀ : v₀ (κ * ω₀) ∈ G := by
    rcases hω₀I.1.eq_or_lt with h | h
    · rw [← h, mul_zero, hv₀0]; exact hu₀G
    · exact hb₀ _ ⟨by positivity, by nlinarith⟩
  have hG₁ : v₁ (κ * ω₁) ∈ G := by
    rcases hω₁I.1.eq_or_lt with h | h
    · rw [← h, mul_zero, hv₁0]; exact hu₁G
    · exact hb₁ _ ⟨by positivity, by nlinarith⟩
  have hr₀ : 0 < planeCmpR ‖u₀‖ θ₀ (κ * ω₀) :=
    planeCmpR_pos hA hθ₀ hθ₀π (by have := hω₀I.1; positivity) (by nlinarith [hω₀I.1, hω₀I.2])
  have hr₁ : 0 < planeCmpR ‖u₁‖ θ₁ (κ * ω₁) :=
    planeCmpR_pos hB hθ₁ hθ₁π (by have := hω₁I.1; positivity) (by nlinarith [hω₁I.1, hω₁I.2])
  have hne : ∀ (r : ℝ) (α : ℝ), 0 < r → r • planeDir f₁ f₂ α ≠ 0 := fun r α hr ↦
    smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [hwv]; exact one_ne_zero))
  have hp₀ := hpos _ hG₀ (hne _ _ hr₀)
  have hp₁ := hpos _ hG₁ (hne _ _ hr₁)
  have hrel : planeDir f₁ f₂ (γ + κ * ω₁) = -planeDir f₁ f₂ (-(κ * ω₀)) := by
    rw [show γ + κ * ω₁ = π - κ * ω₀ by linarith]
    simp only [planeDir, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]
    module
  simp only [hv₀, hv₁] at hp₀ hp₁
  rw [hrel, real_inner_smul_right, inner_neg_right] at hp₁
  rw [real_inner_smul_right] at hp₀
  nlinarith [mul_pos hp₀ hp₁, mul_pos hr₀ hr₁,
    sq_nonneg (inner ℝ e (planeDir f₁ f₂ (-(κ * ω₀))))]

end Pair

/-! ### Angle lemmas -/

section Angles

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

lemma angle_smul_cases {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) {t : ℝ} (h : y = t • x) :
    angle x y = 0 ∨ angle x y = π := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · right
    rw [h, angle_smul_right_of_neg x x ht, angle_neg_right, angle_self hx]; ring
  · exact absurd (by rw [h, ht, zero_smul]) hy
  · left
    rw [h, angle_smul_right_of_pos x x ht, angle_self hx]

/-- The angle between `x` and the interior combination `(1 - l) x + l y` is in `(0, π)`. -/
lemma angle_comb_pos_lt_pi {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) (h0 : 0 < angle x y)
    (hπ : angle x y < π) {l : ℝ} (hl0 : 0 < l) :
    0 < angle x ((1 - l) • x + l • y) ∧ angle x ((1 - l) • x + l • y) < π := by
  have key : ∀ r : ℝ, (1 - l) • x + l • y = r • x → False := by
    intro r hr
    have hly : l • y = (r - (1 - l)) • x := by rw [sub_smul, ← hr]; abel
    have hy' : y = (l⁻¹ * (r - (1 - l))) • x := by
      rw [mul_smul, ← hly, smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
    rcases angle_smul_cases hx hy hy' with h | h <;> linarith
  refine ⟨lt_of_le_of_ne (angle_nonneg _ _) fun h ↦ ?_,
    lt_of_le_of_ne (angle_le_pi _ _) fun h ↦ ?_⟩
  · obtain ⟨-, r, -, hr⟩ := angle_eq_zero_iff.1 h.symm
    exact key r hr
  · obtain ⟨-, r, -, hr⟩ := angle_eq_pi_iff.1 h
    exact key r hr

lemma angle_lt_pi_of_inward {e u₀ u₁ : W} (h₀ : 0 < inner ℝ e u₀)
    (h₁ : 0 < inner ℝ e u₁) : angle u₀ u₁ < π := by
  refine lt_of_le_of_ne (angle_le_pi _ _) fun h ↦ ?_
  obtain ⟨-, r, hr, hu⟩ := angle_eq_pi_iff.1 h
  rw [hu, real_inner_smul_right] at h₁
  nlinarith

end Angles

end RicciGeometry
