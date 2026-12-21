module

public import RicciGeometry.Heat.HeatKernel

/-!
# Basic consequences of the heat-kernel predicate

From `IsHeatKernel n μ H` (and, where only the `smooth` field is used, from joint smoothness alone):

* `contMDiffOn_slice_of_triple`, `IsHeatKernel.smooth_slice`: the per-`y` form of the space-time
  convention, `(t, x) ↦ H x y t` is `C^∞` on `(0, ∞) × M`;
* `continuousOn_of_triple`, `continuousOn_timeDeriv_of_triple`, `IsHeatKernel.continuousOn`,
  `IsHeatKernel.continuousOn_timeDeriv`: joint continuity of `H` and of `∂ₜH` on `M × M × (0, ∞)`
  (the latter by reading `H` in the product of two preferred charts and the time variable);
* `IsHeatKernel.setIntegral_le_one`: `0 ≤ ∫_A H(x, z, t) dz ≤ 1` for every set `A`;
* `IsHeatKernel.integral_sq_eq`: `∫ H(x, z, t)² dz = H(x, x, 2 t)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Smooth

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- Triple smoothness implies the per-`y` space-time form (A). -/
theorem contMDiffOn_slice_of_triple {f : M → M → ℝ → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ f q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0)) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry fun t x ↦ f x y t)
      (Ioi 0 ×ˢ univ) := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n))
      ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × M ↦ ((q.2, y), q.1)) :=
    (contMDiff_snd.prodMk contMDiff_const).prodMk contMDiff_fst
  exact hf.comp hm.contMDiffOn (fun q hq ↦ ⟨trivial, hq.1⟩)

/-- Joint continuity of a triple-smooth function. -/
theorem continuousOn_of_triple {f : M → M → ℝ → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ f q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0)) :
    ContinuousOn (fun q : (M × M) × ℝ ↦ f q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0) :=
  hf.continuousOn

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- Triple smoothness read in the product of two preferred charts and the time variable. -/
theorem contDiffOn_chart_triple {f : M → M → ℝ → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ f q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0)) (x₀ y₀ : M) :
    ContDiffOn ℝ ∞ (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
      f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.1.1) ((extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm q.1.2) q.2)
      (((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) y₀).target) ×ˢ Ioi 0) := by
  intro q hq
  obtain ⟨⟨a, b⟩, s⟩ := q
  obtain ⟨⟨ha, hb⟩, hs⟩ := hq
  have hx : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, 𝔼 n)]
    exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target ha
  have hy : (extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm b ∈ (chartAt (𝔼 n) y₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, 𝔼 n)]
    exact (extChartAt 𝓘(ℝ, 𝔼 n) y₀).map_target hb
  set P : (M × M) × ℝ := (((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a,
    (extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm b), s) with hP
  have hPs : P ∈ (chartAt (ModelProd (ModelProd (𝔼 n) (𝔼 n)) ℝ) (((x₀, y₀), s) : (M × M) × ℝ)).source := by
    exact ⟨⟨hx, hy⟩, trivial⟩
  have h' := ((contMDiffWithinAt_iff_of_mem_source (x := (((x₀, y₀), s) : (M × M) × ℝ))
    (y := (fun q : (M × M) × ℝ ↦ f q.1.1 q.1.2 q.2) P) hPs
    (mem_chart_source ℝ _)).1 (hf P ⟨trivial, hs⟩)).2
  have hs' : ⇑(extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) (((x₀, y₀), s) : (M × M) × ℝ)).symm =
      Prod.map (Prod.map (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm) id := by
    rw [extChartAt_prod, extChartAt_prod]
    funext q
    simp
    rfl
  have hp' : (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) (((x₀, y₀), s) : (M × M) × ℝ)) P =
      ((a, b), s) := by
    rw [extChartAt_prod, extChartAt_prod]
    show ((extChartAt 𝓘(ℝ, 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a),
      extChartAt 𝓘(ℝ, 𝔼 n) y₀ ((extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm b)), s) = ((a, b), s)
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv ha, (extChartAt 𝓘(ℝ, 𝔼 n) y₀).right_inv hb]
  rw [hs', hp'] at h'
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ,
    inter_univ, Function.id_comp] at h'
  refine h'.mono ?_
  rintro ⟨⟨a', b'⟩, s'⟩ ⟨_, hs'⟩
  exact ⟨trivial, hs'⟩

/-- The time derivative of a triple-smooth function is jointly continuous on `M × M × (0, ∞)`. -/
theorem continuousOn_timeDeriv_of_triple {f : M → M → ℝ → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ f q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0)) :
    ContinuousOn (fun q : (M × M) × ℝ ↦ deriv (fun s ↦ f q.1.1 q.1.2 s) q.2)
      (univ ×ˢ Ioi 0) := by
  intro p hp
  obtain ⟨⟨x₀, y₀⟩, t₀⟩ := p
  have ht₀ : 0 < t₀ := hp.2
  set e₁ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with he₁
  set e₂ := extChartAt 𝓘(ℝ, 𝔼 n) y₀ with he₂
  set G : ((𝔼 n) × (𝔼 n)) × ℝ → ℝ := fun q ↦ f (e₁.symm q.1.1) (e₂.symm q.1.2) q.2 with hG
  set Ω : Set (((𝔼 n) × (𝔼 n)) × ℝ) := ((e₁.target ×ˢ e₂.target) ×ˢ Ioi 0) with hΩ
  have hΩo : IsOpen Ω :=
    ((isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target y₀)).prod isOpen_Ioi
  have hGd : ContDiffOn ℝ ∞ G Ω := contDiffOn_chart_triple hf x₀ y₀
  set D : ((𝔼 n) × (𝔼 n)) × ℝ → ℝ := fun q ↦ fderiv ℝ G q (0, 1) with hD
  have hD1 : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ G q (0, 1)) Ω :=
    (hGd.fderiv_of_isOpen hΩo (by simp)).clm_apply contDiffOn_const
  have hDc : ContinuousOn D Ω := hD1.continuousOn
  have hderiv : ∀ q ∈ Ω, deriv (fun s ↦ f (e₁.symm q.1.1) (e₂.symm q.1.2) s) q.2 = D q := by
    intro q hq
    have hd : DifferentiableAt ℝ G q := (hGd.contDiffAt (hΩo.mem_nhds hq)).differentiableAt (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((q.1, s) : ((𝔼 n) × (𝔼 n)) × ℝ)) ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hd.hasFDerivAt.comp_hasDerivAt q.2 h2).deriv
  let Φ : (M × M) × ℝ → ((𝔼 n) × (𝔼 n)) × ℝ := fun q ↦ ((e₁ q.1.1, e₂ q.1.2), q.2)
  have hN : IsOpen (((e₁.source) ×ˢ (e₂.source)) ×ˢ (Ioi (0 : ℝ))) := by
    refine ((isOpen_extChartAt_source x₀).prod (isOpen_extChartAt_source y₀)).prod isOpen_Ioi
  have hp0 : (((x₀, y₀), t₀) : (M × M) × ℝ) ∈ (((e₁.source) ×ˢ (e₂.source)) ×ˢ (Ioi (0 : ℝ))) :=
    ⟨⟨mem_extChartAt_source x₀, mem_extChartAt_source y₀⟩, ht₀⟩
  have hΦc : ContinuousAt Φ ((x₀, y₀), t₀) := by
    have h1 : ContinuousAt e₁ x₀ := (continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) x₀)
    have h2 : ContinuousAt e₂ y₀ := (continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) y₀)
    exact ((h1.comp (f := fun q : (M × M) × ℝ ↦ q.1.1) (continuousAt_fst.comp continuousAt_fst)).prodMk
      (h2.comp (f := fun q : (M × M) × ℝ ↦ q.1.2) (continuousAt_snd.comp continuousAt_fst))).prodMk
      continuousAt_snd
  have hΦm : Φ ((x₀, y₀), t₀) ∈ Ω :=
    ⟨⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (mem_extChartAt_source x₀),
      (extChartAt 𝓘(ℝ, 𝔼 n) y₀).map_source (mem_extChartAt_source y₀)⟩, ht₀⟩
  have hDΦ : ContinuousAt (D ∘ Φ) ((x₀, y₀), t₀) :=
    ((hDc.continuousAt (hΩo.mem_nhds hΦm))).comp hΦc
  refine ContinuousAt.continuousWithinAt (hDΦ.congr ?_)
  filter_upwards [hN.mem_nhds hp0] with q hq
  obtain ⟨⟨a, b⟩, s⟩ := q
  obtain ⟨⟨ha, hb⟩, hs⟩ := hq
  have hmem : Φ ((a, b), s) ∈ Ω :=
    ⟨⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source ha, (extChartAt 𝓘(ℝ, 𝔼 n) y₀).map_source hb⟩, hs⟩
  have := hderiv _ hmem
  simp only [Φ, he₁, he₂, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv ha,
    (extChartAt 𝓘(ℝ, 𝔼 n) y₀).left_inv hb] at this
  exact this.symm

end Smooth

section Kernel

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

/-- The per-`y` space-time form (A) of the smoothness of a heat kernel. -/
theorem IsHeatKernel.smooth_slice (hH : IsHeatKernel n μ H) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry fun t x ↦ H x y t)
      (Ioi 0 ×ˢ univ) :=
  contMDiffOn_slice_of_triple hH.smooth y

/-- Joint continuity of a heat kernel on `M × M × (0, ∞)`. -/
theorem IsHeatKernel.continuousOn (hH : IsHeatKernel n μ H) :
    ContinuousOn (fun q : (M × M) × ℝ ↦ H q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0) :=
  continuousOn_of_triple hH.smooth

/-- Joint continuity of `∂ₜ H` on `M × M × (0, ∞)`. -/
theorem IsHeatKernel.continuousOn_timeDeriv (hH : IsHeatKernel n μ H) :
    ContinuousOn (fun q : (M × M) × ℝ ↦ deriv (fun s ↦ H q.1.1 q.1.2 s) q.2) (univ ×ˢ Ioi 0) :=
  continuousOn_timeDeriv_of_triple hH.smooth

/-- The heat equation in terms of `deriv`. -/
theorem IsHeatKernel.deriv_eq (hH : IsHeatKernel n μ H) {t : ℝ} (ht : 0 < t) (x y : M) :
    deriv (fun s ↦ H x y s) t = rlap (𝔼 n) (fun z ↦ H z y t) x :=
  (hH.heat x y t ht).deriv

/-- For every set `A`, `∫_A H(x, z, t) dμ(z) ≤ 1`. -/
theorem IsHeatKernel.setIntegral_le_one (hH : IsHeatKernel n μ H) (A : Set M) (x : M) {t : ℝ}
    (ht : 0 < t) : ∫ z in A, H x z t ∂μ ≤ 1 := by
  have h : ∀ z, H x z t = H z x t := fun z ↦ hH.symm x z t ht
  simp_rw [h]
  exact (setIntegral_le_integral (hH.integrable x t ht)
    (Filter.Eventually.of_forall fun z ↦ (hH.pos z x t ht).le)).trans (hH.mass_le x t ht)

/-- For every set `A`, `0 ≤ ∫_A H(x, z, t) dμ(z)`. -/
theorem IsHeatKernel.setIntegral_nonneg (hH : IsHeatKernel n μ H) (A : Set M) (x : M) {t : ℝ}
    (ht : 0 < t) : 0 ≤ ∫ z in A, H x z t ∂μ :=
  integral_nonneg fun z ↦ (hH.pos x z t ht).le

/-- `∫ H(x, z, t)² dμ(z) = H(x, x, 2 t)`. -/
theorem IsHeatKernel.integral_sq_eq (hH : IsHeatKernel n μ H) (x : M) {t : ℝ} (ht : 0 < t) :
    ∫ z, (H x z t) ^ 2 ∂μ = H x x (2 * t) := by
  have h := hH.semigroup x x t t ht ht
  rw [← two_mul] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [hH.symm z x t ht, sq]

end Kernel

end RicciGeometry
