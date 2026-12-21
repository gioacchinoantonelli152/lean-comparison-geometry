module

public import IntermediateCurvature.Geometry.ODEFlow
public import IntermediateCurvature.Geometry.SecondOrderODE

/-!
# Smooth dependence of ODE flows on the initial point (`Cⁿ` and `C^∞`)

Let `E` be a real Banach space and `F : E → E` a vector field which is `C^{n+1}` on an open set
`U` (`n : ℕ∞`, so `n = ∞` is included).

* `exists_flow_contDiffOn_nat`: for finite `n`, near every `x₀ ∈ U` there is a local flow which
  is `Cⁿ` jointly in `(x, t)`. Proof by induction on `n`: the `C¹` step
  (`exists_flow_hasFDerivAt`) writes the derivative of the flow in terms of the solution
  `(φ x t, D x t)` of the augmented autonomous system `(y, A)' = (F y, DF(y) ∘ A)` on
  `E × (E →L[ℝ] E)`, which is `Cⁿ` by the induction hypothesis (and uniqueness).
* `contDiffOn_flow`: **every** flow of `F` on a product `V × (a, b)` (`V` open, initial time
  `t₀ ∈ (a, b)`, trajectories in `U`) is `Cⁿ` on `V × (a, b)` jointly in `(x, t)`, for every
  `n : ℕ∞`. Proof: for fixed `x₁`, the set of times `s` at which the flow is `Cⁿ` at `(x₁, s)` is
  open and relatively closed in `(a, b)` (compose with a local flow at `φ x₁ s`, using uniqueness),
  and contains `t₀`.
* `exists_contDiffOn_flow`: existence of a local flow near `(x₀, t₀)`, `Cⁿ` on a product
  neighbourhood (also for `n = ∞`, which needs the hypothesis on an open set `U`: a pointwise
  `ContDiffAt ℝ ∞ F x₀` does not give a `C^∞` flow on any fixed neighbourhood);
  `exists_contDiffOn_flow_of_contDiffAt` is the pointwise version for finite `n`.
* `contDiffOn_flow_param`: the parametric form `y' = f (p, y)`.
* `contDiffOn_secondOrder_flow`: the second-order form `c'' = F (c, c')` (used for geodesics).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff

namespace IntermediateCurvature

universe u

/-- **`Cⁿ` local flow, finite `n`.** If `F` is `C^{n+1}` on the open set `U ∋ x₀`, there is a local
flow of `F` on `ball x₀ r × (-ε, ε)` (staying in `U`) which is `Cⁿ` jointly in `(x, t)`. -/
theorem exists_flow_contDiffOn_nat (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ (n + 1) F U)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ φ : E → ℝ → E,
      ContDiffOn ℝ n (uncurry φ) (ball x₀ r ×ˢ Ioo (-ε) ε) ∧
      ∀ x ∈ ball x₀ r, φ x 0 = x ∧
        ∀ t ∈ Ioo (-ε) ε, φ x t ∈ U ∧ HasDerivAt (φ x) (F (φ x t)) t := by
  induction n generalizing E with
  | zero =>
    obtain ⟨ε, hε, r, hr, φ, D, h⟩ := exists_flow_hasFDerivAt hU (by simpa using hF) hx₀
    refine ⟨ε, hε, r, hr, φ, ?_, fun x hx ↦ ⟨(h x hx).1, fun t ht ↦
      ⟨((h x hx).2.2 t ht).1, ((h x hx).2.2 t ht).2.1⟩⟩⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p hp
    exact ((h p.1 hp.1).2.2 p.2 hp.2).2.2.2.continuousAt.continuousWithinAt
  | succ n ih =>
    have hF' : ContDiffOn ℝ (n + 1 + 1) F U := by simpa using hF
    obtain ⟨ε₁, hε₁, r₁, hr₁, φ, D, h⟩ := exists_flow_hasFDerivAt hU (hF'.of_le le_add_self) hx₀
    -- the augmented system on `E × (E →L[ℝ] E)`
    set G : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      fun p ↦ (F p.1, (fderiv ℝ F p.1).comp p.2) with hG
    have hGU : IsOpen (U ×ˢ (univ : Set (E →L[ℝ] E))) := hU.prod isOpen_univ
    have hFst : ContDiffOn ℝ (n + 1) (fun p : E × (E →L[ℝ] E) ↦ F p.1) (U ×ˢ univ) :=
      ((hF'.of_le le_self_add).comp contDiff_fst.contDiffOn
        fun p (hp : p ∈ U ×ˢ (univ : Set (E →L[ℝ] E))) ↦ hp.1)
    have hFd : ContDiffOn ℝ (n + 1) (fderiv ℝ F) U := hF'.fderiv_of_isOpen hU le_rfl
    have hGc : ContDiffOn ℝ (n + 1) G (U ×ˢ univ) :=
      hFst.prodMk ((hFd.comp contDiff_fst.contDiffOn
        fun p (hp : p ∈ U ×ˢ (univ : Set (E →L[ℝ] E))) ↦ hp.1).clm_comp
        contDiff_snd.contDiffOn)
    obtain ⟨ε₂, hε₂, r₂, hr₂, Φ, hΦc, hΦ⟩ :=
      ih (E := E × (E →L[ℝ] E)) hGU hGc (x₀ := (x₀, ContinuousLinearMap.id ℝ E))
        ⟨hx₀, trivial⟩
    set ε := min ε₁ ε₂ with hε
    set r := min r₁ r₂ with hr
    have hεpos : 0 < ε := lt_min hε₁ hε₂
    have hrpos : 0 < r := lt_min hr₁ hr₂
    have hball₁ : ball x₀ r ⊆ ball x₀ r₁ := ball_subset_ball (min_le_left _ _)
    have hIoo₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := Ioo_subset_Ioo (by simp [hε]) (min_le_left _ _)
    have hIoo₂ : Ioo (-ε) ε ⊆ Ioo (-ε₂) ε₂ := Ioo_subset_Ioo (by simp [hε]) (min_le_right _ _)
    have hpair : ∀ x ∈ ball x₀ r, (x, ContinuousLinearMap.id ℝ E) ∈
        ball (x₀, ContinuousLinearMap.id ℝ E) r₂ := by
      intro x hx
      rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _)
    -- identification of the augmented flow
    have hident : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε,
        Φ (x, ContinuousLinearMap.id ℝ E) t = (φ x t, D x t) := by
      intro x hx t ht
      have hx₁ := hball₁ hx
      have heq := eqOn_Ioo_of_hasDerivAt hGU (hGc.of_le le_add_self)
        (α := fun τ ↦ (φ x τ, D x τ)) (β := Φ (x, ContinuousLinearMap.id ℝ E))
        (t₀ := 0) ⟨by linarith, hεpos⟩
        (fun τ hτ ↦ ⟨⟨((h x hx₁).2.2 τ (hIoo₁ hτ)).1, trivial⟩,
          ((h x hx₁).2.2 τ (hIoo₁ hτ)).2.1.prodMk ((h x hx₁).2.2 τ (hIoo₁ hτ)).2.2.1⟩)
        (fun τ hτ ↦ ((hΦ _ (hpair x hx)).2 τ (hIoo₂ hτ)).2)
        (by rw [(hΦ _ (hpair x hx)).1, (h x hx₁).1, (h x hx₁).2.1])
      exact (heq ht).symm
    set O : Set (E × ℝ) := ball x₀ r ×ˢ Ioo (-ε) ε with hO
    have hOopen : IsOpen O := isOpen_ball.prod isOpen_Ioo
    have hOsub : O ⊆ ball x₀ r₁ ×ˢ Ioo (-ε₁) ε₁ := prod_mono hball₁ hIoo₁
    -- the derivative of the flow is a `Cⁿ` expression in the augmented flow
    set B : E × (E →L[ℝ] E) → (E × ℝ →L[ℝ] E) := fun q ↦
      q.2.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F q.1) with hB
    set Ψ : E × ℝ → E × (E →L[ℝ] E) := fun p ↦ Φ (p.1, ContinuousLinearMap.id ℝ E) p.2 with hΨ
    have hBc : ContDiffOn ℝ n B (U ×ˢ univ) := by
      refine (contDiff_snd.clm_comp contDiff_const).contDiffOn.add ?_
      exact contDiffOn_const.smulRight ((hFst.of_le (by norm_cast; omega)))
    have hΨc : ContDiffOn ℝ n Ψ O := by
      refine hΦc.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn ?_
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact ⟨hpair x hx, hIoo₂ ht⟩
    have hΨU : MapsTo Ψ O (U ×ˢ univ) := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      simp only [hΨ, hident x hx t ht]
      exact ⟨((h x (hball₁ hx)).2.2 t (hIoo₁ ht)).1, trivial⟩
    have hfd : EqOn (fderiv ℝ (uncurry φ)) (B ∘ Ψ) O := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      rw [((h x (hball₁ hx)).2.2 t (hIoo₁ ht)).2.2.2.fderiv]
      simp only [comp_apply, hΨ, hident x hx t ht, hB]
    refine ⟨ε, hεpos, r, hrpos, φ, ?_, fun x hx ↦ ⟨(h x (hball₁ hx)).1, fun t ht ↦
      ⟨((h x (hball₁ hx)).2.2 t (hIoo₁ ht)).1, ((h x (hball₁ hx)).2.2 t (hIoo₁ ht)).2.1⟩⟩⟩
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hOopen]
    refine ⟨fun p hp ↦ ?_, fun hn ↦ by simp at hn, ?_⟩
    · exact ((h p.1 (hball₁ hp.1)).2.2 p.2 (hIoo₁ hp.2)).2.2.2.differentiableAt.differentiableWithinAt
    · exact (hBc.comp hΨc hΨU).congr hfd

/-- **Smoothness of every flow, finite `n`.** If `F` is `C^{n+1}` on the open set `U`, then every
flow `φ` of `F` on `V × (a, b)` (`V` open, `φ x t₀ = x` for some `t₀ ∈ (a, b)`, trajectories in
`U`) is `Cⁿ` on `V × (a, b)`. -/
theorem contDiffOn_flow_nat (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ (n + 1) F U)
    {V : Set E} (hV : IsOpen V) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {φ : E → ℝ → E}
    (hφ : ∀ x ∈ V, φ x t₀ = x ∧
      ∀ t ∈ Ioo a b, φ x t ∈ U ∧ HasDerivAt (φ x) (F (φ x t)) t) :
    ContDiffOn ℝ n (uncurry φ) (V ×ˢ Ioo a b) := by
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le le_add_self
  /- Propagation: smoothness of `φ · s'` at `x₁` for `s'` close to `s` gives joint smoothness at
  `(x₁, s)`, by composing with a local `Cⁿ` flow at `φ x₁ s`. -/
  have key : ∀ x₁ ∈ V, ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ s' ∈ Ioo a b, |s' - s| < δ →
      ContDiffAt ℝ n (fun x ↦ φ x s') x₁ → ContDiffAt ℝ n (uncurry φ) (x₁, s) := by
    intro x₁ hx₁ s hs
    obtain ⟨ε, hε, r, hr, θ, hθc, hθ⟩ :=
      exists_flow_contDiffOn_nat n hU hF ((hφ x₁ hx₁).2 s hs).1
    have hcont : ContinuousAt (φ x₁) s := ((hφ x₁ hx₁).2 s hs).2.continuousAt
    obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ s', |s' - s| < η → φ x₁ s' ∈ ball (φ x₁ s) r := by
      obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (ball_mem_nhds _ hr))
      exact ⟨η, hη, fun s' hs' ↦ hb (by rw [mem_ball, Real.dist_eq]; exact hs')⟩
    refine ⟨min η (ε / 2), by positivity, fun s' hs' hss' hc ↦ ?_⟩
    have hs'η : |s' - s| < η := lt_of_lt_of_le hss' (min_le_left _ _)
    have hs'ε : |s' - s| < ε / 2 := lt_of_lt_of_le hss' (min_le_right _ _)
    have hy₁ : φ x₁ s' ∈ ball (φ x₁ s) r := hηb s' hs'η
    have hev1 : ∀ᶠ x in 𝓝 x₁, x ∈ V ∧ φ x s' ∈ ball (φ x₁ s) r :=
      (show ∀ᶠ x in 𝓝 x₁, x ∈ V from hV.mem_nhds hx₁).and
        (hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hy₁))
    have hev2 : ∀ᶠ t in 𝓝 s, t ∈ Ioo a b ∧ t ∈ Ioo (s' - ε) (s' + ε) := by
      refine (show ∀ᶠ t in 𝓝 s, t ∈ Ioo a b from isOpen_Ioo.mem_nhds hs).and
        (isOpen_Ioo.mem_nhds ?_)
      rw [abs_lt] at hs'ε
      constructor <;> linarith
    have heq : uncurry φ =ᶠ[𝓝 (x₁, s)] uncurry θ ∘ fun p : E × ℝ ↦ (φ p.1 s', p.2 - s') := by
      rw [nhds_prod_eq]
      filter_upwards [hev1.prod_mk hev2] with ⟨x, t⟩ ⟨⟨hxV, hxb⟩, htI, htε⟩
      have hmem : ∀ τ ∈ Ioo (max a (s' - ε)) (min b (s' + ε)),
          τ ∈ Ioo a b ∧ τ - s' ∈ Ioo (-ε) ε := by
        intro τ hτ
        simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hτ
        exact ⟨⟨hτ.1.1, hτ.2.1⟩, ⟨by linarith [hτ.1.2], by linarith [hτ.2.2]⟩⟩
      have hs'I : s' ∈ Ioo (max a (s' - ε)) (min b (s' + ε)) := by
        simp only [mem_Ioo, max_lt_iff, lt_min_iff]
        exact ⟨⟨hs'.1, by linarith⟩, ⟨hs'.2, by linarith⟩⟩
      have htI' : t ∈ Ioo (max a (s' - ε)) (min b (s' + ε)) := by
        simp only [mem_Ioo, max_lt_iff, lt_min_iff]
        exact ⟨⟨htI.1, htε.1⟩, ⟨htI.2, htε.2⟩⟩
      have := eqOn_Ioo_of_hasDerivAt hU hF1 hs'I (α := φ x)
        (β := fun τ ↦ θ (φ x s') (τ - s'))
        (fun τ hτ ↦ (hφ x hxV).2 τ (hmem τ hτ).1)
        (fun τ hτ ↦ HasDerivAt.comp_sub_const τ s' ((hθ (φ x s') hxb).2 (τ - s') (hmem τ hτ).2).2)
        (by simp [(hθ (φ x s') hxb).1])
      show φ x t = θ (φ x s') (t - s')
      exact this htI'
    have hθat : ContDiffAt ℝ n (uncurry θ) (φ x₁ s', s - s') := by
      refine hθc.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy₁, ?_⟩)
      rw [abs_lt] at hs'ε
      constructor <;> linarith
    have hinner : ContDiffAt ℝ n (fun p : E × ℝ ↦ (φ p.1 s', p.2 - s')) (x₁, s) :=
      (hc.comp (x₁, s) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
    exact (hθat.comp (x₁, s) hinner).congr_of_eventuallyEq heq
  rintro ⟨x₁, s⟩ ⟨hx₁, hs⟩
  refine ContDiffAt.contDiffWithinAt (?_ : ContDiffAt ℝ n (uncurry φ) (x₁, s))
  set u : Set ℝ := {s | ContDiffAt ℝ n (uncurry φ) (x₁, s)} with hu_def
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hev := ContDiffAt.eventually (show ContDiffAt ℝ n (uncurry φ) (x₁, s) from hs)
      (by simp)
    exact (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hev
  have ht₀u : t₀ ∈ u := by
    obtain ⟨δ, hδ, hδk⟩ := key x₁ hx₁ t₀ ht₀
    refine hδk t₀ ht₀ (by simpa using hδ) ?_
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hx₁] with x hx using (hφ x hx).1
  have hsub : Ioo a b ⊆ u := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hu ⟨t₀, ht₀, ht₀u⟩ ?_
    rintro s ⟨hsc, hs⟩
    obtain ⟨δ, hδ, hδk⟩ := key x₁ hx₁ s hs
    obtain ⟨s', ⟨hs'I, hs'b⟩, hs'u⟩ := mem_closure_iff.1 hsc (Ioo a b ∩ ball s δ)
      (isOpen_Ioo.inter isOpen_ball) ⟨hs, mem_ball_self hδ⟩
    refine hδk s' hs'I (by rw [← Real.dist_eq]; exact hs'b) ?_
    exact (show ContDiffAt ℝ n (uncurry φ) (x₁, s') from hs'u).comp x₁
      (contDiffAt_id.prodMk contDiffAt_const)
  exact hsub hs

/-- **Smoothness of every flow.** If `F` is `C^{n+1}` on the open set `U` (`n : ℕ∞`, including
`n = ∞`), then every flow `φ` of `F` on `V × (a, b)` (`V` open, `φ x t₀ = x` for some
`t₀ ∈ (a, b)`, trajectories in `U`) is `Cⁿ` jointly in `(x, t)` on `V × (a, b)`. -/
theorem contDiffOn_flow {n : ℕ∞} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ (n + 1) F U)
    {V : Set E} (hV : IsOpen V) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {φ : E → ℝ → E}
    (hφ : ∀ x ∈ V, φ x t₀ = x ∧
      ∀ t ∈ Ioo a b, φ x t ∈ U ∧ HasDerivAt (φ x) (F (φ x t)) t) :
    ContDiffOn ℝ n (uncurry φ) (V ×ˢ Ioo a b) := by
  induction n using ENat.recTopCoe with
  | top =>
    rw [contDiffOn_infty]
    intro k
    refine contDiffOn_flow_nat k hU (hF.of_le ?_) hV ht₀ hφ
    gcongr
    exact_mod_cast le_top
  | coe k => exact contDiffOn_flow_nat k hU (by simpa using hF) hV ht₀ hφ

/-- **Existence of a `Cⁿ` local flow** near `(x₀, t₀)` (`n : ℕ∞`, including `n = ∞`), for `F` of
class `C^{n+1}` on an open set `U ∋ x₀`. -/
theorem exists_contDiffOn_flow {n : ℕ∞} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ (n + 1) F U)
    {x₀ : E} (hx₀ : x₀ ∈ U) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ φ : E → ℝ → E,
      ContDiffOn ℝ n (uncurry φ) (ball x₀ r ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
      ∀ x ∈ ball x₀ r, φ x t₀ = x ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), φ x t ∈ U ∧ HasDerivAt (φ x) (F (φ x t)) t := by
  obtain ⟨ε, hε, r, hr, φ₀, D, h⟩ := exists_flow_hasFDerivAt hU (hF.of_le le_add_self) hx₀
  have hφ : ∀ x ∈ ball x₀ r, (fun t ↦ φ₀ x (t - t₀)) t₀ = x ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), (fun t ↦ φ₀ x (t - t₀)) t ∈ U ∧
        HasDerivAt (fun t ↦ φ₀ x (t - t₀)) (F ((fun t ↦ φ₀ x (t - t₀)) t)) t := by
    intro x hx
    refine ⟨by simpa using (h x hx).1, fun t ht ↦ ?_⟩
    have ht' : t - t₀ ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨((h x hx).2.2 _ ht').1,
      HasDerivAt.comp_sub_const t t₀ ((h x hx).2.2 _ ht').2.1⟩
  refine ⟨ε, hε, r, hr, fun x t ↦ φ₀ x (t - t₀), ?_, hφ⟩
  exact contDiffOn_flow hU hF isOpen_ball ⟨by linarith, by linarith⟩ hφ

/-- **Existence of a `Cⁿ` local flow, pointwise hypothesis** (finite `n`): if `F` is `C^{n+1}`
at `x₀`, there is a local flow near `(x₀, t₀)` which is `Cⁿ` on a product neighbourhood. -/
theorem exists_contDiffOn_flow_of_contDiffAt {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {x₀ : E} (hF : ContDiffAt ℝ (n + 1) F x₀)
    (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ φ : E → ℝ → E,
      ContDiffOn ℝ n (uncurry φ) (ball x₀ r ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
      ∀ x ∈ ball x₀ r, φ x t₀ = x ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (φ x) (F (φ x t)) t := by
  obtain ⟨u, hu, hFu⟩ := hF.contDiffOn (m := n + 1) le_rfl (by simp)
  obtain ⟨ε, hε, r, hr, φ, hφc, hφ⟩ := exists_contDiffOn_flow (n := (n : ℕ∞)) isOpen_interior
    (by simpa using hFu.mono interior_subset) (mem_interior_iff_mem_nhds.2 hu) t₀
  exact ⟨ε, hε, r, hr, φ, by simpa using hφc,
    fun x hx ↦ ⟨(hφ x hx).1, fun t ht ↦ ((hφ x hx).2 t ht).2⟩⟩

/-- **Parametric form.** For `f : P × E → E` of class `C^{n+1}` on the open set `W`, every family
`φ q` (`q = (p, x) ∈ V`, `V` open) of solutions of `y' = f (p, y)` on `(a, b)` with `φ q t₀ = x`
and `(p, φ q t) ∈ W` is `Cⁿ` jointly in `(q, t)` on `V × (a, b)`. -/
theorem contDiffOn_flow_param {n : ℕ∞} {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : P × E → E} {W : Set (P × E)} (hW : IsOpen W) (hf : ContDiffOn ℝ (n + 1) f W)
    {V : Set (P × E)} (hV : IsOpen V) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {φ : P × E → ℝ → E}
    (hφ : ∀ q ∈ V, φ q t₀ = q.2 ∧
      ∀ t ∈ Ioo a b, (q.1, φ q t) ∈ W ∧ HasDerivAt (φ q) (f (q.1, φ q t)) t) :
    ContDiffOn ℝ n (uncurry φ) (V ×ˢ Ioo a b) := by
  set G : P × E → P × E := fun q ↦ (0, f q) with hG
  have hGc : ContDiffOn ℝ (n + 1) G W := contDiffOn_const.prodMk hf
  have hψ : ∀ q ∈ V, (fun t ↦ (q.1, φ q t)) t₀ = q ∧ ∀ t ∈ Ioo a b,
      (fun t ↦ (q.1, φ q t)) t ∈ W ∧
        HasDerivAt (fun t ↦ (q.1, φ q t)) (G ((fun t ↦ (q.1, φ q t)) t)) t := by
    intro q hq
    refine ⟨by simp [(hφ q hq).1], fun t ht ↦ ⟨((hφ q hq).2 t ht).1, ?_⟩⟩
    exact (hasDerivAt_const t q.1).prodMk ((hφ q hq).2 t ht).2
  have := contDiffOn_flow (φ := fun q t ↦ (q.1, φ q t)) hW hGc hV ht₀ hψ
  exact contDiff_snd.comp_contDiffOn this

/-- **Second-order form** (geodesic-type equations). For `F : E × E → E` of class `C^{n+1}` on the
open set `U`, every family of solutions `(c q, c' q)` of `c'' = F (c, c')` on `(a, b)` with
initial data `(c q t₀, c' q t₀) = q` (`q ∈ V`, `V` open) and `(c q t, c' q t) ∈ U` depends
`Cⁿ`-smoothly on `(q, t) ∈ V × (a, b)`. -/
theorem contDiffOn_secondOrder_flow {n : ℕ∞} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E × E → E} {U : Set (E × E)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (n + 1) F U) {V : Set (E × E)} (hV : IsOpen V) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) {c c' : E × E → ℝ → E}
    (hc : ∀ q ∈ V, c q t₀ = q.1 ∧ c' q t₀ = q.2 ∧ ∀ t ∈ Ioo a b, (c q t, c' q t) ∈ U ∧
      HasDerivAt (c q) (c' q t) t ∧ HasDerivAt (c' q) (F (c q t, c' q t)) t) :
    ContDiffOn ℝ n (fun p : (E × E) × ℝ ↦ (c p.1 p.2, c' p.1 p.2)) (V ×ˢ Ioo a b) := by
  have hGc : ContDiffOn ℝ (n + 1) (secondOrderField F) U := contDiffOn_snd.prodMk hF
  have hψ : ∀ q ∈ V, (fun t ↦ (c q t, c' q t)) t₀ = q ∧ ∀ t ∈ Ioo a b,
      (fun t ↦ (c q t, c' q t)) t ∈ U ∧ HasDerivAt (fun t ↦ (c q t, c' q t))
        (secondOrderField F ((fun t ↦ (c q t, c' q t)) t)) t := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hc q hq
    refine ⟨by simp [h1, h2], fun t ht ↦ ⟨(h3 t ht).1, ?_⟩⟩
    exact (h3 t ht).2.1.prodMk (h3 t ht).2.2
  exact contDiffOn_flow (φ := fun q t ↦ (c q t, c' q t)) hU hGc hV ht₀ hψ

end IntermediateCurvature
