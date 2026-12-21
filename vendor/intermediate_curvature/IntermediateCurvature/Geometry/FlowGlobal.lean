module

public import IntermediateCurvature.Geometry.FlowChart

/-!
# Global flows of compactly supported smooth vector fields

Let `M` be a Hausdorff manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional, no boundary) and
`V` a smooth vector field vanishing outside a compact set `K`.

* `IsFlow V Φ`: `Φ : ℝ → M → M` is a global flow of `V`: `Φ 0 = id`, the group law
  `Φ (s + t) = Φ s ∘ Φ t`, every `t ↦ Φ t x` is a global integral curve of `V`, and `Φ` is smooth
  jointly in `(t, x)`.
* `exists_isFlow`: such a flow exists (completeness of compactly supported fields; uniform
  existence time from the smooth chart flows `exists_chartFlow` and compactness of `K`;
  Mathlib's `exists_isMIntegralCurve_of_isMIntegralCurveOn`).
* Smoothness is proved by uniqueness of integral curves:
  near each point `Φ` coincides with a chart flow for `|t| < ε` (uniform `ε`), so each `Φ t` with
  `|t| < ε` is smooth; then `Φ t = (Φ (t/N))^N`, and joint smoothness at `(t₀, x₀)` follows from
  `Φ (t, x) = Φ (t - t₀, Φ t₀ x)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **Global flow** of a vector field `V`: group law, integral curves and joint smoothness. -/
structure IsFlow (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) (Φ : ℝ → M → M) : Prop where
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  curve : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) V
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2)

namespace IsFlow

variable {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

theorem continuous (hΦ : IsFlow V Φ) : Continuous fun p : ℝ × M ↦ Φ p.1 p.2 :=
  hΦ.smooth.continuous

theorem contMDiff_apply (hΦ : IsFlow V Φ) (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ t) :=
  hΦ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem contMDiff_curve (hΦ : IsFlow V Φ) (x : M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t ↦ Φ t x) :=
  hΦ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

theorem neg_apply (hΦ : IsFlow V Φ) (t : ℝ) (x : M) : Φ (-t) (Φ t x) = x := by
  rw [← hΦ.add, neg_add_cancel, hΦ.zero]

theorem apply_neg (hΦ : IsFlow V Φ) (t : ℝ) (x : M) : Φ t (Φ (-t) x) = x := by
  simpa using hΦ.neg_apply (-t) x

/-- Each time-`t` map is a homeomorphism, with inverse the time-`(-t)` map. -/
def toHomeomorph (hΦ : IsFlow V Φ) (t : ℝ) : M ≃ₜ M where
  toFun := Φ t
  invFun := Φ (-t)
  left_inv := hΦ.neg_apply t
  right_inv := hΦ.apply_neg t
  continuous_toFun := (hΦ.contMDiff_apply t).continuous
  continuous_invFun := (hΦ.contMDiff_apply (-t)).continuous

theorem hasMFDerivAt (hΦ : IsFlow V Φ) (t : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))) :=
  hΦ.curve x t

end IsFlow

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Uniform positive lower bound for finitely many positive reals. -/
lemma exists_pos_forall_le_finset {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, 0 < ε i) : ∃ δ > (0 : ℝ), ∀ i ∈ s, δ ≤ ε i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun i hi ↦ hε i (Finset.mem_insert_of_mem hi)
    refine ⟨min (ε a) δ, lt_min (hε a (Finset.mem_insert_self a s)) hδ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi)

/-- **Uniform smooth local flows near a compact set.** -/
theorem exists_uniform_chartFlow {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hV : CMDiff ∞ (T% V))
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ x₀ ∈ K, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ ψ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ ψ p.1 p.2)
        (Ioo (-ε) ε ×ˢ W) ∧
      ∀ x ∈ W, ψ 0 x = x ∧ IsMIntegralCurveOn (fun t ↦ ψ t x) V (Ioo (-ε) ε) := by
  choose ε hε W hWo hxW ψ hψ hψc using exists_chartFlow hV
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : M ↦ W x) (fun x ↦ hWo x)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxW x⟩)
  obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_finset t ε (fun i _ ↦ hε i)
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨i, hi, hx₀i⟩ := mem_iUnion₂.1 (ht hx₀)
  have hsub : Ioo (-δ) δ ⊆ Ioo (-ε i) (ε i) :=
    Ioo_subset_Ioo (neg_le_neg (hle i hi)) (hle i hi)
  refine ⟨W i, hWo i, hx₀i, ψ i, (hψ i).mono (prod_mono hsub subset_rfl), fun x hx ↦
    ⟨(hψc i x hx).1, (hψc i x hx).2.mono hsub⟩⟩

variable [T2Space M] {V : Π x : M, TangentSpace 𝓘(ℝ, E) x}

/-- **Completeness.** A smooth vector field vanishing outside a compact set has a global
integral curve through every point. -/
theorem exists_isMIntegralCurve_of_isCompact (hV : CMDiff ∞ (T% V)) {K : Set M}
    (hK : IsCompact K) (hVK : ∀ x ∉ K, V x = 0) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V := by
  obtain ⟨ε, hε, h⟩ := exists_uniform_chartFlow hV hK
  have hV1 : CMDiff 1 (T% V) := hV.of_le (by exact_mod_cast le_top)
  refine exists_isMIntegralCurve_of_isMIntegralCurveOn hV1 hε (fun y ↦ ?_) x
  by_cases hy : y ∈ K
  · obtain ⟨W, -, hyW, ψ, -, hψ⟩ := h y hy
    exact ⟨fun t ↦ ψ t y, (hψ y hyW).1, (hψ y hyW).2⟩
  · exact ⟨fun _ ↦ y, rfl, (isMIntegralCurve_const (hVK y hy)).isMIntegralCurveOn _⟩

/-- **Existence of the global smooth flow** of a compactly supported smooth vector field. -/
theorem exists_isFlow (hV : CMDiff ∞ (T% V)) {K : Set M} (hK : IsCompact K)
    (hVK : ∀ x ∉ K, V x = 0) : ∃ Φ : ℝ → M → M, IsFlow V Φ := by
  have hV1 : CMDiff 1 (T% V) := hV.of_le (by exact_mod_cast le_top)
  choose γ hγ0 hγ using exists_isMIntegralCurve_of_isCompact hV hK hVK
  set Φ : ℝ → M → M := fun t x ↦ γ x t with hΦ
  have hzero : ∀ x, Φ 0 x = x := hγ0
  have hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x) := by
    intro s t x
    have h1 : IsMIntegralCurve (fun s ↦ Φ (s + t) x) V := (hγ x).comp_add t
    have := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV1 h1 (hγ (Φ t x))
      (by simp [Φ, hγ0])
    exact congrFun this s
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_chartFlow hV hK
  -- local joint smoothness, uniform time `ε`
  have hA : ∀ y, ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M ↦ Φ p.1 p.2) (Ioo (-ε) ε ×ˢ W) := by
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨W, hWo, hyW, ψ, hψs, hψ⟩ := hloc y hy
      refine ⟨W, hWo, hyW, hψs.congr fun p hp ↦ ?_⟩
      exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
        ⟨by linarith, hε⟩ hV1 ((hγ p.2).isMIntegralCurveOn _) (hψ p.2 hp.2).2
        (by simp [hγ0, (hψ p.2 hp.2).1]) hp.1
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl, hy, ?_⟩
      have hconst : ∀ x ∉ K, ∀ t, Φ t x = x := fun x hx t ↦ congrFun
        (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV1 (hγ x)
          (isMIntegralCurve_const (hVK x hx)) (hzero x)) t
      exact contMDiffOn_snd.congr fun p hp ↦ hconst p.2 hp.2 p.1
  -- each `Φ t` with `|t| < ε` is smooth
  have hB : ∀ t ∈ Ioo (-ε) ε, CMDiff ∞ (Φ t) := by
    intro t ht y
    obtain ⟨W, hWo, hyW, hs⟩ := hA y
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) (t, y) :=
      hs.contMDiffAt ((isOpen_Ioo.prod hWo).mem_nhds ⟨ht, hyW⟩)
    exact hat.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  -- every `Φ t` is smooth: `Φ t = (Φ (t / N))^N`
  have hC : ∀ t, CMDiff ∞ (Φ t) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (|t| / ε)
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have ha : t / N ∈ Ioo (-ε) ε := by
      rw [mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hε] at hN
      linarith
    have key : ∀ k : ℕ, CMDiff ∞ (Φ (k * (t / N))) := by
      intro k
      induction k with
      | zero =>
        have h0 : Φ ((0 : ℕ) * (t / N)) = id := by
          funext x; simp [hzero]
        rw [h0]; exact contMDiff_id
      | succ k ih =>
        have h1 : Φ ((k + 1 : ℕ) * (t / N)) = Φ (t / N) ∘ Φ (k * (t / N)) := by
          funext x
          rw [comp_apply, ← hadd]
          congr 1; push_cast; ring
        rw [h1]; exact (hB _ ha).comp ih
    have := key N
    rwa [mul_div_cancel₀ t hN0.ne'] at this
  refine ⟨Φ, hzero, hadd, hγ, ?_⟩
  rintro ⟨t₀, y₀⟩
  obtain ⟨W, hWo, hzW, hs⟩ := hA (Φ t₀ y₀)
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2)
      (0, Φ t₀ y₀) :=
    hs.contMDiffAt ((isOpen_Ioo.prod hWo).mem_nhds ⟨⟨by linarith, hε⟩, hzW⟩)
  have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M ↦ (p.1 - t₀, Φ t₀ p.2)) (t₀, y₀) :=
    (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp _ contMDiffAt_fst).prodMk
      ((hC t₀).comp contMDiff_snd (t₀, y₀))
  have e : (fun p : ℝ × M ↦ (p.1 - t₀, Φ t₀ p.2)) (t₀, y₀) = (0, Φ t₀ y₀) := by simp
  rw [← e] at hat
  refine (hat.comp (t₀, y₀) hg).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  show Φ p.1 p.2 = Φ (p.1 - t₀) (Φ t₀ p.2)
  rw [← hadd, sub_add_cancel]

end IntermediateCurvature
