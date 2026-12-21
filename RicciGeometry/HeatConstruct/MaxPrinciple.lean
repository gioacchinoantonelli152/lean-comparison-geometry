module

public import RicciGeometry.Heat.SpaceTime
public import RicciGeometry.Heat.HeatKernel
public import RicciGeometry.Heat.LiYauLocalPoint

/-!
# Weak parabolic maximum principle on a closed manifold (heat-kernel construction)

* `heatMax_rlap_nonneg_of_isMinOn`: at a spatial minimum point of a `C²` function, `Δ ≥ 0`;
* `heatMax_nonneg`: **weak maximum principle**. Let `M` be compact, `u : M → ℝ → ℝ` continuous on
  `M × [0,T]`, `C²` in `x` and differentiable in `t` for `t ∈ (0,T]` with `∂_t u = Δ u`
  (`HasDerivAt`, as in `IsFundamentalSolution.heat`). If `u(·,0) ≥ 0` then `u ≥ 0` on `M × [0,T]`.

Proof: `v = u + ε t` has a negative minimum on the compact `M × [0,T]` at some `(x₀,t₀)`, `t₀ > 0`;
there `∂_t v ≤ 0` (one-sided) and `Δ v ≥ 0`, contradicting `∂_t v - Δ v = ε`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- At a local minimum point of a `C²` function the Laplacian is nonnegative. -/
theorem heatMax_rlap_nonneg_of_isLocalMin {f : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ rlap (𝔼 n) f x := by
  have hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ (-1 : ℝ) * f z + (-0 : ℝ)) x :=
    (contMDiffAt_const.mul hf).add contMDiffAt_const
  have hmax : IsLocalMax (fun z ↦ (-1 : ℝ) * f z + (-0 : ℝ)) x := by
    filter_upwards [hmin] with z hz
    linarith
  have h := rlap_nonpos_of_isLocalMax hg hmax
  have hc : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ (-1 : ℝ) * f z) x :=
    contMDiffAt_const.mul hf
  have e1 := rlap_add_const_of_contMDiffAt (n := n) (-0 : ℝ) hc
  have e2 := rlap_const_mul_apply (n := n) (-1 : ℝ) hf
  rw [e1, e2] at h
  linarith

/-- **Weak parabolic maximum principle** on a compact manifold. -/
theorem heatMax_nonneg [CompactSpace M] {u : M → ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn (fun q : M × ℝ ↦ u q.1 q.2) (univ ×ˢ Icc 0 T))
    (hsm : ∀ t ∈ Ioc 0 T, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ u z t))
    (hheat : ∀ x, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s ↦ u x s) (rlap (𝔼 n) (fun z ↦ u z t) x) t)
    (h0 : ∀ x, 0 ≤ u x 0) : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  intro x1 t1 ht1
  by_contra hneg
  rw [not_le] at hneg
  have ht1pos : 0 < t1 := by
    rcases ht1.1.eq_or_lt with h | h
    · subst h; exact absurd (h0 x1) (not_le.2 hneg)
    · exact h
  set ε : ℝ := -u x1 t1 / (2 * t1) with hε
  have hεpos : 0 < ε := by rw [hε]; apply div_pos <;> linarith
  have hεt1 : ε * t1 = -u x1 t1 / 2 := by rw [hε]; field_simp
  set v : M × ℝ → ℝ := fun q ↦ u q.1 q.2 + ε * q.2 with hv
  have hK : IsCompact ((univ : Set M) ×ˢ Icc (0 : ℝ) T) := isCompact_univ.prod isCompact_Icc
  have hvc : ContinuousOn v ((univ : Set M) ×ˢ Icc (0 : ℝ) T) :=
    hcont.add (continuousOn_const.mul continuous_snd.continuousOn)
  obtain ⟨⟨x0, t0⟩, hmem, hmin⟩ :=
    hK.exists_isMinOn ⟨(x1, t1), mem_univ _, ht1⟩ hvc
  have hmin' : ∀ q ∈ (univ : Set M) ×ˢ Icc (0 : ℝ) T, v (x0, t0) ≤ v q := fun q hq ↦ hmin hq
  have hv1 : v (x0, t0) < 0 := by
    have := hmin' (x1, t1) ⟨mem_univ _, ht1⟩
    simp only [hv] at this ⊢
    linarith
  have ht0 : t0 ∈ Icc 0 T := hmem.2
  have ht0pos : 0 < t0 := by
    rcases ht0.1.eq_or_lt with h | h
    · rw [← h] at hv1
      simp only [hv] at hv1
      linarith [h0 x0]
    · exact h
  have ht0' : t0 ∈ Ioc 0 T := ⟨ht0pos, ht0.2⟩
  have hsmx := (hsm t0 ht0').contMDiffAt (x := x0)
  -- space
  have hlocal : IsLocalMin (fun z ↦ u z t0 + ε * t0) x0 :=
    Filter.Eventually.of_forall fun z ↦ hmin' (z, t0) ⟨mem_univ _, ht0⟩
  have hlap : 0 ≤ rlap (𝔼 n) (fun z ↦ u z t0 + ε * t0) x0 :=
    heatMax_rlap_nonneg_of_isLocalMin (hsmx.add contMDiffAt_const) hlocal
  rw [rlap_add_const_of_contMDiffAt _ hsmx] at hlap
  -- time
  have hd : HasDerivAt (fun s ↦ -(u x0 s + ε * s))
      (-(rlap (𝔼 n) (fun z ↦ u z t0) x0 + ε)) t0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ ε * s) ε t0 := by
      simpa using (hasDerivAt_id t0).const_mul ε
    exact ((hheat x0 t0 ht0').add h2).neg
  have hmaxt : ∀ s ∈ Ioc 0 t0, -(u x0 s + ε * s) ≤ -(u x0 t0 + ε * t0) := by
    intro s hs
    have := hmin' (x0, s) ⟨mem_univ _, hs.1.le, hs.2.trans ht0.2⟩
    simp only [hv] at this
    linarith
  have := nonneg_of_hasDerivAt_of_isMaxOn_Ioc ht0pos hd hmaxt
  linarith

end RicciGeometry
