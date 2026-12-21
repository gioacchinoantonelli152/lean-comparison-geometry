module

public import RicciGeometry.BV.JoiningCutoff
public import RicciGeometry.BV.Subadditive
public import RicciGeometry.BV.GradientBound

/-!
# Disjoint additivity of `|Df|`

* `isLipApprox_mono`, `locallyLipschitzOn_of_eventuallyEq`: restriction of admissible sequences and
  local Lipschitz continuity from an eventual equality with a function locally Lipschitz on an open set;
* `tvOpen_union_of_disjoint`: for disjoint open `A`, `B`, `|Df|(A ∪ B) = |Df|(A) + |Df|(B)`.

Reading: `M` is connected (needed for `exists_isLipApprox_tendsto`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Basic

variable {M : Type u} [EMetricSpace M] [MeasurableSpace M] {μ : Measure M} {f : M → ℝ} {A B : Set M}

/-- Admissibility on `B` implies admissibility on a subset `A ⊆ B`. -/
theorem isLipApprox_mono {u : ℕ → M → ℝ} (h : IsLipApprox μ f B u) (hAB : A ⊆ B) :
    IsLipApprox μ f A u :=
  ⟨fun k ↦ (h.1 k).mono hAB, fun K hK hKc ↦ h.2 K (hK.trans hAB) hKc⟩

/-- Local Lipschitz continuity at a point of an open set `A` is stable under eventual equality:
if `u` is locally Lipschitz on the open set `A`, `x ∈ A` and `g = u` near `x`, then `g` is Lipschitz on a
neighbourhood of `x` (within any set `S`). -/
theorem exists_lipschitzOnWith_of_eventuallyEq {S : Set M} {g u : M → ℝ} (hA : IsOpen A)
    (hu : LocallyLipschitzOn A u) {x : M} (hx : x ∈ A) (h : g =ᶠ[𝓝 x] u) :
    ∃ K : ℝ≥0, ∃ t ∈ 𝓝[S] x, LipschitzOnWith K g t := by
  obtain ⟨K, t, ht, hl⟩ := hu hx
  rw [hA.nhdsWithin_eq hx] at ht
  refine ⟨K, t ∩ {y | g y = u y}, mem_nhdsWithin_of_mem_nhds (inter_mem ht h), ?_⟩
  intro y hy z hz
  rw [hy.2, hz.2]
  exact hl hy.1 hz.1

/-- Superadditivity of `liminf` in `ℝ≥0∞`. -/
theorem ennreal_le_liminf_add {u v : ℕ → ℝ≥0∞} :
    liminf u atTop + liminf v atTop ≤ liminf (u + v) atTop := by
  refine le_of_forall_lt fun c hc ↦ ?_
  by_cases hA : liminf u atTop = 0
  · rw [hA, zero_add] at hc
    exact hc.trans_le (liminf_le_liminf (Eventually.of_forall fun k ↦ le_add_self))
  by_cases hB : liminf v atTop = 0
  · rw [hB, add_zero] at hc
    exact hc.trans_le (liminf_le_liminf (Eventually.of_forall fun k ↦ le_self_add))
  obtain ⟨y, hy, z, hz, hcyz⟩ := ENNReal.exists_lt_add_of_lt_add hc hA hB
  refine hcyz.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_lt_of_lt_liminf hy, eventually_lt_of_lt_liminf hz] with k h1 h2
  exact add_le_add h1.le h2.le

end Basic

section Disjoint

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {f : M → ℝ} {A B : Set M}

/-- **Disjoint additivity**: for disjoint open sets `A`, `B`,
`|Df|(A ∪ B) = |Df|(A) + |Df|(B)`. -/
theorem tvOpen_union_of_disjoint (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) :
    tvOpen n μ f (A ∪ B) = tvOpen n μ f A + tvOpen n μ f B := by
  classical
  refine le_antisymm ?_ ?_
  swap
  · refine le_iInf₂ fun u hu ↦ ?_
    have hA' := isLipApprox_mono hu (subset_union_left (t := B))
    have hB' := isLipApprox_mono hu (subset_union_right (s := A))
    refine (add_le_add (tvOpen_le_of_isLipApprox hA') (tvOpen_le_of_isLipApprox hB')).trans ?_
    refine le_trans ennreal_le_liminf_add (le_of_eq ?_)
    refine liminf_congr (Eventually.of_forall fun k ↦ ?_)
    simp only [Pi.add_apply]
    rw [lintegral_union hB.measurableSet hAB]
  by_cases hfin : tvOpen n μ f A = ⊤ ∨ tvOpen n μ f B = ⊤
  · rcases hfin with h | h <;> simp [h]
  rw [not_or] at hfin
  obtain ⟨u, hu, hut⟩ := exists_isLipApprox_tendsto (n := n) hA (lt_top_iff_ne_top.2 hfin.1)
  obtain ⟨v, hv, hvt⟩ := exists_isLipApprox_tendsto (n := n) hB (lt_top_iff_ne_top.2 hfin.2)
  set g : ℕ → M → ℝ := fun k ↦ A.piecewise (u k) (v k) with hg
  have hgA : ∀ k, ∀ x ∈ A, g k =ᶠ[𝓝 x] u k := fun k x hx ↦
    eventuallyEq_of_mem (hA.mem_nhds hx) fun y hy ↦ piecewise_eq_of_mem _ _ _ hy
  have hgB : ∀ k, ∀ x ∈ B, g k =ᶠ[𝓝 x] v k := fun k x hx ↦
    eventuallyEq_of_mem (hB.mem_nhds hx) fun y hy ↦
      piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAB hy)
  have happrox : IsLipApprox μ f (A ∪ B) g := by
    refine ⟨fun k x hx ↦ ?_, fun C hCA hC ↦ ?_⟩
    · rcases hx with hx | hx
      · exact exists_lipschitzOnWith_of_eventuallyEq hA (hu.1 k) hx (hgA k x hx)
      · exact exists_lipschitzOnWith_of_eventuallyEq hB (hv.1 k) hx (hgB k x hx)
    · have hCA' : IsCompact (C ∩ A) := by
        have : C ∩ A = C \ B := by
          ext x
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, disjoint_left.1 hAB h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
          exact (hCA h1).resolve_right h2
        rw [this]; exact hC.diff hB
      have hCB' : IsCompact (C ∩ B) := by
        have : C ∩ B = C \ A := by
          ext x
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, disjoint_right.1 hAB h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
          exact (hCA h1).resolve_left h2
        rw [this]; exact hC.diff hA
      have hsplit : C = (C ∩ A) ∪ (C ∩ B) := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (·.1) (·.1)⟩
        rcases hCA hx with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      have hdisj : Disjoint (C ∩ A) (C ∩ B) := hAB.mono inter_subset_right inter_subset_right
      have hlim := (hu.2 (C ∩ A) inter_subset_right hCA').add (hv.2 (C ∩ B) inter_subset_right hCB')
      rw [add_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) fun k ↦ ?_
      have hu := lintegral_union (μ := μ) (f := fun x ↦ ‖g k x - f x‖ₑ) hCB'.measurableSet hdisj
      rw [← hsplit] at hu
      rw [hu]
      refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
      · refine setLIntegral_congr_fun hCA'.measurableSet fun x hx ↦ ?_
        simp [hg, piecewise_eq_of_mem _ _ _ hx.2]
      · refine setLIntegral_congr_fun hCB'.measurableSet fun x hx ↦ ?_
        simp [hg, piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAB hx.2)]
  have henergy : ∀ k, ∫⁻ x in A ∪ B, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (g k) x‖ ∂μ =
      ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ +
        ∫⁻ x in B, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (v k) x‖ ∂μ := fun k ↦ by
    rw [lintegral_union hB.measurableSet hAB]
    congr 1
    · exact setLIntegral_congr_fun hA.measurableSet fun x hx ↦ by rw [rgrad_congr (hgA k x hx)]
    · exact setLIntegral_congr_fun hB.measurableSet fun x hx ↦ by rw [rgrad_congr (hgB k x hx)]
  have htend := hut.add hvt
  refine (tvOpen_le_of_isLipApprox happrox).trans (le_of_eq ?_)
  simp only [henergy]
  exact htend.liminf_eq

end Disjoint

end RicciGeometry
