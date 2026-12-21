module

public import RicciGeometry.Curvature.Sectional
public import IntermediateCurvature.Analysis.Prop31
public import IntermediateCurvature.Analysis.DualFrame

/-!
# Lemma 7.7(A), support: local boundedness of the sectional curvature

For `p ∈ M` (connected) there are `C` and a neighbourhood `U` of `p` with
`|sect_y(v ∧ w)| ≤ C |v|² |w|²` for all `y ∈ U`, `v, w ∈ T_yM`
(`exists_abs_sect_le`).

Proof: cut off the coordinate frame `E_a` near `p` to globally smooth fields `X_a`
(`exists_smooth_fields_eventuallyEq_frame`); `⟪R(X_a, X_b) X_c, X_d⟫` is continuous
(`IntermediateCurvature.continuous_inner_curvField_of`) and equals the frame components of
`R` near `p`; the coefficients of `v, w` in the frame are bounded by `D |v|` near `p`
(continuity of `⟪E^a, E^a⟫`), and `sect = Σ_{abcd} v^a w^b w^c v^d R_{abcd}` by multilinearity.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- Multilinear expansion of `⟪T(v, w, w), v⟫` in a family `A`. -/
lemma inner_expand (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (A : ι → V) (α β : ι → ℝ) :
    ⟪T (∑ a, α a • A a) (∑ b, β b • A b) (∑ c, β c • A c), ∑ d, α d • A d⟫ =
      ∑ d, ∑ c, ∑ b, ∑ a, α a * β b * β c * α d * ⟪T (A a) (A b) (A c), A d⟫ := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

lemma abs_sum_le_card_mul {g : ι → ℝ} {K : ℝ} (h : ∀ a, |g a| ≤ K) :
    |∑ a, g a| ≤ Fintype.card ι * K :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun a ↦ |g a|) K fun a _ ↦ h a

lemma abs_sum4_le {f : ι → ι → ι → ι → ℝ} {K : ℝ} (h : ∀ a b c d, |f a b c d| ≤ K) :
    |∑ a, ∑ b, ∑ c, ∑ d, f a b c d| ≤
      Fintype.card ι * (Fintype.card ι * (Fintype.card ι * (Fintype.card ι * K))) :=
  abs_sum_le_card_mul fun a ↦ (abs_sum_le_card_mul fun b ↦ (abs_sum_le_card_mul fun c ↦
    abs_sum_le_card_mul fun d ↦ h a b c d).trans (by gcongr)).trans (by gcongr)

end Algebra

section Manifold

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]

/-- **Global smooth fields agreeing with the coordinate frame near `p`.** -/
theorem exists_smooth_fields_eventuallyEq_frame [ConnectedSpace M] (p : M) :
    ∃ X : Fin (Module.finrank ℝ (𝔼 (m + 1))) → Π y : M, TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y,
      (∀ a, CMDiff 2 (T% (X a))) ∧
        ∀ᶠ y in 𝓝 p, ∀ a, X a y = frameF (𝔼 (m + 1)) p a y := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set O := (frameTriv (𝔼 (m + 1)) p).baseSet with hOdef
  have hO : IsOpen O := (frameTriv (𝔼 (m + 1)) p).open_baseSet
  have hpO : ({p} : Set M) ⊆ O := Set.singleton_subset_iff.2 (mem_frameTriv_baseSet (E := 𝔼 (m + 1)) p)
  obtain ⟨V, hVo, hpV, hVO, hVc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hO hpO
  obtain ⟨W, hWo, hpW, hWV, -⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hVo hpV
  obtain ⟨ψ, hψ, hψr, hψ0, hψ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, 𝔼 (m + 1)) hVo.isClosed_compl isClosed_closure
    (Set.disjoint_compl_left_iff_subset.2 hWV)
  have hsupp : support ψ ⊆ V := fun y hy ↦ by
    by_contra hyV
    exact hy ((hψ0 y).1 hyV)
  have hts : tsupport ψ ⊆ O := (closure_mono hsupp).trans hVO
  refine ⟨fun a ↦ ψ • frameF (𝔼 (m + 1)) p a, fun a ↦ ?_, ?_⟩
  · refine ContMDiffOn.smul_section_of_tsupport (u := O)
      ((hψ.of_le (by simp)).contMDiffOn) hO hts fun y hy ↦ ?_
    exact ((contMDiffAt_localFrame_of_mem (I := 𝓘(ℝ, 𝔼 (m + 1))) 2 (frameTriv (𝔼 (m + 1)) p)
      (Module.finBasis ℝ (𝔼 (m + 1))) a hy)).contMDiffWithinAt
  · filter_upwards [hWo.mem_nhds (hpW (mem_singleton p))] with y hy a
    have : ψ y = 1 := (hψ1 y).1 (subset_closure hy)
    simp [this]

/-- **Local boundedness of the sectional curvature.** -/
theorem exists_abs_sect_le [ConnectedSpace M] (p : M) :
    ∃ C : ℝ, ∃ U ∈ 𝓝 p, ∀ y ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y,
      |sect y v w| ≤ C * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  obtain ⟨X, hX, hXe⟩ := exists_smooth_fields_eventuallyEq_frame (m := m) p
  have hR : ∀ a b c d : Fin (Module.finrank ℝ (𝔼 (m + 1))), ∃ B : ℝ, ∀ᶠ y in 𝓝 p,
      |⟪curvVec y (frameF (𝔼 (m + 1)) p a y) (frameF (𝔼 (m + 1)) p b y)
        (frameF (𝔼 (m + 1)) p c y), frameF (𝔼 (m + 1)) p d y⟫| ≤ B := by
    intro a b c d
    have hg := continuous_inner_curvField_of (n := m + 1) (M := M) (hX a) (hX b) (hX c) (hX d)
    refine ⟨|⟪curvField M (X a) (X b) (X c) p, X d p⟫| + 1, ?_⟩
    have h1 := Filter.Tendsto.eventually (continuous_abs.comp hg).continuousAt
      (gt_mem_nhds (lt_add_one |⟪curvField M (X a) (X b) (X c) p, X d p⟫|))
    filter_upwards [h1, hXe] with y hy hye
    rw [← hye a, ← hye b, ← hye c, ← hye d,
      ← curvField_eq_curvVec (hX a y) (hX b y) (hX c y)]
    exact hy.le
  choose B hB using hR
  obtain ⟨K, hK⟩ := (Set.finite_range (fun x : Fin (Module.finrank ℝ (𝔼 (m + 1))) ×
    Fin (Module.finrank ℝ (𝔼 (m + 1))) × Fin (Module.finrank ℝ (𝔼 (m + 1))) ×
    Fin (Module.finrank ℝ (𝔼 (m + 1))) ↦ B x.1 x.2.1 x.2.2.1 x.2.2.2)).bddAbove
  have hD : ∀ a : Fin (Module.finrank ℝ (𝔼 (m + 1))), ∃ D : ℝ, ∀ᶠ y in 𝓝 p,
      ‖dualFrame (𝔼 (m + 1)) p a y‖ ≤ D := by
    intro a
    have hc : ContinuousAt (fun y ↦ ⟪dualFrame (𝔼 (m + 1)) p a y, dualFrame (𝔼 (m + 1)) p a y⟫)
        p := (contMDiffAt_inner_two (contMDiffAt_dualFrame (k := 0) p a)
          (contMDiffAt_dualFrame (k := 0) p a)).continuousAt
    refine ⟨⟪dualFrame (𝔼 (m + 1)) p a p, dualFrame (𝔼 (m + 1)) p a p⟫ + 2, ?_⟩
    filter_upwards [Filter.Tendsto.eventually hc (gt_mem_nhds (lt_add_one
      ⟪dualFrame (𝔼 (m + 1)) p a p, dualFrame (𝔼 (m + 1)) p a p⟫))] with y hy
    rw [real_inner_self_eq_norm_sq] at hy
    nlinarith [norm_nonneg (dualFrame (𝔼 (m + 1)) p a y),
      sq_nonneg (‖dualFrame (𝔼 (m + 1)) p a y‖ - 1)]
  choose D hD using hD
  obtain ⟨D0, hD0⟩ := (Set.finite_range D).bddAbove
  set Dm : ℝ := max D0 0 with hDm
  have hDm0 : 0 ≤ Dm := le_max_right _ _
  have hev : ∀ᶠ y in 𝓝 p, y ∈ (frameTriv (𝔼 (m + 1)) p).baseSet ∧
      (∀ a, ‖dualFrame (𝔼 (m + 1)) p a y‖ ≤ D a) ∧
      ∀ a b c d, |⟪curvVec y (frameF (𝔼 (m + 1)) p a y) (frameF (𝔼 (m + 1)) p b y)
        (frameF (𝔼 (m + 1)) p c y), frameF (𝔼 (m + 1)) p d y⟫| ≤ B a b c d :=
    Filter.Eventually.and (frameTriv_baseSet_mem_nhds (E := 𝔼 (m + 1)) p)
      ((Filter.eventually_all.2 hD).and
      (Filter.eventually_all.2 fun a ↦ Filter.eventually_all.2 fun b ↦
        Filter.eventually_all.2 fun c ↦ Filter.eventually_all.2 fun d ↦ hB a b c d))
  refine ⟨((Fintype.card (Fin (Module.finrank ℝ (𝔼 (m + 1)))) : ℕ) : ℝ) ^ 4 * K * Dm ^ 4, _,
    hev, ?_⟩
  rintro y ⟨hy, hDy, hRy⟩ v w
  set N : ℝ := ((Fintype.card (Fin (Module.finrank ℝ (𝔼 (m + 1)))) : ℕ) : ℝ) with hN
  set A : Fin (Module.finrank ℝ (𝔼 (m + 1))) → TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y :=
    fun a ↦ frameF (𝔼 (m + 1)) p a y with hA
  set α : Fin (Module.finrank ℝ (𝔼 (m + 1))) → ℝ :=
    fun a ↦ ⟪dualFrame (𝔼 (m + 1)) p a y, v⟫ with hα
  set β : Fin (Module.finrank ℝ (𝔼 (m + 1))) → ℝ :=
    fun a ↦ ⟪dualFrame (𝔼 (m + 1)) p a y, w⟫ with hβ
  have hv : (∑ a, α a • A a) = v := (eq_sum_dualFrame hy v).symm
  have hw : (∑ a, β a • A a) = w := (eq_sum_dualFrame hy w).symm
  have hex := inner_expand (curvTensor y).toFun A α β
  rw [hv, hw] at hex
  have hsect : sect y v w = ⟪curvVec y v w w, v⟫ := rfl
  have hαb : ∀ a, |α a| ≤ Dm * ‖v‖ := fun a ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((hDy a).trans ((hD0 ⟨a, rfl⟩).trans (le_max_left _ _))) le_rfl (norm_nonneg _) hDm0)
  have hβb : ∀ a, |β a| ≤ Dm * ‖w‖ := fun a ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((hDy a).trans ((hD0 ⟨a, rfl⟩).trans (le_max_left _ _))) le_rfl (norm_nonneg _) hDm0)
  have hKb : ∀ a b c d, |⟪curvVec y (A a) (A b) (A c), A d⟫| ≤ K := fun a b c d ↦
    (hRy a b c d).trans (hK ⟨(a, b, c, d), rfl⟩)
  have hterm : ∀ d c b a, |α a * β b * β c * α d * ⟪curvVec y (A a) (A b) (A c), A d⟫| ≤
      (Dm * ‖v‖) * (Dm * ‖w‖) * (Dm * ‖w‖) * (Dm * ‖v‖) * K := by
    intro d c b a
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have := hKb a b c d
    have := hαb a
    have := hαb d
    have := hβb b
    have := hβb c
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKb a a a a)
    gcongr
  have hfin := abs_sum4_le hterm
  rw [hsect]
  show |⟪(curvTensor y).toFun v w w, v⟫| ≤ _
  rw [hex]
  refine hfin.trans (le_of_eq ?_)
  rw [hN]
  ring

end Manifold

end RicciGeometry
