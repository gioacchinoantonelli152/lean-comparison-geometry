module

public import RicciGeometry.Soul.InwardLocal
public import RicciGeometry.Soul.TubeRadial
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# Gluing the inward fields

Lecture notes p. 79, step (2).

`exists_inward_glued_field`: given a closed `S`, tube data `TubeData k S ε V` with `ε ≤ 1` and
`NoCriticalPointsOfDist S`, there is a smooth field `X` on `M` with `‖X‖ ≤ 1`, inward at every
point off `S`, and equal to the radial field `Z` on `{d_S ≤ ε/2}` (hence `X = 0` on `S`).

Proof: Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local` for the convex fibres
`t x = {w | ‖w‖ ≤ 1 ∧ (x ∉ S → w inward) ∧ (d_S x ≤ ε/2 → w = Z x)}`. Local sections: `Z` on
the tube `{d_S < ε}`, and a rescaled local inward field on `W ∩ {d_S > ε/2}` elsewhere.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- The admissible vectors at `x`: norm `≤ 1`, inward off `S`, equal to `Z x` where `d_S ≤ ε/2`. -/
def glueSet (S : Set M) (ε : ℝ) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) (x : M) :
    Set (TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  {w | @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ w ≤ 1 ∧ (x ∉ S → IsInwardAt (n := n) S x w) ∧
    (Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → w = radialField V x)}

theorem convex_glueSet (S : Set M) (ε : ℝ) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) (x : M) :
    Convex ℝ (glueSet (n := n) S ε V x) := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  refine ⟨?_, fun hx u hu hg ↦ ?_, fun hd ↦ ?_⟩
  · calc @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (a • w₁ + b • w₂)
        ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (a • w₁) +
          @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (b • w₂) := norm_add_le _ _
      _ = a * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ w₁ + b * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ w₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  · have e₁ := h₁.2.1 hx u hu hg
    have e₂ := h₂.2.1 hx u hu hg
    rw [@inner_add_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _ _,
      @inner_smul_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _ _, 
      @inner_smul_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _ _]
    simp only [conj_trivial]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using e₂
    · have := mul_pos ha' e₁
      have := mul_nonneg hb e₂.le
      linarith
  · rw [h₁.2.2 hd, h₂.2.2 hd, ← add_smul, hab, one_smul]

variable {k : ℕ} {S : Set M} {ε : ℝ} {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M}

/-- **Gluing of the inward fields** (G-2, p. 79 step (2)): a smooth global field `X` with
`‖X‖ ≤ 1`, inward off `S`, equal to the radial field `Z` on `{d_S ≤ ε/2}`; in particular `X = 0`
on `S`. -/
theorem exists_inward_glued_field (hS : IsClosed S) (h : TubeData (n := n) k S ε V)
    (hε : ε ≤ 1) (hcrit : NoCriticalPointsOfDist (n := n) S) :
    ∃ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x,
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) ∧
      (∀ x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (X x) ≤ 1) ∧
      (∀ x, x ∉ S → IsInwardAt (n := n) S x (X x)) ∧
      (∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x) ∧
      (∀ x ∈ S, X x = 0) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hεpos : 0 < ε := h.pos
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by linarith)
  have hHloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s_loc : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x,
      CMDiff[U] ∞ (T% s_loc) ∧ ∀ y ∈ U, s_loc y ∈ glueSet (n := n) S ε V y := by
    intro x₀
    by_cases hx₀ : Metric.infEDist x₀ S < ENNReal.ofReal ε
    · have hU : IsOpen {y : M | Metric.infEDist y S < ENNReal.ofReal ε} :=
        isOpen_lt Metric.continuous_infEDist continuous_const
      refine ⟨_, hU.mem_nhds hx₀, radialField V, contMDiffOn_radialField h, fun y hy ↦ ?_⟩
      refine ⟨?_, fun hyS ↦ isInwardAt_radialField h hy hyS, fun _ ↦ rfl⟩
      rw [norm_radialField h hy]
      exact (ENNReal.toReal_lt_of_lt_ofReal hy).le.trans hε
    · push Not at hx₀
      have hx₀S : x₀ ∉ S := fun hx ↦ by
        rw [Metric.infEDist_zero_of_mem hx] at hx₀
        exact absurd hx₀ (not_le.2 (ENNReal.ofReal_pos.2 hεpos))
      obtain ⟨w, hw⟩ := hcrit x₀ hx₀S
      obtain ⟨N, W, c₀, hc₀, hWo, hx₀W, -, hNs, hNn, hNm⟩ := exists_local_inward_field hS hw
      set a : ℝ := (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ w + 1)⁻¹ with ha
      have hapos : 0 < a := inv_pos.2 (by positivity)
      have hU : IsOpen {y : M | ENNReal.ofReal (ε / 2) < Metric.infEDist y S} :=
        isOpen_lt continuous_const Metric.continuous_infEDist
      have hx₀U : x₀ ∈ W ∩ {y : M | ENNReal.ofReal (ε / 2) < Metric.infEDist y S} :=
        ⟨hx₀W, lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff hεpos |>.2 (by linarith)) hx₀⟩
      refine ⟨_, (hWo.inter hU).mem_nhds hx₀U, fun x ↦ a • N x, ?_, fun y hy ↦ ?_⟩
      · exact (ContMDiffOn.const_smul_section (a := a) hNs).mono inter_subset_left
      · have hyS : y ∉ S := fun hyS ↦ by
          have : ENNReal.ofReal (ε / 2) < Metric.infEDist y S := hy.2
          rw [Metric.infEDist_zero_of_mem hyS] at this
          exact absurd this (not_lt.2 bot_le)
        refine ⟨?_, fun _ u hu hg ↦ ?_, fun hd ↦ absurd hy.2 (not_lt.2 hd)⟩
        · show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (a • N y) ≤ 1
          rw [norm_smul, Real.norm_of_nonneg hapos.le]
          have := hNn y hy.1
          calc a * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (N y)
              ≤ a * (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₀) _ w + 1) :=
                mul_le_mul_of_nonneg_left this.le hapos.le
            _ = 1 := by rw [ha]; exact inv_mul_cancel₀ (by positivity)
        · show 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (a • N y) u
          rw [@inner_smul_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _]
          simp only [conj_trivial]
          exact mul_pos hapos (lt_of_lt_of_le hc₀ (hNm y hy.1 u hu hg))
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓘(ℝ, 𝔼 n)) (n := (⊤ : ℕ∞))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) (glueSet (n := n) S ε V)
    (convex_glueSet S ε V) hHloc
  refine ⟨fun x ↦ s x, s.contMDiff, fun x ↦ (hs x).1, fun x hx ↦ (hs x).2.1 hx,
    fun x hx ↦ (hs x).2.2 hx, fun x hxS ↦ ?_⟩
  have hd : Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) := by
    rw [Metric.infEDist_zero_of_mem hxS]; exact bot_le
  have h1 := (hs x).2.2 hd
  have hq : Metric.infEDist x S < ENNReal.ofReal ε := by
    rw [Metric.infEDist_zero_of_mem hxS]; exact ENNReal.ofReal_pos.2 hεpos
  have h2 := norm_radialField h hq
  rw [Metric.infEDist_zero_of_mem hxS, ENNReal.toReal_zero] at h2
  show s x = 0
  rw [h1]
  exact (@norm_eq_zero (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _).1 h2

end RicciGeometry
