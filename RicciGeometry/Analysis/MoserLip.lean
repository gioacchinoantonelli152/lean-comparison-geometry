module

public import RicciGeometry.Analysis.MoserH12
public import RicciGeometry.Analysis.MoserLipApprox

/-!
# Theorem 15.14, Lipschitz corollary

* `le_of_essSup_le_of_continuousOn`: the essential supremum of a function continuous on an open set
  bounds its pointwise values there (balls have positive volume);
* `le_moser_lip`: `u` locally Lipschitz and `≥ 0` on `B_R(p)`, `Δu ≥ -λu` in the
  distributional sense on `B_R(p)`: for every `y ∈ B_{R/2}(p)`,
  `u(y) ≤ C(n,θ,A,B) ((∫⁻_{B_R} u^θ) / |B_R|)^{1/θ}`.  Proof: `le_moser_H12_lintegral` on
  `B_s(p)`, `s < R`, with `Ω = B_{(s+R)/2}(p)` and the strong class from
  `exists_h12_of_locallyLipschitzOn`, then `s ↑ R` (the constant is the same).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- A function continuous on an open set is bounded pointwise there by its essential supremum. -/
theorem le_of_essSup_le_of_continuousOn {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {S : Set M} (hS : IsOpen S) {g : M → ℝ≥0∞} (hg : ContinuousOn g S) {c : ℝ≥0∞}
    (hc : essSup g (μ.restrict S) ≤ c) {y : M} (hy : y ∈ S) : g y ≤ c := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hT : IsOpen (S ∩ g ⁻¹' Ioi c) := hg.isOpen_inter_preimage hS isOpen_Ioi
  have hyT : y ∈ S ∩ g ⁻¹' Ioi c := ⟨hy, hlt⟩
  obtain ⟨ε, hε, hεT⟩ := EMetric.isOpen_iff.1 hT y hyT
  set r : ℝ := (min ε 1).toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos (lt_min hε one_pos).ne' (min_lt_of_right_lt
    ENNReal.one_lt_top).ne
  have hrε : ENNReal.ofReal r ≤ ε := by
    rw [hr, ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]; exact min_le_left _ _
  have hpos : 0 < μ (S ∩ g ⁻¹' Ioi c) :=
    (measure_eball_pos hμ y hr0).trans_le (measure_mono ((eball_subset_eball hrε).trans hεT))
  have h0 : (μ.restrict S) {x | c < g x} = 0 := by
    have := ae_le_essSup (μ := μ.restrict S) (f := g)
    rw [ae_iff] at this
    refine measure_mono_null (fun x hx ↦ ?_) this
    exact not_le.2 (lt_of_le_of_lt hc hx)
  rw [Measure.restrict_apply' hS.measurableSet] at h0
  exact hpos.ne' (by simpa [Set.inter_comm, preimage, Ioi] using h0)

/-- `S-Lip` at a radius `s < R`: the pointwise bound on `B_{s/2}(p)` with the average over
`B_s(p)`. -/
theorem le_moser_lip_aux (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {u : M → ℝ}
    (hu : LocallyLipschitzOn (eball p (ENNReal.ofReal R)) u)
    (hu0 : ∀ x ∈ eball p (ENNReal.ofReal R), 0 ≤ u x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB : lam * R ^ 2 ≤ B)
    (hsub : IsWeakSubsolution (n := n) μ (eball p (ENNReal.ofReal R)) u lam) {θ : ℝ} (hθ : 0 < θ)
    {s : ℝ} (hs0 : 0 < s) (hsR : s < R) {y : M} (hy : y ∈ eball p (ENNReal.ofReal (s / 2))) :
    ENNReal.ofReal (u y) ≤ ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
      ((μ (eball p (ENNReal.ofReal s)))⁻¹ *
        ∫⁻ x in eball p (ENNReal.ofReal s), ENNReal.ofReal (u x) ^ θ ∂μ) ^ (1 / θ) := by
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set s' : ℝ := (s + R) / 2 with hs'
  have hss' : s < s' := by rw [hs']; linarith
  have hs'R : s' < R := by rw [hs']; linarith
  set W := eball p (ENNReal.ofReal R) with hW
  set Ω := eball p (ENNReal.ofReal s') with hΩ
  set K₀ := closedEBall p (ENNReal.ofReal s') with hK₀
  have hK₀c : IsCompact K₀ := isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hlt : ∀ {a b : ℝ}, a < b → 0 < a → ENNReal.ofReal a < ENNReal.ofReal b := fun h h0 ↦
    (ENNReal.ofReal_lt_ofReal_iff (h0.trans h)).2 h
  have hK₀W : K₀ ⊆ W := fun x hx ↦
    (show edist x p ≤ ENNReal.ofReal s' from hx).trans_lt (hlt hs'R (by linarith))
  have hΩK₀ : Ω ⊆ K₀ := eball_subset_closedEBall
  have hΩW : Ω ⊆ W := hΩK₀.trans hK₀W
  have hΩo : IsOpen Ω := isOpen_eball
  obtain ⟨f, hH, hVm, hVn⟩ := exists_h12_of_locallyLipschitzOn (n := n) hμ isOpen_eball hK₀c hK₀W
    hu hΩK₀
  have hum : AEStronglyMeasurable u (μ.restrict Ω) :=
    (hu.continuousOn.mono hΩW).aestronglyMeasurable hΩo.measurableSet
  have hu0' : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ u x :=
    (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx ↦ hu0 x (hΩW hx))
  have hs'' : IsWeakSubsolution (n := n) μ Ω u lam := fun φ hφ hc hts hφ0 ↦
    hsub φ hφ hc (hts.trans hΩW) hφ0
  have hsq : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs0.le hsR.le 2
  have hA' : -A ≤ k * s ^ 2 := by
    nlinarith [mul_nonneg (neg_nonneg.2 hk) (sub_nonneg.2 hsq)]
  have hB' : lam * s ^ 2 ≤ B := le_trans (mul_le_mul_of_nonneg_left hsq hlam) hB
  have hGΩ : eball p (ENNReal.ofReal s) ⊆ Ω := eball_subset_eball (ENNReal.ofReal_le_ofReal hss'.le)
  have hL2 : θ < 2 → ∫⁻ x in eball p (ENNReal.ofReal s), ENNReal.ofReal (u x) ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    intro _
    set K := closedEBall p (ENNReal.ofReal s) with hK
    have hKc : IsCompact K := isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
    have hKΩ : K ⊆ Ω := fun x hx ↦ (show edist x p ≤ ENNReal.ofReal s from hx).trans_lt
      (hlt hss' hs0)
    have h1 := hH.lintegral_sq_lt_top hKc hKΩ
    refine ne_top_of_le_ne_top h1.ne ((lintegral_mono_set eball_subset_closedEBall).trans
      (lintegral_mono fun x ↦ ?_))
    have e : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ 2 := fun a ↦ by
      exact_mod_cast ENNReal.rpow_natCast a 2
    rw [e]
    refine pow_le_pow_left' ?_ 2
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hmain := le_moser_H12_lintegral hn hk hRic hμ (R := s) hs0 hA' hΩo hGΩ hH hum
    (fun X hX ↦ (hVm X hX.1).mono_measure Measure.restrict_le_self)
    (hVn.mono_measure Measure.restrict_le_self) hu0' hlam hB' hs'' hθ hL2
  refine le_of_essSup_le_of_continuousOn hμ isOpen_eball (g := fun x ↦ ENNReal.ofReal (u x))
    ?_ hmain hy
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (hu.continuousOn.mono ((eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))).trans
      (eball_subset_eball (ENNReal.ofReal_le_ofReal hsR.le) |>.trans fun x hx ↦ hx) |>.trans
      fun x hx ↦ hx))

/-- **Theorem 15.14, Lipschitz corollary (S-Lip)**: see the module docstring. -/
theorem le_moser_lip (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {u : M → ℝ}
    (hu : LocallyLipschitzOn (eball p (ENNReal.ofReal R)) u)
    (hu0 : ∀ x ∈ eball p (ENNReal.ofReal R), 0 ≤ u x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB : lam * R ^ 2 ≤ B)
    (hsub : IsWeakSubsolution (n := n) μ (eball p (ENNReal.ofReal R)) u lam) {θ : ℝ} (hθ : 0 < θ)
    {y : M} (hy : y ∈ eball p (ENNReal.ofReal (R / 2))) :
    ENNReal.ofReal (u y) ≤ ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
      ((∫⁻ x in eball p (ENNReal.ofReal R), ENNReal.ofReal (u x ^ θ) ∂μ) /
        μ (eball p (ENNReal.ofReal R))) ^ (1 / θ) := by
  set G := eball p (ENNReal.ofReal R) with hG
  have hGm : MeasurableSet G := isOpen_eball.measurableSet
  have hGT : μ G ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hconv : ∫⁻ x in G, ENNReal.ofReal (u x ^ θ) ∂μ = ∫⁻ x in G, ENNReal.ofReal (u x) ^ θ ∂μ :=
    setLIntegral_congr_fun hGm fun x hx ↦ (ENNReal.ofReal_rpow_of_nonneg (hu0 x hx) hθ.le).symm
  rw [hconv, div_eq_mul_inv]
  set I := ∫⁻ x in G, ENNReal.ofReal (u x) ^ θ ∂μ with hI
  rw [mul_comm I]
  set s : ℕ → ℝ := fun j ↦ R - R / ((j : ℝ) + 2) with hsd
  have hsj : ∀ j, 0 < s j ∧ s j < R := fun j ↦ by
    have h2 : (1 : ℝ) < (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    refine ⟨?_, by simp only [hsd]; linarith [div_pos hR (by linarith : (0 : ℝ) < (j : ℝ) + 2)]⟩
    simp only [hsd]
    have := div_lt_self hR h2
    linarith
  have hsm : Monotone s := fun a b hab ↦ by
    simp only [hsd]
    have : R / ((b : ℝ) + 2) ≤ R / ((a : ℝ) + 2) :=
      div_le_div_of_nonneg_left hR.le (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))
    linarith
  have hst : Tendsto s atTop (𝓝 R) := by
    have h0 : Tendsto (fun j : ℕ ↦ R / (((j + 2 : ℕ) : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 2)
    have := (tendsto_const_nhds (x := R)).sub h0
    simpa [hsd] using this
  have hBt : Tendsto (fun j ↦ ENNReal.ofReal (s j)) atTop (𝓝 (ENNReal.ofReal R)) :=
    ENNReal.tendsto_ofReal hst
  have hevy : ∀ᶠ j in atTop, y ∈ eball p (ENNReal.ofReal (s j / 2)) := by
    have hy' : edist y p < ENNReal.ofReal (R / 2) := mem_eball.1 hy
    have := (ENNReal.tendsto_ofReal (hst.div_const 2)).eventually (lt_mem_nhds hy')
    exact this.mono fun j hj ↦ mem_eball.2 hj
  have hbd : ∀ᶠ j in atTop, ENNReal.ofReal (u y) ≤ ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
      ((μ (eball p (ENNReal.ofReal (s j))))⁻¹ * I) ^ (1 / θ) := by
    filter_upwards [hevy] with j hj
    refine (le_moser_lip_aux hn hk hRic hμ hR hA hu hu0 hlam hB hsub hθ (hsj j).1 (hsj j).2
      hj).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by positivity))
    exact lintegral_mono_set (eball_subset_eball (ENNReal.ofReal_le_ofReal (hsj j).2.le))
  have hμt : Tendsto (fun j ↦ μ (eball p (ENNReal.ofReal (s j)))) atTop (𝓝 (μ G)) := by
    have hmono : Monotone fun j ↦ eball p (ENNReal.ofReal (s j)) := fun a b hab ↦
      eball_subset_eball (ENNReal.ofReal_le_ofReal (hsm hab))
    have hU : (⋃ j, eball p (ENNReal.ofReal (s j))) = G := by
      refine subset_antisymm (iUnion_subset fun j ↦
        eball_subset_eball (ENNReal.ofReal_le_ofReal (hsj j).2.le)) fun x hx ↦ ?_
      obtain ⟨j, hj⟩ := (hBt.eventually (lt_mem_nhds (mem_eball.1 hx))).exists
      exact mem_iUnion.2 ⟨j, mem_eball.2 hj⟩
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at h
    exact h
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
      ((μ (eball p (ENNReal.ofReal (s j))))⁻¹ * I) ^ (1 / θ)) atTop
      (𝓝 (ENNReal.ofReal (moserThetaGlobalConst n θ A B) * ((μ G)⁻¹ * I) ^ (1 / θ))) := by
    have h1 := ENNReal.Tendsto.mul_const ((continuous_inv.tendsto _).comp hμt)
      (Or.inl (ENNReal.inv_ne_zero.2 hGT) : (μ G)⁻¹ ≠ 0 ∨ I ≠ ⊤)
    have h2 := (ENNReal.continuous_rpow_const (y := 1 / θ)).tendsto _ |>.comp h1
    exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto hlim hbd

end RicciGeometry
