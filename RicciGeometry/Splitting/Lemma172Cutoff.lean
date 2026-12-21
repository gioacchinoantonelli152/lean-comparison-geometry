module

public import RicciGeometry.Cone.ColdingAverage
public import IntermediateCurvature.Splitting.QSSetup

/-!
# Tools for Lemma 17.2: a wide cut-off and the escape bound for gradient flow lines

Lecture notes, Lemma 17.2 (p. 102), proof by the averaged cosine law along gradient flow lines.

* `exists_qsSetup_of_lt` — a smooth compactly supported cut-off `ũ = φ u` with `φ = 1` on
  `B̄_{ρ₁}(q)`, for `u` smooth on `B_{ρ₂}(q)` with `ρ₁ < ρ₂` (the cut-off of the source,
  `IntermediateCurvature.exists_qsSetup`, needs `ρ₂ = 2 ρ₁`, which would lose half of the radius
  of `B_16(p)`);
* `measure_diff_flowStay_lt` — **escape bound**: for the gradient flow of a function harmonic on
  `U ⊇ B̄_{ρ₁}(q)`, the starting points in `B_{ρ₀}(q)` whose flow line leaves `B̄_{ρ₁}(q)` before
  time `T₀ < ρ₁ - ρ₀` form a set of measure `< V` as soon as
  `T₀ ∫_{B̄_{ρ₁}} ||∇f|² - 1| < (ρ₁ - ρ₀ - T₀) V / 2`: such a line has length `≥ ρ₁ - ρ₀`, while
  its length is at most `T₀ + ∫ ||∇f|² - 1|` along it (volume preservation, M-level route of
  `RicciGeometry.exists_good_flow_start`). No pointwise bound `|∇f| ≤ 1 + δ` is used, which is
  what allows every `k`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Wide cut-off**: for `u` smooth on `B_{ρ₂}(q)`, harmonic with `|∇uᵃ| ≤ K` on `B_{ρ₁}(q)`,
`ρ₁ < ρ₂`, there is `ũ = φ u` smooth with compact support and `ũ = u` near `B_{ρ₁}(q)`. -/
theorem exists_qsSetup_of_lt [CompleteSpace M] [ConnectedSpace M] {k : ℕ} {q : M}
    {u : Fin k → M → ℝ} {K ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂)
    (hu : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball q (ENNReal.ofReal ρ₂)))
    (harm : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), rlap (𝔼 n) (u a) y = 0)
    (hgrad : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ K) :
    ∃ ũ : Fin k → M → ℝ, QSSetup (n := n) q u ũ K ρ₁ := by
  have := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set ρ' := (ρ₁ + ρ₂) / 2 with hρ'
  have hed : Continuous fun y : M ↦ edist y q := continuous_id.edist continuous_const
  have hs : IsClosed {y : M | ENNReal.ofReal ρ' ≤ edist y q} := isClosed_le continuous_const hed
  have ht : IsClosed (closedEBall q (ENNReal.ofReal ρ₁)) := isClosed_closedEBall
  have hlt : ENNReal.ofReal ρ₁ < ENNReal.ofReal ρ' :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hlt' : ENNReal.ofReal ρ' < ENNReal.ofReal ρ₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hdisj : Disjoint {y : M | ENNReal.ofReal ρ' ≤ edist y q}
      (closedEBall q (ENNReal.ofReal ρ₁)) := by
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    have h1 : edist y q ≤ ENNReal.ofReal ρ₁ := hy'
    exact absurd ((show ENNReal.ofReal ρ' ≤ edist y q from hy).trans h1) (not_le.2 hlt)
  obtain ⟨φ, hφ, -, hφ0, hφ1⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed 𝓘(ℝ, 𝔼 n) (n := (⊤ : ℕ∞)) hs ht hdisj
  refine ⟨fun a y ↦ φ y * u a y, ⟨fun a ↦ ?_, fun a ↦ ?_, fun a y hy ↦ ?_, harm, hgrad⟩⟩
  · intro y
    by_cases hy : y ∈ eball q (ENNReal.ofReal ρ₂)
    · exact (hφ y).mul ((hu a y hy).contMDiffAt (isOpen_eball.mem_nhds hy))
    · have hO : IsOpen {z : M | ENNReal.ofReal ρ' < edist z q} := isOpen_lt continuous_const hed
      have hyO : y ∈ {z : M | ENNReal.ofReal ρ' < edist z q} := by
        show ENNReal.ofReal ρ' < edist y q
        exact lt_of_lt_of_le hlt' (not_lt.1 hy)
      have hev : (fun z ↦ φ z * u a z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hO.mem_nhds hyO] with z hz
        rw [(hφ0 z).1 (le_of_lt hz), zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  · have hK : IsCompact (closedEBall q (ENNReal.ofReal ρ')) :=
      isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) q ENNReal.ofReal_ne_top
    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ isClosed_closedEBall
    intro y hy
    have h1 : φ y ≠ 0 := left_ne_zero_of_mul hy
    have : ¬ ENNReal.ofReal ρ' ≤ edist y q := fun h ↦ h1 ((hφ0 y).1 h)
    exact (not_le.1 this).le
  · filter_upwards [isOpen_eball.mem_nhds hy] with z hz
    rw [(hφ1 z).1 (eball_subset_closedEBall hz), one_mul]

/-- `|v| ≤ 1 + ||v|² - 1|`. -/
theorem norm_le_one_add_abs_sq_sub_one (a : ℝ) (ha : 0 ≤ a) : a ≤ 1 + |a ^ 2 - 1| := by
  rcases le_or_gt a 1 with h | h
  · linarith [abs_nonneg (a ^ 2 - 1)]
  · have : a ≤ a ^ 2 := by nlinarith
    linarith [le_abs_self (a ^ 2 - 1)]

/-- The starting points whose flow line stays in `K` up to time `T₀`. -/
def flowStay (Φ : ℝ → M → M) (K : Set M) (T₀ : ℝ) : Set M :=
  {y | ∀ s ∈ Icc 0 T₀, Φ s y ∈ K}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem isClosed_flowStay {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}
    (hΦ : IsFlow V Φ) {K : Set M} (hK : IsClosed K) (T₀ : ℝ) :
    IsClosed (flowStay Φ K T₀) := by
  have : flowStay Φ K T₀ = ⋂ s ∈ Icc 0 T₀, Φ s ⁻¹' K := by
    ext y; simp [flowStay]
  rw [this]
  exact isClosed_biInter fun s _ ↦ hK.preimage (hΦ.contMDiff_apply s).continuous

variable [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}

/-- **Escape bound** for gradient flow lines of a harmonic function. -/
theorem measure_diff_flowStay_lt (hμ : IsRiemannianVolume n M μ) [SFinite μ] {f : M → ℝ}
    {Φ : ℝ → M → M} (hΦ : IsGradFlow (n := n) f Φ) (hf : CMDiff ∞ f) {U : Set M}
    (hU : IsOpen U) (hlap : ∀ y ∈ U, rlap (𝔼 n) f y = 0) {q : M} {ρ₀ ρ₁ T₀ : ℝ}
    (hKU : closedEBall q (ENNReal.ofReal ρ₁) ⊆ U) (hT₀ : 0 ≤ T₀) (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ + T₀ < ρ₁) {S : Set M} (hS : MeasurableSet S)
    (hSρ : S ⊆ eball q (ENNReal.ofReal ρ₀)) {B V : ℝ}
    (hB : ∫⁻ y in closedEBall q (ENNReal.ofReal ρ₁),
        ENNReal.ofReal |‖rgrad (E := 𝔼 n) f y‖ ^ 2 - 1| ∂μ ≤ ENNReal.ofReal B)
    (hB0 : 0 ≤ B) (hV : T₀ * B < (ρ₁ - ρ₀ - T₀) / 2 * V) :
    μ (S \ flowStay Φ (closedEBall q (ENNReal.ofReal ρ₁)) T₀) < ENNReal.ofReal V := by
  set K := closedEBall q (ENNReal.ofReal ρ₁) with hKdef
  have hKc : IsClosed K := isClosed_closedEBall
  set G := flowStay Φ K T₀ with hG
  have hGc : IsClosed G := isClosed_flowStay hΦ hKc T₀
  set c := (ρ₁ - ρ₀ - T₀) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set g : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |‖rgrad (E := 𝔼 n) f y‖ ^ 2 - 1| with hgdef
  have hgc : Continuous g := by
    have h2 : Continuous fun z ↦ ‖rgrad (E := 𝔼 n) f z‖ ^ 2 :=
      (continuous_norm_rgrad_of_contMDiff hf).pow 2
    exact ENNReal.continuous_ofReal.comp (continuous_abs.comp (h2.sub continuous_const))
  by_contra hcon
  push Not at hcon
  have hlap' : ∀ y ∈ U, rlap (𝔼 n) f y = (0 : ℝ) := hlap
  obtain ⟨x, hxS, hx⟩ := exists_good_flow_start hμ hΦ hf hU le_rfl hlap' hKc hKU hT₀
    (hS.diff hGc.measurableSet) hgc.measurable hcon hB hB0 hc0.le hV
  -- `x` leaves `K` before time `T₀`
  have hxG : ¬ ∀ s ∈ Icc 0 T₀, Φ s x ∈ K := hxS.2
  push Not at hxG
  obtain ⟨s₀, hs₀, hs₀K⟩ := hxG
  have hxq : edist x q < ENNReal.ofReal ρ₀ := hSρ hxS.1
  set h : ℝ → ℝ≥0∞ := fun s ↦ edist (Φ s x) q with hh
  have hhc : Continuous h :=
    ((hΦ.contMDiff_curve x).continuous.edist continuous_const)
  set A := {s ∈ Icc 0 T₀ | ENNReal.ofReal ρ₁ ≤ h s} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hhc)
  have hAne : A.Nonempty := ⟨s₀, hs₀, by
    have : ¬ edist (Φ s₀ x) q ≤ ENNReal.ofReal ρ₁ := hs₀K
    exact (not_le.1 this).le⟩
  have hAbdd : BddBelow A := ⟨0, fun s hs ↦ hs.1.1⟩
  set T := sInf A with hT
  have hTA : T ∈ A := hAc.csInf_mem hAne hAbdd
  have hbelow : ∀ s ∈ Ico 0 T, h s < ENNReal.ofReal ρ₁ := by
    intro s hs
    by_contra hcon'
    have hsA : s ∈ A := ⟨⟨hs.1, hs.2.le.trans hTA.1.2⟩, not_lt.1 hcon'⟩
    exact absurd (csInf_le hAbdd hsA) (not_le.2 hs.2)
  have hT0 : 0 < T := by
    rcases (hTA.1.1).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h1 := hTA.2
      rw [← h0] at h1
      simp only [hh, hΦ.zero] at h1
      have : ENNReal.ofReal ρ₀ ≤ ENNReal.ofReal ρ₁ := ENNReal.ofReal_le_ofReal (by linarith)
      exact absurd (h1.trans_lt (hxq.trans_le this)) (lt_irrefl _)
  have hTK : h T ≤ ENNReal.ofReal ρ₁ := by
    have hcl : IsClosed {s : ℝ | h s ≤ ENNReal.ofReal ρ₁} := isClosed_le hhc continuous_const
    have hsub : Ico 0 T ⊆ {s : ℝ | h s ≤ ENNReal.ofReal ρ₁} := fun s hs ↦ (hbelow s hs).le
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico hT0.ne] at this
    exact this ⟨hT0.le, le_rfl⟩
  have hstay : ∀ s ∈ Icc 0 T, Φ s x ∈ K := by
    intro s hs
    rcases hs.2.lt_or_eq with hlt | heq
    · exact (hbelow s ⟨hs.1, hlt⟩).le
    · rw [heq]; exact hTK
  have hint := hx T hTA.1 hstay
  -- the length of the flow line on `[0, T]`
  have hlen := flow_edist_le_lintegral hΦ x hT0.le
  have hpt : ∀ s, ‖rgrad (E := 𝔼 n) f (Φ s x)‖ₑ ≤ 1 + g (Φ s x) := by
    intro s
    rw [← ofReal_norm, hgdef, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_le_one_add_abs_sq_sub_one _ (norm_nonneg _))
  have hgm : Measurable fun s ↦ g (Φ s x) :=
    hgc.measurable.comp (hΦ.contMDiff_curve x).continuous.measurable
  have hlen' : edist x (Φ T x) ≤ ENNReal.ofReal T + ENNReal.ofReal c := by
    calc edist x (Φ T x) ≤ ∫⁻ t in Icc 0 T, ‖rgrad (E := 𝔼 n) f (Φ t x)‖ₑ := hlen
      _ ≤ ∫⁻ t in Icc 0 T, (1 + g (Φ t x)) := lintegral_mono fun s ↦ hpt s
      _ = ENNReal.ofReal T + ∫⁻ t in Icc 0 T, g (Φ t x) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
            sub_zero, one_mul]
      _ ≤ ENNReal.ofReal T + ENNReal.ofReal c := by gcongr
  have htri : ENNReal.ofReal ρ₁ ≤ edist x (Φ T x) + ENNReal.ofReal ρ₀ := by
    calc ENNReal.ofReal ρ₁ ≤ h T := hTA.2
      _ = edist (Φ T x) q := rfl
      _ ≤ edist (Φ T x) x + edist x q := edist_triangle _ _ _
      _ ≤ edist x (Φ T x) + ENNReal.ofReal ρ₀ := by rw [edist_comm]; gcongr
  have hfin : ENNReal.ofReal ρ₁ ≤ ENNReal.ofReal (T + c + ρ₀) := by
    refine htri.trans ((add_le_add hlen' le_rfl).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add (by linarith) hρ₀, ENNReal.ofReal_add hT0.le hc0.le]
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hfin
  have hTT : T ≤ T₀ := hTA.1.2
  linarith

end RicciGeometry
