module

public import RicciGeometry.Analysis.StrongMaxBarrier
public import RicciGeometry.Analysis.StrongMaxPrincipleAux
public import RicciGeometry.Splitting.RicciLimitLowDim

/-!
# Theorem 12.13: the strong maximum principle, intermediate form

Printed (lecture notes, p. 66): "Let `Ω ⊂ M` be open and connected, `u ∈ W^{1,2}_loc(Ω) ∩ C⁰(Ω̄)`,
`Δu ≤ 0` distributionally, `u ≥ 0` on `Ω`. If `u(x₀) = 0` for some `x₀ ∈ Ω`, then `u ≡ 0` on `Ω`."

`strong_maximum_principle_lip` is the intermediate form: `u` locally Lipschitz on `Ω`, `M`
complete and connected.  Proof: `Z = {u = 0}` is
closed in `Ω`; it is open by `smp_local_open` (interior ball in a chart, Gaussian barrier,
comparison `smp_comparison_smul`, viscosity contradiction `smp_viscosity`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Local step of Theorem 12.13.** If `u ≥ 0` is a locally Lipschitz very weak supersolution on
`Ω` vanishing at `z ∈ Ω`, then `u` vanishes near `z`. -/
theorem smp_local_open (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u : M → ℝ} (hu : LocallyLipschitzOn Ω u)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {z : M} (hz : z ∈ Ω) (huz : u z = 0) :
    ∀ᶠ x in 𝓝 z, u x = 0 := by
  by_contra hnev
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) z with hφ
  have hzs : z ∈ φ.source := mem_extChartAt_source z
  have hφz : φ.symm (φ z) = z := φ.left_inv hzs
  have hT : IsOpen φ.target := isOpen_extChartAt_target z
  have hζT : φ z ∈ φ.target := mem_extChartAt_target z
  set ζ := φ z with hζ
  -- a chart ball inside the target and mapped into `Ω`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hT.mem_nhds hζT) ((continuousAt_extChartAt_symm z).preimage_mem_nhds
      (show Ω ∈ 𝓝 (φ.symm (φ z)) by rw [hφz]; exact hΩ.mem_nhds hz)))
  set ρ := ε / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hK : closedBall ζ (3 * ρ) ⊆ ball ζ ε := closedBall_subset_ball (by rw [hρ]; linarith)
  have hKT : closedBall ζ (3 * ρ) ⊆ φ.target := fun ξ hξ ↦ (hball (hK hξ)).1
  have hKΩ : ∀ ξ ∈ closedBall ζ (3 * ρ), φ.symm ξ ∈ Ω := fun ξ hξ ↦ (hball (hK hξ)).2
  set F : (𝔼 n) → ℝ := fun ξ ↦ u (φ.symm ξ) with hF
  have hFc : ContinuousOn F (closedBall ζ (3 * ρ)) :=
    hu.continuousOn.comp ((continuousOn_extChartAt_symm z).mono hKT) hKΩ
  have hF0 : ∀ ξ ∈ closedBall ζ (3 * ρ), 0 ≤ F ξ := fun ξ hξ ↦ hu0 _ (hKΩ ξ hξ)
  -- the zero set in chart coordinates
  set Z' : Set (𝔼 n) := closedBall ζ (3 * ρ) ∩ F ⁻¹' {0} with hZ'
  have hZ'c : IsCompact Z' :=
    (isCompact_closedBall ζ (3 * ρ)).of_isClosed_subset
      (hFc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  have hζZ : ζ ∈ Z' := ⟨mem_closedBall_self (by linarith), by
    show u (φ.symm ζ) = 0
    rw [hφz]; exact huz⟩
  -- a point near `z` where `u > 0`
  have hVo := isOpen_chartBall z ζ ρ
  have hzV : z ∈ chartBall z ζ ρ := by
    have := symm_mem_chartBall (r := ρ) hζT (mem_ball_self hρ0)
    rwa [hφz] at this
  obtain ⟨x, hxV, hxu⟩ : ∃ x ∈ chartBall z ζ ρ, u x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hnev (Filter.mem_of_superset (hVo.mem_nhds hzV) hcon)
  obtain ⟨hxs, hxb⟩ := hxV
  set y₁ := φ x with hy₁
  have hy₁x : φ.symm y₁ = x := φ.left_inv hxs
  have hy₁b : ‖ζ - y₁‖ < ρ := by
    have := mem_ball_iff_norm.mp hxb
    rwa [norm_sub_rev] at this
  have hy₁Z : y₁ ∉ Z' := fun h ↦ hxu (by have := h.2; simp only [mem_preimage, mem_singleton_iff, hF] at this; rwa [hy₁x] at this)
  obtain ⟨y, R, z', hR, hz'Z, hzy, huniq, hsub⟩ := exists_interior_ball hZ'c ⟨ζ, hζZ⟩ hy₁Z
  set r₀ := ‖ζ - y₁‖ with hr₀
  have hbig := hsub ζ hζZ
  have hz'b : ‖z' - y₁‖ ≤ r₀ := by
    have := hbig (mem_closedBall_iff_norm.mpr (by rw [hzy]))
    rwa [mem_closedBall_iff_norm] at this
  have hyb : ‖y - y₁‖ ≤ r₀ := by
    have := hbig (mem_closedBall_self hR.le)
    rwa [mem_closedBall_iff_norm] at this
  have hRle : R ≤ 2 * r₀ := by
    have : ‖z' - y‖ ≤ ‖z' - y₁‖ + ‖y₁ - y‖ := by
      calc ‖z' - y‖ = ‖(z' - y₁) + (y₁ - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev y₁ y] at this
    linarith
  have hz'ζ : ‖z' - ζ‖ ≤ 2 * r₀ := by
    have : ‖z' - ζ‖ ≤ ‖z' - y₁‖ + ‖y₁ - ζ‖ := by
      calc ‖z' - ζ‖ = ‖(z' - y₁) + (y₁ - ζ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev y₁ ζ] at this
    linarith
  have hBK : closedBall z' (R / 2) ⊆ closedBall ζ (3 * ρ) := fun ξ hξ ↦ by
    rw [mem_closedBall_iff_norm] at hξ ⊢
    have : ‖ξ - ζ‖ ≤ ‖ξ - z'‖ + ‖z' - ζ‖ := by
      calc ‖ξ - ζ‖ = ‖(ξ - z') + (z' - ζ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hz'K : z' ∈ closedBall ζ (3 * ρ) := hBK (mem_closedBall_self (by linarith))
  -- the barrier
  obtain ⟨α, hα, w, hw, -, hwK, hwΔ⟩ :=
    exists_chartBarrier z (isCompact_closedBall ζ (3 * ρ)) hKT y hR
  have hw1 : ∀ ξ ∈ closedBall ζ (3 * ρ), w (φ.symm ξ) < 1 := fun ξ hξ ↦ by
    rw [hwK ξ hξ, smpBarrier]
    have h1 : Real.exp (-α * ‖ξ - y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ - y‖])
    linarith [Real.exp_pos (-α * R ^ 2)]
  -- a positive lower bound of `u` on the part of the sphere inside `closedBall y R`
  set T : Set (𝔼 n) := closedBall y R ∩ sphere z' (R / 2) with hT'
  have hTsub : T ⊆ closedBall ζ (3 * ρ) := fun ξ hξ ↦
    hBK (sphere_subset_closedBall hξ.2)
  have hTc : IsCompact T := (isCompact_closedBall y R).inter_right isClosed_sphere
  have hTpos : ∀ ξ ∈ T, 0 < F ξ := fun ξ hξ ↦ by
    refine lt_of_le_of_ne (hF0 ξ (hTsub hξ)) fun h0 ↦ ?_
    have := huniq ξ hξ.1 ⟨hTsub hξ, h0.symm⟩
    have h2 := mem_sphere_iff_norm.mp hξ.2
    rw [this, sub_self, norm_zero] at h2
    linarith
  obtain ⟨c, hc0, hcT⟩ := hTc.exists_forall_le' (hFc.mono hTsub) hTpos
  -- comparison on `A`
  have hrcl : closedBall z' (R / 2) ⊆ φ.target := hBK.trans hKT
  set A := chartBall z z' (R / 2) with hA
  have hAo : IsOpen A := isOpen_chartBall z z' (R / 2)
  have hclA := closure_chartBall_subset hrcl
  have hAΩ : closure A ⊆ Ω := fun x hx ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := hclA hx
    exact hKΩ ξ (hBK hξ)
  have hcomp := smp_comparison_smul hμ hΩ hu hsuper hAo hAΩ (isCompact_closure_chartBall hrcl)
    (closure_chartBall_ne_univ hn hrcl) hw hc0.le
    (fun x hx ↦ by
      obtain ⟨hxs', hxb'⟩ := hx
      have hξ : φ x ∈ ball z' (R / 2) := hxb'
      have hξK := hBK (ball_subset_closedBall hξ)
      have hxe : x = φ.symm (φ x) := (φ.left_inv hxs').symm
      rw [hxe]
      refine (hwΔ (φ x) hξK ?_ ?_).le
      · have h1 := mem_ball_iff_norm.mp hξ
        have : ‖z' - y‖ ≤ ‖z' - φ x‖ + ‖φ x - y‖ := by
          calc ‖z' - y‖ = ‖(z' - φ x) + (φ x - y)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev z' (φ x)] at this
        linarith
      · have h1 := mem_ball_iff_norm.mp hξ
        have : ‖φ x - y‖ ≤ ‖φ x - z'‖ + ‖z' - y‖ := by
          calc ‖φ x - y‖ = ‖(φ x - z') + (z' - y)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        linarith)
    (fun x hx ↦ by
      obtain ⟨hxs', hnorm⟩ := frontier_chartBall hrcl hx
      have hξK : φ x ∈ closedBall ζ (3 * ρ) :=
        hBK (mem_closedBall_iff_norm.mpr hnorm.le)
      have hxe : x = φ.symm (φ x) := (φ.left_inv hxs').symm
      have hux : 0 ≤ u x := hu0 x (by rw [hxe]; exact hKΩ _ hξK)
      have hwx : w x = smpBarrier α R y (φ x) := by
        have := hwK _ hξK; rwa [φ.left_inv hxs'] at this
      by_cases hin : ‖φ x - y‖ ≤ R
      · have hxT : φ x ∈ T := ⟨mem_closedBall_iff_norm.mpr hin, mem_sphere_iff_norm.mpr hnorm⟩
        have h1 := hcT _ hxT
        have h2 := hw1 _ hξK
        have hFx : F (φ x) = u x := by simp only [hF]; rw [φ.left_inv hxs']
        rw [← hFx]
        have h3 : w x < 1 := by rwa [φ.left_inv hxs'] at h2
        nlinarith
      · push Not at hin
        have : w x < 0 := by
          rw [hwx, smpBarrier, sub_neg]
          exact Real.exp_lt_exp.mpr (by nlinarith [sq_nonneg R, mul_self_lt_mul_self hR.le hin])
        nlinarith)
  -- viscosity contradiction at `q`
  set q := φ.symm z' with hq
  have hqA : q ∈ A := symm_mem_chartBall (r := R / 2) (hKT hz'K) (mem_ball_self (by linarith))
  have hqΩ : q ∈ Ω := hKΩ _ hz'K
  have hwq : w q = 0 := by
    rw [hq, hwK z' hz'K, smpBarrier, hzy]; simp
  have huq : u q = 0 := hz'Z.2
  have hvis := smp_viscosity hμ hΩ hu hsuper (h := fun x ↦ c * w x) (contMDiff_const.mul hw)
    hqΩ (by rw [hwq, huq, mul_zero]) (Filter.mem_of_superset (hAo.mem_nhds hqA) hcomp)
  rw [rlap_const_mul_apply c ((hw.of_le (by simp)) q)] at hvis
  have hpos : 0 < rlap (𝔼 n) w q :=
    hwΔ z' hz'K (by rw [hzy]; linarith) (by rw [hzy]; linarith)
  nlinarith

/-- **Theorem 12.13 (strong maximum principle, intermediate form).** Let `M` be complete and
connected, `Ω ⊂ M` open and connected, `u` locally Lipschitz on `Ω`, continuous on `closure Ω`, with
`Δ u ≤ 0` very weakly on `Ω` (`∫ u Δφ ≤ 0` for smooth `φ ≥ 0` with compact support in `Ω`) and
`u ≥ 0` on `Ω`.  If `u x₀ = 0` for some `x₀ ∈ Ω`, then `u ≡ 0` on `Ω`. -/
theorem strong_maximum_principle_lip (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsConnected Ω) {u : M → ℝ} (hu : LocallyLipschitzOn Ω u)
    (hcont : ContinuousOn u (closure Ω))
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {x₀ : M} (hx₀ : x₀ ∈ Ω) (hux₀ : u x₀ = 0) : ∀ x ∈ Ω, u x = 0 := by
  have _ := hcont
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _
    rw [eq_of_finrank_zero_manifold x x₀]; exact hux₀
  have hopen : ∀ z ∈ Ω, u z = 0 → ∀ᶠ x in 𝓝 z, u x = 0 := fun z hz huz ↦
    smp_local_open hn hμ hΩ hu hsuper hu0 hz huz
  have hv : IsOpen (Ω ∩ u ⁻¹' {0}ᶜ) :=
    hu.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hsub := hΩc.isPreconnected.subset_left_of_subset_union (u := interior {x | u x = 0})
    (v := Ω ∩ u ⁻¹' {0}ᶜ) isOpen_interior hv
    (Set.disjoint_left.mpr fun x hx hx' ↦ by
      have h0 : u x = 0 := interior_subset hx
      exact hx'.2 h0)
    (fun x hx ↦ by
      by_cases h : u x = 0
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hopen x hx h))
      · exact Or.inr ⟨hx, h⟩)
    ⟨x₀, hx₀, mem_interior_iff_mem_nhds.mpr (hopen x₀ hx₀ hux₀)⟩
  exact fun x hx ↦ interior_subset (hsub hx)

end RicciGeometry
