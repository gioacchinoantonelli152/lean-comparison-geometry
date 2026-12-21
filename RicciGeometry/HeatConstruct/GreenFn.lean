module

public import RicciGeometry.HeatConstruct.L2Basic
public import RicciGeometry.Poisson.ClosedPoisson
public import RicciGeometry.Analysis.Liouville

/-!
# The Green operator on smooth mean-zero functions (heat-kernel construction)

On a closed connected Riemannian manifold, for smooth `f` with `∫ f dμ = 0`:

* `heatGreen_exists`: there is a smooth `u` with `Δu = -f` and `∫ u dμ = 0`;
* `heatGreen_unique`: such a `u` is unique (a harmonic function is constant: Green's identity
  gives `∇u = 0`);
* `heatGreenFn hn hμ f`: this `u` (and `0` if `f` is not smooth of mean zero); characterization
  `heatGreenFn_spec`, `heatGreenFn_eq_of`;
* linearity `heatGreenFn_add`, `heatGreenFn_smul`.

Sign convention: `G` inverts `-Δ`, which is a positive operator.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- A continuous function on a closed manifold is integrable for the Riemannian volume. -/
theorem heatGreen_integrable (hμ : IsRiemannianVolume n M μ) {g : M → ℝ} (hg : Continuous g) :
    Integrable g μ :=
  haveI := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The volume of a nonempty closed manifold is positive. -/
theorem heatGreen_volume_pos [Nonempty M] (hμ : IsRiemannianVolume n M μ) :
    0 < μ.real univ := by
  have := heatL2_isFiniteMeasure hμ
  have := heatL2_isOpenPosMeasure hμ
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top _ _)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] in
theorem heatGreen_rlap_add {f g : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (x : M) :
    rlap (𝔼 n) (f + g) x = rlap (𝔼 n) f x + rlap (𝔼 n) g x :=
  rlap_add_apply ((hf x).of_le (by simp)) ((hg x).of_le (by simp))

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] in
theorem heatGreen_rlap_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (x : M) :
    rlap (𝔼 n) (c • f) x = c * rlap (𝔼 n) f x :=
  rlap_const_mul_apply c ((hf x).of_le (by simp))

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] in
theorem heatGreen_rlap_sub {f g : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (x : M) :
    rlap (𝔼 n) (f - g) x = rlap (𝔼 n) f x - rlap (𝔼 n) g x := by
  have e : f - g = f + (-1 : ℝ) • g := by ext z; simp [sub_eq_add_neg]
  have hg' : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ((-1 : ℝ) • g) := by
    have h : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ (-1 : ℝ) * g x) := contMDiff_const.mul hg
    exact h
  rw [e, heatGreen_rlap_add hf hg', heatGreen_rlap_smul _ hg]
  ring

/-- **Existence for the Poisson problem with mean-zero normalization.** -/
theorem heatGreen_exists (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u ∧ (∀ x, rlap (𝔼 n) u x = -f x) ∧
      ∫ x, u x ∂μ = 0 := by
  obtain ⟨u, hu, hΔ⟩ := exists_poisson_closed (n := n) (M := M) hn hμ
    (f := fun x ↦ -f x) hf.neg (by rw [integral_neg, hf0, neg_zero])
  have := heatL2_isFiniteMeasure hμ
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨u, hu, hΔ, ?_⟩
    rw [Subsingleton.elim μ 0]; simp
  set V : ℝ := μ.real univ with hV
  have hVpos : 0 < V := heatGreen_volume_pos hμ
  set c : ℝ := (∫ x, u x ∂μ) / V with hc
  refine ⟨fun x ↦ u x + (-c), hu.add contMDiff_const, fun x ↦ ?_, ?_⟩
  · rw [rlap_add_const_of_contMDiffAt (-c) ((hu x).of_le (by simp)), hΔ]
  · rw [integral_add (heatGreen_integrable hμ hu.continuous) (integrable_const _),
      integral_const, smul_eq_mul]
    have : V * -c = -(∫ x, u x ∂μ) := by rw [hc]; field_simp
    rw [← hV, this]; ring

/-- **Uniqueness**: smooth functions with the same Laplacian and the same mean coincide. -/
theorem heatGreen_unique (hμ : IsRiemannianVolume n M μ) {u₁ u₂ : M → ℝ}
    (h₁ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u₁) (h₂ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u₂)
    (hΔ : ∀ x, rlap (𝔼 n) u₁ x = rlap (𝔼 n) u₂ x) (hm : ∫ x, u₁ x ∂μ = ∫ x, u₂ x ∂μ) :
    u₁ = u₂ := by
  funext p
  haveI : Nonempty M := ⟨p⟩
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := heatL2_isOpenPosMeasure hμ
  set w : M → ℝ := u₁ - u₂ with hw
  have hws : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ w := h₁.sub h₂
  have hΔw : ∀ x, rlap (𝔼 n) w x = 0 := fun x ↦ by
    rw [hw, heatGreen_rlap_sub h₁ h₂, hΔ x, sub_self]
  have hgreen := integral_mul_rlap hμ (f := w) (h := w) (hws.of_le (by simp))
    (hws.of_le (by simp)) isCompact_univ (K := univ) (fun z hz ↦ absurd (mem_univ z) hz)
  have hsq : ∫ z, ‖rgrad (E := 𝔼 n) w z‖ ^ 2 ∂μ = 0 := by
    have e1 : (fun z ↦ w z * rlap (𝔼 n) w z) = fun _ ↦ 0 := funext fun z ↦ by rw [hΔw z, mul_zero]
    rw [e1, integral_zero] at hgreen
    have e2 : (fun z ↦ ⟪rgrad (E := 𝔼 n) w z, rgrad (E := 𝔼 n) w z⟫) =
        fun z ↦ ‖rgrad (E := 𝔼 n) w z‖ ^ 2 := funext fun z ↦ real_inner_self_eq_norm_sq _
    rw [e2] at hgreen
    linarith
  have hcont := (continuous_norm_rgrad (n := n) (M := M) hws).pow 2
  have hgrad : ∀ z, rgrad (E := 𝔼 n) w z = 0 := fun z ↦ by
    by_contra hne
    have hpos : 0 < ∫ z, ‖rgrad (E := 𝔼 n) w z‖ ^ 2 ∂μ :=
      hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
        (fun _ ↦ sq_nonneg _) (x := z) (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
    linarith
  obtain ⟨c, hc⟩ := eq_const_of_rgrad_eq_zero (n := n) (u := w)
    (fun z ↦ (hws z).mdifferentiableAt (by simp)) hgrad
  have hint : ∫ x, w x ∂μ = 0 := by
    rw [hw]
    have : (u₁ - u₂) = fun x ↦ u₁ x - u₂ x := rfl
    rw [this, integral_sub (heatGreen_integrable hμ h₁.continuous)
      (heatGreen_integrable hμ h₂.continuous), hm, sub_self]
  have hcV : c * μ.real univ = 0 := by
    have h1 : ∫ x, w x ∂μ = μ.real univ • c := by
      rw [show w = fun _ ↦ c from funext hc, integral_const]
    rw [smul_eq_mul] at h1
    linarith
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 hcV with h | h
    · exact h
    · exact absurd h (heatGreen_volume_pos hμ).ne'
  have := hc p
  rw [hc0] at this
  simpa [hw, sub_eq_zero] using this

open Classical in
/-- **The Green function on smooth mean-zero functions**: for `f` smooth with `∫ f = 0`,
the unique smooth `u` with `Δu = -f` and `∫ u = 0` (so `G` inverts `-Δ`); `0` otherwise. -/
def heatGreenFn (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (f : M → ℝ) : M → ℝ :=
  if h : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f ∧ ∫ x, f x ∂μ = 0 then
    Classical.choose (heatGreen_exists hn hμ h.1 h.2)
  else 0

/-- Characterization of `heatGreenFn`: smooth, `Δ(Gf) = -f`, mean zero. -/
theorem heatGreenFn_spec (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (heatGreenFn hn hμ f) ∧
      (∀ x, rlap (𝔼 n) (heatGreenFn hn hμ f) x = -f x) ∧ ∫ x, heatGreenFn hn hμ f x ∂μ = 0 := by
  have h : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f ∧ ∫ x, f x ∂μ = 0 := ⟨hf, hf0⟩
  rw [heatGreenFn, dif_pos h]
  exact Classical.choose_spec (heatGreen_exists hn hμ h.1 h.2)

/-- Uniqueness form: any smooth mean-zero solution of `Δu = -f` is `Gf`. -/
theorem heatGreenFn_eq_of (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f u : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0)
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u) (hΔ : ∀ x, rlap (𝔼 n) u x = -f x)
    (hu0 : ∫ x, u x ∂μ = 0) : heatGreenFn hn hμ f = u := by
  obtain ⟨h1, h2, h3⟩ := heatGreenFn_spec hn hμ hf hf0
  exact heatGreen_unique hμ h1 hu (fun x ↦ by rw [h2, hΔ]) (by rw [h3, hu0])

theorem heatGreenFn_add (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0)
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hg0 : ∫ x, g x ∂μ = 0) :
    heatGreenFn hn hμ (f + g) = heatGreenFn hn hμ f + heatGreenFn hn hμ g := by
  obtain ⟨f1, f2, f3⟩ := heatGreenFn_spec hn hμ hf hf0
  obtain ⟨g1, g2, g3⟩ := heatGreenFn_spec hn hμ hg hg0
  have hs0 : ∫ x, (f + g) x ∂μ = 0 := by
    show ∫ x, (f x + g x) ∂μ = 0
    rw [integral_add (heatGreen_integrable hμ hf.continuous) (heatGreen_integrable hμ hg.continuous),
      hf0, hg0, add_zero]
  refine heatGreenFn_eq_of hn hμ (hf.add hg) hs0 (f1.add g1) (fun x ↦ ?_) ?_
  · rw [heatGreen_rlap_add f1 g1, f2, g2]; simp; ring
  · show ∫ x, (heatGreenFn hn hμ f x + heatGreenFn hn hμ g x) ∂μ = 0
    rw [integral_add (heatGreen_integrable hμ f1.continuous) (heatGreen_integrable hμ g1.continuous),
      f3, g3, add_zero]

theorem heatGreenFn_smul (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    heatGreenFn hn hμ (c • f) = c • heatGreenFn hn hμ f := by
  obtain ⟨f1, f2, f3⟩ := heatGreenFn_spec hn hμ hf hf0
  have hs0 : ∫ x, (c • f) x ∂μ = 0 := by
    show ∫ x, c * f x ∂μ = 0
    rw [integral_const_mul, hf0, mul_zero]
  have hcf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ c * f x) := contMDiff_const.mul hf
  have hcu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ c * heatGreenFn hn hμ f x) :=
    contMDiff_const.mul f1
  refine heatGreenFn_eq_of hn hμ hcf hs0 hcu
    (fun x ↦ ?_) ?_
  · rw [heatGreen_rlap_smul c f1, f2]; simp
  · show ∫ x, c * heatGreenFn hn hμ f x ∂μ = 0
    rw [integral_const_mul, f3, mul_zero]

end RicciGeometry
