module

public import RicciGeometry.Analysis.WeakSubsolTest
public import RicciGeometry.Analysis.MoserCaccioppoli

/-!
# Limit Sobolev inequality (13) for `H^{1,2}_loc` limits

`mw_sobolev_limit`: the local Sobolev inequality `integral_sq_rpow_le_sobolev` for compactly supported
smooth functions in a ball passes to `L²`-limits (Fatou on the left, `L²` convergence on the right),
in `ℝ≥0∞` form, for a sequence `w_j` of smooth functions vanishing off a compact `K ⊆ B_r(p)` whose
values and gradients are dominated by `A_j + (limit)` with `A_j → 0` in `L²(K)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Minkowski: `∫⁻ f² ≤ ((∫⁻ A²)^{1/2} + (∫⁻ B²)^{1/2})²` if `f ≤ A + B` a.e. -/
theorem lintegral_sq_le_add_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f A B : α → ℝ≥0∞}
    (hA : AEMeasurable A ν) (hB : AEMeasurable B ν) (h : ∀ᵐ x ∂ν, f x ≤ A x + B x) :
    ∫⁻ x, f x ^ 2 ∂ν ≤ ((∫⁻ x, A x ^ 2 ∂ν) ^ (1 / 2 : ℝ) + (∫⁻ x, B x ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
  have hM := ENNReal.lintegral_Lp_add_le (μ := ν) hA hB (p := 2) (by norm_num)
  have e : ∀ g : α → ℝ≥0∞, ∫⁻ x, g x ^ (2 : ℝ) ∂ν = ∫⁻ x, g x ^ 2 ∂ν := fun g ↦
    lintegral_congr fun x ↦ by simp
  have h1 : ∫⁻ x, f x ^ 2 ∂ν ≤ ∫⁻ x, (A + B) x ^ (2 : ℝ) ∂ν := by
    rw [e]
    exact lintegral_mono_ae (by filter_upwards [h] with x hx; exact pow_le_pow_left' hx 2)
  refine h1.trans ?_
  have h2 : ∫⁻ x, (A + B) x ^ (2 : ℝ) ∂ν =
      ((∫⁻ x, (A + B) x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [h2, e A, e B] at *
  exact pow_le_pow_left' hM 2

/-- The upper bound of `lintegral_sq_le_add_sq` tends to `∫⁻ B²` when `∫⁻ A_j² → 0`. -/
theorem tendsto_add_sq_bound {a : ℕ → ℝ≥0∞} (c : ℝ≥0∞) (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j ↦ (a j ^ (1 / 2 : ℝ) + c ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 c) := by
  have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  have h2 : Tendsto (fun j ↦ (a j ^ (1 / 2 : ℝ) + c ^ (1 / 2 : ℝ)) ^ 2) atTop
      (𝓝 ((0 + c ^ (1 / 2 : ℝ)) ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp (h1.add_const (c ^ (1 / 2 : ℝ)))
  have e : ((0 : ℝ≥0∞) + c ^ (1 / 2 : ℝ)) ^ 2 = c := by
    rw [zero_add, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rwa [e] at h2

/-- `(V⁻¹ a)^{1/s} ≤ R ↔ a ≤ V R^s`. -/
theorem enn_rpow_inv_mul_le_iff {V a R : ℝ≥0∞} (hV0 : V ≠ 0) (hVT : V ≠ ⊤) {s : ℝ} (hs : 0 < s) :
    (V⁻¹ * a) ^ (1 / s) ≤ R ↔ a ≤ V * R ^ s := by
  constructor
  · intro h
    have h1 := ENNReal.rpow_le_rpow h hs.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one] at h1
    calc a = V * (V⁻¹ * a) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hV0 hVT, one_mul]
      _ ≤ V * R ^ s := by gcongr
  · intro h
    have h1 : V⁻¹ * a ≤ R ^ s := by
      calc V⁻¹ * a ≤ V⁻¹ * (V * R ^ s) := by gcongr
        _ = R ^ s := by rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVT, one_mul]
    have := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / s)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one] at this

/-- Fatou along an a.e. convergent sequence. -/
theorem lintegral_le_liminf_of_ae_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : ℕ → α → ℝ≥0∞} {G : α → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) ν)
    (h : ∀ᵐ x ∂ν, Tendsto (fun j ↦ F j x) atTop (𝓝 (G x))) :
    ∫⁻ x, G x ∂ν ≤ liminf (fun j ↦ ∫⁻ x, F j x ∂ν) atTop := by
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' hF)
  filter_upwards [h] with x hx using (hx.liminf_eq).symm.le

section

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- For a continuous nonnegative function vanishing off a compact `K`:
`ofReal (∫ f) = ∫⁻_K ofReal f`. -/
theorem ofReal_integral_eq_setLIntegral {μ : Measure M} [IsLocallyFiniteMeasure μ] {K : Set M}
    (hK : IsCompact K) {f : M → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hfK : ∀ x ∉ K, f x = 0) :
    ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x in K, ENNReal.ofReal (f x) ∂μ := by
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hfK)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)]
  refine (setLIntegral_eq_of_support_subset ?_).symm
  intro x hx
  by_contra hxK
  exact hx (by simp [hfK x hxK])

variable [CompleteSpace M] [ConnectedSpace M]

/-- **Limit Sobolev inequality (13)** (`ℝ≥0∞` form): see the module docstring. -/
theorem mw_sobolev_limit (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {K : Set M} (hK : IsCompact K)
    (hKB : K ⊆ eball p (ENNReal.ofReal r)) {w : ℕ → M → ℝ} (hw : ∀ j, CMDiff ∞ (w j))
    (hw0 : ∀ j, ∀ x ∉ K, w j x = 0) {h : M → ℝ} {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    {A A' : ℕ → M → ℝ≥0∞} (hA : ∀ j, AEMeasurable (A j) (μ.restrict K))
    (hA' : ∀ j, AEMeasurable (A' j) (μ.restrict K))
    (hWn : AEMeasurable (fun x ↦ ‖W x‖ₑ) (μ.restrict K))
    (hhn : AEMeasurable (fun x ↦ ‖h x‖ₑ) (μ.restrict K))
    (hAt : Tendsto (fun j ↦ ∫⁻ x in K, A j x ^ 2 ∂μ) atTop (𝓝 0))
    (hA't : Tendsto (fun j ↦ ∫⁻ x in K, A' j x ^ 2 ∂μ) atTop (𝓝 0))
    (hgrad : ∀ j, ∀ x ∈ K, ‖rgrad (E := 𝔼 n) (w j) x‖ₑ ≤ A j x + ‖W x‖ₑ)
    (hval : ∀ j, ∀ x ∈ K, ‖w j x‖ₑ ≤ A' j x + ‖h x‖ₑ)
    (hae : ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ x ∂μ.restrict K, Tendsto (fun j ↦ w (ms j) x) atTop (𝓝 (h x))) :
    ((μ (eball p (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ x in K, ENNReal.ofReal ((h x ^ 2) ^ sobExp n) ∂μ) ^ (1 / sobExp n) ≤
      ENNReal.ofReal (sobConst n) * ((μ (eball p (ENNReal.ofReal r)))⁻¹ *
        (ENNReal.ofReal (r ^ 2) * ∫⁻ x in K, ‖W x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x in K, ‖h x‖ₑ ^ 2 ∂μ)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set s := sobExp n with hs
  have hs0 : 0 < s := sobExp_pos n
  set B := eball p (ENNReal.ofReal r) with hB
  set VE := μ B with hVE
  have hV0 : VE ≠ 0 := (measure_eball_pos hμ p hr).ne'
  have hVT : VE ≠ ⊤ := (measure_eball_lt_top_of_connected hμ p r)
  set V := μ.real B with hV
  have hVpos : 0 < V := ENNReal.toReal_pos hV0 hVT
  have hVE : ENNReal.ofReal V = VE := ENNReal.ofReal_toReal hVT
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hts : ∀ j, tsupport (w j) ⊆ K := fun j ↦
    closure_minimal (fun x hx ↦ by by_contra hc; exact hx (hw0 j x hc)) hK.isClosed
  -- the three sequences
  set a : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ x in K, ENNReal.ofReal ((w j x ^ 2) ^ s) ∂μ with ha
  set b : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w j) x‖ₑ ^ 2 ∂μ with hb
  set c : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ x in K, ‖w j x‖ₑ ^ 2 ∂μ with hc
  -- the Sobolev inequality for each `j`, in `ℝ≥0∞` form
  have hSob : ∀ j, a j ≤ VE * (ENNReal.ofReal (sobConst n) *
      (VE⁻¹ * (ENNReal.ofReal (r ^ 2) * b j + 2 * c j))) ^ s := by
    intro j
    have hw2 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 (w j) := (hw j).of_le (by simp)
    have hcs : HasCompactSupport (w j) := HasCompactSupport.intro hK (hw0 j)
    have hS : ((∫ x, (w j x ^ 2) ^ s ∂μ) / V) ^ (1 / s) ≤ sobConst n *
        ((r ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) (w j) x‖ ^ 2 ∂μ + 2 * ∫ x, w j x ^ 2 ∂μ) / V) :=
      integral_sq_rpow_le_sobolev hn hk hRic hμ hr hkr hw2 hcs ((hts j).trans hKB)
    have hq0 : ∀ x, 0 ≤ (w j x ^ 2) ^ s := fun x ↦ Real.rpow_nonneg (sq_nonneg _) _
    have ea : ENNReal.ofReal (∫ x, (w j x ^ 2) ^ s ∂μ) = a j :=
      ofReal_integral_eq_setLIntegral hK (((hw j).continuous.pow 2).rpow_const fun x ↦
        Or.inr hs0.le) hq0 fun x hx ↦ by simp [hw0 j x hx, Real.zero_rpow hs0.ne']
    have hg0 : ∀ x ∉ K, ‖rgrad (E := 𝔼 n) (w j) x‖ ^ 2 = 0 := fun x hx ↦ by
      rw [norm_rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hx (hts j h'))]; ring
    have eb : ENNReal.ofReal (∫ x, ‖rgrad (E := 𝔼 n) (w j) x‖ ^ 2 ∂μ) = b j := by
      rw [ofReal_integral_eq_setLIntegral (f := fun x ↦ ‖rgrad (E := 𝔼 n) (w j) x‖ ^ 2) hK
        ((continuous_norm_rgrad_of_two hw2).pow 2) (fun x ↦ sq_nonneg _) hg0]
      exact setLIntegral_congr_fun hKm fun x _ ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    have ec : ENNReal.ofReal (∫ x, w j x ^ 2 ∂μ) = c j := by
      rw [ofReal_integral_eq_setLIntegral (f := fun x ↦ w j x ^ 2) hK ((hw j).continuous.pow 2)
        (fun x ↦ sq_nonneg _) fun x hx ↦ by simp [hw0 j x hx]]
      exact setLIntegral_congr_fun hKm fun x _ ↦ by
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    -- `ofReal` of both sides
    have h1 := ENNReal.ofReal_le_ofReal hS
    have hXnn : 0 ≤ ∫ x, (w j x ^ 2) ^ s ∂μ := integral_nonneg hq0
    have hBnn : 0 ≤ ∫ x, ‖rgrad (E := 𝔼 n) (w j) x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hCnn : 0 ≤ ∫ x, w j x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hXnn hVpos.le) (one_div_nonneg.2 hs0.le),
      ENNReal.ofReal_div_of_pos hVpos, ea, hVE, ENNReal.ofReal_mul (sobConst_nonneg n),
      ENNReal.ofReal_div_of_pos hVpos, ENNReal.ofReal_add (mul_nonneg (sq_nonneg r) hBnn)
        (mul_nonneg zero_le_two hCnn), ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_mul
        zero_le_two, eb, ec, hVE] at h1
    have h2 : (VE⁻¹ * a j) ^ (1 / s) ≤ ENNReal.ofReal (sobConst n) *
        (VE⁻¹ * (ENNReal.ofReal (r ^ 2) * b j + 2 * c j)) := by
      simpa [div_eq_mul_inv, mul_comm, ENNReal.ofReal_ofNat] using h1
    exact (enn_rpow_inv_mul_le_iff hV0 hVT hs0).1 h2
  -- the limit of the right-hand sides
  set Bl := ∫⁻ x in K, ‖W x‖ₑ ^ 2 ∂μ with hBl
  set Cl := ∫⁻ x in K, ‖h x‖ₑ ^ 2 ∂μ with hCl
  set Ψ : ℝ≥0∞ → ℝ≥0∞ := fun z ↦ VE * (ENNReal.ofReal (sobConst n) * (VE⁻¹ * z)) ^ s with hΨ
  have hΨc : Continuous Ψ :=
    (ENNReal.continuous_const_mul hVT).comp ((ENNReal.continuous_rpow_const (y := s)).comp
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.2 hV0))))
  have hΨm : Monotone Ψ := fun x y hxy ↦ by simp only [hΨ]; gcongr
  have hb : ∀ j, b j ≤ ((∫⁻ x in K, A j x ^ 2 ∂μ) ^ (1 / 2 : ℝ) + Bl ^ (1 / 2 : ℝ)) ^ 2 := fun j ↦
    lintegral_sq_le_add_sq (hA j) hWn ((ae_restrict_iff' hKm).2 (Eventually.of_forall (hgrad j)))
  have hc' : ∀ j, c j ≤ ((∫⁻ x in K, A' j x ^ 2 ∂μ) ^ (1 / 2 : ℝ) + Cl ^ (1 / 2 : ℝ)) ^ 2 := fun j ↦
    lintegral_sq_le_add_sq (hA' j) hhn ((ae_restrict_iff' hKm).2 (Eventually.of_forall (hval j)))
  set Zp : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (r ^ 2) *
    ((∫⁻ x in K, A j x ^ 2 ∂μ) ^ (1 / 2 : ℝ) + Bl ^ (1 / 2 : ℝ)) ^ 2 +
    2 * ((∫⁻ x in K, A' j x ^ 2 ∂μ) ^ (1 / 2 : ℝ) + Cl ^ (1 / 2 : ℝ)) ^ 2 with hZp
  have hZt : Tendsto Zp atTop (𝓝 (ENNReal.ofReal (r ^ 2) * Bl + 2 * Cl)) :=
    (ENNReal.Tendsto.const_mul (tendsto_add_sq_bound Bl hAt) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (tendsto_add_sq_bound Cl hA't) (Or.inr (by simp)))
  have hbound : ∀ j, a j ≤ Ψ (Zp j) := fun j ↦ (hSob j).trans (hΨm (add_le_add
    (mul_le_mul' le_rfl (hb j)) (mul_le_mul' le_rfl (hc' j))))
  -- Fatou
  obtain ⟨ms, hms, hlim⟩ := hae
  have hmeas : ∀ j, AEMeasurable (fun x ↦ ENNReal.ofReal ((w (ms j) x ^ 2) ^ s)) (μ.restrict K) :=
    fun j ↦ (((hw (ms j)).continuous.pow 2).rpow_const fun x ↦ Or.inr hs0.le).measurable.ennreal_ofReal
      |>.aemeasurable
  have hF := lintegral_le_liminf_of_ae_tendsto (ν := μ.restrict K) hmeas
    (G := fun x ↦ ENNReal.ofReal ((h x ^ 2) ^ s)) (by
      filter_upwards [hlim] with x hx
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((((continuous_pow 2).rpow_const (fun x ↦ Or.inr hs0.le)).tendsto _).comp hx))
  have hZt' : Tendsto (fun j ↦ Zp (ms j)) atTop (𝓝 (ENNReal.ofReal (r ^ 2) * Bl + 2 * Cl)) :=
    hZt.comp hms.tendsto_atTop
  have hΨt := (hΨc.tendsto _).comp hZt'
  have hfinal : ∫⁻ x in K, ENNReal.ofReal ((h x ^ 2) ^ s) ∂μ ≤
      Ψ (ENNReal.ofReal (r ^ 2) * Bl + 2 * Cl) := by
    refine hF.trans ?_
    rw [← hΨt.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun j ↦ hbound (ms j))
  exact (enn_rpow_inv_mul_le_iff hV0 hVT hs0).2 hfinal

end

end RicciGeometry
