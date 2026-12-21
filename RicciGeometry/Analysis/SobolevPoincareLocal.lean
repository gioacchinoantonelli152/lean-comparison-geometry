module

public import RicciGeometry.Analysis.SobolevPoincareLocalLevel
public import Mathlib.Analysis.Convex.Integral

/-!
# Theorem 14.5 (local Sobolev–Poincaré inequality)

Lecture notes, p. 84. For `M` complete and connected, `n ≥ 2`, `Ric ≥ (n − 1)k`, `k ≤ 0`, `u` smooth,
`(⨍_{B_R(p)} |u − u_{B_R(p)}|^{n/(n−1)})^{(n−1)/n} ≤ C(n, kR²) R ⨍_{B_R(p)} |∇u|`,
with `C = sobPoincConst n (k R²)`.

Proof: Lemma 14.9 applied to the smooth truncations `truncLevel t ∘ (±(u − c))`,
`c = u_{B_{R/8}}`, a dyadic layer cake, then replacement of `c` by `u_B` (Jensen).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

theorem rpow_add_le_real {q : ℝ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq
  exact_mod_cast this

/-- Jensen: `(⨍_s f)^q ≤ ⨍_s f^q` for `f ≥ 0`, `q ≥ 1`. -/
theorem avg_rpow_le_avg_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs0 : μ s ≠ 0) (hsT : μ s ≠ ⊤) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {q : ℝ} (hq : 1 ≤ q)
    (hi : IntegrableOn f s μ) (hiq : IntegrableOn (fun x ↦ f x ^ q) s μ) :
    (⨍ x in s, f x ∂μ) ^ q ≤ ⨍ x in s, f x ^ q ∂μ :=
  ConvexOn.map_set_average_le (convexOn_rpow hq)
    (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by linarith))) isClosed_Ici hs0 hsT
    (Filter.Eventually.of_forall fun x ↦ Set.mem_Ici.2 (hf0 x)) hi hiq

theorem le_of_forall_pos_le_rpow {S α b β q : ℝ} (hq : 0 < q)
    (h : ∀ ε : ℝ, 0 < ε → S ≤ α * (b + ε) ^ q + β) : S ≤ α * b ^ q + β := by
  have hc : Continuous fun ε : ℝ ↦ α * (b + ε) ^ q + β :=
    (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      (fun _ ↦ Or.inr hq.le))).add continuous_const
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε ↦ h ε hε)
  simpa using this

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

theorem one_div_hedbergExp (n : ℕ) : 1 / hedbergExp n = ((n : ℝ) - 1) / n := by
  unfold hedbergExp; rw [one_div_div]

/-- **Theorem 14.5 (local Sobolev–Poincaré inequality)** (lecture notes, p. 84). Let `(Mⁿ, g)`,
`n ≥ 2`, be complete and connected with `Ric ≥ (n − 1)k`, `k ≤ 0`, `μ` its Riemannian volume, `u`
smooth, `R > 0`. Then
`(⨍_{B_R(p)} |u − ⨍_{B_R(p)} u|^{n/(n−1)})^{(n−1)/n} ≤ C(n, kR²) R ⨍_{B_R(p)} |∇u|`,
`C = sobPoincConst n (kR²)`; for `k = 0` the constant is `sobPoincConst n 0`, depending only on `n`. -/
theorem sobolev_poincare [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R) :
    (⨍ x in eball p (ENNReal.ofReal R),
        |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
        ^ (((n : ℝ) - 1) / n) ≤
      sobPoincConst n (k * R ^ 2) * R * ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have hn1 : 1 ≤ n := by omega
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hq1 : 1 ≤ hedbergExp n := one_le_hedbergExp hn
  have hq0 : 0 < hedbergExp n := by linarith
  rw [← one_div_hedbergExp]
  show (⨍ x in eball p (ENNReal.ofReal R),
        |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ hedbergExp n ∂μ) ^
        (1 / hedbergExp n) ≤ _
  set q := hedbergExp n with hqd
  set B := eball p (ENNReal.ofReal R) with hB
  set B' := eball p (ENNReal.ofReal (R / 8)) with hB'
  have hcpt : ∀ (z : M) (r : ℝ), IsCompact (closedEBall z (ENNReal.ofReal r)) := fun z r ↦
    isCompact_closedEBall_of_complete n z ENNReal.ofReal_ne_top
  have hfinb : ∀ (z : M) (r : ℝ), μ (eball z (ENNReal.ofReal r)) ≠ ⊤ := fun z r ↦
    ((measure_mono eball_subset_closedEBall).trans_lt (hcpt z r).measure_lt_top).ne
  have hint : ∀ {F : M → ℝ}, Continuous F → IntegrableOn F B μ := fun hF ↦
    (hF.continuousOn.integrableOn_compact (hcpt p R)).mono_set eball_subset_closedEBall
  have hpos : μ B ≠ 0 := (measure_eball_pos hμ p hR).ne'
  set V := μ.real B with hV
  have hV0 : 0 < V := ENNReal.toReal_pos hpos (hfinb p R)
  set g : M → ℝ := fun x ↦ ‖rgrad (E := 𝔼 n) u x‖ with hgd
  have hgc : Continuous g := continuous_norm_rgrad hu
  have hgi : IntegrableOn g B μ := hint hgc
  set G := ∫ x in B, g x ∂μ with hGd
  have hG0 : 0 ≤ G := setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ norm_nonneg _
  set c := ⨍ y in B', u y ∂μ with hcd
  set a_ := k * R ^ 2 with had
  have ha0 : a_ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
  set A := poincareConst n a_ / 8 * (massConst n a_ * 4 ^ n) with hAd
  have hP0 := poincareConst_pos n a_
  have hm0 := massConst_nonneg' n a_
  have hA0 : 0 ≤ A := by positivity
  set X := R * (V⁻¹ * G) with hXd
  have hX0 : 0 ≤ X := by positivity
  set b' := A * X with hb'd
  have hb'0 : 0 ≤ b' := by positivity
  -- E1: the small average
  set a := ⨍ y in B', |u y - c| ∂μ with had'
  have hab : a ≤ b' := by
    have hPo := poincare_one_one hn1 hk hRic hμ hu p (R := R / 8) (by positivity)
    have hB2 : eball p (ENNReal.ofReal (2 * (R / 8))) ⊆ B :=
      eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
    have hm2f : μ (eball p (ENNReal.ofReal (2 * (R / 8)))) ≠ ⊤ := hfinb p _
    have hm2pos : 0 < μ.real (eball p (ENNReal.ofReal (2 * (R / 8)))) :=
      ENNReal.toReal_pos (measure_eball_pos hμ p (by positivity)).ne' hm2f
    -- mass comparison
    have hmass : V ≤ massConst n a_ * 4 ^ n * μ.real (eball p (ENNReal.ofReal (2 * (R / 8)))) := by
      have h := measure_eball_le_massConst_mul hn1 hk hRic hμ (p := p) (y := p) (R := R)
        (r := 2 * (R / 8)) hR (mem_eball_self (by simpa using ENNReal.ofReal_pos.2 hR)) (by positivity)
        (by linarith)
      have e : R / (2 * (R / 8)) = 4 := by field_simp; norm_num
      rw [e] at h
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm2f) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
      exact h'
    have hinv : (μ.real (eball p (ENNReal.ofReal (2 * (R / 8)))))⁻¹ ≤
        massConst n a_ * 4 ^ n * V⁻¹ := by
      rw [inv_eq_one_div, div_le_iff₀ hm2pos]
      calc 1 = V * V⁻¹ := (mul_inv_cancel₀ hV0.ne').symm
        _ ≤ (massConst n a_ * 4 ^ n * μ.real (eball p (ENNReal.ofReal (2 * (R / 8))))) * V⁻¹ :=
            by gcongr
        _ = massConst n a_ * 4 ^ n * V⁻¹ * μ.real (eball p (ENNReal.ofReal (2 * (R / 8)))) := by
            ring
    have havg : ⨍ x in eball p (ENNReal.ofReal (2 * (R / 8))), g x ∂μ ≤
        massConst n a_ * 4 ^ n * V⁻¹ * G := by
      rw [setAverage_eq, smul_eq_mul]
      have h1 : ∫ x in eball p (ENNReal.ofReal (2 * (R / 8))), g x ∂μ ≤ G :=
        setIntegral_mono_set hgi (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
          (Filter.Eventually.of_forall hB2)
      have h2 : 0 ≤ ∫ x in eball p (ENNReal.ofReal (2 * (R / 8))), g x ∂μ :=
        setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ norm_nonneg _
      calc _ ≤ (massConst n a_ * 4 ^ n * V⁻¹) * ∫ x in eball p (ENNReal.ofReal (2 * (R / 8))), g x ∂μ :=
            mul_le_mul_of_nonneg_right hinv h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hPc : poincareConst n (k * (R / 8) ^ 2) ≤ poincareConst n a_ :=
      poincareConst_antitoneOn n (by nlinarith [mul_nonneg (neg_nonneg.2 hk) (sq_nonneg R)])
        (mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _))
    calc a ≤ poincareConst n (k * (R / 8) ^ 2) * (R / 8) *
          ⨍ x in eball p (ENNReal.ofReal (2 * (R / 8))), g x ∂μ := hPo
      _ ≤ poincareConst n a_ * (R / 8) * (massConst n a_ * 4 ^ n * V⁻¹ * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPc (by positivity)) havg
            (average_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = b' := by rw [hb'd, hAd, hXd]; ring
  -- the two signs
  have hf1 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ u x - c) := hu.sub contMDiff_const
  have hf2 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ -(u x - c)) := hf1.neg
  have hg1 : ∀ x, ‖rgrad (E := 𝔼 n) (fun x ↦ u x - c) x‖ = g x := fun x ↦ by
    rw [rgrad_sub_const c ((hu x).mdifferentiableAt (by simp))]
  have hg2 : ∀ x, ‖rgrad (E := 𝔼 n) (fun x ↦ -(u x - c)) x‖ = g x := fun x ↦ by
    rw [rgrad_neg, norm_neg, hg1]
  have ha2 : ⨍ y in B', |-(u y - c)| ∂μ = a := by simp only [abs_neg]; rfl
  set W := weakSobConst n a_ with hWd
  set E_ := 4 ^ q * (W * R ^ q * (V * (V⁻¹) ^ q) * stBound ^ q) with hEd
  have hε : ∀ ε : ℝ, 0 < ε → ∫ x in B, |u x - c| ^ q ∂μ ≤
      2 * V * (4 * b' + ε) ^ q + 2 * (8 ^ q * E_ * G ^ q) := by
    intro ε hε
    have e : 2 * (2 * b' + ε / 2) = 4 * b' + ε := by ring
    have h1 := integral_max_rpow_le hn hk hRic hμ hf1 p hR (s₀ := 2 * b' + ε / 2)
      (by positivity) (by show 2 * a ≤ _; linarith)
    have h2 := integral_max_rpow_le hn hk hRic hμ hf2 p hR (s₀ := 2 * b' + ε / 2)
      (by positivity) (by rw [ha2]; linarith)
    simp only [hg1] at h1
    simp only [hg2] at h2
    rw [e] at h1 h2
    have hpt : ∀ x, |u x - c| ^ q = (max (u x - c) 0) ^ q + (max (-(u x - c)) 0) ^ q := by
      intro x
      rcases le_total (u x - c) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, Real.zero_rpow hq0.ne']
        simp
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, Real.zero_rpow hq0.ne']
        simp
    have hc1 : Continuous fun x ↦ (max (u x - c) 0) ^ q :=
      ((hu.continuous.sub continuous_const).max continuous_const).rpow_const
        fun _ ↦ Or.inr hq0.le
    have hc2 : Continuous fun x ↦ (max (-(u x - c)) 0) ^ q :=
      ((hu.continuous.sub continuous_const).neg.max continuous_const).rpow_const
        fun _ ↦ Or.inr hq0.le
    simp only [hpt]
    rw [integral_add (hint hc1) (hint hc2)]
    simp only [hgd] at h1 h2 ⊢
    linarith
  have hS := le_of_forall_pos_le_rpow (S := ∫ x in B, |u x - c| ^ q ∂μ) (α := 2 * V)
    (b := 4 * b') (β := 2 * (8 ^ q * E_ * G ^ q)) hq0 hε
  -- the bound in closed form
  set T2 := 2 * ((4 * A) ^ q + 32 ^ q * W * stBound ^ q) with hT2
  have hSb : ∫ x in B, |u x - c| ^ q ∂μ ≤ V * (T2 * X ^ q) := by
    refine hS.trans (le_of_eq ?_)
    have h4A : (4 * b') ^ q = (4 * A) ^ q * X ^ q := by
      rw [hb'd, ← mul_assoc, Real.mul_rpow (by positivity) hX0]
    have hXq : X ^ q = R ^ q * ((V⁻¹) ^ q * G ^ q) := by
      rw [hXd, Real.mul_rpow hR.le (by positivity), Real.mul_rpow (by positivity) hG0]
    have h32 : (32 : ℝ) ^ q = 8 ^ q * 4 ^ q := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h4A, hEd, hT2, hXq, h32]
    ring
  -- E5: replace `c` by the mean over `B`
  set U := ⨍ y in B, u y ∂μ with hUd
  set S := ∫ x in B, |u x - c| ^ q ∂μ with hSd
  have hS0 : 0 ≤ S := setIntegral_nonneg isOpen_eball.measurableSet fun x _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hia : Continuous fun x ↦ |u x - c| := (hu.continuous.sub continuous_const).abs
  have hiq : Continuous fun x ↦ |u x - c| ^ q := hia.rpow_const fun _ ↦ Or.inr hq0.le
  have hUc : U - c = ⨍ x in B, (u x - c) ∂μ := by
    rw [hUd, setAverage_eq, setAverage_eq, integral_sub (hint hu.continuous)
      (integrableOn_const (hfinb p R)), setIntegral_const]
    simp only [smul_eq_mul, ← hV]
    field_simp
  have hd1 : |c - U| ≤ ⨍ x in B, |u x - c| ∂μ := by
    rw [abs_sub_comm, hUc, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_of_nonneg (inv_nonneg.2 hV0.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV0.le)
    have := norm_integral_le_integral_norm (μ := μ.restrict B) (fun x ↦ u x - c)
    simpa only [Real.norm_eq_abs] using this
  have hd2 : |c - U| ^ q ≤ V⁻¹ * S := by
    have hJ' := avg_rpow_le_avg_rpow (μ := μ) (s := B) hpos (hfinb p R) (f := fun x ↦ |u x - c|)
      (fun _ ↦ abs_nonneg _) hq1 (hint hia) (hint hiq)
    refine (Real.rpow_le_rpow (abs_nonneg _) hd1 hq0.le).trans (hJ'.trans (le_of_eq ?_))
    rw [setAverage_eq, smul_eq_mul]
  have hd3 : V * |c - U| ^ q ≤ S := by
    calc V * |c - U| ^ q ≤ V * (V⁻¹ * S) := mul_le_mul_of_nonneg_left hd2 hV0.le
      _ = S := by rw [← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul]
  have hpt : ∀ x, |u x - U| ^ q ≤ 2 ^ (q - 1) * (|u x - c| ^ q + |c - U| ^ q) := fun x ↦
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le (u x) c U) hq0.le).trans
      (rpow_add_le_real hq1 (abs_nonneg _) (abs_nonneg _))
  have hcU : Continuous fun x ↦ |u x - U| ^ q :=
    ((hu.continuous.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hq0.le
  have hint3 : ∫ x in B, |u x - U| ^ q ∂μ ≤ 2 ^ q * S := by
    have hrhs : IntegrableOn (fun x ↦ 2 ^ (q - 1) * (|u x - c| ^ q + |c - U| ^ q)) B μ :=
      ((hint hiq).add (integrableOn_const (hfinb p R))).const_mul _
    refine (setIntegral_mono_on (hint hcU) hrhs isOpen_eball.measurableSet fun x _ ↦ hpt x).trans ?_
    rw [integral_const_mul, integral_add (hint hiq) (integrableOn_const (hfinb p R)),
      setIntegral_const, smul_eq_mul, ← hV, mul_comm V]
    have h2 : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
      rw [Real.rpow_sub_one (by norm_num)]; field_simp
    rw [h2]
    have : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hQ : (⨍ x in B, |u x - U| ^ q ∂μ) ≤ 2 ^ q * (T2 * X ^ q) := by
    rw [setAverage_eq, smul_eq_mul]
    have h1 : V⁻¹ * ∫ x in B, |u x - U| ^ q ∂μ ≤ V⁻¹ * (2 ^ q * S) :=
      mul_le_mul_of_nonneg_left hint3 (inv_nonneg.2 hV0.le)
    refine h1.trans ?_
    have h2 : V⁻¹ * S ≤ T2 * X ^ q := by
      have := mul_le_mul_of_nonneg_left hSb (inv_nonneg.2 hV0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hV0.ne', one_mul] at this
    calc V⁻¹ * (2 ^ q * S) = 2 ^ q * (V⁻¹ * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _)
  have hQ0 : 0 ≤ ⨍ x in B, |u x - U| ^ q ∂μ := average_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hT20 : 0 ≤ T2 := by
    have : 0 ≤ W := by
      rw [hWd]; unfold weakSobConst
      have := massConst'_nonneg n a_
      positivity
    have := stBound_nonneg
    positivity
  calc (⨍ x in B, |u x - U| ^ q ∂μ) ^ (1 / q)
      ≤ (2 ^ q * (T2 * X ^ q)) ^ (1 / q) := Real.rpow_le_rpow hQ0 hQ (by positivity)
    _ = 2 * (T2 ^ (1 / q) * X) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hT20 (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hX0, mul_one_div_cancel hq0.ne']
        simp only [Real.rpow_one]
    _ = sobPoincConst n a_ * R * ⨍ x in B, g x ∂μ := by
        have hconst : sobPoincConst n a_ = 2 * T2 ^ (1 / q) := rfl
        rw [hconst, setAverage_eq, smul_eq_mul, hXd]
        ring

end RicciGeometry
