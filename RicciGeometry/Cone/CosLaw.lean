module

public import RicciGeometry.Cone.Lemma1810Hessian
public import IntermediateCurvature.Splitting.CosLaw

/-!
# The conical cosine law along gradient flow lines (supporting Lemma 18.10)

Lecture notes, proof of Lemma 18.10 (pp. 128–130). In a metric cone with tip `p`, for a point `q`
at distance `a` from `p` and a point `u` at distance `t`, `d(q,u)² − a² − t² = −2at cos θ` is
homogeneous of degree one in `t` along a ray. Here the ray is replaced by a flow line `u_s = Φ_s y`
of the gradient of an almost conical function `w` (`∇²w ≈ 2g`, `|∇w|² ≈ 4w`), along which
`d/ds w(u_s) = |∇w|² ≈ 4w` and, by the Hessian bound (36) along the segments from `q`,
`d/ds d(q,u_s)² ≈ 2 (w(u_s) − w(q) + d(q,u_s)²)`. Hence
`G(s) = (d(q,u_s)² − w(q) − w(u_s)) e^{−2s}` and `w(u_s) e^{−4s}` are almost constant.

The derivative estimate fails where the segments from `q` to `u_s` leave the region where `w` is
almost conical (near the tip; "inward exits"); on such a closed set `B` of times the
value of `G` is known directly. The one-dimensional lemma `ofReal_abs_sub_le_of_closed` handles it.

* `ofReal_abs_sub_le_lintegral_Icc` — FTC bound on `[a, b]` for absolutely continuous functions;
* `ofReal_abs_sub_le_of_closed` — the same, with the derivative bound only off a closed set `B` on
  which the function is `η`-close to a constant;
* `abs_flow_weight_sub_le` — `|w(u_T) e^{−4T} − w(u_0)| ≤ ∫_0^T ||∇w|² − 4w|(u_s) ds`;
* **`cone_cosLaw_flow`** — `|G(T) − G(0)| ≤ ∫_0^T (2D F_{|∇²h − 2g|}(q, u_s) + ||∇w|² − 4w|(u_s)) ds
  + 2η`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

/-- **FTC bound on `[a, b]`** for absolutely continuous functions. -/
theorem ofReal_abs_sub_le_lintegral_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) {B : ℝ → ℝ≥0∞}
    (hB : ∀ᵐ s ∂(volume.restrict (Icc a b)), ENNReal.ofReal |deriv g s| ≤ B s) :
    ENNReal.ofReal |g b - g a| ≤ ∫⁻ s in Icc a b, B s := by
  have hint := hg.intervalIntegrable_deriv
  rw [← hg.integral_deriv_eq_sub]
  have hI : IntegrableOn (fun s ↦ |deriv g s|) (Ioc a b) := (hint.1).norm
  calc ENNReal.ofReal |∫ s in a..b, deriv g s|
      ≤ ENNReal.ofReal (∫ s in a..b, |deriv g s|) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs hab)
    _ = ∫⁻ s in Ioc a b, ENNReal.ofReal |deriv g s| := by
        rw [intervalIntegral.integral_of_le hab,
          ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun s ↦ abs_nonneg _)]
    _ = ∫⁻ s in Icc a b, ENNReal.ofReal |deriv g s| :=
        setLIntegral_congr Ioc_ae_eq_Icc
    _ ≤ ∫⁻ s in Icc a b, B s := lintegral_mono_ae hB

/-- **FTC bound off a closed set**: if `g` is absolutely continuous on `[0, T]`, `|g'| ≤ B` a.e.
off a closed set `S`, and `|g − V| ≤ η` on `S ∩ [0, T]`, then
`|g T − g 0| ≤ ∫_0^T B + 2η`. -/
theorem ofReal_abs_sub_le_of_closed {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : AbsolutelyContinuousOnInterval g 0 T) {S : Set ℝ} (hS : IsClosed S)
    {B : ℝ → ℝ≥0∞}
    (hB : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), s ∉ S → ENNReal.ofReal |deriv g s| ≤ B s)
    {V η : ℝ} (hSV : ∀ s ∈ S ∩ Icc 0 T, |g s - V| ≤ η) :
    ENNReal.ofReal |g T - g 0| ≤ (∫⁻ s in Icc 0 T, B s) + ENNReal.ofReal (2 * η) := by
  by_cases hne : (S ∩ Icc 0 T).Nonempty
  · set K := S ∩ Icc 0 T with hK
    have hKc : IsCompact K := isCompact_Icc.inter_left hS
    have hb₁ := hKc.sInf_mem hne
    have hb₂ := hKc.sSup_mem hne
    set b₁ := sInf K with hb₁def
    set b₂ := sSup K with hb₂def
    have hbdd := hKc.bddBelow
    have hbdd' := hKc.bddAbove
    have h12 : b₁ ≤ b₂ := csInf_le hbdd hb₂
    have hη : 0 ≤ η := (abs_nonneg _).trans (hSV b₁ hb₁)
    have h0b₁ : 0 ≤ b₁ := hb₁.2.1
    have hb₂T : b₂ ≤ T := hb₂.2.2
    -- on `[0, b₁)` and `(b₂, T]` the derivative bound holds a.e.
    have hlow : ∀ᵐ s ∂(volume.restrict (Icc 0 b₁)), ENNReal.ofReal |deriv g s| ≤ B s := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
      have hsub : Ico 0 b₁ ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, by linarith [hs.2, hb₂.2.2]⟩
      filter_upwards [ae_restrict_mem measurableSet_Ico,
        ae_restrict_of_ae_restrict_of_subset hsub hB] with s hs hsB
      refine hsB fun hsS ↦ ?_
      have : b₁ ≤ s := csInf_le hbdd ⟨hsS, hsub hs⟩
      linarith [hs.2]
    have hupp : ∀ᵐ s ∂(volume.restrict (Icc b₂ T)), ENNReal.ofReal |deriv g s| ≤ B s := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      have hsub : Ioc b₂ T ⊆ Icc 0 T := fun s hs ↦ ⟨by linarith [hs.1, hb₁.2.1], hs.2⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub hB] with s hs hsB
      refine hsB fun hsS ↦ ?_
      have : s ≤ b₂ := le_csSup hbdd' ⟨hsS, hsub hs⟩
      linarith [hs.1]
    have s1 : uIcc 0 b₁ ⊆ uIcc 0 T := by
      rw [uIcc_of_le h0b₁, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl (h12.trans hb₂T)
    have s2 : uIcc b₂ T ⊆ uIcc 0 T := by
      rw [uIcc_of_le hb₂T, uIcc_of_le hT]; exact Icc_subset_Icc (h0b₁.trans h12) le_rfl
    have i1 := ofReal_abs_sub_le_lintegral_Icc h0b₁ (hg.mono s1) hlow
    have i2 := ofReal_abs_sub_le_lintegral_Icc hb₂T (hg.mono s2) hupp
    have hsplit : (∫⁻ s in Icc 0 b₁, B s) + ∫⁻ s in Icc b₂ T, B s ≤ ∫⁻ s in Icc 0 T, B s := by
      rw [setLIntegral_congr Ico_ae_eq_Icc.symm, setLIntegral_congr Ioc_ae_eq_Icc.symm,
        ← lintegral_union measurableSet_Ioc]
      · exact lintegral_mono_set (union_subset (fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
          fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
      · exact Set.disjoint_left.2 fun s hs hs' ↦ by linarith [hs.2, hs'.1]
    have e1 := abs_le.1 (hSV b₁ hb₁)
    have e2 := abs_le.1 (hSV b₂ hb₂)
    have hmid : |g b₂ - g b₁| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
    calc ENNReal.ofReal |g T - g 0|
        ≤ ENNReal.ofReal (|g T - g b₂| + |g b₂ - g b₁| + |g b₁ - g 0|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 := abs_add_le (g T - g b₂ + (g b₂ - g b₁)) (g b₁ - g 0)
          have a2 := abs_add_le (g T - g b₂) (g b₂ - g b₁)
          have e : g T - g 0 = (g T - g b₂ + (g b₂ - g b₁)) + (g b₁ - g 0) := by ring
          rw [e]; linarith
      _ = ENNReal.ofReal |g T - g b₂| + ENNReal.ofReal |g b₂ - g b₁| +
            ENNReal.ofReal |g b₁ - g 0| := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      _ ≤ (∫⁻ s in Icc b₂ T, B s) + ENNReal.ofReal (2 * η) + ∫⁻ s in Icc 0 b₁, B s := by
          gcongr
      _ ≤ _ := by
          calc (∫⁻ s in Icc b₂ T, B s) + ENNReal.ofReal (2 * η) + ∫⁻ s in Icc 0 b₁, B s
              = ((∫⁻ s in Icc 0 b₁, B s) + ∫⁻ s in Icc b₂ T, B s) +
                  ENNReal.ofReal (2 * η) := by ring
            _ ≤ _ := by gcongr
  · have hB' : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ENNReal.ofReal |deriv g s| ≤ B s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hB] with s hs hsB
      exact hsB fun hsS ↦ hne ⟨s, hsS, hs⟩
    exact (ofReal_abs_sub_le_lintegral_Icc hT hg hB').trans le_self_add

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {w : M → ℝ} {Φ : ℝ → M → M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem contDiff_flow_comp (hΦ : IsGradFlow (n := n) w Φ) {f : M → ℝ} (hf : CMDiff ∞ f)
    (y : M) : ContDiff ℝ ∞ (fun s ↦ f (Φ s y)) :=
  contMDiff_iff_contDiff.1 (hf.comp (hΦ.contMDiff_curve y))

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **The weight law**: `|w(Φ_T y) e^{−4T} − w y| ≤ ∫_0^T ||∇w|² − 4w|(Φ_s y) ds`. -/
theorem abs_flow_weight_sub_le (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) (y : M)
    {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal |w (Φ T y) * Real.exp (-4 * T) - w y| ≤
      ∫⁻ s in Icc 0 T, ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)| := by
  set f : ℝ → ℝ := fun s ↦ w (Φ s y) * Real.exp (-4 * s) with hf
  have hd : ∀ s, HasDerivAt f ((‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)) *
      Real.exp (-4 * s)) s := fun s ↦ by
    have h1 := hΦ.hasDerivAt_comp (f := w) (t := s) (x := y) ((hw _).mdifferentiableAt (by simp))
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (Real.exp (-4 * s) * (-4)) s := by
      have := ((hasDerivAt_id s).const_mul (-4 : ℝ)).exp
      simpa using this
    exact (h1.mul h2).congr_deriv (by ring)
  have hac : AbsolutelyContinuousOnInterval f 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval
      (((contDiff_flow_comp hΦ hw y).mul (by fun_prop)).of_le (by simp)).contDiffOn
  have h := ofReal_abs_sub_le_lintegral_Icc hT hac (B := fun s ↦
      ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)|)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [(hd s).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : Real.exp (-4 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
      exact mul_le_of_le_one_right (abs_nonneg _) this)
  simpa [hf, hΦ.zero] using h

variable [CompleteSpace M] [ConnectedSpace M]

/-- **The conical cosine law along a flow line.** Let `Φ` be the gradient flow of `w`, `h` smooth
on an open set `U`, `q` a point, `y` a point and `T ≥ 0`, such that along `u_s = Φ_s y`
(`s ∈ [0, T]`) `w = h` and `∇w = ∇h`, `d(q, u_s) ≤ D`, and `d_q` is differentiable at `u_s` for
a.e. `s`. Let `S` be a closed set of times such that for `s ∉ S` every unit segment from `q` to
`u_s` lies in `U`, and on `S ∩ [0, T]` the quantity
`G(s) = (d(q, u_s)² − h q − w(u_s)) e^{−2s}` is `η`-close to `V`. Then
`|G(T) − G(0)| ≤ ∫_0^T (2D F_{1_U |∇²h − 2g|}(q, u_s) + ||∇w|² − 4w|(u_s)) ds + 2η`. -/
theorem cone_cosLaw_flow (hw : CMDiff ∞ w) (hΦ : IsGradFlow (n := n) w Φ) {h : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h U) (q y : M) {T D : ℝ}
    (hT : 0 ≤ T)
    (hwh : ∀ s ∈ Icc 0 T, w (Φ s y) = h (Φ s y) ∧
      rgrad (E := 𝔼 n) w (Φ s y) = rgrad (E := 𝔼 n) h (Φ s y))
    (hD : ∀ s ∈ Icc 0 T, (edist q (Φ s y)).toReal ≤ D)
    (hdiff : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), MDiffAt (distFn q) (Φ s y))
    {S : Set ℝ} (hS : IsClosed S)
    (hSU : ∀ s ∈ Icc 0 T, s ∉ S → ∀ γ : ℝ → M, IsUnitSegment q (Φ s y) γ →
      ∀ t ∈ Icc 0 (edist q (Φ s y)).toReal, γ t ∈ U)
    {V η : ℝ}
    (hSV : ∀ s ∈ S ∩ Icc 0 T, |((edist q (Φ s y)).toReal ^ 2 - h q - w (Φ s y)) *
      Real.exp (-2 * s) - V| ≤ η) :
    ENNReal.ofReal |((edist q (Φ T y)).toReal ^ 2 - h q - w (Φ T y)) * Real.exp (-2 * T) -
        ((edist q y).toReal ^ 2 - h q - w y)| ≤
      (∫⁻ s in Icc 0 T, (2 * (ENNReal.ofReal D *
          segmentIntegral (U.indicator (hessConeErrE (𝔼 n) h)) q (Φ s y)) +
        ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)|)) +
        ENNReal.ofReal (2 * η) := by
  set c := h q with hc
  set ℓ : ℝ → ℝ := fun s ↦ distFn q (Φ s y) with hℓ
  set W : ℝ → ℝ := fun s ↦ w (Φ s y) with hW
  set g : ℝ → ℝ := fun s ↦ (ℓ s * ℓ s - c - W s) * Real.exp (-2 * s) with hg
  -- absolute continuity
  obtain ⟨K, hK⟩ := hΦ.exists_lipschitzOnWith_distFn_comp hw q y T
  have hℓac : AbsolutelyContinuousOnInterval ℓ 0 T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hT])
  have hWac : AbsolutelyContinuousOnInterval (fun s ↦ c + W s) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((contDiff_const.add (contDiff_flow_comp hΦ hw y)).of_le (by simp)).contDiffOn
  have heac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-2 * s)) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hgac : AbsolutelyContinuousOnInterval g 0 T := by
    have := ((hℓac.mul hℓac).sub hWac).mul heac
    refine this.congr fun s _ ↦ ?_
    simp only [hg, Pi.mul_apply, Pi.sub_apply]; ring
  -- the derivative bound off `S`
  have hB : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), s ∉ S →
      ENNReal.ofReal |deriv g s| ≤ 2 * (ENNReal.ofReal D *
          segmentIntegral (U.indicator (hessConeErrE (𝔼 n) h)) q (Φ s y)) +
        ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s y)‖ ^ 2 - 4 * w (Φ s y)| := by
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Icc] with s hs hsI hsS
    set z := Φ s y with hz
    set a := ⟪rgrad (E := 𝔼 n) (distFn q) z, rgrad (E := 𝔼 n) w z⟫ with ha
    have hℓ' : HasDerivAt ℓ a s := hΦ.hasDerivAt_comp hs
    have hW' : HasDerivAt W (‖rgrad (E := 𝔼 n) w z‖ ^ 2) s := by
      have h1 := hΦ.hasDerivAt_comp (f := w) (t := s) (x := y)
        ((hw _).mdifferentiableAt (by simp))
      rwa [real_inner_self_eq_norm_sq] at h1
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * s) * (-2)) s := by
      have := ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
      simpa using this
    have hg' : HasDerivAt g ((2 * (ℓ s * a - (W s - c) - ℓ s ^ 2) -
        (‖rgrad (E := 𝔼 n) w z‖ ^ 2 - 4 * W s)) * Real.exp (-2 * s)) s := by
      have := (((hℓ'.mul hℓ').sub_const c).sub hW').mul he
      exact this.congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    rw [hg'.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hsI.1])
    have hwz := hwh s hsI
    have H1 := abs_inner_rgrad_distFn_cone_le (E := 𝔼 n) hU hh (x := q) (z := z) hs
      (hSU s hsI hsS)
    have e1 : ℓ s * a = (edist q z).toReal *
        ⟪rgrad (E := 𝔼 n) (distFn q) z, rgrad (E := 𝔼 n) h z⟫ := by
      rw [ha, hwz.2]; rfl
    have e2 : W s = h z := hwz.1
    have hℓD : ENNReal.ofReal (edist q z).toReal ≤ ENNReal.ofReal D :=
      ENNReal.ofReal_le_ofReal (hD s hsI)
    have hseg : segmentIntegral (hessConeErrE (𝔼 n) h) q z ≤
        segmentIntegral (U.indicator (hessConeErrE (𝔼 n) h)) q z := by
      refine iInf₂_mono fun γ hγ ↦ le_of_eq ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      exact (indicator_of_mem (hSU s hsI hsS γ hγ t (Ioo_subset_Icc_self ht)) _).symm
    calc ENNReal.ofReal (|2 * (ℓ s * a - (W s - c) - ℓ s ^ 2) -
          (‖rgrad (E := 𝔼 n) w z‖ ^ 2 - 4 * W s)| * Real.exp (-2 * s))
        ≤ ENNReal.ofReal (2 * |ℓ s * a - (W s - c) - ℓ s ^ 2| +
            |‖rgrad (E := 𝔼 n) w z‖ ^ 2 - 4 * W s|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_of_le_one_right (abs_nonneg _) he1).trans ?_
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_two]
      _ = 2 * ENNReal.ofReal |ℓ s * a - (W s - c) - ℓ s ^ 2| +
            ENNReal.ofReal |‖rgrad (E := 𝔼 n) w z‖ ^ 2 - 4 * W s| := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          gcongr
          rw [e1, e2]
          exact H1.trans (mul_le_mul' hℓD hseg)
  have hSV' : ∀ s ∈ S ∩ Icc 0 T, |g s - V| ≤ η := fun s hs ↦ by
    have := hSV s hs
    simpa [hg, hℓ, hW, distFn, sq, hc] using this
  have key := ofReal_abs_sub_le_of_closed hT hgac hS hB hSV'
  have e0 : g 0 = (edist q y).toReal ^ 2 - h q - w y := by
    simp [hg, hℓ, hW, distFn, hΦ.zero, sq, hc]
  have eT : g T = ((edist q (Φ T y)).toReal ^ 2 - h q - w (Φ T y)) * Real.exp (-2 * T) := by
    simp [hg, hℓ, hW, distFn, sq, hc]
  rw [← e0, ← eT]
  exact key

end RicciGeometry
