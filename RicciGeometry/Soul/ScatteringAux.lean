module

public import RicciGeometry.Soul.InwardGlue
public import RicciGeometry.Soul.DistDecrease

/-!
# Explicit flow near `S` and the scattering maps

Let `TubeData k S ε V`, and `Φ` a flow of a field `X` that equals the radial field `Z` on
`{d_S ≤ ε/2}`. Then for `⟨p, w⟩ ∈ νS` with `‖w‖ < ε/2` and `t ≥ 0`,
`Φ_t (exp w) = exp (e^{-t} w)` (`flow_expMap_smul`), hence `V (Φ_t q) = e^{-t} V q` for `q` in
the half tube. The scattering map `Ψ p = e^t V(Φ_t p)` and its inverse
`Θ v = Φ_{-s}(exp(e^{-s} v))` are independent of the auxiliary time (`scatter_indep`,
`unscatter_indep`).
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

variable {k : ℕ} {S : Set M} {ε : ℝ} {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M}
  {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}

/-- Shrinking the radius of tube data. -/
theorem TubeData.mono (h : TubeData (n := n) k S ε V) {ε' : ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε) :
    TubeData (n := n) k S ε' V where
  pos := hε'
  smoothOn := h.smoothOn.mono fun _ hq ↦
    lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hle)
  mem q hq := h.mem q (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hle))
  exp_eq q hq := h.exp_eq q (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hle))
  dist_eq q hq := h.dist_eq q (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hle))
  left_inv v hv hn := h.left_inv v hv (lt_of_lt_of_le hn hle)

theorem tangentSMul_tangentSMul (a b : ℝ) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) :
    tangentSMul a (tangentSMul b v) = tangentSMul (a * b) v := by
  obtain ⟨x, w⟩ := v
  exact congrArg (fun z : 𝔼 n ↦ (⟨x, z⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) (mul_smul a b w).symm

theorem norm_lt_half_of_infEDist_lt (h : TubeData (n := n) k S ε V) {q : M}
    (hq : Metric.infEDist q S < ENNReal.ofReal (ε / 2)) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (V q).proj) _ (V q).2 < ε / 2 := by
  have hq' : Metric.infEDist q S < ENNReal.ofReal ε :=
    lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith [h.pos]))
  have h1 := h.dist_eq q hq'
  rw [h1] at hq
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [h.pos])).1 hq

/-- **Explicit flow near `S`.** -/
theorem flow_expMap_smul (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {p : M} {w : 𝔼 n} (hv : (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S)
    (hw : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w < ε / 2) {t : ℝ} (ht : 0 ≤ t) :
    Φ t (expMap (E := 𝔼 n) p w) = expMap (E := 𝔼 n) p (Real.exp (-t) • w : 𝔼 n) := by
  have hε := h.pos
  set r : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w with hr
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, a < 0 ∧ Real.exp (-a) * r < ε / 2 := by
    have hc : Continuous fun a : ℝ ↦ Real.exp (-a) * r :=
      (Real.continuous_exp.comp continuous_neg).mul continuous_const
    have h0 : Real.exp (-(0 : ℝ)) * r < ε / 2 := by simpa using hw
    have hev := (hc.tendsto 0).eventually (gt_mem_nhds h0)
    obtain ⟨a, ha1, ha2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    exact ⟨a, ha2, ha1⟩
  have hX1 : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
    hX.of_le (by exact_mod_cast le_top)
  have hcurve : IsMIntegralCurveOn
      (fun τ : ℝ ↦ expMap (E := 𝔼 n) p (Real.exp (-τ) • w : 𝔼 n)) X (Ioo a (t + 1)) := by
    intro τ hτ
    have hlt : Real.exp (-τ) * r < ε / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (neg_le_neg hτ.1.le)) (norm_nonneg _)) ha
    have hd := hasMFDerivAt_radialCurve h hv (t := τ) (by linarith)
    have hcpos : 0 < Real.exp (-τ) := Real.exp_pos _
    have hv' : (⟨p, (Real.exp (-τ) • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
        normalBundleSet (n := n) k S := tangentSMul_mem_normalBundleSet hv _
    have hn' : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp (-τ) • w : 𝔼 n) < ε := by
      rw [tnorm_smul, abs_of_pos hcpos]; linarith
    have hdist := infEDist_expMap_eq h hv' hn'
    have hle : Metric.infEDist (expMap (E := 𝔼 n) p (Real.exp (-τ) • w : 𝔼 n)) S ≤
        ENNReal.ofReal (ε / 2) := by
      refine hdist.le.trans (ENNReal.ofReal_le_ofReal ?_)
      show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp (-τ) • w : 𝔼 n) ≤ _
      rw [tnorm_smul, abs_of_pos hcpos]; exact hlt.le
    have := hXZ _ hle
    rw [this]
    exact hd.hasMFDerivWithinAt
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
    (I := 𝓘(ℝ, 𝔼 n)) (a := a) (b := t + 1) (by constructor <;> linarith) hX1
    (((hΦ.curve (expMap (E := 𝔼 n) p w)).isMIntegralCurveOn (Ioo a (t + 1))))
    hcurve (by simp [hΦ.zero])
  exact heq (show t ∈ Ioo a (t + 1) by constructor <;> linarith)

/-- Data of a point `q` of the half tube. -/
theorem exists_base_of_half {q : M} (h : TubeData (n := n) k S ε V)
    (hq : Metric.infEDist q S < ENNReal.ofReal (ε / 2)) :
    ∃ (p : M) (w : 𝔼 n), V q = ⟨p, w⟩ ∧
      (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S ∧
      expMap (E := 𝔼 n) p w = q ∧ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w < ε / 2 := by
  obtain ⟨p, w, hV⟩ : ∃ (p : M) (w : 𝔼 n), V q = ⟨p, w⟩ := ⟨(V q).proj, (V q).2, rfl⟩
  have hq' : Metric.infEDist q S < ENNReal.ofReal ε :=
    lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith [h.pos]))
  refine ⟨p, w, hV, ?_, ?_, ?_⟩
  · have := h.mem q hq'; rwa [hV] at this
  · have := h.exp_eq q hq'; rwa [hV] at this
  · have := norm_lt_half_of_infEDist_lt h hq; rwa [hV] at this

/-- `V` along the flow from the half tube. -/
theorem V_flow (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {q : M} (hq : Metric.infEDist q S < ENNReal.ofReal (ε / 2)) {s : ℝ} (hs : 0 ≤ s) :
    V (Φ s q) = tangentSMul (Real.exp (-s)) (V q) := by
  obtain ⟨p, w, hV, hmem, hexp, hn⟩ := exists_base_of_half h hq
  have hcpos : 0 < Real.exp (-s) := Real.exp_pos _
  have hfl := flow_expMap_smul h hX hΦ hXZ hmem hn hs
  have hfl' : Φ s q = expMap (E := 𝔼 n) p (Real.exp (-s) • w : 𝔼 n) := by
    rw [← hexp]; exact hfl
  rw [hfl', hV]
  have hv' : (⟨p, (Real.exp (-s) • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
      normalBundleSet (n := n) k S := tangentSMul_mem_normalBundleSet hmem _
  have hle : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hn' : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp (-s) • w : 𝔼 n) < ε := by
    rw [tnorm_smul, abs_of_pos hcpos]
    have := mul_le_mul_of_nonneg_right hle (norm_nonneg
      (E := TangentSpace 𝓘(ℝ, 𝔼 n) p) w)
    linarith [h.pos]
  exact h.left_inv _ hv' hn'

theorem infEDist_flow_half (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {q : M} (hq : Metric.infEDist q S < ENNReal.ofReal (ε / 2)) {s : ℝ} (hs : 0 ≤ s) :
    Metric.infEDist (Φ s q) S < ENNReal.ofReal (ε / 2) := by
  obtain ⟨p, w, hV, hmem, hexp, hn⟩ := exists_base_of_half h hq
  have hcpos : 0 < Real.exp (-s) := Real.exp_pos _
  have hfl := flow_expMap_smul h hX hΦ hXZ hmem hn hs
  rw [← hexp, hfl]
  have hv' : (⟨p, (Real.exp (-s) • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
      normalBundleSet (n := n) k S := tangentSMul_mem_normalBundleSet hmem _
  have hle : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hn' : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp (-s) • w : 𝔼 n) < ε / 2 := by
    rw [tnorm_smul, abs_of_pos hcpos]
    have := mul_le_mul_of_nonneg_right hle (norm_nonneg
      (E := TangentSpace 𝓘(ℝ, 𝔼 n) p) w)
    linarith
  have hε2 : 0 < ε / 2 := by linarith [h.pos]
  have := infEDist_expMap_eq h hv' (hn'.trans (by linarith [h.pos]))
  show _ < _
  rw [this]
  exact (ENNReal.ofReal_lt_ofReal_iff hε2).2 hn'

/-! ### The scattering map and its inverse -/

/-- `Ψ` with a given time: `e^t · V (Φ_t p)`. -/
def scatter (Φ : ℝ → M → M) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) (t : ℝ) (p : M) :
    TangentBundle 𝓘(ℝ, 𝔼 n) M :=
  tangentSMul (Real.exp t) (V (Φ t p))

/-- `Θ` with a given time: `Φ_{-s} (exp (e^{-s} v))`. -/
def unscatter (Φ : ℝ → M → M) (s : ℝ) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) : M :=
  Φ (-s) (expMap (E := 𝔼 n) v.proj (Real.exp (-s) • v.2 : 𝔼 n))

open Classical in
/-- The scattering map `Ψ` (junk value `0_p` outside the domain of definition). -/
def scatterMap (S : Set M) (ε : ℝ) (Φ : ℝ → M → M) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M)
    (p : M) : TangentBundle 𝓘(ℝ, 𝔼 n) M :=
  if hp : ∃ t : ℝ, Metric.infEDist (Φ t p) S < ENNReal.ofReal (ε / 2) then
    scatter Φ V hp.choose p else ⟨p, 0⟩

open Classical in
/-- The inverse `Θ` of the scattering map. -/
def unscatterMap (ε : ℝ) (Φ : ℝ → M → M) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) : M :=
  if hs : ∃ s : ℝ, Real.exp (-s) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2 then
    unscatter Φ hs.choose v else v.proj

theorem scatter_le (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {p : M} {t₁ t₂ : ℝ} (h₁ : Metric.infEDist (Φ t₁ p) S < ENNReal.ofReal (ε / 2))
    (hle : t₁ ≤ t₂) : scatter Φ V t₁ p = scatter Φ V t₂ p := by
  have e1 : Φ t₂ p = Φ (t₂ - t₁) (Φ t₁ p) := by
    rw [← hΦ.add]; congr 1; ring
  have e2 := V_flow h hX hΦ hXZ h₁ (sub_nonneg.2 hle)
  unfold scatter
  rw [e1, e2, tangentSMul_tangentSMul, ← Real.exp_add]
  congr 2
  ring

theorem scatter_indep (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {p : M} {t₁ t₂ : ℝ} (h₁ : Metric.infEDist (Φ t₁ p) S < ENNReal.ofReal (ε / 2))
    (h₂ : Metric.infEDist (Φ t₂ p) S < ENNReal.ofReal (ε / 2)) :
    scatter Φ V t₁ p = scatter Φ V t₂ p := by
  rcases le_total t₁ t₂ with hle | hle
  · exact scatter_le h hX hΦ hXZ h₁ hle
  · exact (scatter_le h hX hΦ hXZ h₂ hle).symm

theorem scatterMap_eq (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {p : M} {t : ℝ} (ht : Metric.infEDist (Φ t p) S < ENNReal.ofReal (ε / 2)) :
    scatterMap S ε Φ V p = scatter Φ V t p := by
  have hp : ∃ t : ℝ, Metric.infEDist (Φ t p) S < ENNReal.ofReal (ε / 2) := ⟨t, ht⟩
  unfold scatterMap
  simp only [hp, ↓reduceDIte]
  exact scatter_indep h hX hΦ hXZ hp.choose_spec ht

theorem unscatter_le (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {v : TangentBundle 𝓘(ℝ, 𝔼 n) M} (hv : v ∈ normalBundleSet (n := n) k S) {s₁ s₂ : ℝ}
    (h₁ : Real.exp (-s₁) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2)
    (hle : s₁ ≤ s₂) : unscatter Φ s₁ v = unscatter Φ s₂ v := by
  obtain ⟨p, w, rfl⟩ : ∃ (p : M) (w : 𝔼 n), v = ⟨p, w⟩ := ⟨v.proj, v.2, rfl⟩
  have h₁' : Real.exp (-s₁) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w < ε / 2 := h₁
  have hcpos : 0 < Real.exp (-s₁) := Real.exp_pos _
  have hv1 : (⟨p, (Real.exp (-s₁) • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
      normalBundleSet (n := n) k S := tangentSMul_mem_normalBundleSet hv _
  have hn1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp (-s₁) • w : 𝔼 n) < ε / 2 := by
    rw [tnorm_smul, abs_of_pos hcpos]; exact h₁'
  have hfl := flow_expMap_smul h hX hΦ hXZ hv1 hn1 (sub_nonneg.2 hle)
  unfold unscatter
  show Φ (-s₁) (expMap (E := 𝔼 n) p (Real.exp (-s₁) • w : 𝔼 n)) =
    Φ (-s₂) (expMap (E := 𝔼 n) p (Real.exp (-s₂) • w : 𝔼 n))
  have e3 : (Real.exp (-(s₂ - s₁)) • (Real.exp (-s₁) • w : 𝔼 n) : 𝔼 n) =
      (Real.exp (-s₂) • w : 𝔼 n) := by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [e3] at hfl
  rw [← hfl, ← hΦ.add]
  congr 1; ring

theorem unscatter_indep (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {v : TangentBundle 𝓘(ℝ, 𝔼 n) M} (hv : v ∈ normalBundleSet (n := n) k S) {s₁ s₂ : ℝ}
    (h₁ : Real.exp (-s₁) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2)
    (h₂ : Real.exp (-s₂) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2) :
    unscatter Φ s₁ v = unscatter Φ s₂ v := by
  rcases le_total s₁ s₂ with hle | hle
  · exact unscatter_le h hX hΦ hXZ hv h₁ hle
  · exact (unscatter_le h hX hΦ hXZ hv h₂ hle).symm

theorem exists_unscatter_time (hε : 0 < ε) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) :
    ∃ s : ℝ, 0 ≤ s ∧
      Real.exp (-s) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2 := by
  set r := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  refine ⟨2 * r / ε, by positivity, ?_⟩
  set s := 2 * r / ε with hs
  have h1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have h2 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-s) := Real.exp_pos _
  have h3 : ε / 2 * (s + 1) = r + ε / 2 := by rw [hs]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]

theorem unscatterMap_eq (h : TubeData (n := n) k S ε V)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hΦ : IsFlow X Φ)
    (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)
    {v : TangentBundle 𝓘(ℝ, 𝔼 n) M} (hv : v ∈ normalBundleSet (n := n) k S) {s : ℝ}
    (hs : Real.exp (-s) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2) :
    unscatterMap ε Φ v = unscatter Φ s v := by
  have hp : ∃ s : ℝ, Real.exp (-s) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2 :=
    ⟨s, hs⟩
  unfold unscatterMap
  simp only [hp, ↓reduceDIte]
  exact unscatter_indep h hX hΦ hXZ hv hp.choose_spec hs

end RicciGeometry
