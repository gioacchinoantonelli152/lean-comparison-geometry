module

public import IntermediateCurvature.Geometry.SegmentDomain
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The segment functional and its lower semicontinuity (P8, metric part)

For an extended metric space `M`, `f : M → ℝ≥0∞` and `x y : M` with `D = d(x, y)`:

* `IsUnitSegment x y γ`: `γ : ℝ → M` is a **unit-speed minimizing segment** from `x` to `y`
  parametrized on `[0, D]`: `γ 0 = x`, `γ D = y`, `d(γ s, γ t) = |s - t|` on `[0, D]`;
* `segmentIntegral f x y = inf_γ ∫_0^D f(γ t) dt` over all unit segments (the Cheeger–Colding
  functional `F_f(x, y)`; `⊤` if there is no segment);
* `segPartInf f a b x y = inf_γ ∫_{aD}^{bD} f(γ t) dt` (parts of segments, e.g. halves).

Main results:
* `IsUnitSegment.reverse`, `segPartInf_lower_le` (`F_{[0,½]}(x,y) ≤ F_{[½,1]}(y,x)`);
* `segmentIntegral_le_add_of_unique`: if all segments from `x` to `y` agree, then
  `F(x,y) ≤ F_{[0,½]}(x,y) + F_{[½,1]}(x,y)`;
* **`lowerSemicontinuous_segPartInf`**: if closed balls of finite radius are compact and `f` is
  lower semicontinuous, then `(x, y) ↦ segPartInf f a b x y` is lower semicontinuous on `M × M`
  (`0 ≤ a`, `b ≤ 1`). Proof: Arzelà–Ascoli for 1-Lipschitz curves on `[0, D + 1]` and Fatou.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal

namespace IntermediateCurvature

variable {M : Type*} [EMetricSpace M]

/-- `γ` is a **unit-speed minimizing segment** from `x` to `y`, parametrized on `[0, d(x, y)]`. -/
def IsUnitSegment (x y : M) (γ : ℝ → M) : Prop :=
  γ 0 = x ∧ γ (edist x y).toReal = y ∧
    ∀ s ∈ Icc 0 (edist x y).toReal, ∀ t ∈ Icc 0 (edist x y).toReal,
      edist (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- Infimum over unit segments `γ` from `x` to `y` of `∫_{a D}^{b D} f(γ t) dt`, `D = d(x, y)`. -/
def segPartInf (f : M → ℝ≥0∞) (a b : ℝ) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : IsUnitSegment x y γ),
    ∫⁻ t in Ioo (a * (edist x y).toReal) (b * (edist x y).toReal), f (γ t)

/-- The **Cheeger–Colding segment functional** `F_f(x, y)`: the infimum over unit-speed minimizing
segments `γ` from `x` to `y` of `∫_0^{d(x,y)} f(γ t) dt`. -/
def segmentIntegral (f : M → ℝ≥0∞) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : IsUnitSegment x y γ), ∫⁻ t in Ioo 0 (edist x y).toReal, f (γ t)

theorem segmentIntegral_eq_segPartInf (f : M → ℝ≥0∞) (x y : M) :
    segmentIntegral f x y = segPartInf f 0 1 x y := by
  simp only [segmentIntegral, segPartInf, zero_mul, one_mul]

theorem segPartInf_le {f : M → ℝ≥0∞} {a b : ℝ} {x y : M} {γ : ℝ → M}
    (hγ : IsUnitSegment x y γ) :
    segPartInf f a b x y ≤
      ∫⁻ t in Ioo (a * (edist x y).toReal) (b * (edist x y).toReal), f (γ t) :=
  iInf₂_le γ hγ

/-- The reversed segment. -/
theorem IsUnitSegment.reverse {x y : M} {γ : ℝ → M} (h : IsUnitSegment x y γ) :
    IsUnitSegment y x (fun t ↦ γ ((edist x y).toReal - t)) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hD : (edist y x).toReal = (edist x y).toReal := by rw [edist_comm]
  refine ⟨by simp only [sub_zero]; exact h1, by simp only [hD, sub_self]; exact h0, ?_⟩
  intro s hs t ht
  rw [hD] at hs ht
  simp only
  rw [h2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  congr 1
  rw [show (edist x y).toReal - s - ((edist x y).toReal - t) = -(s - t) by ring, abs_neg]

/-- Change of variables `t ↦ D - t`. -/
theorem lintegral_Ioo_reverse (g : ℝ → ℝ≥0∞) (D : ℝ) :
    ∫⁻ t in Ioo 0 (D / 2), g (D - t) = ∫⁻ t in Ioo (D / 2) D, g t := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ D - t) volume volume :=
    Measure.measurePreserving_sub_left volume D
  have hemb : MeasurableEmbedding (fun t : ℝ ↦ D - t) :=
    (MeasurableEquiv.subLeft D).measurableEmbedding
  have hpre : (fun t : ℝ ↦ D - t) ⁻¹' Ioo (D / 2) D = Ioo 0 (D / 2) := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb hemb g _

/-- **Reversal**: the lower half from `x` is the upper half from `y`. -/
theorem segPartInf_lower_le (f : M → ℝ≥0∞) (x y : M) :
    segPartInf f 0 (1 / 2) x y ≤ segPartInf f (1 / 2) 1 y x := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  have hD : (edist y x).toReal = (edist x y).toReal := by rw [edist_comm]
  refine (segPartInf_le (f := f) (a := 0) (b := 1 / 2) hγ.reverse).trans (le_of_eq ?_)
  rw [hD]
  simp only [zero_mul, one_mul]
  rw [show (1 / 2 : ℝ) * (edist x y).toReal = (edist x y).toReal / 2 by ring]
  exact lintegral_Ioo_reverse (fun t ↦ f (γ t)) _

/-- **Splitting at the midpoint** when all segments from `x` to `y` agree. -/
theorem segmentIntegral_le_add_of_unique {f : M → ℝ≥0∞} {x y : M} {γ₀ : ℝ → M}
    (hγ₀ : IsUnitSegment x y γ₀)
    (huniq : ∀ γ, IsUnitSegment x y γ → EqOn γ γ₀ (Icc 0 (edist x y).toReal)) :
    segmentIntegral f x y ≤ segPartInf f 0 (1 / 2) x y + segPartInf f (1 / 2) 1 x y := by
  set D := (edist x y).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have key : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
      ∫⁻ t in Ioo (a * D) (b * D), f (γ₀ t) ≤ segPartInf f a b x y := by
    intro a b ha hb
    refine le_iInf₂ fun γ hγ ↦ le_of_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)
    rw [huniq γ hγ ⟨(mul_nonneg ha hD0).trans ht.1.le,
      ht.2.le.trans (mul_le_of_le_one_left hD0 hb)⟩]
  have hsub : Ioo 0 D ⊆ Ioo 0 (D / 2) ∪ Icc (D / 2) D := by
    intro t ht
    by_cases h : t < D / 2
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨not_lt.mp h, ht.2.le⟩
  calc segmentIntegral f x y ≤ ∫⁻ t in Ioo 0 D, f (γ₀ t) := iInf₂_le γ₀ hγ₀
    _ ≤ ∫⁻ t in Ioo 0 (D / 2) ∪ Icc (D / 2) D, f (γ₀ t) := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Ioo 0 (D / 2), f (γ₀ t)) + ∫⁻ t in Icc (D / 2) D, f (γ₀ t) :=
      lintegral_union_le _ _ _
    _ = (∫⁻ t in Ioo (0 * D) (1 / 2 * D), f (γ₀ t)) +
        ∫⁻ t in Ioo (1 / 2 * D) (1 * D), f (γ₀ t) := by
      rw [zero_mul, one_mul, show (1 / 2 : ℝ) * D = D / 2 by ring,
        setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume) (a := D / 2) (b := D))]
    _ ≤ _ := add_le_add (key 0 (1 / 2) le_rfl (by norm_num)) (key (1 / 2) 1 (by norm_num) le_rfl)

/-! ### Lower semicontinuity -/

lemma abs_clamp_sub_clamp_le (D s t : ℝ) :
    |max 0 (min s D) - max 0 (min t D)| ≤ |s - t| := by
  have h1 := le_abs_self (s - t)
  have h2 := neg_abs_le (s - t)
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

lemma eq_of_tendsto_of_tendsto_edist {u v : ℕ → M} {p q : M} (hu : Tendsto u atTop (𝓝 p))
    (hv : Tendsto v atTop (𝓝 q)) (huv : Tendsto (fun i ↦ edist (u i) (v i)) atTop (𝓝 0)) :
    p = q :=
  edist_eq_zero.mp (tendsto_nhds_unique (hu.edist hv) huv)

/-- **Lower semicontinuity of the segment functional** (hence Borel measurability): if closed
balls of finite radius are compact and `f` is lower semicontinuous, then
`(x, y) ↦ segPartInf f a b x y` is lower semicontinuous (`0 ≤ a`, `b ≤ 1`). -/
theorem lowerSemicontinuous_segPartInf
    (hK : ∀ (x : M) (R : ℝ≥0∞), R ≠ ⊤ → IsCompact (closedEBall x R))
    {f : M → ℝ≥0∞} (hf : LowerSemicontinuous f) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    LowerSemicontinuous fun z : M × M ↦ segPartInf f a b z.1 z.2 := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine IsSeqClosed.isClosed fun z w hz hzw ↦ ?_
  simp only [mem_preimage, mem_Iic] at hz ⊢
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  set ε : ℕ → ℝ≥0∞ := fun i ↦ ((i : ℝ≥0∞) + 1)⁻¹ with hε
  have hεpos : ∀ i, ε i ≠ 0 := fun i ↦ ENNReal.inv_ne_zero.mpr (by simp)
  have hex : ∀ i, ∃ γ : ℝ → M, IsUnitSegment (z i).1 (z i).2 γ ∧
      ∫⁻ t in Ioo (a * (edist (z i).1 (z i).2).toReal) (b * (edist (z i).1 (z i).2).toReal),
        f (γ t) < c + ε i := by
    intro i
    have hlt : segPartInf f a b (z i).1 (z i).2 < c + ε i :=
      (hz i).trans_lt (ENNReal.lt_add_right hc (hεpos i))
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hγs, hγi⟩ := iInf_lt_iff.mp hγ
    exact ⟨γ, hγs, hγi⟩
  choose γ hγ hγI using hex
  set D : ℕ → ℝ := fun i ↦ (edist (z i).1 (z i).2).toReal with hDdef
  have hD0 : ∀ i, 0 ≤ D i := fun i ↦ ENNReal.toReal_nonneg
  have hxl : Tendsto (fun i ↦ (z i).1) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hzw
  have hyl : Tendsto (fun i ↦ (z i).2) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hzw
  have hfin : ∀ i, edist (z i).1 (z i).2 = ENNReal.ofReal (D i) := by
    intro i
    have := (hγ i).2.2 0 ⟨le_rfl, hD0 i⟩ (D i) ⟨hD0 i, le_rfl⟩
    rw [(hγ i).1, (hγ i).2.1, zero_sub, abs_neg, abs_of_nonneg (hD0 i)] at this
    exact this
  have hwfin : edist w.1 w.2 ≠ ⊤ := by
    obtain ⟨N₁, hN₁⟩ := EMetric.tendsto_atTop.mp hxl 1 one_pos
    obtain ⟨N₂, hN₂⟩ := EMetric.tendsto_atTop.mp hyl 1 one_pos
    set i := max N₁ N₂
    refine ne_top_of_le_ne_top ?_ (edist_triangle4 w.1 (z i).1 (z i).2 w.2)
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [edist_comm]; exact ne_top_of_lt (hN₁ i (le_max_left _ _))
    · rw [hfin]; exact ENNReal.ofReal_ne_top
    · exact ne_top_of_lt (hN₂ i (le_max_right _ _))
  set Dl := (edist w.1 w.2).toReal with hDl
  have hDl0 : 0 ≤ Dl := ENNReal.toReal_nonneg
  have hDt : Tendsto D atTop (𝓝 Dl) := (ENNReal.tendsto_toReal hwfin).comp (hxl.edist hyl)
  set L := Dl + 1 with hL
  have hL0 : 0 ≤ L := by linarith
  set Rad : ℝ≥0∞ := ENNReal.ofReal L + 1 with hRad
  set K := closedEBall w.1 Rad with hKdef
  have hKc : IsCompact K := hK _ _ (by simp [hRad])
  -- clamped curves
  set γ' : ℕ → ℝ → M := fun i t ↦ γ i (max 0 (min t (D i))) with hγ'
  have hcl_mem : ∀ i (t : ℝ), max 0 (min t (D i)) ∈ Icc 0 (D i) := fun i t ↦
    ⟨le_max_left _ _, max_le (hD0 i) (min_le_right _ _)⟩
  have hLip : ∀ i (s t : ℝ), edist (γ' i s) (γ' i t) ≤ edist s t := by
    intro i s t
    simp only [hγ']
    rw [(hγ i).2.2 _ (hcl_mem i s) _ (hcl_mem i t), edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_clamp_sub_clamp_le _ _ _)
  have hcont : ∀ i, Continuous (γ' i) := fun i ↦ (LipschitzWith.of_edist_le (hLip i)).continuous
  -- the compact family of curves
  set I : Set ℝ := Icc 0 L with hI
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  set g : ℕ → C(I, M) := fun i ↦ ⟨fun t ↦ γ' i t, (hcont i).comp continuous_subtype_val⟩ with hg
  set S : Set C(I, M) := {h | (∀ s t : I, edist (h s) (h t) ≤ edist s t) ∧ ∀ t, h t ∈ K}
    with hSdef
  have hS : IsCompact S := by
    refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
    · set T : Set (I → M) := {h | (∀ s t : I, edist (h s) (h t) ≤ edist s t) ∧ ∀ t, h t ∈ K}
        with hT
      have hTS : ContinuousMap.toFun '' S = T := by
        ext h
        constructor
        · rintro ⟨h', hh', rfl⟩
          exact hh'
        · intro hh
          exact ⟨⟨h, (LipschitzWith.of_edist_le hh.1).continuous⟩, hh, rfl⟩
      rw [hTS]
      have hTc : IsClosed T := by
        have e : T = (⋂ s : I, ⋂ t : I, {h : I → M | edist (h s) (h t) ≤ edist s t}) ∩
            ⋂ t : I, {h : I → M | h t ∈ K} := by
          ext h
          simp only [hT, mem_ofPred_eq, mem_inter_iff, mem_iInter]
        rw [e]
        refine IsClosed.inter (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ ?_)
          (isClosed_iInter fun t ↦ hKc.isClosed.preimage (continuous_apply t))
        exact isClosed_le ((continuous_apply s).edist (continuous_apply t)) continuous_const
      exact (isCompact_univ_pi fun _ ↦ hKc).of_isClosed_subset hTc (fun h hh t _ ↦ hh.2 t)
    · have : ∀ h : S, LipschitzWith 1 ((h : C(I, M)) : I → M) := fun h ↦
        LipschitzWith.of_edist_le h.2.1
      exact (LipschitzWith.uniformEquicontinuous _ 1 this).equicontinuous
  have hev : ∀ᶠ i in atTop, edist (z i).1 w.1 < 1 ∧ D i < L := by
    obtain ⟨N₁, hN₁⟩ := EMetric.tendsto_atTop.mp hxl 1 one_pos
    exact (eventually_atTop.mpr ⟨N₁, hN₁⟩).and (hDt.eventually (gt_mem_nhds (by linarith)))
  have hevS : ∀ᶠ i in atTop, g i ∈ S := by
    filter_upwards [hev] with i hi
    refine ⟨fun s t ↦ hLip i s t, fun t ↦ ?_⟩
    refine Metric.mem_closedEBall.mpr ?_
    show edist (γ' i t) w.1 ≤ Rad
    have h1 : edist (γ' i t) (z i).1 ≤ ENNReal.ofReal L := by
      simp only [hγ']
      rw [← (hγ i).1, (hγ i).2.2 _ (hcl_mem i t) 0 ⟨le_rfl, hD0 i⟩, sub_zero,
        abs_of_nonneg (hcl_mem i t).1]
      exact ENNReal.ofReal_le_ofReal ((hcl_mem i t).2.trans hi.2.le)
    calc edist (γ' i t) w.1 ≤ edist (γ' i t) (z i).1 + edist (z i).1 w.1 := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal L + 1 := add_le_add h1 hi.1.le
  obtain ⟨gl, -, φ, hφ, hφt⟩ := hS.tendsto_subseq' hevS.frequently
  have hφat : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hpt : ∀ t : I, Tendsto (fun i ↦ γ' (φ i) t) atTop (𝓝 (gl t)) := fun t ↦
    ((continuous_eval_const t).tendsto gl).comp hφt
  set γl : ℝ → M := fun t ↦ gl (projIcc 0 L hL0 t) with hγl
  have hγlI : ∀ t (ht : t ∈ Icc 0 L), γl t = gl ⟨t, ht⟩ := fun t ht ↦ by
    simp only [hγl, projIcc_of_mem hL0 ht]
  have hptR : ∀ t ∈ Icc 0 L, Tendsto (fun i ↦ γ' (φ i) t) atTop (𝓝 (γl t)) := fun t ht ↦ by
    rw [hγlI t ht]
    exact hpt ⟨t, ht⟩
  have hDφ : Tendsto (fun i ↦ D (φ i)) atTop (𝓝 Dl) := hDt.comp hφat
  have hDlL : Dl ≤ L := by linarith
  have hclt : ∀ t ∈ Icc 0 Dl, Tendsto (fun i ↦ max 0 (min t (D (φ i)))) atTop (𝓝 t) := by
    intro t ht
    have := ((show Continuous fun d : ℝ ↦ max 0 (min t d) by fun_prop).tendsto Dl).comp hDφ
    rwa [min_eq_left ht.2, max_eq_right ht.1] at this
  have hmemL : ∀ t ∈ Icc 0 Dl, t ∈ Icc 0 L := fun t ht ↦ ⟨ht.1, ht.2.trans hDlL⟩
  -- the limit curve is a unit segment from `w.1` to `w.2`
  have hseg : IsUnitSegment w.1 w.2 γl := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 : ∀ i, γ' (φ i) 0 = (z (φ i)).1 := fun i ↦ by
        simp only [hγ', min_eq_left (hD0 (φ i)), max_self]
        exact (hγ (φ i)).1
      refine tendsto_nhds_unique (hptR 0 ⟨le_rfl, hL0⟩) ?_
      exact (hxl.comp hφat).congr fun i ↦ (h0 i).symm
    · refine eq_of_tendsto_of_tendsto_edist (hptR Dl (hmemL Dl ⟨hDl0, le_rfl⟩))
        (hyl.comp hφat) ?_
      show Tendsto (fun i ↦ edist (γ' (φ i) Dl) (z (φ i)).2) atTop (𝓝 0)
      have he : ∀ i, edist (γ' (φ i) Dl) (z (φ i)).2 =
          ENNReal.ofReal |max 0 (min Dl (D (φ i))) - D (φ i)| := fun i ↦ by
        simp only [hγ']
        rw [← (hγ (φ i)).2.1]
        exact (hγ (φ i)).2.2 _ (hcl_mem _ _) _ ⟨hD0 _, le_rfl⟩
      simp_rw [he]
      have h1 := ((hclt Dl ⟨hDl0, le_rfl⟩).sub hDφ).abs
      rw [sub_self, abs_zero] at h1
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    · intro s hs t ht
      refine tendsto_nhds_unique ((hptR s (hmemL s hs)).edist (hptR t (hmemL t ht))) ?_
      have he : ∀ i, edist (γ' (φ i) s) (γ' (φ i) t) =
          ENNReal.ofReal |max 0 (min s (D (φ i))) - max 0 (min t (D (φ i)))| := fun i ↦ by
        simp only [hγ']
        exact (hγ (φ i)).2.2 _ (hcl_mem _ _) _ (hcl_mem _ _)
      simp_rw [he]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (((hclt s hs).sub (hclt t ht)).abs)
  -- Fatou
  set h : ℕ → ℝ → ℝ≥0∞ := fun i t ↦
    (Ioo (a * D (φ i)) (b * D (φ i))).indicator (fun t ↦ f (γ' (φ i) t)) t with hh
  have hmeas : ∀ i, Measurable (h i) := fun i ↦
    ((hf.comp (hcont (φ i))).measurable).indicator measurableSet_Ioo
  have hint_eq : ∀ i, ∫⁻ t, h i t =
      ∫⁻ t in Ioo (a * D (φ i)) (b * D (φ i)), f (γ (φ i) t) := by
    intro i
    simp only [hh]
    rw [lintegral_indicator measurableSet_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h0 : 0 ≤ t := (mul_nonneg ha (hD0 _)).trans ht.1.le
    have h1 : t ≤ D (φ i) := ht.2.le.trans (mul_le_of_le_one_left (hD0 _) hb)
    simp only [hγ', min_eq_left h1, max_eq_right h0]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun i ↦ ?_
    simp [hε]
  have hlim : liminf (fun i ↦ ∫⁻ t, h i t) atTop ≤ c := by
    have hc' : Tendsto (fun i ↦ c + ε (φ i)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add (hε0.comp hφat)
    calc liminf (fun i ↦ ∫⁻ t, h i t) atTop ≤ liminf (fun i ↦ c + ε (φ i)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
          rw [hint_eq i]
          exact (hγI (φ i)).le
      _ = c := hc'.liminf_eq
  have hpoint : ∀ t, (Ioo (a * Dl) (b * Dl)).indicator (fun t ↦ f (γl t)) t ≤
      liminf (fun i ↦ h i t) atTop := by
    intro t
    by_cases ht : t ∈ Ioo (a * Dl) (b * Dl)
    · rw [indicator_of_mem ht]
      have h0 : 0 ≤ t := (mul_nonneg ha hDl0).trans ht.1.le
      have h1 : t ≤ Dl := ht.2.le.trans (mul_le_of_le_one_left hDl0 hb)
      have ev : ∀ᶠ i in atTop, t ∈ Ioo (a * D (φ i)) (b * D (φ i)) :=
        ((hDφ.const_mul a).eventually (gt_mem_nhds ht.1)).and
          ((hDφ.const_mul b).eventually (lt_mem_nhds ht.2))
      have hcong : (fun i ↦ h i t) =ᶠ[atTop] fun i ↦ f (γ' (φ i) t) := by
        filter_upwards [ev] with i hi
        simp only [hh, indicator_of_mem hi]
      rw [liminf_congr hcong]
      have hγt := hptR t (hmemL t ⟨h0, h1⟩)
      calc f (γl t) ≤ liminf f (𝓝 (γl t)) := lowerSemicontinuous_iff_le_liminf.mp hf _
        _ ≤ liminf (f ∘ fun i ↦ γ' (φ i) t) atTop := hγt.liminf_le_liminf_comp
    · rw [indicator_of_notMem ht]
      exact bot_le
  calc segPartInf f a b w.1 w.2 ≤ ∫⁻ t in Ioo (a * Dl) (b * Dl), f (γl t) := segPartInf_le hseg
    _ = ∫⁻ t, (Ioo (a * Dl) (b * Dl)).indicator (fun t ↦ f (γl t)) t :=
      (lintegral_indicator measurableSet_Ioo _).symm
    _ ≤ ∫⁻ t, liminf (fun i ↦ h i t) atTop := lintegral_mono hpoint
    _ ≤ liminf (fun i ↦ ∫⁻ t, h i t) atTop := lintegral_liminf_le hmeas
    _ ≤ c := hlim

end IntermediateCurvature
