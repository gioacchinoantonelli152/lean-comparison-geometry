module

public import RicciGeometry.Comparison.ExtensionCountAux

/-!
# Volume count of disjoint balls inside a non-extendable set (auxiliary)

Auxiliary file of `RicciGeometry.Comparison.ExtensionCount`: on a complete Riemannian
`(m+1)`-manifold with `Ric ≥ -1`, a family of disjoint balls of radius `s` inside
`noExtSet p a b η` has at most `C η / (V(0,1) sⁿ / V(-1, b))` members, by the cut-window estimate
and relative Bishop-Gromov.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem cutWindowConst_nonneg (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ cutWindowConst m a b := by
  unfold cutWindowConst
  have hmono := sn_mono_of_nonpos (κ := -(1 / (m : ℝ)))
    (by have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        linarith)
  have h1 : 0 ≤ sn (-(1 / (m : ℝ))) b := by simpa using hmono hb
  have h2 : 0 ≤ sn (-(1 / (m : ℝ))) (a / 2) := by simpa using hmono (by positivity : 0 ≤ a / 2)
  exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg h1 h2) m)

section Volume

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Relative Bishop-Gromov (lower bound).** If `Ric ≥ -1`, `d(x, p) + r ≤ D` and `0 < s ≤ D`,
then `|B_s(x)| ≥ V(n, 0, 1) sⁿ / V(n, -1, D) · |B_r(p)|`. -/
theorem ballVolume_ge_of_bg (hn : 1 ≤ n) (hRic : RicciGE n M (-1)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p x : M} {r D s : ℝ} (hr : 0 < r) (hfin : edist x p ≠ ⊤)
    (hD : (edist x p).toReal + r ≤ D) (hs : 0 < s) (hsD : s ≤ D) :
    volModel n 0 1 * s ^ n / volModel n (-1) D * ballVolume μ p r ≤ ballVolume μ x s := by
  have hRicN := ricciGE_normalize hn hRic
  have hD0 : 0 < D := hs.trans_le hsD
  have hsub : eball p (ENNReal.ofReal r) ⊆ eball x (ENNReal.ofReal D) := by
    intro z hz
    rw [mem_eball'] at hz ⊢
    calc edist x z ≤ edist x p + edist p z := edist_triangle _ _ _
      _ < edist x p + ENNReal.ofReal r := ENNReal.add_lt_add_left hfin hz
      _ = ENNReal.ofReal ((edist x p).toReal + r) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hr.le, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hD
  have hfinD : μ (eball x (ENNReal.ofReal D)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (measure_eball_le_volModel_of_ricciGE hn hRicN hμ x hD0 (Or.inl (by norm_num)))
  have hpD : ballVolume μ p r ≤ ballVolume μ x D := ENNReal.toReal_mono hfinD (measure_mono hsub)
  have hBG := ballVolume_div_volModel_antitone hn (by norm_num) hRicN hμ x hs hsD
  have hVD := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) hD0
  have hVs := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) hs
  have hV01 := volModel_pos hn (le_refl (0 : ℝ)) one_pos
  have hsn : 0 < s ^ n := by positivity
  have h0s : volModel n 0 1 * s ^ n ≤ volModel n (-1) s := by
    have := volModel_mul_sq n 0 hs 1
    rw [zero_mul, mul_one] at this
    rw [this]
    exact volModel_zero_le hn (by norm_num) hs.le
  have h1 : ballVolume μ p r / volModel n (-1) D ≤ ballVolume μ x s / volModel n (-1) s :=
    (div_le_div_of_nonneg_right hpD hVD.le).trans hBG
  calc volModel n 0 1 * s ^ n / volModel n (-1) D * ballVolume μ p r
      = (ballVolume μ p r / volModel n (-1) D) * (volModel n 0 1 * s ^ n) := by ring
    _ ≤ (ballVolume μ x s / volModel n (-1) s) * volModel n (-1) s :=
        mul_le_mul h1 h0s (mul_pos hV01 hsn).le (div_nonneg ENNReal.toReal_nonneg hVs.le)
    _ = ballVolume μ x s := by field_simp

end Volume
section Count

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M]

/-- **Volume count.** On a complete Riemannian `(m+1)`-manifold with `Ric ≥ -1` (`m > 0`), if
the open balls `B_s(c f)`, `f ∈ F`, are pairwise disjoint and contained in `noExtSet p a b η`
(`0 < a ≤ b`, `0 < η`, `0 < s ≤ b`, and `d(c f, p) + a ≤ b`), then
`|F| · V(0,1) sⁿ / V(-1, b) ≤ C η`, `C = cutWindowConst m a b`, `n = m + 1`. -/
theorem card_mul_le_of_disjoint_balls (hRic : RicciGE (m + 1) M (-1)) (hm : 0 < m) {ι : Type*}
    (F : Finset ι) (c : ι → M) (p : M) {a b η s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η)
    (hs : 0 < s) (hsb : s ≤ b) (hfin : ∀ f ∈ F, edist (c f) p ≠ ⊤)
    (hD : ∀ f ∈ F, (edist (c f) p).toReal + a ≤ b)
    (hdisj : (↑F : Set ι).PairwiseDisjoint fun f ↦ eball (c f) (ENNReal.ofReal s))
    (hsub : (⋃ f ∈ F, eball (c f) (ENNReal.ofReal s)) ⊆ noExtSet p a b η) :
    (F.card : ℝ) * (volModel (m + 1) 0 1 * s ^ (m + 1) / volModel (m + 1) (-1) b) ≤
      cutWindowConst m a b * η := by
  classical
  set μ := notesVolume (m + 1) M with hμdef
  have hμ : IsRiemannianVolume (m + 1) M μ := isRiemannianVolume_notesVolume
  have hn : 1 ≤ m + 1 := by omega
  have hVfin : μ (eball p (ENNReal.ofReal a)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_of_ricciGE hn (ricciGE_normalize hn hRic) hμ p ha
        (Or.inl (by norm_num)))
  set V := ballVolume μ p a with hV
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_eball_pos hμ p ha).ne' hVfin
  set c0 := volModel (m + 1) 0 1 * s ^ (m + 1) / volModel (m + 1) (-1) b with hc0
  have hlow : ∀ f ∈ F, ENNReal.ofReal (c0 * V) ≤ μ (eball (c f) (ENNReal.ofReal s)) :=
    fun f hf ↦ ENNReal.ofReal_le_of_le_toReal
      (ballVolume_ge_of_bg hn hRic hμ ha (hfin f hf) (hD f hf) hs hsb)
  have hsum : F.card • ENNReal.ofReal (c0 * V) ≤
      μ (⋃ f ∈ F, eball (c f) (ENNReal.ofReal s)) := by
    rw [measure_biUnion_finset hdisj fun f _ ↦ isOpen_eball.measurableSet]
    exact Finset.card_nsmul_le_sum _ _ _ hlow
  have hU := measure_le_of_subset_noExtSet hm hRic hμ p ha hab hη
    (Finset.measurableSet_biUnion F fun f _ ↦ isOpen_eball.measurableSet) hsub
  have h := hsum.trans hU
  have hCw := cutWindowConst_nonneg m ha (ha.le.trans hab)
  have hVe : μ (eball p (ENNReal.ofReal a)) = ENNReal.ofReal V := (ENNReal.ofReal_toReal hVfin).symm
  rw [nsmul_eq_mul, hVe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg hCw hη.le),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hCw hη.le) hVpos.le)] at h
  exact le_of_mul_le_mul_right (by linarith) hVpos

end Count

end RicciGeometry
