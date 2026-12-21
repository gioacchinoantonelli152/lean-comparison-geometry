module

public import RicciGeometry.Comparison.CutWindowVolumeAux
public import RicciGeometry.Comparison.ComponentReduction

/-!
# The cut-window volume estimate (Cheeger–Colding I, Lemma 2.16)

On a complete Riemannian `n`-manifold with `Ric ≥ -1`, the set of annulus points
`a ≤ d(p, z) ≤ b` which cannot be extended away from `p` by `η` (`noExtSet p a b η`,
`RicciGeometry.Comparison.CutWindowVolumeAux`) has volume `O(η)` relative to a ball.

Proof (polar coordinates on the manifold, no transport; this avoids the leak of De Philippis–Gigli,
Prop. 3.5, Step 2). If `exp_p(t θ) ∈ noExtSet`, `t < c(θ)`, then `a ≤ t ≤ b` and `c(θ) < t + η`
(else `exp_p((t + η) θ)` is an extension). So the radial integrand lives in the window
`(c(θ) - η, c(θ)) ∩ [a, b]` of length `≤ η`, and only if `c(θ) > a`. By the pinned monotonicity of
`J(θ, t) / sn_κ(t)^{n-1}` (`polarDensity_comparison`, `κ = -1 / (n - 1)`) one has `J(θ, t) ≤ K J(θ, s)`
for `t ∈ [a, b]`, `s ∈ (a/2, a)`, `K = (sn_κ(b) / sn_κ(a/2))^{n-1}`; averaging in `s` compares with
the inner shell `(a/2, a)`, whose polar integral is bounded by the volume of `B_a(p)`.

* `cutWindowConst m a b = 2 / a * (sn_κ(b) / sn_κ(a/2))^m`, `κ = -(1/m)`;
* `ray_window_bound`: the per-ray inequality;
* `measure_le_of_subset_noExtSet_of_connected`: `μ(U) ≤ C η μ(B_a(p))` for measurable
  `U ⊆ noExtSet p a b η` (`M` connected);
* `measure_le_of_subset_noExtSet`: the same without connectedness (component of `p`);
* `CutWindowStatement`, `cutWindowStatement`: the statement (`C = C(n, a, b)`, open `U`,
  `μ(U) ≤ C η μ(B_b(p))`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclideanCW (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- The constant of the cut-window estimate:
`2 / a * (sn_κ(b) / sn_κ(a/2))^m`, `κ = -(1/m)` (`n = m + 1`). -/
def cutWindowConst (m : ℕ) (a b : ℝ) : ℝ :=
  2 / a * (sn (-(1 / (m : ℝ))) b / sn (-(1 / (m : ℝ))) (a / 2)) ^ m

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **The per-ray window bound.** For a unit direction `θ`, the radial integral of the indicator of
`U ⊆ noExtSet p a b η` (up to `min (c(Lθ), R)`) is at most `C η` times the radial integral of the
density up to `min (c(Lθ), a)`, `C = cutWindowConst m a b`. -/
theorem ray_window_bound [CompleteSpace M] (hm : 0 < m) (hRic : RicciGE (m + 1) M (-1))
    {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L)
    {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) {a b η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η)
    {U : Set M} (hUN : U ⊆ noExtSet p a b η) (R : ℝ) :
    ∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        U.indicator 1 (expMap (E := 𝔼 (m + 1)) p (t • L θ)) *
          ENNReal.ofReal (polarDensity p L θ t) ≤
      ENNReal.ofReal (cutWindowConst m a b * η) *
        ∫⁻ t in Ioo 0 (truncCutTime p (L θ) a), ENNReal.ofReal (polarDensity p L θ t) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set κ : ℝ := -(1 / (m : ℝ)) with hκdef
  have hκ : κ ≤ 0 := by rw [hκdef]; have : (0 : ℝ) ≤ 1 / m := by positivity
                        linarith
  have hmκ : (m : ℝ) * κ = -1 := by rw [hκdef]; field_simp
  have hRic' : RicciGE (m + 1) M (m * κ) := by rw [hmκ]; exact hRic
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  obtain ⟨hsn, hanti, -⟩ := polarDensity_comparison hm hRic' hL hθ R
  have hcut : ∀ t ∈ Ioo 0 (truncCutTime p (L θ) R), ENNReal.ofReal t ≤ cutTime p (L θ) :=
    fun t ht ↦ ((lt_truncCutTime_iff ht.1).1 ht.2).1.le
  have hcfin : ENNReal.ofReal (truncCutTime p (L θ) R) ≤ cutTime p (L θ) := by
    have h : ENNReal.ofReal (truncCutTime p (L θ) R) = min (cutTime p (L θ)) (ENNReal.ofReal R) :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    rw [h]; exact min_le_left _ _
  set c := truncCutTime p (L θ) R with hc
  set J := polarDensity p L θ with hJ
  have hsna : 0 < sn κ (a / 2) := sn_pos_of_nonpos hκ (by linarith)
  have hsnb : 0 ≤ sn κ b := sn_nonneg_of_nonpos hκ (by linarith)
  set K : ℝ := (sn κ b / sn κ (a / 2)) ^ m with hK
  have hK0 : 0 ≤ K := pow_nonneg (div_nonneg hsnb hsna.le) _
  have hCη : cutWindowConst m a b * η = 2 / a * (K * η) := by
    rw [cutWindowConst, ← hκdef, ← hK]; ring
  -- every point of `U` on the ray lies in the window
  have key : ∀ t ∈ Ioo 0 c, expMap (E := 𝔼 (m + 1)) p (t • L θ) ∈ U →
      a ≤ t ∧ t ≤ b ∧ c - η < t := by
    intro t ht hmem
    obtain ⟨h1, h2, h3⟩ := hUN hmem
    rw [edist_expMap_smul_of_le_cutTime hu ht.1.le (hcut t ht)] at h1 h2
    have hta : a ≤ t := (ENNReal.ofReal_le_ofReal_iff ht.1.le).1 h1
    have htb : t ≤ b := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
    refine ⟨hta, htb, ?_⟩
    by_contra hcon
    push Not at hcon
    refine h3 (hasExtension_expMap_smul hu ht.1.le hη.le ?_)
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hcfin
  by_cases hca : c ≤ a
  · refine le_trans (b := 0) ?_ zero_le
    refine (setLIntegral_mono' (g := fun _ ↦ 0) measurableSet_Ioo fun t ht ↦ ?_).trans (by simp)
    by_cases hmem : expMap (E := 𝔼 (m + 1)) p (t • L θ) ∈ U
    · have := (key t ht hmem).1
      linarith [ht.2]
    · rw [indicator_of_notMem hmem]; simp
  · push Not at hca
    have hsub : Ioo (a / 2) a ⊆ Ioo 0 (truncCutTime p (L θ) a) := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      refine ⟨hs0, (lt_truncCutTime_iff hs0).2 ⟨?_, hs.2⟩⟩
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (hs.2.trans hca))
        hcfin
    have hshell : ∀ s ∈ Ioo (a / 2) a,
        ∫⁻ t in Ioo 0 c, U.indicator 1 (expMap (E := 𝔼 (m + 1)) p (t • L θ)) *
            ENNReal.ofReal (J t) ≤ ENNReal.ofReal (K * η) * ENNReal.ofReal (J s) := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hsc : s ∈ Ioo 0 c := ⟨hs0, by linarith [hs.2]⟩
      have hJs0 : 0 ≤ J s := polarDensity_nonneg p L θ hs0.le
      have hJs : ∀ t ∈ Ioo 0 c, a ≤ t → t ≤ b → J t ≤ K * J s := by
        intro t ht hat htb
        have h1 := hanti hsc ht (by linarith [hs.2])
        simp only at h1
        have snt := hsn t ht
        have sns := hsn s hsc
        have h2 : J t ≤ J s * (sn κ t / sn κ s) ^ m := by
          rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos sns m)]
          rwa [div_le_div_iff₀ (pow_pos snt m) (pow_pos sns m)] at h1
        have h3 : sn κ t / sn κ s ≤ sn κ b / sn κ (a / 2) :=
          div_le_div₀ hsnb (sn_mono_of_nonpos hκ htb) hsna (sn_mono_of_nonpos hκ hs.1.le)
        have h4 := pow_le_pow_left₀ (div_nonneg snt.le sns.le) h3 m
        calc J t ≤ J s * (sn κ t / sn κ s) ^ m := h2
          _ ≤ J s * K := mul_le_mul_of_nonneg_left h4 hJs0
          _ = K * J s := mul_comm _ _
      set W : Set ℝ := Ioo (c - η) c ∩ Icc a b with hW
      have hWm : MeasurableSet W := measurableSet_Ioo.inter measurableSet_Icc
      have hWvol : volume W ≤ ENNReal.ofReal η := by
        refine (measure_mono inter_subset_left).trans ?_
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_rfl
      calc ∫⁻ t in Ioo 0 c, U.indicator 1 (expMap (E := 𝔼 (m + 1)) p (t • L θ)) *
              ENNReal.ofReal (J t)
          ≤ ∫⁻ t in Ioo 0 c, (W.indicator fun _ ↦ ENNReal.ofReal (K * J s)) t := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            by_cases hmem : expMap (E := 𝔼 (m + 1)) p (t • L θ) ∈ U
            · rw [indicator_of_mem hmem, Pi.one_apply, one_mul]
              obtain ⟨h1, h2, h3⟩ := key t ht hmem
              rw [indicator_of_mem (show t ∈ W from ⟨⟨h3, ht.2⟩, h1, h2⟩)]
              exact ENNReal.ofReal_le_ofReal (hJs t ht h1 h2)
            · rw [indicator_of_notMem hmem]; simp
        _ ≤ ∫⁻ t, (W.indicator fun _ ↦ ENNReal.ofReal (K * J s)) t :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (K * J s) * volume W := lintegral_indicator_const hWm _
        _ ≤ ENNReal.ofReal (K * J s) * ENNReal.ofReal η := mul_le_mul_right hWvol _
        _ = ENNReal.ofReal (K * η) * ENNReal.ofReal (J s) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hK0 hJs0), ← ENNReal.ofReal_mul (mul_nonneg hK0 hη.le)]
            congr 1; ring
    set F := ∫⁻ t in Ioo 0 c, U.indicator 1 (expMap (E := 𝔼 (m + 1)) p (t • L θ)) *
      ENNReal.ofReal (J t) with hF
    set G := ∫⁻ t in Ioo 0 (truncCutTime p (L θ) a), ENNReal.ofReal (J t) with hG
    have havg : ENNReal.ofReal (a / 2) * F ≤ ENNReal.ofReal (K * η) * G := by
      calc ENNReal.ofReal (a / 2) * F = ∫⁻ _ in Ioo (a / 2) a, F := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm, show a - a / 2 = a / 2 by ring]
        _ ≤ ∫⁻ s in Ioo (a / 2) a, ENNReal.ofReal (K * η) * ENNReal.ofReal (J s) :=
            setLIntegral_mono' measurableSet_Ioo hshell
        _ = ENNReal.ofReal (K * η) * ∫⁻ s in Ioo (a / 2) a, ENNReal.ofReal (J s) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (K * η) * G := mul_le_mul_right (lintegral_mono_set hsub) _
    calc F = ENNReal.ofReal (2 / a) * (ENNReal.ofReal (a / 2) * F) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show 2 / a * (a / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (2 / a) * (ENNReal.ofReal (K * η) * G) := mul_le_mul_right havg _
      _ = ENNReal.ofReal (cutWindowConst m a b * η) * G := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hCη]

/-- **Cut-window estimate, connected case.** For measurable `U ⊆ noExtSet p a b η`,
`μ(U) ≤ C η μ(B_a(p))`, `C = cutWindowConst m a b`. -/
theorem measure_le_of_subset_noExtSet_of_connected [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (hm : 0 < m) (hRic : RicciGE (m + 1) M (-1))
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {a b η : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hη : 0 < η) {U : Set M} (hU : MeasurableSet U)
    (hUN : U ⊆ noExtSet p a b η) :
    μ U ≤ ENNReal.ofReal (cutWindowConst m a b * η) * μ (eball p (ENNReal.ofReal a)) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hUball : U ∩ eball p (ENNReal.ofReal (b + 1)) = U := by
    refine inter_eq_left.2 fun z hz ↦ ?_
    rw [Metric.mem_eball, edist_comm]
    exact lt_of_le_of_lt (hUN hz).2.1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have h := measure_inter_eball_eq_polar (Nat.succ_pos m) hμ hL hU (b + 1)
  rw [hUball] at h
  rw [h, measure_eball_eq_polar' hμ hL a, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun θ ↦
    ray_window_bound hm hRic hL (by simp) ha hab hη hUN (b + 1)

/-- **Cut-window estimate**, `M` not necessarily connected (component of `p`). -/
theorem measure_le_of_subset_noExtSet [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
    (hm : 0 < m) (hRic : RicciGE (m + 1) M (-1)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {a b η : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hη : 0 < η) {U : Set M} (hU : MeasurableSet U) (hUN : U ⊆ noExtSet p a b η) :
    μ U ≤ ENNReal.ofReal (cutWindowConst m a b * η) * μ (eball p (ENNReal.ofReal a)) := by
  have hUc : U ⊆ componentOpens (𝔼 (m + 1)) p := fun z hz ↦
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hUN hz).2.1)
  have hUN' : (Subtype.val ⁻¹' U : Set (componentOpens (𝔼 (m + 1)) p)) ⊆
      noExtSet (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 (m + 1)) p) a b η := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hUN hz
    refine ⟨h1, h2, fun ⟨v, hv1, hv2⟩ ↦ h3 ⟨v.1, hv1, hv2⟩⟩
  have h := measure_le_of_subset_noExtSet_of_connected (M := componentOpens (𝔼 (m + 1)) p) hm
    (ricciGE_restrict (componentOpens (𝔼 (m + 1)) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 (m + 1)) p) hμ) ⟨p, mem_componentOpens _ p⟩ ha
    hab hη (measurable_subtype_coe hU) hUN'
  rw [comap_apply, comap_eball_component _ 𝓘(ℝ, 𝔼 (m + 1)), image_preimage_eq_inter_range,
    Subtype.range_coe, inter_eq_left.2 hUc] at h
  exact h

/-- **Cut-window statement** (CB-D; Cheeger–Colding I, Lemma 2.16). There is `C = C(n, a, b)` such
that for every complete Riemannian `n`-manifold `M` with `Ric ≥ -1` and Riemannian volume `μ`,
every `p ∈ M`, `0 < η ≤ a/2` and every open `U ⊆ noExtSet p a b η`:
`μ(U) ≤ C η μ(B_b(p))`. -/
def CutWindowStatement (n : ℕ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-1) →
      ∀ (p : M) (η : ℝ), 0 < η → η ≤ a / 2 → ∀ U : Set M, IsOpen U → U ⊆ noExtSet p a b η →
        μ U ≤ ENNReal.ofReal (C * η) * μ (eball p (ENNReal.ofReal b))

/-- The cut-window statement holds for `n ≥ 2` and `0 < a < b`, with
`C = cutWindowConst (n - 1) a b`. -/
theorem cutWindowStatement (n : ℕ) (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    CutWindowStatement.{u} n a b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨cutWindowConst m a b, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p η hη _ U hU hUN ↦ ?_⟩
  refine (measure_le_of_subset_noExtSet (by omega) hRic hμ p ha hab.le hη hU.measurableSet
    hUN).trans ?_
  exact mul_le_mul_right (measure_mono (Metric.eball_subset_eball
    (ENNReal.ofReal_le_ofReal hab.le))) _

end RicciGeometry
