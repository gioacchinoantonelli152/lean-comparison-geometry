module

public import RicciGeometry.Splitting.AlmostLine
public import IntermediateCurvature.Splitting.QS
public import IntermediateCurvature.Splitting.Prop22Core
public import IntermediateCurvature.Paper.Prop44Harmonic
public import IntermediateCurvature.Analysis.ChengYauPoisson
public import IntermediateCurvature.Statement.ExistsIsRiemannianVolume

/-!
# Almost splitting with a closed-ball approximation (Theorem 16.1, n ≥ 2, connected M)

Steps 2–5 of the proof of Theorem 16.1 (= 17.5) of the lecture notes, by the route of the
intermediate-curvature source: an almost line gives a split frame at scale `r` (step 1,
`RicciGeometry.excessFn_le_of_almostLine`), hence a harmonic splitting map with an `L²` bound
(`IntermediateCurvature.exists_splitting_map_of_splitFrame`, Prop 2.2 of arXiv:2608.14507); its `L¹`
defect is small (pointwise AM–GM, no doubling needed since `2r` is the QS radius); the QS theorem
(`IntermediateCurvature.exists_product_approx_of_splitting`) gives a pointed approximation of
`B̄₁(p)` by a ball of `ℝ¹ × Y` with `Y` proper and geodesic.

Internal: the conclusion uses the closed-ball map convention `GHClose`; the public statement
(`RicciGeometry.almost_splitting`) converts it with `pghEDist_eball_le_of_ghClose`. Restrictions of this
file: `n ≥ 2` and connected `M` (removed in the public statement by separate arguments).
-/

@[expose] public section

open Metric MeasureTheory Bundle Set
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature

/-- QS radius `R = qsRad n 1 (CP22 n) 1 θ`; the frame scale is `r = R/2`. -/
noncomputable def asR (n : ℕ) (θ : ℝ) : ℝ := qsRad n 1 (CP22 n) 1 θ

/-- QS admissible defect/curvature bound `α`. -/
noncomputable def asAlpha (n : ℕ) (θ : ℝ) : ℝ := qsAlpha n 1 (CP22 n) 1 θ

/-- `c = 1 + r⁻²` with `r = R/2`. -/
noncomputable def asC (n : ℕ) (θ : ℝ) : ℝ := 1 + 1 / (asR n θ / 2) ^ 2

/-- The `L²` accuracy `η = α²/(2c)` asked of the splitting map. -/
noncomputable def asEta (n : ℕ) (θ : ℝ) : ℝ := asAlpha n θ ^ 2 / (2 * asC n θ)

/-- The admissible `δ` (for `n ≥ 2`, `θ > 0`). -/
noncomputable def asDelta (n : ℕ) (θ : ℝ) : ℝ :=
  min (almostLineDelta n (coreEps n 1 (asEta n θ)) (asR n θ / 2))
    (min (asAlpha n θ / n)
      (min (coreEps n 1 (asEta n θ) / (n * (asR n θ / 2) ^ 2))
        (2 / (coreL n 1 (asEta n θ) * (asR n θ / 2)))))

lemma asR_pos (n : ℕ) {θ : ℝ} : 0 < asR n θ := by
  unfold asR qsRad qsRad5
  have := qsRp_pos (k := 1) (CP22_pos n).le (by norm_num : (0 : ℝ) ≤ 1 + 1)
    (qsRg_nonneg n one_pos θ)
  positivity

lemma asAlpha_pos (n : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < asAlpha n θ := by
  have hK := (CP22_pos n).le
  have hR : (0 : ℝ) ≤ 1 + 1 := by norm_num
  have hRg := qsRg_nonneg n one_pos θ
  have hε := qsEps_pos n 1 hθ
  have hRp := qsRp_pos (k := 1) hK hR hRg
  have hr := qsCell_pos (k := 1) hK hR hRg hε
  have hW := one_le_qsW (k := 1) hK hR hRg
  have hC := qsCBG_pos (k := 1) n hK hR hRg hε
  have hN : 0 ≤ qsNinst n 1 (CP22 n) (1 + 1) (qsRg n 1 θ) (qsEps n 1 θ) := by
    unfold qsNinst; positivity
  have hS := (segConst_pos (n - 1) (-1)).le
  unfold asAlpha qsAlpha qsAlpha5 qsRad5
  refine lt_min (by positivity) (lt_min (div_pos hr (by positivity)) (div_pos (by positivity) ?_))
  positivity

lemma asC_pos (n : ℕ) (θ : ℝ) : 0 < asC n θ := by
  have := asR_pos n (θ := θ); unfold asC; positivity

lemma asEta_pos (n : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < asEta n θ := by
  have := asAlpha_pos n hθ; have := asC_pos n θ; unfold asEta; positivity

lemma asDelta_pos {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) : 0 < asDelta n θ := by
  have hR := asR_pos n (θ := θ)
  have hη := asEta_pos n hθ
  have hc := coreEps_pos (n := n) (k := 1) hη
  have hα := asAlpha_pos n hθ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < coreL n 1 (asEta n θ) := lt_of_lt_of_le (by norm_num) (le_coreL n 1 _)
  unfold asDelta
  exact lt_min (almostLineDelta_pos (by omega) hc (by positivity))
    (lt_min (div_pos hα hn0) (lt_min (div_pos hc (mul_pos hn0 (by positivity)))
      (div_pos two_pos (mul_pos hL (by positivity)))))

/-- Pointwise defect conversion for one function: `|G - 1| + |Hess| ≤ λ + c/(2λ) · (|G-1|² + r²|Hess|²)`. -/
lemma defect_le_of_sq {a b r lam : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hr : 0 < r) (hl : 0 < lam) :
    a + b ≤ lam + (1 + 1 / r ^ 2) / (2 * lam) * (a ^ 2 + r ^ 2 * b ^ 2) := by
  have h1 : a ^ 2 + b ^ 2 ≤ (1 + 1 / r ^ 2) * (a ^ 2 + r ^ 2 * b ^ 2) := by
    have hr2 : 0 < r ^ 2 := by positivity
    have : (1 + 1 / r ^ 2) * (a ^ 2 + r ^ 2 * b ^ 2) =
        a ^ 2 + b ^ 2 + (a ^ 2 / r ^ 2 + r ^ 2 * b ^ 2) := by field_simp; ring
    rw [this]
    have : 0 ≤ a ^ 2 / r ^ 2 + r ^ 2 * b ^ 2 := by positivity
    linarith
  have h2 : a + b ≤ lam + (a ^ 2 + b ^ 2) / (2 * lam) := by
    rw [← sub_nonneg]
    have : lam + (a ^ 2 + b ^ 2) / (2 * lam) - (a + b) =
        ((a - lam) ^ 2 + (b - lam) ^ 2) / (2 * lam) := by field_simp; ring
    rw [this]; positivity
  calc a + b ≤ lam + (a ^ 2 + b ^ 2) / (2 * lam) := h2
    _ ≤ lam + (1 + 1 / r ^ 2) * (a ^ 2 + r ^ 2 * b ^ 2) / (2 * lam) := by gcongr
    _ = _ := by ring

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 16.1, closed-ball map form** (`n ≥ 2`, `M` connected): an almost line through `p` gives a
pointed `θ`-closeness of `B̄₁(p)` with a ball of `ℝ¹ × Y`, `Y` proper and geodesic. -/
theorem exists_ghClose_of_almostLine (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) {δ : ℝ} (hδ : 0 < δ)
    (hδs : δ ≤ asDelta n θ) (hRic : RicciGE n M (-(((n : ℝ) - 1) * δ))) {p qp qm : M}
    (hp : δ⁻¹ ≤ distFn p qp) (hm : δ⁻¹ ≤ distFn p qm) (hE : excessFn qp qm p ≤ δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
      ∃ (y : Y) (f : MetricOf M → WithLp 2 ((𝔼 1) × Y)),
        GHClose f (toMetricOf p) (WithLp.toLp 2 (0, y)) 1 θ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  -- constants
  set R := asR n θ with hRdef
  set r : ℝ := R / 2 with hrdef
  have hR : 0 < R := asR_pos n
  have hr : 0 < r := by positivity
  have h2r : 2 * r = R := by rw [hrdef]; ring
  set α := asAlpha n θ with hαdef
  have hα : 0 < α := asAlpha_pos n hθ
  set η := asEta n θ with hηdef
  have hη : 0 < η := asEta_pos n hθ
  set Ψ := coreEps n 1 η with hΨdef
  have hΨ : 0 < Ψ := coreEps_pos hη
  set L := coreL n 1 η with hLdef
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_coreL n 1 η)
  have hd1 : δ ≤ almostLineDelta n Ψ r := hδs.trans (min_le_left _ _)
  have hd2 : δ ≤ α / n := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : δ ≤ Ψ / (n * r ^ 2) :=
    hδs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd4 : δ ≤ 2 / (L * r) :=
    hδs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- far points
  have hfar : L * r / 2 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδ]
    calc δ ≤ 2 / (L * r) := hd4
      _ = (L * r / 2)⁻¹ := by field_simp
  -- the split frame (k = 1; the diagonal conditions are vacuous)
  have hno : ∀ a b : Fin 1, ¬ a < b := fun a b h => (lt_irrefl a) (Subsingleton.elim a b ▸ h)
  have hF : IsSplitFrame 1 Ψ L r p (fun _ => qp) (fun _ => qm) (fun _ _ => p) (fun _ _ => p) :=
    { far_q := fun _ => ⟨hfar.trans hp, hfar.trans hm⟩
      far_p := fun a b h => absurd h (hno a b)
      excess_q := fun _ y hy => excessFn_le_of_almostLine hn hμ hΨ hr hδ hd1 hRic hp hm hE hy
      excess_p := fun a b h => absurd h (hno a b)
      polar := fun a b h => absurd h (hno a b) }
  -- the harmonic splitting map
  set ε' : ℝ := ((n : ℝ) - 1) * δ * r ^ 2 with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hε'le : ε' ≤ coreEps n 1 η := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < n * r ^ 2)).1 hd3
    rw [hε']; nlinarith [sq_nonneg r]
  have hRic' : RicciGE n M (-(ε' / r ^ 2)) := by
    have : ε' / r ^ 2 = ((n : ℝ) - 1) * δ := by rw [hε']; field_simp
    rwa [this]
  obtain ⟨u, hsm, hharm, hgrad, hSB, -⟩ := exists_splitting_map_of_splitFrame (by omega) hμ
    (k := 1) le_rfl (by omega) hη hr hε'0 hε'le hΨ.le le_rfl le_rfl hRic' hF
  -- shift so that `v(p) = 0`
  set v : Fin 1 → M → ℝ := fun a y => u a y + (-(u a p)) with hvdef
  have hball : eball p (ENNReal.ofReal (qsRad n 1 (CP22 n) 1 θ * 1)) =
      eball p (ENNReal.ofReal (2 * r)) := by rw [mul_one, h2r, hRdef]; rfl
  have hsub : eball p (ENNReal.ofReal (2 * r)) ⊆ eball p (ENNReal.ofReal (4 * r)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hcd : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal (2 * r)), CMDiffAt 2 (u a) y := fun a y hy =>
    ((hsm a).contMDiffAt (isOpen_eball.mem_nhds (hsub hy))).of_le (by norm_num)
  have hgv : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal (2 * r)),
      rgrad (E := 𝔼 n) (v a) y = rgrad (E := 𝔼 n) (u a) y := fun a y hy =>
    rgrad_add_const _ ((hcd a y hy).mdifferentiableAt (by norm_num))
  have hhv : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal (2 * r)),
      rhess (𝔼 n) (v a) y = rhess (𝔼 n) (u a) y := fun a y hy =>
    rhess_add_const_of_contMDiffAt _ (hcd a y hy)
  have hu' : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (v a)
      (eball p (ENNReal.ofReal (qsRad n 1 (CP22 n) 1 θ * 1))) := fun a => by
    rw [hball]; exact ((hsm a).mono hsub).add contMDiffOn_const
  have harm' : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal (qsRad n 1 (CP22 n) 1 θ * 1)),
      rlap (𝔼 n) (v a) y = 0 := fun a y hy => by
    rw [hball] at hy
    rw [rlap_add_const_of_contMDiffAt _ (hcd a y hy)]; exact hharm a y (hsub hy)
  have hgrad' : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal (qsRad n 1 (CP22 n) 1 θ * 1)),
      ‖rgrad (E := 𝔼 n) (v a) y‖ ≤ CP22 n := fun a y hy => by
    rw [hball] at hy; rw [hgv a y hy]; exact hgrad a y hy
  have hq' : ∀ a, v a p = 0 := fun a => by simp [hvdef]
  -- the `L¹` defect
  set lam : ℝ := α / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set c : ℝ := 1 + 1 / r ^ 2 with hc
  have hcα : c = asC n θ := by rw [hc, hrdef, hRdef]; rfl
  have hpt : ∀ y ∈ eball p (ENNReal.ofReal (2 * r)),
      ENNReal.ofReal (splitDefect1 (n := n) v 1 y) ≤
        ENNReal.ofReal lam + ENNReal.ofReal (c / (2 * lam)) *
          ENNReal.ofReal (splitExcess (n := n) u r y) := fun y hy => by
    have hdef : splitDefect1 (n := n) v 1 y =
        |gramField (E := 𝔼 n) u y 0 0 - 1| + √(hsNormSq (rhess (𝔼 n) (u 0) y)) := by
      simp only [splitDefect1, Fin.sum_univ_one, ite_true, one_mul, gramField_apply, hgv 0 y hy,
        hhv 0 y hy]
    have hex : splitExcess (n := n) u r y =
        |gramField (E := 𝔼 n) u y 0 0 - 1| ^ 2 +
          r ^ 2 * √(hsNormSq (rhess (𝔼 n) (u 0) y)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (hsNormSq_nonneg _)]
      simp only [splitExcess, defectSq, Fin.sum_univ_one, ite_true]
    have key := defect_le_of_sq (abs_nonneg (gramField (E := 𝔼 n) u y 0 0 - 1))
      (Real.sqrt_nonneg (hsNormSq (rhess (𝔼 n) (u 0) y))) hr hlam0
    rw [← hc, ← hex, ← hdef] at key
    have hex0 : 0 ≤ splitExcess (n := n) u r y := by rw [hex]; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hlam0.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal key
  have hdef' : ∫⁻ y in eball p (ENNReal.ofReal (qsRad n 1 (CP22 n) 1 θ * 1)),
      ENNReal.ofReal (splitDefect1 (n := n) v 1 y) ∂μ ≤
        ENNReal.ofReal (qsAlpha n 1 (CP22 n) 1 θ) *
          μ (eball p (ENNReal.ofReal (qsRad n 1 (CP22 n) 1 θ * 1))) := by
    rw [hball]
    set B := eball p (ENNReal.ofReal (2 * r))
    calc ∫⁻ y in B, ENNReal.ofReal (splitDefect1 (n := n) v 1 y) ∂μ
        ≤ ∫⁻ y in B, (ENNReal.ofReal lam + ENNReal.ofReal (c / (2 * lam)) *
            ENNReal.ofReal (splitExcess (n := n) u r y)) ∂μ :=
          setLIntegral_mono' isOpen_eball.measurableSet hpt
      _ = ENNReal.ofReal lam * μ B + ENNReal.ofReal (c / (2 * lam)) *
            ∫⁻ y in B, ENNReal.ofReal (splitExcess (n := n) u r y) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal lam * μ B + ENNReal.ofReal (c / (2 * lam)) *
            (ENNReal.ofReal η * μ B) := by gcongr; exact hSB
      _ = ENNReal.ofReal (lam + c / (2 * lam) * η) * μ B := by
          rw [ENNReal.ofReal_add hlam0.le (by positivity), ENNReal.ofReal_mul (by positivity),
            add_mul, mul_assoc]
      _ = ENNReal.ofReal (qsAlpha n 1 (CP22 n) 1 θ) * μ B := by
          congr 2
          have hc0 : 0 < c := by positivity
          rw [hηdef, asEta, ← hcα, hlam, ← hαdef]
          change α / 2 + c / (2 * (α / 2)) * (α ^ 2 / (2 * c)) = α
          field_simp; ring
  -- curvature for QS
  have hRicQS : RicciGE n M (-(qsAlpha n 1 (CP22 n) 1 θ / (1 : ℝ) ^ 2)) := by
    have h := (le_div_iff₀ hn0).1 hd2
    have hle : -(qsAlpha n 1 (CP22 n) 1 θ / (1 : ℝ) ^ 2) ≤ -(((n : ℝ) - 1) * δ) := by
      change -(α / (1 : ℝ) ^ 2) ≤ -(((n : ℝ) - 1) * δ)
      rw [one_pow, div_one]; nlinarith
    exact fun x e w => le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hRic x e w)
  obtain ⟨Y, instY, hprop, hgeo, y, f, hGH, -⟩ := exists_product_approx_of_splitting hn hμ
    (k := 1) (K := CP22 n) (A := 1) (θ := θ) (t := 1) (CP22_pos n) one_pos hθ one_pos hRicQS
    hu' harm' hgrad' hq' hdef'
  refine ⟨Y, instY, hprop, hgeo, y, f, ?_⟩
  simpa only [mul_one] using hGH

end RicciGeometry
