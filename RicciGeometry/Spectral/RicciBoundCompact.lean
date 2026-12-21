module

public import IntermediateCurvature.Analysis.DualFrame
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann
public import RicciGeometry.Spectral.Gromov

/-!
# A compact Riemannian manifold has a lower Ricci bound

For a compact Riemannian `n`-manifold `M` (`1 ≤ n`) there is `κ ≥ 0` with
`RicciGE n M (-((n - 1) κ))`. The proof is local: in the coordinate frame `E_i` at `p` with metric
dual frame `E^i`, `Ric(v, v) = ∑_{j,k} ⟪E^j, v⟫ ⟪E^k, v⟫ Ric(E_j, E_k)`, and the components
`Ric(E_j, E_k) = ∑_i ⟪E^i, R(E_i, E_j) E_k⟫` and the norms `‖E^j‖` are continuous at `p`. Compactness
gives a global constant `C` with `|Ric(v, v)| ≤ C ‖v‖²`. Consequently `λ₀ < λ₁` holds for every closed
connected `M` (no curvature hypothesis, `minMaxEigenvalue_zero_lt_one'`).
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle VectorField FiberBundle IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Local

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

local instance instC1RicciBound : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local instance instC0castRicciBound : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ((0 : ℕ∞) : ℕ∞ω)
    (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The curvature field of three fields that are `C²` at `p` is continuous (`C⁰`) at `p`. -/
lemma contMDiffAt_curvField_zero {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y} {p : M}
    (hX : CMDiffAt 2 (T% X) p) (hY : CMDiffAt 2 (T% Y) p) (hZ : CMDiffAt 2 (T% Z) p) :
    CMDiffAt 0 (T% (curvField M X Y Z)) p := by
  have hA : CMDiffAt 0 (T% (fun y ↦ cov (fun y ↦ cov Z y (Y y)) y (X y))) p :=
    contMDiffAt_leviCivitaConnection (I := 𝓘(ℝ, 𝔼 n)) (k := 0)
      (by simpa using hX.of_le (by norm_num)) (by simpa using IsC2.cov hY hZ)
  have hB : CMDiffAt 0 (T% (fun y ↦ cov (fun y ↦ cov Z y (X y)) y (Y y))) p :=
    contMDiffAt_leviCivitaConnection (I := 𝓘(ℝ, 𝔼 n)) (k := 0)
      (by simpa using hY.of_le (by norm_num)) (by simpa using IsC2.cov hX hZ)
  have hC : CMDiffAt 0 (T% (fun y ↦ cov Z y (mlieBracket 𝓘(ℝ, 𝔼 n) X Y y))) p :=
    contMDiffAt_leviCivitaConnection (I := 𝓘(ℝ, 𝔼 n)) (k := 0)
      (by simpa using IsC2.bracket hX hY) (by simpa using hZ.of_le (by norm_num))
  exact (hA.sub_section hB).sub_section hC

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
lemma cmdiffAt_two_frameF {p y : M} (hy : y ∈ (frameTriv (𝔼 n) p).baseSet)
    (i : Fin (Module.finrank ℝ (𝔼 n))) : CMDiffAt 2 (T% (frameF (𝔼 n) p i)) y :=
  (contMDiffAt_localFrame_of_mem (I := 𝓘(ℝ, 𝔼 n)) ∞ (frameTriv (𝔼 n) p)
    (Module.finBasis ℝ (𝔼 n)) i hy).of_le (by simp)

/-- The frame components of the Ricci tensor are continuous at the base point. -/
lemma continuousAt_ricci_frame (p : M) (j k : Fin (Module.finrank ℝ (𝔼 n))) :
    ContinuousAt (fun y ↦ (curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y)
      (frameF (𝔼 n) p k y)) p := by
  have hev : (fun y ↦ (curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y)
      (frameF (𝔼 n) p k y)) =ᶠ[𝓝 p] fun y ↦ ∑ i, ⟪dualFrame (𝔼 n) p i y,
        curvField M (frameF (𝔼 n) p i) (frameF (𝔼 n) p j) (frameF (𝔼 n) p k) y⟫ := by
    filter_upwards [frameTriv_baseSet_mem_nhds (E := 𝔼 n) p] with y hy
    rw [ricci_eq_sum_dualFrame hy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← riemannCurvature_eq_curvField y (cmdiffAt_two_frameF hy i) (cmdiffAt_two_frameF hy j)
      (cmdiffAt_two_frameF hy k), riemannCurvature_eq_curvTensor]
  refine ContinuousAt.congr ?_ hev.symm
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  exact ((contMDiffAt_dualFrame (k := 0) p i).inner_bundle
    (contMDiffAt_curvField_zero (cmdiffAt_two_frameF (mem_frameTriv_baseSet p) i)
      (cmdiffAt_two_frameF (mem_frameTriv_baseSet p) j)
      (cmdiffAt_two_frameF (mem_frameTriv_baseSet p) k))).continuousAt

lemma continuousAt_norm_dualFrame (p : M) (j : Fin (Module.finrank ℝ (𝔼 n))) :
    ContinuousAt (fun y ↦ ‖dualFrame (𝔼 n) p j y‖) p := by
  have h : ContinuousAt (fun y ↦ ⟪dualFrame (𝔼 n) p j y, dualFrame (𝔼 n) p j y⟫) p :=
    ((contMDiffAt_dualFrame (k := 0) p j).inner_bundle
      (contMDiffAt_dualFrame (k := 0) p j)).continuousAt
  have h2 := h.sqrt
  refine h2.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Bilinear expansion of the Ricci tensor in the coordinate frame. -/
lemma ricci_sum_frame {p y : M} (hy : y ∈ (frameTriv (𝔼 n) p).baseSet)
    (c : Fin (Module.finrank ℝ (𝔼 n)) → ℝ) :
    (curvTensor (E := 𝔼 n) y).ricci (∑ j, c j • frameF (𝔼 n) p j y) (∑ k, c k • frameF (𝔼 n) p k y)
      = ∑ j, ∑ k, c j * c k * (curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y)
        (frameF (𝔼 n) p k y) := by
  rw [ricci_eq_sum_dualFrame hy]
  simp_rw [ricci_eq_sum_dualFrame hy (frameF (𝔼 n) p _ y) (frameF (𝔼 n) p _ y)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Near `p`, `|Ric(v, v)| ≤ C ‖v‖²`. -/
lemma exists_ricci_bound_nhds (p : M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 p,
    ∀ v : TangentSpace 𝓘(ℝ, 𝔼 n) y, |(curvTensor (E := 𝔼 n) y).ricci v v| ≤ C * ‖v‖ ^ 2 := by
  set N := Module.finrank ℝ (𝔼 n)
  set a : Fin N → ℝ := fun j ↦ ‖dualFrame (𝔼 n) p j p‖ + 1 with ha
  set b : Fin N × Fin N → ℝ := fun jk ↦ |(curvTensor (E := 𝔼 n) p).ricci
    (frameF (𝔼 n) p jk.1 p) (frameF (𝔼 n) p jk.2 p)| + 1 with hb
  set A : ℝ := ∑ j, a j with hAdef
  set B : ℝ := ∑ jk, b jk with hBdef
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ by simp only [ha]; positivity
  have hb0 : ∀ jk, 0 ≤ b jk := fun jk ↦ by simp only [hb]; positivity
  have hA : ∀ j, a j ≤ A := fun j ↦ Finset.single_le_sum (fun i _ ↦ ha0 i) (Finset.mem_univ j)
  have hB : ∀ jk, b jk ≤ B := fun jk ↦
    Finset.single_le_sum (fun i _ ↦ hb0 i) (Finset.mem_univ jk)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ ha0 j
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hb0 j
  refine ⟨(N : ℝ) * ((N : ℝ) * (A * A * B)), by positivity, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 p, ∀ j, ‖dualFrame (𝔼 n) p j y‖ < ‖dualFrame (𝔼 n) p j p‖ + 1 :=
    eventually_all.2 fun j ↦
      (continuousAt_norm_dualFrame p j).eventually_lt continuousAt_const (lt_add_one _)
  have h2 : ∀ᶠ y in 𝓝 p, ∀ jk : Fin N × Fin N,
      |(curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p jk.1 y) (frameF (𝔼 n) p jk.2 y)| <
        |(curvTensor (E := 𝔼 n) p).ricci (frameF (𝔼 n) p jk.1 p) (frameF (𝔼 n) p jk.2 p)| + 1 :=
    eventually_all.2 fun jk ↦
      (continuousAt_ricci_frame p jk.1 jk.2).abs.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [h1, h2, frameTriv_baseSet_mem_nhds (E := 𝔼 n) p] with y hy1 hy2 hy
  intro v
  have hv := eq_sum_dualFrame hy v
  have key : (curvTensor (E := 𝔼 n) y).ricci v v = ∑ j, ∑ k, ⟪dualFrame (𝔼 n) p j y, v⟫ *
      ⟪dualFrame (𝔼 n) p k y, v⟫ * (curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y)
        (frameF (𝔼 n) p k y) := by
    rw [← ricci_sum_frame hy (fun j ↦ ⟪dualFrame (𝔼 n) p j y, v⟫), ← hv]
  rw [key]
  have hc : ∀ j, |⟪dualFrame (𝔼 n) p j y, v⟫| ≤ A * ‖v‖ := fun j ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hy1 j).le.trans (hA j)) (norm_nonneg _))
  have hterm : ∀ j k, |⟪dualFrame (𝔼 n) p j y, v⟫ * ⟪dualFrame (𝔼 n) p k y, v⟫ *
      (curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y) (frameF (𝔼 n) p k y)| ≤
      A * A * B * ‖v‖ ^ 2 := by
    intro j k
    have hAv : 0 ≤ A * ‖v‖ := mul_nonneg hA0 (norm_nonneg _)
    rw [abs_mul, abs_mul]
    have hr : |(curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y) (frameF (𝔼 n) p k y)| ≤ B :=
      (hy2 (j, k)).le.trans (hB (j, k))
    calc _ ≤ (A * ‖v‖) * (A * ‖v‖) * B :=
          mul_le_mul (mul_le_mul (hc j) (hc k) (abs_nonneg _) hAv) hr (abs_nonneg _)
            (mul_nonneg hAv hAv)
      _ = A * A * B * ‖v‖ ^ 2 := by ring
  calc _ ≤ ∑ j, |∑ k, ⟪dualFrame (𝔼 n) p j y, v⟫ * ⟪dualFrame (𝔼 n) p k y, v⟫ *
        (curvTensor (E := 𝔼 n) y).ricci (frameF (𝔼 n) p j y) (frameF (𝔼 n) p k y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, ∑ k : Fin N, A * A * B * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ hterm j k)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- On a compact manifold, `|Ric(v, v)| ≤ C ‖v‖²` globally. -/
lemma exists_ricci_bound_of_compact [CompactSpace M] : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) y), |(curvTensor (E := 𝔼 n) y).ricci v v| ≤ C * ‖v‖ ^ 2 := by
  choose C hC0 hCev using fun p : M ↦ exists_ricci_bound_nhds (n := n) (M := M) p
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p : M ↦ {y : M | ∀ v : TangentSpace 𝓘(ℝ, 𝔼 n) y,
      |(curvTensor (E := 𝔼 n) y).ricci v v| ≤ C p * ‖v‖ ^ 2}) fun p _ ↦ hCev p
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x _ ↦ hC0 x, fun y v ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact (hyx v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hC0 i) hx) (by positivity))

/-- **A compact Riemannian manifold has a lower Ricci bound**: for `1 ≤ n` there is `κ ≥ 0` with
`Ric ≥ −(n − 1) κ g`. -/
theorem exists_ricciGE_of_compact [CompactSpace M] (hn : 1 ≤ n) :
    ∃ κ : ℝ, 0 ≤ κ ∧ RicciGE n M (-(((n : ℝ) - 1) * κ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_ricci_bound_of_compact (n := n) (M := M)
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    refine ⟨0, le_rfl, ?_⟩
    intro x e v
    have hv : v = (⟪e 0, v⟫) • e 0 := by
      have := e.sum_repr' v
      simpa [Fin.sum_univ_one] using this.symm
    generalize ⟪e 0, v⟫ = c at hv
    subst hv
    have h0 : (curvTensor (E := 𝔼 1) x) (c • e 0) (e 0) (e 0) = 0 := by
      have := (curvTensor (E := 𝔼 1) x).self_eq_zero (e 0) (e 0)
      show ((curvTensor (E := 𝔼 1) x).toFun (c • e 0)) (e 0) (e 0) = 0
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      have h' : ((curvTensor (E := 𝔼 1) x).toFun (e 0)) (e 0) (e 0) = 0 := this
      rw [h', smul_zero]
    simp only [Fin.sum_univ_one]
    rw [riemannCurvature_eq_curvTensor, h0]
    simp
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    refine ⟨C / ((n : ℝ) - 1), div_nonneg hC0 hn1.le, ?_⟩
    intro x e v
    rw [sum_inner_riemannCurvature_eq_ricci x e v]
    have : ((n : ℝ) - 1) * (C / ((n : ℝ) - 1)) = C := by field_simp
    rw [this]
    have := abs_le.1 (hC x v)
    linarith [this.1]

end Local

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **`λ₀ < λ₁`** for every closed connected Riemannian `n`-manifold, `n ≥ 1`: the lower Ricci bound
hypothesis of `minMaxEigenvalue_zero_lt_one` is automatic on a compact manifold. -/
theorem minMaxEigenvalue_zero_lt_one' [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    (hn : 1 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) :
    minMaxEigenvalue n M μ 0 < minMaxEigenvalue n M μ 1 := by
  obtain ⟨κ, hκ, hRic⟩ := exists_ricciGE_of_compact (n := n) (M := M) hn
  exact minMaxEigenvalue_zero_lt_one hn hμ hκ hRic

end Main

end RicciGeometry
