module

public import IntermediateCurvature.Geometry.CutLocus3
public import IntermediateCurvature.Geometry.PolarVolume
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann

/-!
# Bishop–Gromov, part 1: comparison of the polar density along every ray

Setting: `M` modelled on `𝓘(ℝ, 𝔼 n)`, `n = m + 1`, `m > 0`, complete, distance = Riemannian
distance, `Ric ≥ m κ` (`RicciGE n M (m * κ)`). For orthonormal coordinates `L` on `T_pM`
and a unit `θ ∈ S^{n-1}`, with `c = truncCutTime p (L θ) R = min (c(Lθ), R)`:

**`polarDensity_comparison`**: on `(0, c)`, `sn_κ > 0`, `t ↦ polarDensity p L θ t / sn_κ(t)^m` is
nonincreasing, and `polarDensity p L θ t ≤ sn_κ(t)^m`.

This combines `jacobiDensity_comparison`, the link `polarDensity_eq_jacobiDensity` and
Jacobi's theorem `det_jacobiGram_pos` (no conjugate points before the cut time), which discharges
the hypothesis `hdet` of `jacobiDensity_comparison`. It is exactly the hypothesis `hJg` (and `hJ0`, `hsn`) of
`antitoneOn_polar_ratio_volModel` with `J = polarDensity p L`, `c = truncCutTime p (L ·) R`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

omit [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- An orthonormal basis of `(T_xM, g_x)` indexed by `Fin (m + 1)`. -/
lemma exists_orthonormalBasis_tangent (x : M) :
    Nonempty (OrthonormalBasis (Fin (m + 1)) ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)) := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) = m + 1 :=
    finrank_euclideanSpace_fin
  exact ⟨(stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)).reindex (finCongr hdim)⟩

omit [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- A `g_p`-orthonormal frame `(u, w₁, …, w_m)` starting with a given unit vector `u`. -/
lemma exists_orthonormal_frame (p : M) {u : 𝔼 (m + 1)}
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u = 1) :
    ∃ w : Fin m → 𝔼 (m + 1),
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) = if i = j then 1 else 0) ∧
      ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u (w i) = 0 := by
  obtain ⟨e⟩ := exists_orthonormalBasis_tangent (m := m) p
  obtain ⟨f, hf⟩ := exists_orthonormalBasis_first (F := TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p)
    (Nat.succ_pos m) e hu
  have hf0 : f 0 = u := hf
  refine ⟨fun i ↦ f i.succ, fun i j ↦ ?_, fun i ↦ ?_⟩
  · have := orthonormal_iff_ite.mp f.orthonormal i.succ j.succ
    simpa [Fin.succ_inj] using this
  · have := orthonormal_iff_ite.mp f.orthonormal 0 i.succ
    rw [hf0] at this
    simpa [(Fin.succ_ne_zero i).symm] using this

/-- **BG5 input, per ray**: polar density comparison along every ray up to the (truncated) cut
time, under `Ric ≥ m κ`. -/
theorem polarDensity_comparison [CompleteSpace M] (hm : 0 < m) {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) (R : ℝ) :
    (∀ t ∈ Ioo 0 (truncCutTime p (L θ) R), 0 < sn κ t) ∧
      AntitoneOn (fun t ↦ polarDensity p L θ t / sn κ t ^ m)
        (Ioo 0 (truncCutTime p (L θ) R)) ∧
      ∀ t ∈ Ioo 0 (truncCutTime p (L θ) R), polarDensity p L θ t ≤ sn κ t ^ m := by
  set c := truncCutTime p (L θ) R with hc
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have hu' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (L θ) = 1 := by
    rw [hL θ θ, real_inner_self_eq_norm_sq, hθ, one_pow]
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hu
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hdom : ∀ t ∈ Ioo 0 c, t ∈ geodesicDomain p (L θ) := fun t _ ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  have hdet : ∀ t ∈ Ioo 0 c, 0 < (jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t).det := by
    intro t ht
    have h1 := ((lt_truncCutTime_iff (p := p) (θ := L θ) (R := R) ht.1).mp ht.2).1
    obtain ⟨s, hs, hsv⟩ := (smul_mem_segInt_iff (E := 𝔼 (m + 1)) (p := p) ht.1).mpr h1
    rw [smul_smul] at hsv
    exact det_jacobiGram_pos hdim hu hw hwθ hsv ⟨ht.1, lt_mul_left ht.1 hs⟩
  have hRic' : ∀ t ∈ Ioo 0 c, (m : ℝ) * κ ≤
      (curvTensor (expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)))).ricci
        (radialVel (E := 𝔼 (m + 1)) p (L θ) t) (radialVel (E := 𝔼 (m + 1)) p (L θ) t) := by
    intro t ht
    set x := expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)) with hx
    obtain ⟨e⟩ := exists_orthonormalBasis_tangent (m := m) x
    have h1 := hRic x e (radialVel (E := 𝔼 (m + 1)) p (L θ) t)
    have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ (radialVel (E := 𝔼 (m + 1)) p (L θ) t) =
        1 := (norm_dExp_smul_self (hdom t ht)).trans hu
    rw [h2, one_pow, mul_one, sum_inner_riemannCurvature_eq_ricci] at h1
    exact_mod_cast h1
  obtain ⟨hsn, hanti, hle⟩ := jacobiDensity_comparison (E := 𝔼 (m + 1)) hm hdim hu' hw hwθ hdom
    hdet hRic'
  have heq : ∀ t ∈ Ioo 0 c, polarDensity p L θ t = jacobiDensity (E := 𝔼 (m + 1)) p (L θ) w t :=
    fun t ht ↦ polarDensity_eq_jacobiDensity hL rfl hθ hw hwθ ht.1
  refine ⟨hsn, fun a ha b hb hab ↦ ?_, fun t ht ↦ (heq t ht).trans_le (hle t ht)⟩
  simp only
  rw [heq a ha, heq b hb]
  exact hanti ha hb hab

end IntermediateCurvature
