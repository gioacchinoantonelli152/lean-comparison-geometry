module

public import RicciGeometry.Splitting.CGFamily

/-!
# Level set of a splitting family in normal coordinates (auxiliary)

For smooth functions with `Hess u_i = 0` on a complete
Riemannian manifold:

* `cgAffine_expMap`: `u (exp_y v) = u y + ⟪∇u(y), v⟫` (`u` is affine along geodesics);
* `cgLevelTan u y`: the orthogonal complement `S_y` of `span ∇u_i(y)` in `T_y M`;
  `cgLevelTan_finrank`: `finrank S_y = n - d` for a splitting family;
* `cgLevel_expMap_mem_iff`, `cgLevel_inter_target`: for `y` in the level set `N` and a normal ball `e` at `y`,
  `N ∩ e.target = e '' (S_y ∩ e.source)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Affine

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- **Affine behaviour along geodesics**: if `Hess w = 0` on `M` (complete) then
`w (exp_p v) = w p + ⟪∇w(p), v⟫`. -/
theorem cgAffine_expMap {w : M → ℝ} (hw : CMDiff ∞ w) (hH : ∀ x, rhess (𝔼 n) w x = 0) (p : M)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) p) :
    w (expMap (E := 𝔼 n) p v) = w p + ⟪rgrad (E := 𝔼 n) w p, v⟫ := by
  have hmd : ∀ y, MDiffAt w y := fun y ↦ (hw y).mdifferentiableAt (by simp)
  set h : ℝ → ℝ := fun s ↦ w (expMap (E := 𝔼 n) p (s • v : 𝔼 n)) with hh
  set h' : ℝ → ℝ := fun s ↦ mvfderiv 𝓘(ℝ, 𝔼 n) w (expMap (E := 𝔼 n) p (s • v : 𝔼 n))
    (dExp (E := 𝔼 n) p (s • v) v) with hh'
  have hd : ∀ s, HasDerivAt h (h' s) s := fun s ↦ hasDerivAt_comp_expMap_smul (hmd _)
  have hd2 : ∀ s, HasDerivAt h' 0 s := fun s ↦ by
    have := hasDerivAt_mvfderiv_expMap_smul (E := 𝔼 n) (w := w) (U := univ) isOpen_univ
      hw.contMDiffOn (p := p) (θ := v) (t := s) (mem_univ _)
    rwa [hH, zero_apply, inner_zero_left] at this
  have hc := fun s ↦ is_const_of_deriv_eq_zero (fun s ↦ (hd2 s).differentiableAt)
    (fun s ↦ (hd2 s).deriv) s 0
  have hh0 : h' 0 = ⟪rgrad (E := 𝔼 n) w p, v⟫ := by
    rw [inner_rgrad]
    have key : ∀ (y : M) (hy : y = p) (a : TangentSpace 𝓘(ℝ, 𝔼 n) y) (ha : a = v),
        mvfderiv 𝓘(ℝ, 𝔼 n) w y a = mvfderiv 𝓘(ℝ, 𝔼 n) w p v := by
      rintro y rfl a rfl; rfl
    refine key _ (expMap_zero_smul p _) _ ?_
    rw [zero_smul]
    exact congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L v) (mfderiv_expMap_zero (E := 𝔼 n) p)
  have hd3 : ∀ s : ℝ, HasDerivAt (fun s ↦ h s - s * h' 0) 0 s := fun s ↦ by
    have := (hd s).sub ((hasDerivAt_id s).mul_const (h' 0))
    refine this.congr_deriv ?_
    rw [hc s]; simp
  have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hd3 s).differentiableAt)
    (fun s ↦ (hd3 s).deriv) 1 0
  have e0 : h 0 = w p := by
    simp only [hh, zero_smul]; rw [expMap_zero]
  have e1 : h 1 = w (expMap (E := 𝔼 n) p v) := by simp [hh]
  simp only [one_mul, zero_mul, sub_zero] at h1
  have h2 : h 1 = h 0 + h' 0 := by linarith
  rw [← e1, h2, e0, hh0]

end Affine

/-- The tangent subspace `S_y = (span ∇u_i(y))^⊥ ⊆ T_y M`. -/
def cgLevelTan {d : ℕ} (u : Fin d → M → ℝ) (y : M) : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) :=
  (Submodule.span ℝ (range fun i ↦ rgrad (E := 𝔼 n) (u i) y))ᗮ

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem mem_cgLevelTan {d : ℕ} {u : Fin d → M → ℝ} {y : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) y} :
    v ∈ cgLevelTan (n := n) u y ↔ ∀ i, ⟪rgrad (E := 𝔼 n) (u i) y, v⟫ = 0 := by
  unfold cgLevelTan
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h i; exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ ?_)
      (fun c a _ ha ↦ ?_) hw
    · obtain ⟨i, rfl⟩ := hx; exact h i
    · rw [inner_add_left, ha, hb, add_zero]
    · rw [inner_smul_left, ha, mul_zero]

section Level

/-- For a splitting family, `finrank S_y = n - d`. -/
theorem cgLevelTan_finrank {d : ℕ} {u : Fin d → M → ℝ}
    (hu : IsSplittingFamily (n := n) u) (y : M) :
    Module.finrank ℝ (cgLevelTan (n := n) u y) = n - d := by
  have hon : Orthonormal ℝ (fun i : Fin d ↦ rgrad (E := 𝔼 n) (u i) y) := by
    rw [orthonormal_iff_ite]
    exact fun i j ↦ hu.2.2 i j y
  have h1 : Module.finrank ℝ (Submodule.span ℝ (range fun i : Fin d ↦ rgrad (E := 𝔼 n) (u i) y))
      = d := by
    rw [finrank_span_eq_card hon.linearIndependent]; simp
  have h2 := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ (range fun i : Fin d ↦ rgrad (E := 𝔼 n) (u i) y))
  have h3 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) = n := finrank_euclideanSpace_fin
  unfold cgLevelTan
  omega

end Level

section Chart

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
  {d : ℕ} {u : Fin d → M → ℝ} (hu : ∀ i, CMDiff ∞ (u i)) (hH : ∀ i x, rhess (𝔼 n) (u i) x = 0)

include hu hH in
/-- From a point `y` of the level set, `exp_y v` stays in the level set iff `v ∈ S_y`. -/
theorem cgLevel_expMap_mem_iff {y : M} (hy : ∀ i, u i y = 0) (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) :
    (∀ i, u i (expMap (E := 𝔼 n) y v) = 0) ↔ v ∈ cgLevelTan (n := n) u y := by
  rw [mem_cgLevelTan]
  refine forall_congr' fun i ↦ ?_
  rw [cgAffine_expMap (hu i) (hH i) y v, hy i, zero_add]

include hu hH in
/-- **Level set in normal coordinates**: for `y` in the level set `N = {u_i = 0 ∀ i}` and a normal
ball `e` at `y` of the Riemannian ball of radius `r`: `N ∩ e.target = e '' (S_y ∩ e.source)`. -/
theorem cgLevel_inter_target {y : M} (hy : ∀ i, u i y = 0) {r : ℝ} {e : OpenPartialHomeomorph (𝔼 n) M}
    (he : IsNormalBall (𝔼 n) y r e) :
    {x : M | ∀ i, u i x = 0} ∩ e.target =
      e '' ({v : 𝔼 n | (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan (n := n) u y} ∩ e.source) := by
  have hmem : ∀ v ∈ e.source, (∀ i, u i (e v) = 0) ↔ (v : TangentSpace 𝓘(ℝ, 𝔼 n) y) ∈ cgLevelTan u y :=
    fun v hv ↦ by rw [he.eq_expMap v hv]; exact cgLevel_expMap_mem_iff hu hH hy v
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    obtain ⟨v, hv, rfl⟩ : x ∈ e '' e.source := by rwa [e.image_source_eq_target]
    exact ⟨v, ⟨(hmem v hv).1 hx, hv⟩, rfl⟩
  · rintro ⟨v, ⟨hvS, hv⟩, rfl⟩
    exact ⟨(hmem v hv).2 hvS, e.map_source hv⟩

end Chart

end RicciGeometry
