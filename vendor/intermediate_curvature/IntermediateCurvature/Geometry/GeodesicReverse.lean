module

public import IntermediateCurvature.Geometry.BishopGromov

/-!
# Reversed geodesics and nondegeneracy of `exp` inside the segment domain

Complete `M`, general finite-dimensional model `E`.

* `geodesic_reverse`: `γ_{Φ_{t₀} ξ reversed}(τ) = γ_ξ(t₀ - τ)`, where `Φ` is the geodesic flow and
  the reversal negates the velocity;
* `curveVel_geodesic_eq_dExp`: the velocity of `t ↦ γ_{p,v}(t)` is `D exp_p(t v)[v]`;
* `tnorm_geodesicFlow`: conservation of speed, `‖(Φ_t (p, v)).2‖ = ‖v‖`;
* **`injective_dExp_of_segDom`**: if `T θ ∈ segDom p` (`θ` unit) and `0 < t < T`, then
  `D exp_p(t θ)` is injective (from `det_jacobiGram_pos`, Jacobi's theorem).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

lemma mem_geodesicDomain_univ (p : M) (v : E) (t : ℝ) : t ∈ geodesicDomain p v := by
  rw [geodesicDomain_eq_univ]; trivial

/-- **Reversal of geodesics.** -/
theorem geodesic_reverse (ξ : TangentBundle 𝓘(ℝ, E) M) (t₀ τ : ℝ) :
    geodesic (geodesicFlow ξ t₀).1 (-(geodesicFlow ξ t₀).2) τ = geodesic ξ.1 ξ.2 (t₀ - τ) := by
  have hg : IsGeodesicOn E (fun τ ↦ geodesic ξ.1 ξ.2 (t₀ + -1 * τ)) univ := by
    have h := (isGeodesicOn_geodesic ξ.1 ξ.2).comp_affine t₀ (-1)
    have hu : geodesicDomain ξ.1 ξ.2 = univ := geodesicDomain_eq_univ (E := E) ξ.1 ξ.2
    rwa [hu, preimage_univ] at h
  have h : IsGeodesicFrom (geodesicFlow ξ t₀).1 (-(geodesicFlow ξ t₀).2) univ
      (fun τ ↦ geodesic ξ.1 ξ.2 (t₀ + -1 * τ)) :=
    { isOpen := isOpen_univ
      isPreconnected := isPreconnected_univ
      zero_mem := trivial
      isGeodesicOn := hg
      apply_zero := by simp [geodesicFlow]
      hasMFDerivAt := hasMFDerivAt_comp_affine
        ((isGeodesicOn_geodesic ξ.1 ξ.2).hasMFDerivAt
          (mem_geodesicDomain_univ (E := E) ξ.1 ξ.2 t₀))
        (by ring) (by simp only [geodesicFlow]; exact neg_one_smul ℝ _) }
  have := h.geodesic_eq (mem_univ τ)
  rw [this]
  congr 1
  ring

/-- The velocity of the maximal geodesic is the differential of `exp` on the radial vector. -/
theorem curveVel_geodesic_eq_dExp (p : M) (v : E) (t : ℝ) :
    (curveVel E (geodesic p v) t : E) = (dExp p (t • v) v : E) := by
  have h1 := (isGeodesicOn_geodesic p v).hasMFDerivAt (mem_geodesicDomain_univ p v t)
  have heq : (fun s : ℝ ↦ expMap (E := E) p (s • v : E)) =ᶠ[𝓝 t] geodesic p v :=
    Eventually.of_forall fun s ↦ expMap_smul (mem_geodesicDomain_univ p v s)
  have h2 := (hasMFDerivAt_expMap_smul (mem_geodesicDomain_univ p v t)).congr_of_eventuallyEq
    heq.symm
  have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (1 : ℝ)
  have hA : (curveVel E (geodesic p v) t : E) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (curveVel E (geodesic p v) t)) 1 := by simp
  have hB : (tangentSpaceCast 𝓘(ℝ, E) (expMap (E := E) p (t • v : E)) (geodesic p v t))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dExp p (t • v) v : E)) 1) =
      (dExp p (t • v) v : E) := by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]
    rfl
  exact hA.trans (h3.trans hB)

/-- **Conservation of speed** along the geodesic flow. -/
theorem tnorm_geodesicFlow (p : M) (v : E) (t : ℝ) :
    @norm (TangentSpace 𝓘(ℝ, E) (geodesicFlow ⟨p, v⟩ t).1) _ (geodesicFlow ⟨p, v⟩ t).2 =
      @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  have hx : (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) t).1 =
      expMap (E := E) p (t • v : E) := (expMap_smul (mem_geodesicDomain_univ p v t)).symm
  have h2 : ((geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) t).2 : E) = dExp p (t • v) v :=
    curveVel_geodesic_eq_dExp p v t
  have key : ∀ (y : M) (hy : y = expMap (E := E) p (t • v : E)) (u : E)
      (hu : u = (dExp p (t • v) v : E)),
      @norm (TangentSpace 𝓘(ℝ, E) y) _ u = @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
    rintro y rfl u rfl
    exact norm_dExp_smul_self (mem_geodesicDomain_univ p v t)
  exact key _ hx _ h2

omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- A `g_p`-orthonormal frame `(θ, w₁, …, w_m)` starting with a unit vector `θ`
(`dim E = m + 1`). -/
lemma exists_orthonormal_frame' {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) (p : M) {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) :
    ∃ f : OrthonormalBasis (Fin (m + 1)) ℝ (TangentSpace 𝓘(ℝ, E) p), f 0 = θ := by
  have hdim' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) p) = m + 1 := hdim
  obtain ⟨f, hf⟩ := exists_orthonormalBasis_first (F := TangentSpace 𝓘(ℝ, E) p)
    (Nat.succ_pos m) ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) p)).reindex (finCongr hdim'))
    hθ
  exact ⟨f, hf⟩

/-- **Nondegeneracy of `exp_p` before the cut time**: if `T θ ∈ segDom p` (`θ` unit) and
`0 < t < T`, then `D exp_p(t θ)` is injective. -/
theorem injective_dExp_of_segDom {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {p : M} {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : Injective (dExp p (t • θ : E)) := by
  obtain ⟨f, hf⟩ := exists_orthonormal_frame' hdim p hθ
  set w : Fin m → E := fun i ↦ f i.succ with hwdef
  have hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.mp f.orthonormal i.succ j.succ
    simpa [Fin.succ_inj] using this
  have hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0 := by
    intro i
    have := orthonormal_iff_ite.mp f.orthonormal 0 i.succ
    rw [hf] at this
    simpa [(Fin.succ_ne_zero i).symm] using this
  have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1 := by
    have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ θ
    rw [hθ, one_pow] at h1
    exact h1
  have hdet := det_jacobiGram_pos hdim hθ hw hwθ hT ht
  rw [jacobiGram_eq_smul, det_smul] at hdet
  have hunit : 0 < (jacobiGramUnit (E := E) p θ w t).det := by
    have htm : 0 < (t ^ 2) ^ Fintype.card (Fin m) := pow_pos (pow_pos ht.1 2) _
    exact (pos_iff_pos_of_mul_pos hdet).mp htm
  have hgram := det_gram_dExp_frame (w := w) hθ' hwθ (mem_geodesicDomain_univ p θ t) ht.1.ne'
  have hframe : (Fin.cons θ w : Fin (m + 1) → E) = ⇑f := by
    rw [← hf]
    exact Fin.cons_self_tail (⇑f)
  have hli : LinearIndependent ℝ (fun k ↦ (dExp p (t • θ : E) (f k) :
      TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)))) := by
    have h := linearIndependent_of_det_gram_ne_zero (hgram.trans_ne hunit.ne')
    rw [hframe] at h
    exact h
  refine (injective_iff_map_eq_zero (dExp p (t • θ : E))).mpr fun v hv ↦ ?_
  have hsum := f.sum_repr v
  have h0 : ∑ k, f.repr v k • (dExp p (t • θ : E) (f k) :
      TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) = 0 := by
    rw [← hv]
    conv_rhs => rw [← hsum]
    erw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (map_smul _ _ _).symm
  have hc := Fintype.linearIndependent_iff.mp hli _ h0
  rw [← hsum]
  simp only [hc, zero_smul, Finset.sum_const_zero]
  rfl

end IntermediateCurvature
