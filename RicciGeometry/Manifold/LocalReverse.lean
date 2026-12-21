module

public import IntermediateCurvature.Geometry.GeodesicReverse
public import IntermediateCurvature.Analysis.LaplacianComparison
public import RicciGeometry.Manifold.LocalJacobiB

/-!
# Local reversal of geodesics and nondegeneracy of `exp` before the cut time

For Theorems 10.4, 11.1-11.3, this file
localizes `IntermediateCurvature/Geometry/GeodesicReverse.lean` and `reverse_facts`
(`IntermediateCurvature/Analysis/LaplacianComparison.lean:39`): `[CompleteSpace M]` is replaced
by explicit domain hypotheses (`t ∈ geodesicDomain p v`).

* `geodesic_reverse_of_dom`, `mem_geodesicDomain_reverse_iff`: reversal of a maximal geodesic;
* `curveVel_geodesic_eq_dExp_of_dom`, `tnorm_geodesicFlow_of_dom`: velocity and speed;
* `injective_dExp_of_segDom_of_dom`: `D exp_p(tθ)` is injective for `0 < t < T`;
* `reverse_facts_of_dom`: the reversed point `q = γ(t₀)`, `θ = -γ'(t₀)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Reversal of geodesics** (`_of_dom`). Localizes IC `geodesic_reverse`
(`IntermediateCurvature/Geometry/GeodesicReverse.lean:41`): the flow time `t₀` and the evaluation
time `t₀ - τ` are assumed to lie in the domain of the maximal geodesic of `ξ`. -/
theorem geodesic_reverse_of_dom (ξ : TangentBundle 𝓘(ℝ, E) M) {t₀ τ : ℝ}
    (ht₀ : t₀ ∈ geodesicDomain ξ.1 ξ.2) (hτ : t₀ - τ ∈ geodesicDomain ξ.1 ξ.2) :
    geodesic (geodesicFlow ξ t₀).1 (-(geodesicFlow ξ t₀).2) τ = geodesic ξ.1 ξ.2 (t₀ - τ) := by
  have h : IsGeodesicFrom (geodesicFlow ξ t₀).1 (-(geodesicFlow ξ t₀).2)
      ((fun τ ↦ t₀ + -1 * τ) ⁻¹' geodesicDomain ξ.1 ξ.2)
      (fun τ ↦ geodesic ξ.1 ξ.2 (t₀ + -1 * τ)) :=
    { isOpen := isOpen_preimage_affine (isOpen_geodesicDomain _ _) t₀ (-1)
      isPreconnected := isPreconnected_preimage_affine
        (isGeodesicFrom_geodesic ξ.1 ξ.2).isPreconnected t₀ (-1)
      zero_mem := by simpa using ht₀
      isGeodesicOn := (isGeodesicOn_geodesic ξ.1 ξ.2).comp_affine t₀ (-1)
      apply_zero := by simp [geodesicFlow]
      hasMFDerivAt := hasMFDerivAt_comp_affine
        ((isGeodesicOn_geodesic ξ.1 ξ.2).hasMFDerivAt ht₀)
        (by ring) (by simp only [geodesicFlow]; exact neg_one_smul ℝ _) }
  have hmem : τ ∈ (fun τ ↦ t₀ + -1 * τ) ⁻¹' geodesicDomain ξ.1 ξ.2 := by
    show t₀ + -1 * τ ∈ geodesicDomain ξ.1 ξ.2
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact hτ
  rw [h.geodesic_eq hmem]
  congr 1
  ring

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Domain of the reversed geodesic**: `τ` lies in the domain of the geodesic with initial data
`(γ(t₀), -γ'(t₀))` iff `t₀ - τ` lies in the domain of `γ`. (No IC counterpart; uses the
completeness-free `mem_geodesicDomain_smul_iff` and `mem_geodesicDomain_geodesicFlow_iff`.) -/
theorem mem_geodesicDomain_reverse_iff (ξ : TangentBundle 𝓘(ℝ, E) M) {t₀ : ℝ}
    (ht₀ : t₀ ∈ geodesicDomain ξ.1 ξ.2) (τ : ℝ) :
    τ ∈ geodesicDomain (geodesicFlow ξ t₀).1 (-(geodesicFlow ξ t₀).2) ↔
      t₀ - τ ∈ geodesicDomain ξ.1 ξ.2 := by
  have h1 := mem_geodesicDomain_smul_iff (p := (geodesicFlow ξ t₀).1)
    (v := (geodesicFlow ξ t₀).2) (-1) τ
  have h2 := mem_geodesicDomain_geodesicFlow_iff (q := ξ) (τ := -1 * τ) ht₀
  have hneg : ((-1 : ℝ) • (geodesicFlow ξ t₀).2 : E) = -(geodesicFlow ξ t₀).2 :=
    neg_one_smul ℝ _
  rw [hneg] at h1
  rw [h1, h2, neg_one_mul, ← sub_eq_add_neg]

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- The velocity of the maximal geodesic is the differential of `exp` on the radial vector
(`_of_dom`). Localizes IC `curveVel_geodesic_eq_dExp`
(`IntermediateCurvature/Geometry/GeodesicReverse.lean:61`): `t ∈ geodesicDomain p v`. -/
theorem curveVel_geodesic_eq_dExp_of_dom {p : M} {v : E} {t : ℝ}
    (ht : t ∈ geodesicDomain p v) :
    (curveVel E (geodesic p v) t : E) = (dExp p (t • v) v : E) := by
  have h1 := (isGeodesicOn_geodesic p v).hasMFDerivAt ht
  have heq : (fun s : ℝ ↦ expMap (E := E) p (s • v : E)) =ᶠ[𝓝 t] geodesic p v := by
    filter_upwards [(isOpen_geodesicDomain p v).mem_nhds ht] with s hs
    exact expMap_smul hs
  have h2 := (hasMFDerivAt_expMap_smul ht).congr_of_eventuallyEq heq.symm
  have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (1 : ℝ)
  have hA : (curveVel E (geodesic p v) t : E) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (curveVel E (geodesic p v) t)) 1 := by simp
  have hB : (tangentSpaceCast 𝓘(ℝ, E) (expMap (E := E) p (t • v : E)) (geodesic p v t))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dExp p (t • v) v : E)) 1) =
      (dExp p (t • v) v : E) := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    rfl
  exact hA.trans (h3.trans hB)

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Conservation of speed** along the geodesic flow (`_of_dom`). Localizes IC
`tnorm_geodesicFlow` (`IntermediateCurvature/Geometry/GeodesicReverse.lean:79`):
`t ∈ geodesicDomain p v`. -/
theorem tnorm_geodesicFlow_of_dom {p : M} {v : E} {t : ℝ} (ht : t ∈ geodesicDomain p v) :
    @norm (TangentSpace 𝓘(ℝ, E) (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) t).1) _
        (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) t).2 =
      @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  have hx : (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) t).1 =
      expMap (E := E) p (t • v : E) := (expMap_smul ht).symm
  have h2 : ((geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) t).2 : E) = dExp p (t • v) v :=
    curveVel_geodesic_eq_dExp_of_dom ht
  have key : ∀ (y : M) (hy : y = expMap (E := E) p (t • v : E)) (u : E)
      (hu : u = (dExp p (t • v) v : E)),
      @norm (TangentSpace 𝓘(ℝ, E) y) _ u = @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
    rintro y rfl u rfl
    exact norm_dExp_smul_self ht
  exact key _ hx _ h2

/-- **Nondegeneracy of `exp_p` before the cut time** (`_of_dom`). Localizes IC
`injective_dExp_of_segDom` (`IntermediateCurvature/Geometry/GeodesicReverse.lean:118`):
`[CompleteSpace M]` is replaced by `T ∈ geodesicDomain p θ`. If `T θ ∈ segDom p` (`θ` unit) and
`0 < t < T`, then `D exp_p(t θ)` is injective. -/
theorem injective_dExp_of_segDom_of_dom {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {p : M}
    {θ : E} (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ}
    (hT : (T • θ : E) ∈ segDom E p) (hdomT : T ∈ geodesicDomain p θ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : Injective (dExp p (t • θ : E)) := by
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
  have hdomt : t ∈ geodesicDomain p θ :=
    (ordConnected_geodesicDomain p θ).out (zero_mem_geodesicDomain p θ) hdomT
      ⟨ht.1.le, ht.2.le⟩
  have hdet := det_jacobiGram_pos_of_dom hdim hθ hw hwθ hT hdomT ht
  rw [jacobiGram_eq_smul, det_smul] at hdet
  have hunit : 0 < (jacobiGramUnit (E := E) p θ w t).det := by
    have htm : 0 < (t ^ 2) ^ Fintype.card (Fin m) := pow_pos (pow_pos ht.1 2) _
    exact (pos_iff_pos_of_mul_pos hdet).mp htm
  have hgram := det_gram_dExp_frame (w := w) hθ' hwθ hdomt ht.1.ne'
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

/-- **The reversed minimizing segment** (`_of_dom`). Localizes IC `reverse_facts`
(`IntermediateCurvature/Analysis/LaplacianComparison.lean:39`): `[CompleteSpace M]` is replaced
by `s ∈ geodesicDomain x ν`. The reversed point `q = γ(t₀)`, `θ = -γ'(t₀)` of a minimizing unit
segment `γ` from `x`: `θ` is unit, `exp_q(t₀ θ) = x`, `t₀ θ ∈ segDom q` and
`d(q, γ(s)) = s - t₀`. -/
theorem reverse_facts_of_dom {x : M} {ν : E}
    (hν : @norm (TangentSpace 𝓘(ℝ, E) x) _ ν = 1) {s t₀ : ℝ}
    (hs : (s • ν : E) ∈ segDom E x) (hdoms : s ∈ geodesicDomain x ν) (ht₀ : t₀ ∈ Ioo 0 s) :
    @norm (TangentSpace 𝓘(ℝ, E) (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1) _
        (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) = 1 ∧
      expMap (E := E) (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1
        (t₀ • (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) : E) = x ∧
      (t₀ • (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) : E) ∈
        segDom E (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1 ∧
      edist (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1
        (expMap (E := E) x (s • ν : E)) = ENNReal.ofReal (s - t₀) := by
  set q : M := (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1 with hq
  set θ : E := -(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2 with hθdef
  have hdomt₀ : t₀ ∈ geodesicDomain x ν :=
    (ordConnected_geodesicDomain x ν).out (zero_mem_geodesicDomain x ν) hdoms
      ⟨ht₀.1.le, ht₀.2.le⟩
  have hrev : geodesic q θ t₀ = geodesic x ν (t₀ - t₀) :=
    geodesic_reverse_of_dom (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) hdomt₀
      (by rw [sub_self]; exact zero_mem_geodesicDomain x ν)
  have hdomq : t₀ ∈ geodesicDomain q θ :=
    (mem_geodesicDomain_reverse_iff (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) hdomt₀ t₀).mpr
      (by rw [sub_self]; exact zero_mem_geodesicDomain x ν)
  have hθ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 := by
    have h1 := tnorm_geodesicFlow_of_dom (p := x) (v := ν) hdomt₀
    have h2 : @norm (TangentSpace 𝓘(ℝ, E) q) _
        (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) =
        @norm (TangentSpace 𝓘(ℝ, E) q) _
          (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2 := norm_neg _
    exact h2.trans (h1.trans hν)
  have hxq : expMap (E := E) q (t₀ • θ : E) = x := by
    exact (expMap_smul hdomq).trans (hrev.trans
      ((congrArg (geodesic x ν) (sub_self t₀)).trans (geodesic_zero x ν)))
  have hqexp : q = expMap (E := E) x (t₀ • ν : E) := (expMap_smul hdomt₀).symm
  have hd := edist_expMap_smul_of_mem_segDom_of_dom hν hs hdoms (a := t₀) (b := s)
    ⟨ht₀.1.le, ht₀.2.le⟩ ⟨(ht₀.1.trans ht₀.2).le, le_rfl⟩
  refine ⟨hθ, hxq, ?_, ?_⟩
  · show edist q (expMap (E := E) q (t₀ • θ : E)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) q) _ (t₀ • θ : E))
    rw [hxq, tnorm_unit_smul q hθ ht₀.1.le, hqexp]
    have h := edist_expMap_smul_of_mem_segDom_of_dom hν hs hdoms (a := t₀) (b := 0)
      ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_rfl, (ht₀.1.trans ht₀.2).le⟩
    rw [expMap_zero_smul, sub_zero, abs_of_pos ht₀.1] at h
    exact h
  · rw [hqexp, hd, abs_sub_comm, abs_of_nonneg (by linarith [ht₀.2])]

end RicciGeometry
